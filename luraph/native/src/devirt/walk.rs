//! Follows a function from its first instruction. Sparse conditional constant
//! propagation over the states that instructions lead to: what is known about
//! the registers flows along and meets where paths join. A branch that this
//! decides only leads to one side, so Luraph's opaque predicates never lead
//! into its junk code.

use super::ast::Decl;
use super::code::{End, FrameCall, Node, Outcome, Place, State, StateKey, Stmt, identity, mark_written};
use super::dump::Replaced;
use super::facts::{self, Edge, Fact, Facts, Var, is_dead, propagate};
use super::given;
use super::shared::{self, AllEffects, Claim, Id, Notes, Summary};
use super::step::{Prelude, Stepper};
use super::trie::{self, Change, Marks};
use super::value::*;
use crate::lower::Name;
use crate::process::Deadline;
use crate::rounds::setting;
use std::cmp::Ordering;
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::time::{Duration, Instant};

/// How often a walk starts again with what the last one found out.
const RESTARTS: usize = 64;
/// How long a walk that was cut may take to settle what it has.
const SETTLE_TIME: Duration = Duration::from_secs(20);
/// Unlifted instructions after which a walk that only looks gives up.
const MAX_ERRORS: usize = 100;
/// Registers that grew by the same numbers this many times in a row count.
/// Places to jump to are not that regular.
const COUNTS: u32 = 8;
/// Instructions to run on each side of a test to see which one is right.
const MAX_TRIAL: usize = 400;
/// Instructions, decrypted with a key, that a wrong one never gives.
const SOUND: usize = 20;
/// States after which the stack pointer is no longer told apart if it grows
/// on and on: a function has no more registers than `MOST_REGISTERS`.
const STACK_STATES: usize = 30_000;
const MOST_REGISTERS: i64 = 255;
/// Numbers that a register may get at one place after it was read there. With
/// more it counts something.
const COUNTED: usize = 64;

/// What walks of a function found out, for the next round.
#[derive(Clone, Default)]
pub struct Hint {
    jump_regs: Set<i64>,
    selectors: Set<i64>,
    unstable: HashSet<(i64, Name)>,
    settled: HashSet<(Place, Vec<bool>)>,
    /// Slots of a stack that count, and registers that do.
    slots: Counters,
    counters: HashSet<(Place, i64)>,
    carried: BTreeSet<Decl>,
    registers: Vec<(Decl, i64)>,
    carriers: Set<i64>,
}

#[derive(Default)]
pub struct Hints {
    walks: HashMap<Id, Hint>,
    /// What functions did in the last lift.
    pub effects: Rc<AllEffects>,
    /// What lifts took for granted that turned out to be wrong.
    pub refuted: Rc<HashSet<Claim>>,
    /// Functions that a lift could not follow all of.
    failed: HashSet<Id>,
    /// Those that failed again: walks of them use what the real run had.
    stuck: HashSet<Id>,
    /// The next lift knows of more functions that need help.
    pub helps: bool,
}

impl Hints {
    fn fails(&mut self, id: Id) {
        self.helps |= if self.failed.contains(&id) {
            self.stuck.insert(id)
        } else {
            self.failed.insert(id)
        };
    }
}

pub struct Limits<'a> {
    pub deadline: &'a Deadline<'a>,
    states: usize,
    /// Steps of all walks of a function: more than ten times what the largest
    /// ones need.
    steps: usize,
    /// The time for them, if they take much longer than usual.
    time: Duration,
    depths: usize,
}

impl<'a> Limits<'a> {
    pub fn new(deadline: &'a Deadline<'a>) -> anyhow::Result<Self> {
        Ok(Self {
            deadline,
            states: setting("DEVIRT_WALK_LIMIT", 250_000)?,
            steps: setting("DEVIRT_WALK_STEPS", 2_000_000)?,
            time: Duration::from_secs(setting("DEVIRT_WALK_TIME", 90)?),
            depths: setting("DEVIRT_MAX_DEPTHS", 32)?,
        })
    }
}

/// The instructions of a function, with the states they start in, in the
/// order the walk reached them: the function starts with the first.
pub type Code = Vec<(Rc<State>, Node)>;

/// A state that the walk reached.
struct Point {
    state: Rc<State>,
    facts: Facts,
    node: Option<usize>,
    queued: bool,
    /// What its instruction took registers to hold.
    assumed: Vec<(Var, i64)>,
}

type Jumps = Vec<(i64, Option<Key>)>;

/// The registers that count at a place while the others hold these values.
type Counters = HashMap<Place, Vec<(Jumps, Vec<i64>)>>;

/// The known registers that a place was reached with the last time, how much
/// more each was than before, and how many times in a row it was that.
struct Series {
    last: Jumps,
    step: Vec<i64>,
    length: u32,
}

impl Series {
    fn new(jumps: Jumps) -> Self {
        Self {
            step: vec![0; jumps.len()],
            last: jumps,
            length: 0,
        }
    }

    fn goes_on(&mut self, jumps: Jumps) {
        let pairs = self.last.iter().zip(&jumps);
        let step: Option<Vec<i64>> = pairs
            .map(|((_, before), (_, now))| match (before, now) {
                (Some(Key::Int(before)), Some(Key::Int(now))) => now.checked_sub(*before),
                (before, now) => (before == now).then_some(0),
            })
            .collect();
        self.last = jumps;
        match step {
            Some(step) if step.iter().all(|by| *by == 0) => {}
            Some(step) if step == self.step => self.length += 1,
            Some(step) => (self.step, self.length) = (step, 1),
            None => self.length = 0,
        }
    }

    /// The registers that change, and by how much.
    fn counting(&self) -> impl Iterator<Item = (i64, i64)> {
        let steps = self.last.iter().zip(&self.step);
        steps
            .filter(|(_, by)| **by != 0)
            .map(|((reg, _), by)| (*reg, *by))
    }

    /// The registers that stay the same.
    fn fixed(&self) -> Jumps {
        let steps = self.last.iter().zip(&self.step);
        steps
            .filter(|(_, by)| **by == 0)
            .map(|(jump, _)| jump.clone())
            .collect()
    }
}

/// What came of running the code on one side of a test, which a wrong key may
/// have decrypted.
#[derive(Clone, Debug, Default, PartialEq)]
struct Trial {
    /// How many instructions ran, and those of them that the other side does
    /// not decrypt to the same.
    total: usize,
    steps: usize,
    fails: bool,
}

impl Trial {
    fn is_sound(&self) -> bool {
        self.steps >= SOUND
    }

    /// Whether this one is right, if one of the two is.
    fn beats(&self, other: &Self) -> Option<bool> {
        if self.is_sound() != other.is_sound() {
            return Some(self.is_sound());
        }
        if self.fails != other.fails {
            let failed = if self.fails { self } else { other };
            // The right one may fail in the end, too.
            return (failed.steps < SOUND / 2).then_some(other.fails);
        }
        // A wrong key fails soon; the right one may do so at the next test.
        let is_longer = |a: &Self, b: &Self| a.steps > b.steps && a.total >= 4 * b.total.max(4);
        match (is_longer(self, other), is_longer(other, self)) {
            (false, false) => None,
            (longer, _) => Some(longer),
        }
    }
}

/// Whether an instruction fails because the walk knows too little there. That
/// happens to right code too; a wrong key gives registers and constants that do
/// not exist.
fn is_open(reason: &str) -> bool {
    let unknown = [
        "symbolic",
        "not decoded yet",
        "unresolved",
        "unknown length",
        "not captured",
    ];
    unknown.iter().any(|word| reason.contains(word))
}

/// The code of each instruction that ran after it was decrypted.
type Ran = HashMap<Key, BTreeMap<i64, Val>>;

struct Walk<'a, 'p, 'f> {
    stepper: &'a mut Stepper<'p, 'f>,
    limits: &'a Limits<'a>,
    points: Vec<Point>,
    index: Map<StateKey, usize>,
    nodes: Vec<(usize, Node)>,
    queue: VecDeque<usize>,
    /// States that nothing runs. What decrypts code there does it with wrong
    /// keys, so the others come first: code is decrypted once.
    idle: VecDeque<usize>,
    /// The packed lists at each place.
    packs: Map<(Place, i64, Jumps), Vec<(i64, Name)>>,
    /// The stack pointers seen at each place.
    depths: Map<(Place, Jumps), BTreeSet<Option<i64>>>,
    /// The highest value of the stack pointer.
    highest: i64,
    /// Instructions that jump back with a lower stack pointer.
    hubs: HashSet<Place>,
    /// Registers that decide where code goes, after all.
    pending: Set<i64>,
    /// How the known registers went on at each place.
    series: Map<(Place, Vec<i64>), Series>,
    slots: Counters,
    /// The numbers that registers of the state got at each place.
    numbers: HashMap<(Place, i64), HashSet<i64>>,
    /// Some of them count: the next walk starts without their first numbers.
    counts: bool,
    errors: usize,
    is_trial: bool,
    /// Of this walk, and of the ones before it.
    steps: usize,
    earlier: usize,
    /// When the first of them started.
    start: Instant,
    /// How many walks may still follow.
    left: usize,
    /// It took too long: no more states, only what still changes in those
    /// that it has. The step that this was found at.
    cut: Option<(usize, Instant)>,
    /// Some code is left out.
    has_gaps: bool,
}

impl Trial {
    /// Counts what only this side decrypts that way.
    fn rate(&self, ran: &Ran, other: &Ran) -> Self {
        let is_same = |(place, code): (&Key, &BTreeMap<i64, Val>)| {
            other.get(place).is_some_and(|other| {
                code.len() == other.len()
                    && code.iter().all(|(table, value)| {
                        other.get(table).is_some_and(|other| other.same(value))
                    })
            })
        };
        Self {
            steps: ran.iter().filter(|code| !is_same(*code)).count(),
            ..self.clone()
        }
    }
}

/// The next walk of the function starts with more than this one did.
enum Restart {
    /// What this one has would be wrong.
    Needed,
    /// It has less than there could be.
    Better,
}

enum Arrival {
    State(Rc<State>),
    Error(String),
    /// For another walk.
    Waits,
}

pub fn walk(
    stepper: &mut Stepper<'_, '_>,
    hints: &mut Hints,
    limits: &Limits<'_>,
) -> Run<(Code, Summary)> {
    let lf = &stepper.lf;
    let path = lf.proto.tid.and_then(|id| lf.dump.path(id));
    let key = path.map(|path| shared::id(lf.model, &path));
    stepper.lf.effects = Rc::clone(&hints.effects);
    stepper.lf.refuted = Rc::clone(&hints.refuted);
    let mut slots = Counters::default();
    if let Some(hint) = key.as_ref().and_then(|key| hints.walks.get(key)).cloned() {
        stepper.lf.jump_regs = hint.jump_regs;
        stepper.lf.selectors = hint.selectors;
        stepper.lf.unstable = hint.unstable;
        stepper.lf.settled = hint.settled;
        slots = hint.slots;
        stepper.lf.counters = hint.counters;
        stepper.lf.carriers = hint.carriers;
        stepper.carried = hint.carried;
        stepper.registers = hint.registers;
    }
    if key.is_some_and(|key| hints.stuck.contains(&key)) {
        let lf = &mut stepper.lf;
        lf.known.extend(shared::seen(lf));
    }
    let start = Instant::now();
    let mut steps = 0;
    for left in (0..RESTARTS).rev() {
        stepper.lf.children.clear();
        stepper.lf.sharing.clear();
        stepper.lf.holds.clear();
        // The walk before may have known too little for them.
        stepper.lf.tests.clear();
        stepper.lf.sides.clear();
        let mut walk = Walk::new(stepper, std::mem::take(&mut slots), limits)?;
        (walk.start, walk.earlier, walk.left) = (start, steps, left);
        let is_done = walk.run()?.is_ok();
        steps += walk.steps;
        slots = std::mem::take(&mut walk.slots);
        if !is_done {
            continue;
        }
        let summary = walk.note();
        let is_whole = walk.is_whole();
        let code = walk.finish();
        let lf = &stepper.lf;
        let hint = Hint {
            jump_regs: lf.jump_regs.clone(),
            selectors: lf.selectors.clone(),
            unstable: lf.unstable.clone(),
            settled: lf.settled.clone(),
            slots,
            counters: lf.counters.clone(),
            carried: stepper.carried.clone(),
            registers: stepper.registers.clone(),
            carriers: lf.carriers.clone(),
        };
        if let Some(key) = key {
            hints.walks.insert(key, hint);
            if !is_whole && !lf.walk_only && !shared::seen(lf).is_empty() {
                hints.fails(key);
            }
        }
        return Ok((code, summary));
    }
    unsupported("the walk does not settle")
}

/// Whether the second list of carried values is lower: in practice, whether
/// its stack pointer is.
fn is_lower(new: &State, old: &State) -> bool {
    let decls = |state: &State| {
        state
            .carried
            .iter()
            .map(|(decl, _)| *decl)
            .collect::<Vec<_>>()
    };
    let value = |value: &Val| match value.num() {
        Some(number) => (0, number, String::new()),
        None if value.is_nil() => (1, 0.0, String::new()),
        None => (2, 0.0, val_text(value)),
    };
    let values = || new.carried.iter().zip(&old.carried);
    let values = || values().map(|((_, a), (_, b))| value(a).partial_cmp(&value(b)));
    let order = decls(new).cmp(&decls(old));
    let order = values().fold(order, |order, next| {
        order.then(next.unwrap_or(Ordering::Equal))
    });
    order == Ordering::Less
}

impl<'a, 'p, 'f> Walk<'a, 'p, 'f> {
    fn new(stepper: &'a mut Stepper<'p, 'f>, slots: Counters, limits: &'a Limits<'a>) -> Run<Self> {
        let first = Rc::new(stepper.initial()?);
        let mut facts = Facts::default();
        for (var, held) in &stepper.lf.known {
            held.note(var, &stepper.lf.effects, &mut facts);
        }
        for (reg, value) in &stepper.initial {
            let var = Var::Reg(*reg);
            let expr = Expr::Const(value.clone());
            shared::mark(&var, shared::key(&expr, &facts), &mut facts);
            facts::mark_firm(&var, value.truthy(), &mut facts);
            facts.insert(var, value.clone().into());
        }
        let model = stepper.lf.model;
        if !model.v14 && model.jit.is_none() && stepper.lf.stack_base.is_none() {
            facts.insert(Var::Written, Fact::Written(Rc::default()));
        }
        let mut walk = Self::empty(stepper, slots, limits);
        let key = walk.key(&first);
        walk.reach(first, key, facts);
        Ok(walk)
    }

    fn empty(stepper: &'a mut Stepper<'p, 'f>, slots: Counters, limits: &'a Limits<'a>) -> Self {
        Self {
            index: Map::default(),
            points: Vec::new(),
            nodes: Vec::new(),
            queue: VecDeque::new(),
            idle: VecDeque::new(),
            packs: Map::default(),
            depths: Map::default(),
            highest: 0,
            hubs: HashSet::new(),
            pending: Set::default(),
            series: Map::default(),
            slots,
            numbers: HashMap::new(),
            counts: false,
            errors: 0,
            is_trial: false,
            steps: 0,
            earlier: 0,
            start: Instant::now(),
            left: 0,
            cut: None,
            has_gaps: false,
            stepper,
            limits,
        }
    }

    fn key(&self, state: &State) -> StateKey {
        let model = self.stepper.lf.model;
        state.key(model.loop_stack.as_ref().map(|(_, link)| link))
    }

    /// Adds what holds on one more path to a state.
    fn reach(&mut self, state: Rc<State>, key: StateKey, facts: Facts) -> usize {
        let next = self.points.len();
        let at = *self.index.entry(key).or_insert(next);
        if at == next {
            self.points.push(Point {
                state,
                facts,
                node: None,
                queued: false,
                assumed: Vec::new(),
            });
            self.enqueue(at);
            return at;
        }
        let point = &mut self.points[at];
        // A path that nothing runs changes nothing for those that are.
        let merged = match (is_dead(&point.facts), is_dead(&facts)) {
            (false, true) => return at,
            (true, false) => {
                // It waited for nothing.
                point.queued = false;
                Some(facts)
            }
            _ => facts::meet(&point.facts, &facts, &mut self.stepper.lf.merged),
        };
        if let Some(merged) = merged {
            point.facts = merged;
            self.enqueue(at);
        }
        at
    }

    /// Those that were visited already go first.
    fn enqueue(&mut self, at: usize) {
        let is_new = self.points[at].node.is_none();
        if !std::mem::replace(&mut self.points[at].queued, true) {
            match is_new {
                true => self.line(at).push_back(at),
                false => self.line(at).push_front(at),
            }
        }
    }

    /// The queue that a state waits in.
    fn line(&mut self, at: usize) -> &mut VecDeque<usize> {
        match is_dead(&self.points[at].facts) {
            true => &mut self.idle,
            false => &mut self.queue,
        }
    }

    fn dequeue(&mut self) -> Option<usize> {
        while let Some(at) = self.queue.pop_front().or_else(|| self.idle.pop_front()) {
            // It may have been in both.
            if std::mem::take(&mut self.points[at].queued) {
                return Some(at);
            }
        }
        None
    }

    fn run(&mut self) -> Run<Result<(), Restart>> {
        let mut places = HashSet::new();
        let (mut known_places, mut plateau) = (0, 0);
        let mut reported = Instant::now();
        while let Some(at) = self.dequeue() {
            if self.stepper.lf.dump.is_replaced() {
                return Err(Stop::Fatal(Replaced.into()));
            }
            let is_new = self.points[at].node.is_none();
            if is_new && self.cut.is_some() {
                self.has_gaps = true;
                continue;
            }
            if (is_new || !self.still_holds(at))
                && let Err(restart) = self.step(at)?
            {
                if !self.tries_again(at, &restart) {
                    return Ok(Err(restart));
                }
                continue;
            }
            if is_new {
                places.insert(self.points[at].state.place());
                if self.nodes.len().is_multiple_of(5000) {
                    plateau = if places.len() == known_places {
                        plateau + 1
                    } else {
                        0
                    };
                    known_places = places.len();
                    if plateau == 5 {
                        if !self.is_last() && self.stop_counting() {
                            return Ok(Err(Restart::Better));
                        }
                        self.cut("it finds the same code in ever more states");
                    }
                }
                if self.stepper.lf.walk_only && self.errors > MAX_ERRORS {
                    break;
                }
            }
            self.steps += 1;
            if self.steps.is_multiple_of(256) {
                self.limits.deadline.remaining().map_err(Stop::Fatal)?;
                let is_late = self.limits.deadline.is_late();
                if is_late || self.start.elapsed() >= self.limits.time {
                    self.cut("it takes too long");
                }
                if reported.elapsed() >= Duration::from_secs(1) {
                    reported = Instant::now();
                    let lf = &self.stepper.lf;
                    progress!(
                        "[*] walk progress: proto {}, {} states visited ({} pending), {} steps processed",
                        lf.dump.name_of(&lf.proto),
                        self.nodes.len(),
                        self.queue.len() + self.idle.len(),
                        self.steps
                    );
                }
            }
            if self.nodes.len() >= self.limits.states {
                self.cut("it has too many states");
            } else if self.earlier + self.steps > self.limits.steps {
                self.cut("it takes too many steps");
            }
            if let Some((steps, start)) = self.cut
                && (self.steps - steps > self.limits.steps || start.elapsed() > SETTLE_TIME)
            {
                return unsupported("the walk does not settle");
            }
            if let Some(base) = self.stepper.lf.stack_base
                && self.nodes.len() > STACK_STATES
                && self.highest > base + MOST_REGISTERS
                && !self.stepper.carried.is_empty()
            {
                self.stepper.carried.clear();
                self.stepper.ignore_carried = true;
                self.stepper.lf.stack_base = None;
                self.stepper.lf.jump_regs.clear();
                return Ok(Err(Restart::Needed));
            }
            let index = self.points[at].node.expect("a visited state");
            if let Err(restart) = self.follow(at, index)
                && !self.tries_again(at, &restart)
            {
                return Ok(Err(restart));
            }
        }
        let lf = &mut self.stepper.lf;
        let needed = lf.needed.difference(&lf.jump_regs);
        self.pending.extend(needed);
        if self.pending.is_empty()
            && !self.counts
            && !self.settle()
            && !self.rule_out()
            && !self.rule_out_junk()
        {
            return Ok(Ok(()));
        }
        if self.is_last() {
            self.has_gaps |= !self.pending.is_empty();
            return Ok(Ok(()));
        }
        let lf = &mut self.stepper.lf;
        lf.jump_regs.extend(&self.pending);
        Ok(Err(Restart::Better))
    }

    /// Stops looking for more states. What is known about those that were
    /// visited holds for the paths between them once nothing changes any more.
    fn cut(&mut self, reason: &str) {
        if self.cut.is_none() {
            self.cut = Some((self.steps, Instant::now()));
            let lf = &self.stepper.lf;
            progress!(
                "[!] proto {}: {reason}. Stopped after {} states",
                lf.dump.name_of(&lf.proto),
                self.nodes.len()
            );
        }
    }

    /// Whether another walk of the function would be too much. Half of the
    /// steps are for the last one.
    fn is_last(&self) -> bool {
        self.cut.is_some() || self.left == 0 || self.earlier + self.steps > self.limits.steps / 2
    }

    /// The last walk goes on with what an instruction found out, even if the
    /// ones before it could have used that.
    fn tries_again(&mut self, at: usize, restart: &Restart) -> bool {
        if matches!(restart, Restart::Needed) || !self.is_last() {
            return false;
        }
        self.steps += 1;
        self.points[at].queued = true;
        self.line(at).push_front(at);
        true
    }

    /// Finds the tests behind code that fails and that nothing runs. Their
    /// sides decrypt nothing right away, as those of the script do, but only
    /// Luraph has code there that makes no sense.
    fn settle(&mut self) -> bool {
        type Paths = Vec<(usize, Option<Vec<bool>>)>;
        let mut before: HashMap<usize, Paths> = HashMap::new();
        let mut found = Vec::new();
        let mut left = Vec::new();
        for (at, node) in &self.nodes {
            let is_dead = is_dead(&self.points[*at].facts);
            let mut todo: Vec<(_, Vec<bool>, Option<Vec<bool>>)> = vec![(node, Vec::new(), None)];
            while let Some((node, path, test)) = todo.pop() {
                for (side, child) in [(false, &node.other), (true, &node.then)] {
                    if let Some(child) = child {
                        let dies = test.is_none() && !is_dead && node.sure == Some(!side);
                        let test = if dies {
                            Some(path.clone())
                        } else {
                            test.clone()
                        };
                        todo.push((child, [&path[..], &[side]].concat(), test));
                    }
                }
                if node.error.is_some() {
                    match &test {
                        Some(test) => found.push((*at, test.clone())),
                        None if is_dead => left.push(*at),
                        None => {}
                    }
                }
                if let Some(next) = node.next {
                    before.entry(next).or_default().push((*at, test));
                }
            }
        }
        let mut seen: HashSet<_> = left.iter().copied().collect();
        while let Some(at) = left.pop() {
            for (from, test) in before.get(&at).into_iter().flatten() {
                match test {
                    Some(test) => found.push((*from, test.clone())),
                    None if seen.insert(*from) => left.push(*from),
                    None => {}
                }
            }
        }
        let settled = &mut self.stepper.lf.settled;
        let mut is_new = false;
        for (at, test) in found {
            is_new |= settled.insert((self.points[at].state.place(), test));
        }
        is_new
    }

    /// Finds the tests with a side where a loop goes on or ends that never
    /// started, whatever happens there: the interpreter itself fails at that,
    /// so nothing runs it. Wrong keys give such code too, but not only that.
    fn rule_out(&mut self) -> bool {
        let has_stack = self.stepper.lf.model.loop_stack.is_some();
        if !has_stack || self.nodes.iter().any(|(_, node)| node.starts_loop()) {
            return false;
        }
        let place = |at: usize| self.points[at].state.place();
        // Where a loop does go on or end, if it started.
        let mut in_loops = HashSet::new();
        let mut before: HashMap<usize, Vec<usize>> = HashMap::new();
        for (index, (at, node)) in self.nodes.iter().enumerate() {
            if !self.points[*at].state.loops.is_nil() && !node.has_error() {
                in_loops.insert(place(*at));
            }
            let mut todo = vec![node];
            while let Some(node) = todo.pop() {
                todo.extend(
                    node.then
                        .as_deref()
                        .into_iter()
                        .chain(node.other.as_deref()),
                );
                if let Some(next) = node.next {
                    before.entry(next).or_default().push(index);
                }
            }
        }
        let mut wrong = HashSet::new();
        let mut left = Vec::new();
        for (at, node) in &self.nodes {
            if node.is_wrong(&wrong) && in_loops.contains(&place(*at)) {
                wrong.insert(*at);
                left.push(*at);
            }
        }
        while let Some(at) = left.pop() {
            for index in before.get(&at).into_iter().flatten() {
                let (from, node) = &self.nodes[*index];
                let is_plain = !node.decrypts || in_loops.contains(&place(*from));
                if !wrong.contains(from) && is_plain && node.is_wrong(&wrong) {
                    wrong.insert(*from);
                    left.push(*from);
                }
            }
        }
        let mut others = self.nodes.iter().filter(|(at, _)| !wrong.contains(at));
        let fails = others.any(|(at, node)| node.has_error() && !is_dead(&self.points[*at].facts));
        if wrong.is_empty() || wrong.contains(&0) || fails {
            return false;
        }
        // Another state at the same place may take the other side.
        let mut sides: HashMap<_, Option<bool>> = HashMap::new();
        for (at, node) in &self.nodes {
            if wrong.contains(at) {
                continue;
            }
            node.open_sides(&wrong, &mut Vec::new(), &mut |path, side| {
                let known = sides.entry((place(*at), path.to_vec())).or_insert(side);
                if *known != side {
                    *known = None;
                }
            });
        }
        let found = sides.into_iter();
        let found = found.filter_map(|(test, side)| Some((test, side?)));
        let mut is_new = false;
        for (test, side) in found {
            is_new |= self.stepper.lf.open_sides.insert(test, side) != Some(side);
        }
        is_new
    }

    /// Finds tests whose wrong side only reads registers that no path wrote,
    /// in positions where nil crashes (indexing, arithmetic, negation,
    /// length): such code can never run, so the test always takes the other
    /// side. The wrong side of an always-true check decrypts into it.
    ///
    /// Ported from the second deobfuscator's junk analysis
    /// (`lph/junk.py`): registers written on entry flow along the
    /// instruction graph (union over paths, as there), an instruction is
    /// junk when every way through it crashes that way or leads to a junk
    /// instruction, and tests with exactly one junk side are decided.
    /// Disabled with `DEVIRT_NO_JUNK=1`.
    fn rule_out_junk(&mut self) -> bool {
        if std::env::var_os("DEVIRT_NO_JUNK").is_some() {
            return false;
        }
        // Registers written before the first instruction: the function's
        // initial registers, plus whatever the entry point's written-set
        // fact already knows.
        let mut seed = [0u64; 4];
        for (reg, _) in &self.stepper.initial {
            mark_written(&mut seed, *reg);
        }
        if let Some(Fact::Written(regs)) = self.points[0].facts.get(&Var::Written) {
            for reg in regs.iter() {
                mark_written(&mut seed, *reg);
            }
        }
        let by_at: HashMap<usize, &Node> = self.nodes.iter().map(|(at, n)| (*at, n)).collect();

        // Entry written-set per instruction: each point's own written-set
        // fact (everything stored along the path that reached it, frame
        // calls included), unioned over every path that reaches it and
        // propagated to a fixpoint along `next` edges.
        let mut entry: HashMap<usize, [u64; 4]> = HashMap::new();
        for (at, _) in &self.nodes {
            let mut w = seed;
            if let Some(Fact::Written(regs)) = self.points[*at].facts.get(&Var::Written) {
                for reg in regs.iter() {
                    mark_written(&mut w, *reg);
                }
            }
            entry.insert(*at, w);
        }
        entry.insert(0, seed);
        let mut queue: VecDeque<usize> = by_at.keys().copied().collect();
        let mut queued: HashSet<usize> = queue.iter().copied().collect();
        while let Some(at) = queue.pop_front() {
            queued.remove(&at);
            let Some(node) = by_at.get(&at) else { continue };
            let mut w = entry.get(&at).copied().unwrap_or(seed);
            let mut merges: Vec<(usize, [u64; 4])> = Vec::new();
            node.junk_writes(&mut w, &mut |next, written| merges.push((next, written)));
            for (next, written) in merges {
                let e = entry.entry(next).or_insert([0; 4]);
                let before = *e;
                for i in 0..4 {
                    e[i] |= written[i];
                }
                if *e != before && queued.insert(next) {
                    queue.push_back(next);
                }
            }
        }

        // Junk instructions, least fixpoint: an instruction joins when
        // every way through it crashes on a never-written register, dies,
        // or leads to an instruction already known junk.
        let mut junk: HashSet<usize> = HashSet::new();
        loop {
            let mut changed = false;
            for (at, node) in &self.nodes {
                if junk.contains(at) {
                    continue;
                }
                let w = entry.get(at).copied().unwrap_or(seed);
                if node.is_junk(&junk, &w) {
                    junk.insert(*at);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if junk.is_empty() || junk.contains(&0) {
            return false;
        }
        // Only trust this on a graph whose survivors the walk followed
        // fully, as `rule_out` does.
        let fails = self
            .nodes
            .iter()
            .filter(|(at, _)| !junk.contains(at))
            .any(|(at, node)| node.has_error() && !is_dead(&self.points[*at].facts));
        if fails {
            return false;
        }
        progress!(
            "[!] proto {}: {} junk instruction(s) ruled out",
            self.stepper.lf.dump.name_of(&self.stepper.lf.proto),
            junk.len()
        );
        // Another state at the same place may take the other side.
        let place = |at: usize| self.points[at].state.place();
        let mut sides: HashMap<_, Option<bool>> = HashMap::new();
        for (at, node) in &self.nodes {
            if junk.contains(at) {
                continue;
            }
            node.open_sides(&junk, &mut Vec::new(), &mut |path, side| {
                let known = sides.entry((place(*at), path.to_vec())).or_insert(side);
                if *known != side {
                    *known = None;
                }
            });
        }
        let mut is_new = false;
        for (test, side) in sides.into_iter().filter_map(|(test, side)| Some((test, side?))) {
            is_new |= self.stepper.lf.open_sides.insert(test, side) != Some(side);
        }
        is_new
    }

    /// Whether what the instruction at a state took for granted still does. If
    /// not, it has to run again, without.
    fn still_holds(&mut self, at: usize) -> bool {
        let point = &self.points[at];
        let mut holds = true;
        for (var, value) in &point.assumed {
            let now = point.facts.get(var).and_then(Fact::int);
            if now != Some(*value) {
                let place = (point.state.place(), var.clone());
                self.stepper.lf.loose.insert(place);
                holds = false;
            }
        }
        holds
    }

    /// Runs the instruction at a state.
    fn step(&mut self, at: usize) -> Run<Result<(), Restart>> {
        let Point { state, facts, .. } = &self.points[at];
        let state = Rc::clone(state);
        self.stepper.lf.facts = facts.clone();
        self.stepper.lf.place = state.place();
        self.stepper.lf.assumed.borrow_mut().clear();
        let pc = state.pc.as_int().unwrap_or_default();
        let index = self.points[at].node;
        let prefix = format!("{pc}_{}_", index.unwrap_or(self.nodes.len()));
        let node = match self.stepper.step(&state, &prefix) {
            Ok(node) => node,
            Err(Stop::Unsupported(reason)) => {
                self.errors += 1;
                Node {
                    error: Some(reason),
                    ..Node::default()
                }
            }
            Err(stop) => return Err(stop),
        };
        if let Err(restart) = self.changes() {
            return Ok(Err(restart));
        }
        let point = &mut self.points[at];
        point.assumed = self.stepper.lf.assumed.take();
        match index {
            Some(index) => self.nodes[index].1 = node,
            None => {
                point.node = Some(self.nodes.len());
                self.nodes.push((at, node));
            }
        }
        Ok(Ok(()))
    }

    /// Whether an instruction found out something about the interpreter that
    /// others should have been run with.
    fn changes(&mut self) -> Result<(), Restart> {
        let is_better = std::mem::take(&mut self.stepper.lf.selectors_changed);
        if std::mem::take(&mut self.stepper.found_carried) {
            Err(Restart::Needed)
        } else if is_better {
            Err(Restart::Better)
        } else {
            Ok(())
        }
    }

    /// Goes on to the states that an instruction leads to with what is known
    /// before it.
    fn follow(&mut self, at: usize, index: usize) -> Result<(), Restart> {
        let Point { state, facts, .. } = &self.points[at];
        let (from, facts) = (Rc::clone(state), facts.clone());
        self.stepper.lf.place = from.place();
        let edges = loop {
            let node = &mut self.nodes[index].1;
            let lf = &mut self.stepper.lf;
            let mut edges = Vec::new();
            if !propagate(node, facts.clone(), &mut Vec::new(), &mut edges, lf) {
                return Err(Restart::Better);
            }
            let tests = std::mem::take(&mut lf.new_tests);
            let unknown = std::mem::take(&mut lf.new_sides);
            if tests.is_empty() && unknown.is_empty() {
                break edges;
            }
            for path in unknown {
                let side = self.only_side(index, &path)?;
                let key = (from.place(), path);
                self.stepper.lf.sides.insert(key, side);
            }
            for (path, side) in tests {
                let part_of_script = self.is_own_test(index, &path, side)?;
                let key = (from.place(), path);
                self.stepper.lf.tests.insert(key, part_of_script);
            }
        };
        for Edge {
            state,
            mut facts,
            leaf,
        } in edges
        {
            let (next, error) = match self.arrive(&from, &state, &facts)? {
                Arrival::State(state) => {
                    let state = self.without_counters(&from, state);
                    // Only packed lists take results of calls along.
                    let mut held = Vec::new();
                    state
                        .packs
                        .iter()
                        .for_each(|(_, list)| list.temps(&mut held));
                    facts.update(Marks::TEMP, |var, _| match trie::temp(var) {
                        Some(name) if !held.contains(name) => Change::Drop,
                        _ => Change::Keep,
                    });
                    // A list whose items are in registers from there on.
                    let is_open = |list: &List| matches!(list.count, Some(Key::Int(_)));
                    if state.packs.iter().any(|(_, list)| is_open(list)) {
                        facts.remove(&Var::Written);
                    }
                    let packs = state.packs.iter().map(|(reg, _)| *reg);
                    let regs = packs.chain(state.jumps.iter().map(|(reg, _)| *reg));
                    facts::written(regs, &mut facts);
                    let key = self.key(&state);
                    self.join_packs(&key)?;
                    (Some(self.reach(state, key, facts)), None)
                }
                Arrival::Error(error) => (None, Some(error)),
                Arrival::Waits => continue,
            };
            let leaf = self.nodes[index].1.leaf(&leaf);
            leaf.next = next;
            leaf.error = error;
        }
        Ok(())
    }

    /// Whether a test that always goes to one side is part of the script.
    /// Luraph's own ones pick the key that the code from there on is decrypted
    /// with: both sides start with that, and only one gets it right.
    fn is_own_test(&mut self, index: usize, path: &[bool], side: bool) -> Result<bool, Restart> {
        let mut first: Option<Prelude> = None;
        for state in [!side, side].map(|side| self.after_test(index, path, side)) {
            let Some(state) = state else {
                continue;
            };
            let Some(code) = self.prelude(&state)? else {
                return Ok(false);
            };
            if let Some(other) = &first {
                return Ok(!code.contradicts(other));
            }
            first = Some(code);
        }
        Ok(true)
    }

    /// The side that a test of a key takes, when the key is not known: the
    /// other one decrypts code that has been already.
    fn only_side(&mut self, index: usize, path: &[bool]) -> Result<Option<bool>, Restart> {
        let sides = [false, true].map(|side| self.after_test(index, path, side));
        let [Some(other), Some(then)] = sides else {
            return Ok(None);
        };
        let Some(other) = self.prelude(&other)? else {
            return Ok(None);
        };
        let Some(then) = self.prelude(&then)? else {
            return Ok(None);
        };
        let (side, wrong) = match (other.runs_what(&then), then.runs_what(&other)) {
            (true, false) => (false, then),
            (false, true) => (true, other),
            (true, true) => return Ok(None),
            (false, false) => {
                // Both decrypt the same code, with keys of their own.
                let is_open = !then.code.slots.is_empty() && !other.code.slots.is_empty();
                if !is_open || !then.contradicts(&other) {
                    return Ok(None);
                }
                if self.is_trial {
                    // Neither side of it says anything about this trial.
                    return Err(Restart::Needed);
                }
                let [other, then] = [false, true].map(|side| self.trial(index, path, side));
                return Ok(then
                    .0
                    .rate(&then.1, &other.1)
                    .beats(&other.0.rate(&other.1, &then.1)));
            }
        };
        let is_wrong = self.stepper.runs_own(&wrong);
        self.stepper.take_back();
        Ok(is_wrong.then_some(side))
    }

    /// Runs the code on one side of a test for a while, with what is known
    /// there. What it leads to is not kept.
    fn trial(&mut self, index: usize, path: &[bool], side: bool) -> (Trial, Ran) {
        let Some(state) = self.after_test(index, path, side) else {
            return Default::default();
        };
        let (at, node) = &self.nodes[index];
        let from = Rc::clone(&self.points[*at].state);
        let facts = Facts::clone(&self.points[*at].facts);
        let limits = self.limits;
        self.stepper.look_ahead(|stepper| {
            let facts = facts::on_side(node, path, side, facts, &mut stepper.lf);
            let before = stepper.lf.decoded.clone();
            let mut walk = Walk::empty(stepper, Counters::default(), limits);
            walk.is_trial = true;
            let trial = walk.look(&from, &state, facts);
            let mut ran: Ran = walk
                .nodes
                .iter()
                .filter(|(_, node)| node.error.is_none())
                .filter_map(|(at, _)| identity(&walk.points[*at].state.pc))
                .map(|place| (place, BTreeMap::new()))
                .collect();
            for ((table, place), value) in &walk.stepper.lf.decoded.slots {
                let slot = (*table, place.clone());
                if let Some(code) = ran.get_mut(place)
                    && !before.slots.get(&slot).is_some_and(|old| old.same(value))
                {
                    code.insert(*table, value.clone());
                }
            }
            ran.retain(|_, code| !code.is_empty());
            (trial, ran)
        })
    }

    /// Goes on from a state until an instruction fails or there were enough.
    fn look(&mut self, from: &State, to: &Rc<State>, facts: Facts) -> Trial {
        let mut trial = Trial::default();
        match self.arrive(from, to, &facts) {
            Ok(Arrival::State(state)) => {
                let key = self.key(&state);
                self.reach(state, key, facts);
            }
            Ok(Arrival::Error(reason)) => trial.fails = !is_open(&reason),
            _ => {}
        }
        while !trial.fails
            && trial.total < MAX_TRIAL
            && let Some(at) = self.dequeue()
        {
            let index = match self.points[at].node {
                Some(index) => index,
                None => {
                    if !matches!(self.step(at), Ok(Ok(()))) {
                        continue;
                    }
                    trial.total += 1;
                    self.nodes.len() - 1
                }
            };
            // Where it can't tell how to go on, it does not.
            let _ = self.follow(at, index);
            self.nodes[index].1.visit(&mut |leaf| {
                trial.fails |= leaf.error.as_ref().is_some_and(|reason| !is_open(reason));
            });
        }
        trial
    }

    /// The state on a side of a test, if it goes on right there.
    fn after_test(&self, index: usize, path: &[bool], side: bool) -> Option<Rc<State>> {
        let mut test = &self.nodes[index].1;
        for &side in path {
            test = if side { &test.then } else { &test.other }.as_deref()?;
        }
        match if side { &test.then } else { &test.other }.as_deref()? {
            Node {
                outcome: Outcome::Next(state),
                ..
            } => Some(Rc::clone(state)),
            _ => None,
        }
    }

    fn prelude(&mut self, state: &Rc<State>) -> Result<Option<Prelude>, Restart> {
        let code = self.stepper.decrypts(state);
        self.stepper.take_back();
        self.changes()?;
        Ok(code)
    }

    /// A state that the instruction at `from` leads to, with what the facts
    /// tell about it.
    fn arrive(&mut self, from: &State, to: &Rc<State>, facts: &Facts) -> Result<Arrival, Restart> {
        let lf = &mut self.stepper.lf;
        let mut state = Rc::clone(to);
        if to.pc.as_int().is_none() || to.mode.as_int().is_none() {
            let mut registers: BTreeSet<i64> = BTreeSet::new();
            for expr in [&to.pc, &to.mode]
                .into_iter()
                .filter_map(|value| value.sym())
            {
                registers.extend(expr.registers());
            }
            let tracked = registers.clone();
            registers.retain(|reg| !lf.jump_regs.contains(reg));
            if !registers.is_empty() && lf.stack_base.is_some() {
                self.pending.extend(registers);
                return Ok(Arrival::Waits);
            }
            let resolve = |value: &Val| match value {
                Val::Expr(expr) => facts::eval(expr, facts).and_then(|fact| fact.target()),
                value => value.as_int(),
            };
            let (Some(mode), Some(pc)) = (resolve(&to.mode), resolve(&to.pc)) else {
                let sources = tracked.iter().filter_map(|reg| lf.sources.get(reg));
                let sources: Vec<_> = sources
                    .flatten()
                    .filter(|reg| {
                        !lf.jump_regs.contains(reg)
                            && lf.integers.contains(reg)
                            && lf.merged.contains(reg)
                            && !lf.computed.contains(reg)
                    })
                    .copied()
                    .collect();
                if !sources.is_empty() {
                    lf.jump_regs.extend(sources);
                    return Err(Restart::Better);
                }
                registers.retain(|reg| {
                    let fact = facts::eval(&super::value::reg(*reg), facts);
                    lf.integers.contains(reg)
                        && (lf.merged.contains(reg)
                            || fact.is_some_and(|fact| fact.int().is_some()))
                });
                if !registers.is_empty() {
                    lf.jump_regs.extend(registers);
                    return Err(Restart::Better);
                }
                return Ok(Arrival::Error(format!(
                    "symbolic next pc/mode: {} / {}",
                    val_text(&to.pc),
                    val_text(&to.mode)
                )));
            };
            state = Rc::new(State {
                mode: Val::int(mode),
                pc: Val::int(pc),
                ..State::clone(to)
            });
        }
        if !state.carried.is_empty()
            && let Some(error) = self.deepen(from, &state)
        {
            return Ok(Arrival::Error(error));
        }
        let lf = &self.stepper.lf;
        let mut jumps: BTreeMap<_, _> = state.jumps.iter().cloned().collect();
        let mut changed = false;
        for reg in lf.carriers.intersection(&lf.jump_regs) {
            if let Some(value) = facts.get(&Var::Reg(*reg)).and_then(Fact::int) {
                let before = jumps.insert(*reg, Val::int(value));
                changed |= before.and_then(|before| before.as_int()) != Some(value);
            }
        }
        if changed {
            state = Rc::new(State {
                jumps: jumps.into_iter().collect(),
                ..State::clone(&state)
            });
        }
        Ok(Arrival::State(state))
    }

    /// The state without what counts where the instruction at `from` put it. A
    /// register that says where code goes may do other things elsewhere, such
    /// as `count = count + 1` in a loop: every turn would be a state. What comes
    /// from the register is not known then, which is always right.
    fn without_counters(&mut self, from: &State, to: Rc<State>) -> Rc<State> {
        if self.stepper.lf.stack_base.is_some() {
            return self.without_slots(to);
        }
        let lf = &mut self.stepper.lf;
        let mut found = Vec::new();
        for (reg, value) in &to.jumps {
            let before = from.jumps.iter().find(|(own, _)| own == reg);
            let before = before.and_then(|(_, value)| value.as_int());
            let Some(number) = value.as_int().filter(|_| value.as_int() != before) else {
                continue;
            };
            let spot = (from.place(), *reg);
            if !lf.counters.contains(&spot) {
                let numbers = self.numbers.entry(spot.clone()).or_default();
                numbers.insert(number);
                if numbers.len() <= COUNTED || !lf.rereads.contains(&spot) {
                    continue;
                }
                lf.counters.insert(spot);
                self.counts = true;
            }
            found.push(*reg);
        }
        if found.is_empty() {
            return to;
        }
        let mut state = State::clone(&to);
        state.jumps.retain(|(reg, _)| !found.contains(reg));
        Rc::new(state)
    }

    /// Finds the place with most numbers for a register, for a walk that does
    /// not end: a register may count in a roundabout way. False if there is
    /// none that has many.
    fn stop_counting(&mut self) -> bool {
        let numbers = self.numbers.drain();
        let most = numbers.map(|(spot, numbers)| (numbers.len(), spot)).max();
        let Some((_, spot)) = most.filter(|(count, _)| *count > COUNTED) else {
            return false;
        };
        self.stepper.lf.counters.insert(spot)
    }

    /// The same for the slots of a stack. They hold where to jump, but also what
    /// a loop of the script counts.
    fn without_slots(&mut self, state: Rc<State>) -> Rc<State> {
        if state.jumps.is_empty() {
            return state;
        }
        let key = self.key(&state);
        let place = state.place();
        if !self.index.contains_key(&key) {
            self.count(&place, &key.jumps);
        }
        let Some(found) = self.slots.get(&place) else {
            return state;
        };
        let counting = found.iter().find_map(|(fixed, counting)| {
            let is_it = key.jumps.len() == fixed.len() + counting.len()
                && fixed.iter().all(|jump| key.jumps.contains(jump))
                && counting
                    .iter()
                    .all(|reg| key.jumps.iter().any(|(own, _)| own == reg));
            is_it.then_some(counting)
        });
        let Some(counting) = counting else {
            return state;
        };
        let mut state = State::clone(&state);
        state.jumps.retain(|(reg, _)| !counting.contains(reg));
        Rc::new(state)
    }

    /// Notes the known registers of a new state, and finds those that count.
    fn count(&mut self, place: &Place, jumps: &Jumps) {
        let regs = jumps.iter().map(|(reg, _)| *reg).collect();
        let series = match self.series.entry((place.clone(), regs)) {
            Entry::Vacant(entry) => {
                entry.insert(Series::new(jumps.clone()));
                return;
            }
            Entry::Occupied(entry) => entry.into_mut(),
        };
        series.goes_on(jumps.clone());
        if series.length < COUNTS {
            return;
        }
        let counting: Vec<_> = series.counting().collect();
        // The other places of the loop are about to see as many.
        for ((place, _), series) in &mut self.series {
            if series.length + 2 >= COUNTS && series.counting().eq(counting.iter().copied()) {
                let regs = counting.iter().map(|(reg, _)| *reg).collect();
                let found = self.slots.entry(place.clone()).or_default();
                found.push((series.fixed(), regs));
                series.length = 0;
            }
        }
        self.counts = true;
    }

    /// Notes the stack pointer of a state. An error if the place has had too
    /// many: unlifted code between may leave values on the stack.
    fn deepen(&mut self, from: &State, to: &State) -> Option<String> {
        let goes_on = to.pc.as_int() == from.pc.as_int().map(|pc| pc + 1);
        if !goes_on && !from.carried.is_empty() && is_lower(to, from) {
            self.hubs.insert(from.place());
        }
        let top = self.stepper.stack_pointer(&to.carried);
        self.highest = self.highest.max(top.unwrap_or_default());
        let key = self.key(to);
        let seen = self.depths.entry((to.place(), key.jumps)).or_default();
        if !seen.contains(&top)
            && seen.len() >= self.limits.depths
            && !self.hubs.contains(&to.place())
        {
            let text = |top: &Option<i64>| top.map_or("nil".to_owned(), |top| top.to_string());
            let seen: Vec<_> = seen.iter().map(text).collect();
            return Some(format!(
                "stack depth {} at {} (seen {})",
                text(&top),
                to.place_name(),
                seen.join(", ")
            ));
        }
        seen.insert(top);
        None
    }

    /// Paths may join with different lists in a register. Where such a list
    /// was overwritten, the states differ for nothing.
    fn join_packs(&mut self, key: &StateKey) -> Result<(), Restart> {
        let place = (key.mode.clone(), key.pc.clone());
        let spot = (place, key.depth, key.jumps.clone());
        let known = self.packs.entry(spot).or_insert_with(|| key.packs.clone());
        if *known == key.packs {
            return Ok(());
        }
        let lf = &mut self.stepper.lf;
        let only_first = known.iter().filter(|pack| !key.packs.contains(pack));
        let only_second = key.packs.iter().filter(|pack| !known.contains(pack));
        let bad: Vec<_> = only_first
            .chain(only_second)
            .filter(|pack| lf.killed.contains(pack) && !lf.unstable.contains(pack))
            .cloned()
            .collect();
        if bad.is_empty() {
            return Ok(());
        }
        lf.unstable.extend(bad);
        Err(Restart::Better)
    }

    /// Goes over the function once more, now that all is known about it, for
    /// what it and its closures do with the variables they share.
    fn note(&mut self) -> Summary {
        self.stepper.lf.notes = Some(Notes::default());
        if self.errors > 0 || self.has_gaps {
            given::lose_track(&mut self.stepper.lf);
        }
        let mut loud = HashSet::new();
        for (at, node) in &mut self.nodes {
            let facts = self.points[*at].facts.clone();
            let lf = &mut self.stepper.lf;
            lf.place = self.points[*at].state.place();
            // What never runs says nothing about the function.
            let hides = is_dead(&facts);
            let notes = hides.then(|| lf.notes.replace(Notes::default()));
            propagate(node, facts, &mut Vec::new(), &mut Vec::new(), lf);
            if let Some(notes) = notes {
                lf.notes = notes;
            }
            if lf.notes.as_mut().is_some_and(Notes::was_loud) {
                loud.insert(*at);
            }
        }
        if !self.is_whole() || !self.hangs(&loud) {
            let notes = &mut self.stepper.lf.notes;
            notes.iter_mut().for_each(Notes::goes_on);
        }
        self.stepper.lf.new_tests.clear();
        self.stepper.lf.new_sides.clear();
        shared::conclude(&mut self.stepper.lf)
    }

    /// Whether the walk could follow all of the function.
    fn is_whole(&mut self) -> bool {
        let mut is_whole = self.errors == 0 && !self.has_gaps;
        for (_, node) in &mut self.nodes {
            node.visit(&mut |leaf| is_whole &= leaf.error.is_none());
        }
        is_whole
    }

    /// Whether the function never returns, and stops the script that way: a
    /// loop without an end that calls something may be a script's main loop.
    fn hangs(&mut self, loud: &HashSet<usize>) -> bool {
        let notes = self.stepper.lf.notes.as_ref();
        if notes.is_none_or(|notes| notes.returns) {
            return false;
        }
        let mut next: HashMap<usize, Vec<usize>> = HashMap::new();
        for (at, node) in &mut self.nodes {
            let ways = next.entry(*at).or_default();
            node.visit(&mut |leaf| {
                if leaf.ends.is_none() {
                    ways.extend(leaf.next);
                }
            });
        }
        loud.iter().all(|start| {
            let mut found = HashSet::new();
            let mut left = vec![*start];
            while let Some(at) = left.pop() {
                for to in next.get(&at).into_iter().flatten() {
                    if to == start {
                        return false;
                    }
                    if found.insert(*to) {
                        left.push(*to);
                    }
                }
            }
            true
        })
    }

    fn finish(self) -> Code {
        let Self {
            mut nodes, points, ..
        } = self;
        for (index, (_, node)) in nodes.iter_mut().enumerate() {
            node.visit(&mut |leaf| {
                if let Some((at, end)) = leaf.ends.take() {
                    leaf.stmts.truncate(at + 1);
                    if let End::Error(reason) = end {
                        leaf.stmts[at] = Stmt::Call {
                            temp: format!("fails_{index}").into(),
                            func: global("error"),
                            args: Args {
                                items: vec![constant(Val::str(&reason))],
                                tail: None,
                            },
                            frame: FrameCall::Unknown,
                        };
                    }
                    leaf.condition = None;
                    leaf.outcome = Outcome::Return(Args::default());
                } else if let Some(next) = leaf.next {
                    leaf.outcome = Outcome::Next(Rc::clone(&points[next].state));
                    leaf.next = points[next].node;
                    if leaf.next.is_none() {
                        leaf.error = Some("the walk of this function took too long".to_owned());
                    }
                }
            });
        }
        let nodes = nodes.into_iter();
        nodes
            .map(|(at, node)| (Rc::clone(&points[at].state), node))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tells_counters_from_places_to_jump_to() {
        let jumps = |a: i64, b: i64| vec![(1, Some(Key::Int(a))), (2, Some(Key::Int(b)))];
        let mut series = Series::new(jumps(0, 77));
        for at in 1..=5 {
            series.goes_on(jumps(at * 3, 77));
        }
        assert_eq!(series.length, 5);
        assert_eq!(series.counting().collect::<Vec<_>>(), [(1, 3)]);
        assert_eq!(series.fixed(), [(2, Some(Key::Int(77)))]);
        // Coming back with the same values says nothing; other steps do.
        series.goes_on(jumps(15, 77));
        assert_eq!(series.length, 5);
        series.goes_on(jumps(16, 77));
        assert_eq!(series.length, 1);
        series.goes_on(vec![(1, None), (2, Some(Key::Int(77)))]);
        assert_eq!(series.length, 0);
    }
}
