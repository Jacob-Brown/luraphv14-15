//! Turns the control flow graph into nested statements.

use super::cfg::{self, Dominators, Rows};
use super::ir::*;
use super::nest;
use super::render::Renderer;
use super::simplify::{Part, calls, parts, stmt_parts};
use std::cell::{Cell, OnceCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::rc::Rc;

/// Statements that may be copied to remove jumps. `DEOB_SPLIT_LIMIT` raises
/// it for functions whose shared code the default cannot flatten.
const SPLIT_LIMIT: usize = 20000;
const ROUNDS: usize = 60;
/// Statements that are few to copy, in any function.
const FEW: usize = 32;
/// Luau cannot parse code nested much deeper.
const DEEP: usize = 150;

// A copy budget raised for the automatic second lift, in statements.
// Per thread: files are lifted in parallel, and one file's raised retry
// must not leak its budget (or lose it) into another's.
thread_local! {
    static RAISED: Cell<usize> = const { Cell::new(0) };
}

/// The copy budget, in statements, from `DEOB_SPLIT_LIMIT`, a raised retry,
/// or the default.
fn split_limit() -> usize {
    env::var("DEOB_SPLIT_LIMIT")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
        .map_or(SPLIT_LIMIT.max(RAISED.with(Cell::get)), |value| {
            value.clamp(FEW, 200_000)
        })
}

/// Whether the copy budget was set by hand: then there is nothing to raise.
pub fn budget_is_tuned() -> bool {
    env::var_os("DEOB_SPLIT_LIMIT").is_some()
}

/// Gives the next lift a bigger copy budget, to lift what the default missed.
pub fn raise_budget() {
    RAISED.with(|raised| raised.set(20_000));
}

/// Puts the copy budget back to its default.
pub fn reset_budget() {
    RAISED.with(|raised| raised.set(0));
}

/// The places of the bits that are set.
fn ones(mut word: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        let bit = word.trailing_zeros() as usize;
        (word != 0).then(|| {
            word &= word - 1;
            bit
        })
    })
}

/// A set of block ids.
#[derive(Clone, Default)]
pub struct Set(Vec<u64>);

impl Set {
    pub fn new(bound: usize) -> Self {
        Self(vec![0; bound.div_ceil(64)])
    }

    /// False if the id was there.
    pub fn insert(&mut self, id: Id) -> bool {
        if id / 64 >= self.0.len() {
            self.0.resize(id / 64 + 1, 0);
        }
        let word = &mut self.0[id / 64];
        let before = *word;
        *word |= 1 << (id % 64);
        *word != before
    }

    fn remove(&mut self, id: Id) {
        self.0[id / 64] &= !(1 << (id % 64));
    }

    pub fn contains(&self, id: Id) -> bool {
        self.0
            .get(id / 64)
            .is_some_and(|word| word & 1 << (id % 64) != 0)
    }

    pub fn len(&self) -> usize {
        self.0.iter().map(|word| word.count_ones() as usize).sum()
    }

    pub fn iter(&self) -> impl Iterator<Item = Id> + '_ {
        let words = self.0.iter().enumerate();
        words.flat_map(|(at, &word)| ones(word).map(move |bit| at * 64 + bit))
    }

    fn intersects(&self, other: &Self) -> bool {
        self.0.iter().zip(&other.0).any(|(a, b)| a & b != 0)
    }

    fn within(&self, other: &Self) -> bool {
        self.0
            .iter()
            .enumerate()
            .all(|(at, word)| word & !other.0.get(at).copied().unwrap_or(0) == 0)
    }
}

/// The loop whose body is being structured.
struct Loop {
    head: Id,
    body: Rc<Set>,
    exit: Option<Id>,
    reach: OnceCell<Reach>,
}

/// What each block of a region reaches there, as a row of bits by place in
/// reverse post-order. A search for each branch would take a time that is
/// quadratic in the blocks, and a function may have tens of thousands.
struct Reach {
    /// The blocks in that order, and the place of each block.
    ids: Vec<Id>,
    places: Vec<u32>,
    width: usize,
    bits: Vec<u64>,
}

impl Reach {
    const NOWHERE: u32 = u32::MAX;
    /// Blocks that rows of 100 MB in all are enough for. No branch of a larger
    /// function meets again: `nested` writes it.
    const MOST: usize = 28_000;

    fn new(blocks: &Blocks, dominators: &Dominators, inside: Option<&Loop>) -> Self {
        let mut ids: Vec<Id> = match inside {
            // Not past the header or the exit.
            Some(this) => {
                let body = this.body.iter();
                body.filter(|&id| id != this.head && Some(id) != this.exit)
                    .collect()
            }
            None => blocks.iter().map(|(id, _)| id).collect(),
        };
        ids.retain(|&id| dominators.reached(id));
        ids.sort_unstable_by_key(|&id| dominators.rank(id));
        if ids.len() > Self::MOST {
            ids.clear();
        }
        let width = ids.len().div_ceil(64);
        let mut places = vec![Self::NOWHERE; blocks.bound()];
        for (place, &id) in (0..).zip(&ids) {
            places[id] = place;
        }
        let mut bits = vec![0; width * ids.len()];
        for at in 0..ids.len() {
            bits[at * width + at / 64] |= 1 << (at % 64);
        }
        // Again for the ways back in the loops inside.
        let mut is_changed = true;
        while is_changed {
            is_changed = false;
            for at in (0..ids.len()).rev() {
                for &next in &blocks[ids[at]].succ {
                    let next = places[next];
                    if next == Self::NOWHERE || next as usize == at {
                        continue;
                    }
                    let next = next as usize;
                    // Two rows of one vector.
                    let (low, high) = bits.split_at_mut(at.max(next) * width);
                    let low = &mut low[at.min(next) * width..][..width];
                    let high = &mut high[..width];
                    let (own, other) = if at < next { (low, high) } else { (high, low) };
                    let is_back = next < at;
                    for (own, other) in own.iter_mut().zip(other) {
                        is_changed |= is_back && *other & !*own != 0;
                        *own |= *other;
                    }
                }
            }
        }
        Self {
            ids,
            places,
            width,
            bits,
        }
    }

    fn row(&self, id: Id) -> &[u64] {
        match self.places[id] {
            Self::NOWHERE => &[],
            place => &self.bits[place as usize * self.width..][..self.width],
        }
    }

    /// The blocks that both reach, in order.
    fn common(&self, a: Id, b: Id) -> impl Iterator<Item = Id> + '_ {
        let words = self.row(a).iter().zip(self.row(b));
        words
            .enumerate()
            .flat_map(move |(at, (a, b))| ones(a & b).map(move |bit| self.ids[at * 64 + bit]))
    }
}

/// A jump the structurer could not express.
#[derive(Clone, Copy)]
enum Jump {
    /// Out of the loop with this header, but not to the loop's exit.
    Exit(Id),
    /// To a block that was emitted already.
    Shared(Id),
}

/// What one attempt found; the graph is rewritten from it.
struct Analysis {
    dominators: Dominators,
    post: Dominators,
    /// Natural loops, header and body, in order of discovery.
    bodies: Vec<(Id, Rc<Set>)>,
    jumps: Vec<Jump>,
    exits: HashMap<Id, Option<Id>>,
}

impl Analysis {
    fn body(&self, head: Id) -> Rc<Set> {
        let found = self.bodies.iter().find(|(id, _)| *id == head);
        Rc::clone(&found.expect("loop header").1)
    }

    fn post_dominator(&self, id: Id) -> Option<Id> {
        self.post.parent(id).filter(|&parent| parent != 0)
    }
}

struct Structurer<'a> {
    blocks: &'a Blocks,
    loops: &'a mut Loops,
    found: Analysis,
    heads: Set,
    emitted: Set,
    stub_follows: Set,
    fallbacks: usize,
    /// Of the whole function.
    reach: OnceCell<Reach>,
    debug: bool,
}

impl<'a> Structurer<'a> {
    fn new(entry: Id, blocks: &'a Blocks, loops: &'a mut Loops) -> Self {
        let bound = blocks.bound();
        let dominators =
            Dominators::new(entry, &cfg::successors(blocks), &cfg::predecessors(blocks));
        let mut latches: Vec<(Id, Vec<Id>)> = Vec::new();
        let mut index = HashMap::new();
        for (id, block) in blocks.iter().filter(|(id, _)| dominators.reached(*id)) {
            for &head in &block.succ {
                if dominators.dominates(head, id) {
                    let at = *index.entry(head).or_insert_with(|| {
                        latches.push((head, Vec::new()));
                        latches.len() - 1
                    });
                    latches[at].1.push(id);
                }
            }
        }
        let mut heads = Set::new(bound);
        let bodies = latches
            .into_iter()
            .map(|(head, mut stack)| {
                heads.insert(head);
                let mut body = Set::new(bound);
                body.insert(head);
                while let Some(id) = stack.pop() {
                    if body.insert(id) {
                        let preds = blocks[id].preds.iter().copied();
                        stack.extend(preds.filter(|&pred| dominators.reached(pred)));
                    }
                }
                (head, Rc::new(body))
            })
            .collect();
        Self {
            blocks,
            loops,
            found: Analysis {
                dominators,
                post: post_dominators(blocks),
                bodies,
                jumps: Vec::new(),
                exits: HashMap::new(),
            },
            heads,
            emitted: Set::new(bound),
            stub_follows: Set::default(),
            fallbacks: 0,
            reach: OnceCell::new(),
            debug: env::var_os("DEVIRT_DEBUG").is_some_and(|value| !value.is_empty()),
        }
    }

    /// Statements from `start` until `stop`, which is left out.
    fn region(&mut self, start: Id, stop: Option<Id>, inside: Option<&Loop>) -> Vec<Stmt> {
        let blocks = self.blocks;
        let mut out = Vec::new();
        let mut next = Some(start);
        let mut turns = 0;
        while let Some(cur) = next
            && next != stop
        {
            turns += 1;
            if turns > 100_000 {
                out.push(Stmt::Error("structuring did not terminate".to_owned()));
                return out;
            }
            if let Some(this) = inside {
                if cur == this.head {
                    out.push(Stmt::Continue);
                    return out;
                }
                if Some(cur) == this.exit {
                    out.push(Stmt::Break);
                    return out;
                }
                if !this.body.contains(cur) {
                    self.leave(cur, this, &mut out);
                    return out;
                }
            }
            if self.heads.contains(cur) {
                next = self.emit_loop(cur, &mut out);
                if matches!(out.last(), Some(Stmt::Loop(LoopKind::Forever, body)) if !breaks(body))
                {
                    return out;
                }
                continue;
            }
            if self.emitted.contains(cur) {
                if let Some(tail) = self.terminal_tail(cur, inside) {
                    out.extend(tail);
                } else {
                    self.jump(cur, Jump::Shared(cur), &mut out);
                }
                return out;
            }
            let block = &blocks[cur];
            if block.is_loop() {
                // Every path of its body leaves it: there is no loop to
                // structure. The state machine runs it as it is.
                out.push(Stmt::Error("for loop without back edge".to_owned()));
                self.fallbacks += 1;
                return out;
            }
            self.emitted.insert(cur);
            out.extend(block.stmts.iter().cloned());
            if block.kind == Kind::Goto {
                next = Some(block.succ[0]);
                continue;
            }
            let Some(cond) = &block.cond else {
                out.extend(end_stmt(block));
                return out;
            };

            let (then, other) = (block.succ[0], block.succ[1]);
            let mut join = self.found.post_dominator(cur);
            if let Some(this) = inside {
                if join.is_some_and(|join| {
                    !this.body.contains(join)
                        && (Some(join) != this.exit || self.stub_follows.contains(join))
                }) {
                    join = None;
                }
                if join == Some(this.head) {
                    let continues = then == this.head;
                    if (continues || other == this.head)
                        && stop.is_some_and(|stop| stop != this.head && this.body.contains(stop))
                    {
                        let (cond, rest) = if continues {
                            (Rc::clone(cond), other)
                        } else {
                            (negate(cond), then)
                        };
                        out.push(Stmt::If(cond, vec![Stmt::Continue], Vec::new()));
                        next = Some(rest);
                        continue;
                    }
                    join = self.common_join(then, other, inside).or(join);
                }
            }
            let Some(join) = join.or_else(|| self.common_join(then, other, inside)) else {
                let yes = self.region(then, stop, inside);
                if is_terminal(&yes) {
                    out.push(Stmt::If(Rc::clone(cond), yes, Vec::new()));
                    next = Some(other);
                    continue;
                }
                let no = self.region(other, stop, inside);
                if is_terminal(&no) {
                    out.push(Stmt::If(negate(cond), no, Vec::new()));
                    out.extend(yes);
                } else {
                    out.push(Stmt::If(Rc::clone(cond), yes, no));
                }
                return out;
            };
            let yes = self.region(then, Some(join), inside);
            let no = self.region(other, Some(join), inside);
            out.push(Stmt::If(Rc::clone(cond), yes, no));
            next = Some(join);
        }
        out
    }

    /// Continues at a block outside the loop that is not the loop's exit.
    fn leave(&mut self, cur: Id, this: &Loop, out: &mut Vec<Stmt>) {
        if let Some(tail) = self.terminal_tail(cur, Some(this)) {
            out.extend(tail);
        } else if self.same_as_exit(cur, this.exit) {
            out.push(Stmt::Break);
        } else if self.is_breaking_region(cur, this) {
            out.extend(self.region(cur, this.exit, None));
            out.push(Stmt::Break);
        } else if self.is_returning_region(cur, &this.body) {
            out.extend(self.region(cur, None, None));
        } else {
            self.jump(cur, Jump::Exit(this.head), out);
        }
    }

    fn jump(&mut self, target: Id, jump: Jump, out: &mut Vec<Stmt>) {
        if self.debug {
            let block = &self.blocks[target];
            let why = match jump {
                Jump::Exit(head) => format!("leaves loop {head}"),
                Jump::Shared(_) => "already emitted".to_owned(),
            };
            progress!(
                "[goto] block {target}: {why}; kind {:?} succ {:?} preds {:?}, {} stmts, origin {}",
                block.kind,
                block.succ,
                block.preds,
                block.stmts.len(),
                block.origin
            );
        }
        out.push(Stmt::Goto(target));
        self.found.jumps.push(jump);
        self.fallbacks += 1;
    }

    /// Emits the loop at `head`; gives the block that follows it.
    fn emit_loop(&mut self, head: Id, out: &mut Vec<Stmt>) -> Option<Id> {
        let blocks = self.blocks;
        let body = self.found.body(head);
        let mut exits = Vec::new();
        for id in body.iter() {
            for &next in &blocks[id].succ {
                if !body.contains(next) && !exits.contains(&next) {
                    exits.push(next);
                }
            }
        }
        let mut exit = exits.first().copied();
        if exits.len() > 1 {
            let mut post = self.found.post_dominator(head);
            while let Some(id) = post
                && body.contains(id)
            {
                post = self.found.post_dominator(id);
            }
            let chosen = post.filter(|id| exits.contains(id)).or_else(|| {
                let ranks = &self.found.dominators;
                exits.iter().copied().min_by_key(|&id| ranks.rank(id))
            });
            exit = chosen.map(|chosen| self.stub_follow(chosen, &exits, &body));
        }
        self.emitted.insert(head);
        let block = &blocks[head];
        if block.is_loop() {
            exit = Some(block.succ[1]);
        }
        self.found.exits.insert(head, exit);
        let this = Loop {
            head,
            body,
            exit,
            reach: OnceCell::new(),
        };
        if block.is_loop() {
            let inner = self.region(block.succ[0], None, Some(&this));
            let kind = if block.kind == Kind::For {
                LoopKind::For(Rc::clone(&block.vars[0]), block.header)
            } else {
                LoopKind::ForIn(block.vars.clone(), block.header)
            };
            out.push(Stmt::Loop(kind, inner));
            return exit;
        }
        let mut inner = block.stmts.clone();
        if block.kind == Kind::Goto {
            inner.extend(self.region(block.succ[0], None, Some(&this)));
        } else if let Some(cond) = &block.cond {
            let (then, other) = (block.succ[0], block.succ[1]);
            let join = self
                .found
                .post_dominator(head)
                .filter(|&join| this.body.contains(join))
                .or_else(|| self.common_join(then, other, Some(&this)));
            let yes = self.region(then, join, Some(&this));
            let no = self.region(other, join, Some(&this));
            inner.push(Stmt::If(Rc::clone(cond), yes, no));
            if let Some(join) = join {
                inner.extend(self.region(join, None, Some(&this)));
            }
        } else {
            inner.extend(end_stmt(block));
        }
        out.push(Stmt::Loop(LoopKind::Forever, inner));
        exit
    }

    /// A short straight block entered only from the loop.
    fn is_exit_stub(&self, id: Id, body: &Set) -> bool {
        let block = &self.blocks[id];
        block.kind == Kind::Goto
            && !self.heads.contains(id)
            && block.stmts.len() <= 12
            && block.preds.iter().all(|&pred| body.contains(pred))
    }

    /// Exits that run a few statements each and then meet in one block: that
    /// block follows the loop, and every stub becomes `statements; break`.
    fn stub_follow(&mut self, exit: Id, exits: &[Id], body: &Set) -> Id {
        if !self.is_exit_stub(exit, body) {
            return exit;
        }
        let follow = self.blocks[exit].succ[0];
        let meets = exits.iter().any(|&id| {
            id == follow
                || id != exit && self.is_exit_stub(id, body) && self.blocks[id].succ[0] == follow
        });
        if body.contains(follow) || self.heads.contains(follow) || !meets {
            return exit;
        }
        self.stub_follows.insert(follow);
        follow
    }

    /// The first block not emitted yet that both sides of a branch reach, in
    /// the loop without passing its header or exit.
    fn common_join(&self, then: Id, other: Id, inside: Option<&Loop>) -> Option<Id> {
        let reach = inside
            .map_or(&self.reach, |this| &this.reach)
            .get_or_init(|| Reach::new(self.blocks, &self.found.dominators, inside));
        let mut common = reach.common(then, other);
        let join = common.find(|&id| !self.emitted.contains(id))?;
        // Not in the middle of a loop that one of the sides is outside of.
        let separate = self.found.bodies.iter().any(|(head, body)| {
            body.contains(join)
                && *head != join
                && inside.is_none_or(|this| this.head != *head)
                && !(body.contains(then) && body.contains(other))
        });
        (!separate).then_some(join)
    }

    /// Both jump to the same block after the same statements.
    fn same_as_exit(&self, cur: Id, exit: Option<Id>) -> bool {
        let Some(exit) = exit.filter(|&exit| exit != cur) else {
            return false;
        };
        let (a, b) = (&self.blocks[cur], &self.blocks[exit]);
        if a.kind != Kind::Goto
            || b.kind != Kind::Goto
            || a.succ != b.succ
            || a.stmts.len() != b.stmts.len()
        {
            return false;
        }
        let names = HashMap::new();
        let mut renderer = Renderer::new(&names, self.loops);
        a.stmts
            .iter()
            .zip(&b.stmts)
            .all(|(a, b)| renderer.stmt(a, "") == renderer.stmt(b, ""))
    }

    /// Everything from `cur` to the loop's exit is new, in no other loop, and
    /// entered only from the loop.
    fn is_breaking_region(&self, cur: Id, this: &Loop) -> bool {
        if this.exit.is_none() {
            return false;
        }
        let mut seen = HashSet::new();
        let mut stack = vec![cur];
        while let Some(id) = stack.pop() {
            if Some(id) == this.exit || !seen.insert(id) {
                continue;
            }
            let block = &self.blocks[id];
            let mut bodies = self.found.bodies.iter();
            if seen.len() > 40
                || self.emitted.contains(id)
                || this.body.contains(id)
                || !matches!(block.kind, Kind::Goto | Kind::Cond)
                || bodies.any(|(_, body)| body.contains(id) && !body.contains(this.head))
            {
                return false;
            }
            stack.extend(&block.succ);
        }
        self.entered_only_from(&seen, &this.body)
    }

    fn entered_only_from(&self, region: &HashSet<Id>, body: &Set) -> bool {
        region.iter().all(|&id| {
            let mut preds = self.blocks[id].preds.iter();
            preds.all(|pred| region.contains(pred) || body.contains(*pred))
        })
    }

    /// Everything reachable from `cur` is new, entered only from the loop,
    /// and always ends in a return or an error.
    fn is_returning_region(&self, cur: Id, body: &Set) -> bool {
        let mut seen = HashSet::new();
        let mut region = Set::new(self.blocks.bound());
        let mut stack = vec![cur];
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            region.insert(id);
            if seen.len() > 400 || self.emitted.contains(id) {
                return false;
            }
            stack.extend(&self.blocks[id].succ);
        }
        self.entered_only_from(&seen, body)
            && self.found.bodies.iter().all(|(head, body)| {
                if region.contains(*head) {
                    body.within(&region)
                } else {
                    !body.intersects(&region)
                }
            })
    }

    /// A copy of the code from `start` if it runs straight into a return or
    /// an error, or to the header (continue) or exit (break) of the loop.
    fn terminal_tail(&mut self, start: Id, inside: Option<&Loop>) -> Option<Vec<Stmt>> {
        let mut out = Vec::new();
        let mut seen = Vec::new();
        let mut cur = start;
        loop {
            if let Some(this) = inside
                && !seen.is_empty()
            {
                if cur == this.head {
                    out.push(Stmt::Continue);
                    return Some(out);
                }
                if Some(cur) == this.exit {
                    out.push(Stmt::Break);
                    return Some(out);
                }
            }
            if seen.contains(&cur) || self.heads.contains(cur) {
                return None;
            }
            seen.push(cur);
            let block = &self.blocks[cur];
            if out.len() + block.stmts.len() > 40 {
                return None;
            }
            for stmt in &block.stmts {
                out.push(copy_stmt(stmt, self.loops, &mut HashMap::new()));
            }
            if block.kind != Kind::Goto {
                out.push(end_stmt(block)?);
                return Some(out);
            }
            cur = block.succ[0];
        }
    }
}

/// How a block that leaves the function ends.
pub fn end_stmt(block: &Block) -> Option<Stmt> {
    match block.kind {
        Kind::Return => Some(Stmt::Return(block.values.clone())),
        Kind::Error => Some(Stmt::Error(block.error.clone())),
        Kind::Crash => Some(Stmt::Crash),
        _ => None,
    }
}

/// Post-dominators, with block 0 after every end. Code that never ends is
/// tied to it too.
fn post_dominators(blocks: &Blocks) -> Dominators {
    let bound = blocks.bound();
    let mut back: Vec<Vec<Id>> = vec![Vec::new(); bound];
    let mut forward: Vec<Vec<Id>> = vec![Vec::new(); bound];
    let mut reached = Set::new(bound);
    let mut stack = Vec::new();
    for (id, block) in blocks.iter() {
        back[id].clone_from(&block.preds);
        forward[id].clone_from(&block.succ);
        if block.succ.is_empty() {
            stack.push(id);
        }
    }
    let mut ends = stack.clone();
    while let Some(id) = stack.pop() {
        if reached.insert(id) {
            stack.extend(&blocks[id].preds);
        }
    }
    ends.extend(
        blocks
            .iter()
            .map(|(id, _)| id)
            .filter(|&id| !reached.contains(id)),
    );
    for &id in &ends {
        forward[id].push(0);
    }
    back[0] = ends;
    let rows = |edges: &[Vec<Id>]| Rows::new(edges.iter().map(Vec::as_slice));
    Dominators::new(0, &rows(&back), &rows(&forward))
}

pub struct Structured {
    pub body: Vec<Stmt>,
    /// Jumps left in the body.
    pub fallbacks: usize,
}

/// Structures a function. Copies of shared code read best while they are few;
/// variables that say where to go on do when they are not, and a state machine
/// is what is left if neither gives code that Luau can parse. `own` gets the
/// names of new variables.
pub fn run(function: &mut Function, own: &mut HashSet<Name>) -> Structured {
    let budget = split_limit();
    let first = (function.entry, function.blocks.clone());
    let loops = function.loops.clone();
    let before = size(&first.1);
    let limit = budget.min(before / 2 + FEW);

    let mut copied = with_copies(function, limit);
    let is_good = copied.is_good();
    if is_good && size(&function.blocks) <= before + before / 8 + FEW / 4 {
        own.extend(copied.names);
        return copied.structured;
    }
    let mut own_loops = loops.clone();
    let is_shorter =
        |body: &[Stmt]| !is_good || length(body) * 5 / 4 < length(&copied.structured.body);
    let mut other = nested(&first, &mut own_loops).filter(|(body, _)| is_shorter(body));
    if other.is_none() && !is_good {
        // More copies may still do.
        (function.entry, function.blocks) = first.clone();
        function.loops.clone_from(&loops);
        copied = with_copies(function, budget);
        if !copied.is_good() {
            own_loops.clone_from(&loops);
            other = state_machine(first.0, &first.1, &own_loops);
        }
    }
    let Some((body, names)) = other else {
        own.extend(copied.names);
        return copied.structured;
    };
    function.loops = own_loops;
    own.extend(names);
    Structured { body, fallbacks: 0 }
}

fn size(blocks: &Blocks) -> usize {
    blocks.iter().map(|(_, block)| block_size(block)).sum()
}

fn block_size(block: &Block) -> usize {
    let end = block
        .values
        .iter()
        .flat_map(parts)
        .map(lines)
        .sum::<usize>();
    block.stmts.iter().map(weight).sum::<usize>() + end + 1
}

/// The lines of the functions in an expression.
fn lines(part: Part<'_>) -> usize {
    let mut count = 0;
    part.walk(&mut |node| {
        if let Some(Expr::Func(function)) = node.expr().map(|expr| &**expr) {
            count += function.lines.len();
        }
    });
    count
}

/// About how many lines a statement is without those that it nests.
pub fn weight(stmt: &Stmt) -> usize {
    // The header of a loop is not in it.
    if matches!(stmt, Stmt::Loop(..) | Stmt::ForPrep(_)) {
        return 1;
    }
    1 + stmt_parts(stmt, &Vec::new())
        .into_iter()
        .map(lines)
        .sum::<usize>()
}

/// The same with what is nested.
fn length(stmts: &[Stmt]) -> usize {
    let nested = |stmt| super::variables::nested(stmt).into_iter();
    let one = |stmt| weight(stmt) + nested(stmt).map(|stmts| length(stmts)).sum::<usize>();
    stmts.iter().map(one).sum()
}

struct Copied {
    structured: Structured,
    names: Vec<Name>,
}

impl Copied {
    fn is_good(&self) -> bool {
        self.structured.fallbacks == 0 && !is_deep(&self.structured.body, DEEP)
    }
}

/// Rewrites the graph until no jump is left:
/// - loops entered at several blocks are split first;
/// - ways that end with the same test meet before it;
/// - jumps out of a loop to other places than its exit set a selector, and
///   one dispatch after the loop picks the target;
/// - code shared by paths that stay apart is copied, about `limit` statements.
fn with_copies(function: &mut Function, limit: usize) -> Copied {
    let Function {
        entry,
        blocks,
        loops,
        ..
    } = function;
    make_reducible(*entry, blocks, loops, size(blocks) + 50 * limit);
    let mut copied = 0;
    let mut names: Vec<Name> = Vec::new();
    let mut structured = Structured {
        body: Vec::new(),
        fallbacks: 0,
    };
    for _ in 0..ROUNDS {
        let mut structurer = Structurer::new(*entry, blocks, loops);
        structured.body = structurer.region(*entry, None, None);
        structured.fallbacks = structurer.fallbacks;
        let found = structurer.found;
        if found.jumps.is_empty() {
            break;
        }
        if join_tests(blocks, loops, &found) {
            continue;
        }
        let exit = found.jumps.iter().find_map(|jump| match jump {
            Jump::Exit(head) if found.exits.contains_key(head) => Some(*head),
            _ => None,
        });
        if let Some(head) = exit {
            let name: Name = match names.len() {
                0 => "exitTo".into(),
                count => format!("exitTo{}", count + 1).into(),
            };
            names.push(Rc::clone(&name));
            *entry = unify_exits(*entry, blocks, &found, head, &name);
            continue;
        }
        let before = copied;
        for jump in &found.jumps {
            if let Jump::Shared(id) = *jump
                && copied < limit
            {
                copied += split_shared(blocks, loops, id, &found, limit);
            }
        }
        if copied == before {
            break;
        }
    }
    Copied { structured, names }
}

/// Nested statements with variables for the jumps that do not nest.
fn nested((entry, blocks): &(Id, Blocks), loops: &mut Loops) -> Option<(Vec<Stmt>, Vec<Name>)> {
    let (mut entry, first) = (*entry, blocks);
    let mut blocks = first.clone();
    let limit = size(&blocks) * 3 / 2 + 50;
    make_reducible(entry, &mut blocks, loops, limit);
    let mut names = Vec::new();
    if size(&blocks) > limit {
        blocks = first.clone();
        entry = join_entries(entry, &mut blocks, &mut names);
    }
    for _ in 0..ROUNDS {
        let found = Structurer::new(entry, &blocks, loops).found;
        if !join_tests(&mut blocks, loops, &found) {
            break;
        }
    }
    copy_ends(entry, &mut blocks);
    let (mut body, more) = nest::run(entry, &blocks, loops)?;
    if is_deep(&body, DEEP) {
        unwind(&mut body, DEEP / 2);
    }
    if is_deep(&body, DEEP) {
        return None;
    }
    names.extend(more);
    Some((body, names))
}

/// Are there more than `limit` statements around the innermost one? Sides that
/// `flow::flatten` takes out do not count, and an `elseif` counts for little.
pub fn is_deep(stmts: &[Stmt], limit: usize) -> bool {
    fn exceeds(stmts: &[Stmt], steps: usize) -> bool {
        let takes = |inner: &[Stmt], count: usize| {
            steps
                .checked_sub(count)
                .is_none_or(|left| exceeds(inner, left))
        };
        stmts.iter().any(|stmt| match stmt {
            Stmt::If(_, then, other) => {
                takes(then, LEVEL)
                    || takes(
                        other,
                        match &other[..] {
                            [] => 0,
                            _ if is_terminal(then) => 0,
                            [Stmt::If(..)] => 1,
                            _ => LEVEL,
                        },
                    )
            }
            _ => super::variables::nested(stmt)
                .into_iter()
                .any(|inner| takes(inner, LEVEL)),
        })
    }
    const LEVEL: usize = 4;
    exceeds(stmts, limit * LEVEL)
}

/// Writes tests in tests that are deeper than `limit` one after the other, in
/// a loop that runs once: `if a then x if b then y end end` as `while true do
/// if not a then break end x if not b then break end y break end`.
pub fn unwind(stmts: &mut [Stmt], limit: usize) {
    for stmt in stmts {
        let one = std::slice::from_ref(stmt);
        if !is_deep(one, limit) {
            continue;
        }
        if matches!(stmt, Stmt::If(..)) && !leaves(one) {
            let mut body = Vec::new();
            let mut last = Some(std::mem::replace(stmt, Stmt::Break));
            while let Some(Stmt::If(cond, then, other)) = last {
                // The deeper side goes on.
                let is_then = other.is_empty()
                    || [limit, limit / 8, 1]
                        .iter()
                        .any(|&limit| is_deep(&then, limit) && !is_deep(&other, limit));
                let (cond, mut side, mut rest) = if is_then {
                    (negate(&cond), other, then)
                } else {
                    (cond, then, other)
                };
                let goes_on = !is_terminal(&side);
                unwind(&mut side, limit);
                if goes_on {
                    side.push(Stmt::Break);
                }
                body.push(Stmt::If(cond, side, Vec::new()));
                last = rest.pop();
                unwind(&mut rest, limit);
                body.append(&mut rest);
            }
            let mut end = Vec::from_iter(last);
            unwind(&mut end, limit);
            body.append(&mut end);
            if !is_terminal(&body) {
                body.push(Stmt::Break);
            }
            *stmt = Stmt::Loop(LoopKind::Forever, body);
        } else {
            for inner in super::variables::nested_mut(stmt) {
                unwind(inner, limit);
            }
        }
    }
}

/// Is there a `break` or `continue` of a loop around these statements?
fn leaves(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Break | Stmt::Continue | Stmt::Goto(_) => true,
        Stmt::If(_, then, other) => leaves(then) || leaves(other),
        _ => false,
    })
}

/// Gives every way to a short end (`return x`) its own.
fn copy_ends(entry: Id, blocks: &mut Blocks) {
    for id in blocks.ids() {
        let block = &blocks[id];
        let ways = block.preds.clone();
        if id == entry
            || !block.succ.is_empty()
            || ways.len() < 2
            || block_size(block) > 3
            || (block_size(block) - 1) * ways.len() > 12
        {
            continue;
        }
        for &pred in &ways[1..] {
            let copy = blocks[id].clone();
            let copy = blocks.add(copy);
            redirect(&mut blocks[pred], id, copy);
        }
    }
    blocks.recompute_preds();
}

/// Paths that end with the same test, which leads to the same places, share
/// one: Luraph writes a test after a branch once for each side. False if there
/// is none.
fn join_tests(blocks: &mut Blocks, loops: &Loops, found: &Analysis) -> bool {
    let names = HashMap::new();
    let mut renderer = Renderer::new(&names, loops);
    let mut tests: BTreeMap<(String, Vec<Id>, Vec<Id>), Vec<Id>> = BTreeMap::new();
    for (id, block) in blocks.iter() {
        if block.kind == Kind::Cond
            && let Some(cond) = &block.cond
        {
            let bodies = found.bodies.iter();
            let mut around: Vec<Id> = bodies
                .filter(|(_, body)| body.contains(id))
                .map(|(head, _)| *head)
                .collect();
            around.sort_unstable();
            let key = (renderer.expr(cond, 0), block.succ.clone(), around);
            tests.entry(key).or_default().push(id);
        }
    }
    let mut is_changed = false;
    for same in tests.into_values().filter(|same| same.len() > 1) {
        // One that is only a test already does for the others.
        let bare = same.iter().copied().find(|&id| blocks[id].stmts.is_empty());
        let shared = bare.unwrap_or_else(|| {
            let mut test = blocks[same[0]].clone();
            test.stmts.clear();
            blocks.add(test)
        });
        for id in same.into_iter().filter(|&id| id != shared) {
            let block = &mut blocks[id];
            block.kind = Kind::Goto;
            block.cond = None;
            block.succ = vec![shared];
            is_changed = true;
        }
    }
    if is_changed {
        blocks.recompute_preds();
    }
    is_changed
}

fn split_shared(
    blocks: &mut Blocks,
    loops: &mut Loops,
    id: Id,
    found: &Analysis,
    limit: usize,
) -> usize {
    let size = split_node(blocks, loops, id, found, blocks[id].preds.clone(), limit);
    if size != 0 {
        return size;
    }
    // Entered once: the loop around it is what the paths share.
    let mut around: Vec<_> = found
        .bodies
        .iter()
        .filter(|(_, body)| body.contains(id))
        .collect();
    around.sort_by_key(|(_, body)| body.len());
    for (head, body) in around {
        let mut preds = blocks[*head].preds.clone();
        preds.retain(|&pred| !body.contains(pred));
        let size = split_node(blocks, loops, *head, found, preds, limit);
        if size != 0 {
            return size;
        }
    }
    0
}

/// Always correct: a loop that runs one block at a time (`if state == 1 then
/// ...`). A `for` header is a state that asks a stepper for the next turn.
/// None if a header's evaluation is not in the function's blocks.
fn state_machine(entry: Id, blocks: &Blocks, loops: &Loops) -> Option<(Vec<Stmt>, Vec<Name>)> {
    let order = cfg::order(entry, blocks);
    let numbers: HashMap<_, _> = order.iter().zip(1i64..).map(|(&id, n)| (id, n)).collect();
    let goto = |id: Id| vec![set("state", int(numbers[&id]))];
    let mut names: Vec<Name> = vec!["state".into()];
    let mut steppers = HashMap::new();
    for &id in &order {
        let block = &blocks[id];
        if block.is_loop() {
            let count = steppers.len() + 1;
            let step: Name = format!("stateLoop{count}").into();
            let more: Name = format!("stateMore{count}").into();
            names.extend([Rc::clone(&step), Rc::clone(&more)]);
            let variables = block.vars.iter();
            names.extend(variables.filter_map(|variable| variable.local().cloned()));
            let generic = block.kind == Kind::ForIn;
            steppers.insert(block.header, (step, more, generic, block.vars.len()));
        }
    }
    let mut started = HashSet::new();
    let mut start = |stmt: &Stmt| {
        if let Stmt::ForPrep(header) = stmt
            && let Some((step, _, generic, count)) = steppers.get(header)
        {
            started.insert(*header);
            let stepper = Expr::Stepper(*generic, *count, loops[*header].clone());
            return set(step, Rc::new(stepper));
        }
        stmt.clone()
    };
    let mut cases = Vec::new();
    for &id in &order {
        let block = &blocks[id];
        let mut out: Vec<_> = block.stmts.iter().map(&mut start).collect();
        match block.kind {
            Kind::For | Kind::ForIn => {
                let (step, more, ..) = &steppers[&block.header];
                let call = Rc::new(Expr::Call(local(step), Multi::default()));
                let mut targets = vec![local(more)];
                targets.extend(block.vars.iter().cloned());
                let values = Multi {
                    items: Vec::new(),
                    tail: Some(Tail::Call(call)),
                };
                out.push(Stmt::Assign(Assign::new(targets, values)));
                out.push(Stmt::If(
                    local(more),
                    goto(block.succ[0]),
                    goto(block.succ[1]),
                ));
            }
            Kind::Goto => out.extend(goto(block.succ[0])),
            Kind::Cond => {
                let cond = block.cond.clone().expect("branch condition");
                out.push(Stmt::If(cond, goto(block.succ[0]), goto(block.succ[1])));
            }
            // A dead path: falling through would repeat the state forever.
            Kind::End => out.push(Stmt::Return(None)),
            _ => out.extend(end_stmt(block)),
        }
        cases.push((numbers[&id], out));
    }
    if started.len() != steppers.len() {
        return None;
    }
    let body = vec![
        set("state", int(1)),
        Stmt::Loop(LoopKind::Forever, dispatch(cases)),
    ];
    Some((body, names))
}

/// Picks the code of the current state. An `elseif` chain nests a level per
/// state, and Luau does not compile long ones: halves the range first.
fn dispatch(mut cases: Vec<(i64, Vec<Stmt>)>) -> Vec<Stmt> {
    let test = |op, number| bin(op, local("state"), int(number));
    if cases.len() <= 16 {
        let mut chain = Vec::new();
        for (number, out) in cases.into_iter().rev() {
            chain = vec![Stmt::If(test(Op::Eq, number), out, chain)];
        }
        return chain;
    }
    let upper = cases.split_off(cases.len() / 2);
    let middle = upper[0].0;
    vec![Stmt::If(
        test(Op::Lt, middle),
        dispatch(cases),
        dispatch(upper),
    )]
}

pub fn set(name: &str, value: E) -> Stmt {
    Stmt::assign(local(name), value)
}

// ---- graph rewriting

/// Strongly connected components of the graph on `nodes` (Tarjan).
fn components(nodes: &[Id], blocks: &Blocks) -> Vec<Vec<Id>> {
    const NEW: u32 = u32::MAX;
    let bound = blocks.bound();
    let mut inside = Set::new(bound);
    for &id in nodes {
        inside.insert(id);
    }
    let mut index = vec![NEW; bound];
    let mut low = vec![NEW; bound];
    let mut pending = Set::new(bound);
    let (mut stack, mut out) = (Vec::new(), Vec::new());
    let mut count = 0;
    for &root in nodes {
        if index[root] != NEW {
            continue;
        }
        let mut work = vec![(root, 0)];
        while let Some((id, next)) = work.last_mut() {
            let id = *id;
            if index[id] == NEW {
                index[id] = count;
                low[id] = count;
                count += 1;
                stack.push(id);
                pending.insert(id);
            }
            if let Some(&target) = blocks[id].succ.get(*next) {
                *next += 1;
                if !inside.contains(target) {
                    continue;
                }
                if index[target] == NEW {
                    work.push((target, 0));
                } else if pending.contains(target) {
                    low[id] = low[id].min(index[target]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[id]);
            }
            if low[id] == index[id] {
                let at = stack.iter().rposition(|&other| other == id).unwrap();
                let component = stack.split_off(at);
                for &member in &component {
                    pending.remove(member);
                }
                out.push(component);
            }
        }
    }
    out
}

/// Splits nodes until every loop is entered at one block only: of several
/// entries, the first is the header, and what the next one reaches before
/// the header is copied for the edges from outside.
fn make_reducible(entry: Id, blocks: &mut Blocks, loops: &mut Loops, limit: usize) {
    for _ in 0..200 {
        let order = cfg::order(entry, blocks);
        let mut ranks = vec![usize::MAX; blocks.bound()];
        for (rank, &id) in order.iter().enumerate() {
            ranks[id] = rank;
        }
        if !split_irreducible(entry, blocks, loops, &order, &ranks) {
            return;
        }
        if size(blocks) > limit {
            return;
        }
    }
}

/// The first loop among `nodes` with more than one entry: its blocks and its
/// entries, both sorted by rank as `nodes` are.
fn several_entries(
    entry: Id,
    blocks: &Blocks,
    nodes: &[Id],
    ranks: &[usize],
) -> Option<(Set, Vec<Id>)> {
    for mut component in components(nodes, blocks) {
        if component.len() == 1 {
            continue;
        }
        component.sort_by_key(|&id| ranks[id]);
        let mut members = Set::new(blocks.bound());
        for &id in &component {
            members.insert(id);
        }
        let is_entry =
            |id: Id| id == entry || blocks[id].preds.iter().any(|&pred| !members.contains(pred));
        let entries: Vec<Id> = component
            .iter()
            .copied()
            .filter(|&id| is_entry(id))
            .collect();
        match entries[..] {
            [] => {}
            [head] => {
                component.retain(|&id| id != head);
                let inner = several_entries(entry, blocks, &component, ranks);
                if inner.is_some() {
                    return inner;
                }
            }
            _ => return Some((members, entries)),
        }
    }
    None
}

/// Splits one loop among `nodes`, which are sorted by rank.
fn split_irreducible(
    entry: Id,
    blocks: &mut Blocks,
    loops: &mut Loops,
    nodes: &[Id],
    ranks: &[usize],
) -> bool {
    let Some((members, entries)) = several_entries(entry, blocks, nodes, ranks) else {
        return false;
    };
    let (head, second) = (entries[0], entries[1]);
    let mut region = Vec::new();
    let mut taken = Set::new(blocks.bound());
    let mut stack = vec![second];
    while let Some(id) = stack.pop() {
        if id != head && members.contains(id) && taken.insert(id) {
            region.push(id);
            stack.extend(&blocks[id].succ);
        }
    }
    let copies = copy_region(blocks, loops, &region);
    for pred in blocks[second].preds.clone() {
        if !members.contains(pred) {
            redirect(&mut blocks[pred], second, copies[&second]);
        }
    }
    blocks.recompute_preds();
    true
}

/// Gives every loop one entry without copies: a variable says at which block
/// it goes on, and one place tests it. The new entry of the function.
fn join_entries(mut entry: Id, blocks: &mut Blocks, names: &mut Vec<Name>) -> Id {
    for count in 1..=ROUNDS {
        let order = cfg::order(entry, blocks);
        let mut ranks = vec![usize::MAX; blocks.bound()];
        for (rank, &id) in order.iter().enumerate() {
            ranks[id] = rank;
        }
        let Some((members, entries)) = several_entries(entry, blocks, &order, &ranks) else {
            break;
        };
        let name: Name = format!("startAt{count}").into();
        let origin = Rc::clone(&blocks[entry].origin);
        let ids = blocks.ids();
        let mut tests: Vec<Id> = Vec::new();
        for (number, &target) in (1i64..).zip(&entries[1..]) {
            let mut test = Block::new(Rc::clone(&origin));
            test.kind = Kind::Cond;
            test.cond = Some(bin(Op::Eq, local(&name), int(number)));
            test.succ = vec![target, entries[0]];
            let test = blocks.add(test);
            if let Some(&last) = tests.last() {
                blocks[last].succ[1] = test;
            }
            tests.push(test);
        }
        for (number, &target) in (0i64..).zip(&entries) {
            // The ways in stay apart from those that go round.
            for is_inside in [false, true] {
                let mut stub = Block::new(Rc::clone(&origin));
                stub.stmts = vec![set(&name, int(number))];
                stub.succ = vec![tests[0]];
                let stub = blocks.add(stub);
                for &id in ids.iter().filter(|&&id| members.contains(id) == is_inside) {
                    redirect(&mut blocks[id], target, stub);
                }
                if entry == target && !is_inside {
                    entry = stub;
                }
            }
        }
        names.push(name);
        blocks.recompute_preds();
    }
    entry
}

fn redirect(block: &mut Block, from: Id, to: Id) {
    for next in &mut block.succ {
        if *next == from {
            *next = to;
        }
    }
}

/// Copies a statement. `headers` maps the loop headers copied with it.
fn copy_stmt(stmt: &Stmt, loops: &mut Loops, headers: &mut HashMap<Id, Id>) -> Stmt {
    match stmt {
        Stmt::ForPrep(header) => Stmt::ForPrep(copy_header(*header, loops, headers)),
        _ => stmt.clone(),
    }
}

fn copy_header(header: Id, loops: &mut Loops, headers: &mut HashMap<Id, Id>) -> Id {
    *headers.entry(header).or_insert_with(|| {
        loops.push(loops[header].clone());
        loops.len() - 1
    })
}

/// Copies blocks: edges among them go to the copies, others stay.
fn copy_region(blocks: &mut Blocks, loops: &mut Loops, region: &[Id]) -> HashMap<Id, Id> {
    let mut copies = HashMap::new();
    for &id in region {
        let copy = blocks[id].clone();
        copies.insert(id, blocks.add(copy));
    }
    let mut headers = HashMap::new();
    for id in region {
        let block = &mut blocks[copies[id]];
        for stmt in &mut block.stmts {
            *stmt = copy_stmt(stmt, loops, &mut headers);
        }
        if block.is_loop() {
            block.header = copy_header(block.header, loops, &mut headers);
        }
        for next in &mut block.succ {
            *next = copies.get(next).copied().unwrap_or(*next);
        }
    }
    copies
}

/// Gives a loop a single exit: every other exit sets `name` to its number,
/// and a dispatch after the loop goes there. `name` is reset before the loop,
/// so that a value of an earlier run never picks an exit. The new entry.
fn unify_exits(entry: Id, blocks: &mut Blocks, found: &Analysis, head: Id, name: &Name) -> Id {
    let body = found.body(head);
    let mut members: Vec<_> = body.iter().collect();
    members.sort_by_key(|&id| found.dominators.rank(id));
    let mut main = found.exits[&head];
    let mut others = Vec::new();
    for &id in &members {
        for &next in &blocks[id].succ {
            if !body.contains(next) && Some(next) != main && !others.contains(&next) {
                others.push(next);
            }
        }
    }
    if main.is_none() {
        main = others.pop();
    }
    let Some(main) = main else {
        return entry;
    };
    let origin = Rc::clone(&blocks[head].origin);
    let new = |succ, stmts| {
        let mut block = Block::new(Rc::clone(&origin));
        block.succ = succ;
        block.stmts = stmts;
        block
    };
    let mut tests = Vec::new();
    for (number, &target) in (1i64..).zip(&others) {
        let mut test = new(vec![target, main], Vec::new());
        test.kind = Kind::Cond;
        test.cond = Some(bin(Op::Eq, local(name), int(number)));
        tests.push(blocks.add(test));
    }
    for pair in tests.windows(2) {
        blocks[pair[0]].succ[1] = pair[1];
    }
    let dispatch = tests.first().copied().unwrap_or(main);
    let mut stubs = HashMap::from([(main, dispatch)]);
    for (number, &target) in (1i64..).zip(&others) {
        let stub = new(vec![dispatch], vec![set(name, int(number))]);
        stubs.insert(target, blocks.add(stub));
    }
    for &id in &members {
        for next in &mut blocks[id].succ {
            if !body.contains(*next) {
                *next = stubs.get(next).copied().unwrap_or(*next);
            }
        }
    }
    let reset = blocks.add(new(vec![head], vec![set(name, nil())]));
    for pred in blocks[head].preds.clone() {
        if !body.contains(pred) {
            redirect(&mut blocks[pred], head, reset);
        }
    }
    blocks.recompute_preds();
    if head == entry { reset } else { entry }
}

/// Copies the region that `id` heads for each of `from` but the first. The
/// region is what the block dominates up to where the paths that share it
/// meet again, so that a copy keeps its joins. Gives the statements copied.
fn split_node(
    blocks: &mut Blocks,
    loops: &mut Loops,
    id: Id,
    found: &Analysis,
    from: Vec<Id>,
    limit: usize,
) -> usize {
    let mut preds: Vec<Id> = Vec::new();
    for pred in from {
        if pred != id && !preds.contains(&pred) {
            preds.push(pred);
        }
    }
    if preds.len() < 2 {
        return 0;
    }
    preds.sort_by_key(|&pred| found.dominators.rank(pred));
    let fork = found.dominators.parent(id).filter(|&fork| fork != id);
    let stops = fork
        .map(|fork| found.post_dominator(fork))
        .into_iter()
        .chain([found.post_dominator(id)]);
    // A `for` loop is copied with what evaluates its header and with every way
    // round it, or one copy would go on with the turns of the other. Blocks
    // that are new in this round are in no region: the next one sees them.
    let is_whole = |region: &[Id]| {
        let headers: HashSet<usize> = region
            .iter()
            .filter(|&&id| blocks[id].is_loop())
            .map(|&id| blocks[id].header)
            .collect();
        region.iter().all(|&at| {
            let block = &blocks[at];
            let is_way_in = |pred: Id| {
                at == id && found.dominators.reached(pred) && !found.dominators.dominates(id, pred)
            };
            let preps = block.stmts.iter().filter_map(|stmt| match stmt {
                Stmt::ForPrep(header) => Some(header),
                _ => None,
            });
            preps.into_iter().all(|header| headers.contains(header))
                && (!block.is_loop()
                    || block
                        .preds
                        .iter()
                        .all(|&pred| is_way_in(pred) || region.contains(&pred)))
        })
    };
    let mut regions = Vec::new();
    for stop in stops {
        let mut tried = Vec::new();
        let mut taken = Set::new(blocks.bound());
        let mut stack = vec![id];
        while let Some(next) = stack.pop() {
            if Some(next) != stop
                && found.dominators.dominates(id, next)
                && let Some(block) = blocks.get(next)
                && taken.insert(next)
            {
                tried.push(next);
                stack.extend(&block.succ);
            }
        }
        regions.push(tried);
    }
    regions.push(vec![id]);
    let statements =
        |region: &[Id]| -> usize { region.iter().map(|&id| block_size(&blocks[id])).sum() };
    let region = regions
        .into_iter()
        .find(|region| !region.is_empty() && statements(region) <= limit / 4 && is_whole(region));
    let Some(region) = region else {
        return 0;
    };
    let size = statements(&region);
    for &pred in &preds[1..] {
        let copies = copy_region(blocks, loops, &region);
        redirect(&mut blocks[pred], id, copies[&id]);
    }
    blocks.recompute_preds();
    size * (preds.len() - 1)
}

// ---- nested statements

/// How many `not`s a condition gets when it is negated.
fn negations(cond: &E) -> i32 {
    match &**cond {
        Expr::Un(UnOp::Not, _) => -1,
        Expr::Bin(Op::Eq | Op::Ne, ..) => 0,
        Expr::Bin(Op::And | Op::Or, a, b) => (negations(a) + negations(b)).min(1),
        _ => 1,
    }
}

pub fn negate(cond: &E) -> E {
    match &**cond {
        Expr::Un(UnOp::Not, inner) => Rc::clone(inner),
        Expr::Bin(Op::Eq, a, b) => bin(Op::Ne, Rc::clone(a), Rc::clone(b)),
        Expr::Bin(Op::Ne, a, b) => bin(Op::Eq, Rc::clone(a), Rc::clone(b)),
        Expr::Bin(op @ (Op::And | Op::Or), a, b) if negations(a) + negations(b) <= 1 => {
            let op = if *op == Op::And { Op::Or } else { Op::And };
            bin(op, negate(a), negate(b))
        }
        _ => Rc::new(Expr::Un(UnOp::Not, Rc::clone(cond))),
    }
}

/// Does this loop body have a `break` of its own loop?
fn breaks(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Break => true,
        Stmt::If(_, then, other) => breaks(then) || breaks(other),
        _ => false,
    })
}

/// Do these statements always leave: return, break, continue or an error?
pub fn is_terminal(stmts: &[Stmt]) -> bool {
    match stmts.last() {
        Some(
            Stmt::Return(_)
            | Stmt::Break
            | Stmt::Continue
            | Stmt::Error(_)
            | Stmt::Crash
            | Stmt::Goto(_),
        ) => true,
        Some(Stmt::If(_, then, other)) => is_terminal(then) && is_terminal(other),
        _ => false,
    }
}

/// Removes the `continue` at the end of an iteration, dead code and empty
/// branches.
pub fn cleanup(stmts: Vec<Stmt>, loop_tail: bool) -> Vec<Stmt> {
    let count = stmts.len();
    let mut out = Vec::with_capacity(count);
    for (i, stmt) in stmts.into_iter().enumerate() {
        let mut tail = loop_tail && i + 1 == count;
        match stmt {
            Stmt::If(mut cond, then, other) => {
                let ends = is_terminal(&then) && is_terminal(&other);
                tail |= loop_tail && ends;
                let mut then = cleanup(then, tail);
                let mut other = cleanup(other, tail);
                if tail {
                    other = unguard(other);
                }
                if then.is_empty() && !other.is_empty() {
                    cond = negate(&cond);
                    std::mem::swap(&mut then, &mut other);
                }
                if !then.is_empty() || calls(&cond) {
                    out.push(Stmt::If(cond, then, other));
                }
                if ends {
                    break;
                }
            }
            Stmt::Loop(kind, body) => out.push(Stmt::Loop(kind, cleanup(body, true))),
            Stmt::Continue if tail => {}
            stmt => out.push(stmt),
        }
    }
    out
}

/// `if c then continue end; rest` at a loop's tail: `if not c then rest end`.
fn unguard(mut stmts: Vec<Stmt>) -> Vec<Stmt> {
    if let [Stmt::If(cond, then, other), _, ..] = &stmts[..]
        && other.is_empty()
        && matches!(then[..], [Stmt::Continue])
    {
        let cond = negate(cond);
        stmts.remove(0);
        return vec![Stmt::If(cond, stmts, Vec::new())];
    }
    stmts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_of_what_blocks_reach_match_a_search() {
        let mut seed = 0x9E37_79B9_7F4A_7C15_u64;
        let mut below = |limit: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed >> 11) as usize % limit
        };
        for _ in 0..200 {
            let mut blocks = Blocks::default();
            let ids: Vec<Id> = (0..90).map(|_| blocks.add(Block::new("".into()))).collect();
            for (at, &id) in ids.iter().enumerate() {
                // Mostly forward, as in a function.
                let next = |to: usize| ids[to.min(ids.len() - 1)];
                blocks[id].succ = match below(8) {
                    0 => Vec::new(),
                    1 => vec![ids[below(at + 1)]],
                    2 => vec![next(at + 1), ids[below(at + 1)]],
                    3 | 4 => vec![next(at + 1), next(at + 2 + below(9))],
                    _ => vec![next(at + 1)],
                };
            }
            blocks.recompute_preds();
            let (succ, preds) = (cfg::successors(&blocks), cfg::predecessors(&blocks));
            let dominators = Dominators::new(ids[0], &succ, &preds);
            let mut body = Set::new(blocks.bound());
            for &id in &ids[below(20)..40 + below(50)] {
                body.insert(id);
            }
            let this = Loop {
                head: ids[below(30)],
                body: Rc::new(body),
                exit: Some(ids[below(90)]),
                reach: OnceCell::new(),
            };
            for inside in [None, Some(&this)] {
                let is_inside = |id: Id| {
                    inside.is_none_or(|this| {
                        id != this.head && Some(id) != this.exit && this.body.contains(id)
                    })
                };
                let search = |start: Id| {
                    let mut seen = Set::new(blocks.bound());
                    let mut stack = vec![start];
                    while let Some(id) = stack.pop() {
                        if is_inside(id) && seen.insert(id) {
                            stack.extend(&blocks[id].succ);
                        }
                    }
                    seen
                };
                let reach = Reach::new(&blocks, &dominators, inside);
                for _ in 0..40 {
                    let [a, b] = [ids[below(90)], ids[below(90)]];
                    if !dominators.reached(a) || !dominators.reached(b) {
                        continue;
                    }
                    let (from_a, from_b) = (search(a), search(b));
                    let mut both: Vec<Id> =
                        from_a.iter().filter(|&id| from_b.contains(id)).collect();
                    both.sort_unstable_by_key(|&id| dominators.rank(id));
                    assert_eq!(reach.common(a, b).collect::<Vec<_>>(), both);
                }
            }
        }
    }
}
