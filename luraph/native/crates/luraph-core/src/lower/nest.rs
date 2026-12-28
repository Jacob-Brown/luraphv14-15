//! Nested statements for a graph that the structurer cannot write without
//! many copies. Nothing is copied here: a block that several paths reach
//! comes after the block that dominates it, or after the loop they leave.
//! Where paths to different places meet, a variable keeps where each one
//! goes, and the code of a place runs if the variable names it.

use super::cfg::{self, Dominators};
use super::ir::*;
use super::structure::{Set, end_stmt, is_terminal, negate, weight};
use super::variables;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

/// Statements that a loop may take in to have a single exit.
const TAKEN_IN: usize = 40;
/// Code after a loop that is too long to go inside.
const LONG: usize = 60;
/// Statements that may be there again instead of a jump.
const COPIED: usize = 8;
/// What the variables are called.
const NAME: &str = "exitTo";

/// Jumps by where they go.
type Pending = BTreeMap<Id, Vec<usize>>;

struct Region {
    head: Id,
    /// The blocks written inside the loop: those that go round, and those
    /// entered only from there.
    body: Set,
    parent: Option<usize>,
    /// The jumps out of it.
    exits: Pending,
}

/// A place in the code that may have to set a variable.
enum Mark {
    Jump {
        target: Id,
        group: usize,
        is_needed: bool,
    },
    /// Forgets where earlier paths went: before a `for` loop, whose end sets
    /// nothing. Holds a jump that uses the same variable.
    Reset(usize),
}

/// What a guard tests: jumps with the targets that they name.
struct Test {
    is: bool,
    jumps: Vec<(usize, Id)>,
}

struct Nest<'a> {
    blocks: &'a Blocks,
    regions: Vec<Region>,
    heads: HashMap<Id, usize>,
    /// The innermost loop around each block.
    inside: Vec<Option<usize>>,
    /// Blocks with one way in: written where the branch is.
    inline: Set,
    /// What comes after a block, and after a loop.
    children: Vec<Vec<Id>>,
    followers: Vec<Vec<Id>>,
    marks: Vec<Mark>,
    tests: Vec<Test>,
    emitted: Set,
    is_wrong: bool,
}

fn reached(dominators: &Dominators, blocks: &Blocks, id: Id) -> Vec<Id> {
    let preds = blocks[id].preds.iter().copied();
    preds.filter(|&pred| dominators.reached(pred)).collect()
}

/// The loops of a graph, outer ones first.
fn regions(blocks: &Blocks, order: &[Id], dominators: &Dominators) -> Option<Vec<Region>> {
    let bound = blocks.bound();
    let mut places = vec![usize::MAX; bound];
    for (place, &id) in order.iter().enumerate() {
        places[id] = place;
    }
    // Statements that each block dominates.
    let mut weight = vec![0; bound];
    for &id in order.iter().rev() {
        weight[id] += blocks[id].stmts.len() + 1;
        if let Some(parent) = dominators.parent(id).filter(|&parent| parent != id) {
            weight[parent] += weight[id];
        }
    }
    let mut regions: Vec<Region> = Vec::new();
    for &head in order {
        let preds = reached(dominators, blocks, head);
        let mut stack: Vec<Id> = preds
            .into_iter()
            .filter(|&pred| dominators.dominates(head, pred))
            .collect();
        let block = &blocks[head];
        if stack.is_empty() && !block.is_loop() {
            continue;
        }
        let mut natural = Set::new(bound);
        natural.insert(head);
        while let Some(id) = stack.pop() {
            if natural.insert(id) {
                stack.extend(reached(dominators, blocks, id));
            }
        }
        let parent = regions
            .iter()
            .rposition(|region| region.body.contains(head));
        let is_near = |id: Id| {
            parent.is_none_or(|parent| {
                let parent: &Region = &regions[parent];
                id != parent.head && parent.body.contains(id)
            })
        };
        if !natural.iter().all(|id| id == head || is_near(id)) {
            return None;
        }
        let mut exits: Vec<Id> = Vec::new();
        for id in natural.iter() {
            for &next in &blocks[id].succ {
                if !natural.contains(next) && !exits.contains(&next) {
                    exits.push(next);
                }
            }
        }
        // Takes in the code that only the loop leads to, up to a block. Each
        // block is looked at once, after those that lead to it.
        let take_in = |exit: Option<Id>| {
            let mut body = natural.clone();
            let mut taken = Vec::new();
            let mut size = 0;
            let mut next: BTreeSet<usize> = exits.iter().map(|&id| places[id]).collect();
            while let Some(place) = next.pop_first() {
                let id = order[place];
                if Some(id) == exit || !is_near(id) {
                    continue;
                }
                let preds = reached(dominators, blocks, id);
                let mut is_entered = false;
                let is_own = preds.iter().all(|&pred| {
                    is_entered |= body.contains(pred);
                    body.contains(pred) || dominators.dominates(id, pred)
                });
                if is_own && is_entered {
                    size += blocks[id].stmts.len() + 1;
                    body.insert(id);
                    taken.push(id);
                    let after = blocks[id].succ.iter().filter(|&&id| !body.contains(id));
                    next.extend(after.map(|&id| places[id]).filter(|&after| after > place));
                }
            }
            // Whether every way out of the loop leads to that block.
            let mut leaves = exits
                .iter()
                .chain(taken.iter().flat_map(|&id| &blocks[id].succ));
            let is_single = leaves.all(|&id| Some(id) == exit || body.contains(id));
            (body, size, is_single)
        };
        let body = if block.is_loop() {
            take_in(Some(block.succ[1])).0
        } else if exits.len() < 2 {
            take_in(exits.first().copied()).0
        } else {
            // Short ends that meet right after the loop go inside.
            let mut after: Vec<Id> = exits
                .iter()
                .flat_map(|&exit| blocks[exit].succ.iter().copied())
                .collect();
            after.sort_unstable_by_key(|&id| places[id]);
            after.dedup();
            let meets = after.into_iter().filter(|&id| {
                !natural.contains(id) && !exits.iter().any(|&exit| dominators.dominates(exit, id))
            });
            let single = meets.chain(exits.iter().copied()).find_map(|exit| {
                let (body, size, is_single) = take_in(Some(exit));
                (is_single && size <= TAKEN_IN).then_some(body)
            });
            single.unwrap_or_else(|| {
                let is_own = |id: Id| {
                    let parent = dominators.parent(id);
                    parent.is_some_and(|parent| natural.contains(parent))
                };
                let near = || exits.iter().copied().filter(|&id| is_near(id));
                let long = near().max_by_key(|&id| (weight[id], usize::MAX - id));
                let shared = near().find(|&id| !is_own(id));
                let exit = match (long, shared) {
                    (Some(long), Some(shared)) if weight[long] <= LONG => Some(shared),
                    (long, _) => long.or(exits.first().copied()),
                };
                take_in(exit).0
            })
        };
        regions.push(Region {
            head,
            body,
            parent,
            exits: Pending::new(),
        });
    }
    Some(regions)
}

impl<'a> Nest<'a> {
    fn new(entry: Id, blocks: &'a Blocks, order: &[Id]) -> Option<Self> {
        let bound = blocks.bound();
        let dominators =
            Dominators::new(entry, &cfg::successors(blocks), &cfg::predecessors(blocks));
        let regions = regions(blocks, order, &dominators)?;
        let mut heads = HashMap::new();
        let mut inside = vec![None; bound];
        for (at, region) in regions.iter().enumerate() {
            heads.insert(region.head, at);
            for id in region.body.iter() {
                inside[id] = Some(at);
            }
        }
        let mut inline = Set::new(bound);
        let mut children = vec![Vec::new(); bound];
        let mut followers = vec![Vec::new(); regions.len()];
        for &id in order.iter().filter(|&&id| id != entry) {
            let parent = dominators.parent(id)?;
            // The outermost loop that its dominator is in, but not itself.
            let mut left = None;
            let mut around = inside[parent];
            while let Some(at) = around {
                if !regions[at].body.contains(id) {
                    left = Some(at);
                }
                around = regions[at].parent;
            }
            if let Some(at) = left {
                followers[at].push(id);
                continue;
            }
            let mut preds = reached(&dominators, blocks, id);
            preds.sort_unstable();
            preds.dedup();
            let ways = preds
                .into_iter()
                .filter(|&pred| !dominators.dominates(id, pred))
                .flat_map(|pred| &blocks[pred].succ)
                .filter(|&&next| next == id)
                .count();
            if ways == 1 {
                inline.insert(id);
            } else {
                children[parent].push(id);
            }
        }
        Some(Self {
            blocks,
            regions,
            heads,
            inside,
            inline,
            children,
            followers,
            marks: Vec::new(),
            tests: Vec::new(),
            emitted: Set::new(bound),
            is_wrong: false,
        })
    }

    /// The code from a block on, and the jumps that are left at its end.
    /// `is_inner`: the block heads a loop whose body this is.
    fn code(&mut self, start: Id, is_inner: bool) -> (Vec<Stmt>, Pending) {
        let blocks = self.blocks;
        let mut out = Vec::new();
        let mut to = Pending::new();
        let mut later: Vec<VecDeque<Id>> = Vec::new();
        let mut next = Some((start, is_inner));
        loop {
            while let Some((id, is_inner)) = next.take() {
                if let Some(&at) = self.heads.get(&id)
                    && !is_inner
                {
                    to = self.emit_loop(at, &mut out);
                    later.push(self.followers[at].iter().copied().collect());
                    break;
                }
                self.is_wrong |= !self.emitted.insert(id);
                let block = &blocks[id];
                let around = self.inside[id];
                out.extend(block.stmts.iter().cloned());
                later.push(self.children[id].iter().copied().collect());
                if block.succ.is_empty() {
                    // A dead path must not fall through.
                    out.push(end_stmt(block).unwrap_or(Stmt::Return(None)));
                    break;
                }
                let mut last = block.succ[0];
                if block.kind == Kind::Cond {
                    let cond = block.cond.as_ref().expect("branch condition");
                    let other = block.succ[1];
                    let (yes, then_to) = self.side(last, around);
                    if !then_to.is_empty() {
                        let (no, other_to) = self.side(other, around);
                        if other_to.is_empty() {
                            out.push(Stmt::If(negate(cond), no, Vec::new()));
                            out.extend(yes);
                        } else {
                            out.push(Stmt::If(Rc::clone(cond), yes, no));
                        }
                        to = then_to;
                        merge(&mut to, other_to);
                        break;
                    }
                    out.push(Stmt::If(Rc::clone(cond), yes, Vec::new()));
                    last = other;
                }
                if self.is_inline(last, around) {
                    next = Some((last, false));
                } else {
                    let (jump, more) = self.jump(last, around);
                    out.extend(jump);
                    to = more;
                }
            }
            while let Some(list) = later.last_mut() {
                let Some(id) = list.pop_front() else {
                    later.pop();
                    continue;
                };
                if to.len() == 1 && to.contains_key(&id) {
                    to.clear();
                    next = Some((id, false));
                    break;
                }
                if !to.contains_key(&id) {
                    self.is_wrong = true;
                    return (out, to);
                }
                let test = self.test(&to, id);
                to.remove(&id);
                let (body, more) = self.code(id, false);
                out.push(Stmt::If(test, body, Vec::new()));
                merge(&mut to, more);
            }
            if next.is_none() {
                return (out, to);
            }
        }
    }

    /// Whether a block is written where the only way to it is. The way back
    /// to the head of a loop is not.
    fn is_inline(&self, id: Id, around: Option<usize>) -> bool {
        let is_back = self
            .heads
            .get(&id)
            .is_some_and(|&at| around.is_some_and(|around| self.is_within(around, at)));
        self.inline.contains(id) && !is_back
    }

    /// Whether a loop is another one or inside it.
    fn is_within(&self, mut inner: usize, outer: usize) -> bool {
        while inner != outer {
            let Some(parent) = self.regions[inner].parent else {
                return false;
            };
            inner = parent;
        }
        true
    }

    /// One side of a branch.
    fn side(&mut self, id: Id, around: Option<usize>) -> (Vec<Stmt>, Pending) {
        if self.is_inline(id, around) {
            self.code(id, false)
        } else {
            self.jump(id, around)
        }
    }

    fn jump(&mut self, target: Id, around: Option<usize>) -> (Vec<Stmt>, Pending) {
        let mark = self.marks.len();
        self.marks.push(Mark::Jump {
            target,
            group: mark,
            is_needed: false,
        });
        let (mut out, to) = self.go_on(target, vec![mark], around);
        out.insert(0, Stmt::Goto(mark));
        (out, to)
    }

    /// Takes jumps to a block further out of the loop around them.
    fn go_on(
        &mut self,
        target: Id,
        jumps: Vec<usize>,
        around: Option<usize>,
    ) -> (Vec<Stmt>, Pending) {
        if let Some(at) = around {
            let region = &mut self.regions[at];
            if target == region.head {
                return (vec![Stmt::Continue], Pending::new());
            }
            if !region.body.contains(target) {
                region.exits.entry(target).or_default().extend(jumps);
                return (vec![Stmt::Break], Pending::new());
            }
        }
        (Vec::new(), Pending::from([(target, jumps)]))
    }

    /// Writes a loop; gives the jumps out of it that the code after it takes.
    fn emit_loop(&mut self, at: usize, out: &mut Vec<Stmt>) -> Pending {
        let head = self.regions[at].head;
        let around = self.regions[at].parent;
        let block = &self.blocks[head];
        let (body, rest) = self.code(head, true);
        self.is_wrong |= !rest.is_empty();
        let mut exits = std::mem::take(&mut self.regions[at].exits);
        let kind = match block.kind {
            Kind::For => LoopKind::For(Rc::clone(&block.vars[0]), block.header),
            Kind::ForIn => LoopKind::ForIn(block.vars.clone(), block.header),
            _ => LoopKind::Forever,
        };
        // Where a `for` loop that ends by itself goes, as a `break` does.
        let end = block.is_loop().then(|| block.succ[1]);
        if let Some(end) = end {
            exits.remove(&end);
            if let Some(jumps) = exits.values().next() {
                self.marks.push(Mark::Reset(jumps[0]));
                out.push(Stmt::Goto(self.marks.len() - 1));
            }
        }
        out.push(Stmt::Loop(kind, body));
        let is_far = |region: &Region, id: Id| id == region.head || !region.body.contains(id);
        let far: Vec<Id> = exits
            .keys()
            .copied()
            .filter(|&id| around.is_some_and(|around| is_far(&self.regions[around], id)))
            .collect();
        for id in far {
            let is_only = exits.len() == 1 && end.is_none();
            let test = (!is_only).then(|| self.test(&exits, id));
            let jumps = exits.remove(&id).expect("exit");
            let (jump, _) = self.go_on(id, jumps, around);
            match test {
                Some(test) => out.push(Stmt::If(test, jump, Vec::new())),
                None => out.extend(jump),
            }
        }
        if let Some(end) = end {
            let test = exits.keys().next().copied().map(|first| {
                self.test(&exits, first);
                let jumps = exits.iter().map(|(&id, jumps)| (jumps[0], id)).collect();
                self.tests.push(Test { is: false, jumps });
                test_name(self.tests.len() - 1)
            });
            let (jump, more) = self.jump(end, around);
            match test {
                Some(test) => out.push(Stmt::If(test, jump, Vec::new())),
                None => out.extend(jump),
            }
            merge(&mut exits, more);
        }
        exits
    }

    /// Tests whether the path goes to `target`, among the places it may go.
    fn test(&mut self, to: &Pending, target: Id) -> E {
        let first = to[&target][0];
        for &jump in to.values().flatten() {
            let (a, b) = (self.group(first), self.group(jump));
            if let Mark::Jump { group, .. } = &mut self.marks[b] {
                *group = a;
            }
            if let Mark::Jump { is_needed, .. } = &mut self.marks[jump] {
                *is_needed = true;
            }
        }
        self.tests.push(Test {
            is: true,
            jumps: vec![(first, target)],
        });
        test_name(self.tests.len() - 1)
    }

    /// The jumps that share a variable have the same group.
    fn group(&self, mut mark: usize) -> usize {
        while let Mark::Jump { group, .. } = self.marks[mark]
            && group != mark
        {
            mark = group;
        }
        mark
    }
}

fn merge(to: &mut Pending, more: Pending) {
    for (id, jumps) in more {
        to.entry(id).or_default().extend(jumps);
    }
}

/// Stands for a test until the variables have names.
fn test_name(test: usize) -> E {
    local(&format!("?{test}"))
}

/// Writes the marks and tests as code.
struct Finish<'a> {
    nest: &'a Nest<'a>,
    names: Vec<Name>,
    groups: HashMap<usize, usize>,
    numbers: HashMap<(usize, Id), i64>,
    counts: HashMap<usize, i64>,
}

impl Finish<'_> {
    fn variable(&mut self, mark: usize) -> E {
        let count = self.groups.len();
        let at = *self.groups.entry(self.nest.group(mark)).or_insert(count);
        if at == self.names.len() {
            self.names.push(match at {
                0 => NAME.into(),
                _ => format!("{NAME}{}", at + 1).into(),
            });
        }
        local(&self.names[at])
    }

    fn number(&mut self, mark: usize, target: Id) -> E {
        let group = self.nest.group(mark);
        let count = self.counts.entry(group).or_default();
        int(*self.numbers.entry((group, target)).or_insert_with(|| {
            *count += 1;
            *count
        }))
    }

    fn block(&mut self, stmts: Vec<Stmt>) -> Vec<Stmt> {
        let mut out = Vec::with_capacity(stmts.len());
        for stmt in stmts {
            match stmt {
                Stmt::Goto(mark) => match self.nest.marks[mark] {
                    Mark::Jump {
                        target,
                        is_needed: true,
                        ..
                    } => {
                        let number = self.number(mark, target);
                        out.push(Stmt::assign(self.variable(mark), number));
                    }
                    Mark::Jump { .. } => {}
                    Mark::Reset(jump) => out.push(Stmt::assign(self.variable(jump), nil())),
                },
                Stmt::If(cond, then, other) => {
                    let then = self.block(then);
                    let other = self.block(other);
                    let test = cond.local().and_then(|name| name.strip_prefix('?'));
                    let Some(test) = test.and_then(|test| test.parse::<usize>().ok()) else {
                        out.push(Stmt::If(cond, then, other));
                        continue;
                    };
                    let test = &self.nest.tests[test];
                    let op = if test.is { Op::Eq } else { Op::Ne };
                    let tests: Vec<E> = test
                        .jumps
                        .iter()
                        .map(|&(jump, target)| {
                            bin(op, self.variable(jump), self.number(jump, target))
                        })
                        .collect();
                    let both = tests.into_iter().reduce(|a, b| bin(Op::And, a, b));
                    out.push(Stmt::If(both.expect("a target"), then, other));
                }
                Stmt::Loop(kind, body) => out.push(Stmt::Loop(kind, self.block(body))),
                stmt => out.push(stmt),
            }
        }
        out
    }
}

// ---- guards that are not needed

/// A test of one variable against one number, without an `else`.
fn guard(stmt: &Stmt) -> Option<(&Name, i64, &Vec<Stmt>)> {
    if let Stmt::If(cond, then, other) = stmt
        && other.is_empty()
        && let Expr::Bin(Op::Eq, name, number) = &**cond
        && let Some(name) = name.local().filter(|name| name.starts_with(NAME))
        && let Some(Val::Int(number)) = number.constant()
    {
        return Some((name, *number, then));
    }
    None
}

/// The number that a statement gives to a variable of ours.
fn sets(stmt: &Stmt, name: &Name) -> Option<i64> {
    let (target, value) = stmt.as_assign()?.single()?;
    match value.constant()? {
        Val::Int(number) if target.local() == Some(name) => Some(*number),
        _ => None,
    }
}

/// The value of a variable after some statements, if it is known.
fn value_after(stmts: &[Stmt], name: &Name, value: Option<i64>) -> Option<i64> {
    stmts
        .iter()
        .fold(value, |value, stmt| match sets(stmt, name) {
            None if is_set(std::slice::from_ref(stmt), name, None) => None,
            None => value,
            number => number,
        })
}

/// How many of the ways through the code end with the variable at `number`.
/// `value`: what it is before. None if it is not known at some end.
fn ends(stmts: &[Stmt], name: &Name, number: i64, value: Option<i64>) -> Option<usize> {
    match stmts {
        [first @ .., Stmt::If(_, then, other)] => {
            let value = value_after(first, name, value);
            Some(ends(then, name, number, value)? + ends(other, name, number, value)?)
        }
        _ if is_terminal(stmts) => Some(0),
        _ => value_after(stmts, name, value).map(|value| usize::from(value == number)),
    }
}

/// Puts code where such a way ends.
fn put(stmts: &mut Vec<Stmt>, name: &Name, number: i64, value: Option<i64>, code: &[Stmt]) {
    if let [first @ .., Stmt::If(_, then, other)] = &mut stmts[..] {
        let value = value_after(first, name, value);
        put(then, name, number, value, code);
        put(other, name, number, value, code);
    } else if !is_terminal(stmts) && value_after(stmts, name, value) == Some(number) {
        stmts.extend(code.iter().cloned());
    }
}

/// Do the statements give this number, or any, to the variable?
fn is_set(stmts: &[Stmt], name: &Name, number: Option<i64>) -> bool {
    stmts.iter().any(|stmt| {
        let target = stmt.as_assign().and_then(Assign::single);
        let is_target = target.is_some_and(|(target, _)| target.local() == Some(name));
        is_target && (number.is_none() || sets(stmt, name) == number)
            || variables::nested(stmt)
                .into_iter()
                .any(|inner| is_set(inner, name, number))
    })
}

/// Statements, and whether they may be there twice.
fn size(stmts: &[Stmt]) -> (usize, bool) {
    stmts.iter().fold((0, true), |(count, is_free), stmt| {
        let is_loop = matches!(stmt, Stmt::Loop(_, body) if !body.is_empty());
        let mut all = (
            count + weight(stmt),
            is_free && !is_loop && !matches!(stmt, Stmt::ForPrep(_)),
        );
        for inner in variables::nested(stmt) {
            let (count, is_free) = size(inner);
            all = (all.0 + count, all.1 && is_free);
        }
        all
    })
}

fn tests(cond: &E, name: &Name) -> bool {
    match &**cond {
        Expr::Bin(_, a, b) => tests(a, name) || tests(b, name),
        _ => cond.local() == Some(name),
    }
}

/// The code of a guard goes to the jump that it waits for if there is only
/// one, or to each if it is short.
fn settle(stmts: &mut Vec<Stmt>) {
    for stmt in stmts.iter_mut() {
        for inner in variables::nested_mut(stmt) {
            settle(inner);
        }
    }
    let mut at = 1;
    while at < stmts.len() {
        let Some((name, number, code)) = guard(&stmts[at]) else {
            at += 1;
            continue;
        };
        // Tests of the same variable may come between.
        let is_same = |stmt: &Stmt| guard(stmt).is_some_and(|(other, ..)| other == name);
        let Some(start) = stmts[..at].iter().rposition(|stmt| !is_same(stmt)) else {
            at += 1;
            continue;
        };
        let mut count = ends(&stmts[start..=start], name, number, None);
        let mut is_ordered = true;
        for between in &stmts[start + 1..at] {
            let (_, value, inner) = guard(between).expect("a guard");
            let more = ends(inner, name, number, Some(value));
            count = count.zip(more).map(|(count, more)| count + more);
            // The code would go on to a test that comes before it now.
            is_ordered &= !is_set(code, name, Some(value));
        }
        let (length, is_free) = size(code);
        let fits =
            |count: usize| count == 1 || count > 1 && is_free && (count - 1) * length <= COPIED;
        if !is_ordered || !count.is_some_and(fits) {
            at += 1;
            continue;
        }
        let guards = stmts[start + 1..at].iter().filter_map(guard);
        let values: Vec<i64> = guards.map(|(_, value, _)| value).collect();
        let (name, code) = (Rc::clone(name), code.clone());
        if !matches!(stmts[start], Stmt::If(..)) {
            // The one way here, or none of the ways, ends with the number.
            let is_always = sets(&stmts[start], &name) == Some(number);
            if is_always {
                stmts.splice(at..=at, code);
            }
            at += 1;
            continue;
        }
        stmts.remove(at);
        for (index, stmt) in stmts[start..at].iter_mut().enumerate() {
            match stmt {
                // Not tested: no other way ends with this number.
                Stmt::If(_, then, _) if index > 0 => {
                    let value = values[index - 1];
                    put(then, &name, number, Some(value), &code);
                }
                Stmt::If(_, then, other) => {
                    put(then, &name, number, None, &code);
                    put(other, &name, number, None, &code);
                }
                _ => {}
            }
        }
    }
}

/// Drops what is given to variables that nothing tests any more.
fn drop_unread(stmts: &mut Vec<Stmt>, names: &[Name]) {
    stmts.retain_mut(|stmt| {
        for inner in variables::nested_mut(stmt) {
            drop_unread(inner, names);
        }
        let target = stmt.as_assign().and_then(Assign::single);
        !target.is_some_and(|(target, _)| target.local().is_some_and(|name| names.contains(name)))
    });
}

fn is_tested(stmts: &[Stmt], name: &Name) -> bool {
    stmts.iter().any(|stmt| {
        matches!(stmt, Stmt::If(cond, ..) if tests(cond, name))
            || variables::nested(stmt)
                .into_iter()
                .any(|inner| is_tested(inner, name))
    })
}

/// `for` headers go on where they were only when the loop itself comes back,
/// and nothing reads their variables outside.
fn keeps_loops(nest: &Nest<'_>, order: &[Id], loops: &Loops) -> bool {
    let blocks = nest.blocks;
    nest.regions.iter().all(|region| {
        let block = &blocks[region.head];
        if !block.is_loop() {
            return true;
        }
        let is_prep = |stmt: &Stmt| matches!(stmt, Stmt::ForPrep(id) if *id == block.header);
        // Backwards from the ways in, up to where the loop is prepared.
        let ways = block.preds.iter().copied();
        let mut stack: Vec<Id> = ways.filter(|&id| !region.body.contains(id)).collect();
        let mut seen = HashSet::new();
        while let Some(id) = stack.pop() {
            if id == region.head {
                return false;
            }
            if seen.insert(id) && !blocks[id].stmts.iter().any(is_prep) {
                stack.extend(&blocks[id].preds);
            }
        }
        let variables: Vec<&Name> = block.vars.iter().filter_map(|var| var.local()).collect();
        let binds = |id: Id| {
            let mut around = nest.inside[id];
            while let Some(at) = around {
                let vars = &blocks[nest.regions[at].head].vars;
                if vars
                    .iter()
                    .any(|var| var.local().is_some_and(|name| variables.contains(&name)))
                {
                    return true;
                }
                around = nest.regions[at].parent;
            }
            false
        };
        block.stmts.is_empty()
            && order.iter().filter(|&&id| !binds(id)).all(|&id| {
                let block = &blocks[id];
                let cond = block.cond.iter();
                let mut own: Vec<Stmt> = cond
                    .map(|cond| Stmt::If(Rc::clone(cond), Vec::new(), Vec::new()))
                    .collect();
                own.push(Stmt::Return(block.values.clone()));
                let mut stmts = block.stmts.iter().chain(&own);
                !stmts.any(|stmt| {
                    let reads = variables::reads(stmt, loops);
                    reads.iter().any(|name| variables.contains(&name))
                })
            })
    })
}

/// The code of a function, with the names of its new variables. None if a
/// loop has several ways in or a `for` loop cannot be kept.
pub fn run(entry: Id, blocks: &Blocks, loops: &Loops) -> Option<(Vec<Stmt>, Vec<Name>)> {
    let order = cfg::order(entry, blocks);
    let mut nest = Nest::new(entry, blocks, &order)?;
    if !keeps_loops(&nest, &order, loops) {
        return None;
    }
    let (body, rest) = nest.code(entry, false);
    if nest.is_wrong || !rest.is_empty() || nest.emitted.len() != order.len() {
        return None;
    }
    let mut finish = Finish {
        nest: &nest,
        names: Vec::new(),
        groups: HashMap::new(),
        numbers: HashMap::new(),
        counts: HashMap::new(),
    };
    let mut body = finish.block(body);
    let mut names = finish.names;
    settle(&mut body);
    let unread: Vec<Name> = names
        .extract_if(.., |name| !is_tested(&body, name))
        .collect();
    drop_unread(&mut body, &unread);
    Some((body, names))
}

#[cfg(test)]
mod tests {
    use super::super::render::Renderer;
    use super::super::structure;
    use super::*;

    /// Numbers that look random: a small generator (xorshift).
    struct Random(u64);

    impl Random {
        fn below(&mut self, limit: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 11) as usize % limit
        }
    }

    /// Makes graphs of nested loops and branches, with jumps out of them.
    struct Maker {
        random: Random,
        blocks: Blocks,
        loops: Loops,
    }

    impl Maker {
        fn block(&mut self) -> Id {
            let mut block = Block::new("".into());
            block.kind = Kind::Return;
            let id = self.blocks.add(block);
            self.blocks[id].stmts = vec![Stmt::Comment(id.to_string())];
            id
        }

        fn go(&mut self, from: Id, to: Id) {
            self.blocks[from].kind = Kind::Goto;
            self.blocks[from].succ = vec![to];
        }

        fn branch(&mut self, from: Id, then: Id, other: Id) {
            self.blocks[from].kind = Kind::Cond;
            // A call: a test without effects may be dropped.
            let test = Expr::Call(global(&format!("c{from}")), Multi::default());
            self.blocks[from].cond = Some(Rc::new(test));
            self.blocks[from].succ = vec![then, other];
        }

        /// Code between two blocks. `away`: where it may jump to.
        fn fill(&mut self, from: Id, to: Id, away: &[Id], depth: usize) {
            let mut away = away.to_vec();
            let mut at = from;
            let steps: Vec<Id> = (0..self.random.below(4)).map(|_| self.block()).collect();
            // Jumps forward skip some of the steps.
            away.extend(&steps);
            for next in steps {
                away.retain(|&id| id != at);
                self.step(at, next, &away, depth);
                away.retain(|&id| id != next);
                at = next;
            }
            self.step(at, to, &away, depth);
        }

        fn step(&mut self, from: Id, to: Id, away: &[Id], depth: usize) {
            let kind = if depth == 0 { 0 } else { self.random.below(6) };
            match kind {
                0 | 1 if !away.is_empty() => {
                    let jump = away[self.random.below(away.len())];
                    if self.random.below(2) == 0 {
                        self.branch(from, jump, to);
                    } else {
                        self.branch(from, to, jump);
                    }
                }
                2 | 3 => {
                    let (then, other) = (self.block(), self.block());
                    self.branch(from, then, other);
                    self.fill(then, to, away, depth - 1);
                    if self.random.below(3) != 0 {
                        self.fill(other, to, away, depth - 1);
                    }
                }
                4 => {
                    let head = self.block();
                    self.go(from, head);
                    let mut away = away.to_vec();
                    away.extend([head, to]);
                    self.fill(head, head, &away, depth - 1);
                }
                5 => {
                    let (head, body) = (self.block(), self.block());
                    let header = self.loops.len();
                    self.loops.push(Vec::new());
                    self.go(from, head);
                    self.blocks[from].stmts.push(Stmt::ForPrep(header));
                    let block = &mut self.blocks[head];
                    block.kind = Kind::For;
                    block.stmts.clear();
                    block.header = header;
                    block.vars = vec![local(&format!("i{header}"))];
                    block.succ = vec![body, to];
                    let mut away = away.to_vec();
                    away.extend([head, to]);
                    self.fill(body, head, &away, depth - 1);
                }
                _ => self.go(from, to),
            }
        }
    }

    fn graph(seed: u64) -> (Id, Blocks, Loops) {
        let mut maker = Maker {
            random: Random(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1),
            blocks: Blocks::default(),
            loops: Vec::new(),
        };
        let (entry, end) = (maker.block(), maker.block());
        maker.fill(entry, end, &[], 3);
        let order: HashSet<Id> = cfg::order(entry, &maker.blocks).into_iter().collect();
        for id in maker.blocks.ids() {
            if !order.contains(&id) {
                maker.blocks.remove(id);
            }
        }
        maker.blocks.recompute_preds();
        (entry, maker.blocks, maker.loops)
    }

    const EVENTS: usize = 400;

    /// What a run does, with the choices taken in order from a generator.
    struct Run {
        random: Random,
        events: Vec<String>,
        values: HashMap<Name, Option<i64>>,
    }

    enum Flow {
        Next,
        Break,
        Continue,
        Stop,
    }

    impl Run {
        fn new(seed: u64) -> Self {
            Self {
                random: Random(seed.wrapping_mul(0xD134_2543_DE82_EF95) | 1),
                events: Vec::new(),
                values: HashMap::new(),
            }
        }

        fn choose(&mut self, what: &str) -> bool {
            self.events.push(what.to_owned());
            self.random.below(5) < 3
        }

        fn is_over(&self) -> bool {
            self.events.len() >= EVENTS
        }

        fn graph(mut self, entry: Id, blocks: &Blocks) -> Vec<String> {
            let mut ready = HashSet::new();
            let mut id = entry;
            while !self.is_over() {
                let block = &blocks[id];
                for stmt in &block.stmts {
                    match stmt {
                        Stmt::Comment(text) => self.events.push(text.clone()),
                        Stmt::ForPrep(header) => _ = ready.insert(*header),
                        _ => unreachable!(),
                    }
                }
                id = match block.kind {
                    Kind::Goto => block.succ[0],
                    Kind::Cond => {
                        let holds = self.holds(block.cond.as_ref().unwrap());
                        block.succ[usize::from(!holds)]
                    }
                    Kind::For => {
                        let is_first = ready.remove(&block.header);
                        let turn = format!("{:?} {is_first}", block.vars[0]);
                        block.succ[usize::from(!self.choose(&turn))]
                    }
                    _ => break,
                };
            }
            self.events.truncate(EVENTS);
            self.events
        }

        fn value(&mut self, expr: &E) -> Option<i64> {
            match &**expr {
                Expr::Const(Val::Int(value)) => Some(*value),
                Expr::Const(_) => None,
                _ => self.values[expr.local().unwrap()],
            }
        }

        fn holds(&mut self, cond: &E) -> bool {
            match &**cond {
                Expr::Un(UnOp::Not, inner) => !self.holds(inner),
                Expr::Bin(Op::And, a, b) => self.holds(a) && self.holds(b),
                Expr::Bin(Op::Or, a, b) => self.holds(a) || self.holds(b),
                Expr::Bin(Op::Eq, a, b) => self.value(a) == self.value(b),
                Expr::Bin(Op::Ne, a, b) => self.value(a) != self.value(b),
                Expr::Call(test, _) => {
                    let Expr::Global(name) = &**test else {
                        panic!("{test:?}");
                    };
                    self.choose(name)
                }
                _ => panic!("{cond:?}"),
            }
        }

        fn code(&mut self, stmts: &[Stmt]) -> Flow {
            for stmt in stmts {
                if self.is_over() {
                    return Flow::Stop;
                }
                let flow = match stmt {
                    Stmt::Comment(text) => {
                        self.events.push(text.clone());
                        Flow::Next
                    }
                    Stmt::ForPrep(_) => Flow::Next,
                    Stmt::Assign(assign) => {
                        let (target, value) = assign.single().unwrap();
                        let value = self.value(value);
                        self.values
                            .insert(Rc::clone(target.local().unwrap()), value);
                        Flow::Next
                    }
                    Stmt::If(cond, then, other) => {
                        let side = if self.holds(cond) { then } else { other };
                        self.code(side)
                    }
                    Stmt::Loop(kind, body) => self.turns(kind, body),
                    Stmt::Break => Flow::Break,
                    Stmt::Continue => Flow::Continue,
                    Stmt::Return(_) => Flow::Stop,
                    _ => panic!("{stmt:?}"),
                };
                if !matches!(flow, Flow::Next) {
                    return flow;
                }
            }
            Flow::Next
        }

        fn turns(&mut self, kind: &LoopKind, body: &[Stmt]) -> Flow {
            let mut is_first = true;
            let mut idle = 0;
            loop {
                if let LoopKind::For(variable, _) = kind
                    && !self.choose(&format!("{variable:?} {is_first}"))
                {
                    return Flow::Next;
                }
                is_first = false;
                let before = self.events.len();
                match self.code(body) {
                    Flow::Break => return Flow::Next,
                    Flow::Stop => return Flow::Stop,
                    Flow::Next | Flow::Continue => {}
                }
                idle = if self.events.len() == before {
                    idle + 1
                } else {
                    0
                };
                if self.is_over() || idle > 3 {
                    return Flow::Stop;
                }
            }
        }

        fn all(mut self, stmts: &[Stmt]) -> Vec<String> {
            self.code(stmts);
            self.events.truncate(EVENTS);
            self.events
        }
    }

    fn check(seed: u64, entry: Id, blocks: &Blocks, body: &[Stmt]) {
        for run in 1..25 {
            let expected = Run::new(run).graph(entry, blocks);
            let found = Run::new(run).all(body);
            if let Some(at) = (0..EVENTS).find(|&at| expected.get(at) != found.get(at)) {
                let from = at.saturating_sub(6);
                let names = HashMap::new();
                let loops = vec![vec![nil(); 3]; 99];
                let code = Renderer::new(&names, &loops).block(body, "").join("\n");
                panic!(
                    "graph {seed}, run {run}, after {:?}: {:?}, not {:?}\n{code}",
                    &expected[from..at],
                    found.get(at),
                    expected.get(at),
                );
            }
        }
    }

    #[test]
    fn nested_code_does_what_the_graph_does() {
        let mut guarded = 0;
        for seed in 1..500 {
            let (entry, blocks, loops) = graph(seed);
            let (mut body, names) = run(entry, &blocks, &loops).expect("one way into each loop");
            guarded += usize::from(!names.is_empty());
            check(seed, entry, &blocks, &body);
            check(
                seed,
                entry,
                &blocks,
                &structure::cleanup(body.clone(), false),
            );
            structure::unwind(&mut body, 1);
            check(seed, entry, &blocks, &body);
        }
        assert!(guarded > 100, "{guarded}");
    }

    fn structured(entry: Id, blocks: &Blocks, loops: Loops) -> (Vec<Stmt>, HashSet<Name>) {
        let mut function = Function {
            entry,
            blocks: blocks.clone(),
            loops,
            fixed: HashSet::new(),
        };
        let mut own = HashSet::new();
        let found = structure::run(&mut function, &mut own);
        assert_eq!(found.fallbacks, 0);
        (found.body, own)
    }

    #[test]
    fn structured_code_does_what_the_graph_does() {
        for seed in 1..500 {
            let (entry, mut blocks, loops) = graph(seed);
            // Jumps to any place make loops with several ways in.
            let mut random = Random(seed | 1);
            let ids = blocks.ids();
            if loops.is_empty() {
                for _ in 0..random.below(4) {
                    let from = ids[random.below(ids.len())];
                    let to = ids[random.below(ids.len())];
                    if let Some(next) = blocks[from].succ.first_mut() {
                        *next = to;
                    }
                }
                blocks.recompute_preds();
            }
            let (body, own) = structured(entry, &blocks, loops);
            assert!(!own.contains("state"), "graph {seed}");
            check(seed, entry, &blocks, &body);
        }
    }

    fn maker() -> Maker {
        Maker {
            random: Random(1),
            blocks: Blocks::default(),
            loops: Vec::new(),
        }
    }

    fn count(stmts: &[Stmt], test: &dyn Fn(&Stmt) -> bool) -> usize {
        let one = |stmt: &Stmt| {
            let inner = variables::nested(stmt).into_iter();
            usize::from(test(stmt)) + inner.map(|stmts| count(stmts, test)).sum::<usize>()
        };
        stmts.iter().map(one).sum()
    }

    /// Copies for each path double with each step of a ladder like this:
    /// both sides go to both sides of the next step.
    #[test]
    fn shared_code_is_written_once() {
        let mut maker = maker();
        let entry = maker.block();
        let end = maker.block();
        let mut sides = [entry, entry];
        for _ in 0..14 {
            let next = [maker.block(), maker.block()];
            for id in sides {
                maker.blocks[id]
                    .stmts
                    .resize(6, Stmt::Comment(id.to_string()));
                maker.branch(id, next[0], next[1]);
            }
            sides = next;
        }
        for id in sides {
            maker.go(id, end);
        }
        maker.blocks.recompute_preds();
        let (body, own) = structured(entry, &maker.blocks, Vec::new());
        assert!(!own.contains("state"));
        let before = maker.blocks.iter().map(|(_, block)| block.stmts.len());
        let comments = count(&body, &|stmt| matches!(stmt, Stmt::Comment(_)));
        // Not more than a few that are short.
        assert!(comments < before.sum::<usize>() + 10, "{comments}");
        check(0, entry, &maker.blocks, &body);
    }

    /// Luau cannot parse thousands of nested tests.
    #[test]
    fn deep_code_is_flat() {
        crate::textpass::deep(write_deep_code).expect("flat code");
    }

    fn write_deep_code() {
        let mut maker = maker();
        let entry = maker.block();
        let end = maker.block();
        let mut at = entry;
        for _ in 0..1000 {
            // Both sides go on, so neither can be taken out of the other.
            let (then, other) = (maker.block(), maker.block());
            maker.branch(at, then, other);
            maker.go(other, end);
            at = then;
        }
        maker.go(at, end);
        maker.blocks.recompute_preds();
        let (body, own) = structured(entry, &maker.blocks, Vec::new());
        assert!(!own.contains("state"));
        assert!(!structure::is_deep(&body, 10));
        check(0, entry, &maker.blocks, &body);
    }

    /// Ways out of two loops, one of them a `for` that also ends by itself.
    #[test]
    fn exits_of_two_loops_keep_the_loops() {
        let mut maker = maker();
        let ids: Vec<Id> = (0..8).map(|_| maker.block()).collect();
        let [entry, head, body, inner, more, found, missing, end] = ids[..] else {
            unreachable!();
        };
        maker.loops.push(Vec::new());
        maker.go(entry, head);
        maker.blocks[entry].stmts.push(Stmt::ForPrep(0));
        maker.blocks[head].kind = Kind::For;
        maker.blocks[head].stmts.clear();
        maker.blocks[head].vars = vec![local("i")];
        maker.blocks[head].succ = vec![body, missing];
        maker.go(body, inner);
        maker.branch(inner, found, more);
        maker.branch(more, inner, head);
        maker.go(found, end);
        maker.go(missing, end);
        maker.blocks.recompute_preds();
        let (code, own) = structured(entry, &maker.blocks, maker.loops);
        assert!(!own.contains("state"));
        assert_eq!(count(&code, &|stmt| matches!(stmt, Stmt::Loop(..))), 2);
        check(0, entry, &maker.blocks, &code);
        let (code, names) = run(entry, &maker.blocks, &vec![Vec::new()]).expect("nested code");
        assert!(!names.is_empty());
        check(0, entry, &maker.blocks, &code);
    }
}
