//! What the walk knows at an instruction, as a hash trie. A function can have
//! tens of thousands of instructions and hundreds of facts at each: copies
//! share all that is the same, and two of them are compared and joined by what
//! differs.

use super::facts::{Fact, Var};
use super::value::Fast;
use crate::lower::Name;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// How many bits of the hash each level uses.
const BITS: u32 = 5;
/// Entries whose hashes agree in all bits before this are kept in one list.
const DEEPEST: u32 = 60;

/// Kinds of entries, to find them without a look at all others. A set may
/// stand for more than is there.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Marks(u64);

impl Marks {
    pub const ALL: Self = Self(u64::MAX);
    /// Facts about a table that statements can change.
    pub const TABLE: Self = Self(1);
    /// What is known about upvalues.
    pub const UPVAL: Self = Self(2);
    /// Closures that anything may run.
    pub const LOOSE: Self = Self(4);
    /// What is known about the results of calls.
    pub const TEMP: Self = Self(8);
    /// Every entry has this one.
    const ANY: Self = Self(16);
    const FLAGS: u32 = 5;

    /// Facts in terms of a register.
    pub fn about(reg: i64) -> Self {
        let places = u64::from(u64::BITS - Self::FLAGS);
        Self(1 << (u64::from(Self::FLAGS) + reg.unsigned_abs() % places))
    }

    fn of(var: &Var, fact: &Fact) -> Self {
        let mut marks = match var.subject() {
            Var::Upval(_) => Self::UPVAL.0,
            Var::Loose(_) => Self::LOOSE.0,
            _ if temp(var).is_some() => Self::TEMP.0,
            _ => 0,
        };
        if fact.table().is_some() {
            marks |= Self::TABLE.0;
        }
        if let Some(reg) = fact.register() {
            marks |= Self::about(reg).0;
        }
        Self(marks | Self::ANY.0)
    }

    fn meets(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }
}

/// The results of a call that a variable is, or says something about.
pub fn temp(var: &Var) -> Option<&Name> {
    match var.subject() {
        Var::Temp(name) => Some(name),
        Var::Given(of) => temp(of),
        _ => None,
    }
}

#[derive(Debug)]
struct Entry {
    hash: u64,
    var: Var,
    fact: Fact,
}

#[derive(Clone, Debug)]
enum Node {
    Entry(Rc<Entry>),
    Branch(Rc<Branch>),
}

#[derive(Clone, Debug)]
struct Slot {
    /// Those of all entries below.
    marks: Marks,
    node: Node,
}

/// The entries whose hashes go on with each of the bits set in `used`, in
/// order. At the deepest level, just a list.
#[derive(Clone, Debug, Default)]
struct Branch {
    used: u32,
    slots: Vec<Slot>,
}

/// What to do with an entry.
pub enum Change {
    Keep,
    Set(Fact),
    Drop,
}

#[derive(Clone, Debug, Default)]
pub struct Facts {
    root: Rc<Branch>,
}

fn hash(var: &Var) -> u64 {
    let mut hasher = Fast::default();
    var.hash(&mut hasher);
    hasher.finish()
}

fn bit(hash: u64, depth: u32) -> u32 {
    1 << (hash >> depth & ((1 << BITS) - 1))
}

impl Entry {
    fn is(&self, hash: u64, var: &Var) -> bool {
        self.hash == hash && self.var == *var
    }
}

impl Slot {
    fn new(entry: Rc<Entry>) -> Self {
        Self {
            marks: Marks::of(&entry.var, &entry.fact),
            node: Node::Entry(entry),
        }
    }
}

impl Branch {
    fn slot(&self, bit: u32) -> usize {
        (self.used & (bit - 1)).count_ones() as usize
    }

    /// The slot that a variable is in, if it is there at all.
    fn find(&self, hash: u64, var: &Var, depth: u32) -> Option<usize> {
        if depth >= DEEPEST {
            let is_it = |slot: &Slot| matches!(&slot.node, Node::Entry(own) if own.is(hash, var));
            return self.slots.iter().position(is_it);
        }
        let bit = bit(hash, depth);
        (self.used & bit != 0).then(|| self.slot(bit))
    }

    fn marks(&self) -> Marks {
        Marks(self.slots.iter().fold(0, |all, slot| all | slot.marks.0))
    }

    fn insert(&mut self, entry: Rc<Entry>, depth: u32) {
        let Some(at) = self.find(entry.hash, &entry.var, depth) else {
            let at = if depth >= DEEPEST {
                self.slots.len()
            } else {
                let bit = bit(entry.hash, depth);
                let at = self.slot(bit);
                self.used |= bit;
                at
            };
            self.slots.insert(at, Slot::new(entry));
            return;
        };
        let slot = &mut self.slots[at];
        match &mut slot.node {
            Node::Entry(own) if own.is(entry.hash, &entry.var) => *slot = Slot::new(entry),
            Node::Entry(own) => {
                let mut inner = Self::default();
                inner.insert(Rc::clone(own), depth + BITS);
                inner.insert(entry, depth + BITS);
                *slot = Slot {
                    marks: inner.marks(),
                    node: Node::Branch(Rc::new(inner)),
                };
            }
            Node::Branch(inner) => {
                let inner = Rc::make_mut(inner);
                inner.insert(entry, depth + BITS);
                slot.marks = inner.marks();
            }
        }
    }

    /// Removes a variable that is there.
    fn remove(&mut self, hash: u64, var: &Var, depth: u32) {
        let Some(at) = self.find(hash, var, depth) else {
            return;
        };
        let slot = &mut self.slots[at];
        if let Node::Branch(inner) = &mut slot.node {
            let inner = Rc::make_mut(inner);
            inner.remove(hash, var, depth + BITS);
            match &inner.slots[..] {
                [
                    only @ Slot {
                        node: Node::Entry(_),
                        ..
                    },
                ] => *slot = only.clone(),
                _ => slot.marks = inner.marks(),
            }
            return;
        }
        self.slots.remove(at);
        if depth < DEEPEST {
            self.used &= !bit(hash, depth);
        }
    }

    fn visit<'a>(&'a self, among: Marks, action: &mut impl FnMut(&'a Rc<Entry>)) {
        for slot in self.slots.iter().filter(|slot| slot.marks.meets(among)) {
            match &slot.node {
                Node::Entry(entry) => action(entry),
                Node::Branch(inner) => inner.visit(among, action),
            }
        }
    }
}

/// A variable with what two tries know about it.
type Pair<'a> = (&'a Var, Option<&'a Fact>, Option<&'a Fact>);

/// Finds the entries that two nodes do not share.
fn compare<'a>(
    a: Option<&'a Node>,
    b: Option<&'a Node>,
    depth: u32,
    found: &mut impl FnMut(Pair<'a>),
) {
    let (x, y) = match (a, b) {
        (Some(Node::Branch(x)), Some(Node::Branch(y))) => {
            if !Rc::ptr_eq(x, y) {
                compare_branches(x, y, depth, found);
            }
            return;
        }
        (Some(Node::Entry(x)), Some(Node::Entry(y))) => {
            if Rc::ptr_eq(x, y) {
                return;
            }
            if x.is(y.hash, &y.var) {
                found((&x.var, Some(&x.fact), Some(&y.fact)));
                return;
            }
            (a, b)
        }
        _ => (a, b),
    };
    // At most one side has more than an entry.
    let entries = |node: Option<&'a Node>| {
        let mut entries: Vec<&'a Rc<Entry>> = Vec::new();
        match node {
            Some(Node::Entry(entry)) => entries.push(entry),
            Some(Node::Branch(branch)) => {
                branch.visit(Marks::ALL, &mut |entry| entries.push(entry))
            }
            None => {}
        }
        entries
    };
    let (x, mut y) = (entries(x), entries(y));
    for entry in x {
        let other = y.iter().position(|other| other.is(entry.hash, &entry.var));
        let other = other.map(|at| y.swap_remove(at));
        if other.is_none_or(|other| !Rc::ptr_eq(other, entry)) {
            found((
                &entry.var,
                Some(&entry.fact),
                other.map(|other| &other.fact),
            ));
        }
    }
    for entry in y {
        found((&entry.var, None, Some(&entry.fact)));
    }
}

fn compare_branches<'a>(
    a: &'a Branch,
    b: &'a Branch,
    depth: u32,
    found: &mut impl FnMut(Pair<'a>),
) {
    if depth >= DEEPEST {
        for slot in &a.slots {
            let Node::Entry(entry) = &slot.node else {
                continue;
            };
            let other = b.find(entry.hash, &entry.var, depth);
            compare(
                Some(&slot.node),
                other.map(|at| &b.slots[at].node),
                depth,
                found,
            );
        }
        for slot in &b.slots {
            if let Node::Entry(entry) = &slot.node
                && a.find(entry.hash, &entry.var, depth).is_none()
            {
                found((&entry.var, None, Some(&entry.fact)));
            }
        }
        return;
    }
    let mut left = a.used | b.used;
    while left != 0 {
        let bit = left & left.wrapping_neg();
        left &= left - 1;
        let node = |branch: &'a Branch| {
            let slot = branch.used & bit != 0;
            slot.then(|| &branch.slots[branch.slot(bit)].node)
        };
        compare(node(a), node(b), depth + BITS, found);
    }
}

impl Facts {
    fn entry(&self, var: &Var) -> Option<&Entry> {
        let hash = hash(var);
        let mut branch = &self.root;
        let mut depth = 0;
        loop {
            match &branch.slots[branch.find(hash, var, depth)?].node {
                Node::Entry(entry) => return entry.is(hash, var).then_some(entry),
                Node::Branch(inner) => branch = inner,
            }
            depth += BITS;
        }
    }

    pub fn get(&self, var: &Var) -> Option<&Fact> {
        self.entry(var).map(|entry| &entry.fact)
    }

    pub fn contains_key(&self, var: &Var) -> bool {
        self.entry(var).is_some()
    }

    pub fn insert(&mut self, var: Var, fact: Fact) {
        if let Some(own) = self.get(&var)
            && own.is_same(&fact)
        {
            return;
        }
        let hash = hash(&var);
        Rc::make_mut(&mut self.root).insert(Rc::new(Entry { hash, var, fact }), 0);
    }

    pub fn remove(&mut self, var: &Var) {
        if self.contains_key(var) {
            Rc::make_mut(&mut self.root).remove(hash(var), var, 0);
        }
    }

    /// Changes the entries of some kinds. It may get to see others as well.
    pub fn update(&mut self, among: Marks, mut change: impl FnMut(&Var, &Fact) -> Change) {
        let mut changes = Vec::new();
        self.root
            .visit(among, &mut |entry| match change(&entry.var, &entry.fact) {
                Change::Keep => {}
                Change::Set(fact) => changes.push((Rc::clone(entry), Some(fact))),
                Change::Drop => changes.push((Rc::clone(entry), None)),
            });
        for (entry, fact) in changes {
            match fact {
                Some(fact) => self.insert(entry.var.clone(), fact),
                None => Rc::make_mut(&mut self.root).remove(entry.hash, &entry.var, 0),
            }
        }
    }

    /// The entries of some kinds, perhaps with others.
    pub fn among(&self, among: Marks) -> Vec<(&Var, &Fact)> {
        let mut found = Vec::new();
        self.root
            .visit(among, &mut |entry| found.push((&entry.var, &entry.fact)));
        found
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Var, &Fact)> {
        self.among(Marks::ALL).into_iter()
    }

    /// The variables that the two know different things about, or that only one
    /// of them knows. Facts may still be equal.
    pub fn differences<'a>(&'a self, other: &'a Self) -> Vec<Pair<'a>> {
        let mut found = Vec::new();
        if !Rc::ptr_eq(&self.root, &other.root) {
            compare_branches(&self.root, &other.root, 0, &mut |pair| found.push(pair));
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::super::value::Val;
    use super::*;
    use crate::lower::Up;
    use std::collections::HashMap;

    /// Numbers that look random, but are the same each time.
    struct Dice(u64);

    impl Dice {
        fn roll(&mut self, sides: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            (self.0 >> 33) % sides
        }

        fn var(&mut self) -> Var {
            let reg = self.roll(300) as i64;
            match self.roll(4) {
                0 => Var::Reg(reg),
                1 => Var::Firm(Rc::new(Var::Upval(Up(reg, None)))),
                2 => Var::Temp(format!("{reg}").into()),
                _ => Var::Vararg(reg),
            }
        }

        fn fact(&mut self) -> Fact {
            let value = self.roll(5) as i64;
            match self.roll(3) {
                0 => Fact::Same(value),
                1 => Fact::True(None),
                _ => Val::int(value).into(),
            }
        }
    }

    fn check(facts: &Facts, model: &HashMap<Var, Fact>) {
        assert_eq!(facts.iter().count(), model.len());
        for (var, fact) in model {
            assert_eq!(facts.get(var), Some(fact));
        }
    }

    #[test]
    fn works_like_a_map() {
        let mut dice = Dice(7);
        let mut all = vec![(Facts::default(), HashMap::new())];
        for _ in 0..20_000 {
            let at = dice.roll(all.len() as u64) as usize;
            if all.len() < 8 {
                all.push(all[at].clone());
            }
            let (facts, model) = &mut all[at];
            let var = dice.var();
            match dice.roll(12) {
                0..7 => {
                    let fact = dice.fact();
                    facts.insert(var.clone(), fact.clone());
                    model.insert(var, fact);
                }
                7..11 => {
                    facts.remove(&var);
                    model.remove(&var);
                }
                _ => {
                    let reg = dice.roll(5) as i64;
                    facts.update(Marks::about(reg), |var, fact| match (var, fact) {
                        (Var::Reg(_), Fact::Same(of)) if *of == reg => Change::Set(Fact::False),
                        (_, Fact::Same(of)) if *of == reg => Change::Drop,
                        _ => Change::Keep,
                    });
                    model.retain(|var, fact| {
                        let is_it = *fact == Fact::Same(reg);
                        if is_it && matches!(var, Var::Reg(_)) {
                            *fact = Fact::False;
                            return true;
                        }
                        !is_it
                    });
                }
            }
        }
        for (facts, model) in &all {
            check(facts, model);
        }
        for (a, x) in &all {
            for (b, y) in &all {
                let found = a.differences(b);
                let mut real = 0;
                for (var, fact, other) in found {
                    assert_eq!((fact, other), (x.get(var), y.get(var)));
                    real += usize::from(fact != other);
                }
                let gone = x.keys().filter(|var| !y.contains_key(var)).count();
                let new = y.iter().filter(|(var, fact)| x.get(var) != Some(fact));
                assert_eq!(real, gone + new.count());
            }
        }
    }
}
