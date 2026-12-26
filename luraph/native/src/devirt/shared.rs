//! Which functions share which variables, and what they do with them.
//!
//! What the walk knows about the registers of a function holds on the way to
//! an instruction. A closure runs at times of its own, so it may only rely on
//! what a captured variable holds at all of them. That follows from where its
//! parent calls it or gives it away, from what the parent assigns from there
//! on, and from what all functions that share the variable assign to it.
//!
//! What the closures do is known from the last lift. This one notes what it
//! takes for granted about them as claims: if one turns out to be wrong, the
//! script has to be lifted again.

use super::facts::written as written_later;
use super::facts::{
    CARRIED, Dict, Fact, Facts, Var, dependents, eval, forget, formula, is_firm, mark_firm,
    mark_formula,
};
use super::formula::{F, Formula};
use super::given;
use super::lifter::Lifter;
use super::model::{Model, address};
use super::trie::{Change, Marks};
use super::value::*;
use crate::lower::Up;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// Keys are random 32-bit numbers. Hardly any is less, and hardly any number of
/// a script is more.
const LEAST_KEY: f64 = 16_777_216.0;

/// A function, alike in every run of the script: its interpreter and the path
/// of its prototype.
pub type Id = (usize, &'static str);

/// The `Id` for a path. Each is kept once, for good.
pub fn id(model: &'static Model, path: &str) -> Id {
    thread_local!(static PATHS: RefCell<HashSet<&'static str>> = RefCell::default());
    let path = PATHS.with_borrow_mut(|paths| {
        paths.get(path).copied().unwrap_or_else(|| {
            let path: &'static str = Box::leak(path.into());
            paths.insert(path);
            path
        })
    });
    (address(model), path)
}

/// A function that is known, and what it did in the last lift.
#[derive(Clone, Debug)]
pub struct Function {
    pub id: Id,
    pub effects: Rc<Effects>,
}

/// What every function that sees a variable may rely on.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Held {
    /// A number of Luraph's, by its bits.
    Number(u64),
    /// An integer of the script's own. Only jumps rely on which: branches that
    /// test it are part of the script.
    Own(i64),
    /// Another number of the script's own, by its bits. Jumps rely on it, too:
    /// they have it divided by a power of two.
    Fraction(u64),
    /// Anything but nil and false.
    Truthy,
    /// This function.
    Function(Id),
}

/// What variables hold whenever a function runs.
pub type Known = Map<Var, Held>;

impl Held {
    pub fn number(value: f64) -> Self {
        Self::Number(value.to_bits())
    }

    fn of(var: &Var, facts: &Facts) -> Option<Self> {
        let mut fact = facts.get(var);
        if let Some(Fact::Same(source)) = fact {
            fact = facts.get(&Var::Reg(*source));
        }
        match fact.and_then(Fact::value) {
            Some(Val::Num(value)) if facts.contains_key(&Var::Key(Rc::new(var.clone()))) => {
                Some(Self::number(*value))
            }
            Some(Val::Num(value)) if value.is_finite() => Some(match whole(*value) {
                Some(value) => Self::Own(value),
                None => Self::Fraction(value.to_bits()),
            }),
            Some(Val::Bool(_)) => None,
            _ => {
                if let Some(id) = fact.and_then(Fact::id) {
                    return Some(Self::Function(id));
                }
                if let Some(Fact::Bounds(from, to)) = fact
                    && from == to
                {
                    return Some(Self::Own(*from));
                }
                if let Some(Fact::Fraction(bits)) = fact {
                    return Some(Self::Fraction(*bits));
                }
                let firm = facts.contains_key(&Var::Firm(Rc::new(var.clone())))
                    || fact.and_then(Fact::truth) == Some(true);
                firm.then_some(Self::Truthy)
            }
        }
    }

    /// The number, if it is one of Luraph's.
    pub fn num(self) -> Option<f64> {
        match self {
            Self::Number(bits) => Some(f64::from_bits(bits)),
            Self::Own(_) | Self::Fraction(_) | Self::Truthy | Self::Function(_) => None,
        }
    }

    /// Whether a fact about the variable follows from it.
    fn says(self, about: &Var, fact: &Fact) -> bool {
        match about {
            Var::Key(_) => self.num().is_some(),
            Var::Firm(_) => true,
            _ => match self {
                Self::Own(value) => *fact == Fact::Bounds(value, value),
                Self::Fraction(bits) => *fact == Fact::Fraction(bits),
                Self::Function(id) => fact.id() == Some(id),
                held => held.num().is_some() && fact.num() == held.num(),
            },
        }
    }

    /// Sets what it says about a variable.
    pub fn note(self, var: &Var, effects: &AllEffects, facts: &mut Facts) {
        if let Some(value) = self.num() {
            facts.insert(var.clone(), Val::Num(value).into());
            mark(var, Some(true), facts);
        }
        if let Self::Own(value) = self {
            facts.insert(var.clone(), Fact::Bounds(value, value));
        }
        if let Self::Fraction(bits) = self {
            facts.insert(var.clone(), Fact::Fraction(bits));
        }
        if let Self::Function(id) = self
            && let Some(effects) = effects.get(&id).filter(|effects| !effects.unknown)
        {
            let effects = Rc::clone(effects);
            let function = Rc::new(Function { id, effects });
            facts.insert(var.clone(), Fact::Function(function));
        }
        mark_firm(var, true, facts);
    }
}

/// Whether a constant is as large as the numbers that Luraph makes up.
pub fn is_key(value: f64) -> bool {
    whole(value).is_some_and(|value| value.unsigned_abs() >= 1 << 16)
}

/// Whether Luraph made up the number that an expression gives: the operands of
/// its tests are large, or computed from such. If so, whether the walk is
/// certain of it and did not have to guess.
pub fn key(expr: &Expr, facts: &Facts) -> Option<bool> {
    let marked = |var: Var| {
        let mark = facts.get(&Var::Key(Rc::new(var)))?;
        mark.truth()
    };
    match expr {
        Expr::Const(Val::Num(value)) => is_key(*value).then_some(true),
        Expr::Reg(reg) => marked(Var::Reg(reg.n)),
        Expr::Upval(up) => marked(Var::Upval(*up)),
        Expr::Vararg(index) => marked(Var::Vararg(*index)),
        Expr::TempVal(name, at) => {
            let temp = Var::Temp(Rc::clone(name));
            match facts.get(&Var::Formula(Rc::new(temp.clone()))) {
                Some(Fact::Formulas(found)) if !found.contains_key(at) => None,
                _ => marked(temp),
            }
        }
        Expr::Bin(_, a, b) => both(key(a, facts), key(b, facts)),
        Expr::Un(_, value) | Expr::Index(value, _) => key(value, facts),
        Expr::List(list) => {
            let items = list.items.borrow();
            let keys = items
                .iter()
                .filter_map(Val::sym)
                .map(|item| key(item, facts));
            keys.fold(None, both)
        }
        _ => None,
    }
}

/// `key` of a value that is made of two.
pub fn both(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a && b),
        (a, b) => a.or(b),
    }
}

pub fn mark(var: &Var, key: Option<bool>, facts: &mut Facts) {
    let mark = Var::Key(Rc::new(var.clone()));
    match key {
        Some(true) => facts.insert(mark, Fact::True(None)),
        Some(false) => facts.insert(mark, Fact::False),
        None => facts.remove(&mark),
    };
}

fn meet(a: Option<Held>, b: Option<Held>) -> Option<Held> {
    let (a, b) = (a?, b?);
    Some(if a == b { a } else { Held::Truthy })
}

/// The upvalues of the function that held one of Luraph's keys whenever the
/// real run called it. Some are only made there, from what the environment
/// does.
pub fn seen(lf: &Lifter<'_, '_>) -> Known {
    let seen = lf.dump.seen_upvalues(&lf.proto).into_iter().flatten();
    let keys = seen.filter(|(_, value)| {
        (LEAST_KEY..=f64::from(u32::MAX)).contains(*value) && whole(**value).is_some()
    });
    keys.map(|(slot, value)| (Var::Upval(Up(*slot, None)), Held::number(*value)))
        .collect()
}

/// How a function uses one that it captures.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Use {
    /// Only calls it, always with these constants among the arguments.
    Called(BTreeMap<i64, Held>),
    /// Anything may call it.
    Given,
}

impl Use {
    fn join(&mut self, other: &Self) {
        match (&mut *self, other) {
            (Self::Called(known), Self::Called(other)) => {
                known.retain(|at, value| other.get(at) == Some(value));
            }
            _ => *self = Self::Given,
        }
    }
}

/// What a function does outside of its own variables, itself or in functions
/// that it makes.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Effects {
    /// It has no prototype to follow: it may do anything.
    pub unknown: bool,
    /// The arguments that it may change or keep, by position. 0 is any.
    pub spoils: BTreeSet<i64>,
    /// What it assigns to its upvalues.
    writes: BTreeMap<Up, Option<Held>>,
    /// What it does with the functions they hold.
    uses: BTreeMap<Up, Use>,
    /// It runs code that may run any function.
    calls_out: bool,
    /// What it always returns, by position.
    returns: Option<BTreeMap<i64, F>>,
    /// What its upvalues hold whenever it returns.
    leaves: Option<BTreeMap<Up, F>>,
    /// It may return, or wait for something.
    goes_on: bool,
}

pub type AllEffects = HashMap<Id, Rc<Effects>>;

/// Keeps what is the same in both.
fn agree<K: Ord + Clone>(known: &mut Option<BTreeMap<K, F>>, other: &Option<BTreeMap<K, F>>) {
    match (known, other) {
        (Some(known), Some(other)) => known.retain(|at, value| other.get(at) == Some(value)),
        (known @ None, other) => known.clone_from(other),
        _ => {}
    }
}

impl Effects {
    pub fn unknown() -> Self {
        Self {
            unknown: true,
            ..Self::default()
        }
    }

    /// Those of a function that stays plain Luau, but for what it does with
    /// its upvalues.
    pub fn plain() -> Self {
        Self {
            spoils: [0].into(),
            calls_out: true,
            returns: Some(BTreeMap::new()),
            leaves: Some(BTreeMap::new()),
            goes_on: true,
            ..Self::default()
        }
    }

    /// Whether it never returns, but keeps the script busy for good. v15.2
    /// calls such a function if it finds something wrong. The code after the
    /// call uses keys that make no sense.
    pub fn hangs(&self) -> bool {
        !self.unknown && !self.goes_on
    }

    pub fn write(&mut self, up: Up, value: Option<Held>) {
        let known = self.writes.entry(up).or_insert(value);
        *known = meet(*known, value);
    }

    pub fn apply(&mut self, up: Up, how: &Use) {
        let known = self.uses.entry(up).or_insert_with(|| how.clone());
        known.join(how);
    }

    pub fn add(&mut self, other: &Self) {
        for (up, value) in &other.writes {
            self.write(*up, *value);
        }
        for (up, how) in &other.uses {
            self.apply(*up, how);
        }
        self.calls_out |= other.calls_out;
        self.unknown |= other.unknown;
        self.goes_on |= other.goes_on;
        self.spoils.extend(&other.spoils);
        self.end(&other.returns, &other.leaves);
    }

    /// Adds one more way to return.
    fn end(&mut self, returns: &Option<BTreeMap<i64, F>>, leaves: &Option<BTreeMap<Up, F>>) {
        agree(&mut self.returns, returns);
        agree(&mut self.leaves, leaves);
    }

    /// Adds what a closure made here does with the upvalues handed on to it.
    /// `holds` names the functions in its upvalues.
    pub fn hand_on(&mut self, closure: &Closure, effects: &Self, holds: &Holds) {
        for (slot, upvalue) in closure.numbered() {
            let up = Up(slot, None);
            if let Val::Frame(own) = upvalue {
                for (Up(index, reg), value) in &effects.writes {
                    if *index == slot && reg.is_some() {
                        self.write(Up(*own, *reg), *value);
                    }
                }
            }
            let value = effects.writes.get(&up);
            if let Some(value) = value.or(effects.unknown.then_some(&None))
                && let Some(Var::Upval(own)) = variable(closure, upvalue)
            {
                self.write(own, *value);
            }
            let how = effects.uses.get(&up);
            if let Some(how) = how.or(effects.unknown.then_some(&Use::Given)) {
                for source in holds.get(&(closure.id.get(), slot)).into_iter().flatten() {
                    if let Source::Upvalue(own) = source {
                        self.apply(*own, how);
                    }
                }
            }
        }
    }
}

/// What a lift took for granted about a function.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Claim {
    /// It assigns nothing to an upvalue, or only this.
    Writes(Id, i64, Option<Held>),
    /// It passes the function in an upvalue these arguments, if it calls it.
    Passes(Id, i64, BTreeMap<i64, Held>),
    /// It always returns this at a position.
    Returns(Id, i64, F),
    /// An upvalue always holds this when it returns.
    Leaves(Id, i64, F),
    /// It leaves the table that it gets at a position as it is.
    Spares(Id, i64),
    /// It never returns.
    Hangs(Id),
}

impl Claim {
    pub fn holds(&self, effects: &AllEffects) -> bool {
        match self {
            Self::Writes(id, slot, allowed) => {
                let written = effects
                    .get(id)
                    .and_then(|of| of.writes.get(&Up(*slot, None)));
                written.is_none_or(|value| allowed.is_some() && meet(*allowed, *value) == *allowed)
            }
            Self::Passes(id, slot, known) => {
                match effects.get(id).and_then(|of| of.uses.get(&Up(*slot, None))) {
                    None => true,
                    Some(Use::Given) => false,
                    Some(Use::Called(passed)) => known
                        .iter()
                        .all(|(at, value)| passed.get(at) == Some(value)),
                }
            }
            Self::Returns(id, at, value) => effects.get(id).is_some_and(|of| {
                let returns = of.returns.as_ref();
                returns.is_none_or(|returns| returns.get(at) == Some(value))
            }),
            Self::Leaves(id, slot, value) => effects.get(id).is_some_and(|of| {
                let leaves = of.leaves.as_ref();
                leaves.is_none_or(|leaves| leaves.get(&Up(*slot, None)) == Some(value))
            }),
            Self::Hangs(id) => effects.get(id).is_some_and(|of| of.hangs()),
            Self::Spares(id, at) => effects.get(id).is_some_and(|of| {
                !of.unknown && !of.spoils.contains(at) && !of.spoils.contains(&0)
            }),
        }
    }
}

/// A function that a register may hold: one made here, by its number, or the
/// one in an upvalue.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Source {
    Closure(usize),
    Upvalue(Up),
}

/// An upvalue of a closure: its number and the slot.
pub type Slot = (usize, i64);
/// The functions in the upvalues of closures.
pub type Holds = Map<Slot, BTreeSet<Source>>;

/// What the last pass over a function finds out about its closures.
#[derive(Default)]
pub struct Notes {
    /// What a shared variable holds wherever the closure may run.
    seen: Map<Slot, Option<Held>>,
    /// What an upvalue holds where the closure is made.
    made: Map<Slot, Option<Held>>,
    /// What the variable gets while the closure shares it. v15.2 stores the
    /// key of a function in a variable once that is made.
    later: Map<Slot, Option<Held>>,
    /// Upvalues that are the same variable.
    same: HashSet<(Slot, Slot)>,
    /// How closures are used, by number.
    uses: BTreeMap<usize, Use>,
    pub effects: Effects,
    pub claims: HashSet<Claim>,
    /// The function can return.
    pub returns: bool,
    /// The last instruction ran code that may run any function.
    loud: bool,
}

impl Notes {
    pub fn was_loud(&mut self) -> bool {
        std::mem::take(&mut self.loud)
    }

    /// The function may return.
    pub fn goes_on(&mut self) {
        self.effects.goes_on = true;
    }
}

/// What a walk found out, for the functions around.
#[derive(Default)]
pub struct Summary {
    pub effects: Effects,
    pub claims: HashSet<Claim>,
}

/// The variable of the closure's parent that an upvalue shares with it. Others
/// hold copies.
pub fn variable(closure: &Closure, upvalue: &Val) -> Option<Var> {
    Some(match upvalue {
        Val::RegBox(reg) => Var::Reg(*reg),
        Val::Boxed(up) => Var::Upval(Up(*up, None)),
        Val::Table(table) => match register_box(upvalue) {
            Some(regs) => Var::Reg(*regs.first()?),
            None => table.values().iter().find_map(|value| match value {
                Val::Boxed(up) => Some(Var::Upval(Up(*up, None))),
                _ => None,
            })?,
        },
        Val::Expr(expr) => match &**expr {
            Expr::Reg(reg) if closure.by_reference() => Var::Reg(reg.n),
            Expr::Upval(up) => Var::Upval(*up),
            _ => return None,
        },
        _ => return None,
    })
}

/// Library functions that neither run functions of the script nor change the
/// tables they get.
fn is_quiet(name: &str) -> bool {
    let quiet = [
        "type",
        "typeof",
        "tostring",
        "tonumber",
        "print",
        "warn",
        "ipairs",
        "pairs",
        "next",
        "select",
        "unpack",
        "rawget",
        "rawlen",
        "rawequal",
        "tick",
        "time",
        "table.unpack",
        "table.concat",
        "table.find",
        "table.pack",
        "table.create",
    ];
    let libraries = [
        "bit32.",
        "math.",
        "buffer.",
        "utf8.",
        "os.",
        "string.",
        "CFrame.",
        "Color3.",
        "Vector3.",
        "Vector2.",
        "UDim2.",
        "UDim.",
        "BrickColor.",
        "TweenInfo.",
        "NumberRange.",
        "NumberSequence.",
        "ColorSequence.",
    ];
    name != "string.gsub"
        && (quiet.contains(&name) || libraries.iter().any(|library| name.starts_with(library)))
}

fn sources(expr: &Expr, facts: &Facts) -> Rc<[Source]> {
    match expr {
        Expr::Reg(reg) => match facts.get(&Var::Sources(reg.n)) {
            Some(Fact::Sources(found)) => Rc::clone(found),
            _ => Rc::default(),
        },
        Expr::Closure(closure) => [Source::Closure(closure.id.get())].into(),
        Expr::Upval(up) => [Source::Upvalue(*up)].into(),
        _ => Rc::default(),
    }
}

/// Whether reading it may run a metamethod, or code that waits for a signal.
fn touches(expr: &Expr, facts: &Facts) -> bool {
    expr.any(&mut |expr| match expr {
        Expr::Index(object, _) => !matches!(
            eval(object, facts),
            Some(Fact::Table(_) | Fact::Const(_) | Fact::Global(_))
        ),
        _ => false,
    })
}

/// Prepares an assignment of `value` to a variable: the functions that it may
/// hold then.
pub fn take(value: &Expr, facts: &mut Facts, lf: &mut Lifter<'_, '_>) -> Rc<[Source]> {
    match value {
        Expr::Closure(closure) => make(closure, facts, lf),
        Expr::Reg(_) | Expr::Const(_) | Expr::Upval(_) => {}
        value => {
            give_parts(value, facts, lf);
            if touches(value, facts) {
                run_others(facts, lf);
            }
        }
    }
    sources(value, facts)
}

/// Goes on once a variable has its new value.
pub fn assigned(var: &Var, from: Rc<[Source]>, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    if let Var::Reg(reg) = var {
        let key = Var::Sources(*reg);
        match from.is_empty() {
            true => facts.remove(&key),
            false => facts.insert(key, Fact::Sources(Rc::clone(&from))),
        };
    }
    for (id, slot) in lf.sharing.get(var).cloned().unwrap_or_default() {
        if !facts.contains_key(&Var::Open(id, slot)) {
            continue;
        }
        if !from.is_empty() {
            lf.holds.entry((id, slot)).or_default().extend(from.iter());
        }
        if let Some(notes) = &mut lf.notes {
            let held = Held::of(var, facts);
            let known = notes.later.entry((id, slot)).or_insert(held);
            *known = meet(*known, held);
        }
        if facts.contains_key(&Var::Loose(id)) {
            see(id, Some(slot), facts, lf);
            for source in from.iter() {
                if let Source::Closure(held) = source {
                    loosen(*held, facts, lf);
                }
            }
        }
    }
}

/// An assignment to an upvalue.
pub fn assign_upvalue(up: Up, value: &Expr, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let from = take(value, facts, lf);
    given::keep(value, facts, lf);
    give(value, facts, lf);
    let var = Var::Upval(up);
    let firm = is_firm(value, facts);
    let number = formula(value, facts);
    mark(&var, key(value, facts), facts);
    mark_formula(&var, number, facts);
    match eval(value, facts) {
        Some(
            fact @ (Fact::Const(_)
            | Fact::Global(_)
            | Fact::True(_)
            | Fact::Function(_)
            | Fact::False),
        ) => facts.insert(var.clone(), fact),
        _ => facts.remove(&var),
    };
    mark_firm(&var, firm, facts);
    if let Some(notes) = &mut lf.notes {
        notes.effects.write(up, Held::of(&var, facts));
    }
    assigned(&var, from, facts, lf);
}

/// A closure is made: it shares variables from now on.
fn make(closure: &Rc<Closure>, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let id = closure.id.get();
    let shared: Vec<(i64, Option<Var>)> = closure
        .numbered()
        .map(|(slot, upvalue)| (slot, variable(closure, upvalue)))
        .collect();
    // It may assign to the registers that it shares.
    let mut upvalues = closure.numbered();
    if !upvalues.any(|(_, value)| matches!(value, Val::Regs)) {
        let regs = shared.iter().filter_map(|(_, var)| match var {
            Some(Var::Reg(reg)) => Some(*reg),
            _ => None,
        });
        written_later(regs, facts);
    } else {
        facts.remove(&Var::Written);
    }
    // One from an earlier turn of a loop may still be around, with variables
    // that are still the same.
    let around = shared.iter().any(|(slot, var)| {
        matches!(var, Some(Var::Reg(_))) && facts.contains_key(&Var::Open(id, *slot))
    });
    if !around {
        facts.remove(&Var::Loose(id));
    }
    for ((slot, var), (_, upvalue)) in shared.into_iter().zip(closure.numbered()) {
        if lf.notes.is_some() {
            closure
                .known
                .borrow_mut()
                .extend(frame(slot, upvalue, facts, lf));
        }
        let copied = match upvalue {
            Val::Expr(expr) => expr.reg().map(Var::Reg),
            _ => None,
        };
        let Some(of) = var.clone().or(copied) else {
            continue;
        };
        let from = match &of {
            Var::Reg(reg) => sources(&super::value::reg(*reg), facts),
            Var::Upval(up) => [Source::Upvalue(*up)].into(),
            _ => Rc::default(),
        };
        if let Var::Reg(reg) = &of {
            given::keep(&super::value::reg(*reg), facts, lf);
        }
        if !from.is_empty() {
            lf.holds.entry((id, slot)).or_default().extend(from.iter());
        }
        if let Some(notes) = &mut lf.notes {
            let held = Held::of(&of, facts);
            let known = notes.made.entry((id, slot)).or_insert(held);
            *known = meet(*known, held);
            if var.is_some() {
                let others = lf.sharing.get(&of).into_iter().flatten();
                let open = others.filter(|(id, slot)| facts.contains_key(&Var::Open(*id, *slot)));
                notes.same.extend(open.map(|other| (*other, (id, slot))));
            }
        }
        if let Some(Fact::Table(_) | Fact::Const(_)) = facts.get(&of) {
            share_table(&of, facts);
        }
        if var.is_some() {
            facts.insert(Var::Open(id, slot), Fact::True(None));
        }
    }
}

/// The numbers in the registers of a captured frame.
fn frame(slot: i64, upvalue: &Val, facts: &Facts, lf: &Lifter<'_, '_>) -> Known {
    let mut known = Known::default();
    let mut add = |reg: i64, value: f64| {
        let var = Var::Upval(Up(slot, Some(reg)));
        known.entry(var).or_insert(Held::number(value));
    };
    for (var, fact) in facts.iter() {
        let reg = match (upvalue, var) {
            (Val::Regs, Var::Reg(reg)) if *reg < CARRIED => *reg,
            (Val::Frame(frame), Var::Upval(Up(of, Some(reg)))) if of == frame => *reg,
            _ => continue,
        };
        if let Some(value) = fact.num() {
            add(reg, value);
        }
    }
    if matches!(upvalue, Val::Regs) {
        for (reg, value) in &lf.constants {
            add(*reg, *value);
        }
    }
    known
}

/// The scope of a captured register ends: closures keep its last value.
pub fn close(reg: i64, facts: &mut Facts, lf: &Lifter<'_, '_>) {
    for (id, slot) in lf.sharing.get(&Var::Reg(reg)).into_iter().flatten() {
        facts.remove(&Var::Open(*id, *slot));
    }
}

/// Notes what the variables of a closure, or one of them, hold where it may
/// run.
fn see(id: usize, only: Option<i64>, facts: &Facts, lf: &mut Lifter<'_, '_>) {
    let Some(notes) = &mut lf.notes else {
        return;
    };
    let closure = &lf.children[id];
    for (slot, upvalue) in closure.numbered() {
        if only.is_some_and(|only| only != slot) || !facts.contains_key(&Var::Open(id, slot)) {
            continue;
        }
        if let Some(var) = variable(closure, upvalue) {
            let held = Held::of(&var, facts);
            let known = notes.seen.entry((id, slot)).or_insert(held);
            *known = meet(*known, held);
        }
    }
}

/// The closures that run when this one does, and whether it gives them away.
fn used(id: usize, lf: &Lifter<'_, '_>) -> Vec<(usize, bool)> {
    let closure = &lf.children[id];
    let effects = closure.effects.borrow();
    let mut found = Vec::new();
    for slot in 1..=closure.upvalues.len() as i64 {
        let given = match effects.as_deref() {
            Some(effects) if !effects.unknown => match effects.uses.get(&Up(slot, None)) {
                Some(how) => *how == Use::Given,
                None => continue,
            },
            effects => effects.is_some(),
        };
        for source in lf.holds.get(&(id, slot)).into_iter().flatten() {
            if let Source::Closure(held) = source {
                found.push((*held, given));
            }
        }
    }
    found
}

/// Anything may run the closure from here on.
fn loosen(id: usize, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let mut found = vec![id];
    let mut at = 0;
    while let Some(&id) = found.get(at) {
        // Even if an earlier turn of a loop gave it away already: the first
        // turn has not.
        facts.insert(Var::Loose(id), Fact::True(None));
        see(id, None, facts, lf);
        for (held, _) in used(id, lf) {
            if !found.contains(&held) {
                found.push(held);
            }
        }
        at += 1;
    }
}

/// The closure runs now. Whether code runs that may run any other.
fn run(
    id: usize,
    facts: &mut Facts,
    lf: &mut Lifter<'_, '_>,
    visited: &mut BTreeSet<usize>,
) -> bool {
    if !visited.insert(id) {
        return false;
    }
    see(id, None, facts, lf);
    let mut calls_out = {
        let effects = lf.children[id].effects.borrow();
        effects
            .as_ref()
            .is_some_and(|effects| effects.calls_out || effects.unknown)
    };
    for (held, given) in used(id, lf) {
        if given {
            loosen(held, facts, lf);
        }
        calls_out |= run(held, facts, lf, visited);
    }
    written(id, facts, lf);
    calls_out
}

/// Whether a function may assign nothing but this to an upvalue: what it did
/// in the last lift can come from not knowing what the upvalue holds. A lift
/// that is wrong about that says so.
fn is_worth_a_try(closure: &Closure, slot: i64, held: Held, lf: &Lifter<'_, '_>) -> bool {
    let id = *closure.key.borrow();
    id.is_some_and(|id| !lf.refuted.contains(&Claim::Writes(id, slot, Some(held))))
}

/// What a variable holds after a function may have run that shares it, if it
/// held this before.
fn after(closure: &Closure, slot: i64, held: Held, lf: &Lifter<'_, '_>) -> Option<Held> {
    let effects = closure.effects.borrow();
    let written = match effects.as_deref() {
        Some(effects) if effects.unknown => return None,
        Some(effects) => match effects.writes.get(&Up(slot, None)) {
            Some(value) => *value,
            None => return Some(held),
        },
        None => None,
    };
    if held.num().is_some() && is_worth_a_try(closure, slot, held, lf) {
        return Some(held);
    }
    let met = meet(Some(held), written);
    met.or_else(|| is_worth_a_try(closure, slot, Held::Truthy, lf).then_some(Held::Truthy))
}

/// The closure may have changed the variables that it shares.
fn written(id: usize, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let closure = Rc::clone(&lf.children[id]);
    if !closure.frames().is_empty() {
        forget(facts, &lf.captured);
    }
    for (slot, upvalue) in closure.numbered() {
        if !facts.contains_key(&Var::Open(id, slot)) {
            continue;
        }
        let Some(var) = variable(&closure, upvalue) else {
            continue;
        };
        let fact = facts.get(&var);
        let held = Held::of(&var, facts);
        if fact.is_none() && held.is_none() {
            continue;
        }
        let is_written = match closure.effects.borrow().as_deref() {
            Some(effects) => effects.unknown || effects.writes.contains_key(&Up(slot, None)),
            None => !matches!(fact, Some(Fact::Global(_))),
        };
        let left = held.and_then(|held| after(&closure, slot, held, lf));
        let is_same = left.is_some_and(|left| left != Held::Truthy && Some(left) == held);
        if !is_written || left.is_some() {
            let number = held.filter(|held| held.num().is_some());
            let only = if is_written { left } else { number };
            if let (Some(notes), Some(id)) = (&mut lf.notes, *closure.key.borrow()) {
                notes.claims.insert(Claim::Writes(id, slot, only));
            }
        }
        if is_written && !is_same {
            // Functions that look for changes to the environment spoil a key of
            // their caller's if they find any. Otherwise it stays.
            let is_known = || {
                let effects = closure.effects.borrow();
                effects.as_ref().is_some_and(|effects| !effects.unknown)
            };
            let number = held.and_then(Held::num);
            if number.is_some_and(|number| number.abs() >= LEAST_KEY) && is_known() {
                mark(&var, Some(false), facts);
                continue;
            }
            dependents(&var, facts);
            facts.remove(&var);
            mark(&var, None, facts);
            mark_formula(&var, None, facts);
            mark_firm(&var, left.is_some(), facts);
        }
    }
}

/// Code runs that may run any function given away so far.
pub fn run_others(facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    if let Some(notes) = &mut lf.notes {
        notes.effects.calls_out = true;
        notes.loud = true;
    }
    let loose: Vec<usize> = facts
        .among(Marks::LOOSE)
        .into_iter()
        .filter_map(|(var, _)| match var {
            Var::Loose(id) => Some(*id),
            _ => None,
        })
        .collect();
    for id in loose {
        written(id, facts, lf);
    }
    // Nobody but Luraph's own code changes its constants.
    let keys: HashSet<Up> = facts
        .among(Marks::UPVAL)
        .into_iter()
        .filter_map(|(var, _)| match var {
            Var::Key(var) => match **var {
                Var::Upval(up) => Some(up),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let known = &lf.known;
    facts.update(Marks::UPVAL, |var, fact| match var.subject() {
        about @ Var::Upval(up)
            if !keys.contains(up) && !known.get(about).is_some_and(|held| held.says(var, fact)) =>
        {
            Change::Drop
        }
        _ => Change::Keep,
    });
    change_tables(facts);
}

/// The fields of tables that other functions see may have changed.
fn change_tables(facts: &mut Facts) {
    let mut changed: Vec<(Rc<Dict>, Rc<Dict>)> = Vec::new();
    facts.update(Marks::TABLE, |_, fact| {
        let Some(table) = fact.table() else {
            return Change::Keep;
        };
        if !table.loose || table.items.is_empty() || table.is_immutable() {
            return Change::Keep;
        }
        let known = changed.iter().find(|(old, _)| Rc::ptr_eq(old, table));
        let new = match known {
            Some((_, new)) => Rc::clone(new),
            None => {
                let new = Rc::new(Dict {
                    loose: true,
                    ..Dict::new(None)
                });
                changed.push((Rc::clone(table), Rc::clone(&new)));
                new
            }
        };
        Change::Set(Fact::Table(new))
    });
}

/// Other functions see the table that a variable names.
fn share_table(var: &Var, facts: &mut Facts) {
    let Some(table) = facts.get(var).and_then(Fact::table).cloned() else {
        return;
    };
    Dict::share(&table, facts);
}

/// Something else gets a value: it may call it or change it at any time.
pub fn give(value: &Expr, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    match value {
        Expr::Reg(reg) => share_table(&Var::Reg(reg.n), facts),
        Expr::Closure(closure) => make(closure, facts, lf),
        Expr::Upval(_) => {}
        value => return give_parts(value, facts, lf),
    }
    for source in sources(value, facts).iter() {
        use_source(*source, &Use::Given, lf);
        if let Source::Closure(id) = source {
            loosen(*id, facts, lf);
        }
    }
}

/// The items of a list or a table are given away with it.
fn give_parts(value: &Expr, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let items: Vec<E> = match value {
        Expr::List(list) => list
            .items
            .borrow()
            .iter()
            .filter_map(|item| item.sym().cloned())
            .collect(),
        Expr::NewTable(fields) => fields
            .iter()
            .flat_map(|(key, value)| key.iter().chain([value]))
            .cloned()
            .collect(),
        Expr::GenIter(args) => args.iter().flat_map(|args| args.items.clone()).collect(),
        _ => return,
    };
    for item in items {
        give(&item, facts, lf);
    }
}

pub fn give_all(args: &Args, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    for arg in &args.items {
        give(arg, facts, lf);
    }
}

fn use_source(source: Source, how: &Use, lf: &mut Lifter<'_, '_>) {
    let Some(notes) = &mut lf.notes else {
        return;
    };
    match source {
        Source::Upvalue(up) => notes.effects.apply(up, how),
        Source::Closure(id) => {
            let known = notes.uses.entry(id).or_insert_with(|| how.clone());
            known.join(how);
        }
    }
}

/// A call that may do more than give results. `name` is that of a library
/// function; `exact` if the register surely holds the closure it names.
pub fn call(
    func: &Expr,
    args: &Args,
    name: Option<&str>,
    exact: bool,
    facts: &mut Facts,
    lf: &mut Lifter<'_, '_>,
) {
    let from = sources(func, facts);
    if !from.is_empty() && lf.notes.is_some() {
        let mut passed = BTreeMap::new();
        for (at, arg) in (1..).zip(&args.items) {
            if let Some(value) = eval(arg, facts).and_then(|fact| fact.num())
                && key(arg, facts).is_some()
            {
                passed.insert(at, Held::number(value));
            }
        }
        for source in from.iter() {
            use_source(*source, &Use::Called(passed.clone()), lf);
        }
    }
    let quiet = name.is_some_and(is_quiet);
    for arg in &args.items {
        // A quiet function leaves a table as it is.
        let is_table = || matches!(eval(arg, facts), Some(Fact::Table(_) | Fact::Const(_)));
        if !quiet || !is_table() {
            give(arg, facts, lf);
        }
    }
    if quiet {
        return;
    }
    let mut calls_out = !exact;
    for source in from.iter() {
        if let Source::Closure(id) = source {
            calls_out |= run(*id, facts, lf, &mut BTreeSet::new());
        }
    }
    if calls_out {
        run_others(facts, lf);
    } else {
        change_tables(facts);
    }
}

/// The function returns: notes the numbers of Luraph's that it hands on.
pub fn returned(values: &Args, facts: &Facts, lf: &mut Lifter<'_, '_>) {
    given::keep_all(values, facts, lf);
    let Some(notes) = &mut lf.notes else {
        return;
    };
    notes.returns = true;
    let number = |expr: &Expr| {
        key(expr, facts)?;
        formula(expr, facts).filter(|formula| formula.is_closed())
    };
    let returns = (1..).zip(&values.items);
    let returns = returns.filter_map(|(at, value)| Some((at, number(value)?)));
    let returns = returns.collect();
    let known = facts.among(Marks::UPVAL).into_iter();
    let leaves = known.filter_map(|(var, _)| match var {
        Var::Upval(up) => Some((*up, number(&Expr::Upval(*up))?)),
        Var::Formula(var) => match **var {
            Var::Upval(up) => Some((up, number(&Expr::Upval(up))?)),
            _ => None,
        },
        _ => None,
    });
    let leaves = leaves.collect();
    notes.effects.end(&Some(returns), &Some(leaves));
}

/// What a call of a function with these arguments gives.
pub fn results(
    function: &Function,
    args: &[Option<F>],
    is_guess: bool,
    result: &Var,
    facts: &mut Facts,
    lf: &mut Lifter<'_, '_>,
) {
    let mut returns = BTreeMap::new();
    for (at, formula) in function.effects.returns.iter().flatten() {
        if let Some(found) = Formula::with(formula, args) {
            returns.insert(*at, found);
            if let Some(notes) = &mut lf.notes {
                let claim = Claim::Returns(function.id, *at, Rc::clone(formula));
                notes.claims.insert(claim);
            }
        }
    }
    if !returns.is_empty() {
        mark(result, Some(!is_guess), facts);
        let returns = Fact::Formulas(Rc::new(returns));
        facts.insert(Var::Formula(Rc::new(result.clone())), returns);
    }
}

/// Whether a call of this never returns.
pub fn hangs(func: &Expr, facts: &Facts, lf: &mut Lifter<'_, '_>) -> bool {
    let Some(function) = eval(func, facts).and_then(|fact| fact.function()) else {
        return false;
    };
    let hangs = function.effects.hangs() && !lf.refuted.contains(&Claim::Hangs(function.id));
    if let Some(notes) = lf.notes.as_mut().filter(|_| hangs) {
        notes.claims.insert(Claim::Hangs(function.id));
    }
    hangs
}

/// This closure was called with these arguments, and returned: what it hands
/// back. `is_guess` if the walk is not certain of the arguments.
pub fn answer(
    closure: &Rc<Closure>,
    args: &[Option<F>],
    is_guess: bool,
    result: &Var,
    facts: &mut Facts,
    lf: &mut Lifter<'_, '_>,
) {
    let effects = closure.effects.borrow().clone();
    let (Some(effects), Some(id)) = (effects, *closure.key.borrow()) else {
        return;
    };
    if effects.unknown {
        return;
    }
    let mut claims = Vec::new();
    let function = Function {
        id,
        effects: Rc::clone(&effects),
    };
    results(&function, args, is_guess, result, facts, lf);
    for (slot, upvalue) in closure.numbered() {
        let up = Up(slot, None);
        let left = effects.leaves.as_ref().and_then(|leaves| leaves.get(&up));
        let (Some(formula), true) = (left, effects.writes.contains_key(&up)) else {
            continue;
        };
        if let Some(var) = variable(closure, upvalue)
            && facts.contains_key(&Var::Open(closure.id.get(), slot))
            && let Some(found) = Formula::with(formula, args)
        {
            claims.push(Claim::Leaves(id, slot, Rc::clone(formula)));
            dependents(&var, facts);
            mark(&var, Some(!is_guess), facts);
            mark_firm(&var, true, facts);
            match found.constant() {
                Some(value) => {
                    facts.insert(var.clone(), Val::Num(value).into());
                    mark_formula(&var, None, facts);
                }
                None => {
                    facts.remove(&var);
                    mark_formula(&var, Some(found), facts);
                }
            }
        }
    }
    if let Some(notes) = &mut lf.notes {
        notes.claims.extend(claims);
    }
}

/// Something happened that the walk cannot follow.
pub fn lose_track(facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    given::lose_track(lf);
    let known = &lf.known;
    facts.update(Marks::ALL, |var, fact| match var.subject() {
        Var::Dead | Var::Open(..) | Var::Loose(_) => Change::Keep,
        about @ (Var::Upval(_) | Var::Vararg(_))
            if known.get(about).is_some_and(|held| held.says(var, fact)) =>
        {
            Change::Keep
        }
        _ => Change::Drop,
    });
    for id in 0..lf.children.len() {
        use_source(Source::Closure(id), &Use::Given, lf);
        loosen(id, facts, lf);
    }
}

/// The closures of which an upvalue is the same variable as this one.
fn family(slot: Slot, same: &Map<Slot, Vec<Slot>>) -> Vec<Slot> {
    let mut found = vec![slot];
    let mut at = 0;
    while let Some(slot) = found.get(at) {
        for other in same.get(slot).into_iter().flatten() {
            if !found.contains(other) {
                found.push(*other);
            }
        }
        at += 1;
    }
    found
}

/// Puts the notes of the last pass together: what each closure knows about its
/// variables whenever it runs.
pub fn conclude(lf: &mut Lifter<'_, '_>) -> Summary {
    let Some(notes) = lf.notes.take() else {
        return Summary::default();
    };
    let Notes {
        seen,
        made,
        later,
        same: pairs,
        mut uses,
        effects,
        mut claims,
        ..
    } = notes;
    let mut same: Map<Slot, Vec<Slot>> = Map::default();
    for (a, b) in pairs {
        same.entry(a).or_default().push(b);
        same.entry(b).or_default().push(a);
    }
    for child in &lf.children {
        let id = child.id.get();
        let mut known = child.known.take();
        'upvalues: for (slot, upvalue) in child.numbered() {
            let place = (id, slot);
            // Nothing runs some functions, as far as is known.
            let unused = || later.get(&place).or_else(|| made.get(&place));
            let held = seen.get(&place).or_else(unused);
            let Some(mut held) = held.copied().flatten() else {
                continue;
            };
            let mut relied = Vec::new();
            let of = variable(child, upvalue);
            if held.num().is_none()
                && let Some(var @ Var::Upval(_)) = &of
                && !lf.known.contains_key(var)
            {
                // Functions that this one knows nothing about see it too.
                continue;
            }
            if of.is_some() {
                for (other, at) in family(place, &same) {
                    let other = &lf.children[other];
                    match after(other, at, held, lf) {
                        Some(left) => held = left,
                        None => continue 'upvalues,
                    }
                    relied.extend(other.key.borrow().map(|id| (id, at)));
                }
            }
            claims.extend(
                relied
                    .into_iter()
                    .map(|(id, at)| Claim::Writes(id, at, Some(held))),
            );
            known.insert(Var::Upval(Up(slot, None)), held);
        }
        child.known.replace(known);
    }

    // What closures pass to the functions that they capture.
    let mut holders = Vec::new();
    for ((id, slot), sources) in &lf.holds {
        let holder = &lf.children[*id];
        for source in sources {
            let Source::Closure(held) = source else {
                continue;
            };
            match holder.effects.borrow().as_deref() {
                Some(effects) if effects.unknown => {
                    uses.insert(*held, Use::Given);
                }
                Some(effects) => {
                    if let Some(how) = effects.uses.get(&Up(*slot, None)) {
                        let known = uses.entry(*held).or_insert_with(|| how.clone());
                        known.join(how);
                    }
                }
                None => {}
            }
            holders.extend(holder.key.borrow().map(|key| (*held, key, *slot)));
        }
    }
    // Closures of one prototype are one function: its source says what all of
    // them know.
    let mut passed: Map<Result<i64, usize>, Use> = Map::default();
    let proto = |child: &Closure| {
        let table = child.proto.table().and_then(|table| table.tid);
        table.ok_or(child.id.get())
    };
    for (id, how) in &uses {
        let known = passed
            .entry(proto(&lf.children[*id]))
            .or_insert_with(|| how.clone());
        known.join(how);
    }
    let arguments = |child: &Closure| match passed.get(&proto(child)) {
        Some(Use::Called(known)) if !known.is_empty() => Some(known.clone()),
        _ => None,
    };
    for child in &lf.children {
        if let Some(known) = arguments(child) {
            let known = known
                .into_iter()
                .map(|(at, value)| (Var::Vararg(at), value));
            child.known.borrow_mut().extend(known);
        }
    }
    for (held, key, slot) in holders {
        if let Some(known) = arguments(&lf.children[held]) {
            claims.insert(Claim::Passes(key, slot, known));
        }
    }
    Summary { effects, claims }
}
