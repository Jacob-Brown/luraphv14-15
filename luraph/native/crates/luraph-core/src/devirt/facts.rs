//! What the walk knows about variables at an instruction, and how statements
//! and branches change it.

use super::builtins::arith;
use super::code::{End, FrameCall, Node, Outcome, State, Stmt};
use super::datatypes;
use super::formula::{F, Formula};
use super::given;
use super::lifter::Lifter;
use super::shared::{self, Function, Id, Source};
use super::trie::{Change, Marks};
use super::value::*;
use crate::lower::{Name, Op, UnOp, Up};
use indexmap::IndexMap;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Registers of locals the interpreter keeps between instructions.
pub const CARRIED: i64 = 800_000;
pub const CARRIED_END: i64 = 810_000;
/// No string or table is longer.
const LONGEST: i64 = 1 << 53;

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Var {
    Reg(i64),
    Upval(Up),
    Vararg(i64),
    Temp(Name),
    /// A hidden variable of a for loop, by name and depth.
    Pseudo(Name, i64),
    /// Luraph made up the number in this variable. The fact is false if it may
    /// not hold the number on every path: the walk guesses then.
    Key(Rc<Self>),
    /// This variable is neither nil nor false, although the script may test it.
    Firm(Rc<Self>),
    /// Set if the function in this variable gives a value that is neither nil
    /// nor false.
    Gives(Rc<Self>),
    /// Set if this variable has the type of the value in a register, from
    /// `type` or `typeof`.
    Type(Rc<Self>),
    /// What tests told about the size of the number in this variable. Scripts
    /// make such tests too, so only those that pick a key rely on it.
    Within(Rc<Self>),
    /// The number in this variable, in terms of others.
    Formula(Rc<Self>),
    /// The functions that a register may hold.
    Sources(i64),
    /// A closure, by number, still shares the variable in one of its upvalues.
    Open(usize, i64),
    /// Anything may run this closure.
    Loose(usize),
    /// The arguments of this function that a variable may come from.
    Given(Rc<Self>),
    /// The registers that got a value on some way here. All others still hold
    /// nil. If this is not known, any may have got one.
    Written,
    /// Set if no run comes here: a test before always goes to the other side.
    Dead,
}

impl Var {
    fn is_carried(&self) -> bool {
        matches!(self, Self::Reg(reg) if (CARRIED + 1..CARRIED_END).contains(reg))
    }

    /// The variable that this says something about.
    pub fn subject(&self) -> &Self {
        match self {
            Self::Key(var)
            | Self::Firm(var)
            | Self::Gives(var)
            | Self::Type(var)
            | Self::Within(var)
            | Self::Formula(var) => var,
            var => var,
        }
    }

    /// Whether it holds after two paths join if it held on one of them.
    fn is_possible(&self) -> bool {
        match self {
            Self::Sources(_) | Self::Open(..) | Self::Loose(_) | Self::Given(_) => true,
            Self::Key(var) => var.is_carried(),
            _ => false,
        }
    }
}

pub use super::trie::Facts;

/// See `Var::Dead`.
pub fn is_dead(facts: &Facts) -> bool {
    facts.contains_key(&Var::Dead)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    UDim,
    UDim2,
    Vector2,
    ControlPoint,
    Instance,
    Random,
}

impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Self::UDim => "UDim",
            Self::UDim2 => "UDim2",
            Self::Vector2 => "Vector2",
            Self::ControlPoint => "Path2DControlPoint",
            Self::Instance => "Instance",
            Self::Random => "Random",
        }
    }
}

/// A table of the script, or a datatype, with known fields. Changes make a
/// copy: the other paths keep theirs.
#[derive(Clone, Debug)]
pub struct Dict {
    pub kind: Option<Kind>,
    /// Of a Random.
    pub state: u64,
    pub items: IndexMap<Key, Data>,
    /// Other functions may see it.
    pub loose: bool,
    /// Nothing was ever stored in it.
    pub blank: bool,
}

impl Dict {
    pub fn new(kind: Option<Kind>) -> Self {
        Self {
            kind,
            state: 0,
            items: IndexMap::new(),
            loose: false,
            blank: false,
        }
    }

    /// A table without fields.
    fn blank() -> Self {
        Self {
            blank: true,
            ..Self::new(None)
        }
    }

    /// Whether nothing can change its fields.
    pub fn is_immutable(&self) -> bool {
        !matches!(self.kind, None | Some(Kind::Instance | Kind::Random))
    }

    /// Other functions see the table, with the tables inside it, from now on.
    pub fn share(table: &Rc<Self>, facts: &mut Facts) {
        if table.loose || table.is_immutable() {
            return;
        }
        let mut shared = Self::clone(table);
        shared.loose = true;
        for value in table.items.values() {
            if let Data::Dict(inner) = value {
                Self::share(inner, facts);
            }
        }
        replace(facts, table, &Rc::new(shared));
    }
}

#[derive(Clone, Debug)]
pub enum Data {
    Val(Val),
    Dict(Rc<Dict>),
    Range(f64, f64),
    /// See `Fact::Offset`.
    Offset(i64),
}

impl Data {
    pub fn val(&self) -> Option<&Val> {
        match self {
            Self::Val(value) => Some(value),
            _ => None,
        }
    }

    pub fn num(&self) -> Option<f64> {
        self.val()?.num()
    }

    pub fn dict(&self) -> Option<&Rc<Dict>> {
        match self {
            Self::Dict(dict) => Some(dict),
            _ => None,
        }
    }

    fn is(&self, dict: &Rc<Dict>) -> bool {
        self.dict().is_some_and(|own| Rc::ptr_eq(own, dict))
    }
}

impl PartialEq for Data {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Val(a), Self::Val(b)) => a.identical(b),
            (Self::Dict(a), Self::Dict(b)) => same_dict(a, b),
            (Self::Range(a, b), Self::Range(c, d)) => (a, b) == (c, d),
            (Self::Offset(a), Self::Offset(b)) => a == b,
            _ => false,
        }
    }
}

fn same_dict(a: &Rc<Dict>, b: &Rc<Dict>) -> bool {
    Rc::ptr_eq(a, b)
        || a.kind == b.kind
            && a.state == b.state
            && a.loose == b.loose
            && a.blank == b.blank
            && a.items == b.items
}

#[derive(Clone, Debug)]
pub enum Fact {
    Const(Data),
    /// A table the script made, with these fields among others.
    Table(Rc<Dict>),
    Global(Name),
    /// A function of the interpreter that the script gets, by its source.
    Code(Name),
    /// Neither nil nor false; perhaps this closure.
    True(Option<Rc<Closure>>),
    False,
    /// A function that was made elsewhere.
    Function(Rc<Function>),
    /// None of these constants. Whether it is neither nil nor false, too.
    Not(Rc<[Val]>, bool),
    /// Equals another register.
    Same(i64),
    /// True if another register is neither nil nor false, or the other way
    /// round.
    Truth(i64, bool),
    /// See `Var::Type`.
    Type(i64),
    /// If it is neither nil nor false, or the other way round, then another
    /// register is neither, too: `type(register) == "string"`.
    Proves(i64, bool),
    /// The result of `register == value`, or of another comparison if the
    /// register has bounds.
    Compare(Op, i64, Val),
    /// The result of `register op number`, or the opposite. That is no other
    /// comparison: nan is neither below a number nor above.
    Order(Op, i64, f64, bool),
    /// See `Var::Within`: from, to, and whether it may also be nan.
    Within(f64, f64, bool),
    /// See `Var::Within`: what holds for this register, plus the number.
    Sum(i64, f64),
    /// A test of this always goes to one side. The script may have such a test
    /// too, so only one that picks a key of Luraph's is taken for granted. The
    /// second is false if nan would go to the other side.
    Likely(bool, bool),
    /// The field of a table that a register names.
    Item(Rc<Dict>, i64),
    Range(f64, f64),
    /// An integer: from, to. It counts a for loop or is a length. Only jumps
    /// rely on it, for tests of it can be part of the script.
    Bounds(i64, i64),
    /// A number of the script's that is no integer, by its bits. Tests of it are
    /// the script's, so again only jumps rely on it.
    Fraction(u64),
    /// The hidden variable of a for loop with these numbers to start from, and
    /// those that it stops at once a test told.
    Loop((i64, i64), Option<(i64, i64)>),
    /// This integer is a number divided by a power of two, without the
    /// remainder. It is 0 if nothing is known about the number: what v15.2
    /// divides then is the result of `math.random(1, 100000)`, or such. Only
    /// jumps rely on it.
    Shifted(i64),
    /// This integer, with a `bit32.band(x // 2^n, 16383)` in it. v15.2 computes
    /// where to jump that way.
    Offset(i64),
    /// The results of a call.
    Many(Rc<[Data]>),
    /// In order.
    Sources(Rc<[Source]>),
    /// In order. See `given`.
    Origins(Rc<[i64]>),
    /// In order. See `Var::Written`.
    Written(Rc<[i64]>),
    /// This number, or nil. Luraph has tests that always go to one side, and
    /// what the other side leads to uses numbers that only the first one sets.
    /// The first use as a number tells: it would raise an error for nil.
    Maybe(f64),
    Formula(F),
    /// The results of a call that are formulas, by position.
    Formulas(Rc<BTreeMap<i64, F>>),
}

impl PartialEq for Fact {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Const(a), Self::Const(b)) => a == b,
            (Self::Table(a), Self::Table(b)) => same_dict(a, b),
            (Self::Global(a), Self::Global(b)) | (Self::Code(a), Self::Code(b)) => a == b,
            (Self::True(Some(a)), Self::True(Some(b))) => Rc::ptr_eq(a, b),
            (Self::True(None), Self::True(None)) | (Self::False, Self::False) => true,
            (Self::Function(a), Self::Function(b)) => a.id == b.id,
            (Self::Not(a, truth), Self::Not(b, truth2)) => {
                truth == truth2
                    && a.len() == b.len()
                    && a.iter().zip(b.iter()).all(|(a, b)| a.identical(b))
            }
            (Self::Same(a), Self::Same(b)) => a == b,
            (Self::Truth(a, sign), Self::Truth(b, sign2))
            | (Self::Proves(a, sign), Self::Proves(b, sign2)) => (a, sign) == (b, sign2),
            (Self::Type(a), Self::Type(b)) => a == b,
            (Self::Compare(op, reg, value), Self::Compare(op2, reg2, value2)) => {
                op == op2 && reg == reg2 && value.identical(value2)
            }
            (Self::Order(op, reg, value, sign), Self::Order(op2, reg2, value2, sign2)) => {
                (op, reg, value, sign) == (op2, reg2, value2, sign2)
            }
            (Self::Within(a, b, nan), Self::Within(c, d, nan2)) => (a, b, nan) == (c, d, nan2),
            (Self::Sum(a, by), Self::Sum(b, by2)) => (a, by) == (b, by2),
            (Self::Likely(a, sure), Self::Likely(b, sure2)) => (a, sure) == (b, sure2),
            (Self::Item(a, reg), Self::Item(b, reg2)) => reg == reg2 && same_dict(a, b),
            (Self::Range(a, b), Self::Range(c, d)) => (a, b) == (c, d),
            (Self::Shifted(a), Self::Shifted(b)) | (Self::Offset(a), Self::Offset(b)) => a == b,
            (Self::Bounds(a, b), Self::Bounds(c, d)) => (a, b) == (c, d),
            (Self::Fraction(a), Self::Fraction(b)) => a == b,
            (Self::Loop(from, to), Self::Loop(from2, to2)) => (from, to) == (from2, to2),
            (Self::Many(a), Self::Many(b)) => a == b,
            (Self::Sources(a), Self::Sources(b)) => a == b,
            (Self::Origins(a), Self::Origins(b)) => a == b,
            (Self::Written(a), Self::Written(b)) => Rc::ptr_eq(a, b) || a == b,
            (Self::Maybe(a), Self::Maybe(b)) => a == b,
            (Self::Formula(a), Self::Formula(b)) => a == b,
            (Self::Formulas(a), Self::Formulas(b)) => a == b,
            _ => false,
        }
    }
}

impl From<Data> for Fact {
    fn from(data: Data) -> Self {
        match data {
            Data::Range(from, to) => Self::Range(from, to),
            Data::Offset(base) => Self::Offset(base),
            data => Self::Const(data),
        }
    }
}

impl From<Val> for Fact {
    fn from(value: Val) -> Self {
        Self::Const(Data::Val(value))
    }
}

impl Fact {
    fn data(&self) -> Option<&Data> {
        match self {
            Self::Const(data) => Some(data),
            _ => None,
        }
    }

    pub fn value(&self) -> Option<&Val> {
        self.data()?.val()
    }

    pub fn num(&self) -> Option<f64> {
        self.value()?.num()
    }

    pub fn int(&self) -> Option<i64> {
        self.value()?.as_int()
    }

    /// The register that it is in terms of.
    pub fn register(&self) -> Option<i64> {
        match self {
            Self::Same(reg) => Some(*reg),
            fact => fact.about(),
        }
    }

    /// Whether the other one is no news. Tables that look alike are not the
    /// same: statements change one of them.
    pub fn is_same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Formula(a), Self::Formula(b)) => Rc::ptr_eq(a, b),
            (
                Self::Const(Data::Dict(_))
                | Self::Table(_)
                | Self::Item(..)
                | Self::Function(_)
                | Self::Many(_)
                | Self::Formulas(_),
                _,
            ) => false,
            _ => self == other,
        }
    }

    /// Where a jump to this value goes.
    pub fn target(&self) -> Option<i64> {
        match self {
            Self::Offset(target) => Some(*target),
            fact => fact.int(),
        }
    }

    pub fn closure(&self) -> Option<&Rc<Closure>> {
        match self {
            Self::True(closure) => closure.as_ref(),
            _ => None,
        }
    }

    /// Which function it is.
    pub fn id(&self) -> Option<Id> {
        match self {
            Self::Function(function) => Some(function.id),
            fact => *fact.closure()?.key.borrow(),
        }
    }

    /// The function that it is, if anything is known about that.
    pub fn function(&self) -> Option<Function> {
        match self {
            Self::Function(function) => Some(Function::clone(function)),
            fact => {
                let effects = fact.closure()?.effects.borrow().clone();
                Some(Function {
                    id: fact.id()?,
                    effects: effects.filter(|effects| !effects.unknown)?,
                })
            }
        }
    }

    pub fn truth(&self) -> Option<bool> {
        match self {
            Self::Const(Data::Val(value)) => Some(value.truthy()),
            Self::Const(_) | Self::Table(_) | Self::Code(_) | Self::True(_) | Self::Function(_) => {
                Some(true)
            }
            Self::Range(..)
            | Self::Bounds(..)
            | Self::Fraction(_)
            | Self::Shifted(_)
            | Self::Offset(_) => Some(true),
            Self::Not(_, true) => Some(true),
            Self::False => Some(false),
            _ => None,
        }
    }

    /// The register that a test, or a field, is about.
    fn about(&self) -> Option<i64> {
        match self {
            Self::Compare(_, reg, _)
            | Self::Order(_, reg, ..)
            | Self::Item(_, reg)
            | Self::Truth(reg, _)
            | Self::Type(reg)
            | Self::Sum(reg, _)
            | Self::Proves(reg, _) => Some(*reg),
            _ => None,
        }
    }

    /// Whether the value surely is another one than this constant.
    fn excludes(&self, value: &Val) -> bool {
        match self {
            Self::Const(Data::Val(own)) => !own.same(value),
            Self::Not(values, truth) => {
                values.iter().any(|other| other.same(value)) || *truth && !value.truthy()
            }
            fact => fact.truth() == Some(!value.truthy()),
        }
    }

    /// What is left of it once the value is known not to be this constant.
    fn without(known: Option<&Self>, value: &Val) -> Option<Self> {
        let (mut values, truth) = match known {
            Some(Self::Maybe(number)) if value.is_nil() => return Some(Val::Num(*number).into()),
            None => (Vec::new(), false),
            Some(Self::True(None)) => (Vec::new(), true),
            Some(Self::Not(values, truth)) => (values.to_vec(), *truth),
            _ => return None,
        };
        if !values.iter().any(|other| other.same(value)) {
            values.push(value.clone());
        }
        let excludes = |value: Val| values.iter().any(|other| other.same(&value));
        let truth = truth || excludes(Val::Nil) && excludes(Val::Bool(false));
        Some(Self::Not(values.into(), truth))
    }

    /// The constants that neither value is.
    fn neither(&self, other: &Self) -> Option<Self> {
        let (values, other) = match (self, other) {
            (Self::Not(values, _), other) | (other, Self::Not(values, _)) => (values, other),
            _ => return None,
        };
        let kept: Rc<[Val]> = values
            .iter()
            .filter(|value| other.excludes(value))
            .cloned()
            .collect();
        let truth = self.truth() == Some(true) && other.truth() == Some(true);
        match kept.len() {
            0 => truth.then_some(Self::True(None)),
            _ => Some(Self::Not(kept, truth)),
        }
    }

    /// The table it is about, if statements can change that table.
    pub fn table(&self) -> Option<&Rc<Dict>> {
        match self {
            Self::Table(dict) | Self::Const(Data::Dict(dict)) => Some(dict),
            _ => None,
        }
    }

    fn with_table(&self, dict: Rc<Dict>) -> Self {
        match self {
            Self::Table(_) => Self::Table(dict),
            _ => Self::Const(Data::Dict(dict)),
        }
    }
}

fn low_bits(value: f64) -> f64 {
    (value as i64 & 0xffff_ffff) as f64
}

/// What is known about the register that a value was copied from, if a fact
/// only names that.
fn named<'a>(fact: &'a Fact, facts: &'a Facts) -> &'a Fact {
    match fact {
        Fact::Same(source) => facts.get(&Var::Reg(*source)).unwrap_or(fact),
        _ => fact,
    }
}

/// Whether nothing was ever stored in a register: it holds nil.
fn is_blank(reg: i64, facts: &Facts) -> bool {
    match facts.get(&Var::Written) {
        Some(Fact::Written(regs)) => reg < CARRIED && regs.binary_search(&reg).is_err(),
        _ => false,
    }
}

/// These registers may get a value.
pub fn written(regs: impl IntoIterator<Item = i64>, facts: &mut Facts) {
    let Some(Fact::Written(known)) = facts.get(&Var::Written) else {
        return;
    };
    let new = regs.into_iter().filter(|reg| *reg < CARRIED);
    let new: BTreeSet<_> = new
        .filter(|reg| known.binary_search(reg).is_err())
        .collect();
    if !new.is_empty() {
        let all: BTreeSet<_> = new.into_iter().chain(known.iter().copied()).collect();
        facts.insert(Var::Written, Fact::Written(all.into_iter().collect()));
    }
}

/// The number that a register holds after two paths join, if it holds nil on
/// one of them.
fn or_nil(
    reg: i64,
    (f, a): (Option<&Fact>, &Facts),
    (g, b): (Option<&Fact>, &Facts),
) -> Option<f64> {
    let is_nil = |fact: Option<&Fact>, facts: &Facts| match fact {
        None => is_blank(reg, facts),
        Some(Fact::Const(Data::Val(Val::Nil))) => true,
        Some(Fact::Same(source)) => {
            !facts.contains_key(&Var::Reg(*source)) && is_blank(*source, facts)
        }
        Some(_) => false,
    };
    // Whether it may be nil already, and the number.
    let number = |fact: Option<&Fact>, facts: &Facts| match named(fact?, facts) {
        Fact::Maybe(number) => Some((true, *number)),
        fact => Some((false, fact.num()?)),
    };
    match (number(f, a), number(g, b)) {
        (Some((x, number)), Some((y, other))) => (number == other && (x || y)).then_some(number),
        (Some((_, number)), None) => is_nil(g, b).then_some(number),
        (None, Some((_, number))) => is_nil(f, a).then_some(number),
        (None, None) => None,
    }
}

/// What holds on both of two paths, unless that is all of the first. A constant
/// and another value that agree on truthiness still give that. Notes the
/// registers that hold different integers.
pub fn meet(a: &Facts, b: &Facts, merged: &mut Set<i64>) -> Option<Facts> {
    let mut pairs = a.differences(b);
    // (the marks of a register follow the register itself)
    pairs.sort_by_key(|(var, ..)| matches!(var, Var::Key(_)));
    let mut maybe = BTreeSet::new();
    let mut out = a.clone();
    let mut guesses = Vec::new();
    let constant = |fact: &Fact| matches!(fact, Fact::Const(_));
    // Whether the register of `item` names, on the other path, `value`.
    let names = |item: &Fact, other: &Facts, value: &Fact| {
        let Fact::Item(dict, reg) = item else {
            return false;
        };
        let key = other.get(&Var::Reg(*reg)).and_then(Fact::value);
        let key = key.and_then(|key| Key::of(key).ok().flatten());
        let field = key.and_then(|key| dict.items.get(&key));
        field.is_some() && field == value.data()
    };
    for (var, f, g) in &pairs {
        if let Var::Reg(reg) = var
            && let Some(number) = or_nil(*reg, (*f, a), (*g, b))
        {
            out.insert(Var::clone(var), Fact::Maybe(number));
            let mark = Var::Key(Rc::new(Var::clone(var)));
            match a.get(&mark).or_else(|| b.get(&mark)) {
                Some(key) => out.insert(mark, key.clone()),
                None => out.remove(&mark),
            }
            maybe.insert(*reg);
            continue;
        }
        let Some(f) = *f else {
            continue;
        };
        if matches!(var, Var::Key(of) if matches!(**of, Var::Reg(reg) if maybe.contains(&reg))) {
            continue;
        }
        let Some(g) = *g else {
            if var.is_possible() || var.is_carried() && constant(f) {
                guesses.extend(var.is_carried().then(|| Var::clone(var)));
            } else {
                out.remove(var);
            }
            continue;
        };
        if f == g {
            continue;
        }
        let (f, g) = (named(f, a), named(g, b));
        if f == g {
            out.insert(Var::clone(var), f.clone());
            continue;
        }
        if let Var::Key(_) = var {
            out.insert(Var::clone(var), Fact::False);
            continue;
        }
        if let (Fact::Sources(x), Fact::Sources(y)) = (f, g) {
            let all: BTreeSet<_> = x.iter().chain(y.iter()).copied().collect();
            out.insert(Var::clone(var), Fact::Sources(all.into_iter().collect()));
            continue;
        }
        if let (Fact::Written(x), Fact::Written(y)) = (f, g) {
            let all: BTreeSet<_> = x.iter().chain(y.iter()).copied().collect();
            out.insert(Var::clone(var), Fact::Written(all.into_iter().collect()));
            continue;
        }
        if let (Fact::Origins(x), Fact::Origins(y)) = (f, g) {
            let all: BTreeSet<_> = x.iter().chain(y.iter()).copied().collect();
            out.insert(Var::clone(var), Fact::Origins(all.into_iter().collect()));
            continue;
        }
        if let (Some(x), Some(y)) = (f.int(), g.int()) {
            if let Var::Reg(reg) = var {
                merged.insert(*reg);
            }
            let (x, y) = (low_bits(x as f64), low_bits(y as f64));
            if x == y {
                out.insert(Var::clone(var), Val::Num(x).into());
                continue;
            }
        }
        let kept = if var.is_carried() && constant(f) != constant(g) {
            guesses.push(Var::clone(var));
            Some(if constant(f) { f.clone() } else { g.clone() })
        } else if constant(g) && names(f, b, g) {
            Some(f.clone())
        } else if constant(f) && names(g, a, f) {
            Some(g.clone())
        } else {
            match (f, g) {
                (Fact::Table(x), Fact::Table(y)) => {
                    let mut common = Dict::new(None);
                    common.loose = x.loose || y.loose;
                    for (key, value) in &x.items {
                        if y.items.get(key) == Some(value) {
                            common.items.insert(key.clone(), value.clone());
                        }
                    }
                    Some(Fact::Table(Rc::new(common)))
                }
                // The counter of a loop is known the first time.
                (Fact::Shifted(value), x) | (x, Fact::Shifted(value))
                    if x.num() == Some(*value as f64) =>
                {
                    Some(Fact::Shifted(*value))
                }
                (Fact::Offset(target), x) | (x, Fact::Offset(target))
                    if x.target() == Some(*target) =>
                {
                    Some(Fact::Offset(*target))
                }
                (Fact::Range(from, to), Fact::Range(from2, to2)) => {
                    Some(Fact::Range(from.min(*from2), to.max(*to2)))
                }
                (Fact::Within(from, to, nan), Fact::Within(from2, to2, nan2)) => {
                    within(from.min(*from2), to.max(*to2), *nan || *nan2)
                }
                (f, g) if matches!((whole_bounds(f), whole_bounds(g)), (Some(_), Some(_))) => {
                    let (Some(x), Some(y)) = (whole_bounds(f), whole_bounds(g)) else {
                        unreachable!()
                    };
                    Some(Fact::Bounds(x.0.min(y.0), x.1.max(y.1)))
                }
                (Fact::Loop(from, _), Fact::Loop(from2, _)) if from == from2 => {
                    Some(Fact::Loop(*from, None))
                }
                _ => f.neither(g).or_else(|| match (f.truth(), g.truth()) {
                    (Some(true), Some(true)) => Some(Fact::True(None)),
                    (Some(false), Some(false)) => Some(Fact::False),
                    _ => None,
                }),
            }
        };
        // Of two fractions, the whole part both have.
        if let (Var::Reg(_), Some(x), Some(y)) = (&**var, f.num(), g.num())
            && x.floor() == y.floor()
        {
            let both = Fact::Within(x.min(y), x.max(y), false);
            out.insert(Var::Within(Rc::new(Var::clone(var))), both);
        }
        match kept {
            Some(fact) => out.insert(Var::clone(var), fact),
            None => out.remove(var),
        }
    }
    for (var, f, g) in &pairs {
        if let (None, Some(g)) = (f, g)
            && (var.is_possible() || var.is_carried() && constant(g))
        {
            out.insert(Var::clone(var), Fact::clone(g));
            guesses.extend(var.is_carried().then(|| Var::clone(var)));
        }
    }
    for var in guesses {
        out.insert(Var::Key(Rc::new(var)), Fact::False);
    }
    for (var, f, g) in &pairs {
        if let Var::Key(of) = var
            && [f, g]
                .into_iter()
                .flatten()
                .any(|fact| **fact == Fact::False)
            && out.contains_key(of)
        {
            out.insert(Var::clone(var), Fact::False);
        }
    }
    // What one path has a mark for can be a fact of the other.
    for (var, f, g) in &pairs {
        let (mark, facts) = match (f, g) {
            (Some(mark), None) => (*mark, b),
            (None, Some(mark)) => (*mark, a),
            _ => continue,
        };
        if let Var::Firm(subject) = var
            && !out.contains_key(var)
            && let Some(fact) = facts.get(subject)
            && (named(fact, facts).truth() == Some(true)
                || matches!(fact, Fact::Same(source) if is_firm(&super::value::reg(*source), facts)))
        {
            out.insert(Var::clone(var), Fact::True(None));
        }
        let known = |var: &Var| facts.get(var).and_then(|fact| named(fact, facts).num());
        if let Var::Within(subject) = var
            && let Some(number) = known(subject).filter(|number| !number.is_nan())
        {
            let both = match mark {
                Fact::Within(from, to, nan) => within(from.min(number), to.max(number), *nan),
                Fact::Sum(of, by) => {
                    let start = known(&Var::Reg(*of));
                    let holds = start.is_some_and(|start| start + by == number);
                    holds.then(|| Fact::clone(mark))
                }
                _ => None,
            };
            if let Some(both) = both {
                out.insert(Var::clone(var), both);
            }
        }
    }
    let changed = a.differences(&out).iter().any(|(_, old, new)| old != new);
    changed.then_some(out)
}

/// What a range tells, if it tells anything.
fn within(from: f64, to: f64, nan: bool) -> Option<Fact> {
    let is_open = from == f64::NEG_INFINITY && to == f64::INFINITY;
    (!is_open || !nan).then_some(Fact::Within(from, to, nan))
}

/// The constant items of a list, as fields.
fn list_fields(list: &List) -> Fact {
    let mut dict = Dict::new(None);
    for (at, item) in (1..).zip(list.items.borrow().iter()) {
        if let Some(value) = item.sym().and_then(|expr| expr.constant()) {
            dict.items.insert(Key::Int(at), Data::Val(value.clone()));
        }
    }
    Fact::Table(Rc::new(dict))
}

/// What a register holds after `value` is assigned to it, from the form of
/// the value alone.
fn of_value(value: &Expr) -> Option<Fact> {
    Some(match value {
        Expr::Const(value) => value.clone().into(),
        Expr::Global(name) => Fact::Global(Rc::clone(name)),
        Expr::FrameArg => Fact::Global(FRAME_ARG.into()),
        Expr::NewTable(items) if items.is_empty() => Fact::Table(Rc::new(Dict::blank())),
        Expr::List(list) if list.tail.is_none() => list_fields(list),
        Expr::Closure(closure) => Fact::True(Some(Rc::clone(closure))),
        Expr::Opaque(kind, source) if &**kind == "function" => Fact::Code(Rc::clone(source)),
        Expr::NewTable(_) | Expr::Vector(_) | Expr::Opaque(..) => Fact::True(None),
        _ => return None,
    })
}

/// What is known about the value of an expression.
pub fn eval(expr: &Expr, facts: &Facts) -> Option<Fact> {
    match expr {
        Expr::Const(value) => Some(value.clone().into()),
        Expr::Global(name) => Some(Fact::Global(Rc::clone(name))),
        Expr::FrameArg => Some(Fact::Global(FRAME_ARG.into())),
        Expr::List(list) if list.tail.is_none() => Some(list_fields(list)),
        Expr::Reg(reg) => {
            let Some(fact) = facts.get(&Var::Reg(reg.n)) else {
                return reg.unsigned.then(|| hidden(expr, facts)).flatten();
            };
            let source = match fact {
                Fact::Same(source) => facts.get(&Var::Reg(*source)),
                _ => None,
            };
            let fact = source.filter(|fact| fact.data().is_some()).unwrap_or(fact);
            match fact.num() {
                Some(value) if reg.unsigned => Some(Val::Num(low_bits(value)).into()),
                _ => Some(fact.clone()),
            }
        }
        Expr::Upval(up) => {
            let fact = facts.get(&Var::Upval(*up))?;
            let copy = match fact {
                Fact::Same(copy) => facts.get(&Var::Reg(*copy)),
                _ => None,
            };
            let known = copy.filter(|fact| fact.data().is_some());
            Some(known.unwrap_or(fact).clone())
        }
        Expr::Vararg(index) => facts.get(&Var::Vararg(*index)).cloned(),
        Expr::TempVal(name, index) => match facts.get(&Var::Temp(Rc::clone(name))) {
            Some(Fact::Many(values)) => {
                let value = values.get(usize::try_from(index - 1).ok()?)?;
                Some(value.clone().into())
            }
            _ => None,
        }
        .or_else(|| hidden(expr, facts)),
        Expr::Index(object, key) => eval_index(object, key, facts),
        Expr::Pseudo(name, depth) => match facts.get(&Var::Pseudo(Rc::clone(name), *depth))? {
            Fact::Loop(from, Some(to)) => Some(Fact::Bounds(from.0.min(to.0), from.1.max(to.1))),
            _ => None,
        },
        Expr::Un(UnOp::Not, value) => {
            if let Some(truth) = truth(value, facts) {
                return Some(Val::Bool(!truth).into());
            }
            Some(match eval(value, facts) {
                Some(Fact::Compare(op, source, value)) => {
                    Fact::Compare(opposite(op), source, value)
                }
                Some(Fact::Order(op, source, value, sign)) => Fact::Order(op, source, value, !sign),
                Some(Fact::Likely(truth, sure)) => Fact::Likely(!truth, sure),
                Some(Fact::Truth(source, sign)) => Fact::Truth(source, !sign),
                Some(Fact::Proves(source, sign)) => Fact::Proves(source, !sign),
                _ => Fact::Truth(origin(value.copied_reg()?, facts), false),
            })
        }
        Expr::Un(UnOp::Len, _) => Some(Fact::Bounds(0, LONGEST)),
        Expr::Bin(op, a, b) => match op {
            Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => eval_compare(*op, a, b, facts),
            Op::And | Op::Or => None,
            Op::FloorDiv => {
                let (dividend, b) = (eval(a, facts), eval(b, facts)?);
                if let Some(a) = dividend.filter(|a| a.num().is_some()) {
                    return eval_arith(*op, &a, &b);
                }
                let by = b.num()?;
                let quotients = |(from, to): (f64, f64)| ((from / by).floor(), (to / by).floor());
                match interval(a, facts).map(quotients) {
                    Some((from, to)) if by > 0.0 => (from == to).then(|| Val::Num(from).into()),
                    _ if !is_power_of_two(&by) => None,
                    // Tests before can leave numbers that all give the same.
                    _ => match range(a, facts).map(|(told, _)| quotients(told)) {
                        Some((from, to)) if from == to => Some(Fact::Shifted(whole(from)?)),
                        Some((from, to)) if from > 0.0 || to < 0.0 => None,
                        _ => (by > 1.0).then_some(Fact::Shifted(0)),
                    },
                }
            }
            _ => {
                let (a, b) = (eval(a, facts), eval(b, facts));
                let known = a.zip(b).and_then(|(a, b)| eval_arith(*op, &a, &b));
                match op {
                    Op::Mod => known.or_else(|| hidden(expr, facts)),
                    _ => known,
                }
            }
        },
        _ => None,
    }
}

/// The number in an expression, in terms of others.
pub fn formula(expr: &Expr, facts: &Facts) -> Option<F> {
    let of = |var: Var| {
        if let Some(value) = facts.get(&var).and_then(Fact::num) {
            return Some(Formula::number(value));
        }
        match facts.get(&Var::Formula(Rc::new(var)))? {
            Fact::Formula(formula) => Some(Rc::clone(formula)),
            _ => None,
        }
    };
    match expr {
        Expr::Const(value) => value.num().map(Formula::number),
        Expr::Reg(reg) => {
            let found = of(Var::Reg(reg.n)).or_else(|| of(Var::Reg(origin(reg.n, facts))))?;
            match reg.unsigned {
                true => Formula::unsigned(&found),
                false => Some(found),
            }
        }
        Expr::Upval(up) => of(Var::Upval(*up)),
        Expr::Vararg(at) => of(Var::Vararg(*at)).or_else(|| Some(Formula::argument(*at))),
        Expr::TempVal(name, at) => {
            let temp = Var::Temp(Rc::clone(name));
            if let Some(Fact::Many(values)) = facts.get(&temp) {
                return values
                    .get(usize::try_from(at - 1).ok()?)?
                    .num()
                    .map(Formula::number);
            }
            match facts.get(&Var::Formula(Rc::new(temp)))? {
                Fact::Formulas(found) => found.get(at).cloned(),
                _ => None,
            }
        }
        Expr::Bin(op, a, b) => Formula::bin(*op, &formula(a, facts)?, &formula(b, facts)?),
        _ => None,
    }
}

/// The number that a formula gives whatever the others are.
fn hidden(expr: &Expr, facts: &Facts) -> Option<Fact> {
    let value = formula(expr, facts)?.constant()?;
    Some(Val::Num(value).into())
}

/// Gives the unknown numbers in an expression names, so that other formulas
/// can refer to them.
fn name_unknown(expr: &Expr, place: &str, facts: &mut Facts) {
    let var = match expr {
        Expr::Bin(_, a, b) => {
            name_unknown(a, place, facts);
            return name_unknown(b, place, facts);
        }
        Expr::Reg(reg) => Var::Reg(reg.n),
        Expr::Upval(up) => Var::Upval(*up),
        _ => return,
    };
    if formula(expr, facts).is_none() {
        let unknown = Formula::unknown(&format!("{place} {var:?}"));
        facts.insert(Var::Formula(Rc::new(var)), Fact::Formula(unknown));
    }
}

/// Sets or removes what is known about how a variable was computed.
pub fn mark_formula(var: &Var, formula: Option<F>, facts: &mut Facts) {
    let mark = Var::Formula(Rc::new(var.clone()));
    match formula {
        Some(formula) => facts.insert(mark, Fact::Formula(formula)),
        None => facts.remove(&mark),
    };
}

/// Whether a value is neither nil nor false, if that is known.
pub fn truth(expr: &Expr, facts: &Facts) -> Option<bool> {
    let known = known_truth(expr, facts);
    known.or_else(|| is_firm(expr, facts).then_some(true))
}

/// Like `truth`, without what `is_firm` tells.
fn known_truth(expr: &Expr, facts: &Facts) -> Option<bool> {
    match eval(expr, facts)? {
        Fact::Same(source) => facts.get(&Var::Reg(source))?.truth(),
        fact => fact.truth(),
    }
}

/// Whether a value surely is neither nil nor false.
pub fn is_firm(expr: &Expr, facts: &Facts) -> bool {
    let is_marked = |var: Var| facts.contains_key(&Var::Firm(Rc::new(var)));
    let marked = match expr {
        Expr::Reg(reg) => is_marked(Var::Reg(reg.n)) || is_marked(Var::Reg(origin(reg.n, facts))),
        Expr::Upval(up) => is_marked(Var::Upval(*up)),
        Expr::Vararg(index) => is_marked(Var::Vararg(*index)),
        Expr::TempVal(name, 1) => is_marked(Var::Temp(Rc::clone(name))),
        Expr::Global(name) => is_standard(name),
        Expr::Bin(op, ..) => matches!(
            op,
            Op::Add | Op::Sub | Op::Mul | Op::Div | Op::FloorDiv | Op::Mod | Op::Pow | Op::Concat
        ),
        Expr::Un(op, _) => *op != UnOp::Not,
        _ => false,
    };
    marked
        || match eval(expr, facts) {
            Some(Fact::Global(name)) => is_standard(&name),
            Some(Fact::Same(source)) => {
                facts.get(&Var::Reg(source)).and_then(Fact::truth) == Some(true)
            }
            Some(fact) => fact.truth() == Some(true),
            None => false,
        }
}

/// Whether every Roblox script has this global.
fn is_standard(name: &str) -> bool {
    let name = name.split('.').next().unwrap_or_default();
    [
        "_G",
        "assert",
        "bit32",
        "buffer",
        "coroutine",
        "debug",
        "error",
        "getfenv",
        "getmetatable",
        "ipairs",
        "loadstring",
        "math",
        "newproxy",
        "next",
        "os",
        "pairs",
        "pcall",
        "print",
        "rawequal",
        "rawget",
        "rawlen",
        "rawset",
        "require",
        "select",
        "setfenv",
        "setmetatable",
        "string",
        "table",
        "tonumber",
        "tostring",
        "type",
        "typeof",
        "unpack",
        "utf8",
        "vector",
        "xpcall",
        "game",
        "workspace",
        "script",
        "shared",
        "task",
        "delay",
        "spawn",
        "wait",
        "tick",
        "time",
        "warn",
        "Enum",
        "Instance",
        "Vector2",
        "Vector3",
        "CFrame",
        "Color3",
        "UDim",
        "UDim2",
        "BrickColor",
        "Ray",
        "Region3",
        "Rect",
        "TweenInfo",
        "NumberRange",
        "NumberSequence",
        "NumberSequenceKeypoint",
        "ColorSequence",
        "ColorSequenceKeypoint",
        "Random",
        "RaycastParams",
        "OverlapParams",
        "DateTime",
        "Font",
        "PhysicalProperties",
    ]
    .contains(&name)
}

/// Sets or removes the mark of a variable that changed.
pub fn mark_firm(var: &Var, firm: bool, facts: &mut Facts) {
    let mark = Var::Firm(Rc::new(var.clone()));
    match firm {
        true => facts.insert(mark, Fact::True(None)),
        false => facts.remove(&mark),
    };
    facts.remove(&Var::Gives(Rc::new(var.clone())));
    facts.remove(&Var::Type(Rc::new(var.clone())));
    facts.remove(&Var::Within(Rc::new(var.clone())));
}

/// The register that a value is the type of.
fn type_of(value: &Expr, facts: &Facts) -> Option<i64> {
    let var = match value {
        Expr::Reg(reg) => Var::Reg(reg.n),
        Expr::TempVal(name, 1) => Var::Temp(Rc::clone(name)),
        _ => return None,
    };
    match facts.get(&Var::Type(Rc::new(var)))? {
        Fact::Type(reg) => Some(*reg),
        _ => None,
    }
}

/// What the comparison of the type of a register with this one tells.
fn compare_type(op: Op, reg: i64, name: &Val) -> Option<Fact> {
    match name {
        Val::Str(name) if **name == *b"nil" => Some(Fact::Compare(op, reg, Val::Nil)),
        Val::Str(name) if **name == *b"boolean" => None,
        Val::Str(_) => Some(Fact::Proves(reg, op == Op::Eq)),
        _ => None,
    }
}

/// The value of `expr` surely is neither nil nor false from here on.
fn prove(expr: &Expr, facts: &mut Facts) {
    if is_firm(expr, facts) {
        return;
    }
    let var = match expr {
        Expr::Reg(reg) => Var::Reg(reg.n),
        Expr::Upval(up) => Var::Upval(*up),
        Expr::Vararg(index) => Var::Vararg(*index),
        Expr::TempVal(name, 1) => Var::Temp(Rc::clone(name)),
        _ => return,
    };
    if let Var::Reg(reg) = var {
        let source = Var::Reg(origin(reg, facts));
        for var in [&source, &var] {
            if let Some(&Fact::Maybe(number)) = facts.get(var) {
                facts.insert(var.clone(), Val::Num(number).into());
            }
        }
        facts.insert(Var::Firm(Rc::new(source)), Fact::True(None));
    }
    facts.insert(Var::Firm(Rc::new(var)), Fact::True(None));
}

/// Once `expr` has a value, what it indexes, computes or orders with was
/// neither nil nor false: those raise an error there.
fn prove_operands(expr: &Expr, facts: &mut Facts) {
    match expr {
        Expr::Index(object, key) => {
            prove_operands(object, facts);
            prove_operands(key, facts);
            prove(object, facts);
        }
        // The other side may not run.
        Expr::Bin(Op::And | Op::Or, a, _) => prove_operands(a, facts),
        Expr::Bin(op, a, b) => {
            for side in [a, b] {
                prove_operands(side, facts);
                if !matches!(op, Op::Eq | Op::Ne) {
                    prove(side, facts);
                }
            }
        }
        Expr::Un(op, value) => {
            prove_operands(value, facts);
            if *op != UnOp::Not {
                prove(value, facts);
            }
        }
        _ => {}
    }
}

/// What holds about the values that a statement uses once it is done.
fn prove_used(stmt: &Stmt, facts: &mut Facts) {
    match stmt {
        Stmt::Assign { target, value, .. } => {
            prove_operands(value, facts);
            if matches!(**target, Expr::Index(..)) {
                prove_operands(target, facts);
            }
        }
        Stmt::Call { func, args, .. } => {
            prove_operands(func, facts);
            for arg in &args.items {
                prove_operands(arg, facts);
            }
            prove(func, facts);
        }
        Stmt::SetList { table, values, .. } => {
            for value in &values.items {
                prove_operands(value, facts);
            }
            prove(table, facts);
        }
        Stmt::Close(_) => {}
    }
}

/// Whether a value is a library function that surely gives a value that is
/// neither nil nor false. `eval` names only those that can be computed.
fn gives(value: &Expr, facts: &Facts) -> bool {
    match value {
        Expr::Reg(reg) => facts.contains_key(&Var::Gives(Rc::new(Var::Reg(reg.n)))),
        Expr::Index(object, key) => {
            let library = match eval(object, facts) {
                Some(Fact::Global(library)) => library,
                Some(Fact::Const(Data::Val(Val::Str(_)))) => "string".into(),
                _ => return false,
            };
            match eval(key, facts).as_ref().and_then(Fact::value) {
                Some(Val::Str(member)) => std::str::from_utf8(member)
                    .is_ok_and(|member| gives_truthy(&format!("{library}.{member}"))),
                _ => false,
            }
        }
        _ => false,
    }
}

fn eval_index(object: &E, key: &E, facts: &Facts) -> Option<Fact> {
    let of = eval(object, facts)?;
    let name = eval(key, facts).as_ref().and_then(Fact::value).cloned();
    if let Some(key) = name.and_then(|value| Key::of(&value).ok().flatten()) {
        let word = match &key {
            Key::Str(text) => std::str::from_utf8(text).ok(),
            _ => None,
        };
        let member = |library: &str, word: &str| Fact::Global(format!("{library}.{word}").into());
        match (&of, word) {
            (Fact::Global(library), Some(word)) => {
                let name = format!("{library}.{word}");
                if datatypes::is_pure(&name) || name == "math.random" {
                    return Some(member(library, word));
                }
            }
            (Fact::Const(Data::Val(Val::Str(_))), Some(word)) => {
                if datatypes::is_pure(&format!("string.{word}")) {
                    return Some(member("string", word));
                }
            }
            (Fact::Const(Data::Dict(dict)) | Fact::Table(dict), _) => {
                if let Some(value) = dict.items.get(&key) {
                    return Some(value.clone().into());
                }
                let is_path = || {
                    let class = dict.items.get(&text_key("ClassName"));
                    class == Some(&Data::Val(Val::str("Path2D")))
                };
                match (dict.kind, word) {
                    (Some(Kind::Instance), Some(word))
                        if is_path()
                            && (word == "SetControlPoints"
                                || datatypes::is_pure(&format!("Path2D.{word}"))) =>
                    {
                        return Some(member("Path2D", word));
                    }
                    (Some(Kind::Random), Some(word @ ("NextNumber" | "NextInteger" | "Clone"))) => {
                        return Some(member("Random", word));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    match (of, &**key) {
        (Fact::Table(dict), key) => Some(Fact::Item(dict, key.copied_reg()?)),
        _ => None,
    }
}

#[expect(clippy::trivially_copy_pass_by_ref, reason = "a filter")]
fn is_power_of_two(value: &f64) -> bool {
    *value >= 1.0 && value.is_finite() && value.log2().fract() == 0.0
}

fn eval_arith(op: Op, a: &Fact, b: &Fact) -> Option<Fact> {
    match (a, b) {
        (Fact::Offset(base), b) if b.int().is_some() => {
            let by = b.int()?;
            match op {
                Op::Add => Some(Fact::Offset(base + by)),
                Op::Sub => Some(Fact::Offset(base - by)),
                Op::Mod if by > 0 => Some(Fact::Offset(base.rem_euclid(by))),
                _ => None,
            }
        }
        (a, Fact::Offset(base)) if op == Op::Add => Some(Fact::Offset(base + a.int()?)),
        (Fact::Range(from, to), b) => {
            let by = match op {
                Op::Add => b.num()?,
                Op::Sub => -b.num()?,
                _ => return None,
            };
            Some(Fact::Range(from + by, to + by))
        }
        (a, Fact::Range(from, to)) if op == Op::Add => {
            let by = a.num()?;
            Some(Fact::Range(from + by, to + by))
        }
        _ => {
            let (a, b) = (a.num()?, b.num()?);
            let is_division = matches!(op, Op::Div | Op::Mod | Op::FloorDiv);
            let is_known = is_division && b != 0.0 || matches!(op, Op::Add | Op::Sub | Op::Mul);
            is_known.then(|| Val::Num(arith(op, a, b)).into())
        }
    }
}

/// Whether `op` holds for every pair of two ranges, or for none.
fn compare_ranges(op: Op, a: (f64, f64), b: (f64, f64)) -> Option<bool> {
    match op {
        Op::Lt if a.1 < b.0 => Some(true),
        Op::Lt if a.0 >= b.1 => Some(false),
        Op::Le if a.1 <= b.0 => Some(true),
        Op::Le if a.0 > b.1 => Some(false),
        Op::Gt => compare_ranges(Op::Lt, b, a),
        Op::Ge => compare_ranges(Op::Le, b, a),
        _ => None,
    }
}

/// The numbers that a value is one of.
fn interval(expr: &Expr, facts: &Facts) -> Option<(f64, f64)> {
    let mut fact = eval(expr, facts)?;
    if let Fact::Same(source) = fact {
        fact = facts.get(&Var::Reg(source))?.clone();
    }
    match fact {
        Fact::Range(from, to) => Some((from, to)),
        Fact::Bounds(from, to) => (from <= to).then_some((from as f64, to as f64)),
        Fact::Fraction(bits) => Some((f64::from_bits(bits), f64::from_bits(bits))),
        fact => fact.num().map(|value| (value, value)),
    }
}

/// The result of a comparison that Luraph makes to pick a key: of a value with
/// itself, or of a length with something it never is.
fn likely(op: Op, a: &E, b: &E, facts: &Facts) -> Option<bool> {
    if let (Some(a), Some(b)) = (a.copied_reg(), b.copied_reg())
        && origin(a, facts) == origin(b, facts)
    {
        return Some(matches!(op, Op::Eq | Op::Le | Op::Ge));
    }
    let ((a, nan), (b, nan2)) = (range(a, facts)?, range(b, facts)?);
    match op {
        Op::Eq | Op::Ne => (a.1 < b.0 || b.1 < a.0).then_some(op == Op::Ne),
        // Each of them is false for nan.
        op => compare_ranges(op, a, b).filter(|holds| !holds || !nan && !nan2),
    }
}

/// What tests of the value of a register told about its size.
fn told(reg: i64, facts: &Facts) -> Option<&Fact> {
    let mark = |reg: i64| facts.get(&Var::Within(Rc::new(Var::Reg(reg))));
    mark(reg).or_else(|| mark(origin(reg, facts)))
}

/// What tests told about the size of a value that is copied from a register, or
/// computed from one and a number.
fn size(value: &Expr, facts: &Facts) -> Option<Fact> {
    if let Some(source) = value.copied_reg() {
        return told(source, facts).cloned();
    }
    let Expr::Bin(op @ (Op::Add | Op::Sub), a, b) = value else {
        return None;
    };
    let number = |side: &E| eval(side, facts).and_then(|fact| fact.num());
    let (of, by) = match (number(a), number(b)) {
        (Some(by), None) if *op == Op::Add => (b, by),
        (None, Some(by)) if *op == Op::Add => (a, by),
        (None, Some(by)) => (a, -by),
        _ => return None,
    };
    let of = origin(of.copied_reg()?, facts);
    let is_known = by.is_finite() && range_of(of, facts).is_some();
    is_known.then_some(Fact::Sum(of, by))
}

/// Like `interval`, with what tests of the value told, and whether it may also
/// be nan.
fn range(expr: &Expr, facts: &Facts) -> Option<((f64, f64), bool)> {
    let told = || match told(expr.copied_reg()?, facts)? {
        Fact::Within(from, to, nan) => Some(((*from, *to), *nan)),
        Fact::Sum(of, by) => {
            let ((from, to), nan) = range_of(*of, facts)?;
            Some(((from + by, to + by), nan))
        }
        _ => None,
    };
    let known = interval(expr, facts).map(|known| (known, false));
    known.or_else(told)
}

/// Like `range`, for a register that is not a sum.
fn range_of(reg: i64, facts: &Facts) -> Option<((f64, f64), bool)> {
    let known = interval(&super::value::reg(reg), facts).map(|known| (known, false));
    known.or_else(|| match told(reg, facts)? {
        Fact::Within(from, to, nan) => Some(((*from, *to), *nan)),
        _ => None,
    })
}

/// What the result of `register op value`, a number, tells about the register.
fn learn_order(op: Op, reg: i64, value: f64, holds: bool, facts: &mut Facts) {
    if value.is_nan() {
        return;
    }
    // Its opposite holds for nan, too.
    let op = if holds { op } else { opposite(op) };
    let (from, to) = match op {
        Op::Lt => (f64::NEG_INFINITY, value.next_down()),
        Op::Le => (f64::NEG_INFINITY, value),
        Op::Gt => (value.next_up(), f64::INFINITY),
        Op::Ge => (value, f64::INFINITY),
        _ => return,
    };
    for reg in BTreeSet::from([reg, origin(reg, facts)]) {
        let mark = Var::Within(Rc::new(Var::Reg(reg)));
        let (from, to, nan) = match facts.get(&mark) {
            Some(Fact::Within(a, b, nan)) => (from.max(*a), to.min(*b), !holds && *nan),
            _ => (from, to, !holds),
        };
        // No number is left: nothing comes here.
        if from <= to {
            facts.insert(mark, Fact::Within(from, to, nan));
        }
    }
}

fn opposite(op: Op) -> Op {
    match op {
        Op::Eq => Op::Ne,
        Op::Ne => Op::Eq,
        Op::Lt => Op::Ge,
        Op::Ge => Op::Lt,
        Op::Le => Op::Gt,
        _ => Op::Le,
    }
}

/// The comparison with its sides swapped.
fn swapped(op: Op) -> Op {
    match op {
        Op::Lt => Op::Gt,
        Op::Gt => Op::Lt,
        Op::Le => Op::Ge,
        Op::Ge => Op::Le,
        op => op,
    }
}

fn eval_compare(op: Op, a: &E, b: &E, facts: &Facts) -> Option<Fact> {
    let truth = |value: bool| Some(Val::Bool(value).into());
    if let (Some(x), Some(y)) = (eval(a, facts), eval(b, facts)) {
        match (&x, &y) {
            (Fact::Range(from, to), y) if y.num().is_some() => {
                let y = y.num()?;
                if let Some(known) = compare_ranges(op, (*from, *to), (y, y)) {
                    return truth(known);
                }
            }
            (x, Fact::Range(from, to)) if x.num().is_some() => {
                let x = x.num()?;
                if let Some(known) = compare_ranges(op, (x, x), (*from, *to)) {
                    return truth(known);
                }
            }
            (Fact::Const(x), Fact::Const(y)) => {
                let same = match (x, y) {
                    (Data::Val(x), Data::Val(y)) => x.same(y),
                    (Data::Dict(x), Data::Dict(y)) => Rc::ptr_eq(x, y),
                    _ => false,
                };
                let order = match (op, x, y) {
                    (Op::Eq, ..) => return truth(same),
                    (Op::Ne, ..) => return truth(!same),
                    (_, Data::Val(Val::Num(x)), Data::Val(Val::Num(y))) => x.partial_cmp(y),
                    (_, Data::Val(Val::Str(x)), Data::Val(Val::Str(y))) => Some(x.cmp(y)),
                    _ => return None,
                };
                return truth(ordered(op, order));
            }
            _ => {}
        }
    }
    if let Some(result) = likely(op, a, b, facts) {
        // `x ~= x` is only a test if x may be nan.
        let is_same = a.copied_reg().is_some() && a.copied_reg() == b.copied_reg();
        let of = |side: &E| side.copied_reg().map(|reg| origin(reg, facts));
        let is_copy = of(a).is_some() && of(a) == of(b);
        let is_number = range(a, facts).is_some_and(|(_, nan)| !nan);
        return match is_same && is_number {
            true => truth(result),
            false => Some(Fact::Likely(result, a.copied_reg().is_none() || !is_copy)),
        };
    }
    let (op, tested, value) = match (&**a, &**b) {
        (tested, Expr::Const(value)) => (op, tested, value),
        (Expr::Const(value), tested) => (swapped(op), tested, value),
        _ => return None,
    };
    let Some(reg) = tested.copied_reg() else {
        let of = type_of(tested, facts).filter(|_| matches!(op, Op::Eq | Op::Ne))?;
        return compare_type(op, of, value);
    };
    let reg = origin(reg, facts);
    if !matches!(op, Op::Eq | Op::Ne) {
        let has_bounds = matches!(facts.get(&Var::Reg(reg)), Some(Fact::Bounds(..)));
        return match has_bounds {
            true => Some(Fact::Compare(op, reg, value.clone())),
            false => Some(Fact::Order(op, reg, value.num()?, true)),
        };
    }
    if facts
        .get(&Var::Reg(reg))
        .is_some_and(|fact| fact.excludes(value))
    {
        return truth(op == Op::Ne);
    }
    Some(Fact::Compare(op, reg, value.clone()))
}

pub fn ordered(op: Op, order: Option<Ordering>) -> bool {
    order.is_some_and(|order| match op {
        Op::Lt => order.is_lt(),
        Op::Le => order.is_le(),
        Op::Gt => order.is_gt(),
        _ => order.is_ge(),
    })
}

/// The register that a copy holds the value of.
fn origin(reg: i64, facts: &Facts) -> i64 {
    match facts.get(&Var::Reg(reg)) {
        Some(Fact::Same(source)) => *source,
        _ => reg,
    }
}

/// A condition without the `not`s in front of it, and the side it then stands
/// for.
fn positive(mut condition: &Expr) -> (&Expr, bool) {
    let mut sign = true;
    while let Expr::Un(UnOp::Not, inner) = condition {
        condition = inner;
        sign = !sign;
    }
    (condition, sign)
}

/// The register with the value of an expression: one that it names, or that has
/// a copy of the upvalue that it names.
fn holder(expr: &Expr, facts: &Facts) -> Option<i64> {
    match expr {
        Expr::Upval(up) => match facts.get(&Var::Upval(*up)) {
            Some(Fact::Same(copy)) => Some(*copy),
            _ => None,
        },
        expr => expr.copied_reg(),
    }
}

fn learn_truth(reg: i64, truthy: bool, facts: &mut Facts) {
    let var = Var::Reg(reg);
    let fact = match facts.get(&var) {
        Some(Fact::Not(values, _)) if truthy => Fact::Not(Rc::clone(values), true),
        Some(Fact::Maybe(number)) if truthy => Val::Num(*number).into(),
        Some(Fact::Maybe(_)) => Val::Nil.into(),
        Some(fact) if fact.truth().is_some() => return,
        _ if truthy => Fact::True(None),
        _ => Fact::False,
    };
    facts.insert(var, fact);
}

/// What holds on one side of a branch.
fn edge(condition: &Expr, taken: bool, facts: &Facts) -> Facts {
    let mut out = facts.clone();
    let (condition, sign) = positive(condition);
    let taken = taken == sign;
    let mut learned = None;
    let mut excluded = None;
    match condition {
        Expr::Reg(reg) => {
            let var = Var::Reg(reg.n);
            match out.get(&var).cloned() {
                Some(Fact::Compare(op, source, value)) if !matches!(op, Op::Eq | Op::Ne) => {
                    bound_register(op, source, &value, taken, &mut out);
                    out.insert(var, Val::Bool(taken).into());
                }
                Some(Fact::Order(op, source, value, sign)) => {
                    if source != reg.n {
                        learn_order(op, source, value, taken == sign, &mut out);
                    }
                    out.insert(var, Val::Bool(taken).into());
                }
                Some(Fact::Compare(op, source, value)) => {
                    if source != reg.n {
                        let equal = taken == (op == Op::Eq);
                        *(if equal { &mut learned } else { &mut excluded }) = Some((source, value));
                    }
                    out.insert(var, Val::Bool(taken).into());
                }
                Some(Fact::Truth(source, sign)) => {
                    if source != reg.n {
                        learn_truth(source, taken == sign, &mut out);
                    }
                    out.insert(var, Val::Bool(taken).into());
                }
                Some(Fact::Proves(source, sign)) => {
                    if source != reg.n && taken == sign {
                        prove(&super::value::reg(source), &mut out);
                    }
                    out.insert(var, Val::Bool(taken).into());
                }
                Some(Fact::Same(source)) => learn_truth(source, taken, &mut out),
                _ => learn_truth(reg.n, taken, &mut out),
            }
        }
        Expr::Upval(_) => {
            if let Some(copy) = holder(condition, facts) {
                learn_truth(origin(copy, facts), taken, &mut out);
            }
        }
        Expr::Bin(op @ (Op::Eq | Op::Ne), a, b) => {
            if let (reg, Expr::Const(value)) | (Expr::Const(value), reg) = (&**a, &**b)
                && let Some(reg) = holder(reg, facts)
            {
                let equal = taken == (*op == Op::Eq);
                *(if equal { &mut learned } else { &mut excluded }) = Some((reg, value.clone()));
            }
        }
        Expr::Bin(op @ (Op::Lt | Op::Le | Op::Gt | Op::Ge), a, b) => {
            bound(*op, a, b, taken, &mut out);
            if let Some(Fact::Order(op, reg, value, sign)) = eval(condition, facts) {
                learn_order(op, reg, value, taken == sign, &mut out);
            }
        }
        _ => {}
    }
    for (known, op) in [(&learned, Op::Eq), (&excluded, Op::Ne)] {
        if let Some((reg, name)) = known
            && let Some(of) = type_of(&super::value::reg(*reg), facts)
        {
            match compare_type(op, of, name) {
                Some(Fact::Proves(reg, true)) => prove(&super::value::reg(reg), &mut out),
                Some(Fact::Compare(Op::Ne, reg, value)) => {
                    let var = Var::Reg(origin(reg, facts));
                    if let Some(fact) = Fact::without(out.get(&var), &value) {
                        out.insert(var, fact);
                    }
                }
                _ => {}
            }
        }
    }
    if let Some((reg, value)) = excluded {
        // Copies name the register they copy: the fact is about that one.
        let var = Var::Reg(origin(reg, facts));
        if let Some(fact) = Fact::without(out.get(&var), &value) {
            out.insert(var, fact);
        }
    }
    let Some((reg, value)) = learned else {
        return out;
    };
    let key = Key::of(&value).ok().flatten();
    out.insert(Var::Reg(reg), value.into());
    if let Some(key) = key {
        out.update(Marks::about(reg), |_, fact| match fact {
            Fact::Item(dict, index) if *index == reg => match dict.items.get(&key) {
                Some(value) => Change::Set(value.clone().into()),
                None => Change::Keep,
            },
            _ => Change::Keep,
        });
    }
    out
}

/// The integers that a hidden variable of a for loop may be.
fn hidden_bounds(expr: &Expr, facts: &Facts) -> Option<(i64, i64)> {
    let Expr::Pseudo(name, depth) = expr else {
        return None;
    };
    bounds(facts.get(&Var::Pseudo(Rc::clone(name), *depth))?)
}

/// The integers that a fact allows.
fn whole_bounds(fact: &Fact) -> Option<(i64, i64)> {
    match fact {
        Fact::Bounds(from, to) => Some((*from, *to)),
        fact => fact.num().and_then(whole).map(|value| (value, value)),
    }
}

fn bounds(fact: &Fact) -> Option<(i64, i64)> {
    match fact {
        Fact::Bounds(from, to) => Some((*from, *to)),
        fact => {
            let value = fact.num().filter(|value| value.abs() < 1e15)?;
            Some((value.ceil() as i64, value.floor() as i64))
        }
    }
}

/// What a comparison says about the counter of a for loop.
fn bound(op: Op, a: &E, b: &E, taken: bool, facts: &mut Facts) {
    // `counter <= limit`, with either sign of the step.
    if let Expr::Pseudo(name, depth) = &**a
        && let Some(limit) = hidden_bounds(b, facts)
        && let var = Var::Pseudo(Rc::clone(name), *depth)
        && let Some(Fact::Loop(from, _)) = facts.get(&var)
    {
        let to = taken.then_some((limit.0.min(limit.1), limit.0.max(limit.1)));
        let known = Fact::Loop(*from, to);
        facts.insert(var, known);
        return;
    }
    let (reg, value, op) = match (a.copied_reg(), b.copied_reg()) {
        (Some(reg), None) => (reg, b, op),
        (None, Some(reg)) => (reg, a, swapped(op)),
        _ => return,
    };
    if let Some(value) = value.constant() {
        bound_register(op, reg, value, taken, facts);
    }
}

/// What a comparison with a number says about a register that has bounds.
fn bound_register(op: Op, reg: i64, value: &Val, taken: bool, facts: &mut Facts) {
    let Some(value) = value.as_int() else {
        return;
    };
    for reg in BTreeSet::from([reg, origin(reg, facts)]) {
        let Some(&Fact::Bounds(mut from, mut to)) = facts.get(&Var::Reg(reg)) else {
            continue;
        };
        match (op, taken) {
            (Op::Lt, true) | (Op::Ge, false) => to = to.min(value - 1),
            (Op::Le, true) | (Op::Gt, false) => to = to.min(value),
            (Op::Gt, true) | (Op::Le, false) => from = from.max(value + 1),
            _ => from = from.max(value),
        }
        facts.insert(Var::Reg(reg), Fact::Bounds(from, to));
    }
}

/// An assignment to a hidden variable of a for loop.
fn assign_hidden(name: &Name, depth: i64, value: &Expr, facts: &mut Facts) {
    let var = Var::Pseudo(Rc::clone(name), depth);
    let is_whole = |expr: &Expr| hidden_bounds(expr, facts).is_some_and(|(from, to)| from == to);
    let fact = match value {
        Expr::Pseudo(name, depth) => facts.get(&Var::Pseudo(Rc::clone(name), *depth)).cloned(),
        // It starts a step early.
        Expr::Bin(Op::Sub, start, step) if matches!(**step, Expr::Pseudo(..)) => {
            let start = eval(start, facts).as_ref().and_then(bounds);
            let start = start.filter(|(from, to)| from <= to && is_whole(step));
            start.map(|start| Fact::Loop(start, None))
        }
        Expr::Bin(Op::Add, own, step) if matches!(&**own, Expr::Pseudo(own, at) if own == name && *at == depth) => {
            match facts.get(&var) {
                Some(Fact::Loop(from, _)) if is_whole(step) => Some(Fact::Loop(*from, None)),
                _ => None,
            }
        }
        value => eval(value, facts).filter(|fact| bounds(fact).is_some()),
    };
    match fact {
        Some(fact) => facts.insert(var, fact),
        None => facts.remove(&var),
    };
}

/// Sets or removes a field of a known table, wherever the table is known.
fn change(facts: &mut Facts, old: &Rc<Dict>, key: Key, value: Option<Data>) {
    let mut new = Dict::clone(old);
    new.blank = false;
    match value {
        Some(value) => {
            new.items.insert(key, value);
        }
        None => {
            new.items.shift_remove(&key);
        }
    }
    replace(facts, old, &Rc::new(new));
}

fn replace(facts: &mut Facts, old: &Rc<Dict>, new: &Rc<Dict>) {
    facts.update(Marks::TABLE, |_, fact| {
        let Some(table) = fact.table() else {
            return Change::Keep;
        };
        if Rc::ptr_eq(table, old) {
            return Change::Set(fact.with_table(Rc::clone(new)));
        }
        if !table.items.values().any(|value| value.is(old)) {
            return Change::Keep;
        }
        let mut outer = Dict::clone(table);
        for value in outer.items.values_mut().filter(|value| value.is(old)) {
            *value = Data::Dict(Rc::clone(new));
        }
        Change::Set(fact.with_table(Rc::new(outer)))
    });
}

/// Something is stored in a table.
fn fill(table: i64, facts: &mut Facts) {
    let old = facts.get(&Var::Reg(table)).and_then(Fact::table).cloned();
    if let Some(old) = old.filter(|old| old.blank) {
        let mut new = Dict::clone(&old);
        new.blank = false;
        replace(facts, &old, &Rc::new(new));
    }
}

/// Whether a `for ... in` over these values, after the function of the script
/// that they come from, stops at once.
fn is_over(args: &Args, facts: &Facts) -> bool {
    let is_blank = |at: usize| {
        let fact = args.items.get(at).and_then(|arg| eval(arg, facts));
        matches!(fact, Some(Fact::Table(dict)) if dict.blank && !dict.loose)
    };
    let is_next = |at: usize| {
        let fact = args.items.get(at).and_then(|arg| eval(arg, facts));
        matches!(fact, Some(Fact::Global(name)) if &*name == "next")
    };
    is_blank(1) || is_next(1) && is_blank(2)
}

/// The values of a list of arguments, if all are known and accepted.
fn all_values(
    args: &Args,
    facts: &Facts,
    accept: impl Fn(Fact) -> Option<Data>,
) -> Option<Vec<Data>> {
    let mut values = args
        .items
        .iter()
        .map(|arg| accept(eval(arg, facts)?))
        .collect::<Option<Vec<_>>>()?;
    if let Some(tail) = &args.tail {
        let Tail::Temp(name, start) = tail else {
            return None;
        };
        let Some(Fact::Many(rest)) = facts.get(&Var::Temp(Rc::clone(name))) else {
            return None;
        };
        values.extend(rest.iter().skip(*start as usize - 1).cloned());
    }
    Some(values)
}

/// Updates the facts after a statement.
fn apply(stmt: &mut Stmt, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    match stmt {
        Stmt::Close(reg) => shared::close(*reg, facts, lf),
        Stmt::Assign { target, value, .. } => match &**target {
            Expr::Reg(reg) => assign_register(reg.n, value, facts, lf),
            Expr::Upval(up) => shared::assign_upvalue(*up, value, facts, lf),
            Expr::Pseudo(name, depth)
                if matches!(**value, Expr::Bin(..) | Expr::Pseudo(..) | Expr::Const(_)) =>
            {
                let var = Var::Pseudo(Rc::clone(name), *depth);
                given::assign(&var, value, facts, lf);
                assign_hidden(name, *depth, value, facts);
            }
            target => {
                let is_over = matches!(&**value, Expr::GenIter(Some(args)) if is_over(args, facts));
                shared::take(value, facts, lf);
                if let Expr::Pseudo(name, depth) = target {
                    let var = Var::Pseudo(Rc::clone(name), *depth);
                    facts.remove(&var);
                    given::assign(&var, value, facts, lf);
                    if is_over {
                        facts.insert(var, Fact::Many([Data::Val(Val::Bool(false))].into()));
                        return;
                    }
                }
                shared::give(value, facts, lf);
                let mut own = false;
                if let Expr::Index(object, key) = target {
                    given::store(object, facts, lf);
                    given::keep(value, facts, lf);
                    if let Expr::Reg(table) = &**object {
                        own = matches!(facts.get(&Var::Reg(table.n)), Some(Fact::Table(_)));
                        assign_field(table.n, key, value, facts);
                    }
                }
                if !own {
                    shared::run_others(facts, lf);
                }
            }
        },
        Stmt::SetList {
            table,
            start,
            values,
        } => {
            given::store(table, facts, lf);
            given::keep_all(values, facts, lf);
            shared::give_all(values, facts, lf);
            let Expr::Reg(reg) = &**table else {
                return;
            };
            fill(reg.n, facts);
            let Some(Fact::Table(old)) = facts.get(&Var::Reg(reg.n)).cloned() else {
                return;
            };
            let known = all_values(values, facts, |fact| match fact {
                Fact::Const(data) => Some(data),
                Fact::Range(from, to) => Some(Data::Range(from, to)),
                _ => None,
            });
            if let Some(values) = known {
                let mut new = Dict::clone(&old);
                for (index, value) in (*start..).zip(values) {
                    new.items.insert(Key::Int(index), value);
                }
                replace(facts, &old, &Rc::new(new));
            }
        }
        Stmt::Call { .. } => call(stmt, facts, lf),
    }
}

fn assign_register(reg: i64, value: &E, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let sources = shared::take(value, facts, lf);
    let mut fact = of_value(value).or_else(|| eval(value, facts));
    if matches!(
        fact,
        None | Some(Fact::Not(..) | Fact::True(None) | Fact::False | Fact::Maybe(_))
    ) && let Some(source) = value.copied_reg()
    {
        fact = Some(match is_blank(source, facts) {
            true => Val::Nil.into(),
            false => Fact::Same(source),
        });
    }
    // `r = r == "string"`: the register with the type is gone.
    if let Some(Fact::Compare(op @ (Op::Eq | Op::Ne), source, name)) = &fact
        && *source == reg
        && let Some(of) = type_of(&super::value::reg(reg), facts)
    {
        fact = compare_type(*op, of, name);
    }
    let var = Var::Reg(reg);
    let outer = match &**value {
        Expr::Upval(up) => Some(Var::Upval(*up)),
        _ => None,
    };
    if fact == Some(Fact::Same(reg)) {
        // It has a copy of that upvalue already.
        fact = facts.get(&var).cloned();
    }
    given::assign(&var, value, facts, lf);
    let firm = is_firm(value, facts);
    let gives = gives(value, facts);
    let of = type_of(value, facts).filter(|of| *of != reg);
    let size = size(value, facts).filter(|size| size.register() != Some(reg));
    let mut key = shared::key(value, facts);
    let known = fact.as_ref().and_then(Fact::num).is_some();
    let mut formula = (!known).then(|| formula(value, facts)).flatten();
    if let Some(found) = formula.as_ref().and_then(|formula| formula.constant()) {
        fact = Some(Val::Num(found).into());
        formula = None;
        key = key.or(Some(true));
    }
    shared::mark(&var, key, facts);
    dependents(&var, facts);
    mark_formula(&var, formula, facts);
    if fact.as_ref().and_then(Fact::about) == Some(reg) {
        fact = None;
    }
    match fact.as_ref().and_then(Fact::num) {
        Some(number) => lf.constants.insert(reg, number),
        None => lf.constants.remove(&reg),
    };
    match fact {
        Some(fact) => facts.insert(var.clone(), fact),
        None => facts.remove(&var),
    };
    mark_firm(&var, firm, facts);
    if gives {
        facts.insert(Var::Gives(Rc::new(var.clone())), Fact::True(None));
    }
    if let Some(of) = of {
        facts.insert(Var::Type(Rc::new(var.clone())), Fact::Type(of));
    }
    if let Some(size) = size {
        facts.insert(Var::Within(Rc::new(var.clone())), size);
    }
    written([reg], facts);
    // What a test of the upvalue tells holds for the copy, too.
    if let Some(outer) = outer.filter(|outer| !facts.contains_key(outer)) {
        facts.insert(outer, Fact::Same(reg));
    }
    shared::assigned(&var, sources, facts, lf);
}

/// Forgets what is only known in terms of a register that changes. Its copies
/// keep what is known about the value.
pub fn dependents(var: &Var, facts: &mut Facts) {
    let Var::Reg(reg) = var else {
        return;
    };
    let old = facts.get(var).cloned();
    let copies = facts.among(Marks::about(*reg)).into_iter();
    let copies = copies.filter(|(_, fact)| **fact == Fact::Same(*reg));
    let copies: Vec<_> = copies.map(|(copy, _)| Rc::new(copy.clone())).collect();
    let firm = is_firm(&super::value::reg(*reg), facts);
    let size = facts.get(&Var::Within(Rc::new(var.clone()))).cloned();
    for copy in copies {
        if firm {
            facts.insert(Var::Firm(Rc::clone(&copy)), Fact::True(None));
        }
        let own = Var::Within(copy);
        if let Some(size) = &size
            && !facts.contains_key(&own)
        {
            facts.insert(own, size.clone());
        }
    }
    facts.update(Marks::about(*reg), |other, fact| match fact {
        _ if other == var || fact.register() != Some(*reg) => Change::Keep,
        Fact::Same(_) => old.clone().map_or(Change::Drop, Change::Set),
        _ => Change::Drop,
    });
}

fn assign_field(table: i64, key: &E, value: &E, facts: &mut Facts) {
    fill(table, facts);
    let (Some(fact), Some(key)) = (
        facts.get(&Var::Reg(table)).cloned(),
        eval(key, facts).as_ref().and_then(Fact::value).cloned(),
    ) else {
        return;
    };
    let (Some(old), Ok(Some(key))) = (fact.table(), Key::of(&key)) else {
        return;
    };
    let known = match eval(value, facts) {
        Some(Fact::Const(data)) => Some(data),
        Some(Fact::Table(dict)) => Some(Data::Dict(dict)),
        Some(Fact::Range(from, to)) => Some(Data::Range(from, to)),
        _ => None,
    };
    // A field that gets several numbers: a loop counts in it.
    let is_number = |data: &Data| matches!(data, Data::Val(Val::Num(_) | Val::Bool(_)));
    let current = old.items.get(&key);
    let varies = matches!(fact, Fact::Table(_))
        && current
            .zip(known.as_ref())
            .is_some_and(|(current, new)| is_number(current) && is_number(new) && current != new);
    if varies {
        change(facts, old, key, None);
    } else if known.is_some() || current.is_some() {
        change(facts, old, key, known);
    }
}

fn call(stmt: &mut Stmt, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let Stmt::Call {
        temp,
        func,
        args,
        frame,
    } = stmt
    else {
        return;
    };
    let result = Var::Temp(Rc::clone(temp));
    if let Expr::Pseudo(name, depth) = &**func
        && let Some(fact @ Fact::Many(_)) = facts.get(&Var::Pseudo(Rc::clone(name), *depth))
    {
        facts.insert(result, fact.clone());
        return;
    }
    let callee = match &**func {
        Expr::Reg(reg) => {
            let fact = facts.get(&Var::Reg(reg.n));
            fact.and_then(Fact::closure).cloned()
        }
        _ => None,
    };
    let other = match eval(func, facts) {
        Some(Fact::Function(other)) => Some(other),
        _ => None,
    };
    if callee.is_some() && args.tail.is_none() {
        seeded(args, &result, facts);
    }
    let function = match eval(func, facts) {
        Some(Fact::Global(name)) => Some(name),
        _ => None,
    };
    let name = function.as_deref().unwrap_or_default();
    // It raises an error for nil and false.
    for value in args.items.iter().take(needs_values(name)) {
        prove(value, facts);
    }
    given::call(&result, func, function.as_deref(), args, facts, lf);
    let mut pure = facts.contains_key(&result);
    let changes = matches!(
        name,
        "Path2D.SetControlPoints" | "Random.NextNumber" | "Random.NextInteger"
    );
    if changes || datatypes::is_pure(name) {
        pure = true;
        let values = all_values(args, facts, |fact| match fact {
            Fact::Const(data) => Some(data),
            Fact::Table(dict) => Some(Data::Dict(dict)),
            _ => None,
        });
        match values {
            Some(values) if name == "Path2D.SetControlPoints" => {
                if let [Data::Dict(path), Data::Dict(points), ..] = &values[..] {
                    let points = Data::Dict(Rc::new(Dict::clone(points)));
                    change(facts, path, text_key("_pts"), Some(points));
                }
            }
            Some(values) if changes => {
                if let Some((next, value)) = datatypes::next_random(name, &values)
                    && let Some(Data::Dict(old)) = values.first()
                {
                    replace(facts, old, &next);
                    facts.insert(result, Fact::Many([value].into()));
                }
            }
            Some(values) => {
                if let Some(found) = datatypes::call(name, &values) {
                    let keys = args.items.iter().map(|arg| shared::key(arg, facts));
                    shared::mark(&result, keys.fold(None, shared::both), facts);
                    facts.insert(result, Fact::Many(found.into()));
                }
            }
            None if name.starts_with("bit32.") => bits(name, args, &result, facts),
            None => {}
        }
    }
    if name == "pcall"
        && let Some(results) = caught(args, facts)
    {
        // What `error` gets can be a table, which `pcall` returns then.
        let mut given = args.items.iter().skip(1);
        pure = given.all(|arg| eval(arg, facts).is_some_and(|fact| fact.value().is_some()));
        facts.insert(Var::Temp(Rc::clone(temp)), Fact::Many(results.into()));
    }
    if let Some((from, to)) = result_range(name, args, facts)
        && !facts.contains_key(&Var::Temp(Rc::clone(temp)))
    {
        let found = [Data::Range(from, to)];
        facts.insert(Var::Temp(Rc::clone(temp)), Fact::Many(found.into()));
    }
    if name == "bit32.band"
        && let [value, mask] = &args.items[..]
        && args.tail.is_none()
        && let (Some(Fact::Shifted(value)), Some(mask)) = (eval(value, facts), eval(mask, facts))
        && mask.int() == Some(16383)
    {
        let found = [Data::Offset(value & 16383)];
        facts.insert(Var::Temp(Rc::clone(temp)), Fact::Many(found.into()));
    }
    let firm = gives_truthy(name) || gives(func, facts);
    mark_firm(&Var::Temp(Rc::clone(temp)), firm, facts);
    if matches!(name, "type" | "typeof")
        && let [value] = &args.items[..]
        && let Some(reg) = value.copied_reg()
    {
        let mark = Var::Type(Rc::new(Var::Temp(Rc::clone(temp))));
        facts.insert(mark, Fact::Type(origin(reg, facts)));
    }
    if args.items.iter().any(|arg| matches!(**arg, Expr::FrameArg)) {
        let writes = frame_call(func, args, facts, lf).filter(|writes| !writes.is_empty());
        let spares = writes.is_none() && given::spares_frame(func, args, facts, lf);
        *frame = match (writes, std::mem::take(frame)) {
            (None, FrameCall::Unknown | FrameCall::Spares) if spares => FrameCall::Spares,
            (Some(writes), FrameCall::Unknown) => FrameCall::Writes(writes),
            (Some(writes), FrameCall::Writes(before)) if same_writes(&before, &writes) => {
                FrameCall::Writes(before)
            }
            _ => FrameCall::Fails,
        };
        match frame {
            FrameCall::Spares => {}
            FrameCall::Writes(writes) => {
                written(writes.keys().copied(), facts);
                for (reg, value) in writes {
                    let var = Var::Reg(*reg);
                    given::assign(&var, &Expr::Const(value.clone()), facts, lf);
                    dependents(&var, facts);
                    mark_formula(&var, None, facts);
                    facts.insert(var.clone(), value.clone().into());
                    let expr = Expr::Const(value.clone());
                    shared::mark(&var, shared::key(&expr, facts), facts);
                    mark_firm(&var, value.truthy(), facts);
                    shared::assigned(&var, Rc::default(), facts, lf);
                }
            }
            _ => {
                shared::lose_track(facts, lf);
                return;
            }
        }
    }
    if !pure || callee.is_some() {
        let passed: Vec<_> = args.items.iter().map(|arg| formula(arg, facts)).collect();
        let keys = args.items.iter().map(|arg| shared::key(arg, facts));
        let is_guess = keys.fold(None, shared::both) == Some(false);
        shared::call(func, args, function.as_deref(), callee.is_some(), facts, lf);
        if let Some(callee) = callee {
            let result = Var::Temp(Rc::clone(temp));
            shared::answer(&callee, &passed, is_guess, &result, facts, lf);
        } else if let Some(other) = other {
            let result = Var::Temp(Rc::clone(temp));
            shared::results(&other, &passed, is_guess, &result, facts, lf);
        }
    }
}

/// What `pcall` returns for a function that surely raises an error. v15.2 has
/// tests of that, and a path for the other answer, which no run takes.
fn caught(args: &Args, facts: &Facts) -> Option<Vec<Data>> {
    let (func, given) = args.items.split_first()?;
    let failed = Data::Val(Val::Bool(false));
    let is_whole = args.tail.is_none();
    match eval(func, facts)? {
        Fact::Global(name) if &*name == "error" => Some(vec![failed]),
        Fact::Global(name) if &*name == "assert" => match given {
            [value] if is_whole && truth(value, facts) == Some(false) => {
                let message = Val::Str(b"assertion failed!"[..].into());
                Some(vec![failed, Data::Val(message)])
            }
            [value, ..] if truth(value, facts) == Some(false) => Some(vec![failed]),
            _ => None,
        },
        Fact::Code(source) if is_whole && uses_nothing(&source, given.len()) => Some(vec![failed]),
        _ => None,
    }
}

/// Whether a function indexes or calls the first of its further arguments
/// before anything else, `function(s, ...) return (...)() end`, although it
/// gets none.
fn uses_nothing(source: &str, given: usize) -> bool {
    let source: String = source.split_whitespace().collect::<Vec<_>>().join(" ");
    let Some((names, body)) = source
        .strip_prefix("function")
        .and_then(|rest| rest.trim_start().strip_prefix('('))
        .and_then(|rest| rest.split_once("...)"))
    else {
        return false;
    };
    let body = body.trim_start();
    let body = body.strip_prefix("return").unwrap_or(body).trim_start();
    let used = body.strip_prefix("(...)").map(str::trim_start);
    given <= names.matches(',').count() && used.is_some_and(|rest| rest.starts_with(['[', '(']))
}

/// A call of a function of the bit32 library with unknown numbers.
fn bits(name: &str, args: &Args, result: &Var, facts: &mut Facts) {
    let Var::Temp(place) = result else {
        return;
    };
    if args.tail.is_some() {
        return;
    }
    for arg in &args.items {
        name_unknown(arg, place, facts);
    }
    let parts: Option<Vec<_>> = args.items.iter().map(|arg| formula(arg, facts)).collect();
    let Some(found) = parts.and_then(|parts| Formula::bits32(&name.into(), parts)) else {
        return;
    };
    let keys = args.items.iter().map(|arg| shared::key(arg, facts));
    let key = keys.fold(None, shared::both);
    let key = key.or(found.constant().is_some().then_some(true));
    shared::mark(result, key, facts);
    let found = Fact::Formulas(Rc::new(BTreeMap::from([(1, found)])));
    facts.insert(Var::Formula(Rc::new(result.clone())), found);
}

/// How many arguments of a library function, from the first, can be neither nil
/// nor false: Luau raises an error for those.
fn needs_values(name: &str) -> usize {
    let (library, member) = name.split_once('.').unwrap_or(("", name));
    match (library, member) {
        ("math", "atan2" | "fmod" | "ldexp" | "pow" | "random") => 2,
        ("math", "clamp" | "lerp") => 3,
        ("math", "map") => 5,
        ("math", "max" | "min") | ("string", "char") => usize::MAX,
        ("math", _) => 1,
        ("bit32", "band" | "bor" | "btest" | "bxor") => usize::MAX,
        ("bit32", "bnot" | "byteswap" | "countlz" | "countrz") => 1,
        ("bit32", "replace") => 3,
        ("bit32", _) => 2,
        ("string", "find" | "gmatch" | "match" | "rep" | "sub" | "unpack") => 2,
        ("string", "gsub") => 3,
        ("string", _) => 1,
        ("table", "pack") => 0,
        ("table", "move") => 4,
        ("table", _) => 1,
        ("buffer", "copy" | "fill") => 3,
        ("buffer", member) if member.starts_with("read") => 2,
        ("buffer", member) if member.starts_with("write") => 3,
        ("buffer", _) => 1,
        ("coroutine", "close" | "create" | "resume" | "status" | "wrap") => 1,
        ("utf8", "offset") => 2,
        ("utf8", _) => 1,
        ("", "assert" | "ipairs" | "next" | "pairs" | "rawget" | "rawlen" | "rawset") => 1,
        ("", "select" | "setmetatable" | "unpack") => 1,
        _ => 0,
    }
}

/// Whether the first result of a library function is neither nil nor false.
fn gives_truthy(name: &str) -> bool {
    let (library, member) = name.split_once('.').unwrap_or(("", name));
    match library {
        "" => matches!(
            member,
            "setmetatable"
                | "tostring"
                | "type"
                | "typeof"
                | "ipairs"
                | "pairs"
                | "tick"
                | "time"
                | "getfenv"
                | "getgenv"
                | "newproxy"
        ),
        "string" => !matches!(member, "find" | "match" | "byte" | "unpack"),
        "bit32" => member != "btest",
        "table" => matches!(member, "pack" | "create" | "concat" | "clone"),
        "math" => !matches!(member, "noise" | "randomseed"),
        "os" => matches!(member, "time" | "clock" | "date"),
        "coroutine" => matches!(member, "create" | "wrap" | "running" | "status"),
        "task" => matches!(member, "spawn" | "defer" | "delay" | "wait"),
        "buffer" => matches!(member, "create" | "fromstring"),
        "Instance" | "Vector3" | "Vector2" | "CFrame" | "Color3" | "UDim2" | "UDim" | "Random"
        | "TweenInfo" | "NumberRange" | "NumberSequence" | "ColorSequence" | "RaycastParams"
        | "OverlapParams" | "Ray" | "Rect" => {
            member.starts_with("new") || member.starts_with("from")
        }
        _ => false,
    }
}

fn same_writes(a: &BTreeMap<i64, Val>, b: &BTreeMap<i64, Val>) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|((reg, value), (reg2, value2))| reg == reg2 && value.identical(value2))
}

pub fn forget(facts: &mut Facts, regs: &Set<i64>) {
    facts.update(Marks::ALL, |var, fact| match var.subject() {
        Var::Reg(reg) if regs.contains(reg) && !matches!(fact, Fact::Global(_)) => Change::Drop,
        _ => Change::Keep,
    });
}

/// `f(seed, low, high)` gives a random number.
fn seeded(args: &Args, result: &Var, facts: &mut Facts) {
    if args.items.len() != 3 {
        return;
    }
    let int = |index: usize| eval(&args.items[index], facts).and_then(|fact| whole(fact.num()?));
    if let (Some(_), Some(low), Some(high)) = (int(0), int(1), int(2))
        && 1 <= low
        && low <= high
        && high <= 10000
    {
        let range = Data::Range(low as f64, high as f64);
        facts.insert(result.clone(), Fact::Many([range].into()));
    }
}

/// The numbers that a library function returns one of.
fn result_range(name: &str, args: &Args, facts: &Facts) -> Option<(f64, f64)> {
    match (name, &args.items[..], &args.tail) {
        ("math.random", [from, to], None) => {
            let (from, to) = (eval(from, facts)?.num()?, eval(to, facts)?.num()?);
            (from <= to).then_some((from, to))
        }
        ("string.len", ..) => Some((0.0, LONGEST as f64)),
        _ => None,
    }
}

/// The registers a call writes when it gets the caller's register file and
/// constants: decryptors leave the plain text there. The live session runs the
/// closure, which must not have upvalues.
fn frame_call(
    func: &E,
    args: &Args,
    facts: &Facts,
    lf: &mut Lifter<'_, '_>,
) -> Option<BTreeMap<i64, Val>> {
    let closure = facts.get(&Var::Reg(func.reg()?))?.closure()?;
    if !closure.upvalues.is_empty() || args.tail.is_some() {
        return None;
    }
    let path = lf.dump.path(closure.proto.table()?.tid?)?;
    let mut request = format!("!{}!", path.replace(',', "~"));
    for (at, arg) in args.items.iter().enumerate() {
        if at > 0 {
            request.push('/');
        }
        if matches!(**arg, Expr::FrameArg) {
            request.push('F');
            continue;
        }
        let fact = eval(arg, facts)?;
        match fact.value()? {
            Val::Nil => request.push('z'),
            Val::Bool(value) => request.push(if *value { 't' } else { 'f' }),
            Val::Num(value) if value.is_finite() => {
                request.push('n');
                request.push_str(&number_text(*value));
            }
            Val::Str(text) => {
                request.push('s');
                for byte in text.iter() {
                    request.push_str(&format!("{byte:02x}"));
                }
            }
            _ => return None,
        }
    }
    let Val::Table(written) = lf.dump.request(request)? else {
        return None;
    };
    let mut writes = BTreeMap::new();
    for (key, value) in written.entries() {
        if !value.is_plain() {
            return None;
        }
        writes.insert(key.int()?, value);
    }
    closure.evaluated.set(true);
    Some(writes)
}

/// Finds a comparison with a constant of a register that holds different
/// integers: part of the script's own flattened control flow. The states keep
/// the values of such a register apart.
fn flattened(expr: &Expr, facts: &Facts, lf: &mut Lifter<'_, '_>) -> bool {
    if lf.stack_base.is_some() {
        return false;
    }
    let Expr::Bin(Op::Le | Op::Lt | Op::Ge | Op::Gt | Op::Eq, a, b) = expr else {
        return false;
    };
    for (side, other) in [(a, b), (b, a)] {
        if let (Some(reg), Some(Some(_))) = (side.reg(), other.constant().map(Val::as_int)) {
            let reg = origin(reg, facts);
            let known = matches!(facts.get(&Var::Reg(reg)), Some(Fact::Const(_)));
            if !known
                && lf.merged.contains(&reg)
                && !lf.selectors.contains(&reg)
                && !lf.computed.contains(&reg)
            {
                lf.selectors.insert(reg);
                lf.jump_regs.insert(reg);
                return true;
            }
        }
    }
    false
}

// ---- numbers that Luraph computes

/// An expression with the numbers that Luraph computes from its own instead of
/// how it does that, if it has such.
fn settled(expr: &E, facts: &Facts) -> Option<E> {
    let known = match &**expr {
        Expr::Const(_) => return None,
        _ if shared::key(expr, facts) == Some(true) => eval(expr, facts),
        _ => None,
    };
    if let Some(value) = known
        .and_then(|fact| fact.num())
        .filter(|value| value.is_finite())
    {
        return Some(constant(Val::Num(value)));
    }
    let pair = |a: &E, b: &E| {
        let (new_a, new_b) = (settled(a, facts), settled(b, facts));
        let changed = new_a.is_some() || new_b.is_some();
        changed.then(|| {
            let a = new_a.unwrap_or_else(|| Rc::clone(a));
            (a, new_b.unwrap_or_else(|| Rc::clone(b)))
        })
    };
    let new = match &**expr {
        Expr::Bin(op, a, b) => {
            let (a, b) = pair(a, b)?;
            Expr::Bin(*op, a, b)
        }
        Expr::Index(object, key) => {
            let (object, key) = pair(object, key)?;
            Expr::Index(object, key)
        }
        Expr::Un(op, value) => Expr::Un(*op, settled(value, facts)?),
        Expr::NewTable(items) => {
            let mut items = items.clone();
            let mut changed = false;
            for (_, value) in &mut items {
                if let Some(new) = settled(value, facts) {
                    *value = new;
                    changed = true;
                }
            }
            if !changed {
                return None;
            }
            Expr::NewTable(items)
        }
        _ => return None,
    };
    Some(Rc::new(new))
}

fn settle_all(args: &mut Args, facts: &Facts) {
    for arg in &mut args.items {
        if let Some(new) = settled(arg, facts) {
            *arg = new;
        }
    }
}

/// A call of Luraph's, with nothing but known numbers: what it calls, and them.
fn own_call(func: &E, args: &Args, facts: &Facts) -> Option<(Name, Vec<E>)> {
    let Fact::Global(name) = eval(func, facts)? else {
        return None;
    };
    let mut numbers = Vec::new();
    let mut own = &*name == "type";
    for arg in &args.items {
        match shared::key(arg, facts) {
            Some(false) => return None,
            key => own |= key.is_some() && name.starts_with("bit32."),
        }
        let number = eval(arg, facts)?
            .num()
            .filter(|number| number.is_finite())?;
        numbers.push(constant(Val::Num(number)));
    }
    (own && args.tail.is_none()).then_some((name, numbers))
}

fn settle(stmt: &mut Stmt, facts: &Facts) {
    match stmt {
        Stmt::Assign { target, value, .. } => {
            if let Expr::Index(object, key) = &**target
                && let Some(key) = settled(key, facts)
            {
                *target = Rc::new(Expr::Index(Rc::clone(object), key));
            }
            if let Some(new) = settled(value, facts) {
                *value = new;
            }
        }
        Stmt::Call { func, args, .. } => match own_call(func, args, facts) {
            Some((name, numbers)) => {
                // Luraph reads its library functions anew each time.
                *func = Rc::new(Expr::Global(name));
                args.items = numbers;
            }
            None => settle_all(args, facts),
        },
        Stmt::SetList { values, .. } => settle_all(values, facts),
        Stmt::Close(_) => {}
    }
}

/// The error that a statement always raises: scripts stop themselves with the
/// length of a number, say.
fn failure(stmt: &Stmt, facts: &Facts) -> Option<String> {
    let kind = |expr: &E| match eval(expr, facts)?.value()? {
        Val::Num(_) => Some("number"),
        Val::Bool(_) => Some("boolean"),
        _ => None,
    };
    match stmt {
        Stmt::Assign { value, .. } => match &**value {
            Expr::Un(UnOp::Len, of) => {
                Some(format!("attempt to get length of a {} value", kind(of)?))
            }
            Expr::Index(object, _) => Some(format!("attempt to index a {} value", kind(object)?)),
            _ => None,
        },
        Stmt::Call { func, .. } => Some(format!("attempt to call a {} value", kind(func)?)),
        _ => None,
    }
}

/// A state that an instruction leads to: the facts there, and which leaf of
/// the instruction's tree it is.
pub struct Edge {
    pub state: Rc<State>,
    pub facts: Facts,
    pub leaf: Vec<bool>,
}

/// Walks the tree of an instruction under `facts` and collects the states it
/// can reach. False if the walk must start again.
pub fn propagate(
    node: &mut Node,
    mut facts: Facts,
    leaf: &mut Vec<bool>,
    edges: &mut Vec<Edge>,
    lf: &mut Lifter<'_, '_>,
) -> bool {
    // The last pass knows all facts there are.
    let last = lf.notes.is_some();
    node.ends = None;
    for (at, stmt) in node.stmts.iter_mut().enumerate() {
        if let Some(reason) = failure(stmt, &facts) {
            node.ends = Some((at, End::Error(reason)));
            return true;
        }
        let hangs = match stmt {
            Stmt::Call { func, .. } => shared::hangs(func, &facts, lf),
            _ => false,
        };
        if let Stmt::Assign { value, .. } = stmt
            && flattened(value, &facts, lf)
        {
            return false;
        }
        if last {
            let mut original = stmt.clone();
            settle(stmt, &facts);
            prove_used(&original, &mut facts);
            apply(&mut original, &mut facts, lf);
            if let (Stmt::Call { frame, .. }, Stmt::Call { frame: found, .. }) = (stmt, original) {
                *frame = found;
            }
        } else {
            prove_used(stmt, &mut facts);
            apply(stmt, &mut facts, lf);
        }
        if hangs {
            node.ends = Some((at, End::Call));
            return true;
        }
    }
    let Some(condition) = &node.condition else {
        match &mut node.outcome {
            Outcome::Next(state) => edges.push(Edge {
                state: Rc::clone(state),
                facts,
                leaf: leaf.clone(),
            }),
            Outcome::Return(values) => {
                shared::returned(values, &facts, lf);
                shared::give_all(values, &mut facts, lf);
                if last {
                    settle_all(values, &facts);
                }
            }
            _ => {}
        }
        return true;
    };
    if flattened(condition, &facts, lf) {
        return false;
    }
    prove_operands(condition, &mut facts);
    node.sure = None;
    let decided = known_truth(condition, &facts).or_else(|| {
        // Scripts test such values too.
        let (tested, sign) = positive(condition);
        let (truth, sure) = match eval(tested, &facts) {
            Some(Fact::Likely(truth, sure)) => (truth, sure),
            _ => is_firm(tested, &facts).then_some((true, true))?,
        };
        let side = truth == sign;
        node.sure = sure.then_some(side);
        lf.decides_test(leaf, side).then_some(side)
    });
    let sure = node.sure;
    let decided = decided.or_else(|| {
        let side = lf.only_side(leaf)?;
        Some(sure.unwrap_or(side))
    });
    let shown = last.then(|| settled(condition, &facts)).flatten();
    let sides = match decided {
        Some(taken) => {
            node.decided = match node.decided {
                None => Some(Some(taken)),
                Some(Some(before)) if before == taken => Some(Some(taken)),
                _ => Some(None),
            };
            vec![(taken, edge(condition, taken, &facts))]
        }
        None => {
            // The walk comes back if it has to look into a test first.
            if lf.new_sides.is_empty() {
                node.decided = Some(None);
            }
            let side = |side: bool| {
                let mut facts = edge(condition, side, &facts);
                if sure == Some(!side) {
                    facts.insert(Var::Dead, Fact::True(None));
                }
                (side, facts)
            };
            vec![side(false), side(true)]
        }
    };
    if shown.is_some() {
        node.condition = shown;
    }
    for (side, facts) in sides {
        let child = if side {
            &mut node.then
        } else {
            &mut node.other
        };
        if let Some(child) = child {
            leaf.push(side);
            // What never runs says nothing about the function.
            let hides = last && is_dead(&facts);
            let notes = hides.then(|| lf.notes.replace(shared::Notes::default()));
            let goes_on = propagate(child, facts, leaf, edges, lf);
            if let Some(notes) = notes {
                lf.notes = notes;
            }
            if !goes_on {
                return false;
            }
            leaf.pop();
        }
    }
    true
}

/// What holds on one side of a test in the tree of an instruction, by the path
/// to the test there.
pub fn on_side(
    mut node: &Node,
    path: &[bool],
    side: bool,
    mut facts: Facts,
    lf: &mut Lifter<'_, '_>,
) -> Facts {
    let mut sides = path.iter().copied().chain([side]);
    loop {
        for stmt in &node.stmts {
            prove_used(stmt, &mut facts);
            apply(&mut stmt.clone(), &mut facts, lf);
        }
        let (Some(condition), Some(side)) = (&node.condition, sides.next()) else {
            return facts;
        };
        prove_operands(condition, &mut facts);
        facts = edge(condition, side, &facts);
        match if side { &node.then } else { &node.other } {
            Some(child) => node = child,
            None => return facts,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn field(object: i64, member: &str) -> Expr {
        Expr::Index(reg(object), constant(Val::str(member)))
    }

    #[test]
    fn knows_library_functions_with_truthy_results() {
        let mut facts = Facts::default();
        facts.insert(Var::Reg(1), Fact::Global("math".into()));
        facts.insert(Var::Reg(2), Val::str("%d").into());
        facts.insert(Var::Reg(3), Fact::True(None));
        assert!(gives(&field(1, "clamp"), &facts));
        assert!(!gives(&field(1, "noise"), &facts));
        assert!(gives(&field(2, "format"), &facts));
        assert!(!gives(&field(2, "find"), &facts));
        assert!(!gives(&field(3, "clamp"), &facts));
        // It is not a claim about the function itself, and ends with it.
        let var = Var::Reg(4);
        facts.insert(Var::Gives(Rc::new(var.clone())), Fact::True(None));
        assert!(gives(&reg(4), &facts));
        assert!(!is_firm(&reg(4), &facts));
        mark_firm(&var, true, &mut facts);
        assert!(!gives(&reg(4), &facts));
    }

    fn number(value: f64) -> E {
        constant(Val::Num(value))
    }

    fn bin(op: Op, a: &E, b: &E) -> E {
        Rc::new(Expr::Bin(op, Rc::clone(a), Rc::clone(b)))
    }

    fn not(value: &E) -> E {
        Rc::new(Expr::Un(UnOp::Not, Rc::clone(value)))
    }

    fn join(a: &Facts, b: &Facts) -> Facts {
        meet(a, b, &mut Set::default()).unwrap_or_else(|| a.clone())
    }

    #[test]
    fn learns_from_statements_that_raise_no_error() {
        let mut facts = Facts::default();
        // `r1.x + (r2 and r3.y)`: r3 may never have been looked at.
        let field = |of: i64| Rc::new(field(of, "x"));
        let and = bin(Op::And, &reg(2), &field(3));
        let value = bin(Op::Add, &field(1), &and);
        prove_operands(&value, &mut facts);
        assert!(is_firm(&reg(1), &facts));
        assert!(!is_firm(&reg(2), &facts));
        assert!(!is_firm(&reg(3), &facts));
        // Any two values can be equal; only numbers and strings have an order.
        prove_operands(&bin(Op::Eq, &reg(4), &reg(5)), &mut facts);
        assert!(!is_firm(&reg(4), &facts));
        prove_operands(&bin(Op::Lt, &reg(4), &reg(5)), &mut facts);
        assert!(is_firm(&reg(4), &facts) && is_firm(&reg(5), &facts));
        // What holds for a copy holds for the register it was copied from.
        facts.insert(Var::Reg(7), Fact::Same(6));
        prove(&reg(7), &mut facts);
        assert!(is_firm(&reg(6), &facts));
    }

    #[test]
    fn knows_which_arguments_must_have_values() {
        assert_eq!(needs_values("bit32.bnot"), 1);
        assert_eq!(needs_values("bit32.lshift"), 2);
        assert_eq!(needs_values("bit32.bxor"), usize::MAX);
        assert_eq!(needs_values("string.sub"), 2);
        assert_eq!(needs_values("ipairs"), 1);
        assert_eq!(needs_values("table.find"), 1);
        // These take nil, too.
        assert_eq!(needs_values("tostring"), 0);
        assert_eq!(needs_values("table.pack"), 0);
    }

    #[test]
    fn learns_from_the_type_of_a_value() {
        let mut facts = Facts::default();
        facts.insert(Var::Type(Rc::new(Var::Reg(2))), Fact::Type(1));
        let is = |name: &str| bin(Op::Eq, &reg(2), &constant(Val::str(name)));
        let on = |name: &str, taken: bool| edge(&is(name), taken, &facts);
        assert!(is_firm(&reg(1), &on("string", true)));
        assert!(!is_firm(&reg(1), &on("string", false)));
        // It can be false.
        assert!(!is_firm(&reg(1), &on("boolean", true)));
        assert!(!is_firm(&reg(1), &on("nil", true)));
        // `r3 = r2 == "table"; if not r3`
        let mut facts = facts.clone();
        facts.insert(
            Var::Reg(3),
            compare_type(Op::Eq, 1, &Val::str("table")).unwrap(),
        );
        assert!(is_firm(&reg(1), &edge(&not(&reg(3)), false, &facts)));
        assert!(!is_firm(&reg(1), &edge(&not(&reg(3)), true, &facts)));
    }

    #[test]
    fn learns_the_size_of_a_number() {
        let likely = |op: Op, value: f64, facts: &Facts| likely(op, &reg(1), &number(value), facts);
        let facts = Facts::default();
        // `if not (0.1 < r1)`
        let test = not(&bin(Op::Lt, &number(0.1), &reg(1)));
        let above = edge(&test, false, &facts);
        assert_eq!(likely(Op::Ne, 0.0, &above), Some(true));
        assert_eq!(likely(Op::Eq, 0.1, &above), Some(false));
        assert_eq!(likely(Op::Gt, 0.1, &above), Some(true));
        assert_eq!(likely(Op::Lt, 0.2, &above), None);
        // On the other side it is at most 0.1, or nan: that is no number to be
        // equal to, but not below any other either.
        let other = edge(&test, true, &facts);
        assert_eq!(likely(Op::Ne, 0.2, &other), Some(true));
        assert_eq!(likely(Op::Ge, 0.2, &other), Some(false));
        assert_eq!(likely(Op::Lt, 0.2, &other), None);
        assert_eq!(likely(Op::Eq, 0.1, &other), None);
        // `r2 = r1 < 5; if r2`
        let mut stored = facts.clone();
        let fact = eval(&bin(Op::Lt, &reg(1), &number(5.0)), &facts).unwrap();
        stored.insert(Var::Reg(2), fact);
        let below = edge(&reg(2), true, &stored);
        assert_eq!(likely(Op::Lt, 5.0, &below), Some(true));
        assert_eq!(likely(Op::Lt, 4.0, &below), None);
        // Tests add up.
        let both = edge(&bin(Op::Ge, &reg(1), &number(3.0)), true, &below);
        assert_eq!(likely(Op::Eq, 2.0, &both), Some(false));
        assert_eq!(likely(Op::Eq, 5.0, &both), Some(false));
        assert_eq!(likely(Op::Eq, 4.0, &both), None);
    }

    #[test]
    fn knows_that_an_ordered_number_equals_itself() {
        let same = bin(Op::Eq, &reg(1), &reg(1));
        let facts = Facts::default();
        assert!(matches!(
            eval(&same, &facts),
            Some(Fact::Likely(true, false))
        ));
        // `r1 <= 5` holds, so it is not nan. Where it does not, it may be.
        let test = bin(Op::Le, &reg(1), &number(5.0));
        assert_eq!(truth(&same, &edge(&test, true, &facts)), Some(true));
        assert_eq!(truth(&same, &edge(&test, false, &facts)), None);
    }

    #[test]
    fn joins_the_sizes_of_a_number() {
        let facts = Facts::default();
        let when = |op: Op, value: f64| edge(&bin(op, &reg(1), &number(value)), true, &facts);
        let size = |facts: &Facts| facts.get(&Var::Within(Rc::new(Var::Reg(1)))).cloned();
        let (small, large) = (when(Op::Le, 1.0), when(Op::Ge, 4.0));
        let more = when(Op::Ge, 7.0);
        assert_eq!(
            size(&join(&large, &more)),
            Some(Fact::Within(4.0, f64::INFINITY, false))
        );
        // Any number at all, but no nan.
        assert_eq!(
            size(&join(&small, &large)),
            Some(Fact::Within(f64::NEG_INFINITY, f64::INFINITY, false))
        );
        assert_eq!(size(&join(&small, &facts)), None);
        let mut two = facts.clone();
        two.insert(Var::Reg(1), Val::Num(2.0).into());
        let joined = Some(Fact::Within(2.0, f64::INFINITY, false));
        assert_eq!(size(&join(&large, &two)), joined);
        assert_eq!(size(&join(&two, &large)), joined);
    }

    #[test]
    fn follows_a_number_that_was_added_to() {
        let within = |reg: i64| Var::Within(Rc::new(Var::Reg(reg)));
        let mut facts = Facts::default();
        facts.insert(Var::Reg(1), Fact::Bounds(-10, 2));
        let sum = size(&bin(Op::Add, &reg(1), &number(-73.93)), &facts);
        assert_eq!(sum, Some(Fact::Sum(1, -73.93)));
        facts.insert(within(2), sum.expect("the size is known"));
        // The jump `(r2 // 128 & 16383) % 201`: from -83.93 to -71.93.
        let shifted = eval(&bin(Op::FloorDiv, &reg(2), &number(128.0)), &facts);
        assert_eq!(shifted, Some(Fact::Shifted(-1)));
        let by = Val::Num(201.0).into();
        // (the lowest 14 bits of -1)
        let target = eval_arith(Op::Mod, &Fact::Offset(16383), &by);
        assert_eq!(target, Some(Fact::Offset(102)));
        // No guess if the size rules out what is usual, or tells too little.
        assert_eq!(
            eval(&bin(Op::FloorDiv, &reg(2), &number(4.0)), &facts),
            None
        );
        // Nothing holds for the sum once the register changes.
        dependents(&Var::Reg(1), &mut facts);
        facts.remove(&Var::Reg(1));
        assert_eq!(range(&reg(2), &facts), None);
        // Of nothing known, nothing is told.
        let unknown = Facts::default();
        assert_eq!(size(&bin(Op::Add, &reg(1), &number(1.0)), &unknown), None);
    }

    #[test]
    fn keeps_a_sum_that_holds_on_both_paths() {
        let within = Var::Within(Rc::new(Var::Reg(2)));
        let mut sum = Facts::default();
        sum.insert(Var::Reg(1), Fact::Bounds(0, 1));
        sum.insert(within.clone(), Fact::Sum(1, -17.5));
        for (value, holds) in [(-18.5, true), (-18.0, false)] {
            let mut set = Facts::default();
            set.insert(Var::Reg(1), Val::Num(-1.0).into());
            set.insert(Var::Reg(2), Val::Num(value).into());
            for both in [join(&sum, &set), join(&set, &sum)] {
                assert_eq!(both.get(&Var::Reg(1)), Some(&Fact::Bounds(-1, 1)));
                let kept = both.get(&within) == Some(&Fact::Sum(1, -17.5));
                assert_eq!(kept, holds);
            }
        }
    }

    #[test]
    fn keeps_the_whole_part_of_two_fractions() {
        let set = |value: f64| {
            let mut facts = Facts::default();
            facts.insert(Var::Reg(1), Val::Num(value).into());
            facts
        };
        let whole = |a: f64, b: f64| {
            let both = join(&set(a), &set(b));
            eval(&bin(Op::FloorDiv, &reg(1), &number(1.0)), &both)
        };
        assert_eq!(whole(0.45, 0.007), Some(Fact::Shifted(0)));
        assert_eq!(whole(2.5, 2.25), Some(Fact::Shifted(2)));
        assert_eq!(whole(0.45, 1.5), None);
    }

    #[test]
    fn keeps_marks_of_copies_when_paths_join() {
        let mut copied = Facts::default();
        copied.insert(Var::Reg(2), Fact::Same(1));
        copied.insert(Var::Firm(Rc::new(Var::Reg(1))), Fact::True(None));
        let mut marked = Facts::default();
        marked.insert(Var::Firm(Rc::new(Var::Reg(2))), Fact::True(None));
        for (a, b) in [(&copied, &marked), (&marked, &copied)] {
            assert!(is_firm(&reg(2), &join(a, b)));
        }
        let unknown = Facts::default();
        assert!(!is_firm(&reg(2), &join(&copied, &unknown)));
        // The copies keep what was known once the register changes.
        dependents(&Var::Reg(1), &mut copied);
        copied.remove(&Var::Firm(Rc::new(Var::Reg(1))));
        assert!(is_firm(&reg(2), &copied));
    }

    fn number_in(reg: i64, facts: &Facts) -> Option<f64> {
        eval(&super::super::value::reg(reg), facts)?.num()
    }

    #[test]
    fn keeps_a_number_that_only_one_path_sets() {
        let mut start = Facts::default();
        start.insert(Var::Written, Fact::Written(Rc::default()));
        let key = Var::Key(Rc::new(Var::Reg(1)));
        let mut set = start.clone();
        written([1], &mut set);
        set.insert(Var::Reg(1), Val::Num(98_233_786.0).into());
        set.insert(key.clone(), Fact::True(None));
        for both in [join(&set, &start), join(&start, &set)] {
            // It is nil or the number: only its use tells.
            assert_eq!(number_in(1, &both), None);
            assert_eq!(both.get(&Var::Reg(1)), Some(&Fact::Maybe(98_233_786.0)));
            let mut used = both.clone();
            prove_operands(&bin(Op::Add, &reg(1), &number(1.0)), &mut used);
            assert_eq!(number_in(1, &used), Some(98_233_786.0));
            assert_eq!(used.get(&key), Some(&Fact::True(None)));
            assert_eq!(
                number_in(1, &edge(&reg(1), true, &both)),
                Some(98_233_786.0)
            );
            assert_eq!(truth(&reg(1), &edge(&reg(1), false, &both)), Some(false));
            // The same path again is no news.
            assert_eq!(join(&both, &set).get(&Var::Reg(1)), both.get(&Var::Reg(1)));
            assert_eq!(
                join(&both, &start).get(&Var::Reg(1)),
                both.get(&Var::Reg(1))
            );
        }
        // Another number, or a register that something else may have set.
        let mut other = start.clone();
        other.insert(Var::Reg(1), Val::Num(5.0).into());
        assert_eq!(join(&join(&set, &start), &other).get(&Var::Reg(1)), None);
        let mut unknown = start.clone();
        written([1], &mut unknown);
        assert_eq!(join(&set, &unknown).get(&Var::Reg(1)), None);
        assert_eq!(join(&set, &Facts::default()).get(&Var::Reg(1)), None);
    }

    #[test]
    fn knows_which_registers_are_still_nil() {
        let mut facts = Facts::default();
        // Nothing is known about any.
        assert!(!is_blank(1, &facts));
        facts.insert(Var::Written, Fact::Written(Rc::default()));
        written([3, 1, CARRIED + 1], &mut facts);
        written([1], &mut facts);
        assert_eq!(
            facts.get(&Var::Written),
            Some(&Fact::Written([1, 3].into()))
        );
        assert!(!is_blank(1, &facts) && is_blank(2, &facts));
        // The interpreter's own do not start with nil.
        assert!(!is_blank(CARRIED + 2, &facts));
        let mut other = Facts::default();
        other.insert(Var::Written, Fact::Written([2].into()));
        let both = join(&facts, &other);
        assert_eq!(
            both.get(&Var::Written),
            Some(&Fact::Written([1, 2, 3].into()))
        );
        assert_eq!(join(&facts, &Facts::default()).get(&Var::Written), None);
    }

    #[test]
    fn knows_what_pcall_returns_for_functions_that_fail() {
        let library = super::super::value::global;
        let run = |func: E, given: Vec<E>, facts: &Facts| {
            let items = std::iter::once(func).chain(given).collect();
            let results = caught(&Args { items, tail: None }, facts)?;
            assert!(matches!(results[0].val(), Some(Val::Bool(false))));
            Some(results.len())
        };
        let facts = Facts::default();
        assert_eq!(run(library("error"), vec![], &facts), Some(1));
        let no = constant(Val::Bool(false));
        // It is known what the message is.
        assert_eq!(run(library("assert"), vec![no], &facts), Some(2));
        assert_eq!(run(library("assert"), vec![number(1.0)], &facts), None);
        assert_eq!(run(library("assert"), vec![reg(1)], &facts), None);
        assert_eq!(run(library("print"), vec![], &facts), None);
        let own = |source: &str, given: Vec<E>| {
            let mut facts = Facts::default();
            facts.insert(Var::Reg(5), Fact::Code(source.into()));
            run(reg(5), given, &facts).is_some()
        };
        assert!(own("function(s,...)return(...)();end", vec![]));
        assert!(own("function(s,...)(...)[...]=nil;end", vec![]));
        // `s` gets the first argument, `...` the second.
        let index = "function(s,...)return(...)[...];end";
        assert!(own(index, vec![number(1.0)]));
        assert!(!own(index, vec![number(1.0), reg(1)]));
        assert!(!own("function(s,...)return s;end", vec![]));
        // This one compares it with nil.
        assert!(!own("function(s,...)return(...)==nil;end", vec![]));
    }

    #[test]
    fn divides_a_number_that_tests_left_few_values_for() {
        let by = |value: f64| bin(Op::FloorDiv, &reg(8), &number(value));
        let mut facts = Facts::default();
        assert_eq!(eval(&by(8.0), &facts), Some(Fact::Shifted(0)));
        assert_eq!(eval(&by(7.0), &facts), None);
        learn_order(Op::Gt, 8, 176.0, true, &mut facts);
        // The usual guess, 0, is not possible.
        assert_eq!(eval(&by(8.0), &facts), None);
        learn_order(Op::Le, 8, 182.0, true, &mut facts);
        assert_eq!(eval(&by(8.0), &facts), Some(Fact::Shifted(22)));
        // 176.5 to 182 is not one number when it is divided by 4.
        assert_eq!(eval(&by(4.0), &facts), None);
    }

    #[test]
    fn learns_about_an_upvalue_from_its_copy() {
        let up = Up(3, None);
        let of: E = Rc::new(Expr::Upval(up));
        let mut facts = Facts::default();
        facts.insert(Var::Upval(up), Fact::Same(9));
        let taken = edge(&of, true, &facts);
        assert_eq!(truth(&reg(9), &taken), Some(true));
        let same = edge(&bin(Op::Eq, &of, &number(7.0)), true, &facts);
        assert_eq!(number_in(9, &same), Some(7.0));
        assert_eq!(eval(&of, &same).and_then(|fact| fact.num()), Some(7.0));
    }
}
