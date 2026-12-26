//! Numbers in terms of others that are not known. Luraph computes the keys of
//! v15.2 that way: functions of the script hand them on changed, and some of
//! what it computes them from gives the same whatever goes in.

use super::builtins::{self, arith};
use super::value::{Map, Val};
use crate::lower::{Name, Op};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;

/// How many values a formula is tried with. Two formulas that agree on all are
/// the same.
const SAMPLES: usize = 24;
/// Luraph multiplies 32-bit integers in halves: no formula that hides a
/// constant has fewer steps than this.
const LEAST_HIDDEN: u32 = 16;
/// Longer ones are given up.
const MOST: u32 = 4000;

pub type F = Rc<Formula>;

#[derive(Debug)]
enum Form {
    Number(f64),
    /// An argument of the function, from 1.
    Argument(i64),
    /// What a variable held at some instruction.
    Unknown,
    Bin(Op, F, F),
    /// A function of the bit32 library.
    Bits(Name, Vec<F>),
}

#[derive(Debug)]
pub struct Formula {
    form: Form,
    samples: [f64; SAMPLES],
    /// How many steps it has.
    size: u32,
    /// Only made of numbers and arguments.
    is_closed: bool,
}

impl PartialEq for Formula {
    fn eq(&self, other: &Self) -> bool {
        self.bits().eq(other.bits())
    }
}

impl Eq for Formula {}

impl Hash for Formula {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bits().for_each(|bits| bits.hash(state));
    }
}

/// Numbers that look random, but are the same each time.
fn samples(seed: impl Hash) -> [f64; SAMPLES] {
    let mut out = [0.0; SAMPLES];
    for (at, sample) in out.iter_mut().enumerate() {
        // The second is the complement of the first: no bit is always the same.
        let mut hasher = DefaultHasher::new();
        (&seed, if at == 1 { 0 } else { at }).hash(&mut hasher);
        let value = hasher.finish() as u32;
        *sample = f64::from(if at == 1 { !value } else { value });
    }
    out
}

impl Formula {
    fn bits(&self) -> impl Iterator<Item = u64> {
        self.samples.iter().map(|sample| (sample + 0.0).to_bits())
    }

    pub fn number(value: f64) -> F {
        Rc::new(Self {
            form: Form::Number(value),
            samples: [value; SAMPLES],
            size: 1,
            is_closed: true,
        })
    }

    pub fn argument(at: i64) -> F {
        Rc::new(Self {
            form: Form::Argument(at),
            samples: samples(at),
            size: 1,
            is_closed: true,
        })
    }

    /// `name` stands for the place where the value was found.
    pub fn unknown(name: &str) -> F {
        Rc::new(Self {
            form: Form::Unknown,
            samples: samples(name),
            size: 1,
            is_closed: false,
        })
    }

    /// The number, if it is one.
    pub fn constant(&self) -> Option<f64> {
        match self.form {
            Form::Number(value) => Some(value),
            _ => None,
        }
    }

    /// Whether it says the same in another function.
    pub fn is_closed(&self) -> bool {
        self.is_closed
    }

    fn new(form: Form, parts: &[F], samples: [f64; SAMPLES], reduces: bool) -> Option<F> {
        let size = parts
            .iter()
            .fold(1_u32, |size, part| size.saturating_add(part.size));
        if size > MOST || samples.iter().any(|sample| !sample.is_finite()) {
            return None;
        }
        let is_known = parts.iter().all(|part| part.constant().is_some());
        let is_same = || samples.iter().all(|sample| *sample == samples[0]);
        if is_known || reduces && size >= LEAST_HIDDEN && is_same() {
            return Some(Self::number(samples[0]));
        }
        Some(Rc::new(Self {
            form,
            samples,
            size,
            is_closed: parts.iter().all(|part| part.is_closed),
        }))
    }

    pub fn bin(op: Op, a: &F, b: &F) -> Option<F> {
        if !matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Mod | Op::FloorDiv) {
            return None;
        }
        let mut samples = [0.0; SAMPLES];
        for (at, sample) in samples.iter_mut().enumerate() {
            *sample = arith(op, a.samples[at], b.samples[at]);
        }
        let parts = [Rc::clone(a), Rc::clone(b)];
        let form = Form::Bin(op, Rc::clone(a), Rc::clone(b));
        // Sums are only right but for multiples of 2^32 before that.
        let reduces = op == Op::Mod && b.constant() == Some(4_294_967_296.0);
        Self::new(form, &parts, samples, reduces)
    }

    /// A call of a function of the bit32 library that gives a number.
    pub fn bits32(name: &Name, args: Vec<F>) -> Option<F> {
        let mut samples = [0.0; SAMPLES];
        let mut values = Vec::with_capacity(args.len());
        for (at, sample) in samples.iter_mut().enumerate() {
            values.clear();
            values.extend(args.iter().map(|arg| Val::Num(arg.samples[at])));
            let found = builtins::call(name, &values).ok()?;
            *sample = found.items.first()?.num()?;
        }
        let form = Form::Bits(Rc::clone(name), args.clone());
        Self::new(form, &args, samples, true)
    }

    /// `x` as an unsigned 32-bit integer.
    pub fn unsigned(value: &F) -> Option<F> {
        let mask = Self::number(f64::from(u32::MAX));
        Self::bits32(&"bit32.band".into(), vec![Rc::clone(value), mask])
    }

    /// What it gives with these arguments.
    pub fn with(formula: &F, args: &[Option<F>]) -> Option<F> {
        Self::replaced(formula, args, &mut Map::default())
    }

    fn replaced(
        formula: &F,
        args: &[Option<F>],
        known: &mut Map<*const Self, Option<F>>,
    ) -> Option<F> {
        if let Some(found) = known.get(&Rc::as_ptr(formula)) {
            return found.clone();
        }
        let found = match &formula.form {
            Form::Number(_) => Some(Rc::clone(formula)),
            Form::Argument(at) => {
                let at = usize::try_from(at - 1).ok();
                at.and_then(|at| args.get(at)?.clone())
            }
            Form::Unknown => None,
            Form::Bin(op, a, b) => {
                let a = Self::replaced(a, args, known);
                let b = Self::replaced(b, args, known);
                a.zip(b).and_then(|(a, b)| Self::bin(*op, &a, &b))
            }
            Form::Bits(name, parts) => {
                let parts: Option<Vec<_>> = parts
                    .iter()
                    .map(|part| Self::replaced(part, args, known))
                    .collect();
                parts.and_then(|parts| Self::bits32(name, parts))
            }
        };
        known.insert(Rc::as_ptr(formula), found.clone());
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bits(name: &str, args: &[&F]) -> F {
        let args = args.iter().map(|arg| Rc::clone(arg)).collect();
        Formula::bits32(&format!("bit32.{name}").into(), args).expect("a number")
    }

    fn bin(op: Op, a: &F, b: &F) -> F {
        Formula::bin(op, a, b).expect("a number")
    }

    /// `x * factor` as Luraph multiplies 32-bit integers.
    fn product(x: &F, factor: u32) -> F {
        let number = |value: u32| Formula::number(value.into());
        let (low, high) = (number(factor & 0xffff), number(factor >> 16));
        let (half, all) = (number(0xffff), number(u32::MAX));
        let x = bits("band", &[x, &all]);
        let x_low = bits("band", &[&x, &half]);
        let x_high = bits("rshift", &[&x, &number(16)]);
        let upper = bin(
            Op::Add,
            &bin(Op::Mul, &low, &x_high),
            &bin(Op::Mul, &high, &x_low),
        );
        let upper = bits("lshift", &[&bits("band", &[&upper, &half]), &number(16)]);
        bits(
            "band",
            &[&bin(Op::Add, &bin(Op::Mul, &low, &x_low), &upper), &all],
        )
    }

    #[test]
    fn finds_constants_that_do_not_depend_on_their_input() {
        let x = Formula::unknown("x");
        let factor = 0xd5db_4d7b;
        let sum = bin(
            Op::Add,
            &product(&x, factor),
            &product(&bits("bnot", &[&x]), factor),
        );
        assert_eq!(sum.constant(), None);
        let sum = bin(Op::Mod, &sum, &Formula::number(4_294_967_296.0));
        assert_eq!(sum.constant(), Some(f64::from(factor.wrapping_neg())));
        // A bit of an unknown number is no constant.
        for bit in 0..32 {
            let bit = Formula::number(f64::from(1_u32 << bit));
            assert_eq!(bits("band", &[&product(&x, 3), &bit]).constant(), None);
        }
    }

    #[test]
    fn takes_arguments() {
        let key = Formula::number(36_528_422.0);
        let formula = bits("bxor", &[&Formula::argument(2), &key]);
        assert!(formula.is_closed());
        let with = |args: &[Option<F>]| Formula::with(&formula, args);
        let found = with(&[None, Some(Formula::number(257_233_667.0))]).expect("a number");
        assert_eq!(found.constant(), Some(f64::from(257_233_667 ^ 36_528_422)));
        assert_eq!(with(&[Some(Formula::number(1.0))]), None);
        let other = with(&[None, Some(Formula::argument(1))]).expect("a formula");
        assert_eq!(other.constant(), None);
        assert_ne!(other, formula);
    }
}
