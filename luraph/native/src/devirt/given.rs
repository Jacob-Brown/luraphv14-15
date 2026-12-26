//! What functions do with the arguments that they get: whether one may change
//! a table that it is given, or hand it on.
//!
//! v15.2 has functions that look for replaced library functions in all of the
//! registers of their caller. The caller's own registers are what the walk
//! knows most about, so it matters that such a function leaves them alone.
//! `shared` keeps what is found out here for the next lift.

use super::facts::{Fact, Facts, Var, eval};
use super::lifter::Lifter;
use super::shared::{Claim, Function};
use super::value::*;
use crate::lower::Op;
use std::collections::BTreeSet;
use std::rc::Rc;

/// The arguments that something may come from, by position. 0 is any.
type Origins = BTreeSet<i64>;

fn mark(var: &Var) -> Var {
    Var::Given(Rc::new(var.clone()))
}

fn collect(expr: &Expr, facts: &Facts, found: &mut Origins) {
    let var = match expr {
        Expr::Vararg(at) => {
            let number = facts.get(&Var::Vararg(*at)).and_then(Fact::num);
            found.extend(number.is_none().then_some(*at));
            return;
        }
        Expr::Reg(reg) => Var::Reg(reg.n),
        Expr::TempVal(name, _) => Var::Temp(Rc::clone(name)),
        Expr::Pseudo(name, depth) => Var::Pseudo(Rc::clone(name), *depth),
        Expr::Index(object, _) => return collect(object, facts, found),
        Expr::Bin(Op::And | Op::Or, a, b) => {
            collect(a, facts, found);
            return collect(b, facts, found);
        }
        Expr::List(list) => {
            for item in list.items.borrow().iter().filter_map(Val::sym) {
                collect(item, facts, found);
            }
            return collect_tail(list.tail.as_ref(), facts, found);
        }
        Expr::NewTable(fields) => {
            for (key, value) in fields {
                for part in key.iter().chain([value]) {
                    collect(part, facts, found);
                }
            }
            return;
        }
        Expr::GenIter(Some(args)) => return collect_all(args, facts, found),
        _ => return,
    };
    if let Some(Fact::Origins(from)) = facts.get(&mark(&var)) {
        found.extend(from.iter());
    }
}

fn collect_tail(tail: Option<&Tail>, facts: &Facts, found: &mut Origins) {
    match tail {
        Some(Tail::Vararg(_)) => {
            found.insert(0);
        }
        Some(Tail::Temp(name, _)) => {
            if let Some(Fact::Origins(from)) = facts.get(&mark(&Var::Temp(Rc::clone(name)))) {
                found.extend(from.iter());
            }
        }
        None => {}
    }
}

fn collect_all(args: &Args, facts: &Facts, found: &mut Origins) {
    for arg in &args.items {
        collect(arg, facts, found);
    }
    collect_tail(args.tail.as_ref(), facts, found);
}

fn origins(expr: &Expr, facts: &Facts) -> Origins {
    let mut found = Origins::new();
    collect(expr, facts, &mut found);
    found
}

fn set(var: &Var, from: Origins, facts: &mut Facts) {
    let mark = mark(var);
    match from.is_empty() {
        true => facts.remove(&mark),
        false => facts.insert(mark, Fact::Origins(from.into_iter().collect())),
    };
}

/// These may be changed from now on, here or elsewhere.
fn spoil(from: Origins, lf: &mut Lifter<'_, '_>) {
    if let Some(notes) = &mut lf.notes {
        notes.effects.spoils.extend(from);
    }
}

pub fn assign(var: &Var, value: &Expr, facts: &mut Facts, lf: &mut Lifter<'_, '_>) {
    let from = origins(value, facts);
    if lf.sharing.contains_key(var) {
        spoil(from.clone(), lf);
    }
    set(var, from, facts);
}

/// A variable or a table of the script's gets a value, or a closure does.
pub fn keep(value: &Expr, facts: &Facts, lf: &mut Lifter<'_, '_>) {
    if lf.notes.is_some() {
        spoil(origins(value, facts), lf);
    }
}

pub fn keep_all(values: &Args, facts: &Facts, lf: &mut Lifter<'_, '_>) {
    if lf.notes.is_some() {
        let mut found = Origins::new();
        collect_all(values, facts, &mut found);
        spoil(found, lf);
    }
}

/// Something is stored in a table.
pub fn store(table: &Expr, facts: &Facts, lf: &mut Lifter<'_, '_>) {
    if !matches!(eval(table, facts), Some(Fact::Table(_))) {
        keep(table, facts, lf);
    }
}

/// Library functions that give nothing of what they get. A metatable is not one
/// of the fields.
fn is_plain(name: &str) -> bool {
    let plain = [
        "getmetatable",
        "type",
        "typeof",
        "tostring",
        "tonumber",
        "rawlen",
        "rawequal",
        "print",
        "warn",
        "table.concat",
        "table.isfrozen",
    ];
    let libraries = ["bit32.", "math.", "buffer.", "utf8.", "os."];
    plain.contains(&name)
        || libraries.iter().any(|library| name.starts_with(library))
        || name.starts_with("string.") && name != "string.gsub"
}

/// Library functions that change no field of a table, and call nothing.
fn only_reads(name: &str, args: &Args, facts: &Facts) -> bool {
    let reads = [
        "next",
        "pairs",
        "ipairs",
        "select",
        "unpack",
        "rawget",
        "setmetatable",
        "debug.info",
        "table.unpack",
        "table.pack",
        "table.find",
        "table.create",
        "table.clone",
    ];
    if name == "pcall" {
        let called = args.items.first().and_then(|first| eval(first, facts));
        let Some(Fact::Global(called)) = called else {
            return false;
        };
        return is_plain(&called) || reads.contains(&&*called);
    }
    is_plain(name) || reads.contains(&name)
}

/// The arguments that a function may change, as far as is known.
fn spoiled(function: &Function) -> Option<&BTreeSet<i64>> {
    let spoils = &function.effects.spoils;
    (!spoils.contains(&0)).then_some(spoils)
}

fn claim(function: &Function, at: i64, lf: &mut Lifter<'_, '_>) {
    if let Some(notes) = &mut lf.notes {
        notes.claims.insert(Claim::Spares(function.id, at));
    }
}

/// Follows what a call gets. `name` is that of a library function.
pub fn call(
    result: &Var,
    func: &Expr,
    name: Option<&str>,
    args: &Args,
    facts: &mut Facts,
    lf: &mut Lifter<'_, '_>,
) {
    let mut from = Origins::new();
    collect_all(args, facts, &mut from);
    let mut given = Origins::new();
    if matches!(func, Expr::Pseudo(..)) {
        // The next turn of a `for ... in`.
        given = origins(func, facts);
    } else if let Some(name) = name.filter(|name| only_reads(name, args, facts)) {
        if !is_plain(name) {
            given = from;
        }
    } else {
        let callee = eval(func, facts).and_then(|fact| fact.function());
        let spoils = callee.as_ref().and_then(|callee| spoiled(callee));
        match (&callee, spoils) {
            (Some(callee), Some(spoils)) => {
                let mut lost = Origins::new();
                collect_tail(args.tail.as_ref(), facts, &mut lost);
                for (at, arg) in (1..).zip(&args.items) {
                    let own = origins(arg, facts);
                    if spoils.contains(&at) {
                        lost.extend(own);
                    } else if !own.is_empty() {
                        claim(callee, at, lf);
                    }
                }
                spoil(lost, lf);
            }
            _ => {
                from.extend(origins(func, facts));
                spoil(from, lf);
            }
        }
    }
    set(result, given, facts);
}

/// Whether a call leaves the registers of the function that makes it alone,
/// although it gets them.
///
/// What a function did in the last lift can come from what that one did not
/// know: if this call may change the registers, then nobody knows what they
/// hold, nor which numbers the function gets. So it is worth a try to rely on
/// it. A lift that is wrong about that says so.
pub fn spares_frame(func: &Expr, args: &Args, facts: &Facts, lf: &mut Lifter<'_, '_>) -> bool {
    let callee = match eval(func, facts) {
        Some(Fact::Global(name)) => return only_reads(&name, args, facts),
        Some(fact) => fact,
        None => return false,
    };
    let Some(id) = callee.id() else {
        return false;
    };
    let function = callee.function();
    let spoils = function.as_ref().and_then(|function| spoiled(function));
    let frames = (1..).zip(&args.items);
    let frames = frames.filter(|(_, arg)| matches!(***arg, Expr::FrameArg));
    let claims: Vec<Claim> = frames.map(|(at, _)| Claim::Spares(id, at)).collect();
    let is_spared = claims.iter().all(|claim| match claim {
        Claim::Spares(_, at) if spoils.is_some_and(|spoils| !spoils.contains(at)) => true,
        claim => !lf.refuted.contains(claim),
    });
    if let Some(notes) = lf.notes.as_mut().filter(|_| is_spared) {
        notes.claims.extend(claims);
    }
    is_spared
}

/// The walk lost track: everything may have changed.
pub fn lose_track(lf: &mut Lifter<'_, '_>) {
    spoil([0].into(), lf);
}
