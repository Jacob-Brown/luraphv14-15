//! The code of the function being lifted: one tree of statements, branches and
//! outcomes for every instruction at every state the walk reaches.

use super::ast::Decl;
use super::facts::{CARRIED, CARRIED_END};
use super::value::*;
use crate::lower::{Name, Op, UnOp};
use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

/// A call that got the caller's register file, as `facts::frame_call` ran it.
#[derive(Clone, Debug, Default)]
pub enum FrameCall {
    #[default]
    Unknown,
    /// Its effect on the registers is not known.
    Fails,
    /// It leaves them alone.
    Spares,
    Writes(BTreeMap<i64, Val>),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Assign {
        target: E,
        value: E,
        /// Only moves the state machine: not part of the script.
        jump: bool,
    },
    /// Keeps all results of a call in a temp.
    Call {
        temp: Name,
        func: E,
        args: Args,
        frame: FrameCall,
    },
    /// `table[start], table[start + 1], ... = values`
    SetList { table: E, start: i64, values: Args },
    /// The end of a captured register's scope.
    Close(i64),
}

impl Stmt {
    pub fn assign(target: E, value: E) -> Self {
        Self::Assign {
            target,
            value,
            jump: false,
        }
    }

    /// Whether it uses the variables of a for loop where there is none.
    fn needs_loop(&self) -> bool {
        let is_unset = |expr: &E| matches!(**expr, Expr::Pseudo(_, 0));
        match self {
            Self::Call { func, .. } => is_unset(func),
            Self::Assign { value, .. } => match &**value {
                Expr::Bin(_, a, b) => is_unset(a) || is_unset(b),
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether it starts a for loop without a place for that on the stack.
    fn starts_loop(&self) -> bool {
        match self {
            Self::Assign { target, value, .. } => {
                let is_nil = matches!(**value, Expr::Const(Val::Nil) | Expr::Pseudo(..));
                matches!(**target, Expr::Pseudo(_, 0)) && !is_nil && !self.needs_loop()
            }
            _ => false,
        }
    }
}

/// Whether register `n` is marked written in a junk-analysis bitset.
pub fn is_written(written: &[u64; 4], n: i64) -> bool {
    (0..256).contains(&n) && written[(n as usize) / 64] >> ((n as usize) % 64) & 1 == 1
}

/// Mark register `n` written in a junk-analysis bitset.
pub fn mark_written(written: &mut [u64; 4], n: i64) {
    if (0..256).contains(&n) {
        written[(n as usize) / 64] |= 1 << ((n as usize) % 64);
    }
}

/// Whether `e` is exactly a read of an ordinary register (not a carried
/// one) that no path wrote.
fn unwritten_reg(e: &E, written: &[u64; 4]) -> bool {
    matches!(&**e, Expr::Reg(reg) if (0..256).contains(&reg.n) && !is_written(written, reg.n))
}

/// Registers a call with the caller's frame leaves written.
fn apply_frame(frame: &FrameCall, written: &mut [u64; 4]) {
    match frame {
        FrameCall::Writes(writes) => {
            for reg in writes.keys() {
                mark_written(written, *reg);
            }
        }
        // Its effect on the registers is not known: afterwards any of them
        // may have been written.
        FrameCall::Fails => *written = [!0; 4],
        FrameCall::Unknown | FrameCall::Spares => {}
    }
}

/// Whether evaluating `e` must crash because it reads a register that was
/// never written where Lua raises on nil: indexing it, arithmetic,
/// comparison, concatenation, negation or length. Ported from the second
/// deobfuscator's junk analysis (`lph/junk.py::crash`).
pub fn crashes_on(e: &E, written: &[u64; 4]) -> bool {
    match &**e {
        Expr::Reg(reg) => {
            !(0..256).contains(&reg.n) && !(CARRIED..CARRIED_END).contains(&reg.n)
        }
        Expr::Index(base, _) => {
            unwritten_reg(base, written) || e.parts().iter().any(|p| crashes_on(p, written))
        }
        Expr::Bin(op, a, b) => {
            const MATH: [Op; 12] = [
                Op::Add,
                Op::Sub,
                Op::Mul,
                Op::Div,
                Op::FloorDiv,
                Op::Mod,
                Op::Pow,
                Op::Concat,
                Op::Lt,
                Op::Le,
                Op::Gt,
                Op::Ge,
            ];
            (MATH.contains(op) && (unwritten_reg(a, written) || unwritten_reg(b, written)))
                || crashes_on(a, written)
                || crashes_on(b, written)
        }
        Expr::Un(op, a) => {
            (matches!(op, UnOp::Minus | UnOp::Len) && unwritten_reg(a, written))
                || crashes_on(a, written)
        }
        _ => e.parts().iter().any(|p| crashes_on(p, written)),
    }
}

impl Stmt {
    /// Whether this statement reads a never-written register where nil
    /// crashes, updating `written` with the register it assigns, if any.
    /// The value is evaluated before the assignment lands.
    pub fn crash_read(&self, written: &mut [u64; 4]) -> bool {
        match self {
            Self::Assign { target, value, .. } => {
                let bad = crashes_on(value, written) || crashes_on(target, written);
                if let Expr::Reg(reg) = &**target {
                    mark_written(written, reg.n);
                }
                bad
            }
            Self::Call { func, args, frame, .. } => {
                let bad = crashes_on(func, written)
                    || args.items.iter().any(|a| crashes_on(a, written));
                apply_frame(frame, written);
                bad
            }
            Self::SetList { table, values, .. } => {
                crashes_on(table, written)
                    || values.items.iter().any(|a| crashes_on(a, written))
            }
            Self::Close(_) => false,
        }
    }

    /// The registers this statement writes, marked in `written`.
    pub fn note_write(&self, written: &mut [u64; 4]) {
        match self {
            Self::Assign { target, .. } => {
                if let Expr::Reg(reg) = &**target {
                    mark_written(written, reg.n);
                }
            }
            Self::Call { frame, .. } => apply_frame(frame, written),
            _ => {}
        }
    }
}

/// An instruction boundary.
#[derive(Clone, Debug)]
pub struct State {
    /// Which dispatch loop runs, and the instruction.
    pub mode: Val,
    pub pc: Val,
    /// The stack of enclosing for loops.
    pub loops: Val,
    /// Known values of registers that decide where code goes.
    pub jumps: Vec<(i64, Val)>,
    /// Packed lists in registers, as long as nothing read them.
    pub packs: Vec<(i64, Rc<List>)>,
    /// Locals of the interpreter that last longer than an instruction.
    pub carried: Vec<(Decl, Val)>,
    /// How many times the instruction has decoded itself just before.
    pub turn: u32,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CarriedKey {
    Regs,
    Env,
    Table(Option<i64>),
    Text(Name),
    Value(Option<Key>),
}

/// States with equal keys are the same.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct StateKey {
    pub mode: Option<Key>,
    pub pc: Option<Key>,
    pub depth: i64,
    pub jumps: Vec<(i64, Option<Key>)>,
    pub packs: Vec<(i64, Name)>,
    pub carried: Vec<(Decl, CarriedKey)>,
    pub turn: u32,
}

/// Like `Key::of`, with expressions by identity.
pub fn identity(value: &Val) -> Option<Key> {
    match value {
        Val::Expr(expr) => Some(Key::Ref(Rc::as_ptr(expr) as usize)),
        value => Key::of(value).ok().flatten(),
    }
}

impl CarriedKey {
    fn of(value: &Val) -> Self {
        match value {
            Val::Regs => Self::Regs,
            Val::Env => Self::Env,
            Val::Table(table) => Self::Table(table.tid),
            Val::Builtin(name) => Self::Text(Rc::clone(name)),
            Val::Expr(expr) => Self::Text(expr_text(expr).into()),
            value => Self::Value(identity(value)),
        }
    }
}

/// A dispatch loop and an instruction.
pub type Place = (Option<Key>, Option<Key>);

impl State {
    pub fn place(&self) -> Place {
        (identity(&self.mode), identity(&self.pc))
    }

    /// The place, for messages.
    pub fn place_name(&self) -> String {
        format!("{}:{}", val_text(&self.mode), val_text(&self.pc))
    }

    /// `link` is the field of an entry of the loop stack with the next one.
    pub fn key(&self, link: Option<&Key>) -> StateKey {
        let mut depth = 0;
        let mut loops = self.loops.clone();
        while let Val::Table(entry) = &loops {
            if let Some(own) = entry.depth() {
                depth = own;
                break;
            }
            depth += 1;
            loops = link.map_or(Val::Nil, |link| entry.get(link));
        }
        StateKey {
            mode: identity(&self.mode),
            pc: identity(&self.pc),
            depth,
            jumps: self
                .jumps
                .iter()
                .map(|(reg, value)| (*reg, identity(value)))
                .collect(),
            packs: self
                .packs
                .iter()
                .map(|(reg, list)| (*reg, list_shape(list)))
                .collect(),
            carried: self
                .carried
                .iter()
                .map(|(decl, value)| (*decl, CarriedKey::of(value)))
                .collect(),
            turn: self.turn,
        }
    }
}

#[derive(Debug, Default)]
pub enum Outcome {
    #[default]
    None,
    Next(Rc<State>),
    Return(Args),
    Crash,
}

#[derive(Debug, Default)]
pub struct Node {
    pub stmts: Vec<Stmt>,
    pub condition: Option<E>,
    pub then: Option<Box<Self>>,
    pub other: Option<Box<Self>>,
    pub outcome: Outcome,
    /// The only side of the branch that is ever taken; `Some(None)` if both
    /// are, `None` if the branch was never reached.
    pub decided: Option<Option<bool>>,
    /// The side that every run takes, although the walk follows both: the test
    /// is part of the script.
    pub sure: Option<bool>,
    pub error: Option<String>,
    /// The number of the instruction it leads to.
    pub next: Option<usize>,
    /// The statement that the function never gets past.
    pub ends: Option<(usize, End)>,
    /// The instruction decrypted code.
    pub decrypts: bool,
}

/// Why nothing after a statement runs.
#[derive(Debug)]
pub enum End {
    /// It always raises this error.
    Error(String),
    /// It calls a function that never returns.
    Call,
}

impl Node {
    pub fn leaf(&mut self, path: &[bool]) -> &mut Self {
        let mut node = self;
        for &side in path {
            let child = if side {
                &mut node.then
            } else {
                &mut node.other
            };
            node = child.as_mut().expect("a path of this tree");
        }
        node
    }

    /// Whether something in it starts a for loop that is not on the stack.
    pub fn starts_loop(&self) -> bool {
        let mut children = self.then.iter().chain(&self.other);
        self.stmts.iter().any(Stmt::starts_loop) || children.any(|child| child.starts_loop())
    }

    /// Whether every way through it uses a for loop that never started, or
    /// leads to a state that does.
    pub fn is_wrong(&self, wrong: &HashSet<usize>) -> bool {
        let is_wrong = |child: &Option<Box<Self>>| {
            let child = child.as_deref();
            child.is_some_and(|child| child.is_wrong(wrong))
        };
        self.error.as_deref() == Some(NO_LOOP)
            || self.stmts.iter().any(Stmt::needs_loop)
            || self.next.is_some_and(|next| wrong.contains(&next))
            || is_wrong(&self.then) && is_wrong(&self.other)
    }

    /// Registers written along every path of this tree, reported at each
    /// node that leads on to instruction `next` (the caller unions them
    /// into that instruction's entry set).
    pub fn junk_writes(&self, written: &mut [u64; 4], into: &mut dyn FnMut(usize, [u64; 4])) {
        for stmt in &self.stmts {
            stmt.note_write(written);
        }
        if let Some(next) = self.next {
            into(next, *written);
        }
        if let Some(child) = &self.then {
            let mut w = *written;
            child.junk_writes(&mut w, into);
        }
        if let Some(child) = &self.other {
            let mut w = *written;
            child.junk_writes(&mut w, into);
        }
    }

    /// Whether every way through this node crashes on a register no path
    /// wrote, dies where the walk could not follow, or leads to a junk
    /// instruction: the wrong side of an always-true check decrypts into
    /// exactly such code. `junk` holds junk instruction (state) indices.
    pub fn is_junk(&self, junk: &HashSet<usize>, written: &[u64; 4]) -> bool {
        if self.error.is_some() || matches!(self.ends, Some((_, End::Error(_)))) {
            return true;
        }
        let mut w = *written;
        for stmt in &self.stmts {
            if stmt.crash_read(&mut w) {
                return true;
            }
        }
        if self.condition.as_ref().is_some_and(|c| crashes_on(c, &w)) {
            return true;
        }
        let outcome_junk = match &self.outcome {
            Outcome::Crash => true,
            Outcome::Return(args) => args.items.iter().any(|a| crashes_on(a, &w)),
            Outcome::Next(_) => self.next.is_some_and(|next| junk.contains(&next)),
            Outcome::None => self.next.is_some_and(|next| junk.contains(&next)),
        };
        if self.condition.is_none() {
            return outcome_junk
                || (self.next.is_none() && matches!(self.outcome, Outcome::None));
        }
        let side = |child: &Option<Box<Self>>| match child {
            Some(child) => child.is_junk(junk, &w),
            None => outcome_junk,
        };
        side(&self.then) && side(&self.other)
    }

    /// Whether the walk can't tell where some way through it goes.
    pub fn has_error(&self) -> bool {
        let mut children = self.then.iter().chain(&self.other);
        self.error.is_some() || children.any(|child| child.has_error())
    }

    /// Each test of the tree, by the path to it, with the only side that is not
    /// wrong if there is one.
    pub fn open_sides(
        &self,
        wrong: &HashSet<usize>,
        path: &mut Vec<bool>,
        action: &mut impl FnMut(&[bool], Option<bool>),
    ) {
        let (Some(then), Some(other)) = (&self.then, &self.other) else {
            return;
        };
        let side = match (then.is_wrong(wrong), other.is_wrong(wrong)) {
            (false, true) => Some(true),
            (true, false) => Some(false),
            _ => None,
        };
        action(path, side);
        for (side, child) in [(true, then), (false, other)] {
            path.push(side);
            child.open_sides(wrong, path, action);
            path.pop();
        }
    }

    /// Every node of the tree.
    pub fn visit(&mut self, action: &mut impl FnMut(&mut Self)) {
        action(self);
        for child in [&mut self.then, &mut self.other].into_iter().flatten() {
            child.visit(action);
        }
    }
}

/// The path of one run through an instruction: the side taken at each branch,
/// with the branch's condition and place in the code, then the code.
#[derive(Debug)]
pub struct Path {
    pub branches: Vec<Branch>,
    pub out: Vec<Stmt>,
    pub outcome: Outcome,
}

#[derive(Clone, Debug)]
pub struct Branch {
    pub at: usize,
    pub condition: E,
    pub taken: bool,
}

/// Joins the paths of an instruction, which share their first `depth`
/// branches; statements before `start` are in the tree already.
pub fn build_tree(mut paths: Vec<Path>, depth: usize, start: usize) -> Node {
    let first = &mut paths[0];
    let Some(branch) = first.branches.get(depth).cloned() else {
        let first = paths.swap_remove(0);
        return Node {
            stmts: first.out.into_iter().skip(start).collect(),
            outcome: first.outcome,
            ..Node::default()
        };
    };
    let stmts = first.out[start.min(branch.at)..branch.at].to_vec();
    let (then, other): (Vec<_>, Vec<_>) = paths
        .into_iter()
        .partition(|path| path.branches.get(depth).is_some_and(|branch| branch.taken));
    let side = |paths: Vec<Path>| {
        (!paths.is_empty()).then(|| Box::new(build_tree(paths, depth + 1, branch.at)))
    };
    Node {
        stmts,
        condition: Some(branch.condition),
        then: side(then),
        other: side(other),
        ..Node::default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::Op;

    fn leaf(stmts: Vec<Stmt>, next: Option<usize>) -> Option<Box<Node>> {
        Some(Box::new(Node {
            stmts,
            next,
            ..Node::default()
        }))
    }

    fn variable(depth: i64) -> E {
        Rc::new(Expr::Pseudo("z".into(), depth))
    }

    fn turn(depth: i64) -> Stmt {
        let sum = Expr::Bin(Op::Add, variable(depth), constant(Val::Num(1.0)));
        Stmt::assign(variable(depth), Rc::new(sum))
    }

    #[test]
    fn finds_the_side_that_uses_no_missing_loop() {
        let sides = |node: &Node, wrong: &HashSet<usize>| {
            let mut found = Vec::new();
            node.open_sides(wrong, &mut Vec::new(), &mut |path, side| {
                found.push((path.to_vec(), side));
            });
            found
        };
        // One side goes on with a loop that never started, the other with one
        // that did.
        let test = Node {
            then: leaf(vec![turn(0)], Some(1)),
            other: leaf(vec![turn(1)], Some(2)),
            ..Node::default()
        };
        assert_eq!(sides(&test, &HashSet::new()), [(vec![], Some(false))]);
        assert!(!test.is_wrong(&HashSet::new()));
        // Where the other side leads to is wrong as well.
        assert!(test.is_wrong(&HashSet::from([2])));
        assert_eq!(sides(&test, &HashSet::from([2])), [(vec![], None)]);
        // A test behind another one.
        let outer = Node {
            then: Some(Box::new(test)),
            other: leaf(Vec::new(), Some(3)),
            ..Node::default()
        };
        assert_eq!(
            sides(&outer, &HashSet::new()),
            [(vec![], None), (vec![true], Some(false))]
        );
    }

    #[test]
    fn knows_loops_that_start_without_the_stack() {
        let start = Stmt::assign(variable(0), constant(Val::Num(1.0)));
        assert!(start.starts_loop() && !start.needs_loop());
        let clear = Stmt::assign(variable(0), constant(Val::Nil));
        assert!(!clear.starts_loop() && !clear.needs_loop());
        assert!(!turn(0).starts_loop() && turn(0).needs_loop());
        assert!(!turn(1).starts_loop() && !turn(1).needs_loop());
    }
}
