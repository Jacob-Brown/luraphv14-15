//! Functions that stay plain Luau (LPH_NO_VIRTUALIZE): the VM object has a
//! factory for each, that gets the boxes of its upvalues and returns it.

use super::ast::{self, Any, Decl, Expr, Function, Kind, Loc, Local, Node, Stat, StatKind};
use super::lifter::Lifter;
use super::model::address;
use super::shared::{Effects, Held, Use, is_key};
use super::value::*;
use crate::lower::Up;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

/// `function(J, ...) return function(...) ... return function ... end end`:
/// the function in the middle, which is the factory, by where it is.
pub fn factories(
    functions: impl Iterator<Item = &'static Function>,
) -> impl Iterator<Item = ((u32, u32), Factory)> {
    functions.filter_map(|outer| {
        let [stat] = &outer.body[..] else {
            return None;
        };
        let node = returned(stat)?;
        returned(node.body.last()?)?;
        let name = &outer.args.first()?.name;
        let object = outer.args.iter().rev().find(|arg| arg.name == *name)?.decl;
        Some(((node.at.line, node.at.col), Factory { node, object }))
    })
}

/// A factory, and its variable for the VM object.
#[derive(Clone, Copy, Debug)]
pub struct Factory {
    pub node: &'static Function,
    pub object: Decl,
}

fn returned(stat: &'static Stat) -> Option<&'static Function> {
    match &stat.kind {
        StatKind::Return(values) if values.len() == 1 => values[0].function(),
        _ => None,
    }
}

/// `function(J, to, offset, ...) local L = pack(...); move(L, 1, L.n, offset + 1, to) end`
fn is_list_setter(node: &Function, object: &Table) -> bool {
    let [
        Stat {
            kind: StatKind::Local(lists, packed),
            ..
        },
        Stat {
            kind: StatKind::Expr(moved),
            ..
        },
    ] = &node.body[..]
    else {
        return false;
    };
    let calls = |call: Node, name: &str| match &call.kind {
        Kind::Call { func, args, .. } => {
            let Kind::Index(_, key) = func.kind else {
                return None;
            };
            let Kind::Num(key) = key.kind else {
                return None;
            };
            let is_it = matches!(object.int(key as i64), Val::Builtin(found) if *found == *name);
            is_it.then_some(args)
        }
        _ => None,
    };
    node.vararg
        && node.args.len() == 3
        && lists.len() == 1
        && packed.len() == 1
        && calls(packed[0].get().unwrap(), "table.pack").is_some()
        && calls(moved, "table.move").is_some_and(|args| {
            args.len() == 5
                && args[0]
                    .local()
                    .is_some_and(|local| local.decl == lists[0].decl)
                && args[4]
                    .local()
                    .is_some_and(|local| local.decl == node.args[1].decl)
        })
}

/// `function(J, list) return unpack(list, 1, list.n) end`
fn is_list_opener(node: &Function, object: &Table) -> bool {
    let ([_, list], [stat]) = (&node.args[..], &node.body[..]) else {
        return false;
    };
    let is_list = |node: Node| node.local().is_some_and(|local| local.decl == list.decl);
    let StatKind::Return(values) = &stat.kind else {
        return false;
    };
    let [
        Expr {
            kind: Kind::Call { func, args, .. },
            ..
        },
    ] = values[..]
    else {
        return false;
    };
    let is_unpack = match func.kind {
        Kind::Index(
            _,
            Expr {
                kind: Kind::Num(key),
                ..
            },
        ) => matches!(
            object.int(*key as i64),
            Val::Builtin(name) if matches!(&*name, "table.unpack" | "unpack")
        ),
        _ => false,
    };
    is_unpack
        && matches!(args[..], [from, first, count]
            if is_list(from)
                && matches!(first.kind, Kind::Num(1.0))
                && matches!(&count.kind, Kind::Field(of, name) if is_list(of) && **name == *b"n"))
}

/// A variable of the functions around a plain one, or what constant indexes
/// lead to from it, `J[4][5]`.
type Path = (Decl, Vec<i64>);

fn path(function: &'static Function, node: Node) -> Option<Path> {
    match node.kind {
        Kind::Local(local) => (!function.declares(local.decl)).then(|| (local.decl, Vec::new())),
        Kind::Index(
            object,
            Expr {
                kind: Kind::Num(key),
                ..
            },
        ) => {
            let (decl, mut keys) = path(function, object)?;
            keys.push(whole(*key)?);
            Some((decl, keys))
        }
        _ => None,
    }
}

/// The box that `box[5][box[4]]` reads or writes.
fn box_of((of, table): &Path, (by, index): &Path) -> Option<Path> {
    let ((_, table), (_, index)) = (table.split_last()?, index.split_last()?);
    (of == by && table == index).then(|| (*of, table.to_vec()))
}

/// The value at a path that only leads through tables of the VM.
fn value_at(env: &Scope, (decl, keys): &Path) -> Option<Val> {
    keys.iter()
        .try_fold(env.get(*decl)?, |value, key| match value {
            Val::Table(table) => Some(table.int(*key)),
            _ => None,
        })
}

/// What a function does with a variable around it, where it names that.
enum Usage {
    Assigns,
    /// Calls the function in it, with these constants of Luraph's.
    Calls(BTreeMap<i64, Held>),
    Reads,
}

/// The variables that a function assigns or calls, by where it names them.
#[derive(Default)]
struct Usages {
    assigned: HashSet<usize>,
    called: HashMap<usize, BTreeMap<i64, Held>>,
}

impl Usages {
    /// Notes those that a node names itself. Its parts are visited later.
    fn note(&mut self, node: Any) {
        match node {
            Any::Stat(stat) => match &stat.kind {
                StatKind::Assign(targets, _) => {
                    let targets = ast::read(targets);
                    self.assigned.extend(targets.into_iter().map(address));
                }
                StatKind::Compound(_, target, _) => {
                    self.assigned.insert(address(*target));
                }
                // `function name() ... end`
                StatKind::Other(kind, nodes) if kind == "AstStatFunction" => {
                    self.assigned.extend(nodes.first().copied().map(address));
                }
                _ => {}
            },
            Any::Expr(Expr {
                kind: Kind::Call { func, args, .. },
                ..
            }) => {
                let known = (1..).zip(args).filter_map(|(at, arg)| match arg.kind {
                    Kind::Num(value) if is_key(value) => Some((at, Held::number(value))),
                    _ => None,
                });
                self.called.insert(address(*func), known.collect());
            }
            Any::Expr(_) => {}
        }
    }

    fn of(&mut self, node: Node) -> Usage {
        let place = address(node);
        match self.called.remove(&place) {
            _ if self.assigned.contains(&place) => Usage::Assigns,
            Some(known) => Usage::Calls(known),
            None => Usage::Reads,
        }
    }
}

/// The parts of a function's text that are not the script's own.
struct Parts {
    parts: Vec<(Loc, Part, Val, Usage)>,
    /// Parts between two places, that have the arguments of a call in them.
    around: Vec<(Loc, Loc, String)>,
    /// Its own variables, by where they are.
    locals: Vec<(Loc, String)>,
}

impl Lifter<'_, '_> {
    /// The plain function that a factory makes from its arguments.
    pub fn plain_from(&mut self, factory: &Func, args: Multi) -> Run<Option<Rc<Closure>>> {
        let made = match self.call_lua(factory, args) {
            Err(Stop::Unsupported(_)) => return Ok(None),
            made => made?,
        };
        Ok(match &made.items[..] {
            [Val::Func(function)] => self
                .parts(function)
                .and_then(|parts| self.source_closure(function.node, parts)),
            _ => None,
        })
    }

    /// A plain function that uses registers of this one, directly or in a
    /// captured table with a constant index.
    pub fn plain_closure(&mut self, function: &Func) -> Option<Rc<Closure>> {
        let found = self.parts(function)?;
        if found.parts.is_empty() && found.around.is_empty() {
            return None;
        }
        self.source_closure(function.node, found)
    }

    fn source_closure(&mut self, node: &'static Function, found: Parts) -> Option<Rc<Closure>> {
        let source = &self.model.source;
        let start = source.text.offset(node.at.line, node.at.col)?;
        let place = |line, col| source.text.offset(line, col)?.checked_sub(start);
        let mut parts = Vec::new();
        let mut upvalues: Vec<Val> = Vec::new();
        let mut captured = Vec::new();
        let mut effects = Effects::plain();
        for (at, part, value, usage) in found.parts {
            if let Part::Reg(reg) = part {
                captured.push(reg);
            }
            if let Part::Reg(_) | Part::Up(_) = part {
                upvalues.push(value);
                let up = Up(upvalues.len() as i64, None);
                match usage {
                    Usage::Assigns => effects.write(up, None),
                    Usage::Calls(known) => effects.apply(up, &Use::Called(known)),
                    Usage::Reads => effects.apply(up, &Use::Given),
                }
            }
            let (from, to) = (place(at.line, at.col)?, place(at.end_line, at.end_col)?);
            parts.push((from, to, part));
        }
        for (from, to, text) in found.around {
            let (from, to) = (place(from.line, from.col)?, place(to.end_line, to.end_col)?);
            parts.push((from, to, Part::Text(text)));
        }
        for (at, name) in found.locals {
            let (from, to) = (place(at.line, at.col)?, place(at.end_line, at.end_col)?);
            // The list that a call of the VM's own fills has its name already.
            if !parts
                .iter()
                .any(|(start, end, _)| *start < to && from < *end)
            {
                parts.push((from, to, Part::Text(name)));
            }
        }
        let text = source.text.text(node.at, usize::MAX)?;
        self.captured.extend(captured);
        let source = Rc::new(Source { text, parts });
        let closure = Closure::new(Proto::Source(source), upvalues, None, None);
        closure.effects.replace(Some(Rc::new(effects)));
        self.add_child(&closure);
        Some(closure)
    }

    /// What stands for a value of the function that made this one.
    fn part(value: &Val, is_field: bool) -> Option<Part> {
        match value {
            Val::Expr(expr) => match &**expr {
                super::value::Expr::Reg(reg) => Some(Part::Reg(reg.n)),
                super::value::Expr::Upval(up) => Some(Part::Up(*up)),
                super::value::Expr::Global(name) => Some(Part::Global(Rc::clone(name))),
                _ => None,
            },
            // An upvalue that holds the value itself, as a variable does that
            // nothing assigns again.
            Val::Boxed(index) => Some(Part::Up(Up(*index, None))),
            Val::Builtin(name) if is_field => Some(Part::Global(Rc::clone(name))),
            _ => None,
        }
    }

    /// The variable in a box, `U[4][U[6]]`.
    fn boxed(value: &Val) -> Option<Part> {
        match value {
            Val::RegBox(reg) => Some(Part::Reg(*reg)),
            Val::Boxed(index) => Some(Part::Up(Up(*index, None))),
            Val::Expr(expr) => match &**expr {
                super::value::Expr::Reg(reg) => Some(Part::Reg(reg.n)),
                super::value::Expr::Upval(up) => Some(Part::Up(*up)),
                _ => None,
            },
            Val::Table(_) => match register_box(value)?.as_slice() {
                [reg] => Some(Part::Reg(*reg)),
                _ => None,
            },
            _ => None,
        }
    }

    fn parts(&self, function: &Func) -> Option<Parts> {
        let node = function.node;
        let path = |node: Node| path(function.node, node);
        let (locals, names) = local_names(node);
        let mut found = Parts {
            parts: Vec::new(),
            around: Vec::new(),
            locals,
        };
        let mut seen: HashSet<usize> = HashSet::new();
        // Whether a variable is one in a box. The same can't be both.
        let mut boxes: HashMap<Path, bool> = HashMap::new();
        let mut is_known = true;
        let mut usages = Usages::default();
        ast::visit_function(node, &mut |node| {
            usages.note(node);
            let Any::Expr(expr) = node else {
                return is_known;
            };
            if seen.contains(&address(expr)) {
                return false;
            }
            let (path, is_box) = match expr.kind {
                Kind::Index(object, key) => match (path(object), path(key), path(expr)) {
                    (Some(of), Some(by), _) if matches!(box_of(&of, &by), Some(_)) => {
                        let Some(path) = box_of(&of, &by) else {
                            unreachable!()
                        };
                        (path, true)
                    }
                    // An index of the script's own, unless a table of the VM
                    // is what it looks into.
                    (Some(object), _, Some(field)) => match value_at(&function.env, &object) {
                        Some(Val::Table(_)) => (field, false),
                        _ => return is_known,
                    },
                    _ => return is_known,
                },
                Kind::Local(_) => match path(expr) {
                    Some(path) => (path, false),
                    None => return is_known,
                },
                Kind::Call { func, ref args, .. } => match func.kind {
                    Kind::Field(object, ref name) => {
                        let Some(at) = path(object) else {
                            return is_known;
                        };
                        let Some(Val::Table(table)) = value_at(&function.env, &at) else {
                            return is_known;
                        };
                        let helper = self.helper(&table, name, args, &names);
                        is_known &= helper.is_some();
                        seen.insert(address(func));
                        if let Some((given, before, after)) = helper {
                            seen.extend(args[..given].iter().map(|arg| address(*arg)));
                            let (first, last) = (args[given], args[args.len() - 1]);
                            found.around.push((expr.at, before_of(first), before));
                            found.around.push((after_of(last), expr.at, after));
                        }
                        return is_known;
                    }
                    _ => return is_known,
                },
                _ => return is_known,
            };
            let part = value_at(&function.env, &path).and_then(|value| {
                let part = if is_box {
                    Self::boxed(&value)
                } else {
                    Self::part(&value, !path.1.is_empty())
                };
                Some((part?, value))
            });
            is_known &= *boxes.entry(path).or_insert(is_box) == is_box;
            match part {
                Some((part, value)) => {
                    let usage = usages.of(expr);
                    found.parts.push((expr.at, part, value, usage));
                }
                None => is_known = false,
            }
            false
        });
        is_known.then_some(found)
    }

    /// A call of a function of the VM object: how many arguments it has before
    /// those of the script, and the text for the call before and after them.
    fn helper(
        &self,
        object: &Table,
        name: &[u8],
        args: &[Node],
        names: &HashMap<Decl, String>,
    ) -> Option<(usize, String, String)> {
        let helper = self.model.source.functions.get(&Key::Str(name.into()))?;
        if let [list] = args
            && is_list_opener(helper, object)
        {
            let name = names.get(&list.local()?.decl)?;
            return Some((0, "table.unpack(".to_owned(), format!(", 1, {name}.n)")));
        }
        if !is_list_setter(helper, object) {
            return None;
        }
        let (before, after) = Self::list_setter(args, names)?;
        Some((2, before, after))
    }

    /// `J:set(to, 0, a, b, c)` puts values in a list: the text for that before
    /// and after the values.
    fn list_setter(args: &[Node], names: &HashMap<Decl, String>) -> Option<(String, String)> {
        let [to, offset, _, ..] = args else {
            return None;
        };
        let (Some(to), Kind::Num(offset)) = (to.local(), &offset.kind) else {
            return None;
        };
        let name = names.get(&to.decl)?;
        let first = *offset as i64 + 1;
        let is_open = |node: Node| matches!(node.kind, Kind::Call { .. } | Kind::Varargs);
        if args.last().is_some_and(|last| is_open(last)) {
            let after = format!("); table.move(list, 1, list.n, {first}, {name}) end");
            return Some(("do local list = table.pack(".to_owned(), after));
        }
        let slots: Vec<_> = (first..)
            .take(args.len() - 2)
            .map(|index| format!("{name}[{index}]"))
            .collect();
        Some((format!("{} = ", slots.join(", ")), String::new()))
    }
}

/// Names for the locals of a function, where they are: those in the source say
/// nothing, and may hide the variables around the function.
fn local_names(function: &'static Function) -> (Vec<(Loc, String)>, HashMap<Decl, String>) {
    let mut found = Vec::new();
    let mut names: HashMap<Decl, String> = HashMap::new();
    let mut declare = |locals: &[&'static Local], found: &mut Vec<(Loc, String)>| {
        for local in locals.iter().filter(|local| &*local.name != "self") {
            let next = names.len() + 1;
            let name = names.entry(local.decl);
            let name = name.or_insert_with(|| format!("k{next}"));
            found.push((local.at, name.clone()));
        }
    };
    declare(&function.args, &mut found);
    let mut uses = Vec::new();
    ast::visit_function(function, &mut |node| {
        declare(&ast::declared(node), &mut found);
        match node {
            Any::Expr(expr) => match &expr.kind {
                Kind::Function(inner) => declare(&inner.args, &mut found),
                Kind::Local(local) => uses.push((expr.at, local.decl)),
                _ => {}
            },
            Any::Stat(_) => {}
        }
        true
    });
    let uses = uses.into_iter();
    found.extend(uses.filter_map(|(at, decl)| Some((at, names.get(&decl)?.clone()))));
    (found, names)
}

fn before_of(node: Node) -> Loc {
    Loc {
        end_line: node.at.line,
        end_col: node.at.col,
        ..node.at
    }
}

fn after_of(node: Node) -> Loc {
    Loc {
        line: node.at.end_line,
        col: node.at.end_col,
        ..node.at
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::Op;

    #[test]
    fn finds_boxes_inside_of_others() {
        // `J[4][5][J[4][3]]` is what is in the box at `J[4]`.
        assert_eq!(
            box_of(&(1, vec![4, 5]), &(1, vec![4, 3])),
            Some((1, vec![4]))
        );
        assert_eq!(box_of(&(1, vec![5]), &(1, vec![3])), Some((1, vec![])));
        assert_eq!(box_of(&(1, vec![4, 5]), &(1, vec![6, 3])), None);
        assert_eq!(box_of(&(1, vec![5]), &(2, vec![3])), None);
        assert_eq!(box_of(&(1, vec![]), &(1, vec![3])), None);
    }

    #[test]
    fn follows_paths_through_tables_only() {
        let (inner, outer) = (Table::empty(), Table::empty());
        inner.set(Key::Int(2), Val::Num(7.0));
        outer.set(Key::Int(4), Val::Table(inner));
        let env = Scope::new(None);
        env.declare(1, Val::Table(outer));
        assert_eq!(
            value_at(&env, &(1, vec![4, 2])).and_then(|v| v.num()),
            Some(7.0)
        );
        assert!(value_at(&env, &(1, vec![4, 2, 1])).is_none());
        assert!(value_at(&env, &(2, vec![4])).is_none());
    }

    #[test]
    fn tells_what_a_function_does_with_variables() {
        let node = |kind: Kind| -> Node {
            let at = Loc::default();
            Box::leak(Box::new(Expr { at, kind }))
        };
        let number = |value: f64| node(Kind::Num(value));
        let slot = |node: Node| vec![std::cell::Cell::new(node)];
        let [set, grown, named, called, read] = [(); 5].map(|()| node(Kind::Varargs));
        let call = node(Kind::Call {
            func: called,
            args: vec![number(5.0), number(361_075_529.0), read],
            method: false,
        });
        let mut usages = Usages::default();
        for kind in [
            StatKind::Assign(slot(set), slot(call)),
            StatKind::Compound(Op::Add, grown, number(1.0)),
            StatKind::Other("AstStatFunction".into(), vec![named, read]),
        ] {
            let stat: &'static Stat = Box::leak(Box::new(Stat {
                at: Loc::default(),
                kind,
            }));
            ast::visit(Any::Stat(stat), &mut |node| {
                usages.note(node);
                true
            });
        }
        for node in [set, grown, named] {
            assert!(matches!(usages.of(node), Usage::Assigns));
        }
        // Small numbers can be the script's own.
        let key = BTreeMap::from([(2, Held::number(361_075_529.0))]);
        assert!(matches!(usages.of(called), Usage::Calls(known) if known == key));
        assert!(matches!(usages.of(read), Usage::Reads));
    }
}
