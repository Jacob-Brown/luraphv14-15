use crate::capture::{chunk_key, latin1};
use crate::data;
use crate::detect::Plugin;
use crate::process::{self, Limits};
use crate::walk;
use anyhow::{Context, Result, bail};
use regex::bytes::{Captures, Regex};
use serde::Deserialize;
use serde_json::Value as Node;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

type Site = (usize, usize);
type Edit = (Site, String);
type Decls<'a> = HashMap<&'a str, &'a str>;

fn tag(node: &Node) -> &str {
    node["type"].as_str().unwrap_or_default()
}

fn array<'a>(node: &'a Node, field: &str) -> &'a [Node] {
    node[field].as_array().map_or(&[], Vec::as_slice)
}

fn body(node: &Node) -> &[Node] {
    array(&node["body"], "body")
}

fn start(node: &Node) -> Option<Site> {
    point(node["location"].as_str()?.split(" - ").next()?)
}

fn end(node: &Node) -> Option<Site> {
    point(node["location"].as_str()?.split_once(" - ")?.1)
}

fn point(part: &str) -> Option<Site> {
    let (line, col) = part.split_once(',')?;
    Some((line.parse().ok()?, col.parse().ok()?))
}

fn open_varargs(node: &Node) -> bool {
    node["vararg"].as_bool() == Some(true) && array(node, "args").is_empty()
}

fn unwrap(mut node: &Node, v14: bool) -> &Node {
    while tag(node) == "AstExprGroup" || (v14 && tag(node) == "AstExprTypeAssertion") {
        node = &node["expr"];
    }
    node
}

fn local(node: &Node) -> Option<&Node> {
    (tag(node) == "AstExprLocal").then_some(&node["local"])
}

fn name(node: &Node) -> Option<&str> {
    node["name"].as_str()
}

fn declaration(node: &Node) -> Option<&str> {
    node["location"].as_str()
}

fn is_bind(node: &Node) -> bool {
    matches!(tag(node), "AstStatLocal" | "AstStatAssign")
}

fn visit<'a>(node: &'a Node, action: &mut impl FnMut(&'a Node) -> bool) {
    match node {
        Node::Array(children) => {
            for child in children {
                visit(child, action);
            }
        }
        Node::Object(children) if action(node) => {
            for child in children.values() {
                visit(child, action);
            }
        }
        _ => {}
    }
}

fn dispatch_pc(node: &Node, v14: bool) -> Option<&str> {
    let condition = unwrap(&node["condition"], v14);
    if tag(condition) != "AstExprConstantBool" {
        return None;
    }
    match (tag(node), condition["value"].as_bool()) {
        ("AstStatWhile", Some(true)) | ("AstStatRepeat", Some(false)) => {}
        _ => return None,
    }
    let list = body(node);
    let prefix_length = if v14 { 1 } else { 2 };
    for (index, st) in list.iter().enumerate().take(prefix_length) {
        if !is_bind(st) || (v14 && array(st, "values").len() != 1) {
            continue;
        }
        let Some(next) = list.get(index + 1) else {
            continue;
        };
        let direct = tag(next) == "AstStatIf";
        let indirect = !v14
            && is_bind(next)
            && list.get(index + 2).is_some_and(|n| tag(n) == "AstStatIf")
            && matches!(array(next, "values"), [comparison] if {
                let comparison = unwrap(comparison, false);
                tag(comparison) == "AstExprBinary"
                    && matches!(comparison["op"].as_str(), Some("CompareLt" | "CompareLe" | "CompareGt" | "CompareGe" | "CompareEq" | "CompareNe"))
            });
        if !direct && !indirect {
            continue;
        }
        for (var, expr) in array(st, "vars").iter().zip(array(st, "values")) {
            let expr = unwrap(expr, v14);
            let dst = if tag(st) == "AstStatLocal" {
                Some(var)
            } else {
                local(var)
            };
            if tag(expr) != "AstExprIndexExpr"
                || dst.and_then(name).is_none()
                || local(unwrap(&expr["expr"], v14)).and_then(name).is_none()
            {
                continue;
            }
            if let Some(pc) = local(unwrap(&expr["index"], v14)).and_then(name) {
                return Some(pc);
            }
        }
    }
    None
}

fn declarations(maker: &Node) -> Decls<'_> {
    let mut known = HashMap::new();
    let mut add = |node| {
        if let (Some(at), Some(name)) = (declaration(node), name(node)) {
            known.insert(at, name);
        }
    };
    array(maker, "args").iter().for_each(&mut add);
    visit(&maker["body"], &mut |node| {
        match tag(node) {
            "AstExprFunction" => return false,
            "AstStatLocal" | "AstStatForIn" => array(node, "vars").iter().for_each(&mut add),
            "AstStatLocalFunction" => add(&node["name"]),
            "AstStatFor" => add(&node["var"]),
            _ => {}
        }
        true
    });
    known
}

fn maker_parameter(maker: &Node, v14: bool) -> Option<&str> {
    let args = array(maker, "args");
    let mut visible = Vec::<(&str, usize)>::new();
    let params = args.iter().filter_map(declaration).collect::<HashSet<_>>();
    for (index, arg) in args.iter().enumerate() {
        if let Some(name) = name(arg) {
            if let Some(old) = visible.iter_mut().find(|(key, _)| key == &name) {
                old.1 = index;
            } else {
                visible.push((name, index));
            }
        }
    }

    let mut aliases = HashMap::new();
    if !v14 {
        visit(&maker["body"], &mut |node| {
            if tag(node) == "AstStatLocal" {
                for (var, value) in array(node, "vars").iter().zip(array(node, "values")) {
                    if tag(var) == "AstLocal"
                        && let Some(src) = local(value).and_then(declaration)
                        && (params.contains(src) || aliases.contains_key(src))
                        && let Some(key) = declaration(var)
                    {
                        aliases.insert(key, src);
                    }
                }
            }
            true
        });
    }
    let resolve = |mut at| {
        for _ in 0..10 {
            if params.contains(at) {
                break;
            }
            let Some(&parent) = aliases.get(at) else {
                break;
            };
            at = parent;
        }
        at
    };
    let mut nested = HashMap::<&str, u32>::new();
    let mut alias_nested = HashMap::<&str, u32>::new();
    let mut direct = HashMap::<&str, u32>::new();
    visit(&maker["body"], &mut |node| {
        if tag(node) == "AstExprIndexExpr"
            && let Some(at) = local(if v14 {
                unwrap(&node["expr"], true)
            } else {
                &node["expr"]
            })
            .and_then(declaration)
        {
            let idx = if v14 {
                unwrap(&node["index"], true)
            } else {
                &node["index"]
            };
            if tag(idx) == "AstExprConstantNumber" {
                *direct.entry(at).or_default() += if v14 { 4 } else { 1 };
                let alias = resolve(at);
                if alias != at {
                    *direct.entry(alias).or_default() += 1;
                }
            }
            let inner = if v14 {
                unwrap(&idx["expr"], true)
            } else {
                &idx["expr"]
            };
            if tag(idx) == "AstExprIndexExpr" && local(inner).and_then(declaration) == Some(at) {
                *nested.entry(at).or_default() += if v14 { 8 } else { 1 };
                let alias = resolve(at);
                if alias != at {
                    *alias_nested.entry(alias).or_default() += 1;
                }
            }
        }
        true
    });

    let count = |table: &HashMap<&str, u32>, index| {
        args.get(index)
            .and_then(declaration)
            .and_then(|key| table.get(key))
            .copied()
            .unwrap_or(0)
    };
    let candidates = visible.iter().map(|(_, i)| *i).filter(|&i| v14 || i > 0);
    let best = if v14 {
        candidates
            .max_by_key(|&i| {
                let d = count(&direct, i);
                (count(&nested, i) + d, d, std::cmp::Reverse(i))
            })
            .unwrap_or(0)
    } else {
        let mut best = 1;
        let mut score = 0;
        for table in [&nested, &alias_nested, &direct] {
            for i in candidates.clone() {
                let value = count(table, i);
                if value > score || (value == score && std::ptr::eq(table, &nested) && i == 1) {
                    best = i;
                    score = value;
                }
            }
            if score > 0 {
                break;
            }
        }
        best
    };
    args.get(best).and_then(name)
}

fn used_locals<'a>(node: &'a Node) -> Decls<'a> {
    let mut used = HashMap::new();
    visit(node, &mut |expr| {
        if let Some(var) = local(expr)
            && let (Some(at), Some(name)) = (declaration(var), name(var))
        {
            used.insert(at, name);
        }
        true
    });
    used
}

fn counts<'a>(decls: &Decls<'a>) -> HashMap<&'a str, usize> {
    let mut totals = HashMap::new();
    for &value in decls.values() {
        *totals.entry(value).or_default() += 1;
    }
    totals
}

fn captures<'a>(maker: &'a Node, closure: &'a Node, chain: &[&'a Node]) -> BTreeSet<&'a str> {
    let own = declarations(maker);
    let used = used_locals(closure);
    let own_names = counts(&own);
    let mut captured = used
        .iter()
        .filter(|(k, name)| own.contains_key(*k) && own_names.get(*name) == Some(&1))
        .map(|(_, name)| *name)
        .collect::<BTreeSet<_>>();

    if !chain.is_empty()
        && let Some(at) = start(maker)
    {
        let visible: Decls<'_> = chain
            .iter()
            .flat_map(|fn_| declarations(fn_))
            .filter(|(key, _)| {
                key.split(" - ")
                    .next()
                    .and_then(point)
                    .is_some_and(|pos| pos <= at)
            })
            .collect();
        let visible_names = counts(&visible);
        for (key, name) in &used {
            if !own.contains_key(key)
                && visible.get(key) == Some(name)
                && visible_names.get(name) == Some(&1)
            {
                captured.insert(name);
            }
        }
    }
    captured
}

fn outer_env(maker: &Node) -> Vec<&str> {
    let own = declarations(maker);
    let mut found = used_locals(&maker["body"]);
    found.retain(|key, _| !own.contains_key(key));
    // Keyed by declaration, so several free locals may share a name: the
    // hook text resolves each name lexically at its own site, and the
    // model numbers the declarations in the same order.
    let unique: BTreeMap<_, _> = found.into_iter().collect();
    unique.into_values().collect()
}

fn bindings<'a>(
    closure: &Node,
    statements: &[(&'a Node, usize)],
    depth: Option<usize>,
) -> Option<(&'a Node, &'a str)> {
    for &(st, at) in statements.iter().rev() {
        if depth.is_some_and(|d| d != at + 1) {
            continue;
        }
        if is_bind(st) {
            for (var, value) in array(st, "vars").iter().zip(array(st, "values")) {
                if std::ptr::eq(unwrap(value, true), closure) {
                    let local = if tag(st) == "AstStatLocal" {
                        Some(var)
                    } else {
                        local(var)
                    };
                    if let Some(name) = local.and_then(name) {
                        return Some((st, name));
                    }
                }
            }
        } else if tag(st) == "AstStatLocalFunction"
            && std::ptr::eq(unwrap(&st["func"], true), closure)
            && let Some(name) = name(&st["name"])
        {
            return Some((st, name));
        }
    }
    None
}

fn v14_factory<'a>(
    stack: &[&'a Node],
    stmts: &[(&'a Node, usize)],
    pc: &str,
    any_depth: bool,
) -> Option<(&'a Node, &'a Node, &'a Node, &'a str)> {
    let pc_scopes = (1..stack.len())
        .rev()
        .filter(|&i| declarations(stack[i]).values().any(|nm| *nm == pc));
    for i in pc_scopes.clone() {
        let maker = stack[i - 1];
        if !array(maker, "args").is_empty()
            && let Some((st, name)) = bindings(stack[i], stmts, Some(i))
        {
            return Some((maker, stack[i], st, name));
        }
    }
    for i in pc_scopes {
        for j in (0..i).rev() {
            let maker = stack[j];
            if !array(maker, "args").is_empty()
                && let Some((st, name)) = bindings(stack[i], stmts, Some(j + 1))
                    .or_else(|| bindings(stack[i], stmts, None))
            {
                return Some((maker, stack[i], st, name));
            }
        }
    }
    for i in (0..stack.len().saturating_sub(1)).rev() {
        let maker = stack[i];
        if !array(maker, "args").is_empty() {
            for &closure in &stack[i + 1..] {
                let depth = if any_depth { None } else { Some(i + 1) };
                if let Some((st, name)) = bindings(closure, stmts, depth) {
                    return Some((maker, closure, st, name));
                }
            }
        }
    }
    None
}

/// How often a maker's parameter is indexed with a numeric constant: the
/// prototype-shaped parameters are read that way throughout a dispatch.
fn proto_direct_score(maker: &Node, proto: &str) -> u32 {
    let decl = declarations(maker);
    let mut score = 0;
    visit(&maker["body"], &mut |node| {
        if tag(node) == "AstExprIndexExpr"
            && let Some(at) = local(unwrap(&node["expr"], true)).and_then(declaration)
            && decl.get(&at) == Some(&proto)
            && tag(unwrap(&node["index"], true)) == "AstExprConstantNumber"
        {
            score += 1;
        }
        true
    });
    score
}

struct Curry<'a> {
    outer: &'a Node,
    middle: &'a Node,
    closure: &'a Node,
    first_return: &'a Node,
    named: Option<(&'a str, &'a Node, &'a str)>,
}

fn returned(st: &Node) -> Option<&Node> {
    let list = array(st, "list");
    (tag(st) == "AstStatReturn" && list.len() == 1).then(|| &list[0])
}

fn curry<'a>(stack: &[&'a Node], i: usize) -> Option<Curry<'a>> {
    let outer = *stack.get(i.checked_sub(2)?)?;
    let middle = stack[i - 1];
    let closure = stack[i];
    let first_return = body(outer).last()?;
    if array(outer, "args").len() < 5 {
        return None;
    }
    let returned_middle = returned(first_return)?;
    let named = if std::ptr::eq(returned_middle, middle) {
        None
    } else {
        let ret = body(middle).last()?;
        Some((
            name(local(returned_middle)?)?,
            ret,
            name(local(returned(ret)?)?)?,
        ))
    };
    Some(Curry {
        outer,
        middle,
        closure,
        first_return,
        named,
    })
}

fn params(node: &Node) -> Vec<&str> {
    let mut seen = HashSet::new();
    array(node, "args")
        .iter()
        .filter_map(name)
        .filter(|&nm| nm != "..." && seen.insert(nm))
        .collect()
}

/// Goes at the start of a function that gets its upvalues from a maker of its
/// own: notes the numbers in them.
fn upvalue_hook(curry: &Curry<'_>) -> String {
    let given = params(curry.middle);
    if given.is_empty() {
        return String::new();
    }
    let given = given.join(",");
    format!("if __UPV and (__UPN[__pv] or 0)<4 then __UPV(__pv,__PID[__pv],{given}) end;")
}

fn argument_hook(proto: &str, v14: bool) -> String {
    let key = format!("({proto} or __PID)");
    let arg1 = if v14 {
        String::new()
    } else {
        format!(
            "if __PARG1 and not __PARG1[__PID[{key}]] and type((...))==\"number\" then __PARG1[__PID[{key}]]=(...) end;"
        )
    };
    format!(
        "if not __PID[{key}] then __PID.n=__PID.n+1;__PID[{key}]=__PID.n;end;{arg1}__ENT.n=__ENT.n+1;__ENT[__ENT.n%64]=__PID[{key}];__PLAST[__PID[{key}]]=__ENT.n;if __SKIPP[__PID[{key}]] then return end;"
    )
}

enum CaptureKind<'a> {
    V14(&'a [&'a str]),
    V15,
    Dispatch,
}

fn closure_hook(
    closure: &str,
    proto: &str,
    chunk: &str,
    site: Site,
    names: BTreeSet<&str>,
    kind: CaptureKind<'_>,
) -> String {
    let bindings = names
        .into_iter()
        .map(|nm| format!("__PA[{proto}].{nm}={nm};"))
        .collect::<String>();
    let (line, col) = site;
    if let CaptureKind::V14(outer) = kind {
        let externals = outer
            .iter()
            .enumerate()
            .map(|(i, nm)| format!("__PA[{proto}].__venv{}={nm};", i + 1))
            .collect::<String>();
        // Guarded: some factory branches reach this point with no closure
        // or no proto (both nil), and indexing __PF/__PA with nil raises —
        // the VM catches that and retries forever, so no proto is recorded.
        format!(
            " if {closure}~=nil and {proto}~=nil then __PF[{closure}]={proto} end if __PA and {closure}~=nil and {proto}~=nil and not __PA[{proto}] then __PA[{proto}]={{}};__PA.n=__PA.n+1;__PA[{proto}].__seq=__PA.n;__PA[{proto}].__maker=\"{chunk}@{line},{col}\";__PK[{proto}]={closure};{bindings}{externals} end "
        )
    } else {
        let (key, limit, trailing) = if matches!(kind, CaptureKind::Dispatch) {
            (Cow::Owned(format!("\"disp@{line},{col}\"")), 64, " ")
        } else {
            (Cow::Borrowed(proto), 8192, "")
        };
        format!(
            " if {closure}~=nil then __PF[{closure}]={key} end if __PA and __PA.n<{limit} and {closure}~=nil and {proto}~=nil and not __PA[{proto}] then __PA[{proto}]={{}};__PA.n=__PA.n+1;__PA[{proto}].__seq=__PA.n;__PA[{proto}].__maker=\"{chunk}@{line},{col}\";__PK[{key}]={closure};{bindings} end {trailing}"
        )
    }
}

fn curry_hooks(c: &Curry<'_>, chunk: &str, (line, col): Site, edits: &mut Vec<Edit>) {
    if let Some(site) = body(c.outer).first().and_then(start) {
        let bindings = params(c.outer)
            .iter()
            .map(|nm| format!("{nm}={nm}"))
            .collect::<Vec<_>>()
            .join(",");
        edits.push((site, format!("local __pv={{{bindings}}};if __PA and __PA.n<8192 then __PA.n=__PA.n+1;__PA[__pv]={{__seq=__PA.n,__maker=\"{chunk}@{line},{col}\",{bindings}}} end;")));
    }
    let middle_args = params(c.middle);
    if !middle_args.is_empty()
        && let Some(site) = body(c.middle).first().and_then(start)
    {
        let setters = middle_args
            .iter()
            .map(|nm| format!("__e.__m_{nm}={nm};"))
            .collect::<String>();
        edits.push((site, format!("do local __e=__PA and __PA[__pv];if __e and __e.__m==nil then __e.__m=true;{setters}end end;")));
    }
    if let Some((maker, ret, closure)) = c.named {
        for (node, name) in [(c.first_return, maker), (ret, closure)] {
            if let Some(site) = start(node) {
                edits.push((site, format!("__PF[{name}]=__pv;__PK[__pv]={name};")));
            }
        }
    } else {
        for (node, wrapper) in [
            (
                c.middle,
                "(function(__mk)__PF[__mk]=__pv;__PK[__pv]=__mk;return __mk end)(",
            ),
            (
                c.closure,
                "(function(__fn)__PF[__fn]=__pv;return __fn end)(",
            ),
        ] {
            if let (Some(start), Some(end)) = (start(node), end(node)) {
                edits.push((start, wrapper.to_owned()));
                edits.push((end, ")".to_owned()));
            }
        }
    }
}

/// The factories of functions that stay plain Luau (LPH_NO_VIRTUALIZE): it says
/// where each one came from.
struct Factory<'a> {
    middle: &'a Node,
    object: &'a str,
}

fn factory(function: &Node) -> Option<Factory<'_>> {
    let [statement] = body(function) else {
        return None;
    };
    let is_function = |node: &&Node| tag(node) == "AstExprFunction";
    let middle = returned(statement).filter(is_function)?;
    returned(body(middle).last()?).filter(is_function)?;
    let object = name(array(function, "args").first()?)?;
    Some(Factory { middle, object })
}

/// A maker found at a closure site, applied only when no dispatch-loop
/// maker was found at all.
struct Deferred<'a> {
    maker: &'a Node,
    closure: &'a Node,
    st: &'a Node,
    proto: &'a str,
    bound: &'a str,
    captured: BTreeSet<&'a str>,
}

struct Collector<'a> {
    factories: Vec<[Edit; 2]>,
    chunk: &'a str,
    v14: bool,
    entries: Vec<Edit>,
    makers: Vec<Edit>,
    recorded: HashSet<(Site, bool)>,
    programs: Vec<walk::Program>,
    deferred: Vec<Deferred<'a>>,
}

impl<'a> Collector<'a> {
    fn on_function(&mut self, function: &Node) {
        if self.v14 {
            return;
        }
        if let Some(Factory { middle, object }) = factory(function)
            && let (Some(start), Some(end)) = (start(middle), end(middle))
        {
            let (chunk, (line, col)) = (self.chunk, start);
            let before = format!(
                "(function(__fn)__SRC[__fn]={{\"{chunk}@{line},{col}\",{object}}};return __fn end)("
            );
            self.factories
                .push([(start, before), (end, ")".to_owned())]);
        }
    }

    fn entry(&mut self, site: Site, name: &str, curry: Option<&Curry<'_>>) {
        let hook = argument_hook(name, self.v14) + &curry.map(upvalue_hook).unwrap_or_default();
        if let Some((_, previous)) = self.entries.iter_mut().find(|(at, _)| *at == site) {
            *previous = hook;
        } else {
            self.entries.push((site, hook));
        }
    }

    fn program(
        &mut self,
        maker: &Node,
        closure: &Node,
        site: Site,
        proto: &str,
        captured: &BTreeSet<&str>,
    ) {
        let mut parameters = array(maker, "args")
            .iter()
            .filter(|arg| name(arg) == Some(proto));
        if let Some(arg) = parameters.next()
            && parameters.next().is_none()
            && let Some(program) = walk::Program::compile(
                format!("{}@{},{}", self.chunk, site.0, site.1),
                closure,
                arg,
                captured,
            )
        {
            self.programs.push(program);
        }
    }

    /// A closure bound to a local inside a dispatch-shaped maker, found at
    /// the closure itself: handlers that build payload closures need not
    /// contain a classic dispatch loop for the maker to be visible.
    fn on_closure(&mut self, stack: &[&'a Node], stmts: &[(&'a Node, usize)]) {
        if !self.v14 {
            return;
        }
        if let Some((maker, closure, st, bound)) = v14_factory(stack, stmts, "", true)
            && let Some(proto) = maker_parameter(maker, true)
            && proto_direct_score(maker, proto) >= 4
        {
            let captured = captures(maker, closure, &[]);
            let params: HashSet<&str> = array(maker, "args").iter().filter_map(name).collect();
            if !captured.iter().any(|found| params.contains(found)) {
                return;
            }
            let Some(site) = end(st) else {
                return;
            };
            if self.recorded.contains(&(site, false))
                || self.deferred.iter().any(|found| end(found.st) == Some(site))
            {
                return;
            }
            self.deferred.push(Deferred {
                maker,
                closure,
                st,
                proto,
                bound,
                captured,
            });
        }
    }

    fn apply_deferred(&mut self) {
        let deferred = std::mem::take(&mut self.deferred);
        for found in deferred {
            let Deferred {
                maker,
                closure,
                st,
                proto,
                bound,
                captured,
            } = found;
            if let Some(site) = body(closure).first().and_then(start) {
                self.entry(site, proto, None);
            }
            if let Some(site) = end(st)
                && self.recorded.insert((site, false))
            {
                self.program(maker, closure, site, proto, &captured);
                let code = closure_hook(
                    bound,
                    proto,
                    self.chunk,
                    site,
                    captured,
                    CaptureKind::V14(&outer_env(maker)),
                );
                self.makers.push((site, code));
            }
        }
    }

    fn on_dispatch(&mut self, stack: &[&Node], stmts: &[(&Node, usize)], pc: &str) {
        if self.v14 {
            if let Some((maker, closure, st, name)) = v14_factory(stack, stmts, pc, false)
                && let Some(proto) = maker_parameter(maker, true)
            {
                if let Some(site) = body(closure).first().and_then(start) {
                    self.entry(site, proto, None);
                }
                if let Some(site) = end(st)
                    && self.recorded.insert((site, false))
                {
                    let captured = captures(maker, closure, &[]);
                    self.program(maker, closure, site, proto, &captured);
                    let code = closure_hook(
                        name,
                        proto,
                        self.chunk,
                        site,
                        captured,
                        CaptureKind::V14(&outer_env(maker)),
                    );
                    self.makers.push((site, code));
                }
            }
            return;
        }

        let Some(last) = stack.len().checked_sub(1) else {
            return;
        };
        let index = if last > 0 && open_varargs(stack[last]) && open_varargs(stack[last - 1]) {
            last - 1
        } else {
            last
        };
        let inner = if open_varargs(stack[index]) {
            Some(stack[index])
        } else {
            stack.iter().rev().copied().find(|n| open_varargs(n))
        };
        let outer = stack.iter().rposition(|n| array(n, "args").len() >= 2);
        let curried = curry(stack, index);
        if let (Some(inner), Some(outer)) = (inner, outer)
            && let Some(prototype) = maker_parameter(stack[outer], false)
            && let Some(site) = body(inner).first().and_then(start)
        {
            let proto = if curried.is_some() { "__pv" } else { prototype };
            self.entry(site, proto, curried.as_ref());
        }

        if let Some(i) = outer
            && let Some(&closure) = stack.get(i + 1)
            && let Some(&(st, _)) = stmts.iter().rev().find(|(_, depth)| *depth == i + 1)
            && tag(st) == "AstStatAssign"
            && let Some(site) = end(st)
            && let Some(proto) = maker_parameter(stack[i], false)
            && let Some(name) =
                array(st, "vars")
                    .iter()
                    .zip(array(st, "values"))
                    .find_map(|(var, value)| {
                        std::ptr::eq(value, closure)
                            .then(|| local(var).and_then(name))
                            .flatten()
                    })
        {
            if self.recorded.insert((site, false)) {
                let names = captures(stack[i], closure, &stack[..i]);
                if curried.is_none() && inner.is_some_and(|node| std::ptr::eq(node, closure)) {
                    self.program(stack[i], closure, site, proto, &names);
                }
                let code = closure_hook(name, proto, self.chunk, site, names, CaptureKind::V15);
                self.makers.push((site, code));
            }
            return;
        }

        let closure = stack[index];
        let statements = body(closure);
        if !open_varargs(closure) || statements.len() < 2 || tag(&statements[0]) != "AstStatLocal" {
            return;
        }
        let Some(mut name) = array(&statements[0], "vars").first().and_then(name) else {
            return;
        };
        let mut target = 0;
        for (i, st) in statements.iter().enumerate().take(statements.len() - 1) {
            if tag(st) != "AstStatLocal" {
                break;
            }
            if let Some(found) =
                array(st, "values")
                    .iter()
                    .zip(array(st, "vars"))
                    .find_map(|(value, var)| {
                        (tag(value) == "AstExprCall")
                            .then(|| var["name"].as_str())
                            .flatten()
                    })
            {
                target = i;
                name = found;
                break;
            }
        }
        if let Some(site) = start(&statements[target + 1])
            && self.recorded.insert((site, true))
        {
            if let Some(c) = curried {
                curry_hooks(&c, self.chunk, site, &mut self.makers);
            } else {
                let own = declarations(closure);
                let shadowed = statements[..=target]
                    .iter()
                    .flat_map(|st| array(st, "vars").iter())
                    .filter_map(|node| node["name"].as_str())
                    .collect::<HashSet<_>>();
                let names = used_locals(&closure["body"])
                    .into_iter()
                    .filter(|(k, nm)| !own.contains_key(k) && !shadowed.contains(nm))
                    .map(|(_, nm)| nm)
                    .collect();
                let code = closure_hook(name, name, self.chunk, site, names, CaptureKind::Dispatch);
                self.makers.push((site, code));
            }
        }
    }
}

fn scopes<'a>(
    node: &'a Node,
    path: &mut Vec<&'a Node>,
    stmts: &mut Vec<(&'a Node, usize)>,
    collector: &mut Collector<'a>,
) {
    match node {
        Node::Array(children) => {
            for node in children {
                scopes(node, path, stmts, collector);
            }
        }
        Node::Object(children) => {
            let func = tag(node) == "AstExprFunction";
            let stmt = tag(node).starts_with("AstStat");
            if func {
                path.push(node);
                collector.on_function(node);
                collector.on_closure(path, stmts);
            }
            if stmt {
                stmts.push((node, path.len()));
            }
            if matches!(tag(node), "AstStatRepeat" | "AstStatWhile")
                && let Some(pc) = dispatch_pc(node, collector.v14)
            {
                collector.on_dispatch(path, stmts, pc);
            }
            for child in children.values() {
                scopes(child, path, stmts, collector);
            }
            if stmt {
                stmts.pop();
            }
            if func {
                path.pop();
            }
        }
        _ => {}
    }
}

fn apply_edits(source: &[u8], edits: Vec<Edit>) -> Result<Vec<u8>> {
    if edits.is_empty() {
        return Ok(source.to_vec());
    }
    let mut lines = vec![0];
    lines.extend(
        source
            .iter()
            .enumerate()
            .filter_map(|(index, &byte)| (byte == b'\n').then_some(index + 1)),
    );
    let capacity = source.len() + edits.iter().map(|(_, code)| code.len()).sum::<usize>();
    let mut positions = Vec::with_capacity(edits.len());
    for (order, ((line, col), code)) in edits.into_iter().enumerate() {
        let offset = lines
            .get(line)
            .copied()
            .context("AST line exceeds source")?;
        let limit = lines.get(line + 1).map_or(source.len(), |next| next - 1);
        if col > limit - offset {
            bail!("AST column exceeds source at line {}", line + 1);
        }
        positions.push((offset + col, std::cmp::Reverse(order), code));
    }
    positions.sort_unstable_by_key(|(at, order, _)| (*at, *order));
    let mut patched = Vec::with_capacity(capacity);
    let mut offset = 0;
    for (at, _, code) in positions {
        patched.extend_from_slice(&source[offset..at]);
        patched.extend_from_slice(code.as_bytes());
        offset = at;
    }
    patched.extend_from_slice(&source[offset..]);
    Ok(patched)
}

pub struct Hooked {
    pub source: Vec<u8>,
    pub programs: Vec<walk::Program>,
    /// `LPH_PRECHECK` checks found in the loader (see `precheck` below).
    pub prechecks: Vec<PrecheckInfo>,
}

/// One `LPH_PRECHECK(check, expected)` the loader turned out to contain:
/// the check function inlined as native code, its result used as the key
/// that decrypts the main payload. `patched` says its return was replaced
/// with `expected`.
pub struct PrecheckInfo {
    pub patched: bool,
    pub expected: Option<String>,
    pub at: Site,
}

/// The literal text of a number node (possibly negated), as Luau accepts it.
/// A Luau string literal for `text`, for splicing into the loader as a
/// precheck key. Bytes above ASCII become `\ddd` escapes (the loader
/// source the AST came from was decoded byte-preservingly, so a char in
/// U+0080..U+00FF is one original byte).
fn quote_luau_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (' '..'\x7f').contains(&c) => out.push(c),
            c if (c as u32) < 256 => out.push_str(&format!("\\{:03}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A string-constant node as a quoted Luau literal, when it is one.
fn precheck_string_literal(node: &Node) -> Option<String> {
    (tag(node) == "AstExprConstantString")
        .then(|| node["value"].as_str())
        .flatten()
        .map(quote_luau_string)
}

/// Whether `text` is a Luau number literal (decimal or hex, optional `-`).
fn is_number_literal(text: &str) -> bool {
    let text = text.strip_prefix('-').unwrap_or(text);
    if text.is_empty() {
        return false;
    }
    if let Some(hex) = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
    {
        return !hex.is_empty() && hex.chars().all(|c| c.is_ascii_hexdigit());
    }
    let mut chars = text.chars().peekable();
    let mut digits = 0;
    while matches!(chars.peek(), Some(c) if c.is_ascii_digit()) {
        digits += 1;
        chars.next();
    }
    if chars.peek() == Some(&'.') {
        chars.next();
        while matches!(chars.peek(), Some(c) if c.is_ascii_digit()) {
            digits += 1;
            chars.next();
        }
    }
    if digits == 0 {
        return false;
    }
    if matches!(chars.peek(), Some('e' | 'E')) {
        chars.next();
        if matches!(chars.peek(), Some('+' | '-')) {
            chars.next();
        }
        let mut exponent = 0;
        while matches!(chars.peek(), Some(c) if c.is_ascii_digit()) {
            exponent += 1;
            chars.next();
        }
        if exponent == 0 {
            return false;
        }
    }
    chars.next().is_none()
}

/// Whether `text` is a `{...}` table whose items are all number literals.
fn is_number_table(text: &str) -> bool {
    let Some(inner) = text
        .strip_prefix('{')
        .and_then(|inner| inner.strip_suffix('}'))
    else {
        return false;
    };
    inner.split(',').all(|item| {
        let item = item.trim();
        item.is_empty() || is_number_literal(item)
    })
}

/// The Luau literal a precheck key text should be spliced as after
/// `return`: numbers and number tables as-is, an already-quoted string
/// as-is, and anything else — a user-supplied string key such as
/// `--precheck-key abc123` — as a quoted string literal. Splicing a
/// string key bare (the old behaviour) made the check return an
/// undefined global (nil), so the payload decrypted to garbage.
fn precheck_literal(text: &str) -> Option<String> {
    let text = text.trim();
    if text.is_empty() {
        return None;
    }
    if is_number_literal(text) || is_number_table(text) || text.starts_with('"') {
        Some(text.to_owned())
    } else {
        Some(quote_luau_string(text))
    }
}

fn precheck_number(node: &Node) -> Option<String> {
    match tag(node) {
        "AstExprConstantNumber" => {
            let value = &node["value"];
            if let Some(number) = value.as_i64() {
                Some(number.to_string())
            } else if let Some(number) = value.as_u64() {
                Some(number.to_string())
            } else {
                let number = value.as_f64()?;
                if number == number.trunc() && number.abs() < 9.3e18 {
                    Some((number as i64).to_string())
                } else {
                    Some(number.to_string())
                }
            }
        }
        "AstExprUnary" if node["op"].as_str() == Some("Minus") => {
            precheck_number(&node["expr"]).map(|text| format!("-{text}"))
        }
        "AstExprGroup" => precheck_number(&node["expr"]),
        _ => None,
    }
}

/// Whether a returned value could be a precheck key (a number or a table of
/// numbers), as opposed to a handler's opcode tuple or text.
fn precheck_return_ok(expr: &Node) -> bool {
    let expr = unwrap(expr, false);
    !matches!(
        tag(expr),
        "AstExprConstantString"
            | "AstExprConstantBool"
            | "AstExprConstantNil"
            | "AstExprFunction"
            | "AstExprVararg"
    )
}

/// All `return` statements of a function, not descending into nested ones.
fn precheck_returns<'a>(node: &'a Node, out: &mut Vec<&'a Node>, root: bool) {
    match node {
        Node::Array(children) => {
            for child in children {
                precheck_returns(child, out, root);
            }
        }
        Node::Object(children) => {
            if !root && tag(node) == "AstExprFunction" {
                return;
            }
            if tag(node) == "AstStatReturn" {
                out.push(node);
            }
            for child in children.values() {
                precheck_returns(child, out, false);
            }
        }
        _ => {}
    }
}

/// Whether any returned expression of `func` reads a global (so the value
/// really comes from the environment, as a check's does).
fn precheck_returns_global(func: &Node) -> bool {
    let mut returns = Vec::new();
    precheck_returns(func, &mut returns, true);
    returns.iter().any(|statement| {
        array(statement, "list").iter().any(|expr| {
            let mut found = false;
            visit(expr, &mut |node| {
                if tag(node) == "AstExprGlobal" {
                    found = true;
                }
                tag(node) != "AstExprFunction"
            });
            found
        })
    })
}

fn precheck_has_global(func: &Node) -> bool {
    let mut found = false;
    visit(func, &mut |node| {
        if tag(node) == "AstExprGlobal" {
            found = true;
        }
        true
    });
    found
}

/// The shape of an inlined precheck function: no parameters (or only a
/// self), reads the environment, and returns one number-ish value.
fn precheck_shape(func: &Node) -> bool {
    if array(func, "args").len() > 1 || func["vararg"].as_bool() == Some(true) {
        return false;
    }
    if body(func).is_empty() || !precheck_has_global(func) {
        return false;
    }
    let mut returns = Vec::new();
    precheck_returns(func, &mut returns, true);
    !returns.is_empty()
        && returns.iter().all(|statement| {
            let list = array(statement, "list");
            list.len() == 1 && precheck_return_ok(&list[0])
        })
}

/// How deep an index chain reaches (`a.b.c` is 2), and whether it roots
/// at a plain local/parameter.
fn chain_depth(node: &Node) -> Option<usize> {
    let mut depth = 0;
    let mut node = unwrap(node, false);
    loop {
        match tag(node) {
            "AstExprIndexName" | "AstExprIndexExpr" => {
                depth += 1;
                node = unwrap(&node["expr"], false);
            }
            "AstExprLocal" => return Some(depth),
            _ => return None,
        }
    }
}

/// The relaxed check shape: like `precheck_shape`, but the environment is
/// read through a table (`self.env.game.PlaceId`) instead of a bare
/// global, as loader-style checks do. Only trusted when a comparison
/// against a constant also evidences the key (see `precheck_edits`).
fn precheck_shape_relaxed(func: &Node) -> bool {
    if array(func, "args").len() > 1 || func["vararg"].as_bool() == Some(true) {
        return false;
    }
    if body(func).is_empty() {
        return false;
    }
    let mut returns = Vec::new();
    precheck_returns(func, &mut returns, true);
    !returns.is_empty()
        && returns.iter().all(|statement| {
            let list = array(statement, "list");
            list.len() == 1 && precheck_return_ok(&list[0])
        })
        && returns.iter().any(|statement| {
            array(statement, "list")
                .first()
                .is_some_and(|expr| chain_depth(expr).is_some_and(|depth| depth >= 2))
        })
}

/// The key of a table item as text, and whether it indexes by string.
fn precheck_key(item: &Node) -> Option<(String, bool)> {
    let key = &item["key"];
    match tag(key) {
        "AstExprConstantString" => key["value"].as_str().map(|text| (text.to_owned(), true)),
        "AstExprConstantNumber" => precheck_number(key).map(|text| (text, false)),
        _ => None,
    }
}

/// Where the script starts: the function behind the outermost call
/// (`return setmetatable({...},{}):entry()(...);`, the v14 spelling, or a
/// wrapper's immediately-invoked function). Returns that function (for a
/// table entry, the method's own node) and the table it lives in, if any.
fn precheck_entry<'a>(root: &'a Node) -> Option<(&'a Node, Option<&'a Node>)> {
    fn descend<'a>(expr: &'a Node) -> Option<(&'a Node, Option<&'a Node>)> {
        let mut expr = expr;
        loop {
            if tag(expr) != "AstExprCall" {
                return None;
            }
            let func = &expr["func"];
            match tag(func) {
                "AstExprFunction" => return Some((func, None)),
                "AstExprIndexName" => {
                    let key = func["index"].as_str()?;
                    let base = &func["expr"];
                    let base = unwrap(base, false);
                    let table = match tag(base) {
                        "AstExprTable" => Some(base),
                        "AstExprCall" => array(&base["args"], "").first().or_else(|| {
                            // setmetatable({...}, {}) — the table is argument 0
                            // of the call the index hangs off.
                            let callee = &base["func"];
                            (tag(callee) == "AstExprGlobal")
                                .then(|| array(base, "args").first())
                                .flatten()
                        }),
                        _ => None,
                    };
                    if std::env::var_os("DEOB_PRECHECK_DEBUG").is_some() {
                        eprintln!("[precheck] descend key={key} base={} table={}", tag(base), table.is_some());
                    }
                    if let Some(table) = table {
                        for item in array(table, "items") {
                            if precheck_key(item).is_some_and(|(text, string)| string && text == key)
                                && tag(&item["value"]) == "AstExprFunction"
                            {
                                return Some((&item["value"], Some(table)));
                            }
                        }
                    }
                    return None;
                }
                "AstExprCall" => {
                    expr = func;
                }
                _ => return None,
            }
        }
    }
    // Untouched top-level statements, last first: the entry call is the one
    // the whole script hangs off. (The root block's `body` is the statement
    // array itself, unlike a function's, hence not `body()`.)
    let statements: &[Node] = root["body"].as_array().map_or(&[], Vec::as_slice);
    for statement in statements.iter().rev() {
        let exprs: Vec<&Node> = match tag(statement) {
            "AstStatReturn" => array(statement, "list").iter().collect(),
            "AstStatExpr" => vec![&statement["expr"]],
            _ => Vec::new(),
        };
        for expr in exprs {
            if let Some(found) = descend(expr) {
                return Some(found);
            }
        }
    }
    None
}

/// A call of a candidate check function: where it is, the function around
/// it, and whether that is (inside) the entry function.
struct PrecheckCall<'a> {
    at: Site,
    enclosing: Option<&'a Node>,
    in_entry: bool,
}

fn precheck_calls<'a>(
    root: &'a Node,
    entry: Option<&Node>,
    table_key: Option<&str>,
    local_at: Option<&str>,
    func: &'a Node,
) -> Vec<PrecheckCall<'a>> {
    fn walk<'a>(
        node: &'a Node,
        stack: &mut Vec<&'a Node>,
        entry_loc: Option<&str>,
        table_key: Option<&str>,
        local_at: Option<&str>,
        skip_loc: &str,
        out: &mut Vec<PrecheckCall<'a>>,
    ) {
        match node {
            Node::Array(children) => {
                for child in children {
                    walk(child, stack, entry_loc, table_key, local_at, skip_loc, out);
                }
            }
            Node::Object(children) => {
                let is_func = tag(node) == "AstExprFunction";
                if is_func {
                    stack.push(node);
                }
                let inside_skip = stack
                    .iter()
                    .any(|func| func["location"].as_str() == Some(skip_loc));
                if tag(node) == "AstExprCall" && !inside_skip {
                    let callee = &node["func"];
                    // The table the method hangs off: a local is the norm
                    // (`self:check()`, `T.check()`), but loader code also
                    // calls through field chains and call results.
                    let base_ok = |expr: &Node| {
                        matches!(
                            tag(expr),
                            "AstExprLocal"
                                | "AstExprGlobal"
                                | "AstExprIndexName"
                                | "AstExprIndexExpr"
                                | "AstExprCall"
                        )
                    };
                    let hits = match tag(callee) {
                        "AstExprIndexName" => {
                            table_key == callee["index"].as_str() && base_ok(&callee["expr"])
                        }
                        "AstExprIndexExpr" => {
                            let index = &callee["index"];
                            let key = match tag(index) {
                                "AstExprConstantString" => index["value"].as_str().map(|s| s.to_owned()),
                                _ => precheck_number(index),
                            };
                            table_key.is_some() && key.as_deref() == table_key && base_ok(&callee["expr"])
                        }
                        "AstExprLocal" => {
                            local_at == callee["local"]["location"].as_str()
                        }
                        _ => false,
                    };
                    if hits
                        && let Some(at) = start(node)
                    {
                        let enclosing = stack.last().copied();
                        let in_entry = entry_loc.is_some_and(|entry_loc| {
                            stack
                                .iter()
                                .any(|func| func["location"].as_str() == Some(entry_loc))
                        });
                        out.push(PrecheckCall {
                            at,
                            enclosing,
                            in_entry,
                        });
                    }
                }
                for child in children.values() {
                    walk(child, stack, entry_loc, table_key, local_at, skip_loc, out);
                }
                if is_func {
                    stack.pop();
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(
        root,
        &mut Vec::new(),
        entry.and_then(|node| node["location"].as_str()),
        table_key,
        local_at,
        func["location"].as_str().unwrap_or_default(),
        &mut out,
    );
    out
}

/// The expected key compared against a check's result in `scope`: the call
/// is assigned (or compared directly), and the variable it went to is
/// compared with number literals. A table check compares its items.
fn precheck_expected(scope: &Node, call_at: Site) -> Option<String> {
    fn is_call(node: &Node, at: Site) -> bool {
        tag(node) == "AstExprCall" && start(node) == Some(at)
    }
    fn var_of(node: &Node) -> Option<&str> {
        (tag(node) == "AstExprLocal").then(|| node["local"]["location"].as_str()).flatten()
    }
    // The variable the call's result went to, if it was bound plainly.
    let mut bound: Option<String> = None;
    visit(scope, &mut |node| {
        match tag(node) {
            "AstStatLocal" => {
                let vars = array(node, "vars");
                let values = array(node, "values");
                if vars.len() == 1
                    && values.iter().any(|value| is_call(unwrap(value, false), call_at))
                {
                    bound = vars[0]["location"].as_str().map(str::to_owned);
                }
            }
            "AstStatAssign" => {
                let targets = array(node, "targets");
                let values = array(node, "values");
                if targets.len() == 1
                    && values.len() == 1
                    && is_call(unwrap(&values[0], false), call_at)
                {
                    bound = var_of(&targets[0]).map(str::to_owned);
                }
            }
            _ => {}
        }
        true
    });
    // Numeric and string evidence are tracked separately, first one of
    // each kind wins: with both present (a numeric key comparison plus
    // an unrelated string guard on the same value), the numeric key is
    // authoritative — docs define expected keys as numbers, and a stray
    // string comparison must not override the real key.
    let mut single_number: Option<String> = None;
    let mut single_string: Option<String> = None;
    let mut parts: Vec<(i64, String)> = Vec::new();
    visit(scope, &mut |node| {
        if tag(node) != "AstExprBinary"
            || !matches!(node["op"].as_str(), Some("CompareEq" | "CompareNe"))
        {
            return true;
        }
        let (left, right) = (&node["left"], &node["right"]);
        for (side, other) in [(left, right), (right, left)] {
            // The expected key may be a number or a string constant; the
            // arithmetic solving and per-index assembly below are
            // number-only, so string keys only ever fill `single`.
            let other = unwrap(other, false);
            let (literal, is_string) = match precheck_number(other) {
                Some(text) => (text, false),
                None => match precheck_string_literal(other) {
                    Some(text) => (text, true),
                    None => continue,
                },
            };
            let side = unwrap(side, false);
            let matches_value = |expr: &Node| {
                let expr = unwrap(expr, false);
                is_call(expr, call_at)
                    || matches!((var_of(expr), bound.as_deref()), (Some(var), Some(vars)) if var == vars)
            };
            if matches_value(side) {
                if is_string {
                    single_string.get_or_insert(literal);
                } else {
                    single_number.get_or_insert(literal);
                }
            } else if !is_string
                && matches!(tag(side), "AstExprBinary")
                && matches!(side["op"].as_str(), Some("Add" | "Sub"))
            {
                // `(x - C) == K`, `(C + x) == K`, …: solve for x.
                let (a, b) = (unwrap(&side["left"], false), unwrap(&side["right"], false));
                let known = precheck_number(other)
                    .and_then(|text| text.parse::<f64>().ok());
                let solved = known.and_then(|k| {
                    let const_of = |expr: &Node| {
                        precheck_number(expr).and_then(|text| text.parse::<f64>().ok())
                    };
                    let value = if matches_value(a) {
                        let c = const_of(b)?;
                        if side["op"].as_str() == Some("Add") {
                            k - c
                        } else {
                            k + c
                        }
                    } else if matches_value(b) {
                        let c = const_of(a)?;
                        if side["op"].as_str() == Some("Add") {
                            k - c
                        } else {
                            c - k
                        }
                    } else {
                        return None;
                    };
                    Some(if value == value.trunc() && value.abs() < 9.3e18 {
                        (value as i64).to_string()
                    } else {
                        value.to_string()
                    })
                });
                if let Some(value) = solved {
                    single_number.get_or_insert(value);
                }
            } else if !is_string
                && tag(side) == "AstExprIndexExpr"
                && var_of(&side["expr"]) == bound.as_deref().map(Some).unwrap_or(None)
                && let Some(index) = precheck_number(&side["index"])
                && let Ok(index) = index.parse::<i64>()
            {
                parts.push((index, literal));
            }
        }
        true
    });
    let single = single_number.or(single_string);
    if std::env::var_os("DEOB_PRECHECK_DEBUG").is_some() {
        eprintln!("[precheck] expected scope={:?} call={call_at:?} bound={bound:?} single={single:?} parts={parts:?}", start(scope));
    }
    if let Some(single) = single {
        return Some(single);
    }
    if !parts.is_empty() {
        parts.sort();
        parts.dedup();
        let items: Vec<&str> = parts.iter().map(|(_, text)| text.as_str()).collect();
        return Some(format!("{{{}}}", items.join(",")));
    }
    None
}

/// Finds `LPH_PRECHECK` checks in a loader and the edits that make them
/// return their expected key: from a comparison in the loader when there
/// is one, else from the keys the user supplied (`precheck-key`).
///
/// A check is native code inlined into the loader: a parameterless (or
/// self-only) function in the VM table, or a plain local function, that
/// reads globals, returns one number or table of numbers, and is called
/// from the entry function on the way to decrypting the payload — decrypting
/// with the sandbox's answer instead of the expected one yields garbage,
/// which is how a precheck script otherwise fails. Returns the edits and
/// what was found, patched or not, for reporting.
fn precheck_edits(
    root: &Node,
    keys: &[String],
) -> (Vec<Edit>, Vec<PrecheckInfo>) {
    let (entry_fn, entry_table) = precheck_entry(root).map_or((None, None), |(f, t)| (Some(f), t));
    // Candidates: (function node, table key, declared-name location).
    let mut candidates: Vec<(&Node, Option<String>, Option<String>)> = Vec::new();
    let mut seen: HashSet<&str> = HashSet::new();
    fn consider<'a>(
        func: &'a Node,
        key: Option<String>,
        local_at: Option<String>,
        entry_fn: Option<&Node>,
        candidates: &mut Vec<(&'a Node, Option<String>, Option<String>)>,
        seen: &mut HashSet<&'a str>,
    ) {
        let Some(at) = func["location"].as_str() else {
            return;
        };
        if entry_fn.is_some_and(|entry| entry["location"].as_str() == Some(at)) {
            return;
        }
        if seen.insert(at) {
            candidates.push((func, key, local_at));
        }
    }
    if let Some(table) = entry_table {
        for item in array(table, "items") {
            if tag(&item["value"]) == "AstExprFunction" {
                consider(
                    &item["value"],
                    precheck_key(item).map(|(text, _)| text),
                    None,
                    entry_fn,
                    &mut candidates,
                    &mut seen,
                );
            }
        }
    }
    // Plain functions in the loader outside the entry table (a wrapper's
    // locals), and every function defined in any table: the check may sit
    // in a neighbouring table and still be called by the entry, and the
    // shape and call-site checks below keep helpers out.
    let top_level: &[Node] = root["body"].as_array().map_or(&[], Vec::as_slice);
    for statement in top_level {
        if tag(statement) == "AstStatLocalFunction"
            && tag(&statement["func"]) == "AstExprFunction"
        {
            consider(
                &statement["func"],
                None,
                statement["name"]["location"].as_str().map(str::to_owned),
                entry_fn,
                &mut candidates,
                &mut seen,
            );
        }
        if tag(statement) == "AstStatLocal" {
            for (var, value) in array(statement, "vars")
                .iter()
                .zip(array(statement, "values").iter())
            {
                if tag(value) == "AstExprFunction" {
                    consider(
                        value,
                        None,
                        var["location"].as_str().map(str::to_owned),
                        entry_fn,
                        &mut candidates,
                        &mut seen,
                    );
                }
            }
        }
    }
    visit(root, &mut |node| {
        if tag(node) == "AstExprTable" {
            for item in array(node, "items") {
                if tag(&item["value"]) == "AstExprFunction" {
                    consider(
                        &item["value"],
                        precheck_key(item).map(|(text, _)| text),
                        None,
                        entry_fn,
                        &mut candidates,
                        &mut seen,
                    );
                }
            }
        }
        // Local functions anywhere (a check defined inside the entry
        // function is still a candidate; shape/call/evidence gates
        // below keep ordinary helpers out).
        if tag(node) == "AstStatLocalFunction" && tag(&node["func"]) == "AstExprFunction" {
            consider(
                &node["func"],
                None,
                node["name"]["location"].as_str().map(str::to_owned),
                entry_fn,
                &mut candidates,
                &mut seen,
            );
        }
        if tag(node) == "AstStatLocal" {
            for (var, value) in array(node, "vars")
                .iter()
                .zip(array(node, "values").iter())
            {
                if tag(value) == "AstExprFunction" {
                    consider(
                        value,
                        None,
                        var["location"].as_str().map(str::to_owned),
                        entry_fn,
                        &mut candidates,
                        &mut seen,
                    );
                }
            }
        }
        true
    });
    if std::env::var_os("DEOB_PRECHECK_DEBUG").is_some() {
        eprintln!(
            "[precheck] entry={:?} table={} candidates={}",
            entry_fn.and_then(start),
            entry_table.is_some(),
            candidates.len()
        );
    }
    let mut found: Vec<(Site, &Node, Option<String>)> = Vec::new();
    let debug = std::env::var_os("DEOB_PRECHECK_DEBUG").is_some();
    for &(func, ref key, ref local_at) in &candidates {
        if debug {
            eprintln!(
                "[precheck] candidate at {:?} key={key:?} local={local_at:?} shape={}",
                start(func),
                precheck_shape(func)
            );
        }
        let strict = precheck_shape(func);
        if !strict && !precheck_shape_relaxed(func) {
            continue;
        }
        let calls = precheck_calls(root, entry_fn, key.as_deref(), local_at.as_deref(), func);
        if debug {
            eprintln!("[precheck] calls={} strict={strict}", calls.len());
        }
        if calls.is_empty() || calls.len() > 64 {
            continue;
        }
        // The expected key from a comparison against the result, in the
        // function around a call (or anywhere in the script as a fallback).
        let mut expected = None;
        for call in &calls {
            if let Some(scope) = call.enclosing
                && let Some(text) = precheck_expected(scope, call.at)
            {
                expected = Some(text);
                break;
            }
            if let Some(text) = precheck_expected(root, call.at) {
                expected = Some(text);
                break;
            }
        }
        if expected.is_none() {
            // Without comparison evidence the key comes from the user.
            // The strict shape is trusted anywhere; the relaxed shape
            // (environment read through a table) only when the known
            // entry calls it on the way to the payload — a loader whose
            // check result feeds decryption directly writes no
            // comparison, and helpers that merely look check-like must
            // not be patched on a guess. Without a known entry, only
            // the strict shape is trusted.
            if calls.len() > 8 {
                continue;
            }
            if entry_fn.is_some() {
                if !calls.iter().any(|call| call.in_entry) {
                    continue;
                }
            } else if !strict {
                continue;
            }
        }
        let first = calls.iter().min_by_key(|call| call.at).unwrap();
        let _ = first;
        if start(func).is_some() {
            found.push((first.at, func, expected));
        }
    }
    found.sort_by_key(|(at, _, _)| *at);
    let mut edits = Vec::new();
    let mut infos = Vec::new();
    let mut supplied = keys.iter();
    for (_, func, expected) in found {
        let expected = expected.or_else(|| supplied.next().cloned());
        let Some(at) = start(func) else { continue };
        match expected.and_then(|text| precheck_literal(&text).map(|literal| (text, literal))) {
            Some((text, literal)) => {
                // `do return <key> end;` as the body's first statement:
                // nothing of the check runs, and its result is the expected
                // key. The payload then decrypts as it does for a machine
                // that passes. (The `do` keeps the original statements
                // syntactically reachable: Luau allows nothing after a
                // block's `return`.) The key is spliced through
                // `precheck_literal`: a string key (from the user or a
                // string comparison in the loader) becomes a quoted
                // literal, not a bare identifier.
                let site = body(func)
                    .first()
                    .and_then(start)
                    .or_else(|| end(func).map(|(line, col)| (line, col.saturating_sub(3))));
                if let Some(site) = site {
                    edits.push((site, format!("do return {literal} end;")));
                }
                infos.push(PrecheckInfo {
                    patched: true,
                    expected: Some(text),
                    at,
                });
            }
            _ => infos.push(PrecheckInfo {
                patched: false,
                expected: None,
                at,
            }),
        }
    }
    (edits, infos)
}

pub fn hooks(
    ast: &Path,
    file: &Path,
    source: &[u8],
    plugin: Plugin,
    chunk: Option<&str>,
    precheck_keys: &[String],
) -> Result<Hooked> {
    let run = process::collect(
        Command::new(ast).arg(file),
        Limits {
            hard: Duration::from_secs(120),
            idle: None,
            idle_on_stderr: false,
            forward_stderr: false,
            cancel: None,
            output_bytes: Some(256 * 1024 * 1024),
            memory_kib: 0,
        },
    )?;
    if let Some(reason) = run.interrupted {
        bail!("Luau AST: {reason}");
    }
    if !run.status.success() {
        let diagnostic = latin1(&run.stderr)
            .lines()
            .take(3)
            .collect::<Vec<_>>()
            .join(" | ");
        bail!(
            "not valid Luau: {}",
            run.interrupted.as_deref().unwrap_or(&diagnostic)
        );
    }
    let text = match std::str::from_utf8(&run.stdout) {
        // The parser emits ASCII JSON plus source bytes. Match the original
        // Latin-1 decoding when there are non-ASCII literals.
        Ok(text) if text.is_ascii() => Cow::Borrowed(text),
        _ => Cow::Owned(latin1(&run.stdout)),
    };
    let mut deserializer = serde_json::Deserializer::from_str(&text);
    deserializer.disable_recursion_limit();
    let ast = Node::deserialize(&mut deserializer).context("malformed Luau AST")?;
    let key = chunk
        .map(Cow::Borrowed)
        .unwrap_or_else(|| Cow::Owned(chunk_key(source)));
    let mut collector = Collector {
        factories: Vec::new(),
        chunk: &key,
        v14: plugin == Plugin::V14,
        entries: Vec::new(),
        makers: Vec::new(),
        recorded: HashSet::new(),
        programs: Vec::new(),
        deferred: Vec::new(),
    };
    scopes(
        &ast["root"],
        &mut Vec::new(),
        &mut Vec::new(),
        &mut collector,
    );
    if collector.makers.is_empty() {
        collector.apply_deferred();
    }
    // An interpreter may be made like that too.
    let hooked: HashSet<Site> = collector.makers.iter().map(|(at, _)| *at).collect();
    let factories = collector.factories.into_iter();
    let factories = factories
        .filter(|[(start, _), (end, _)]| !hooked.iter().any(|at| (start..=end).contains(&at)));
    collector.makers.extend(factories.flatten());
    collector.entries.append(&mut collector.makers);
    let (precheck_edit_list, prechecks) = if chunk.is_none() {
        precheck_edits(&ast["root"], precheck_keys)
    } else {
        (Vec::new(), Vec::new())
    };
    collector.entries.extend(precheck_edit_list);
    let hooked_source = apply_edits(source, collector.entries)?;
    if let Ok(path) = std::env::var("DEOB_DUMP_HOOKED") {
        let _ = std::fs::write(&path, &hooked_source);
    }
    Ok(Hooked {
        source: hooked_source,
        programs: collector.programs,
        prechecks,
    })
}

const SPIN: &[u8] = b"__SPIN.n=__SPIN.n+1;if __SPIN.n>=__SPIN.step then __SPIN.f()end;";
static V15_SPIN: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
    r"(?-u:((?:while true do|repeat) (?:[A-Za-z_][A-Za-z0-9_]*\[\d+\]=[A-Za-z_][A-Za-z0-9_]*;\s*)?(?:local )?[A-Za-z_][A-Za-z0-9_]*(?:,[A-Za-z_][A-Za-z0-9_]*)*=(?:[A-Za-z_][A-Za-z0-9_]*,)?\(?[A-Za-z_][A-Za-z0-9_]*\[[A-Za-z_][A-Za-z0-9_]*\]\)?;?)(\s*(?:if|local)\b))",
).unwrap()
});
static V14_SPIN: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
    r"(?-u:\b(?:while true do|repeat) (?:local )?[A-Za-z_]\w*(?:,[A-Za-z_]\w*)*=\s*\(\s*[A-Za-z_]\w*\[[A-Za-z_]\w*\]\s*\)\s*;|\bwhile true do (?:local )?[A-Za-z_]\w*(?:,[A-Za-z_]\w*)*=\s*[A-Za-z_]\w*\[[A-Za-z_]\w*\]\s*;)",
).unwrap()
});

/// The loops of plain functions, which the script has next to its VM. With
/// the guesses of the harness for numbers, one may take forever.
static PLAIN_SPIN: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"(?-u:\bwhile ([^;"'{}]{1,80}?) do\b)"#).unwrap());

pub fn spin(source: Vec<u8>, plugin: Plugin) -> Vec<u8> {
    let output = if plugin == Plugin::V14 {
        V14_SPIN.replace_all(&source, |matched: &Captures| [&matched[0], SPIN].concat())
    } else {
        V15_SPIN.replace_all(&source, |matched: &Captures| {
            let head = &matched[1];
            let semicolon = if head.ends_with(b";") {
                &b""[..]
            } else {
                &b";"[..]
            };
            [head, semicolon, SPIN, &matched[2]].concat()
        })
    };
    let output = if plugin == Plugin::V15 {
        let strings = data::strings(&output);
        let plain = PLAIN_SPIN.replace_all(&output, |matched: &Captures| {
            let at = matched.get(0).map_or(0, |whole| whole.start());
            if &matched[1] == b"true" || is_in(&strings, at) {
                return matched[0].to_vec();
            }
            [&matched[0], b" ", SPIN].concat()
        });
        Cow::Owned(plain.into_owned())
    } else {
        output
    };
    match output {
        Cow::Borrowed(_) => source,
        Cow::Owned(patched) => patched,
    }
}

static ANY_LOOP: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?-u:\b(?:while true do|repeat)\b)").unwrap());

/// Counts the steps of all loops, for a script that did not end: not only
/// those of its VM. It takes time, and code that only computes for long would
/// look endless sooner.
pub fn spin_all(source: &[u8]) -> Vec<u8> {
    let strings = data::strings(source);
    let patched = ANY_LOOP.replace_all(source, |matched: &Captures| {
        let at = matched.get(0).map_or(0, |whole| whole.start());
        if is_in(&strings, at) {
            return matched[0].to_vec();
        }
        [&matched[0], b" ", SPIN].concat()
    });
    patched.into_owned()
}

/// Whether a place is in one of these ranges.
fn is_in(ranges: &[(usize, usize)], at: usize) -> bool {
    let before = ranges.partition_point(|&(from, _)| from <= at);
    before > 0 && at < ranges[before - 1].1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn precheck_keys_splice_as_the_right_literal_kind() {
        // Numbers and number tables splice bare, as before.
        assert_eq!(precheck_literal("0x12345678").as_deref(), Some("0x12345678"));
        assert_eq!(precheck_literal("-42").as_deref(), Some("-42"));
        assert_eq!(precheck_literal("3.5").as_deref(), Some("3.5"));
        assert_eq!(
            precheck_literal("{0x1234, 0x56789, -0x123456}").as_deref(),
            Some("{0x1234, 0x56789, -0x123456}")
        );
        // A string key (--precheck-key <string>) must splice quoted:
        // bare, it would return an undefined global (nil) and the payload
        // would decrypt to garbage.
        assert_eq!(
            precheck_literal("swPgoLiuXISxzwUvwTXxeoXRRuVOiLJN").as_deref(),
            Some("\"swPgoLiuXISxzwUvwTXxeoXRRuVOiLJN\"")
        );
        // An already-quoted literal (recovered from a string comparison
        // in the loader) passes through untouched.
        assert_eq!(precheck_literal("\"abc\"").as_deref(), Some("\"abc\""));
        // Quotes and backslashes in a string key are escaped.
        assert_eq!(
            precheck_literal("a\"b\\c").as_deref(),
            Some("\"a\\\"b\\\\c\"")
        );
        assert_eq!(precheck_literal("").as_deref(), None);
        assert_eq!(precheck_literal("  ").as_deref(), None);
    }

    #[test]
    fn precheck_number_classification() {
        for text in ["0", "123", "-1", "0xDEADBEEF", "1e10", "-2.5e-3", ".5"] {
            assert!(is_number_literal(text), "{text} should be a number");
        }
        for text in ["", "-", "12a", "a12", "0x", "1e", "1.2.3", "+1", "swPgo"] {
            assert!(!is_number_literal(text), "{text} should not be a number");
        }
        assert!(is_number_table("{1,2,3}"));
        assert!(is_number_table("{}"));
        assert!(!is_number_table("{1,\"x\"}"));
        assert!(!is_number_table("1,2,3"));
    }

    #[test]
    fn plain_loops_count_their_steps_and_texts_stay() {
        let source = br#"x="wait while we do it" while a<b do a=a+1 end"#;
        let patched = String::from_utf8(spin(source.to_vec(), Plugin::V15)).unwrap();
        assert!(patched.starts_with(r#"x="wait while we do it" while a<b do __SPIN.n="#));
        assert!(patched.ends_with("end; a=a+1 end"));
    }

    #[test]
    fn all_loops_count_their_steps_after_a_run_that_did_not_end() {
        let source = br#"x="repeat" while true do if a then repeat b()until c end end"#;
        let patched = String::from_utf8(spin_all(source)).unwrap();
        let spin = std::str::from_utf8(SPIN).unwrap();
        assert_eq!(
            patched,
            format!(
                r#"x="repeat" while true do {spin} if a then repeat {spin} b()until c end end"#
            )
        );
    }
}

#[cfg(test)]
mod precheck_tests {
    use super::*;
    use serde_json::json;

    fn func(args: &[&str], body: serde_json::Value) -> Node {
        json!({
            "type": "AstExprFunction",
            "location": "0,0 - 0,40",
            "vararg": false,
            "args": args.iter().map(|name| json!({"name": name, "location": "0,1 - 0,2"})).collect::<Vec<_>>(),
            "body": {"type": "AstStatBlock", "location": "0,3 - 0,39", "body": body},
        })
    }

    #[test]
    fn numbers_cover_signs_and_groups() {
        let neg = json!({"type":"AstExprUnary","op":"Minus","expr":{"type":"AstExprConstantNumber","value":305419896}});
        assert_eq!(precheck_number(&neg).as_deref(), Some("-305419896"));
        let grouped = json!({"type":"AstExprGroup","expr":{"type":"AstExprConstantNumber","value":42}});
        assert_eq!(precheck_number(&grouped).as_deref(), Some("42"));
        let text = json!({"type":"AstExprConstantString","value":"x"});
        assert_eq!(precheck_number(&text), None);
    }

    #[test]
    fn a_check_shape_is_parameterless_and_returns_the_environment() {
        let check = func(&[], json!([{
            "type": "AstStatReturn", "location": "0,4 - 0,38",
            "list": [{"type": "AstExprIndexName", "location": "0,11 - 0,38",
                "expr": {"type": "AstExprGlobal", "global": "game", "location": "0,11 - 0,15"},
                "index": "PlaceId", "indexLocation": "0,16 - 0,23", "op": "."}],
        }]));
        assert!(precheck_shape(&check));
        assert!(precheck_returns_global(&check));

        let with_arg = func(&["self"], json!([{
            "type": "AstStatReturn", "location": "0,4 - 0,38",
            "list": [{"type": "AstExprConstantString", "value": "no", "location": "0,11 - 0,15"}],
        }]));
        assert!(!precheck_shape(&with_arg));
    }

    #[test]
    fn expected_key_prefers_numbers_over_string_guards() {
        // `local k = check()` at column 10, compared against a string
        // guard and a numeric key, in both orders: the numeric key is
        // authoritative either way.
        let local_k = json!({"type": "AstExprLocal",
            "local": {"type": "AstLocal", "name": "k", "location": "0,6 - 0,7"},
            "location": "0,21 - 0,22"});
        let call = json!({"type": "AstExprCall", "location": "0,10 - 0,18",
            "func": {"type": "AstExprGlobal", "global": "check", "location": "0,10 - 0,15"},
            "args": []});
        let bind = json!({"type": "AstStatLocal", "location": "0,0 - 0,20",
            "vars": [{"type": "AstLocal", "name": "k", "location": "0,6 - 0,7"}],
            "values": [call]});
        let compare = |right: serde_json::Value| {
            json!({"type": "AstStatExpr", "location": "0,21 - 0,40",
                "expr": {"type": "AstExprBinary", "op": "CompareEq", "location": "0,21 - 0,40",
                    "left": local_k, "right": right}})
        };
        let string_guard = compare(json!({"type": "AstExprConstantString",
            "value": "swPgo", "location": "0,26 - 0,33"}));
        let numeric_key = compare(json!({"type": "AstExprConstantNumber",
            "value": 305419896, "location": "0,26 - 0,35"}));
        for statements in [
            vec![bind.clone(), string_guard.clone(), numeric_key.clone()],
            vec![bind.clone(), numeric_key.clone(), string_guard.clone()],
        ] {
            let scope: Node = json!({"type": "AstStatBlock", "location": "0,0 - 0,100",
                "body": statements});
            assert_eq!(
                precheck_expected(&scope, (0, 10)).as_deref(),
                Some("305419896")
            );
        }
        // String-only evidence still recovers, as a quoted literal.
        let scope: Node = json!({"type": "AstStatBlock", "location": "0,0 - 0,100",
            "body": [bind, string_guard]});
        assert_eq!(
            precheck_expected(&scope, (0, 10)).as_deref(),
            Some("\"swPgo\"")
        );
    }
}
