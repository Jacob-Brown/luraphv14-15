//! Lays out the functions that a script keeps as plain Luau: they come as
//! minified text, with everything on one line.

use crate::textpass::{Site, list, location, span, tag, walk};
use serde_json::Value as Node;
use std::collections::HashMap;

/// The parts of a line of code, as byte ranges.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Word,
    /// `=`, `+`, `and`, ...
    Operator,
    Other,
}

struct Token {
    from: usize,
    to: usize,
    kind: Kind,
}

const OPERATORS: [&str; 24] = [
    "..=", "//=", "...", "==", "~=", "<=", ">=", "+=", "-=", "*=", "/=", "%=", "^=", "..", "//",
    "::", "->", "+", "*", "/", "%", "^", "<", ">",
];

/// Keywords that an operand follows.
const BEFORE_OPERAND: [&str; 12] = [
    "and", "or", "not", "return", "if", "elseif", "while", "until", "in", "then", "else", "do",
];

fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_' || byte >= 128
}

/// The length of `[==[ ... ]==]`, if the text starts with one.
fn long_bracket(text: &str) -> Option<usize> {
    let level = text[1..].bytes().take_while(|&byte| byte == b'=').count();
    if text.as_bytes().get(level + 1) != Some(&b'[') {
        return None;
    }
    let close = format!("]{}]", "=".repeat(level));
    text.find(&close).map(|at| at + close.len())
}

fn string(text: &str) -> usize {
    let quote = text.as_bytes()[0];
    let mut is_escaped = false;
    for (at, byte) in text.bytes().enumerate().skip(1) {
        match byte {
            _ if is_escaped => is_escaped = false,
            b'\\' => is_escaped = true,
            _ if byte == quote => return at + 1,
            _ => {}
        }
    }
    text.len()
}

fn number(text: &str) -> usize {
    let bytes = text.as_bytes();
    let is_hex = text.starts_with("0x") || text.starts_with("0X");
    let mut at = 1;
    while let Some(&byte) = bytes.get(at) {
        let is_sign =
            matches!(byte, b'+' | b'-') && !is_hex && matches!(bytes[at - 1], b'e' | b'E');
        if !(is_word(byte) || byte == b'.' || is_sign) {
            break;
        }
        at += 1;
    }
    at
}

/// `None` if there is a comment: those stay as they are.
fn tokens(line: &str, from: usize, to: usize) -> Option<Vec<Token>> {
    let mut found = Vec::new();
    let mut at = from;
    while at < to {
        let rest = &line[at..to];
        let bytes = rest.as_bytes();
        let digit = |index: usize| bytes.get(index).is_some_and(u8::is_ascii_digit);
        let (length, kind) = match bytes[0] {
            b' ' | b'\t' | b'\r' | b'\n' => {
                at += 1;
                continue;
            }
            _ if rest.starts_with("--") => return None,
            b'"' | b'\'' | b'`' => (string(rest), Kind::Word),
            b'[' if long_bracket(rest).is_some() => (long_bracket(rest)?, Kind::Word),
            b'.' if digit(1) => (number(rest), Kind::Word),
            b'0'..=b'9' => (number(rest), Kind::Word),
            byte if is_word(byte) => {
                let length = bytes.iter().take_while(|&&byte| is_word(byte)).count();
                (length, Kind::Word)
            }
            b'-' if bytes.get(1).is_none_or(|next| !matches!(next, b'=' | b'>')) => {
                let is_binary = found.last().is_some_and(|last: &Token| {
                    let text = &line[last.from..last.to];
                    match last.kind {
                        Kind::Word => !BEFORE_OPERAND.contains(&text),
                        Kind::Operator => false,
                        Kind::Other => matches!(text, ")" | "]" | "}" | "..."),
                    }
                });
                (
                    1,
                    if is_binary {
                        Kind::Operator
                    } else {
                        Kind::Other
                    },
                )
            }
            b'=' if bytes.get(1) != Some(&b'=') => (1, Kind::Operator),
            _ => match OPERATORS.iter().find(|name| rest.starts_with(**name)) {
                Some(&"...") => (3, Kind::Word),
                Some(name) => (name.len(), Kind::Operator),
                None => (1, Kind::Other),
            },
        };
        found.push(Token {
            from: at,
            to: at + length,
            kind,
        });
        at += length;
    }
    Some(found)
}

fn is_spaced(before: &str, kind: Kind, after: &str, next: Kind) -> bool {
    if kind == Kind::Operator || next == Kind::Operator {
        return true;
    }
    match (before, after) {
        // `--` starts a comment, and `[[` a string.
        ("-", "-") => true,
        ("[", _) if after.starts_with('[') => true,
        (_, "," | ";" | ")" | "]" | "." | ":") | ("(" | "[" | "." | ":" | "#" | "-", _) => false,
        ("{", "}") => false,
        ("{", _) | (_, "}") | ("," | ";", _) => true,
        (_, "(") => BEFORE_OPERAND.contains(&before) || matches!(before, "local" | ","),
        (_, "[") => BEFORE_OPERAND.contains(&before),
        _ => true,
    }
}

/// Where new lines start, by place, and how deep they are: `found` for the
/// statements, `ends` after the last one of each block.
fn blocks(
    node: &Node,
    depth: usize,
    found: &mut HashMap<Site, usize>,
    ends: &mut Vec<(Site, usize)>,
) {
    match node {
        Node::Object(fields) => {
            let mut depth = depth;
            if tag(node) == "AstStatBlock" {
                for statement in list(node, "body") {
                    found.insert(span(location(statement)).0, depth + 1);
                }
                if let Some(last) = list(node, "body").last() {
                    ends.push((span(location(last)).1, depth));
                }
                depth += 1;
            }
            for value in fields.values() {
                blocks(value, depth, found, ends);
            }
        }
        Node::Array(values) => {
            for value in values {
                blocks(value, depth, found, ends);
            }
        }
        _ => {}
    }
}

fn lay_out(line: &str, function: &Node, from: usize, to: usize) -> Option<String> {
    let base = line.bytes().take_while(|&byte| byte == b'\t').count();
    let mut starts = HashMap::new();
    let mut ends = Vec::new();
    blocks(&function["body"], base, &mut starts, &mut ends);
    let starts: HashMap<usize, usize> = starts
        .into_iter()
        .map(|((_, column), depth)| (column, depth))
        .collect();
    let tokens = tokens(line, from, to)?;
    let text = |token: &Token| &line[token.from..token.to];
    // What closes a block is the first thing after its last statement.
    let mut closers = HashMap::new();
    for ((_, column), depth) in ends {
        let index = tokens.partition_point(|token| token.from < column);
        let closer = tokens[index..].iter().find(|token| text(token) != ";")?;
        closers.insert(closer.from, depth);
    }
    let mut out = String::new();
    let mut before: Option<&Token> = None;
    for (index, token) in tokens.iter().enumerate() {
        let depth = starts.get(&token.from).or_else(|| closers.get(&token.from));
        if text(token) == ";" {
            let next = tokens.get(index + 1);
            let is_end = next.is_none_or(|next| {
                starts.contains_key(&next.from)
                    || closers.contains_key(&next.from)
                    || text(next) == ";"
            });
            // `a = b; (c)()` needs it.
            if is_end && next.is_none_or(|next| text(next) != "(") {
                continue;
            }
        }
        match (depth, before) {
            (Some(&depth), _) => {
                out.push('\n');
                out.extend(std::iter::repeat_n('\t', depth));
            }
            (None, Some(last)) if is_spaced(text(last), last.kind, text(token), token.kind) => {
                out.push(' ');
            }
            _ => {}
        }
        out.push_str(text(token));
        before = Some(token);
    }
    Some(out)
}

/// The source with one statement on each line of the functions that had
/// all theirs on one.
pub fn unfold(source: &str, root: &Node) -> Option<String> {
    let mut found = Vec::new();
    walk(root, &mut |node| {
        let Some(first) = list(&node["body"], "body").first() else {
            return;
        };
        if tag(node) != "AstExprFunction" {
            return;
        }
        let (start, end) = span(location(node));
        let is_inside = found
            .iter()
            .any(|&(_, (first, last)): &(&Node, (Site, Site))| first <= start && end <= last);
        if start.0 == end.0 && span(location(first)).0.0 == start.0 && !is_inside {
            found.push((node, (start, end)));
        }
    });
    if found.is_empty() {
        return None;
    }
    found.sort_by_key(|(_, (start, _))| *start);
    let mut lines: Vec<String> = source.split('\n').map(str::to_owned).collect();
    for (function, ((line, from), (_, to))) in found.into_iter().rev() {
        let line = lines.get_mut(line)?;
        if let Some(new) = lay_out(line, function, from, to) {
            line.replace_range(from..to, &new);
        }
    }
    Some(lines.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spaced(line: &str) -> String {
        let tokens = tokens(line, 0, line.len()).unwrap();
        let mut out = String::new();
        for (index, token) in tokens.iter().enumerate() {
            if let Some(last) = index.checked_sub(1).map(|index| &tokens[index]) {
                let (a, b) = (&line[last.from..last.to], &line[token.from..token.to]);
                if is_spaced(a, last.kind, b, token.kind) {
                    out.push(' ');
                }
            }
            out.push_str(&line[token.from..token.to]);
        }
        out
    }

    #[test]
    fn spaces_like_the_rest_of_the_output() {
        for (from, to) in [
            ("i,z,s=d+L,-P*2,{}", "i, z, s = d + L, -P * 2, {}"),
            ("if(i*z+s)%5==0 then", "if (i * z + s) % 5 == 0 then"),
            ("return-1,#a-1,not b", "return -1, #a - 1, not b"),
            (
                "a.b:c('x -- y',[[d]])[1](...)",
                "a.b:c('x -- y', [[d]])[1](...)",
            ),
            (
                "local t={1e-5,[2]=3;x=a..b}",
                "local t = { 1e-5, [2] = 3; x = a .. b }",
            ),
            ("a-=b//2 ..'c'", "a -= b // 2 .. 'c'"),
            ("a=- -b- -c", "a = - -b - -c"),
            ("a=b[ [[c]] ]", "a = b[ [[c]]]"),
        ] {
            assert_eq!(spaced(from), to);
        }
        assert!(tokens("a() -- b", 0, 8).is_none());
    }
}
