//! Some scripts carry megabytes of data in a string, and the code that uses it
//! may be there many times. Each such string is written once, on top.

use std::collections::HashMap;

const LEAST: usize = 4096;
const NOTE: &str = "-- Data of the script that its code uses in several places.\n";
const NAME: &str = "embedded_data";

/// The end of a `[[...]]` or `[=[...]=]` that starts here, if one does.
fn long_end(text: &[u8], start: usize) -> Option<usize> {
    let level = text[start + 1..].iter().take_while(|&&b| b == b'=').count();
    if text.get(start + 1 + level) != Some(&b'[') {
        return None;
    }
    let close: Vec<u8> = [&b"]"[..], &vec![b'='; level], b"]"].concat();
    let from = start + level + 2;
    let found = text[from..]
        .windows(close.len())
        .position(|part| part == close);
    Some(found.map_or(text.len(), |at| from + at + close.len()))
}

/// Where the quoted strings of a source are, with their quotes.
pub fn strings(text: &[u8]) -> Vec<(usize, usize)> {
    let mut found = literals(text);
    found.retain(|(from, _)| text[*from] != b'[');
    found
}

/// What is between the quotes or brackets of a string.
pub fn content(literal: &[u8]) -> &[u8] {
    let level = match literal.first() {
        Some(b'[') => 1 + literal[1..].iter().take_while(|&&b| b == b'=').count(),
        _ => 0,
    };
    let end = literal.len().saturating_sub(level + 1);
    literal.get(level + 1..end).unwrap_or_default()
}

/// The same with the strings in long brackets.
pub fn literals(text: &[u8]) -> Vec<(usize, usize)> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < text.len() {
        match text[at] {
            quote @ (b'"' | b'\'' | b'`') => {
                let start = at;
                at += 1;
                while at < text.len() && text[at] != quote {
                    at += if text[at] == b'\\' { 2 } else { 1 };
                }
                at = (at + 1).min(text.len());
                if quote != b'`' {
                    found.push((start, at));
                }
            }
            b'-' if text.get(at + 1) == Some(&b'-') => {
                at += 2;
                let long = (text.get(at) == Some(&b'[')).then(|| long_end(text, at));
                at = long.flatten().unwrap_or_else(|| {
                    let line = text[at..].iter().position(|&byte| byte == b'\n');
                    line.map_or(text.len(), |length| at + length)
                });
            }
            b'[' => match long_end(text, at) {
                Some(end) => {
                    found.push((at, end));
                    at = end;
                }
                None => at += 1,
            },
            _ => at += 1,
        }
    }
    found
}

/// The source with its large repeated strings by name, and the lines that
/// define them.
pub fn share(source: &str) -> Option<(String, String)> {
    if source.contains(NAME) {
        return None;
    }
    let mut large = strings(source.as_bytes());
    large.retain(|(from, to)| to - from >= LEAST);
    let mut count: HashMap<&str, usize> = HashMap::new();
    for &(from, to) in &large {
        *count.entry(&source[from..to]).or_default() += 1;
    }
    let mut names: HashMap<&str, String> = HashMap::new();
    let mut header = String::new();
    let mut rest = String::new();
    let mut done = 0;
    for (from, to) in large {
        let text = &source[from..to];
        if count[text] < 2 {
            continue;
        }
        let number = names.len() + 1;
        let name = names.entry(text).or_insert_with(|| {
            let name = format!("{NAME}[{number}]");
            header.push_str(if number == 1 { "" } else { ", " });
            header.push_str(text);
            name
        });
        rest.push_str(&source[done..from]);
        // `f"..."` calls too.
        let is_call = source[..from]
            .trim_end_matches([' ', '\t'])
            .ends_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | ')' | ']'))
            && !ends_with_word(&source[..from]);
        rest.push_str(&if is_call {
            format!("({name})")
        } else {
            name.clone()
        });
        done = to;
    }
    if names.is_empty() {
        return None;
    }
    rest.push_str(&source[done..]);
    Some((format!("{NOTE}local {NAME} = {{ {header} }}\n\n"), rest))
}

/// A keyword that an expression may follow.
fn ends_with_word(before: &str) -> bool {
    let before = before.trim_end_matches([' ', '\t']);
    let start = before
        .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
        .map_or(0, |at| at + 1);
    let words = [
        "return", "and", "or", "not", "in", "if", "then", "else", "elseif", "until", "while",
    ];
    words.contains(&&before[start..])
}

/// Takes the lines that `share` wrote out of a source.
pub fn split(source: &str) -> (String, String) {
    if let Some(from) = source.find(NOTE) {
        let line = from + NOTE.len();
        if let Some(length) = source[line..].find('\n') {
            let mut to = line + length + 1;
            if source[to..].starts_with('\n') {
                to += 1;
            }
            let rest = [&source[..from], &source[to..]].concat();
            return (source[from..to].to_owned(), rest);
        }
    }
    (String::new(), source.to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn writes_large_repeated_strings_once() {
        let data = format!("\"{}\\\"\"", "a".repeat(LEAST));
        let source = format!(
            "-- \"it's\nlocal a = f({data}, 'b')\nlocal b = [[\"]] .. {data}\nreturn {data}\n"
        );
        let (header, rest) = share(&source).unwrap();
        assert_eq!(
            rest,
            "-- \"it's\nlocal a = f(embedded_data[1], 'b')\n\
             local b = [[\"]] .. embedded_data[1]\nreturn embedded_data[1]\n"
        );
        assert_eq!(
            header,
            format!("{NOTE}local embedded_data = {{ {data} }}\n\n")
        );
        assert_eq!(split(&[&header[..], &rest].concat()), (header, rest));
        assert!(share(&format!("return {data}")).is_none());
    }

    #[test]
    fn finds_all_strings() {
        let source = b"f('a\\'', [=[b]]c]=]) -- 'd' [[e]]\nt[1] = \"g\"";
        let found: Vec<_> = literals(source)
            .into_iter()
            .map(|(from, to)| content(&source[from..to]))
            .collect();
        assert_eq!(found, [&b"a\\'"[..], b"b]]c", b"g"]);
        assert_eq!(strings(source).len(), 2);
    }

    #[test]
    fn keeps_calls_without_parentheses() {
        let data = format!("\"{}\"", "a".repeat(LEAST));
        let (_, rest) = share(&format!("f{data} g{data}")).unwrap();
        assert_eq!(rest, "f(embedded_data[1]) g(embedded_data[1])");
    }
}
