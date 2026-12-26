//! Why a script gave nothing to lift, in words for the user.

use crate::data;
use crate::devirt::Nothing;
use regex::bytes::Regex;
use std::collections::HashSet;
use std::sync::LazyLock;

/// A VM that gets what the script got as its arguments: `}):mT(...)`.
static ARGUMENTS: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?-u)[:.]\w+\(\.\.\.\)\s*;?\s*$").unwrap());
/// The bytecode writes frequent groups of five characters as one.
static SHORTHAND: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"(?s-u)\[(?:"(?:\\(.)|([^"\\]))"|'(?:\\(.)|([^'\\]))')\]=(?:"(?:\\.|[^"\\]){5}"|'(?:\\.|[^'\\]){5}')"#)
        .unwrap()
});

/// No bytecode is shorter than this.
const LEAST_DATA: usize = 1024;

/// How many characters a bytecode string has left over when it is read in
/// groups of five.
fn left_over(source: &[u8]) -> Option<usize> {
    let strings = data::literals(source).into_iter();
    let text = strings
        .map(|(from, to)| data::content(&source[from..to]))
        .filter(|text| text.starts_with(b"LPH") && text.len() >= LEAST_DATA)
        .max_by_key(|text| text.len())?;
    let short: HashSet<u8> = SHORTHAND
        .captures_iter(source)
        .filter_map(|found| (1..=4).find_map(|group| Some(found.get(group)?.as_bytes()[0])))
        .collect();
    // (without them it is another format)
    if short.is_empty() {
        return None;
    }
    let text = &text[4..];
    let groups = text.iter().filter(|byte| short.contains(byte)).count();
    Some((text.len() + 4 * groups) % 5)
}

fn has_data(source: &[u8]) -> bool {
    let mut strings = data::literals(source).into_iter();
    strings.any(|(from, to)| to - from >= LEAST_DATA)
}

/// `status` is how the script's run ended.
pub fn explain(source: &[u8], nothing: Nothing, status: Option<&str>) -> Option<String> {
    if nothing == Nothing::NoInterpreter {
        return Some(
            "No Luraph VM was found in this script: another obfuscator may have made it, \
             with Luraph's header on top"
                .to_owned(),
        );
    }
    if left_over(source).is_some_and(|count| count > 0) {
        return Some(
            "The file is damaged: characters of its bytecode are missing or were added".to_owned(),
        );
    }
    if ARGUMENTS.is_match(source) && !has_data(source) {
        return Some(
            "This file is only an interpreter: its bytecode is not in it, \
             the script that loads it passes it as an argument"
                .to_owned(),
        );
    }
    let error = status?.trim().strip_prefix("script error: ")?;
    Some(format!(
        "The script stopped before its VM ran any of its code: {error}"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn why(source: &str, status: &str) -> String {
        explain(source.as_bytes(), Nothing::NoFunctions, Some(status)).unwrap()
    }

    #[test]
    fn tells_a_damaged_script() {
        let script = |length: usize| {
            let data = "a".repeat(length);
            format!(
                "return setmetatable({{a={{[\"!\"]=\"zzzz\\\\\",['\\'']='01234'}},b=[=[LPH-{data}!']=]}},{{}}):c()(...)"
            )
        };
        let status = " script error: Script:4: buffer access out of bounds";
        assert!(why(&script(2001), status).contains("damaged"));
        assert_eq!(
            why(&script(2000), status),
            "The script stopped before its VM ran any of its code: \
             Script:4: buffer access out of bounds"
        );
    }

    #[test]
    fn tells_an_interpreter_without_bytecode() {
        let status = " script error: Script:5: invalid argument #1 to 'readu8'";
        let script = "return setmetatable({[1]=buffer.readu8},{}):mT(...);\n";
        assert!(why(script, status).contains("only an interpreter"));
        let data = format!(
            "return setmetatable({{\"{}\"}},{{}}):mT(...)",
            "a".repeat(3000)
        );
        assert!(why(&data, status).contains("stopped before"));
    }
}
