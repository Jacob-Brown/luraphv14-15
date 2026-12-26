//! Undoes a formatter on Luraph v15.2 scripts.
//!
//! v15.2 makes code fail under `pcall` in several places and compares the line
//! numbers in the messages (see `src/runtime/15.2_antiformat.lua`): in a file
//! as Luraph wrote it, all code is on one line. Once a formatter has spread it
//! out the numbers differ and the script freezes. Replacing `pcall` hides
//! that, but v15.2 also notices a `pcall` that is not the real one; with the
//! code back on one line there is nothing to notice.

/// The line that the code starts on under Luraph's header.
const HEADER_LINES: &[u8] = b"\n\n";

/// The length of `[[`, `[=[`, ... at the start of `text`, with its level.
fn long_bracket(text: &[u8]) -> Option<(usize, usize)> {
    let level = text.get(1..)?.iter().take_while(|&&c| c == b'=').count();
    (text[0] == b'[' && text.get(level + 1) == Some(&b'[')).then_some((level + 2, level))
}

/// Where a long string or comment that opens at the start of `text` ends.
fn long_end(text: &[u8]) -> Option<usize> {
    let (open, level) = long_bracket(text)?;
    let close = [b"]".as_slice(), &b"=".repeat(level), b"]"].concat();
    let found = text[open..].windows(close.len()).position(|w| w == close);
    Some(found.map_or(text.len(), |at| open + at + close.len()))
}

/// Copies the quoted string at the start of `text` without its line breaks.
fn quoted(text: &[u8], output: &mut Vec<u8>) -> usize {
    let quote = text[0];
    output.push(quote);
    let mut at = 1;
    while let Some(&c) = text.get(at) {
        at += 1;
        if c != b'\\' {
            output.push(c);
            if c == quote {
                break;
            }
            continue;
        }
        let Some(&escaped) = text.get(at) else { break };
        at += 1;
        match escaped {
            b'z' => {
                at += text[at..]
                    .iter()
                    .take_while(|c| c.is_ascii_whitespace())
                    .count();
                // `"\1\z 2"` is not `"\12"`.
                if text.get(at).is_some_and(u8::is_ascii_digit) {
                    output.extend_from_slice(b"\\z");
                }
            }
            b'\r' | b'\n' => {
                if escaped == b'\r' && text.get(at) == Some(&b'\n') {
                    at += 1;
                }
                output.extend_from_slice(b"\\n");
            }
            _ => output.extend_from_slice(&[b'\\', escaped]),
        }
    }
    at
}

/// The script with all its code on one line, or nothing if it already is.
pub fn one_line(source: &[u8]) -> Option<Vec<u8>> {
    let mut code = Vec::with_capacity(source.len());
    let mut header = None;
    let mut broken = false;
    let mut at = 0;
    while at < source.len() {
        let rest = &source[at..];
        match rest[0] {
            c if c.is_ascii_whitespace() => {
                let blank = rest.iter().take_while(|c| c.is_ascii_whitespace()).count();
                let at_end = blank == rest.len();
                broken |= !code.is_empty() && !at_end && rest[..blank].contains(&b'\n');
                if !code.is_empty() && !at_end {
                    code.push(b' ');
                }
                at += blank;
            }
            b'-' if rest.starts_with(b"--") => {
                let length = long_end(&rest[2..]).map_or_else(
                    || rest.iter().position(|&c| c == b'\n').unwrap_or(rest.len()),
                    |end| end + 2,
                );
                let comment = &rest[..length];
                if code.is_empty() {
                    header.get_or_insert(comment);
                } else {
                    broken |= comment.contains(&b'\n');
                    code.push(b' ');
                }
                at += length;
            }
            b'"' | b'\'' | b'`' => {
                let length = quoted(rest, &mut code);
                broken |= rest[..length].contains(&b'\n');
                at += length;
            }
            c => {
                let length = long_end(rest).unwrap_or(1);
                match length {
                    1 => code.push(c),
                    _ => code.extend_from_slice(&rest[..length]),
                }
                at += length;
            }
        }
    }
    if !broken {
        return None;
    }
    let mut output = Vec::with_capacity(code.len() + 128);
    if let Some(header) = header {
        output.extend_from_slice(header.trim_ascii_end());
        output.extend_from_slice(HEADER_LINES);
    }
    output.append(&mut code);
    Some(output)
}

#[cfg(test)]
mod tests {
    use super::one_line;

    fn joined(source: &str) -> Option<String> {
        one_line(source.as_bytes()).map(|text| String::from_utf8(text).unwrap())
    }

    #[test]
    fn a_script_as_luraph_wrote_it_stays() {
        assert_eq!(joined("-- header\n\nreturn f({a=1}):b()(...);\n"), None);
        assert_eq!(joined("return 1"), None);
    }

    #[test]
    fn code_goes_on_the_third_line() {
        assert_eq!(
            joined("-- header\r\n\r\nreturn f({\r\n\ta = 1, -- one\r\n})\r\n").unwrap(),
            "-- header\n\nreturn f({ a = 1,   })"
        );
        assert_eq!(
            joined("-- header\nlocal a = 1 --[[ x\ny ]]\nlocal b = a - -1").unwrap(),
            "-- header\n\nlocal a = 1   local b = a - -1"
        );
    }

    #[test]
    fn strings_keep_what_they_hold() {
        assert_eq!(
            joined("a = 'x -- y\\\nz\\'' b = [=[ 1\n--]] ]=]\nc = \"q\\z\n   r\"").unwrap(),
            "a = 'x -- y\\nz\\'' b = [=[ 1\n--]] ]=] c = \"qr\""
        );
        assert_eq!(joined("a = '\\1\\z\n 2'").unwrap(), "a = '\\1\\z2'");
    }
}
