use regex::bytes::Regex;
use std::borrow::Cow;
use std::sync::LazyLock;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Plugin {
    V14,
    V15,
    Luarmor,
    Generic,
}

/// The shape the obfuscated file has, independent of the version in its
/// header. Luraph shipped three loaders:
///
/// * `Wrapper`: a small native decoder decompresses a payload and
///   `loadstring`s a whole second script (the VM). Used by v14.7-v15.0
///   builds with the legacy loader. The inner script's own shape decides
///   which engine lifts it; the header version decides that here.
/// * `Retmeta`: `return ({...methods...}):entry()(...);`, the v14 VM
///   (v14.7, v14.8, v14.9). Handlers are methods taking the VM table as
///   their first argument (`self`).
/// * `Setmeta`: `return setmetatable ({...}, {}):entry()(...);`, the v15 VM
///   (v15.0, v15.1, v15.2). Handlers are plain functions returning
///   `(next_state, ...)` tuples.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Default)]
pub enum Format {
    Wrapper,
    Retmeta,
    Setmeta,
    #[default]
    Unknown,
}

impl Format {
    pub fn name(self) -> &'static str {
        match self {
            Self::Wrapper => "loadstring wrapper",
            Self::Retmeta => "v14 VM object (return({...}):entry())",
            Self::Setmeta => "v15 VM object (setmetatable)",
            Self::Unknown => "unknown shape",
        }
    }
}

/// Everything detection knows about a source.
#[derive(Clone, Debug)]
pub struct Detected {
    pub plugin: Plugin,
    pub format: Format,
    /// The exact version from the header, e.g. `v14.9`. Without a header it
    /// is the default for the shape (`v15.1` for a v15 VM, as before).
    pub version: String,
    pub confidence: f64,
}

impl Plugin {
    pub fn from_argument(name: &str) -> Option<Self> {
        // Accept the plain names and any `luraph_v14.9` / `luraph_v15.0`
        // style spelling: forcing a minor version only forces its engine.
        let major = |prefix: &str| {
            name.strip_prefix(prefix)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        if major("luraph_v14") || name == "v14" {
            Some(Self::V14)
        } else if major("luraph_v15") || name == "v15" {
            Some(Self::V15)
        } else if name == "luarmor_client" {
            Some(Self::Luarmor)
        } else {
            None
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::V14 => "luraph_v14",
            Self::V15 => "luraph_v15",
            Self::Luarmor => "luarmor_client",
            Self::Generic => "generic",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::V14 => "Luraph v14.x",
            Self::V15 => "Luraph v15",
            Self::Luarmor => "Luarmor whitelist client (loader; payload not devirtualizable)",
            Self::Generic => "unknown obfuscator (behaviour trace only)",
        }
    }
}

static HEADER: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"This file was protected using Luraph Obfuscator v([0-9]+)(?:\.([0-9]+))?").unwrap());
static FUSED_HEADER: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"--[ \t]*This file was protected using Luraph Obfuscator v[0-9.]+[ \t]*\[https?://lura\.ph/?\]").unwrap()
});
static SETMETA_SHAPE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?-u:return\s*\(?\s*setmetatable\s*\(\s*\{)").unwrap()
});
static RETMETA_SHAPE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?-u:return\s*\(\s*\{)").unwrap()
});
static WRAPPER_SHAPE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?-u:return\s*\(\s*function\s*\()").unwrap()
});
static VM_SHAPE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?-u:\[[0-9]+\]=(bit32|buffer|string|table|math)\.\w+)").unwrap()
});
static LUARMOR: LazyLock<regex::bytes::RegexSet> = LazyLock::new(|| {
    regex::bytes::RegexSet::new([
        r"(?i:luarmor\.net|Luarmor)",
        r"\bluraph_runtime1\s*\(",
        r#"GetTutorialState\(\s*"nil\s+nil\s+"#,
        r"getfenv\(\)\s*\[\s*tbl\w+\s*\]\s*=",
        r#"writefile\(\s*"luarmor-error-log\.txt""#,
        r"[a-z]{1,3}[0-9]-roblox-auth\.luarmor\.net",
        r"ce_like_loadstring_fn",
        r#"Kick\(\s*"\[Luarmor\]"#,
    ])
    .unwrap()
});

fn head(source: &[u8], limit: usize) -> &[u8] {
    &source[..source.len().min(limit)]
}

fn tail(source: &[u8], limit: usize) -> &[u8] {
    let start = source.len().saturating_sub(limit);
    &source[start..]
}

fn contains(source: &[u8], needle: &[u8]) -> bool {
    // memchr-fast enough via windows for the short needles used here; the
    // haystacks are bounded heads/tails except where noted.
    source.windows(needle.len()).any(|part| part == needle)
}

/// The loader shape at the start of the file, whatever the header says.
pub fn format_of(source: &[u8]) -> Format {
    let start = head(source, 4096);
    if SETMETA_SHAPE.is_match(start) {
        return Format::Setmeta;
    }
    if RETMETA_SHAPE.is_match(start) {
        return Format::Retmeta;
    }
    if WRAPPER_SHAPE.is_match(start) {
        let tail = tail(source, 4000);
        let decompression_error = contains(tail, b"Luraph decompression error")
            || contains(tail, b"does your environment support load/loadstring")
            || contains(tail, b"LPH}");
        if decompression_error || HEADER.is_match(head(source, 500)) {
            return Format::Wrapper;
        }
    }
    Format::Unknown
}

/// `(major, minor)` from the Luraph header, if there is one near the top.
fn header_version(source: &[u8]) -> Option<(u64, Option<u64>)> {
    let found = HEADER.captures(head(source, 500))?;
    let major = std::str::from_utf8(&found[1]).ok()?.parse().ok()?;
    let minor = found
        .get(2)
        .and_then(|m| std::str::from_utf8(m.as_bytes()).ok())
        .and_then(|text| text.parse().ok());
    Some((major, minor))
}

/// The version shown to the user. With a header it is exact (`v14.7` ...
/// `v15.2`); without one it counts as the shape's usual version.
pub fn version(plugin: Plugin, source: &[u8]) -> String {
    version_of(plugin, format_of(source), source)
}

fn version_of(plugin: Plugin, _format: Format, source: &[u8]) -> String {
    if let Some((major, minor)) = header_version(source) {
        return match minor {
            Some(minor) => format!("v{major}.{minor}"),
            None => format!("v{major}"),
        };
    }
    match plugin {
        Plugin::V14 => "v14".to_owned(),
        Plugin::V15 => "v15.1".to_owned(),
        Plugin::Luarmor => "Luarmor".to_owned(),
        Plugin::Generic => "unknown".to_owned(),
    }
}

/// The exact version string from the header (`v15.0`, `v14.9`, ...),
/// if there is one near the top. Unlike [`version`], a missing header
/// is `None` here rather than the shape's default version — the
/// per-version binaries decide acceptance from this.
pub fn exact_header_version(source: &[u8]) -> Option<String> {
    header_version(source).map(|(major, minor)| match minor {
        Some(minor) => format!("v{major}.{minor}"),
        None => format!("v{major}"),
    })
}

#[allow(dead_code)]
pub fn detect(source: &[u8]) -> (Plugin, f64) {
    let found = detect_full(source);
    (found.plugin, found.confidence)
}

/// Full detection: plugin (engine), loader shape, exact version, confidence.
///
/// The shape wins over the header major when they disagree (a v14.9 file in
/// the v15 shape, or a dumped v15 VM chunk with a v14 header glued on):
/// the engine must match the code that is actually there. The one case the
/// shape cannot decide is the loadstring wrapper, whose VM is only visible
/// after the capture run; there the header major decides, as it did for
/// v15.0 wrappers (v15 engine) and v14.x wrappers (v14 engine).
pub fn detect_full(source: &[u8]) -> Detected {
    let header = header_version(source);
    let major = header.map(|(major, _)| major);
    let format = format_of(source);
    let finish = |plugin: Plugin, format: Format, confidence: f64| Detected {
        plugin,
        format,
        version: version_of(plugin, format, source),
        confidence,
    };

    match format {
        Format::Setmeta => return finish(Plugin::V15, format, 1.0),
        Format::Retmeta => return finish(Plugin::V14, format, 1.0),
        Format::Wrapper => {
            let plugin = if major.is_some_and(|n| n >= 15) {
                Plugin::V15
            } else {
                Plugin::V14
            };
            return finish(plugin, format, 1.0);
        }
        Format::Unknown => {}
    }

    if major == Some(14) {
        return finish(Plugin::V14, Format::Unknown, 1.0);
    }
    if major.is_some_and(|n| n >= 15) {
        return finish(Plugin::V15, Format::Unknown, 1.0);
    }

    // No header and no recognisable loader shape at the top: the heuristics
    // below are the ones this tool has always used for dumped VM objects.
    let v14 = if contains(head(source, 2000), b"LPH}")
        && contains(tail(source, 800), b"Luraph decompression error")
    {
        0.85
    } else {
        0.0
    };
    let (v15, v15_format) =
        if let Some(position) = head(source, 65536)
            .windows(b"return setmetatable({".len())
            .position(|part| part == b"return setmetatable({")
            && (VM_SHAPE.is_match(&source[position..]) || contains(&source[position..], b"LPH"))
        {
            (0.8, Format::Setmeta)
        } else {
            (0.0, Format::Unknown)
        };

    let luarmor = match LUARMOR.matches(source).iter().count() {
        4.. => 1.0,
        3 => 0.9,
        2 => 0.7,
        _ => 0.0,
    };
    if luarmor > v14 && luarmor > v15 {
        finish(Plugin::Luarmor, Format::Unknown, luarmor)
    } else if v14 >= v15 && v14 > 0.0 {
        finish(Plugin::V14, Format::Unknown, v14)
    } else if v15 > 0.0 {
        finish(Plugin::V15, v15_format, v15)
    } else {
        finish(Plugin::Generic, Format::Unknown, 0.0)
    }
}

pub fn restore_header(source: &[u8]) -> Cow<'_, [u8]> {
    let Some(matched) = FUSED_HEADER.find(source) else {
        return Cow::Borrowed(source);
    };
    let end = matched.end();
    if matches!(source.get(end), Some(b'\r' | b'\n') | None) {
        return Cow::Borrowed(source);
    }
    let rest = &source[end..];
    let body = rest
        .iter()
        .position(|c| !matches!(c, b' ' | b'\t'))
        .unwrap_or(rest.len());
    let mut fixed = Vec::with_capacity(source.len() + 1);
    fixed.extend_from_slice(&source[..end]);
    fixed.push(b'\n');
    fixed.extend_from_slice(&rest[body..]);
    Cow::Owned(fixed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn headerless_v15_with_a_far_constant_table() {
        // a dumped VM object has no Luraph header; its handler functions come
        // first, so the [n]=lib.func table and the LPH blob sit far past where
        // the old fixed windows (2 KB / 200 KB) looked.
        let mut src = b"return setmetatable({jw=function() end,".to_vec();
        src.extend(std::iter::repeat(b' ').take(20_000));
        src.extend_from_slice(b"[86]=string.unpack,");
        src.extend(std::iter::repeat(b' ').take(300_000));
        src.extend_from_slice(b"n=[==[LPH!payload]==]}, {})");
        assert_eq!(detect(&src), (Plugin::V15, 1.0));
        assert_eq!(detect_full(&src).format, Format::Setmeta);
        assert_eq!(version(Plugin::V15, &src), "v15.1");
    }

    #[test]
    fn exact_versions_and_shapes() {
        let v149 = b"-- This file was protected using Luraph Obfuscator v14.9 [https://lura.ph/]\n\nreturn({f=function() end}):S()(...);";
        let found = detect_full(v149);
        assert_eq!(found.plugin, Plugin::V14);
        assert_eq!(found.format, Format::Retmeta);
        assert_eq!(found.version, "v14.9");

        let v150 = b"-- This file was protected using Luraph Obfuscator v15.0 [https://lura.ph/]\n\nreturn setmetatable({f=function() end}, {}):c()(...);";
        let found = detect_full(v150);
        assert_eq!(found.plugin, Plugin::V15);
        assert_eq!(found.format, Format::Setmeta);
        assert_eq!(found.version, "v15.0");

        let v152 = b"-- This file was protected using Luraph Obfuscator v15.2 [https://lura.ph/]\n\nreturn setmetatable({f=function() end}, {}):c()(...);";
        assert_eq!(detect_full(v152).version, "v15.2");
    }

    #[test]
    fn wrapper_routes_by_header_major() {
        let tail = b"assert(ok, \"Luraph decompression error: x\")";
        let mut v14 = b"-- This file was protected using Luraph Obfuscator v14.8 [https://lura.ph/]\n\nreturn(function() return 1 end)()(...);".to_vec();
        v14.extend_from_slice(tail);
        let found = detect_full(&v14);
        assert_eq!(found.format, Format::Wrapper);
        assert_eq!(found.plugin, Plugin::V14);
        assert_eq!(found.version, "v14.8");

        let mut v15 = b"-- This file was protected using Luraph Obfuscator v15.0 [https://lura.ph/]\n\nreturn(function() return 1 end)()(...);".to_vec();
        v15.extend_from_slice(tail);
        assert_eq!(detect_full(&v15).plugin, Plugin::V15);
    }

    #[test]
    fn plugin_argument_accepts_minor_spellings() {
        assert_eq!(Plugin::from_argument("luraph_v14.9"), Some(Plugin::V14));
        assert_eq!(Plugin::from_argument("luraph_v15.0"), Some(Plugin::V15));
        assert_eq!(Plugin::from_argument("luraph_v15"), Some(Plugin::V15));
        assert_eq!(Plugin::from_argument("luraph_v13"), None);
    }
}
