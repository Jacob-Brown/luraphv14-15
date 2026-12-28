use crate::capture::{Chunks, Harness, appended, executable};
use crate::devirt;
use crate::process::Deadline;
use crate::rounds;
use crate::textpass;
use anyhow::{Result, bail};
use serde_json::{Map, Value};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

pub const LARGE_DUMP: u64 = 2 * 1024 * 1024;

#[derive(Clone)]
pub struct Input<'a> {
    pub source_path: &'a Path,
    pub trace_path: PathBuf,
    pub debug: bool,
    pub obfuscator: &'static str,
    pub patched: &'a [u8],
    pub cfg: &'a Map<String, Value>,
    pub chunks: &'a Chunks,
    pub path2d: &'a Value,
    pub run_text: &'a str,
    pub ppath: PathBuf,
    pub dpath: PathBuf,
    pub chunk_paths: &'a [PathBuf],
    pub spec: crate::profile::ProfileSpec,
    pub args: Arguments,
}

#[derive(Clone)]
pub struct Arguments {
    pub timeout: u64,
    pub devirt_rounds: u32,
}

#[derive(Clone, Copy, Default)]
pub struct Stats {
    pub errors: u32,
    pub fallbacks: u32,
    pub functions: u32,
    /// Functions that were lifted, but miss some of their code.
    pub incomplete: u32,
    /// Functions that could not be lifted at all.
    pub failed: u32,
    /// Places of the output with a constant that was never decoded.
    pub constants: u32,
    /// Functions of the Luraph runtime that the output uses, not lifted.
    pub runtime: u32,
    /// The output does not parse.
    pub invalid: bool,
    /// Closures found in the output (functions and anonymous functions).
    pub closures: u32,
    /// Loops found in the output (numeric `for`, `while`, `repeat`).
    pub loops: u32,
    /// Branches found in the output (`if`/`elseif`/`else`).
    pub branches: u32,
    /// Places marked with `error("devirt: ...")` for code that was not
    /// lifted (counted from the output itself, not just predicted counts).
    pub stubbed: u32,
}

/// How much of the script the output has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Complete,
    Partial,
    Failed,
}

impl Stats {
    /// Pieces of code missing from functions that were lifted.
    pub fn blocks(&self) -> u32 {
        (self.errors + self.fallbacks).saturating_sub(self.failed)
    }

    /// Functions with all of their code.
    pub fn whole(&self) -> u32 {
        self.functions.saturating_sub(self.incomplete + self.failed)
    }

    /// Percentage of functions lifted with all of their code.
    pub fn share(&self) -> f64 {
        if self.functions == 0 {
            return 0.0;
        }
        f64::from(self.whole()) * 100.0 / f64::from(self.functions)
    }

    /// Whether the output may be shown: at least the minimum share of
    /// functions fully lifted, and valid Luau. Below that the output is
    /// withheld (see the driver).
    pub fn presentable(&self) -> bool {
        !self.invalid && self.share() >= min_complete()
    }

    pub fn verdict(&self) -> Verdict {
        let gaps =
            self.errors + self.fallbacks + self.constants + self.runtime + self.stubbed;
        if self.failed >= self.functions {
            Verdict::Failed
        } else if gaps > 0 || self.invalid {
            Verdict::Partial
        } else {
            Verdict::Complete
        }
    }

    /// Looks for what is missing in the finished output.
    fn inspect(&mut self, ast: &Path, output: &Path) -> Result<()> {
        let code = fs::read_to_string(output)?;
        self.constants = code.matches("--[[ constant not decoded ]]").count() as u32;
        self.runtime = code.matches("local function luraph_runtime").count() as u32;
        // Counted from the output itself: every place code was not
        // lifted carries an `error("devirt: ...")` marker.
        self.stubbed = code.matches("error(\"devirt:").count() as u32;
        match textpass::syntax_tree(ast, output) {
            Ok(json) => {
                let text = String::from_utf8_lossy(&json);
                let count = |needle: &str| text.matches(needle).count() as u32;
                // AstExprFunction covers functions and anonymous
                // closures; AstStatLocalFunction the named ones.
                self.closures = count("\"AstStatLocalFunction\"") + count("\"AstExprFunction\"");
                self.loops = count("\"AstStatFor\"")
                    + count("\"AstStatWhile\"")
                    + count("\"AstStatRepeat\"")
                    + count("\"AstStatForIn\"");
                self.branches = count("\"AstStatIf\"");
            }
            Err(error) => {
                self.invalid = error.to_string().starts_with(textpass::INVALID);
            }
        }
        Ok(())
    }
}

/// The minimum completeness (percent of functions with all their code)
/// for a lifted output to be shown. `DEOB_MIN_COMPLETE` overrides.
pub fn min_complete() -> f64 {
    env::var("DEOB_MIN_COMPLETE")
        .ok()
        .and_then(|value| value.parse::<f64>().ok())
        .map_or(80.0, |value| value.clamp(0.0, 100.0))
}

fn limit(key: &str, default: u64) -> Duration {
    let millis = env::var(key)
        .ok()
        .and_then(|value| value.parse::<f64>().ok())
        .filter(|value| value.is_finite() && *value > 0.0)
        .map_or(default, |value| (value as u64).clamp(10_000, 600_000));
    Duration::from_millis(millis)
}

/// Lifts the script into `config.dpath`. When a later round fails, the last
/// complete lift is kept.
pub fn run(root: &Path, harness: &Harness, config: &Input<'_>) -> Result<Stats> {
    let ast = executable(root, "luau-ast")?;
    let cancel = AtomicBool::new(false);
    // Bound one lift by twice the capture timeout (the raised-budget retry
    // in the driver lifts again, so an unbounded 5 minutes per lift made
    // some files take over ten minutes overall).
    let hard = limit("DEOB_CANDIDATE_TIMEOUT_MS", 300_000)
        .min(Duration::from_secs(config.args.timeout.saturating_mul(2).max(30)));
    let deadline = Deadline {
        start: Instant::now(),
        hard,
        cancel: &cancel,
    };
    let mut checkpoint = None;
    let result = textpass::deep(|| {
        let engine =
            devirt::Engine::new(&ast, config.source_path, config.chunk_paths, config.spec)?;
        rounds::run(harness, &ast, config, engine, &deadline, &mut checkpoint)
    })
    .and_then(|result| result);
    let partial = appended(&config.dpath, ".partial");
    let report = match (result, checkpoint) {
        (Ok(stats), _) => Ok(stats),
        (Err(error), Some(stats)) => {
            progress!("[!] lift interrupted: {error:#}");
            progress!("[!] using the last completed lift");
            fs::copy(&partial, &config.dpath)
                .map(|_| stats)
                .map_err(Into::into)
        }
        (Err(error), None) => Err(error),
    }
    .and_then(|mut stats| {
        if stats.functions == 0 {
            bail!("no functions recovered");
        }
        stats.inspect(&ast, &config.dpath)?;
        Ok(stats)
    });
    for suffix in [".round", ".best"] {
        let _ = fs::remove_file(appended(&config.dpath, suffix));
    }
    if !config.debug {
        let _ = fs::remove_file(&partial);
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn says_how_much_is_missing() {
        let mut stats = Stats {
            functions: 454,
            ..Stats::default()
        };
        assert_eq!(stats.verdict(), Verdict::Complete);
        // One function that failed, and one with two gaps.
        (stats.errors, stats.failed, stats.incomplete) = (3, 1, 1);
        assert_eq!((stats.blocks(), stats.whole()), (2, 452));
        assert_eq!(stats.verdict(), Verdict::Partial);
        let constants = Stats {
            functions: 48,
            constants: 3,
            ..Stats::default()
        };
        assert_eq!(constants.verdict(), Verdict::Partial);
        let nothing = Stats {
            functions: 1,
            errors: 1,
            failed: 1,
            ..Stats::default()
        };
        assert_eq!(nothing.verdict(), Verdict::Failed);
    }

    #[test]
    fn share_and_presentable() {
        let stats = Stats {
            functions: 4,
            incomplete: 1,
            ..Stats::default()
        };
        assert_eq!(stats.share(), 75.0);
        assert!(!stats.presentable());
        let stats = Stats {
            functions: 4,
            ..Stats::default()
        };
        assert!(stats.presentable());
        let invalid = Stats {
            functions: 4,
            invalid: true,
            ..Stats::default()
        };
        assert!(!invalid.presentable());
        assert_eq!(Stats::default().share(), 0.0);
    }
}
