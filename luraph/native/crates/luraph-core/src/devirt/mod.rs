//! Lifts virtualized functions: runs the VM's own code symbolically over
//! every instruction of a prototype and keeps what it does for the script.

mod ast;
mod builtins;
mod calls;
mod code;
mod datatypes;
mod dump;
mod emit;
mod facts;
mod formula;
mod given;
mod interp;
mod lifter;
mod model;
mod plain;
mod program;
mod shared;
mod step;
mod tables;
mod trie;
mod value;
mod walk;

pub use dump::{Fetch, Replaced};

use crate::devirt::value::Val;
use crate::capture::chunk_key;
use crate::process::Deadline;
use crate::rounds::Round;
use crate::textpass;
use anyhow::{Context, Result};
use regex::Regex;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Why a script has nothing to lift.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nothing {
    NoInterpreter,
    NoFunctions,
}

impl std::fmt::Display for Nothing {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::NoInterpreter => "no Luraph interpreter in the source",
            Self::NoFunctions => "the capture has no functions",
        })
    }
}

impl std::error::Error for Nothing {}

/// The interpreters of a script, and what walks of its functions found out.
pub struct Engine {
    parser: PathBuf,
    models: Vec<&'static model::Model>,
    hints: walk::Hints,
    /// What the live session told about the capture with this hash.
    memory: (u64, dump::Memory),
    v14: bool,
    spec: crate::profile::ProfileSpec,
    /// The harness took a part of the script for all of it (see `is_part`).
    from_first: bool,
    /// Bind natives by inferred table names too (see `Dump::bind_inferred`):
    /// the trial lift the rounds run after the trusted one.
    tentative: bool,
}

/// How much of a v14 lift still looks like Luraph's own start-up code.
fn scaffold(text: &str) -> usize {
    let count = |pattern: &str| {
        let pattern = Regex::new(pattern).expect("a valid pattern");
        pattern.find_iter(text).count()
    };
    let words = |word: &str| text.matches(word).count();
    let some = |found: usize, base: usize, most: usize, each: usize| match found {
        0 => 0,
        _ => base + most.min(found * each),
    };
    some(words("the caller's registers"), 0, 80, 5)
        + some(words("luraph_runtime"), 0, 60, 2)
        + some(words("handlers["), 0, 40, 2)
        + 30.min(count(r"\b(?:if|elseif)\s+state\s*==") / 3)
        + if count(r"(?m)^\s*\[\d+\]\s*=") >= 200 {
            30
        } else {
            0
        }
        + if text.contains("local ... = ...") {
            40
        } else {
            0
        }
        + some(words("error(\"Luraph runtime function"), 20, 60, 5)
        + some(
            count(r"(?m)^\s*--\s{2,}(?:Script:|.*harness\.luau)"),
            20,
            60,
            2,
        )
        + some(words("error(\"devirt:"), 25, 50, 5)
}

impl Engine {
    /// `chunks` are sources that the script loaded while it ran.
    /// `spec` is the calling binary's version profile: the main
    /// script's own loader shape must be the VM object this build
    /// implements (checked here from the script itself, not from
    /// detection), and the v14 dialect is derived from that
    /// expectation. A captured VM of another shape is refused
    /// however it arrived.
    pub fn new(
        parser: &Path,
        script: &Path,
        chunks: &[PathBuf],
        spec: crate::profile::ProfileSpec,
    ) -> Result<Self> {
        let v14 = spec.vm_shape == crate::detect::Format::Retmeta;
        let analyze = |path: &Path, main: bool| -> Result<_> {
            let source = fs::read(path)?;
            if main {
                spec.check_observed(crate::detect::format_of(&source))?;
            }
            let tree = textpass::syntax_tree(parser, path)?;
            let tree = ast::parse(&tree, v14)?;
            Ok(model::analyze(chunk_key(&source), source, tree, v14))
        };
        let mut models = analyze(script, true).context("the script")?;
        for chunk in chunks {
            match analyze(chunk, false) {
                Ok(more) => models.extend(more),
                Err(error) => progress!("[!] skipped {}: {error:#}", chunk.display()),
            }
        }
        if models.is_empty() {
            return Err(Nothing::NoInterpreter.into());
        }
        Ok(Self {
            parser: parser.to_owned(),
            models,
            hints: walk::Hints::default(),
            memory: Default::default(),
            v14,
            spec,
            from_first: false,
            tentative: false,
        })
    }

    /// Also bind natives whose table's source name is only inferred
    /// from its keys (see `Dump::bind_inferred`).
    pub fn set_tentative(&mut self, on: bool) {
        self.tentative = on;
    }

    /// Lifts the script from a capture of it. `patches` are those that the
    /// capture was made with. The error is `Replaced` if `fetch` gave it.
    pub fn lift(
        &mut self,
        capture: &str,
        patches: &str,
        mut fetch: Option<Fetch<'_>>,
        deadline: &Deadline<'_>,
    ) -> Result<Round> {
        let limits = walk::Limits::new(deadline)?;
        let mut hasher = DefaultHasher::new();
        capture.hash(&mut hasher);
        let (current, memory) = &mut self.memory;
        if std::mem::replace(current, hasher.finish()) != *current {
            memory.restart();
        }
        // In a v14 capture it is not certain which function is the script.
        let mut roots = vec![None];
        let mut best: Option<(usize, Round)> = None;
        let mut failure = None;
        let mut at = 0;
        while let Some(root) = roots.get(at).cloned() {
            let fetch = fetch.as_mut().map(|fetch| &mut **fetch as Fetch<'_>);
            let memory = std::mem::take(&mut self.memory.1);
            let mut dump = dump::Dump::read(capture, self.models.clone(), fetch, memory)?;
            if self.tentative {
                dump.bind_inferred();
            }
            if at == 0 {
                if self.v14 {
                    roots.extend(dump.candidates.iter().take(4).cloned().map(Some));
                }
                if dump.root.is_none() {
                    // No root callee was captured (the harness could not
                    // tell which function the script starts with): try the
                    // first functions made, by creation order, as roots.
                    let mut keys: Vec<(i64, String)> = dump
                        .captures
                        .borrow()
                        .iter()
                        .filter_map(|(key, capture)| {
                            capture
                                .get("__seq")
                                .and_then(Val::as_int)
                                .map(|seq| (seq, key.clone()))
                        })
                        .collect();
                    keys.sort();
                    for (_, key) in keys.into_iter().take(4) {
                        if !roots.contains(&Some(key.clone())) {
                            roots.push(Some(key));
                        }
                    }
                }
            }
            at += 1;
            if root.is_some() {
                dump.root = root;
            }
            let lifted = program::lift(&dump, &mut self.hints, &limits, self.from_first);
            if dump.is_replaced() {
                // Their names for functions do not hold for another capture.
                self.hints = walk::Hints::default();
                return Err(Replaced.into());
            }
            self.memory.1 = dump.memory.take();
            let lifted = match lifted {
                Ok(lifted) => lifted,
                Err(error) => {
                    failure.get_or_insert(error);
                    continue;
                }
            };
            if lifted.is_part && !self.v14 && !self.from_first {
                progress!("[*] the script is in the first function, after Luraph's own code");
                self.from_first = true;
                self.hints = walk::Hints::default();
                at -= 1;
                continue;
            }
            // an empty program is the worst outcome, never a stopping point
            let score = if lifted.text.trim().is_empty() {
                usize::MAX
            } else if roots.len() > 1 {
                scaffold(&textpass::polish(&self.parser, &lifted.text)?)
            } else {
                0
            };
            if best.as_ref().is_none_or(|(best, _)| score < *best) {
                let found = dump.patches();
                let round = Round {
                    text: lifted.text,
                    stats: lifted.stats,
                    same_patches: dump.same_patches(patches, &found),
                    patches: found,
                    requests: dump.requests.take(),
                    settled: lifted.settled,
                    learned: lifted.learned,
                    live: dump.is_live(),
                    waited: Duration::ZERO,
                };
                best = Some((score, round));
            }
            if score == 0 {
                break;
            }
        }
        match best {
            Some((_, round)) => Ok(round),
            None => Err(failure.context(Nothing::NoFunctions)?),
        }
    }
}
