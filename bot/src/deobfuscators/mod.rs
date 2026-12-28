//! Deobfuscator backend registry.
//!
//! Backends are listed in `deobfuscators.json` (next to the executable or in
//! the working directory):
//!
//! ```json
//! [
//!   {
//!     "name": "luraph",
//!     "bin": "luraph-deob",
//!     "args": ["{input}", "-o", "{output}"],
//!     "output_suffix": ".deobfuscated.lua"
//!   }
//! ]
//! ```
//!
//! `{input}` / `{output}` placeholders in args are replaced per job. When no
//! registry file exists, a single `luraph` backend is synthesized from
//! `LURAPH_BIN` (default binary name `luraph-deob`).

pub mod luraph;

use std::path::PathBuf;

use serde::Deserialize;

use crate::config::Config;

/// One deobfuscator executable backend.
#[derive(Debug, Clone, Deserialize)]
pub struct Backend {
    /// Short name used to select the backend (`!deobf luraph`).
    pub name: String,
    /// Executable path or name (looked up in `PATH` when bare).
    pub bin: String,
    /// Argument template; `{input}` and `{output}` are substituted.
    #[serde(default)]
    pub args: Vec<String>,
    /// Suffix appended to the input stem for the output filename.
    #[serde(default = "default_suffix")]
    pub output_suffix: String,
    /// Optional per-backend timeout override (seconds).
    #[serde(default)]
    pub timeout_secs: Option<u64>,
}

fn default_suffix() -> String {
    ".deobfuscated.lua".to_string()
}

impl Backend {
    /// The stock Luraph backend (`luraph-deob <in> -o <out>`).
    pub fn luraph(bin: PathBuf) -> Self {
        Backend {
            name: "luraph".to_string(),
            bin: bin.to_string_lossy().to_string(),
            args: vec!["{input}".to_string(), "-o".to_string(), "{output}".to_string()],
            output_suffix: default_suffix(),
            timeout_secs: None,
        }
    }

    pub fn timeout(&self, cfg: &Config) -> u64 {
        self.timeout_secs.unwrap_or(cfg.job_timeout_secs)
    }
}

/// Load the backend registry from `cfg.deobfuscators_json`, synthesizing the
/// default Luraph backend when no usable registry is found.
pub fn load_backends(cfg: &Config) -> Vec<Backend> {
    if let Some(path) = &cfg.deobfuscators_json {
        if let Ok(text) = std::fs::read_to_string(path) {
            match serde_json::from_str::<Vec<Backend>>(&text) {
                Ok(mut backends) if !backends.is_empty() => {
                    // `LURAPH_BIN` overrides the luraph entry's binary; a
                    // locally built luraph-deob is preferred over a bare
                    // PATH lookup for the stock backend name.
                    if let Some(luraph_bin) = &cfg.luraph_bin {
                        for b in &mut backends {
                            if b.name == "luraph" {
                                b.bin = luraph_bin.to_string_lossy().to_string();
                            }
                        }
                    } else if let Some(found) = find_default_luraph_bin() {
                        for b in &mut backends {
                            if b.name == "luraph" && !b.bin.contains('/') {
                                b.bin = found.to_string_lossy().to_string();
                            }
                        }
                    }
                    return backends;
                }
                Ok(_) => eprintln!("warning: {} contains no backends", path.display()),
                Err(e) => eprintln!("warning: failed to parse {}: {e}", path.display()),
            }
        }
    }

    let bin = cfg
        .luraph_bin
        .clone()
        .unwrap_or_else(|| find_default_luraph_bin().unwrap_or_else(|| PathBuf::from("luraph-deob")));
    vec![Backend::luraph(bin)]
}

/// Search a few conventional locations for the stock Luraph release binary.
fn find_default_luraph_bin() -> Option<PathBuf> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            candidates.push(dir.join("luraph-deob"));
            // <repo>/bot/target/debug/fischer-bot -> <repo>/luraph/...
            candidates.push(dir.join("../../../luraph/native/target/release/luraph-deob"));
            // <repo>/bot/fischer-bot -> <repo>/luraph/...
            candidates.push(dir.join("../luraph/native/target/release/luraph-deob"));
            candidates.push(dir.join("../../luraph/native/target/release/luraph-deob"));
        }
    }
    candidates.push(PathBuf::from("../luraph/native/target/release/luraph-deob"));
    candidates.push(PathBuf::from("luraph/native/target/release/luraph-deob"));
    candidates.push(PathBuf::from("../../luraph/native/target/release/luraph-deob"));
    candidates.into_iter().find(|p| p.exists())
}
