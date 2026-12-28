//! Bot configuration loaded from process environment and an optional `.env`
//! file next to the executable (or in the working directory).

use std::collections::HashMap;
use std::path::PathBuf;

/// Runtime configuration for the Fischer Deobfuscator bot.
#[derive(Debug, Clone)]
pub struct Config {
    /// Discord bot token (`DISCORD_TOKEN`).
    pub token: String,
    /// Path to the Luraph deobfuscator executable (`LURAPH_BIN`).
    pub luraph_bin: Option<PathBuf>,
    /// Path to the deobfuscator backend registry JSON
    /// (`DEOBFUSCATORS_JSON`, default `deobfuscators.json` next to the exe).
    pub deobfuscators_json: Option<PathBuf>,
    /// Interface for the control website (`CONTROL_HOST`, default `0.0.0.0`).
    pub control_host: String,
    /// Port for the control website (`CONTROL_PORT`, default `8077`).
    pub control_port: u16,
    /// Per-job subprocess timeout in seconds (`JOB_TIMEOUT_SECS`, default 300).
    pub job_timeout_secs: u64,
    /// Max concurrent deobfuscation jobs (`MAX_CONCURRENT`, default 2).
    pub max_concurrent: usize,
    /// Auto-deobfuscate `.lua`/`.luau` attachments without a command
    /// (`AUTO_DEOBF`, default true).
    pub auto_deobf: bool,
    /// Default backend name used when none is specified
    /// (`DEFAULT_BACKEND`, default `luraph`).
    pub default_backend: String,
}

impl Config {
    /// Load configuration: real environment variables win, `.env` fills gaps.
    pub fn load() -> Self {
        let file_vars = load_dotenv();
        let get = |key: &str| -> Option<String> {
            std::env::var(key).ok().filter(|v| !v.is_empty()).or_else(|| file_vars.get(key).cloned())
        };

        let token = get("DISCORD_TOKEN").unwrap_or_default();
        let luraph_bin = get("LURAPH_BIN").map(PathBuf::from);
        let deobfuscators_json = get("DEOBFUSCATORS_JSON")
            .map(PathBuf::from)
            .or_else(|| default_registry_path());
        let control_host = get("CONTROL_HOST").unwrap_or_else(|| "0.0.0.0".to_string());
        let control_port = get("CONTROL_PORT")
            .and_then(|v| v.parse().ok())
            .unwrap_or(8077);
        let job_timeout_secs = get("JOB_TIMEOUT_SECS")
            .and_then(|v| v.parse().ok())
            .unwrap_or(300);
        let max_concurrent = get("MAX_CONCURRENT")
            .and_then(|v| v.parse().ok())
            .unwrap_or(2);
        let auto_deobf = get("AUTO_DEOBF")
            .map(|v| !matches!(v.to_lowercase().as_str(), "0" | "false" | "no" | "off"))
            .unwrap_or(true);
        let default_backend =
            get("DEFAULT_BACKEND").unwrap_or_else(|| "luraph".to_string());

        Config {
            token,
            luraph_bin,
            deobfuscators_json,
            control_host,
            control_port,
            job_timeout_secs,
            max_concurrent: max_concurrent.max(1),
            auto_deobf,
            default_backend,
        }
    }

    /// Locate the default `deobfuscators.json`: next to the current exe,
    /// falling back to the working directory.
    fn _unused() {}
}

fn default_registry_path() -> Option<PathBuf> {
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            let candidate = dir.join("deobfuscators.json");
            if candidate.exists() {
                return Some(candidate);
            }
        }
    }
    let cwd = PathBuf::from("deobfuscators.json");
    if cwd.exists() {
        Some(cwd)
    } else {
        None
    }
}

/// Parse a `.env` file (simple `KEY=VALUE` lines, `#` comments, optional
/// quotes). Searches next to the exe first, then the working directory.
fn load_dotenv() -> HashMap<String, String> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            candidates.push(dir.join(".env"));
        }
    }
    candidates.push(PathBuf::from(".env"));

    for path in candidates {
        if let Ok(text) = std::fs::read_to_string(&path) {
            return parse_dotenv(&text);
        }
    }
    HashMap::new()
}

fn parse_dotenv(text: &str) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let line = line.strip_prefix("export ").unwrap_or(line);
        if let Some((key, value)) = line.split_once('=') {
            let key = key.trim().to_string();
            let mut value = value.trim().to_string();
            if (value.starts_with('"') && value.ends_with('"') && value.len() >= 2)
                || (value.starts_with('\'') && value.ends_with('\'') && value.len() >= 2)
            {
                value = value[1..value.len() - 1].to_string();
            }
            map.insert(key, value);
        }
    }
    map
}
