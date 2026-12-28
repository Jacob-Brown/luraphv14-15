/// A step of the work, shown with `--verbose`.
macro_rules! progress {
    ($($arg:tt)*) => {
        if $crate::ui::verbose() {
            eprintln!($($arg)*);
        }
    };
}

mod capture;
mod constant_dump;
mod data;
mod dataflow;
pub mod detect;
mod devirt;
mod dominators;
mod driver;
mod dump;
mod graph;
mod instrument;
mod keyargs;
mod layout;
mod lift;
mod lower;
mod names;
mod process;
pub mod profile;
mod reason;
mod rounds;
mod textpass;
mod trace;
mod ui;
mod walk;

use anyhow::{Context, Result, bail};
use capture::{Harness, appended};
use detect::Plugin;
use driver::Outcome;
use lift::Verdict;
use serde_json::{Map, Value};
use std::borrow::Cow;
use std::collections::HashSet;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn usage<P: profile::VersionProfile>() -> String {
    format!(
        "Usage: {} <file.lua | folder> [...] [-o <output.lua>] [--detect | --no-devirt] [--debug] [--verbose] [--json] [--precheck-key <n>]...",
        P::BINARY
    )
}

#[derive(Clone)]
pub struct Args {
    inputs: Vec<PathBuf>,
    output: Option<PathBuf>,
    plugin: Option<Plugin>,
    detect: bool,
    help: bool,
    no_devirt: bool,
    no_hooks: bool,
    no_fold: bool,
    debug: bool,
    verbose: bool,
    json: bool,
    strings: bool,
    keep_harness: bool,
    keep_preamble: bool,
    timeout: u64,
    budget: u64,
    max_runs: u32,
    devirt_rounds: u32,
    executor: String,
    precheck_keys: Vec<String>,
    input_text: Option<String>,
    prelude: Option<PathBuf>,
    config: Option<Map<String, Value>>,
}

impl Default for Args {
    fn default() -> Self {
        Self {
            inputs: Vec::new(),
            output: None,
            plugin: None,
            detect: false,
            help: false,
            no_devirt: false,
            no_hooks: false,
            no_fold: false,
            debug: false,
            verbose: false,
            json: false,
            strings: false,
            keep_harness: false,
            keep_preamble: false,
            timeout: 90,
            budget: 90,
            max_runs: 12,
            devirt_rounds: 200,
            executor: "Wave".to_owned(),
            precheck_keys: Vec::new(),
            input_text: None,
            prelude: None,
            config: None,
        }
    }
}

fn number<T: std::str::FromStr>(value: OsString, flag: &str) -> Result<T> {
    value
        .to_str()
        .and_then(|text| text.parse().ok())
        .with_context(|| format!("{flag} expects a nonnegative integer"))
}

fn utf8(value: OsString, flag: &str) -> Result<String> {
    value
        .into_string()
        .map_err(|_| anyhow::anyhow!("{flag} expects UTF-8 text"))
}

impl Args {
    fn parse(argv: impl IntoIterator<Item = OsString>) -> Result<Self> {
        let mut args = Self::default();
        let mut argv = argv.into_iter();
        while let Some(item) = argv.next() {
            let flag = item.to_string_lossy();
            let mut value = || {
                argv.next()
                    .with_context(|| format!("missing value for {flag}"))
            };
            match flag.as_ref() {
                "-h" | "--help" => args.help = true,
                "--detect" => args.detect = true,
                "--plugin" => {
                    let plugin = utf8(value()?, &flag)?;
                    args.plugin = Some(Plugin::from_argument(&plugin).with_context(|| {
                        format!("unknown plugin {plugin} (luraph_v14, luraph_v15, luarmor_client)")
                    })?);
                }
                "--no-devirt" => args.no_devirt = true,
                "--no-hooks" => args.no_hooks = true,
                "--no-fold" => args.no_fold = true,
                "--debug" => args.debug = true,
                "-v" | "--verbose" => args.verbose = true,
                "--json" => args.json = true,
                "--strings" => args.strings = true,
                "--keep-harness" => args.keep_harness = true,
                "--keep-preamble" => args.keep_preamble = true,
                "-o" | "--output" => args.output = Some(PathBuf::from(value()?)),
                "--timeout" => args.timeout = number(value()?, &flag)?,
                "--budget" => args.budget = number(value()?, &flag)?,
                "--max-runs" => args.max_runs = number(value()?, &flag)?,
                "--devirt-rounds" => args.devirt_rounds = number(value()?, &flag)?,
                "--executor" => args.executor = utf8(value()?, &flag)?,
                "--precheck-key" => args.precheck_keys.push(utf8(value()?, &flag)?),
                "--input-text" => args.input_text = Some(utf8(value()?, &flag)?),
                "--prelude-file" => args.prelude = Some(PathBuf::from(value()?)),
                "--cfg-json" => {
                    let text = utf8(value()?, &flag)?;
                    let text = if let Some(path) = text.strip_prefix('@') {
                        fs::read_to_string(path)
                            .with_context(|| format!("could not read {path}"))?
                    } else {
                        text
                    };
                    args.config =
                        Some(serde_json::from_str(&text).context("invalid --cfg-json object")?);
                }
                "--" => {
                    args.inputs.extend(argv.map(PathBuf::from));
                    break;
                }
                _ if flag.starts_with('-') => bail!("unknown option {flag}"),
                _ => args.inputs.push(PathBuf::from(item)),
            }
        }
        Ok(args)
    }

    fn plugin_for(&self, bytes: &[u8]) -> (Plugin, f64) {
        let found = self.detected_for(bytes);
        (found.plugin, found.confidence)
    }

    /// Detection with an explicit `--plugin` still winning for the engine,
    /// while shape and version always come from the source itself.
    fn detected_for(&self, bytes: &[u8]) -> detect::Detected {
        let mut found = detect::detect_full(bytes);
        if let Some(plugin) = self.plugin {
            found.plugin = plugin;
            found.confidence = 1.0;
            if found.version == "unknown" {
                found.version = detect::version(plugin, bytes);
            }
        }
        found
    }
}

struct Job<'a> {
    input: &'a Path,
    args: &'a Args,
    plugin: Plugin,
    format: detect::Format,
    version: String,
    /// The calling binary's version profile, enforced again inside
    /// the driver and the lifter (see `profile::ProfileSpec`).
    spec: profile::ProfileSpec,
    trace: PathBuf,
    base: PathBuf,
}

impl Job<'_> {
    fn path(&self, suffix: &str) -> PathBuf {
        appended(&self.base, suffix)
    }
}

fn supported(path: &Path) -> bool {
    path.extension()
        .and_then(OsStr::to_str)
        .is_some_and(|ext| ext.eq_ignore_ascii_case("lua") || ext.eq_ignore_ascii_case("luau"))
}

fn inputs(paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
    let mut seen = HashSet::new();
    let mut result = Vec::new();
    for path in paths {
        let absolute = std::path::absolute(path)?;
        if absolute.is_dir() {
            let mut entries: Vec<_> = fs::read_dir(&absolute)?.collect::<std::io::Result<_>>()?;
            entries.sort_by_key(fs::DirEntry::file_name);
            for entry in entries {
                let path = entry.path();
                if entry.file_type()?.is_file() && supported(&path) && seen.insert(path.clone()) {
                    result.push(path);
                }
            }
        } else if absolute.is_file() {
            if !supported(&absolute) {
                ui::warn(&format!(
                    "unsupported extension for {} (expected .lua, .luau)",
                    path.display()
                ));
            } else if seen.insert(absolute.clone()) {
                result.push(absolute);
            }
        } else {
            ui::warn(&format!("path not found, skipping: {}", path.display()));
        }
    }
    Ok(result)
}

fn same_file(a: &Path, b: &Path) -> bool {
    if let (Ok(a), Ok(b)) = (std::path::absolute(a), std::path::absolute(b)) {
        if a == b
            || (cfg!(windows)
                && a.to_string_lossy()
                    .eq_ignore_ascii_case(&b.to_string_lossy()))
        {
            return true;
        }
        same_file::is_same_file(a, b).unwrap_or(false)
    } else {
        false
    }
}

fn copy(from: &Path, to: &Path) -> Result<()> {
    if let Some(parent) = to.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    fs::copy(from, to).with_context(|| format!("could not write {}", to.display()))?;
    Ok(())
}

fn artifact_base(output: &Path) -> PathBuf {
    let output = output.to_string_lossy();
    if let Some(base) = output
        .strip_suffix(".deobf.luau")
        .or_else(|| output.strip_suffix(".luau"))
    {
        return PathBuf::from(base);
    }
    PathBuf::from(output.as_ref())
}

fn publish_artifacts(job: &Job<'_>, dir: &Path, output: &Path, base: &Path) -> Result<()> {
    let name = job.base.file_name().unwrap_or_default().to_string_lossy();
    for item in fs::read_dir(dir)? {
        let item = item?;
        let filename = item.file_name();
        let filename = filename.to_string_lossy();
        let Some(suffix) = filename
            .strip_prefix(name.as_ref())
            .filter(|suffix| suffix.starts_with('.'))
        else {
            continue;
        };
        let keep = job.args.debug
            || (suffix == ".strings.txt"
                && (job.args.strings || env::var("DEOB_FULL_CAPTURE").as_deref() == Ok("1")))
            || (suffix == ".deobf.luau.harness.luau" && job.args.keep_harness)
            || (suffix.starts_with(".cfg")
                && env::var_os("DEOB_KEEP_CFG").is_some_and(|flag| !flag.is_empty()));
        if keep {
            let dest = appended(base, suffix);
            if !same_file(&dest, output) && !same_file(&dest, job.input) {
                copy(&item.path(), &dest)?;
                progress!("[+] artifact: {}", dest.display());
            }
        }
    }
    Ok(())
}

/// Processes one file. True when an output was written for it (lifted,
/// loaded text, or a trace); false when it was withheld as incomplete.
fn process_file<P: profile::VersionProfile>(
    input: &Path,
    args: &Args,
    root: &Path,
    harness: &mut Option<Harness>,
) -> Result<bool> {
    let raw = fs::read(input)?;
    let detected = args.detected_for(&raw);
    let (plugin, confidence) = (detected.plugin, detected.confidence);
    let version = detected.version.clone();
    let format = detected.format;
    progress!(
        "[*] obfuscator: {} (detected, {confidence:.2})",
        plugin.label()
    );
    // Every Luraph shape this tool lifts counts as matched; the line still
    // says which engine will do the work.
    let matches = matches!(plugin, Plugin::V14 | Plugin::V15);
    let wanted = match plugin {
        Plugin::V14 => "v14 engine",
        Plugin::V15 => "v15 engine",
        _ => "v15.1",
    };
    ui::event(serde_json::json!({
        "event": "start", "format": plugin.label(), "version": version, "shape": format.name(), "matches": matches
    }));
    ui::done(&format!(
        "{} {} {} {}",
        ui::paint("Deobfuscating", ui::WHITE),
        ui::paint(&version, ui::CYAN),
        ui::paint(&format!("({wanted}, {})", format.name()), ui::GRAY),
        if matches {
            ui::paint("true", ui::GREEN)
        } else {
            ui::paint("false", ui::RED)
        }
    ));
    if plugin == Plugin::Luarmor {
        bail!("Luarmor whitelist loader detected. This CLI supports detection of this format.");
    }
    if !P::accepts(&raw, &detected) {
        bail!(
            "this build ({}) only deobfuscates Luraph {} files; this file is {} \
             (each Luraph version has its own build: luraph150-deobfuscator / \
             luraph151-deobfuscator / luraph152-deobfuscator)",
            P::BINARY,
            P::VERSION,
            version
        );
    }

    let workdir = tempfile::Builder::new().prefix("deobf_rust_").tempdir()?;
    let name = input.file_name().context("input filename missing")?;
    let name_lossy = name.to_string_lossy();
    let stem = name_lossy
        .strip_suffix(".luau")
        .or_else(|| name_lossy.strip_suffix(".lua"))
        .unwrap_or(&name_lossy);
    let outdir = input
        .parent()
        .context("input directory missing")?
        .join("output");
    let output = args.output.clone().unwrap_or_else(|| outdir.join(name));
    if same_file(&output, input) {
        bail!("output path points to the input file");
    }
    let base = args
        .output
        .as_ref()
        .map_or_else(|| outdir.join(stem), |path| artifact_base(path));
    let job = Job {
        input,
        args,
        plugin,
        format,
        version: version.clone(),
        spec: P::spec(),
        trace: workdir.path().join(format!("{stem}.deobf.luau")),
        base: workdir.path().join(stem),
    };
    let result = (|| {
        let restored = detect::restore_header(&raw);
        let source = P::normalize(restored.clone());
        if source != restored {
            progress!("[*] the script was reformatted: its code goes back on one line");
        }
        let fixed_path = job.path(".src.lua");
        let mut source_path = input;
        if let Cow::Owned(bytes) = &source {
            fs::write(&fixed_path, bytes)?;
            source_path = &fixed_path;
        }
        if harness.is_none() {
            *harness = Some(Harness::load(root)?);
        }
        let (result, outcome) =
            driver::run(&job, root, harness.as_ref().unwrap(), source_path, &source)?;
        ui::stage("write", None);
        // Below the minimum completeness nothing is written out: the
        // partial lift is withheld rather than shown.
        if !matches!(outcome, Outcome::BelowThreshold(_)) {
            write_output(&result, &output)?;
            progress!("[+] result: {}", output.display());
        }
        Ok(outcome)
    })();
    let artifacts = publish_artifacts(&job, workdir.path(), &output, &base);
    let outcome = result.and_then(|outcome| artifacts.map(|()| outcome))?;
    let stats = match &outcome {
        Outcome::Lifted(stats) | Outcome::BelowThreshold(stats) => Some(*stats),
        _ => None,
    };
    let reason = match &outcome {
        Outcome::Trace(reason) => reason.as_deref(),
        _ => None,
    };
    ui::event(serde_json::json!({
        "event": "done",
        "trace": matches!(outcome, Outcome::Trace(_)),
        "reason": reason,
        "loader": matches!(outcome, Outcome::Loaded(_)),
        "complete": match &outcome {
            Outcome::Lifted(stats) => stats.verdict() == Verdict::Complete,
            Outcome::Loaded(error) => error.is_none(),
            Outcome::Trace(_) | Outcome::BelowThreshold(_) => false,
        },
        "functions": stats.map(|stats| stats.functions - stats.failed),
        "incomplete": stats.map(|stats| stats.incomplete),
        "failed": stats.map(|stats| stats.failed),
        "unlifted": stats.map(|stats| stats.blocks()),
        "constants": stats.map(|stats| stats.constants),
        "stubbed": stats.map(|stats| stats.stubbed),
        "closures": stats.map(|stats| stats.closures),
        "loops": stats.map(|stats| stats.loops),
        "branches": stats.map(|stats| stats.branches),
        "invalid": match &outcome {
            Outcome::Loaded(error) => error.is_some(),
            _ => stats.is_some_and(|stats| stats.invalid),
        },
    }));
    match outcome {
        Outcome::Lifted(stats) => report(&stats),
        Outcome::Loaded(error) => {
            ui::done(&ui::paint(
                "No Luraph VM here: the script only loads a text, which the output has",
                ui::PINK,
            ));
            if let Some(error) = error {
                ui::warn(&format!(
                    "That text is not valid Luau, so the script does not work: {error}"
                ));
            }
        }
        Outcome::BelowThreshold(stats) => {
            let recovered = stats.functions - stats.failed;
            ui::done(&format!(
                "{} {}/{}",
                ui::paint("Functions Recovered:", ui::WHITE),
                recovered,
                stats.functions
            ));
            for line in gaps(&stats) {
                ui::warn(&line);
            }
            if stats.invalid {
                ui::error("Deobfuscation Failed: the lifted output is not valid Luau; output withheld");
            } else {
                ui::error(&format!(
                    "Deobfuscation Failed: only {:.1}% of functions fully lifted (minimum {}%); output withheld",
                    stats.share(),
                    lift::min_complete()
                ));
            }
            return Ok(false);
        }
        Outcome::Trace(_) if args.no_devirt => {
            ui::done(&ui::paint("Trace written", ui::PINK));
        }
        Outcome::Trace(reason) => {
            ui::error("Deobfuscation Failed: no function could be lifted");
            if let Some(reason) = reason {
                ui::warn(&reason);
            }
            ui::warn("The output is only a trace of what the script does when it runs");
        }
    }
    Ok(true)
}

/// What was recovered, what is missing, and the verdict.
fn report(stats: &lift::Stats) {
    let recovered = stats.functions - stats.failed;
    ui::done(&format!(
        "{} {}",
        ui::paint("Functions Recovered:", ui::WHITE),
        ui::paint(&format!("{recovered}/{}", stats.functions), ui::CYAN)
    ));
    for line in gaps(stats) {
        ui::warn(&line);
    }
    match stats.verdict() {
        Verdict::Complete => {
            ui::done(&ui::paint("Deobfuscated Successfully! :3", ui::PINK));
        }
        Verdict::Partial if stats.whole() == stats.functions => {
            ui::warn("Partially Deobfuscated: every function was lifted, but see the lines above");
        }
        Verdict::Partial => {
            let share = f64::from(stats.whole()) * 100.0 / f64::from(stats.functions);
            // Never "100%" with something missing.
            let share = (share * 10.0).floor() / 10.0;
            ui::warn(&format!(
                "Partially Deobfuscated: {}/{} functions have all their code ({share}%)",
                stats.whole(),
                stats.functions
            ));
        }
        Verdict::Failed => ui::error("Deobfuscation Failed: no function could be lifted"),
    }
}

/// One line for each kind of thing that the output misses.
fn gaps(stats: &lift::Stats) -> Vec<String> {
    let mut lines = Vec::new();
    if stats.failed > 0 {
        lines.push(format!("Functions Not Lifted: {}", stats.failed));
    }
    if stats.blocks() > 0 {
        let blocks = stats.blocks();
        lines.push(format!(
            "Functions With Missing Code: {} ({blocks} block{} not lifted, marked with error(\"devirt: ...\"); set DEOB_SPLIT_LIMIT higher to lift more)",
            stats.incomplete,
            if blocks == 1 { "" } else { "s" }
        ));
    }
    if stats.constants > 0 {
        lines.push(format!("Constants Not Decoded: {}", stats.constants));
    }
    if stats.runtime > 0 {
        lines.push(format!(
            "Luraph Runtime Functions Not Lifted: {}",
            stats.runtime
        ));
    }
    if stats.stubbed > 0 {
        lines.push(format!(
            "Blocks Marked Not Lifted In Output: {}",
            stats.stubbed
        ));
    }
    if stats.invalid {
        lines.push("The output is not valid Luau".to_owned());
    }
    lines
}

/// The output with the watermark on top.
fn write_output(from: &Path, to: &Path) -> Result<()> {
    let text = fs::read(from)?;
    let start = text
        .iter()
        .position(|&byte| byte != b'\n' && byte != b'\r')
        .unwrap_or(text.len());
    let mut output = Vec::with_capacity(ui::WATERMARK.len() + 2 + text.len());
    output.extend_from_slice(ui::WATERMARK.as_bytes());
    output.extend_from_slice(b"\n\n");
    output.extend_from_slice(&text[start..]);
    if let Some(parent) = to.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    fs::write(to, output).with_context(|| format!("could not write {}", to.display()))
}

fn project_root() -> Result<PathBuf> {
    if let Some(root) = env::var_os("DEOB_ROOT") {
        return Ok(PathBuf::from(root));
    }
    let exe = env::current_exe()?;
    let current = env::current_dir()?;
    // The folder holding the executable first (the usual layout: the exe
    // next to `bin/<platform>/luau`), then its parents, then the working
    // directory's. A folder counts as the project when it holds the
    // capture runtime (`runtime/envlog.luau`), or the bundled `luau`
    // under `bin/` — so an exe dropped next to a `bin/` folder works
    // with no DEOB_ROOT at all.
    let platform = format!("{}-{}", env::consts::OS, env::consts::ARCH);
    let luau_name = format!("luau{}", env::consts::EXE_SUFFIX);
    let has_runtime = |path: &Path| {
        path.join("src/runtime/envlog.luau").is_file()
            || path.join("runtime/envlog.luau").is_file()
    };
    let has_bin = |path: &Path| path.join("bin").join(&platform).join(&luau_name).is_file();
    exe.ancestors()
        .chain(current.ancestors())
        .find(|path| has_runtime(path) || has_bin(path))
        .map(Path::to_path_buf)
        .context(
            "could not locate the Luraph project (no runtime/envlog.luau or bin/ next to \
             the executable or in a parent folder); set DEOB_ROOT to its directory",
        )
}

fn main_impl<P: profile::VersionProfile>() -> Result<u8> {
    let mut args = Args::parse(env::args_os().skip(1))?;
    ui::set_json(args.json);
    ui::set_verbose(
        args.verbose || env::var_os("DEOB_VERBOSE").is_some_and(|value| !value.is_empty()),
    );
    if args.help || args.inputs.is_empty() {
        if args.help {
            println!("{}", usage::<P>());
            return Ok(0);
        }
        eprintln!("{}", usage::<P>());
        return Ok(2);
    }
    let inputs = inputs(&args.inputs)?;
    if inputs.is_empty() {
        bail!("no valid .lua / .luau input files found");
    }
    if args.detect {
        for input in inputs {
            let source = fs::read(&input)?;
            let detected = args.detected_for(&source);
            let (plugin, confidence) = (detected.plugin, detected.confidence);
            println!(
                "{}\t{}\t{confidence:.2}\t{}\t{}\t{}",
                input.file_name().unwrap_or_default().to_string_lossy(),
                plugin.name(),
                plugin.label(),
                detected.version,
                detected.format.name()
            );
        }
        return Ok(0);
    }
    if inputs.len() > 1 && args.output.take().is_some() {
        ui::warn(
            "--output is ignored for multiple inputs (each file goes into its own output/ folder)",
        );
    }
    let root = project_root()?;
    let several = inputs.len() > 1;
    // Files are independent (each writes into its own output/ folder), so
    // a batch runs on several threads: capture is subprocess- and
    // CPU-bound, and the copy budget that a raised retry tweaks is
    // per-thread for exactly this reason. One file keeps the plain path.
    let jobs: usize = env::var("DEOB_JOBS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or_else(|| {
            std::thread::available_parallelism().map_or(1, usize::from)
        })
        .clamp(1, 4);
    let succeeded = if several && jobs > 1 {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let next = AtomicUsize::new(0);
        let done = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..jobs {
                let (next, done, inputs, args, root) = (&next, &done, &inputs, &args, &root);
                scope.spawn(|| {
                    let mut harness = None;
                    loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(input) = inputs.get(index) else {
                            break;
                        };
                        let name = input.file_name().unwrap_or_default().to_string_lossy();
                        progress!("\n[*] processing {}", input.display());
                        if !ui::verbose() {
                            eprintln!("{}", ui::paint(&name, ui::GRAY));
                        }
                        match process_file::<P>(input, args, root, &mut harness) {
                            Ok(true) => {
                                done.fetch_add(1, Ordering::Relaxed);
                            }
                            Ok(false) => {}
                            Err(error) => {
                                ui::event(serde_json::json!({"event": "error", "message": format!("{error:#}")}));
                                ui::error(&format!("Failed on {name}: {error:#}"));
                            }
                        }
                    }
                });
            }
        });
        done.load(Ordering::Relaxed)
    } else {
        let mut harness = None;
        let mut succeeded = 0;
        for input in &inputs {
            progress!("\n[*] processing {}", input.display());
            let name = input.file_name().unwrap_or_default().to_string_lossy();
            if several && !ui::verbose() {
                eprintln!("{}", ui::paint(&name, ui::GRAY));
            }
            match process_file::<P>(input, &args, &root, &mut harness) {
                Ok(true) => succeeded += 1,
                Ok(false) => {}
                Err(error) => {
                    ui::event(serde_json::json!({"event": "error", "message": format!("{error:#}")}));
                    ui::error(&format!("Failed on {name}: {error:#}"));
                }
            }
        }
        succeeded
    };
    progress!(
        "\n[*] done: {succeeded} succeeded, {} failed out of {}",
        inputs.len() - succeeded,
        inputs.len()
    );
    Ok(u8::from(succeeded == 0))
}

/// Entry point for the version binaries. `P` is the calling binary's
/// own implementation profile (see the `profile` module): its version
/// detection and preprocessing code lives in that binary's crate, and
/// the shared engine here only ever runs with that one version.
pub fn entry<P: profile::VersionProfile>() -> ExitCode {
    // The Luau parser can return deeply nested ASTs on heavily flattened inputs.
    let worker = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| main_impl::<P>());
    match worker.and_then(|worker| {
        worker
            .join()
            .map_err(|_| std::io::Error::other("CLI thread panicked"))
    }) {
        Ok(Ok(code)) => ExitCode::from(code),
        Ok(Err(error)) => {
            ui::event(serde_json::json!({"event": "error", "message": format!("{error:#}")}));
            ui::error(&format!("Fatal error: {error:#}"));
            ExitCode::FAILURE
        }

        Err(error) => {
            ui::error(&format!("Fatal error: {error}"));
            ExitCode::FAILURE
        }
    }
}
