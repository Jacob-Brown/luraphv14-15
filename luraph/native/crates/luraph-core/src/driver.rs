use crate::Job;
use crate::capture::{self, Chunks, Harness, Loaded, Trace, TraceInput, appended};
use crate::detect::Plugin;
use crate::devirt::Nothing;
use crate::{instrument, lift, reason, textpass, trace, walk};
use anyhow::{Context, Result, bail};
use serde_json::{Map, Value, json};
use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// After this time the script is not run again to see more of it.
const CAPTURE_TIME: Duration = Duration::from_secs(180);

fn short_config(job: &Job<'_>) -> Map<String, Value> {
    let args = job.args;
    let mut cfg = Map::from_iter([
        ("time_budget".to_owned(), args.budget.into()),
        ("executor".to_owned(), args.executor.clone().into()),
        ("dump_strings".to_owned(), args.strings.into()),
    ]);
    if let Some(input) = args.input_text.as_ref().filter(|text| !text.is_empty()) {
        cfg.insert("input_text".to_owned(), input.clone().into());
    }
    if args.no_fold {
        cfg.insert("fold".to_owned(), false.into());
    }
    cfg
}

fn user_config(cfg: &mut Map<String, Value>, job: &Job<'_>) {
    if let Some(overrides) = &job.args.config {
        cfg.extend(overrides.iter().map(|(k, v)| (k.clone(), v.clone())));
    }
}

fn trace_input<'a>(
    job: &Job<'_>,
    source: &'a [u8],
    config: &'a Map<String, Value>,
    path2d: &'a Value,
    chunks: &'a Chunks,
    path: &'a Path,
    timeout_secs: u64,
) -> TraceInput<'a> {
    TraceInput {
        source,
        config,
        path2d,
        chunks,
        path,
        timeout: Duration::from_secs(timeout_secs),
        keep: job.args.keep_harness,
    }
}

/// One quoted strings-file entry back to its bytes (the harness escapes
/// control and high bytes as `\ddd`, quotes and newlines named).
fn unquote(line: &str) -> Option<Vec<u8>> {
    let bytes = line.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' || bytes[bytes.len() - 1] != b'"' {
        return None;
    }
    let mut out = Vec::with_capacity(line.len());
    let mut i = 1;
    while i < bytes.len() - 1 {
        if bytes[i] != b'\\' {
            out.push(bytes[i]);
            i += 1;
            continue;
        }
        i += 1;
        match *bytes.get(i)? {
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'r' => out.push(b'\r'),
            b'"' => out.push(b'"'),
            b'\\' => out.push(b'\\'),
            b'0'..=b'9' => {
                let mut value = 0u32;
                let mut digits = 0;
                while digits < 3
                    && let Some(b'0'..=b'9') = bytes.get(i).copied()
                {
                    value = value * 10 + (bytes[i] - b'0') as u32;
                    i += 1;
                    digits += 1;
                }
                out.push(value as u8);
                continue;
            }
            _ => return None,
        }
        i += 1;
    }
    Some(out)
}

fn strings(job: &Job<'_>, capture: &mut Trace, known: &[Vec<u8>]) -> Result<()> {
    if let Some(text) = capture.take_strings().filter(|text| !text.is_empty()) {
        // The loader reads a whole chunk source through the same string
        // hook as real data: those entries are the chunk files' business,
        // not strings the script ever sees.
        let kept: Vec<&str> = text
            .lines()
            .filter(|line| match unquote(line) {
                Some(bytes) => !known.iter().any(|source| *source == bytes),
                None => true,
            })
            .collect();
        if !kept.is_empty() {
            fs::write(job.path(".strings.txt"), format!("{}\n", kept.join("\n")))?;
        }
    }
    Ok(())
}

/// Goes back to the run before the last function was disabled.
fn enable_last(job: &Job<'_>, skip: &mut Vec<u64>, cfg: &mut Map<String, Value>) -> Option<u64> {
    let pid = skip.pop()?;
    let overrides = job.args.config.as_ref();
    if !overrides.is_some_and(|overrides| overrides.contains_key("skip_protos")) {
        cfg.insert("skip_protos".to_owned(), json!(&skip));
    }
    Some(pid)
}

/// What the output has.
pub enum Outcome {
    Lifted(lift::Stats),
    /// Lifted, but below the minimum completeness: the output is withheld
    /// instead of shown (see `lift::Stats::presentable`).
    BelowThreshold(lift::Stats),
    /// The text that a loader without a VM runs, and why it does not compile.
    Loaded(Option<String>),
    /// Only what the script does when it runs, and why.
    Trace(Option<String>),
}

/// Whether bytes that do not compile are a text, not what a wrong key gave.
fn is_text(bytes: &[u8]) -> bool {
    std::str::from_utf8(bytes).is_ok_and(|text| {
        let mut chars = text.chars();
        chars.all(|c| !c.is_control() || matches!(c, '\t' | '\r' | '\n'))
    })
}

fn has_lifted_code(output: &str) -> bool {
    !output.trim().is_empty()
}

/// Writes the text that a loader without a VM runs: it is the script. `depth`
/// tells how many loaders it is in.
fn save_loaded(job: &Job<'_>, ast: &Path, depth: usize, loaded: Loaded) -> Result<Option<Outcome>> {
    let text = match loaded {
        Loaded::Text(text) => text,
        Loaded::Chunk(key) => fs::read(job.path(&format!(".chunk_{key}.luau")))?,
    };
    let path = job.path(LOADED);
    fs::write(&path, &text)?;
    let error = textpass::syntax_tree(ast, &path).err();
    if error.is_some() && !is_text(&text) {
        return Ok(None);
    }
    let error = error.map(|error| {
        let error = format!("{error:#}");
        // (the first line only says that there are errors)
        let line = error
            .lines()
            .map(str::trim)
            .find(|line| line.starts_with('('));
        line.unwrap_or(&error).to_owned()
    });
    let layers = match depth {
        1 => String::new(),
        _ => format!(", which was in {depth} layers"),
    };
    let mut output = format!(
        "-- This script has no Luraph VM, only the header of one. It just loads this text{layers}:\n"
    )
    .into_bytes();
    output.extend_from_slice(&text);
    output.push(b'\n');
    fs::write(&path, output)?;
    Ok(Some(Outcome::Loaded(error)))
}

const LOADED: &str = ".loaded.luau";

fn save_trace(
    job: &Job<'_>,
    capture: &Trace,
    skip: &[u64],
    reason: Option<&str>,
) -> Result<PathBuf> {
    let targeted = job.plugin != Plugin::Generic;
    let mut output = String::new();
    if targeted && !job.args.no_devirt {
        output.push_str("-- Devirtualization unavailable. Runtime trace follows.\n");
        if let Some(reason) = reason {
            output.push_str(&format!("-- {reason}.\n"));
        }
    }
    if !skip.is_empty() {
        let disabled = skip
            .iter()
            .map(|pid| format!("#{pid}"))
            .collect::<Vec<_>>()
            .join(", ");
        output.push_str(&format!(
            "-- anti-tamper trap functions disabled: {disabled}\n"
        ));
    }
    output.push_str(&trace::tidy(
        &capture.body,
        targeted && !job.args.keep_preamble,
        targeted,
    ));
    fs::write(&job.trace, output)?;
    Ok(job.trace.clone())
}

/// When a lift left blocks unlifted and the copy budget is at its default,
/// the whole lift runs once more with a bigger budget, and whichever lift
/// recovered more of the script is kept.
fn raised_retry(
    root: &Path,
    harness: &Harness,
    config: &lift::Input<'_>,
    stats: lift::Stats,
    start: Instant,
) -> lift::Stats {
    // A retry lift doubles the time on files whose captures already took
    // minutes; the first lift's output stands then — unless it would be
    // withheld as incomplete anyway, in which case the retry is worth it.
    let presentable = stats.presentable();
    if (stats.blocks() == 0 && stats.constants == 0 && presentable)
        || crate::lower::budget_is_tuned()
        || (presentable && start.elapsed() > Duration::from_secs(180))
    {
        return stats;
    }
    let Ok(first) = fs::read(&config.dpath) else {
        return stats;
    };
    let blocks = stats.blocks();
    let detail = if blocks > 0 {
        format!(
            "{blocks} block{} not lifted",
            if blocks == 1 { "" } else { "s" }
        )
    } else {
        format!("only {:.1}% of functions fully lifted", stats.share())
    };
    crate::ui::warn(&format!(
        "[*] {detail}: lifting again with a copy budget of 20000"
    ));
    crate::lower::raise_budget();
    let again = lift::run(root, harness, config);
    crate::lower::reset_budget();
    match again {
        Ok(retry)
            if retry.whole() > stats.whole()
                || retry.whole() == stats.whole() && retry.blocks() < stats.blocks() =>
        {
            retry
        }
        _ => {
            // The first lift was better: put its output back.
            let _ = fs::write(&config.dpath, &first);
            stats
        }
    }
}

/// Keys for `LPH_PRECHECK` returns, from `--precheck-key`, the
/// `DEOB_PRECHECK_KEYS` environment variable, or a `precheck_keys` array in
/// `--cfg-json`, in that order.
fn precheck_keys(job: &Job<'_>) -> Vec<String> {
    let mut keys = job.args.precheck_keys.clone();
    if let Ok(list) = env::var("DEOB_PRECHECK_KEYS") {
        keys.extend(
            list.split([';', ','])
                .map(|part| part.trim().to_owned())
                .filter(|part| !part.is_empty()),
        );
    }
    if let Some(Value::Array(values)) = job
        .args
        .config
        .as_ref()
        .and_then(|config| config.get("precheck_keys"))
    {
        keys.extend(values.iter().map(|value| match value {
            Value::String(text) => text.clone(),
            other => other.to_string(),
        }));
    }
    keys
}

/// What to say instead of a bare failure when the loader has a precheck we
/// could not satisfy: its expected key is not compared in the loader, and
/// the sandbox's answer decrypts the payload to garbage.
fn with_precheck_note(note: &Option<String>, reason: Option<String>) -> Option<String> {
    let note = note.as_ref()?;
    Some(match reason {
        Some(reason) => format!("{note} ({reason})"),
        None => note.clone(),
    })
}

pub fn run(
    job: &Job<'_>,
    root: &Path,
    harness: &Harness,
    source_path: &Path,
    source: &[u8],
) -> Result<(PathBuf, Outcome)> {
    // The build's profile is enforced here, at the engine's own entry,
    // not only by the caller's detection gate: header, plugin and
    // loader shape must all belong to this build's version however
    // the file arrived. The lifter re-checks the captured VM's shape
    // again (Engine::new).
    job.spec.check_file(source, job.format, job.plugin)?;
    let args = job.args;
    let (path2d_cache, path2d) = capture::cache(job.input)?;
    let hpath = appended(&job.trace, ".harness.luau");
    if job.plugin == Plugin::Generic {
        let mut cfg = short_config(job);
        user_config(&mut cfg, job);
        progress!("[*] tracing {}...", job.input.display());
        crate::ui::stage("capture", None);
        let mut capture =
            harness.run(trace_input(job, source, &cfg, &path2d, &Vec::new(), &hpath, args.timeout))?;
        capture.remove_p2d();
        capture.remove_p2d_miss(&path2d_cache);
        capture.take_chunks();
        strings(job, &mut capture, &[source.to_vec()])?;
        trace::report(&capture.body);
        return Ok((save_trace(job, &capture, &[], None)?, Outcome::Trace(None)));
    }

    let full_capture = env::var("DEOB_FULL_CAPTURE").as_deref() == Ok("1")
        || (args.debug && env::var("DEOB_FULL_CAPTURE").as_deref() != Ok("0"));
    let devirt = !args.no_devirt;
    let ast = if args.no_hooks {
        None
    } else {
        Some(capture::executable(root, "luau-ast")?)
    };
    let precheck_keys = precheck_keys(job);
    let (patched, mut programs, prechecks) = if let Some(ast) = &ast {
        match instrument::hooks(ast, source_path, source, job.plugin, None, &precheck_keys) {
            Ok(hooked) => (hooked.source, hooked.programs, hooked.prechecks),
            // A dialect the bundled parser does not speak (Luraph's Lua
            // output uses `goto`, bitwise operators and hex floats): the
            // file cannot be hooked, but it can still be traced.
            Err(error) => {
                progress!("[!] could not parse the script for hooking ({error:#}); tracing it unhooked");
                (source.to_vec(), Vec::new(), Vec::new())
            }
        }
    } else {
        (source.to_vec(), Vec::new(), Vec::new())
    };
    for precheck in prechecks.iter().filter(|precheck| precheck.patched) {
        progress!(
            "[*] LPH_PRECHECK in the loader: returning {} instead of asking the environment",
            precheck.expected.as_deref().unwrap_or_default()
        );
    }
    let precheck_note = (!prechecks.is_empty() && prechecks.iter().any(|p| !p.patched))
        .then(|| {
            "this script's loader runs an LPH_PRECHECK: it checks the environment and uses the result to decrypt the payload, and the expected key is not written in the loader; re-run with --precheck-key <key> (once per check; a number or the exact string the check returns) if you know it".to_owned()
        });
    let mut patched = instrument::spin(patched, job.plugin);
    let prelude = args
        .prelude
        .as_ref()
        .map(fs::read)
        .transpose()?
        .map(|bytes| capture::latin1(&bytes));
    let mut base_cfg = short_config(job);
    base_cfg.insert(
        "dump_strings".to_owned(),
        (args.strings || full_capture).into(),
    );
    base_cfg.extend(Map::from_iter([
        ("devirt".to_owned(), devirt.into()),
        ("full_capture".to_owned(), full_capture.into()),
        ("call_log".to_owned(), full_capture.into()),
        ("call_log_full".to_owned(), full_capture.into()),
        // Idle steps before the watchdog aborts a run: 24M steps of a fat
        // dispatch loop took seconds to burn through per run, and the dump
        // (plus the watchdog's own salvaged dump) is complete long before.
        ("spin".to_owned(), 6.into()),
    ]));
    if let Some(prelude) = prelude {
        base_cfg.insert("prelude".to_owned(), prelude.into());
    }

    let mut skip = Vec::new();
    let mut chunks: Chunks = Vec::new();
    let mut chunk_sources: Vec<Vec<u8>> = Vec::new();
    let mut chunk_keys = HashSet::new();
    let mut chunk_paths = Vec::new();
    let mut trapped = None::<Trace>;
    let mut final_capture = None;
    let mut cfg = Map::new();
    let mut counts_all = false;
    let start = Instant::now();
    for attempt in 1..=args.max_runs {
        let is_last = attempt == args.max_runs || start.elapsed() >= CAPTURE_TIME;
        cfg = base_cfg.clone();
        cfg.insert("skip_protos".to_owned(), json!(&skip));
        cfg.insert("defer_protos_for_chunks".to_owned(), (!is_last).into());
        user_config(&mut cfg, job);
        progress!("[*] tracing {} (run {attempt})...", job.input.display());
        crate::ui::stage("capture", Some(i64::from(attempt)));
        // The first run only discovers chunks: cap it, since a loader that
        // spins unwatched would otherwise burn the whole timeout before
        // the spin_all retry. A cut first run keeps what it reported.
        let run_timeout = if attempt == 1 {
            args.timeout.min(60)
        } else {
            args.timeout
        };
        let run = harness.attempt(
            trace_input(job, &patched, &cfg, &path2d, &chunks, &hpath, run_timeout),
            None,
        );
        let mut capture = match run {
            Ok(capture) => capture,
            // What an earlier run saw is better than nothing.
            Err(error) if trapped.is_some() || final_capture.is_some() => {
                progress!("[!] run {attempt} failed ({error:#}): keeping the one before it");
                if trapped.is_some() {
                    enable_last(job, &mut skip, &mut cfg);
                    final_capture = trapped.take();
                }
                break;
            }
            Err(error) => return Err(error),
        };
        let cut = capture.cut.take();
        capture.remove_p2d();
        let mut added = 0;
        for (key, source) in capture.take_chunks() {
            chunk_sources.push(source.clone());
            if !chunk_keys.insert(key.clone()) {
                continue;
            }
            let file = job.path(&format!(".chunk_{key}.luau"));
            fs::write(&file, &source)?;
            let hooked = if let Some(ast) = &ast {
                match instrument::hooks(ast, &file, &source, job.plugin, Some(&key), &[]) {
                    Ok(hooked) => {
                        programs.extend(hooked.programs);
                        hooked.source
                    }
                    Err(error) => {
                        progress!("[!] could not instrument chunk ({error:#})");
                        source
                    }
                }
            } else {
                source
            };
            chunk_paths.push(file);
            let mut hooked = instrument::spin(hooked, job.plugin);
            // A VM chunk's dispatch loop head is often not one `spin`
            // recognizes (state-machine `repeat if ...` loops; `spin` may
            // arm an unrelated loop and miss the dispatch): arm every loop
            // of chunks right away, or the chunk spins unwatched until the
            // wall-clock kill and its proto dump is lost.
            hooked = instrument::spin_all(&hooked);
            chunks.push((key, hooked));
            added += 1;
        }
        if added > 0 {
            progress!(
                "[*] script loadstring'd {added} new VM chunk(s); instrumenting and re-running"
            );
        }
        if let Some(reason) = cut {
            progress!("[!] run {attempt} did not end: {reason}");
            // The spin watchdog dumped its protos before the abort was
            // swallowed and the run spun on to the wall-clock kill: that
            // dump is liftable, and re-running would only spend another
            // wall-clock on the same loop.
            // A first salvage dump can be partial (taken mid-construction):
            // only trust it once the spin=64 retry also stopped early, or
            // when no retry time remains.
            if devirt && added == 0 && capture.dumped_protos() && (counts_all || is_last) {
                progress!("[*] keeping the protos dumped before the run was stopped");
                final_capture = Some(capture);
                break;
            }
            if !is_last && (added > 0 || !counts_all) {
                if !counts_all {
                    // The loop is none of the VM's.
                    progress!("[*] watching all loops of the script");
                    counts_all = true;
                    patched = instrument::spin_all(&patched);
                    for (_, chunk) in &mut chunks {
                        *chunk = instrument::spin_all(chunk);
                    }
                    base_cfg.insert("spin".to_owned(), 64.into());
                }
                continue;
            }
            if trapped.is_none() && final_capture.is_none() {
                if devirt && capture.dumped_protos() {
                    final_capture = Some(capture);
                    break;
                }
                bail!(
                    "{}",
                    if reason.trim().is_empty() {
                        "the run did not end and left nothing usable behind"
                    } else {
                        reason.trim()
                    }
                );
            }
            progress!("[*] keeping the run before it");
            if trapped.is_some() {
                enable_last(job, &mut skip, &mut cfg);
                final_capture = trapped.take();
            }
            break;
        }
        if added > 0 {
            final_capture = Some(capture);
            if is_last {
                break;
            }
            continue;
        }

        if let Some(before) = &trapped
            && trace::count(&capture.body) < trace::count(&before.body)
        {
            if let Some(pid) = enable_last(job, &mut skip, &mut cfg) {
                progress!(
                    "[*] disabling function #{pid} made script stop earlier: keeping run {}",
                    attempt - 1
                );
            }
            final_capture = trapped.take();
            break;
        }

        let Some(pid) = capture.trigger() else {
            final_capture = Some(capture);
            break;
        };
        if skip.contains(&pid) {
            progress!("[!] anti-tamper trigger {pid} fired again; giving up on reruns");
            final_capture = Some(capture);
            break;
        }
        progress!(
            "[*] anti-tamper trap reached through function #{pid}; disabling it and re-running"
        );
        if is_last {
            final_capture = Some(capture);
            break;
        }
        skip.push(pid);
        trapped = Some(capture);
    }

    let mut result = final_capture
        .or(trapped)
        .context("no capture run completed")?;
    result.remove_p2d_miss(&path2d_cache);
    result.take_line("TRIGGER");
    let protos = result.take_line("PROTOS");
    let force = result.take_line("FORCE");
    let unscrambled = result.take_line("UNSCRAMBLED");
    let loaded = result.take_loaded();
    if devirt {
        if let Some(force) = force.filter(|text| !text.is_empty()) {
            progress!("[*] constants decoded on request: {force}");
        }
        if let Some(unscrambled) = unscrambled.filter(|text| !text.is_empty()) {
            progress!("[*] {unscrambled} function(s) scrambled by LPH_CRASH(): dumped as created");
        }
    }
    let mut known: Vec<Vec<u8>> = chunk_sources.clone();
    known.push(source.to_vec());
    strings(job, &mut result, &known)?;
    trace::report(&result.body);
    if let Some(names) = trace::unknown_functions(&result.body) {
        crate::ui::warn(&format!(
            "The script stopped after it called unknown functions that another script may define: {names}"
        ));
    }

    let dpath = job.path(".devirt.luau");
    let mut functions = lift::Stats::default();
    if let Some(protos) = protos.filter(|text| !text.is_empty() && (devirt || args.debug)) {
        if protos.starts_with("error:") {
            progress!("[!] proto capture failed: {protos}");
        } else {
            let ppath = job.path(".protos.json");
            fs::write(&ppath, &protos)?;
            if devirt {
                let selection_override = [
                    "DEVIRT_ROOT_SEQ",
                    "DEVIRT_AUTO",
                    "DEVIRT_ALL_VMS",
                    "DEVIRT_ALL_FROM",
                    "DEVIRT_EXTRA_SEQS",
                ]
                .iter()
                .any(|name| env::var_os(name).is_some_and(|value| !value.is_empty()));
                if skip.is_empty()
                    && !selection_override
                    && let Some(output) = walk::lift(&programs, &protos)
                {
                    // A walk that timed out on a function still emits
                    // non-empty text (the stub plus scaffolding): never
                    // let that shadow the full lifter, which recovers
                    // the whole script.
                    let timed_out = output.contains("the walk of this function took too long");
                    if has_lifted_code(&output) && !timed_out {
                        fs::write(&dpath, output)?;
                        progress!(
                            "[*] native Walk: 1 functions, 0 unlifted blocks, 0 unstructured jumps"
                        );
                        let stats = lift::Stats {
                            functions: 1,
                            ..lift::Stats::default()
                        };
                        return Ok((dpath, Outcome::Lifted(stats)));
                    }
                    if timed_out {
                        progress!("[!] native Walk timed out; trying the full lifter");
                    } else {
                        progress!("[!] native Walk recovered no code; trying the full lifter");
                    }
                }
                let run_text = trace::contract(&result.body);
                let config = lift::Input {
                    source_path,
                    trace_path: job.trace.clone(),
                    debug: args.debug,
                    obfuscator: job.plugin.label(),
                    spec: job.spec,
                    patched: &patched,
                    cfg: &cfg,
                    chunks: &chunks,
                    path2d: &path2d,
                    run_text: &run_text,
                    ppath,
                    dpath: dpath.clone(),
                    chunk_paths: &chunk_paths,
                    args: lift::Arguments {
                        timeout: args.timeout,
                        devirt_rounds: args.devirt_rounds,
                    },
                };
                match lift::run(root, harness, &config) {
                    Ok(stats) => functions = raised_retry(root, harness, &config, stats, start),
                    Err(error) => {
                        progress!("[!] devirtualization failed: {error:#}");
                        let nothing = error.downcast_ref::<Nothing>().copied();
                        if nothing == Some(Nothing::NoInterpreter)
                            && let (Some((depth, loaded)), Some(ast)) = (loaded, &ast)
                            && let Some(outcome) = save_loaded(job, ast, depth, loaded)?
                        {
                            return Ok((job.path(LOADED), outcome));
                        }
                        let status = trace::status(&result.body);
                        let reason =
                            nothing.and_then(|nothing| reason::explain(source, nothing, status));
                        let reason = with_precheck_note(&precheck_note, reason);
                        let path = save_trace(job, &result, &skip, reason.as_deref())?;
                        return Ok((path, Outcome::Trace(reason)));
                    }
                }
            }
        }
    }
    if devirt && dpath.is_file() {
        let code = fs::read_to_string(&dpath)?;
        if !has_lifted_code(&code) {
            progress!("[!] devirtualization produced empty output; writing behaviour trace");
            if !args.debug {
                let _ = fs::remove_file(&dpath);
            }
        } else if !functions.presentable() {
            // Below the minimum completeness the output is not shown:
            // it is deleted (kept only as a debug artifact) and the file
            // reports as failed instead of presenting partial code.
            let why = if functions.invalid {
                "the lifted output is not valid Luau".to_owned()
            } else {
                format!(
                    "only {:.1}% of functions were fully lifted (minimum {}%)",
                    functions.share(),
                    lift::min_complete()
                )
            };
            progress!("[!] devirtualization incomplete: {why}; output withheld");
            if !args.debug {
                let _ = fs::remove_file(&dpath);
            }
            return Ok((dpath, Outcome::BelowThreshold(functions)));
        } else {
            let nil_calls = code.matches("(nil)(").count();
            if nil_calls < 50 || nil_calls.saturating_mul(100) < code.split('\n').count() {
                return Ok((dpath, Outcome::Lifted(functions)));
            }
            progress!(
                "[!] the devirtualized output is broken ({nil_calls} calls of nil); writing behaviour trace instead"
            );
            if !args.debug {
                let _ = fs::remove_file(dpath);
            }
        }
    } else if devirt {
        progress!("[!] devirtualization produced no output; writing behaviour trace");
    }
    let reason = with_precheck_note(&precheck_note, None);
    Ok((
        save_trace(job, &result, &skip, reason.as_deref())?,
        Outcome::Trace(reason),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tells_text_from_garbage() {
        assert!(is_text("print(\"\u{e1}\")\r\n\treturn 1e-(2)".as_bytes()));
        assert!(!is_text(b"#B\xffX\x01"));
        assert!(!is_text(b"print(1)\0"));
    }

    #[test]
    fn rejects_empty_lifted_output() {
        assert!(!has_lifted_code(""));
        assert!(!has_lifted_code(" \r\n\t"));
        assert!(has_lifted_code("return 1"));
    }
}
