use crate::capture::{Harness, Live, Trace, TraceInput, appended};
use crate::constant_dump::Merge;
use crate::lift::{Input, LARGE_DUMP, Stats};
use crate::process::Deadline;
use crate::{devirt, textpass, trace};
use anyhow::{Context, Result, bail};
use serde_json::{Map, Value};
use std::collections::BTreeSet;
use std::env;
use std::fmt::Display;
use std::fs;
use std::io::{BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::{Duration, Instant};

pub fn flag(name: &str) -> bool {
    env::var_os(name).is_some_and(|value| !value.is_empty())
}

pub fn setting<T: FromStr>(name: &str, default: T) -> Result<T>
where
    T::Err: Display,
{
    match env::var(name) {
        Ok(value) => value
            .parse()
            .map_err(|error| anyhow::anyhow!("{name}: {error}")),
        Err(env::VarError::NotPresent) => Ok(default),
        Err(error) => Err(error.into()),
    }
}

struct Runtime<'a> {
    harness: &'a Harness,
    input: &'a Input<'a>,
    once_file: PathBuf,
    live: Option<Live>,
    tried: bool,
}

fn trace_settings<'a>(
    input: &Input<'a>,
    path: &'a Path,
    config: &'a Map<String, Value>,
    timeout: Duration,
) -> TraceInput<'a> {
    TraceInput {
        source: input.patched,
        chunks: input.chunks,
        path,
        config,
        path2d: input.path2d,
        timeout,
        keep: false,
    }
}

impl<'a> Runtime<'a> {
    fn new(harness: &'a Harness, input: &'a Input<'a>) -> Self {
        Self {
            harness,
            input,
            once_file: appended(&input.trace_path, ".constant_round.harness.luau"),
            live: None,
            tried: false,
        }
    }

    fn live_fetch(&self) -> bool {
        !flag("DEOB_NO_FETCH") && !flag("DEOB_NO_SERVE")
    }

    fn timeout(&self) -> Duration {
        Duration::from_secs(self.input.args.timeout)
    }

    /// Starts the live session, whose capture replaces the one of the first
    /// run: numbers of tables only hold for the run that gave them. True if it
    /// did so now.
    fn open(&mut self, deadline: &Deadline<'_>) -> bool {
        if self.tried || flag("DEOB_NO_SERVE") {
            return false;
        }
        self.tried = true;
        // A run the watchdog had to stop (cut) often never answers in
        // serve mode either, so probing it can burn a whole execution
        // (tens of seconds on loader scripts) before timing out. Probe
        // those briefly; some cut runs do serve, and the live session is
        // worth far more than the probe costs when it works.
        let probe = if trace::is_cut(self.input.run_text) {
            self.timeout().min(Duration::from_secs(45))
        } else {
            self.timeout()
        };
        let settings = trace_settings(self.input, &self.once_file, self.input.cfg, probe);
        let result = Live::start(self.harness, settings, deadline).and_then(|(live, first)| {
            let served = trace::contract(&first.body);
            if flag("DEOB_SERVE_DIFF") {
                fs::write(
                    appended(&self.input.trace_path, ".serve_run.txt"),
                    self.input.run_text,
                )?;
                fs::write(
                    appended(&self.input.trace_path, ".serve_served.txt"),
                    &served,
                )?;
            }
            let are_cut = trace::is_cut(&served) && trace::is_cut(self.input.run_text);
            if !are_cut && !trace::same_contract(&served, self.input.run_text) {
                bail!("trace differs from the initial run");
            }
            self.synchronize(first)?;
            Ok(live)
        });
        match result {
            Ok(live) => {
                self.live = Some(live);
                true
            }
            Err(error) => {
                progress!(
                    "[!] live harness unavailable ({error:#}); using offline constant rounds"
                );
                false
            }
        }
    }

    fn synchronize(&self, mut first: Trace) -> Result<()> {
        let snapshot = first
            .take_line("PROTOS")
            .filter(|data| !data.starts_with("error:"))
            .context("live session did not capture matching prototypes")?;
        let original = fs::read_to_string(&self.input.ppath)?;
        if !is_complete(&original, &snapshot)? {
            bail!("it captured less than the first run");
        }
        let path = &self.input.ppath;
        let mut file = tempfile::NamedTempFile::new_in(
            path.parent().context("capture has no parent directory")?,
        )?;
        file.write_all(snapshot.as_bytes())?;
        file.persist(path)?;
        Ok(())
    }

    fn fetch(
        &mut self,
        paths: &[String],
        patches: &str,
        deadline: &Deadline<'_>,
    ) -> Result<String> {
        if self.open(deadline) {
            return Err(devirt::Replaced.into());
        }
        let timeout = self.timeout();
        let live = self.live.as_mut().context("live harness unavailable")?;
        let mut answer = live.request(&paths.join(";"), patches, "fetch", deadline, timeout)?;
        let value = answer
            .take_line("FETCH")
            .context("missing live constant result")?;
        if value.starts_with("error:") {
            bail!("{}", trim(&value, 300));
        }
        Ok(value)
    }

    fn force(
        &mut self,
        paths: &[String],
        patches: &str,
        deadline: &Deadline<'_>,
    ) -> Result<String> {
        self.open(deadline);
        let requests = paths.join(";");
        let timeout = self.timeout();
        let traced = if let Some(live) = &mut self.live {
            match live.request(&requests, patches, "dump", deadline, timeout) {
                Ok(trace) => Some(trace),
                Err(error) => {
                    progress!("[!] live harness failed ({error:#}); starting a fresh run");
                    self.live = None;
                    None
                }
            }
        } else {
            None
        };
        let mut trace = match traced {
            Some(trace) => trace,
            None => {
                let mut config = self.input.cfg.clone();
                config.insert("force_req".into(), requests.into());
                config.insert("force_buf".into(), patches.into());
                let settings = trace_settings(
                    self.input,
                    &self.once_file,
                    &config,
                    timeout.min(deadline.remaining()?),
                );
                self.harness
                    .run_with_cancel(settings, Some(deadline.cancel))
                    .context("run failed")?
            }
        };
        match trace.take_line("PROTOS") {
            Some(value) if value.starts_with("error:") => bail!("{}", trim(&value, 300)),
            Some(value) => Ok(value),
            None => bail!(
                "no protos ({})",
                trace
                    .body
                    .lines()
                    .find(|line| line.starts_with("-- run status: "))
                    .unwrap_or("?")
            ),
        }
    }
}

/// Whether a capture has the script's first function of another, and as many
/// functions: how often some are made depends on the time.
fn is_complete(first: &str, live: &str) -> Result<bool> {
    let first: Value = serde_json::from_str(first)?;
    let live: Value = serde_json::from_str(live)?;
    let functions = |capture: &Value| capture["protos"].as_object().map(Map::len);
    // a string value, inline ({"s":hex}) or as a shared-section reference
    // ({"sr":id} into the dump's "strings")
    let text = |capture: &Value, node: &Value| -> Option<String> {
        if let Some(s) = node["s"].as_str() {
            return Some(s.to_owned());
        }
        let id = node["sr"].as_u64()?;
        capture["strings"]
            .as_array()
            .and_then(|strings| strings.get((id - 1) as usize))
            .and_then(Value::as_str)
            .map(str::to_owned)
    };
    let root = |capture: &Value| {
        let id = match &capture["root_callee"] {
            Value::String(id) => id.clone(),
            id => id.to_string(),
        };
        let proto = &capture["protos"][&id];
        (proto["__seq"].as_u64(), text(capture, &proto["__maker"]))
    };
    Ok(
        functions(&live).context("no prototypes")? >= functions(&first).unwrap_or_default()
            && root(&live) == root(&first),
    )
}

fn trim(text: &str, limit: usize) -> &str {
    &text[..text
        .char_indices()
        .nth(limit)
        .map_or(text.len(), |(index, _)| index)]
}

/// What one walk over the script gave.
pub struct Round {
    pub text: String,
    pub stats: Stats,
    /// Constants that the script has not decoded yet.
    pub requests: BTreeSet<String>,
    /// Changes of the script's data, which decide what it decodes.
    pub patches: String,
    /// The walked run of the script had these changes already.
    pub same_patches: bool,
    /// Nothing that the walk took for granted turned out to be wrong.
    pub settled: bool,
    /// It found out something that the next one can use.
    pub learned: bool,
    /// The live session answered all requests: only the next walk can tell
    /// whether later changes of the data make up for missing answers.
    pub live: bool,
    /// The time it took to answer them. The next walk knows the answers.
    pub waited: Duration,
}

/// One walk over the script, asking the live session for what it needs.
fn lift_round(
    engine: &mut devirt::Engine,
    runtime: &mut Runtime<'_>,
    patches: &str,
    deadline: &Deadline<'_>,
) -> Result<Round> {
    let live = runtime.live_fetch();
    loop {
        let capture = fs::read_to_string(&runtime.input.ppath)?;
        let mut waited = Duration::ZERO;
        let mut fetch = |request: &str, patches: &str| {
            let start = Instant::now();
            let answer = runtime.fetch(&[request.to_owned()], patches, &deadline.early());
            waited += start.elapsed();
            answer
        };
        let fetch: devirt::Fetch<'_> = &mut fetch;
        match engine.lift(&capture, patches, live.then_some(fetch), deadline) {
            Ok(round) => return Ok(Round { waited, ..round }),
            Err(error) if error.is::<devirt::Replaced>() => {}
            Err(error) => return Err(error),
        }
    }
}

/// How much of the script a lift has. A round that gets further finds more
/// functions, and more that it cannot lift: each missing block costs as much
/// as five functions. One that took something wrong for granted may have
/// mistakes: that counts as one in twenty functions.
fn worth(stats: &Stats, settled: bool) -> f64 {
    let functions = f64::from(stats.functions);
    let doubt = if settled { 0.0 } else { functions / 20.0 };
    functions - 5.0 * f64::from(stats.errors + stats.fallbacks) - doubt
}

struct Best {
    stats: Stats,
    worth: f64,
    file: PathBuf,
    round: i64,
}

pub fn run(
    harness: &Harness,
    ast: &Path,
    config: &Input<'_>,
    mut engine: devirt::Engine,
    deadline: &Deadline<'_>,
    checkpoint: &mut Option<Stats>,
) -> Result<Stats> {
    let mut runtime = Runtime::new(harness, config);
    // Otherwise the first request starts the session, and the walk over: that
    // saves scripts without requests a run.
    if runtime.live_fetch() && fs::metadata(&config.ppath)?.len() >= LARGE_DUMP {
        runtime.open(deadline);
    }
    let max = i64::from(config.args.devirt_rounds).min(setting("DEVIRT_MAX_FULL_LIFTS", 40)?);
    let stall_limit = setting("DEVIRT_BLOCK_STALL", 3)?;
    let round_budget = setting::<f64>("DEVIRT_ROUND_BUDGET", 240.0)?;
    let start = Instant::now();
    let mut requested = BTreeSet::new();
    let mut last_patches = String::new();
    let mut stalled = 0;
    let mut partial = false;
    let mut best: Option<Best> = None;
    let mut last_round = 0;
    let best_path = appended(&config.dpath, ".best");
    for round in 1..=max {
        last_round = round;
        if best.is_some() && deadline.is_late() {
            progress!("[*] no time for another round");
            break;
        }
        deadline.remaining()?;
        if best.is_some() && round_budget != 0.0 && start.elapsed().as_secs_f64() >= round_budget {
            progress!("[*] constant-round time budget reached");
            break;
        }
        let time = Instant::now();
        progress!("[*] devirtualizing (round {round})...");
        crate::ui::stage("lift", Some(round));
        let Round {
            text,
            stats,
            requests,
            patches,
            same_patches,
            settled,
            learned,
            live,
            waited,
        } = lift_round(&mut engine, &mut runtime, &last_patches, deadline)?;
        let new: Vec<_> = requests.difference(&requested).collect();
        progress!(
            "[*]   {} functions, {} unlifted blocks, {} unstructured jumps, {} new constant requests ({:.1}s)",
            stats.functions,
            stats.errors,
            stats.fallbacks,
            new.len(),
            time.elapsed().as_secs_f64()
        );
        if flag("DEVIRT_REQS") {
            for request in &new {
                progress!("[*]     request {request}");
            }
        }
        let worth = worth(&stats, settled);
        let complete = stats.errors == 0 && stats.fallbacks == 0;
        // (of two complete lifts the later one knew more)
        let improved = best
            .as_ref()
            .is_none_or(|current| worth > current.worth || complete && worth == current.worth);
        if improved {
            stalled = if best.as_ref().is_none_or(|current| {
                let before = &current.stats;
                stats.errors < before.errors || stats.functions > before.functions
            }) {
                0
            } else {
                stalled + 1
            };
            fs::write(&best_path, textpass::polish(ast, &text)?)?;
            best = Some(Best {
                stats,
                worth,
                file: best_path.clone(),
                round,
            });
        } else {
            stalled += 1;
        }
        // The live session has the changes that all walks so far found.
        let same_patches = if live {
            patches == last_patches
        } else {
            same_patches
        };
        // This lift only knew what the functions do from one that missed code.
        let outdated = learned && partial;
        partial = !complete;
        // What another run of the script would decode.
        let more =
            !new.is_empty() || !same_patches && !(requested.is_empty() && requests.is_empty());
        if round == max
            || settled && complete && !outdated
            || stall_limit > 0 && stalled >= stall_limit
            || settled && !learned && !more
        {
            break;
        }
        let next = start.elapsed() + time.elapsed().saturating_sub(waited);
        if round_budget != 0.0 && next.as_secs_f64() >= round_budget {
            progress!("[*] keeping the best lift within the constant-round time budget");
            break;
        }
        if improved {
            let path = appended(&config.dpath, ".partial");
            let mut file = BufWriter::new(fs::File::create(path)?);
            writeln!(
                file,
                "-- Intermediate lift; constant rounds remained when it was saved."
            )?;
            std::io::copy(&mut fs::File::open(&best_path)?, &mut file)?;
            writeln!(file)?;
            file.flush()?;
            *checkpoint = Some(stats);
        }
        requested.extend(requests);
        last_patches = patches;
        if !more || live {
            continue;
        }
        let paths: Vec<_> = requested.iter().cloned().collect();
        let now = Instant::now();
        let mut force = |requests: &[String]| runtime.force(requests, &last_patches, deadline);
        let result = force(&paths).or_else(|error| {
            if !allocation_error(&error) {
                return Err(error);
            }
            if flag("DEVIRT_MERGE") {
                let base = serde_json::from_reader(BufReader::new(fs::File::open(&config.ppath)?))?;
                let mut merge = Merge::new(base)?;
                let todo: Vec<_> = paths
                    .iter()
                    .filter(|path| !merge.has(path))
                    .cloned()
                    .collect();
                let mut budget = setting("DEVIRT_MERGE_BUDGET", 64)?;
                let count = merge_fitting(&mut force, &todo, &mut budget, &mut merge);
                if count != 0 {
                    progress!("[*]   merge: decoded {count} new constants across fitting subsets");
                    return Ok(serde_json::to_string(&merge.finish())?);
                }
            } else if flag("DEVIRT_BISECT") {
                let mut budget = setting("DEVIRT_BISECT_BUDGET", 24)?;
                if let Some((picked, line)) = bisect(&mut force, &paths, &mut budget) {
                    progress!(
                        "[*]   decoded {} of {} requested constants",
                        picked.len(),
                        paths.len()
                    );
                    return Ok(line);
                }
            }
            Err(error)
        });
        if flag("DEVIRT_TIMING") {
            progress!("[*]   constant run {:.1}s", now.elapsed().as_secs_f64());
        }
        match result {
            Ok(line) => fs::write(&config.ppath, line)?,
            Err(error) => {
                progress!(
                    "[!] constant request run gave no protos: {}",
                    trim(&format!("{error:#}"), 400)
                );
                break;
            }
        }
    }
    // More lifts with tentative bindings for the runtime stubs the
    // trusted binds could not name (see Dump::bind_inferred), with
    // constant rounds of their own: bodies lifted for the first time
    // ask for constants the trusted rounds never needed. Kept only if
    // the settled result is no worse by every measure and actually
    // lifts some of the stubs: a wrongly bound helper can lift
    // cleanly yet call through constants that were never decoded, and
    // that must not win.
    if flag("DEVIRT_TRIAL_DEBUG") {
        eprintln!(
            "[*] trial check: late={} best={}",
            deadline.is_late(),
            best.is_some()
        );
    }
    if !flag("DEVIRT_NO_TENTATIVE") && !deadline.is_late() {
        let stubs = |text: &str| text.matches("local function luraph_runtime").count();
        let markers = |text: &str| text.matches("--[[ constant not decoded ]]").count();
        let base = best.as_ref().and_then(|current| {
            fs::read_to_string(&current.file)
                .ok()
                .map(|text| (current.stats, text))
        });
        if let Some((base_stats, base_text)) = base {
            let base_stubs = stubs(&base_text);
            if flag("DEVIRT_TRIAL_DEBUG") {
                eprintln!("[*] trial base: stubs={base_stubs}");
            }
            if base_stubs > 0 {
                engine.set_tentative(true);
                let mut trial_patches = last_patches.clone();
                let mut seen: BTreeSet<String> = BTreeSet::new();
                let mut settled: Option<Round> = None;
                let mut last_markers = usize::MAX;
                for round_no in 0..4 {
                    if deadline.is_late() {
                        break;
                    }
                    let round = match lift_round(&mut engine, &mut runtime, &trial_patches, deadline) {
                        Ok(round) => round,
                        Err(error) => {
                            if flag("DEVIRT_TRIAL_DEBUG") {
                                eprintln!("[*] trial lift failed: {error:#}");
                            }
                            break;
                        }
                    };
                    let new: Vec<String> =
                        round.requests.difference(&seen).cloned().collect();
                    seen.extend(round.requests.iter().cloned());
                    trial_patches = round.patches.clone();
                    // Wrong binds poison the lift at once; more rounds
                    // decode constants, they do not unpoison it.
                    let hopeless = round.stats.share() < base_stats.share()
                        && round.stats.errors + round.stats.fallbacks
                            > base_stats.errors + base_stats.fallbacks;
                    // Marker holes from lost values do not decode away;
                    // stop once they sit over budget without shrinking.
                    let now_markers = round.text.matches("--[[ constant not decoded ]]").count();
                    let over_budget = now_markers
                        > markers(&base_text)
                            + 2 * base_stubs.saturating_sub(stubs(&round.text));
                    let blown = round_no >= 1 && over_budget && now_markers >= last_markers;
                    last_markers = now_markers;
                    settled = Some(round);
                    if new.is_empty() || hopeless || blown {
                        break;
                    }
                    let paths: Vec<String> = seen.iter().cloned().collect();
                    let mut force =
                        |requests: &[String]| runtime.force(requests, &trial_patches, deadline);
                    let forced = force(&paths)
                        .and_then(|line| fs::write(&config.ppath, line).map_err(Into::into));
                    if let Err(error) = forced {
                        if flag("DEVIRT_TRIAL_DEBUG") {
                            eprintln!("[*] trial force failed: {error:#}");
                        }
                        break;
                    }
                }
                engine.set_tentative(false);
                if let Some(round) = settled
                    && let Ok(text) = textpass::polish(ast, &round.text)
                {
                    let (s, b) = (&round.stats, &base_stats);
                    // A body lifted for the first time may expose a lost
                    // constant or two along the way (marked, honest
                    // holes); budget two per stub resolved. More than
                    // that means the binds were wrong, not unlucky.
                    let keep = s.functions >= b.functions
                        && s.share() >= b.share()
                        && stubs(&text) < base_stubs
                        && markers(&text)
                            <= markers(&base_text) + 2 * base_stubs.saturating_sub(stubs(&text))
                        && s.errors + s.fallbacks <= b.errors + b.fallbacks;
                    if flag("DEVIRT_TRIAL_DEBUG") {
                        eprintln!(
                            "[*] trial: funcs {}/{} share {:.1}/{:.1} stubs {}/{} markers {}/{} errs {}/{} keep={keep}",
                            s.functions,
                            b.functions,
                            s.share(),
                            b.share(),
                            stubs(&text),
                            base_stubs,
                            markers(&text),
                            markers(&base_text),
                            s.errors + s.fallbacks,
                            b.errors + b.fallbacks
                        );
                    }
                    if keep {
                        progress!(
                            "[*] inferred bindings lifted {} runtime stubs cleanly",
                            base_stubs - stubs(&text)
                        );
                        let _ = fs::write(&best_path, &text);
                        best = Some(Best {
                            stats: round.stats,
                            worth: 0.0,
                            file: best_path.clone(),
                            round: last_round,
                        });
                    }
                }
            }
        }
    }
    let best = best.context("at least one full lift is required")?;
    if best.round != last_round {
        progress!("[*] selected lift from round {}", best.round);
    }
    let mut text = textpass::finish(ast, &fs::read_to_string(&best.file)?)?;
    text.push('\n');
    fs::write(&config.dpath, text)?;
    Ok(best.stats)
}

fn allocation_error(error: &anyhow::Error) -> bool {
    format!("{error:#}").contains("block too big")
}

fn bisect(
    force: &mut impl FnMut(&[String]) -> Result<String>,
    requests: &[String],
    budget: &mut i64,
) -> Option<(Vec<String>, String)> {
    if *budget <= 0 || requests.is_empty() {
        return None;
    }
    *budget -= 1;
    match force(requests) {
        Ok(line) => return Some((requests.to_vec(), line)),
        Err(error) if requests.len() == 1 || !allocation_error(&error) => return None,
        Err(_) => {}
    }
    let (left, right) = requests.split_at(requests.len() / 2);
    let left = bisect(force, left, budget);
    let right = bisect(force, right, budget);
    match (left, right) {
        (Some(left), Some(right)) => {
            if *budget > 0 {
                *budget -= 1;
                let joined: Vec<_> = left.0.iter().chain(&right.0).cloned().collect();
                if let Ok(line) = force(&joined) {
                    return Some((joined, line));
                }
            }
            Some(if left.0.len() >= right.0.len() {
                left
            } else {
                right
            })
        }
        (left, right) => left.or(right),
    }
}

fn merge_fitting(
    force: &mut impl FnMut(&[String]) -> Result<String>,
    requests: &[String],
    budget: &mut i64,
    merge: &mut Merge,
) -> usize {
    if *budget <= 0 || requests.is_empty() {
        return 0;
    }
    *budget -= 1;
    match force(requests) {
        Ok(line) => match serde_json::from_str(&line)
            .context("invalid subset dump")
            .and_then(|dump| merge.subset(&dump))
        {
            Ok(count) => {
                progress!(
                    "[*]   merge: subset of {} fit -> +{count} constants",
                    requests.len()
                );
                count
            }
            Err(error) => {
                progress!("[!]   merge: subset merge failed ({error:#})");
                0
            }
        },
        Err(error) if requests.len() > 1 && allocation_error(&error) => {
            let (left, right) = requests.split_at(requests.len() / 2);
            merge_fitting(force, left, budget, merge) + merge_fitting(force, right, budget, merge)
        }
        Err(_) => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefers_the_lift_that_has_most_of_the_script() {
        let lift = |functions, errors| Stats {
            functions,
            errors,
            ..Stats::default()
        };
        assert!(worth(&lift(1644, 32), false) > worth(&lift(127, 5), false));
        assert!(worth(&lift(63, 10), false) > worth(&lift(1, 1), true));
        assert!(worth(&lift(42, 2), true) > worth(&lift(42, 2), false));
        // The share of missing blocks is larger, but far more is there.
        assert!(worth(&lift(1549, 40), false) > worth(&lift(348, 3), false));
        assert!(worth(&lift(565, 6), false) > worth(&lift(426, 2), false));
        assert!(worth(&lift(128, 0), true) > worth(&lift(130, 4), true));
    }

    #[test]
    fn a_live_capture_must_hold_the_first_one() {
        // Table ids belong to the process that wrote them: the root is found
        // by when and where it was made.
        let a = r#"{"root_callee":1,"protos":{"1":{"__seq":6,"__maker":{"s":"a"}},"4":{"__seq":9,"__maker":{"s":"b"}}}}"#;
        let b = r#"{"root_callee":3,"protos":{"2":{"__seq":9,"__maker":{"s":"b"}},"3":{"__seq":6,"__maker":{"s":"a"}}}}"#;
        assert!(is_complete(a, b).unwrap());
        let other_root = b.replace(r#""root_callee":3"#, r#""root_callee":2"#);
        assert!(!is_complete(a, &other_root).unwrap());
        let fewer = r#"{"root_callee":3,"protos":{"3":{"__seq":6,"__maker":{"s":"a"}}}}"#;
        assert!(!is_complete(a, fewer).unwrap());
        assert!(is_complete(fewer, b).unwrap());
    }
}
