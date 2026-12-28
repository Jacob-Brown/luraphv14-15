//! Job runner: executes a deobfuscator backend subprocess on an uploaded
//! file inside a per-job temp directory and collects the output.

use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::time::Duration;

use tokio::io::AsyncWriteExt;
use tokio::process::Command;

use crate::state::AppState;
use crate::util::{sanitize_filename, split_stem_ext, tail_chars};
use super::Backend;

/// Outcome of a single deobfuscation job.
#[derive(Debug)]
pub struct JobOutcome {
    pub ok: bool,
    pub input_name: String,
    pub output_name: Option<String>,
    pub output: Option<Vec<u8>>,
    pub backend: String,
    pub elapsed_secs: f64,
    /// Tail of combined stdout/stderr (for error reporting / logs).
    pub log_tail: String,
    pub error: Option<String>,
}

static JOB_COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Pick a backend by name, falling back to the configured default.
pub fn pick_backend<'a>(backends: &'a [Backend], name: Option<&str>, default: &str) -> &'a Backend {
    let wanted = name.unwrap_or(default);
    backends
        .iter()
        .find(|b| b.name.eq_ignore_ascii_case(wanted))
        .or_else(|| backends.first())
        .expect("at least one backend must be registered")
}

/// Run `backend` on `bytes` (named `filename`). Gated by the global
/// concurrency semaphore. Never panics; failures return `ok == false`.
pub async fn run_job(
    state: &AppState,
    backend: &Backend,
    filename: &str,
    bytes: &[u8],
) -> JobOutcome {
    let started = std::time::Instant::now();
    let input_name = sanitize_filename(filename);
    let (stem, _ext) = split_stem_ext(&input_name);
    let output_name = format!("{}{}", stem, backend.output_suffix);

    let make_err = |error: String, log_tail: String| JobOutcome {
        ok: false,
        input_name: input_name.clone(),
        output_name: None,
        output: None,
        backend: backend.name.clone(),
        elapsed_secs: started.elapsed().as_secs_f64(),
        log_tail,
        error: Some(error),
    };

    // Global concurrency gate.
    let _permit = match state.job_gate.acquire().await {
        Ok(p) => p,
        Err(_) => return make_err("job queue closed".into(), String::new()),
    };

    state.inc_jobs_run();
    let job_id = JOB_COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir: PathBuf = std::env::temp_dir()
        .join(format!("fischer-bot-{}-{}", std::process::id(), job_id));
    let input_path = dir.join(&input_name);
    let output_path = dir.join(&output_name);

    let result = async {
        tokio::fs::create_dir_all(&dir).await.map_err(|e| format!("temp dir: {e}"))?;
        {
            let mut f = tokio::fs::File::create(&input_path)
                .await
                .map_err(|e| format!("write input: {e}"))?;
            f.write_all(bytes).await.map_err(|e| format!("write input: {e}"))?;
        }

        let args: Vec<String> = backend
            .args
            .iter()
            .map(|a| {
                a.replace("{input}", &input_path.to_string_lossy())
                    .replace("{output}", &output_path.to_string_lossy())
            })
            .collect();
        if args.is_empty() {
            return Err("backend has no args configured".to_string());
        }

        let mut cmd = Command::new(&backend.bin);
        cmd.args(&args)
            .current_dir(&dir)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true);

        let child = cmd.spawn().map_err(|e| format!("spawn {}: {e}", backend.bin))?;
        let timeout = Duration::from_secs(backend.timeout(&state.config));
        let output = match tokio::time::timeout(timeout, child.wait_with_output()).await {
            Ok(Ok(o)) => o,
            Ok(Err(e)) => return Err(format!("wait: {e}")),
            Err(_) => return Err(format!("timed out after {timeout:?}")),
        };

        let stdout = String::from_utf8_lossy(&output.stdout).to_string();
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();
        let combined = if stderr.is_empty() {
            stdout
        } else if stdout.is_empty() {
            stderr
        } else {
            format!("{stdout}\n{stderr}")
        };

        if !output_path.exists() {
            let tail = tail_chars(&combined, 1200);
            if !output.status.success() {
                return Err(format!("backend exited with {}: {}", output.status, tail.trim()));
            }
            return Err(format!("backend produced no output file. Output: {}", tail.trim()));
        }

        let bytes_out = tokio::fs::read(&output_path)
            .await
            .map_err(|e| format!("read output: {e}"))?;
        Ok((bytes_out, tail_chars(&combined, 1200)))
    }
    .await;

    let _ = tokio::fs::remove_dir_all(&dir).await;

    match result {
        Ok((bytes_out, log_tail)) => {
            state.inc_jobs_ok();
            state.log(format!(
                "job ok: {input_name} via {} ({:.1}s, {} bytes)",
                backend.name,
                started.elapsed().as_secs_f64(),
                bytes_out.len()
            ));
            JobOutcome {
                ok: true,
                input_name,
                output_name: Some(output_name),
                output: Some(bytes_out),
                backend: backend.name.clone(),
                elapsed_secs: started.elapsed().as_secs_f64(),
                log_tail,
                error: None,
            }
        }
        Err(e) => {
            state.inc_jobs_failed();
            state.log(format!("job failed: {input_name} via {}: {e}", backend.name));
            make_err(e, String::new())
        }
    }
}

/// Whether `path` exists and is executable-ish (for status reporting).
pub fn binary_status(bin: &str) -> (bool, String) {
    let p = Path::new(bin);
    if p.components().count() > 1 {
        (p.exists(), bin.to_string())
    } else {
        // Bare name: rely on PATH resolution by the OS at spawn time.
        (true, format!("{bin} (PATH)"))
    }
}
