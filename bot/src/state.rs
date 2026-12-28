//! Shared application state: config, counters, log ring buffer, job gate.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use tokio::sync::{mpsc, Mutex, Semaphore};

use crate::config::Config;
use crate::deobfuscators::Backend;
use crate::util::now_hms;

/// Commands sent to the gateway supervisor task.
#[derive(Debug, Clone, Copy)]
pub enum Cmd {
    Start,
    Stop,
}

/// Live counters / status shown on the control website.
#[derive(Debug, Default)]
pub struct Stats {
    pub jobs_run: AtomicU64,
    pub jobs_ok: AtomicU64,
    pub jobs_failed: AtomicU64,
    pub gateway_running: AtomicBool,
    pub guilds: AtomicU64,
    pub started_at: Option<Instant>,
}

pub struct AppState {
    pub config: Config,
    pub backends: Vec<Backend>,
    pub stats: Stats,
    pub logs: Arc<Mutex<VecDeque<String>>>,
    /// Limits concurrent deobfuscation subprocesses.
    pub job_gate: Semaphore,
    /// HTTP client for downloading attachments.
    pub http: reqwest::Client,
    /// Channel to the gateway supervisor.
    pub gateway_cmd: mpsc::UnboundedSender<Cmd>,
    pub bot_username: Mutex<Option<String>>,
}

static STATE: OnceLock<std::sync::Arc<AppState>> = OnceLock::new();

pub fn init(state: std::sync::Arc<AppState>) {
    let _ = STATE.set(state);
}

pub fn state() -> std::sync::Arc<AppState> {
    STATE.get().expect("AppState not initialized").clone()
}

impl AppState {
    /// Append a timestamped line to the in-memory log (also prints to stdout).
    pub fn log(&self, msg: impl std::fmt::Display) {
        let line = format!("[{}] {}", now_hms(), msg);
        println!("{line}");
        if let Ok(mut logs) = self.logs.try_lock() {
            logs.push_back(line);
            while logs.len() > 300 {
                logs.pop_front();
            }
        } else {
            // Contended: spawn a blocking append (rare, log volume is low).
            let logs = self.logs.clone();
            let line2 = line.clone();
            tokio::spawn(async move {
                let mut l = logs.lock().await;
                l.push_back(line2);
                while l.len() > 300 {
                    l.pop_front();
                }
            });
        }
    }

    pub async fn log_lines(&self) -> Vec<String> {
        self.logs.lock().await.iter().cloned().collect()
    }

    pub fn inc_jobs_run(&self) {
        self.stats.jobs_run.fetch_add(1, Ordering::Relaxed);
    }
    pub fn inc_jobs_ok(&self) {
        self.stats.jobs_ok.fetch_add(1, Ordering::Relaxed);
    }
    pub fn inc_jobs_failed(&self) {
        self.stats.jobs_failed.fetch_add(1, Ordering::Relaxed);
    }
    pub fn set_gateway_running(&self, running: bool) {
        self.stats.gateway_running.store(running, Ordering::Relaxed);
    }
    pub fn set_guilds(&self, n: u64) {
        self.stats.guilds.store(n, Ordering::Relaxed);
    }

    pub fn uptime_secs(&self) -> u64 {
        self.stats
            .started_at
            .map(|t| t.elapsed().as_secs())
            .unwrap_or(0)
    }
}
