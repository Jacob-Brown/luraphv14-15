use anyhow::{Context, Result};
use memchr::memmem;
use std::io::{self, Read, Write};
use std::process::{Child, ChildStdin, Command, ExitStatus, Stdio};
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicBool, Ordering},
    mpsc::{self, Receiver, RecvTimeoutError},
};
use std::thread;
use std::time::{Duration, Instant};

pub struct Limits<'a> {
    pub hard: Duration,
    pub idle: Option<Duration>,
    pub idle_on_stderr: bool,
    pub forward_stderr: bool,
    pub cancel: Option<&'a AtomicBool>,
    pub output_bytes: Option<usize>,
    /// The most memory the child may take, or 0.
    pub memory_kib: u64,
}

pub struct Output {
    pub status: ExitStatus,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub interrupted: Option<String>,
}

pub fn hidden(command: &mut Command) -> &mut Command {
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        command.creation_flags(0x08000000);
    }
    command
}

fn memory_limit(command: &mut Command, kib: u64) {
    #[cfg(target_os = "linux")]
    if kib > 0 {
        use std::os::unix::process::CommandExt;
        let bytes = kib.saturating_mul(1024) as libc::rlim_t;
        // Runs in the child before exec. Avoid allocations and locks here.
        unsafe {
            command.pre_exec(move || {
                let limit = libc::rlimit {
                    rlim_cur: bytes,
                    rlim_max: bytes,
                };
                libc::setrlimit(libc::RLIMIT_AS, &limit);
                Ok(())
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = (command, kib);
}

/// Ends a child when this value goes, or when this program does, even if it is
/// killed. Windows leaves children running otherwise.
#[cfg(windows)]
struct Guard {
    _job: std::os::windows::io::OwnedHandle,
}

#[cfg(windows)]
impl Guard {
    fn new(child: &Child, memory_kib: u64) -> Option<Self> {
        use std::ffi::c_void;
        use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
        const EXTENDED_LIMITS: u32 = 9;
        const PROCESS_MEMORY: u32 = 0x100;
        const KILL_ON_CLOSE: u32 = 0x2000;
        /// JOBOBJECT_EXTENDED_LIMIT_INFORMATION
        #[repr(C)]
        #[derive(Default)]
        struct Limits {
            times: [i64; 2],
            flags: u32,
            working_set: [usize; 2],
            processes: u32,
            affinity: usize,
            priority: [u32; 2],
            io: [u64; 6],
            process_memory: usize,
            job_memory: usize,
            peaks: [usize; 2],
        }
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn CreateJobObjectW(security: *const c_void, name: *const u16) -> *mut c_void;
            fn SetInformationJobObject(
                job: *mut c_void,
                class: u32,
                info: *const c_void,
                size: u32,
            ) -> i32;
            fn AssignProcessToJobObject(job: *mut c_void, process: *mut c_void) -> i32;
        }
        let mut limits = Limits {
            flags: KILL_ON_CLOSE,
            ..Limits::default()
        };
        if memory_kib > 0 {
            limits.flags |= PROCESS_MEMORY;
            limits.process_memory = usize::try_from(memory_kib.saturating_mul(1024)).ok()?;
        }
        // SAFETY: `limits` has the layout and size that the call expects, and
        // the job handle is checked, then owned.
        unsafe {
            let handle = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            if handle.is_null() {
                return None;
            }
            let job = OwnedHandle::from_raw_handle(handle);
            let is_set = SetInformationJobObject(
                handle,
                EXTENDED_LIMITS,
                (&raw const limits).cast(),
                size_of::<Limits>() as u32,
            ) != 0;
            (is_set && AssignProcessToJobObject(handle, child.as_raw_handle()) != 0)
                .then_some(Self { _job: job })
        }
    }
}

#[cfg(not(windows))]
struct Guard;

#[cfg(not(windows))]
impl Guard {
    fn new(_: &Child, _: u64) -> Option<Self> {
        None
    }
}

fn kill_group(child: &mut Child) {
    #[cfg(windows)]
    let killed = hidden(&mut Command::new("taskkill"))
        .args(["/pid", &child.id().to_string(), "/t", "/f"])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success());
    // Each child gets its own process group before exec.
    #[cfg(unix)]
    let killed = unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) == 0 };

    if !killed {
        let _ = child.kill();
    }
}

#[derive(Clone, Copy)]
pub struct Deadline<'a> {
    pub start: Instant,
    pub hard: Duration,
    pub cancel: &'a AtomicBool,
}

impl Deadline<'_> {
    /// When to finish with what there is, so that it can still be written.
    pub fn early(&self) -> Self {
        Self {
            hard: self.hard * 4 / 5,
            ..*self
        }
    }

    pub fn is_late(&self) -> bool {
        self.start.elapsed() >= self.early().hard
    }

    pub fn remaining(&self) -> Result<Duration> {
        if self.cancel.load(Ordering::Relaxed) {
            anyhow::bail!("another candidate completed");
        }
        self.hard
            .checked_sub(self.start.elapsed())
            .with_context(|| {
                format!(
                    "wall-clock limit of {:.1}s reached",
                    self.hard.as_secs_f64()
                )
            })
    }
}

pub struct Session {
    child: Child,
    input: ChildStdin,
    chunks: Receiver<io::Result<Vec<u8>>>,
    buffered: Vec<u8>,
    activity: Arc<Mutex<Instant>>,
    _guard: Option<Guard>,
}

impl Session {
    pub fn start(command: &mut Command, forward_stderr: bool, memory_kib: u64) -> Result<Self> {
        hidden(command);
        memory_limit(command, memory_kib);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .with_context(|| {
                format!(
                    "could not start {}",
                    command.get_program().to_string_lossy()
                )
            })?;
        let guard = Guard::new(&child, memory_kib);
        let input = child.stdin.take().unwrap();
        let mut stdout = child.stdout.take().unwrap();
        let (sender, chunks) = mpsc::sync_channel(16);
        let activity = Arc::new(Mutex::new(Instant::now()));
        let stderr_activity = Arc::clone(&activity);
        thread::spawn(move || {
            let mut buffer = vec![0; 64 * 1024];
            loop {
                match stdout.read(&mut buffer) {
                    Ok(0) => break,
                    Ok(count) => {
                        if sender.send(Ok(buffer[..count].to_vec())).is_err() {
                            break;
                        }
                    }
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    Err(error) => {
                        let _ = sender.send(Err(error));
                        break;
                    }
                }
            }
        });
        let mut stderr = child.stderr.take().unwrap();
        thread::spawn(move || {
            let mut buffer = [0; 8192];
            loop {
                match stderr.read(&mut buffer) {
                    Ok(0) => break,
                    Ok(count) => {
                        *stderr_activity.lock().unwrap() = Instant::now();
                        if forward_stderr {
                            let _ = io::stderr().lock().write_all(&buffer[..count]);
                        }
                    }
                    Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                }
            }
        });
        Ok(Self {
            child,
            input,
            chunks,
            buffered: Vec::new(),
            activity,
            _guard: guard,
        })
    }

    pub fn send(&mut self, bytes: &[u8]) -> Result<()> {
        self.input.write_all(bytes)?;
        Ok(self.input.flush()?)
    }

    pub fn receive(
        &mut self,
        end: &[u8],
        deadline: &Deadline<'_>,
        hard: Option<Duration>,
        idle: Option<Duration>,
        give_up: Option<(&[u8], Duration)>,
    ) -> Result<Vec<u8>> {
        let start = Instant::now();
        let finder = memmem::Finder::new(end);
        let mut cursor = 0;
        // When `give_up`'s needle appears in the output, the process has
        // shown it will not produce `end` soon (a salvaged dump from a
        // swallowed watchdog abort, in a run that would spin forever):
        // stop waiting a grace period after it first shows.
        let mut give_up_at: Option<Instant> = None;
        loop {
            if let Some(index) = finder.find(&self.buffered[cursor..]) {
                let at = cursor + index;
                let rest = self.buffered.split_off(at + end.len());
                let mut message = std::mem::replace(&mut self.buffered, rest);
                message.truncate(at);
                return Ok(message);
            }
            if let Some((needle, grace)) = give_up {
                if give_up_at.is_none()
                    && memmem::find(&self.buffered, needle).is_some()
                {
                    give_up_at = Some(Instant::now() + grace);
                }
                if give_up_at.is_some_and(|at| Instant::now() >= at) {
                    anyhow::bail!("gave up waiting (salvage dump seen, no end of run)");
                }
            }
            cursor = self.buffered.len().saturating_sub(end.len() - 1);
            let mut wait = deadline.remaining()?.min(Duration::from_millis(100));
            if let Some(hard) = hard {
                wait = wait.min(
                    hard.checked_sub(start.elapsed())
                        .context("reply timed out")?,
                );
            }
            if let Some(idle) = idle {
                let activity = (*self.activity.lock().unwrap()).max(start);
                wait = wait.min(
                    idle.checked_sub(activity.elapsed())
                        .context("no diagnostics")?,
                );
            }
            match self.chunks.recv_timeout(wait) {
                Ok(Ok(chunk)) => {
                    *self.activity.lock().unwrap() = Instant::now();
                    self.buffered.extend_from_slice(&chunk);
                }
                Ok(Err(error)) => return Err(error.into()),
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => {
                    let tail = self.buffered.len().saturating_sub(1200);
                    anyhow::bail!(
                        "process exited: {}",
                        String::from_utf8_lossy(&self.buffered[tail..])
                    );
                }
            }
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        if self.child.try_wait().ok().flatten().is_none() {
            kill_group(&mut self.child);
            let _ = self.child.wait();
        }
    }
}

fn start_reader(
    mut pipe: impl Read + Send + 'static,
    activity: Option<Arc<Mutex<Instant>>>,
    forward: bool,
    output_limit: Option<(usize, Arc<AtomicBool>)>,
) -> thread::JoinHandle<Vec<u8>> {
    thread::spawn(move || {
        let mut buffer = [0u8; 65536];
        let mut output = Vec::new();
        loop {
            match pipe.read(&mut buffer) {
                Ok(0) => break,
                Ok(n) => {
                    if let Some(activity) = &activity {
                        *activity.lock().unwrap() = Instant::now();
                    }
                    if forward {
                        let _ = io::stderr().lock().write_all(&buffer[..n]);
                    } else if let Some((max, exceeded)) = &output_limit
                        && output.len() + n > *max
                    {
                        exceeded.store(true, Ordering::Relaxed);
                        break;
                    } else {
                        output.extend_from_slice(&buffer[..n]);
                    }
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => break,
            }
        }
        output
    })
}

pub fn collect(command: &mut Command, limits: Limits<'_>) -> Result<Output> {
    hidden(command);
    memory_limit(command, limits.memory_kib);
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = command.spawn().with_context(|| {
        format!(
            "could not start {}",
            command.get_program().to_string_lossy()
        )
    })?;
    let _guard = Guard::new(&child, limits.memory_kib);
    let start = Instant::now();
    let activity = Arc::new(Mutex::new(start));
    let exceeded = Arc::new(AtomicBool::new(false));
    let output_limit = limits.output_bytes.map(|max| (max, Arc::clone(&exceeded)));
    let stdout = start_reader(
        child.stdout.take().unwrap(),
        (!limits.idle_on_stderr).then(|| Arc::clone(&activity)),
        false,
        output_limit.clone(),
    );
    let stderr = start_reader(
        child.stderr.take().unwrap(),
        Some(Arc::clone(&activity)),
        limits.forward_stderr,
        output_limit,
    );
    let mut interrupted = None;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if exceeded.load(Ordering::Relaxed) {
            interrupted = Some("process output limit reached".to_owned());
        } else if limits
            .cancel
            .is_some_and(|cancel| cancel.load(Ordering::Relaxed))
        {
            interrupted = Some("another candidate completed".to_owned());
        } else if start.elapsed() >= limits.hard {
            interrupted = Some(format!(
                "wall-clock limit of {:.1}s reached",
                limits.hard.as_secs_f64(),
            ));
        } else if let Some(idle) = limits.idle
            && activity.lock().unwrap().elapsed() >= idle
        {
            interrupted = Some(format!("no diagnostics for {:.1}s", idle.as_secs_f64()));
        }
        if interrupted.is_some() {
            kill_group(&mut child);
            break child.wait()?;
        }
        thread::sleep(Duration::from_millis(8));
    };
    let stdout = stdout.join().unwrap_or_default();
    let stderr = stderr.join().unwrap_or_default();
    if exceeded.load(Ordering::Relaxed) {
        interrupted = Some("process output limit reached".to_owned());
    }
    Ok(Output {
        status,
        stdout,
        stderr,
        interrupted,
    })
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    #[test]
    fn time_is_left_to_write_when_it_is_late() {
        let cancel = AtomicBool::new(false);
        let hard = Duration::from_secs(100);
        let since = |seconds| Deadline {
            start: Instant::now()
                .checked_sub(Duration::from_secs(seconds))
                .unwrap(),
            hard,
            cancel: &cancel,
        };
        assert!(!since(70).is_late());
        let late = since(90);
        assert!(late.is_late());
        assert!(late.remaining().is_ok());
        assert!(late.early().remaining().is_err());
    }

    #[test]
    fn a_child_ends_with_its_guard() {
        let mut child = hidden(&mut Command::new("ping"))
            .args(["-n", "60", "127.0.0.1"])
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        let guard = Guard::new(&child, 1024 * 1024);
        assert!(guard.is_some());
        thread::sleep(Duration::from_millis(100));
        assert!(child.try_wait().unwrap().is_none());
        drop(guard);
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() {
            assert!(start.elapsed() < Duration::from_secs(20), "still running");
            thread::sleep(Duration::from_millis(10));
        }
    }
}
