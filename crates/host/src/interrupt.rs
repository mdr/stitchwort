//! Cleaning up when a signal ends a command that has made temporary files or
//! started other programs (`build`): the programs are ended, the temporary
//! folders and any half-written output removed, and the signal then ends the
//! process as it would have.
//!
//! Only [`catch`] changes what a signal does. Without it the rest of this
//! module just records what there would be to clean up.

use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use nix::sys::signal::{self, SigSet, Signal};
use nix::unistd::Pid;

/// How long a program that was sent the signal has to end before it is
/// killed.
const PATIENCE: Duration = Duration::from_secs(5);

/// How long each step of [`clean_up`] on the disk may take before the
/// process ends without the rest. A disk that doesn't answer (a network
/// mount that has gone) must not keep Ctrl-C from ending the program.
const STEP_LIMIT: Duration = Duration::from_secs(1);

/// Whether [`catch`] has blocked the signals, so that a program started
/// since has to unblock them.
static CAUGHT: AtomicBool = AtomicBool::new(false);

/// What a signal would have to clean up. The clean-up's thread takes the
/// lock and keeps it until the process ends, so that no other thread can
/// start a program, make a folder or finish with one meanwhile.
static STATE: Mutex<State> = Mutex::new(State {
    next: 0,
    temporaries: Vec::new(),
    children: Vec::new(),
});

struct State {
    next: u64,
    temporaries: Vec<(u64, Temporary)>,
    children: Vec<u32>,
}

enum Temporary {
    /// Removed with what is in it.
    Folder(PathBuf),
    /// A file being written, removed if it is no longer as it was.
    Output {
        path: PathBuf,
        before: Option<Stamp>,
    },
}

/// What tells one state of a file from another.
type Stamp = (u64, u64, u64, i64, i64);

fn stamp(path: &Path) -> Option<Stamp> {
    let m = fs::symlink_metadata(path).ok()?;
    Some((m.dev(), m.ino(), m.len(), m.mtime(), m.mtime_nsec()))
}

fn state() -> MutexGuard<'static, State> {
    STATE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The signals that commonly end a program from outside.
pub const ENDING_SIGNALS: [Signal; 4] = [
    Signal::SIGINT,
    Signal::SIGTERM,
    Signal::SIGHUP,
    Signal::SIGQUIT,
];

/// Those of [`ENDING_SIGNALS`] that this process doesn't ignore: the ones to
/// catch. One it was started ignoring (`nohup`, or a script's `command &`)
/// must be left alone, since a blocked signal can be waited for though it is
/// ignored.
pub fn heeded_signals() -> SigSet {
    let mut set = SigSet::empty();
    for s in ENDING_SIGNALS {
        if !ignored(s) {
            set.add(s);
        }
    }
    set
}

fn ignored(s: Signal) -> bool {
    let mut now = std::mem::MaybeUninit::<libc::sigaction>::zeroed();
    // SAFETY: with no new action, `sigaction` only writes the current one
    // to `now`, which is zeroed and so initialised whatever it does.
    #[allow(unsafe_code)]
    unsafe {
        libc::sigaction(s as libc::c_int, std::ptr::null(), now.as_mut_ptr()) == 0
            && now.assume_init().sa_sigaction == libc::SIG_IGN
    }
}

/// Records that the signals are blocked, so that [`output`] unblocks them in
/// the programs it starts.
pub(crate) fn blocked() {
    CAUGHT.store(true, Ordering::Relaxed);
}

/// Ends the programs and removes the temporaries, for a signal thread that
/// is about to let `caught` end the process: do that straight after. Once
/// the clean-up is done nothing else gets done with either until then.
///
/// It is done on a thread of its own, since a step can wait for ever: for a
/// disk that doesn't answer, or for a lock held by a thread that is waiting
/// for one. This returns when it is done, or once a step has taken longer
/// than it may ([`STEP_LIMIT`]), or at once if the thread can't be started.
pub(crate) fn clean_up(caught: Signal) {
    let (step, steps) = mpsc::channel();
    let started = std::thread::Builder::new()
        .name("clean-up".into())
        .spawn(move || {
            // Each message says how long the step after it may take, and
            // `None` that there are no more. Nobody listens once a limit
            // has passed.
            let next = |limit| {
                let _ = step.send(limit);
            };
            let state = state();
            // It kills them itself after `PATIENCE`.
            next(Some(PATIENCE + STEP_LIMIT));
            end_children(&state.children, caught);
            next(Some(STEP_LIMIT));
            for (_, temporary) in &state.temporaries {
                temporary.remove();
                next(Some(STEP_LIMIT));
            }
            // A running program's `Files.write` in hand: its temporary file
            // goes, and its target stays as it was.
            let _writes = stitchwort_rt::files::remove_temporaries();
            next(None);
            // Both locks stay held until the process ends.
            loop {
                std::thread::park();
            }
        });
    if started.is_err() {
        return;
    }
    let mut limit = STEP_LIMIT;
    while let Ok(Some(next)) = steps.recv_timeout(limit) {
        limit = next;
    }
}

/// Blocks the signals that would end the process ([`heeded_signals`]) in
/// this thread and so in every thread started after it, and starts a thread
/// that waits for them and cleans up. Call before any other thread starts.
pub fn catch() {
    let set = heeded_signals();
    if set.iter().next().is_none() || set.thread_block().is_err() {
        return;
    }
    let started = std::thread::Builder::new()
        .name("interrupt".into())
        .spawn(move || {
            let Ok(caught) = set.wait() else { return };
            clean_up(caught);
            let mut one = SigSet::empty();
            one.add(caught);
            let _ = one.thread_unblock();
            let _ = signal::raise(caught);
            std::process::exit(128 + caught as i32);
        });
    if started.is_err() {
        // Without the thread nothing would see the signals: unblock them.
        let _ = set.thread_unblock();
    } else {
        blocked();
    }
}

/// Sends `caught` to each of `children` (Ctrl-C reaches them anyway, but a
/// signal sent to this process alone doesn't) and waits until the threads
/// that started them have collected them.
fn end_children(children: &[u32], caught: Signal) {
    let pids: Vec<Pid> = children.iter().map(|&c| Pid::from_raw(c as i32)).collect();
    for &pid in &pids {
        let _ = signal::kill(pid, caught);
    }
    let deadline = Instant::now() + PATIENCE;
    while pids.iter().any(|&pid| signal::kill(pid, None).is_ok()) {
        if Instant::now() > deadline {
            for &pid in &pids {
                let _ = signal::kill(pid, Signal::SIGKILL);
            }
            std::thread::sleep(Duration::from_millis(100));
            break;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

impl Temporary {
    fn remove(&self) {
        match self {
            Temporary::Folder(path) => {
                let _ = fs::remove_dir_all(path);
            }
            Temporary::Output { path, before } => {
                let now = stamp(path);
                // Never a device such as `/dev/null`.
                if now != *before && fs::metadata(path).is_ok_and(|m| m.is_file()) {
                    let _ = fs::remove_file(path);
                }
            }
        }
    }
}

/// A temporary folder or an output file that a signal removes while this
/// lives. Dropping it removes nothing. A drop waits for ever if a signal is
/// being acted on, so hold one across any report of a failure the signal
/// may have caused.
#[must_use]
pub struct Guard(u64);

impl Drop for Guard {
    fn drop(&mut self) {
        state().temporaries.retain(|(id, _)| *id != self.0);
    }
}

fn register(state: &mut State, temporary: Temporary) -> Guard {
    state.next += 1;
    state.temporaries.push((state.next, temporary));
    Guard(state.next)
}

/// Makes the folder `path`, to be removed if a signal ends the process.
pub fn create_folder(path: &Path) -> io::Result<Guard> {
    let mut state = state();
    fs::create_dir_all(path)?;
    Ok(register(&mut state, Temporary::Folder(path.to_path_buf())))
}

/// Has a signal remove the file `path`, if it has been written to since this
/// call.
pub fn writing(path: &Path) -> Guard {
    let before = stamp(path);
    register(
        &mut state(),
        Temporary::Output {
            path: path.to_path_buf(),
            before,
        },
    )
}

/// [`Command::output`], with the program ended if a signal ends this
/// process.
pub fn output(command: &mut Command) -> io::Result<Output> {
    if CAUGHT.load(Ordering::Relaxed) {
        let set = heeded_signals();
        // SAFETY: between `fork` and `exec` this only calls
        // `pthread_sigmask`, which is async-signal-safe.
        #[allow(unsafe_code)]
        unsafe {
            command.pre_exec(move || set.thread_unblock().map_err(io::Error::from));
        }
    }
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let (child, id) = {
        let mut state = state();
        let child = command.spawn()?;
        let id = child.id();
        state.children.push(id);
        (child, id)
    };
    let output = child.wait_with_output();
    if !output.as_ref().is_ok_and(|o| o.status.success()) {
        // Ctrl-C ends the program and reaches this process's signal thread
        // at the same moment: give that one time to take the lock, so that
        // the program's end isn't reported as a failure.
        std::thread::sleep(Duration::from_millis(100));
    }
    state().children.retain(|&c| c != id);
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A write stuck on a disk that doesn't answer holds the lock on the
    /// writes in hand: the signal still ends the process, a step's limit
    /// later. The clean-up's thread keeps [`STATE`] locked from here on, so
    /// no other test in this process may use it.
    #[test]
    fn a_clean_up_that_cannot_finish_is_given_up_after_its_limit() {
        let stuck = stitchwort_rt::files::remove_temporaries();
        let since = Instant::now();
        clean_up(Signal::SIGTERM);
        let took = since.elapsed();
        assert!(took >= STEP_LIMIT, "{took:?}");
        assert!(took < STEP_LIMIT * 4, "{took:?}");
        assert!(STATE.try_lock().is_err());
        drop(stuck);
    }

    #[test]
    fn an_ignored_signal_is_not_caught() {
        use nix::sys::signal::{SigHandler, signal};
        // SAFETY: the dispositions set here run no code.
        #[allow(unsafe_code)]
        let before = unsafe { signal(Signal::SIGHUP, SigHandler::SigIgn) }.expect("ignore");
        let set = heeded_signals();
        // SAFETY: as above, or the handler that was there.
        #[allow(unsafe_code)]
        unsafe { signal(Signal::SIGHUP, before) }.expect("restore");
        assert!(!set.contains(Signal::SIGHUP));
    }
}
