//! `run --js`'s side of the terminal (docs/proposals/terminal-io.md §4.7, §5):
//! waiting for Node, which puts the terminal back itself, and having it end
//! if this process is gone.

use std::fs::File;
use std::io;
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::MetadataExt;
use std::process::Command;
use std::sync::atomic::{AtomicU32, Ordering};

use nix::sys::signal::{self, Signal};
use rustix::io::{FdFlags, fcntl_setfd};
use stitchwort_host::interrupt::{ENDING_SIGNALS, heeded_signals};

/// What [`tie`] ties Node to this process with. Dropping it ends the run.
#[must_use]
pub struct Tie {
    _read: File,
    _write: io::PipeWriter,
}

/// Has `node`, whose last argument is the launcher so far, end soon after
/// this process does, however that is, `SIGKILL` included: Node inherits
/// the read end of a pipe whose write end only this process has, and the
/// operating system closes that with the process. (Linux's parent-death
/// signal follows the thread that started the child rather than the process,
/// and macOS has none.) Start `node`, and no other program, while the result
/// lives.
pub fn tie(node: &mut Command) -> io::Result<Tie> {
    let (read, write) = io::pipe()?;
    let read = File::from(OwnedFd::from(read));
    let inode = read.metadata()?.ino();
    fcntl_setfd(&read, FdFlags::empty())?;
    let option = stitchwort_js::run::PARENT_PIPE;
    node.arg(format!("{option}{}:{inode}", read.as_raw_fd()));
    Ok(Tie {
        _read: read,
        _write: write,
    })
}

/// The pid of the Node process of `run --js`, once started (0 before).
static NODE: AtomicU32 = AtomicU32::new(0);

/// Records the Node process that [`wait_for_node`]'s signal thread forwards
/// to.
pub fn set_node(pid: u32) {
    NODE.store(pid, Ordering::SeqCst);
}

/// Has `node`, whose last argument is the launcher or an option of its,
/// ignore the signals this process ignores (`nohup`, or a script's
/// `command &`): Node gives every signal its default action when it starts,
/// so it has to be told.
pub fn pass_on_ignored_signals(node: &mut Command) {
    let heeded = heeded_signals();
    let ignored: Vec<&str> = ENDING_SIGNALS
        .into_iter()
        .filter(|&s| !heeded.contains(s))
        .map(Signal::as_str)
        .collect();
    if !ignored.is_empty() {
        let option = stitchwort_js::run::IGNORED_SIGNALS;
        node.arg(format!("{option}{}", ignored.join(",")));
    }
}

/// For `run --js` (§4.7, §5): the terminal is Node's to put back, so this
/// process must outlive Node rather than die at the first Ctrl-C, or the
/// shell would get its prompt back before the terminal is restored. Blocks
/// `SIGINT`, `SIGTERM`, `SIGHUP` and `SIGQUIT`, less any this process ignores
/// ([`heeded_signals`]), in this thread and so in the
/// threads after it (a child process starts with none blocked), and starts a
/// thread that swallows them: the terminal's own `SIGINT` and `SIGQUIT`
/// reach Node directly, and `SIGTERM` and `SIGHUP` sent to this process alone
/// are passed on to Node. Call before any other thread starts.
pub fn wait_for_node() {
    let set = heeded_signals();
    if set.iter().next().is_none() || set.thread_block().is_err() {
        return;
    }
    let started = std::thread::Builder::new()
        .name("signals".into())
        .spawn(move || {
            while let Ok(caught) = set.wait() {
                let pid = NODE.load(Ordering::SeqCst);
                if matches!(caught, Signal::SIGTERM | Signal::SIGHUP)
                    && let Ok(pid) = i32::try_from(pid)
                    && pid > 0
                {
                    let _ = signal::kill(nix::unistd::Pid::from_raw(pid), caught);
                }
            }
        });
    if started.is_err() {
        let _ = set.thread_unblock();
    }
}
