//! Keys mode on a Unix terminal, for `stitchwort run` and `run --reference`
//! (docs/proposals/terminal-io.md §4.3, §5): what `IO.console` and
//! `IO.keysMode` do there, and putting the terminal back however the run
//! ends.
//!
//! - **Keys mode** turns off line editing, echo, `IEXTEN`, `IXON` and
//!   `ICRNL` on standard input, if it's a terminal, and the suspend
//!   character, but keeps `ISIG`, so Ctrl-C and Ctrl-\ still stop the program
//!   (D1248). On standard output, if it's a terminal, it switches to the
//!   alternate screen, hides the cursor and turns off line wrapping. Changes
//!   use `TCSANOW`, so typed-ahead keys survive a switch (§4.4).
//! - **What was changed** is kept in [`KEYS`], so that whatever ends the run
//!   can undo exactly that: [`Restore`] when `run_main` returns (an
//!   unhandled `Fail` or `E-IO` included) or unwinds from a panic, the panic
//!   hook before the message is shown, and the signal thread
//!   ([`catch_signals`]) for `SIGINT`, `SIGTERM`, `SIGHUP` and `SIGQUIT`.

use std::io::{self, IsTerminal, Write};
use std::sync::{Mutex, MutexGuard};

use nix::sys::signal::{self, SigSet};
use nix::sys::termios::{
    self, InputFlags, LocalFlags, OutputFlags, SetArg, SpecialCharacterIndices, Termios,
};
use stitchwort_rt::host::{ConsoleInfo, RunError, Terminal};

/// Alternate screen, hidden cursor, no line wrapping.
const ENTER_SCREEN: &[u8] = b"\x1b[?1049h\x1b[?25l\x1b[?7l";
/// The reverse, in the reverse order.
const LEAVE_SCREEN: &[u8] = b"\x1b[?7h\x1b[?25h\x1b[?1049l";

/// What keys mode changed, to undo it.
struct Saved {
    /// Standard input's settings before, if it's a terminal.
    settings: Option<Termios>,
    /// Whether the screen setup was written to standard output.
    screen: bool,
}

/// Keys mode, while it's on. Shared with the signal thread.
static KEYS: Mutex<Option<Saved>> = Mutex::new(None);

/// What a program has printed that hasn't reached descriptor 1 yet
/// ([`ProgramOutput`]). A static, so the signal thread can flush it when a
/// signal ends the run (SW-1635).
static PENDING: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// How much [`ProgramOutput`] collects before it writes.
const PENDING_LIMIT: usize = 8192;

/// What the signal thread does after putting the terminal back, before the
/// signal ends the process ([`on_signal`]).
static ON_SIGNAL: Mutex<Option<Box<dyn Fn() + Send>>> = Mutex::new(None);

/// Has the signal thread ([`catch_signals`]) run `report` when a signal
/// ends the run, after the terminal is put back: `run --profile` prints
/// the profile of an interrupted run this way.
pub fn on_signal(report: impl Fn() + Send + 'static) {
    *ON_SIGNAL
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner()) = Some(Box::new(report));
}

fn keys() -> MutexGuard<'static, Option<Saved>> {
    // A panic while it was held changes nothing that matters here.
    KEYS.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Writes `bytes` to standard output's descriptor directly, past Rust's
/// buffer and lock: the program's output is flushed first, and the signal
/// thread can't wait for a lock the main thread holds.
fn write_raw(bytes: &[u8]) -> io::Result<()> {
    let mut rest = bytes;
    while !rest.is_empty() {
        match rustix::io::write(io::stdout(), rest) {
            Ok(n) => rest = &rest[n..],
            Err(rustix::io::Errno::INTR) => {}
            Err(e) => return Err(e.into()),
        }
    }
    Ok(())
}

/// Standard output for a program run by `stitchwort run`: buffered like a
/// `BufWriter` (8 KiB, written when full, on `flush` and on drop), but the
/// buffer is [`PENDING`], so that the signal thread ([`catch_signals`]) can
/// write what's left when `timeout` or Ctrl-C ends the run. A buffer owned
/// by the main thread's stack would be lost with the process (SW-1635).
///
/// Writes go straight to descriptor 1 ([`write_raw`]), not through Rust's
/// `Stdout`, whose own line buffer would hold the last partial line.
pub struct ProgramOutput;

impl ProgramOutput {
    fn pending() -> MutexGuard<'static, Vec<u8>> {
        PENDING
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn drain(buffer: &mut Vec<u8>) -> io::Result<()> {
        let result = write_raw(buffer);
        buffer.clear();
        result
    }
}

impl Write for ProgramOutput {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let mut buffer = Self::pending();
        if buffer.len() + bytes.len() > PENDING_LIMIT {
            Self::drain(&mut buffer)?;
        }
        if bytes.len() >= PENDING_LIMIT {
            write_raw(bytes)?;
        } else {
            buffer.extend_from_slice(bytes);
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Self::drain(&mut Self::pending())
    }
}

impl Drop for ProgramOutput {
    fn drop(&mut self) {
        let _ = self.flush();
    }
}

/// Writes what the program printed and hasn't been written, from the signal
/// thread. The main thread holds [`PENDING`] only to copy bytes in, or to
/// write them out: if it is stuck in a write to a pipe nobody reads, this
/// gives up after a moment and lets the signal end the process.
fn flush_program_output() {
    for _ in 0..200 {
        match PENDING.try_lock() {
            Ok(mut buffer) => return drop(ProgramOutput::drain(&mut buffer)),
            Err(std::sync::TryLockError::Poisoned(p)) => {
                return drop(ProgramOutput::drain(&mut p.into_inner()));
            }
            Err(std::sync::TryLockError::WouldBlock) => {
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
        }
    }
}

/// Undoes `saved`, as far as it can: errors are ignored, since there's
/// nothing better to do after a crash or a signal.
fn undo(saved: Saved) {
    if saved.screen {
        let _ = write_raw(LEAVE_SCREEN);
    }
    if let Some(settings) = saved.settings {
        let _ = termios::tcsetattr(io::stdin(), SetArg::TCSANOW, &settings);
    }
}

/// Leaves keys mode if it's on.
pub fn restore() {
    if let Some(saved) = keys().take() {
        undo(saved);
    }
}

/// Leaves keys mode when dropped: when the run returns, however it ended,
/// or unwinds from a panic.
pub struct Restore;

impl Drop for Restore {
    fn drop(&mut self) {
        restore();
    }
}

/// Blocks `SIGINT`, `SIGTERM`, `SIGHUP` and `SIGQUIT`, less any the process
/// ignores, in this thread and so in every thread started after it, and
/// starts a thread that waits for them: it leaves keys mode if it's on, ends
/// and removes what [`crate::interrupt`] has recorded, then lets the signal
/// end the process as it would have (§5). Also puts the terminal back before a
/// panic's message is shown. Call before any other thread starts.
pub fn catch_signals() {
    let set = crate::interrupt::heeded_signals();
    if set.iter().next().is_some() && !wait_for(set) {
        return;
    }
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        // Not `restore`: a panic while this thread holds the lock would
        // wait for itself.
        let held = match KEYS.try_lock() {
            Ok(mut keys) => keys.take(),
            Err(std::sync::TryLockError::Poisoned(p)) => p.into_inner().take(),
            Err(std::sync::TryLockError::WouldBlock) => None,
        };
        if let Some(saved) = held {
            undo(saved);
        }
        previous(info);
    }));
}

/// [`catch_signals`]'s thread for `set`; `false` if it couldn't be started.
fn wait_for(set: SigSet) -> bool {
    if set.thread_block().is_err() {
        return false;
    }
    let started = std::thread::Builder::new()
        .name("signals".into())
        .spawn(move || {
            let Ok(caught) = set.wait() else { return };
            // First, so it lands before the screen is put back.
            flush_program_output();
            restore();
            if let Ok(hook) = ON_SIGNAL.try_lock()
                && let Some(report) = &*hook
            {
                report();
            }
            // After the report, which may still want a temporary file.
            let _held = crate::interrupt::clean_up(caught);
            // Unblocked in this thread only, with its default action, the
            // signal ends the process with the status a shell expects.
            let mut one = SigSet::empty();
            one.add(caught);
            let _ = one.thread_unblock();
            let _ = signal::raise(caught);
            std::process::exit(128 + caught as i32);
        });
    if started.is_err() {
        // Without the thread nothing would see the signals: unblock them.
        let _ = set.thread_unblock();
        return false;
    }
    crate::interrupt::blocked();
    true
}

/// The host's terminal for `IO.console` and `IO.keysMode`.
pub struct UnixTerminal;

impl Terminal for UnixTerminal {
    fn console(&mut self) -> ConsoleInfo {
        let output_is_terminal = io::stdout().is_terminal();
        // 0 by 0 when the size isn't known: a fresh pseudo-terminal's.
        let (columns, rows) = if output_is_terminal {
            rustix::termios::tcgetwinsize(io::stdout())
                .map(|size| (size.ws_col.into(), size.ws_row.into()))
                .unwrap_or((0, 0))
        } else {
            (0, 0)
        };
        ConsoleInfo {
            input_is_terminal: io::stdin().is_terminal(),
            output_is_terminal,
            columns,
            rows,
        }
    }

    fn keys_mode(&mut self, on: bool, output: &mut dyn Write) -> Result<(), RunError> {
        if keys().is_some() == on {
            return Ok(());
        }
        // What the program wrote comes first.
        output.flush().map_err(RunError::Write)?;
        let mut keys = keys();
        if on {
            let settings = if io::stdin().is_terminal() {
                let before =
                    termios::tcgetattr(io::stdin()).map_err(|e| RunError::Terminal(e.into()))?;
                termios::tcsetattr(io::stdin(), SetArg::TCSANOW, &keys_settings(&before))
                    .map_err(|e| RunError::Terminal(e.into()))?;
                Some(before)
            } else {
                None
            };
            let screen = io::stdout().is_terminal();
            // Saved before writing, so a failed write is still undone.
            *keys = Some(Saved { settings, screen });
            if screen {
                write_raw(ENTER_SCREEN).map_err(RunError::Write)?;
            }
        } else if let Some(saved) = keys.take() {
            if saved.screen {
                write_raw(LEAVE_SCREEN).map_err(RunError::Write)?;
            }
            if let Some(settings) = saved.settings {
                termios::tcsetattr(io::stdin(), SetArg::TCSANOW, &settings)
                    .map_err(|e| RunError::Terminal(e.into()))?;
            }
        }
        Ok(())
    }
}

/// `before` with keys mode's changes (§4.3).
fn keys_settings(before: &Termios) -> Termios {
    let mut keys = before.clone();
    keys.local_flags
        .remove(LocalFlags::ICANON | LocalFlags::ECHO | LocalFlags::IEXTEN);
    keys.input_flags
        .remove(InputFlags::IXON | InputFlags::ICRNL);
    // Frames end their lines with CR LF themselves; the terminal must not
    // turn that LF into CR LF again (CR CR LF).
    keys.output_flags.remove(OutputFlags::ONLCR);
    // A read returns as soon as there's one byte.
    keys.control_chars[SpecialCharacterIndices::VMIN as usize] = 1;
    keys.control_chars[SpecialCharacterIndices::VTIME as usize] = 0;
    // Ctrl-Z is a key, `Ctrl 'z'`: a suspended program would leave the
    // shell's terminal in keys mode.
    keys.control_chars[SpecialCharacterIndices::VSUSP as usize] = termios::_POSIX_VDISABLE;
    keys
}
