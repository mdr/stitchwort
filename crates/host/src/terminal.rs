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
//!   The handler of a fault, such as a stack overflow, can't take that lock,
//!   and goes by a copy ([`undo_in_fault`]).

use std::io::{self, IsTerminal, Write};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};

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

/// What [`undo_in_fault`] has to undo: [`FAULT_SETTINGS`] and
/// [`FAULT_SCREEN`], or 0 outside keys mode.
static IN_FAULT: AtomicU8 = AtomicU8::new(0);
/// The bit of [`IN_FAULT`] for standard input's settings.
const FAULT_SETTINGS: u8 = 1;
/// The bit of [`IN_FAULT`] for the screen.
const FAULT_SCREEN: u8 = 2;

/// Standard input's settings when keys mode was last turned on, or null.
/// Never freed, as a handler may be reading them.
static SETTINGS_BEFORE: AtomicPtr<libc::termios> = AtomicPtr::new(std::ptr::null_mut());

/// Notes `saved` for [`undo_in_fault`]. Called with [`KEYS`] held.
fn note_for_fault(saved: &Saved) {
    let mut undo = 0;
    if let Some(settings) = &saved.settings {
        let known = SETTINGS_BEFORE.load(Ordering::Relaxed);
        // SAFETY: null, or a box leaked below, which nothing writes to.
        #[allow(unsafe_code)]
        let known = unsafe { known.as_ref() };
        // A program that prints between its frames turns keys mode on many
        // times, from the same settings: leaked once.
        if known.is_none_or(|known| Termios::from(*known) != *settings) {
            let settings = Box::leak(Box::new(libc::termios::from(settings.clone())));
            SETTINGS_BEFORE.store(settings, Ordering::Release);
        }
        undo |= FAULT_SETTINGS;
    }
    if saved.screen {
        undo |= FAULT_SCREEN;
    }
    IN_FAULT.store(undo, Ordering::Release);
}

/// Leaves keys mode if it's on, from the handler of a signal that ends the
/// process at once ([`crate::stack`]).
///
/// It is async-signal-safe: it reads atomics and settings that never change
/// once noted, and calls only `write` and `tcsetattr`, which POSIX lists as
/// safe in a handler. What the program printed that is still held is lost.
pub(crate) fn undo_in_fault() {
    let undo = IN_FAULT.swap(0, Ordering::Acquire);
    if undo & FAULT_SCREEN != 0 {
        // SAFETY: writes a static buffer.
        #[allow(unsafe_code)]
        unsafe {
            libc::write(1, LEAVE_SCREEN.as_ptr().cast(), LEAVE_SCREEN.len());
        }
    }
    let settings = SETTINGS_BEFORE.load(Ordering::Acquire);
    if undo & FAULT_SETTINGS != 0 && !settings.is_null() {
        // SAFETY: a box that `note_for_fault` leaked.
        #[allow(unsafe_code)]
        unsafe {
            libc::tcsetattr(0, libc::TCSANOW, settings);
        }
    }
}

/// What a program has printed that hasn't reached descriptor 1 yet
/// ([`ProgramOutput`]). A static, so the signal thread can flush it when a
/// signal ends the run (SW-1635).
static PENDING: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// How much [`ProgramOutput`] collects before it writes.
const PENDING_LIMIT: usize = 8192;

/// How long output may be held once [`write_held_output_soon`] is on: short
/// enough that a person or a log reader sees a line as it is printed, long
/// enough that a program printing a million lines still writes them a
/// buffer at a time (at most 50 more writes a second).
const HELD_FOR: Duration = Duration::from_millis(20);

/// Whether [`write_held_output_soon`]'s thread is running.
static SOON: AtomicBool = AtomicBool::new(false);

/// Wakes [`write_held_output_soon`]'s thread when [`PENDING`] gets its
/// first bytes.
static HELD: Condvar = Condvar::new();

/// Whether [`LATE_ERROR`] holds an error: read on every write, so an atomic.
static FAILED_LATE: AtomicBool = AtomicBool::new(false);

/// The error of a write [`write_held_output_soon`]'s thread made, for the
/// program's next write or flush to report as its own.
static LATE_ERROR: Mutex<Option<io::Error>> = Mutex::new(None);

/// What the signal thread does after putting the terminal back, before the
/// signal ends the process.
enum Last {
    /// [`on_signal`]'s.
    Report(Box<dyn FnOnce() + Send>),
    /// [`on_signal_hand_over`]'s.
    HandOver {
        ask: Box<dyn FnOnce() + Send>,
        writing_since: Box<dyn Fn() -> Option<Instant> + Send>,
    },
}

static ON_SIGNAL: Mutex<Option<Last>> = Mutex::new(None);

fn last_of_all(last: Last) {
    *ON_SIGNAL
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner()) = Some(last);
}

/// Has the signal thread ([`catch_signals`]) run `report` when a signal
/// ends the run, after the terminal is put back: `run --profile` prints
/// the profile of an interrupted run this way. It has [`REPORT_LIMIT`].
pub fn on_signal(report: impl FnOnce() + Send + 'static) {
    last_of_all(Last::Report(Box::new(report)));
}

/// Has the signal thread run `ask` when a signal ends the run, which has
/// another thread end the process in its own time. The signal ends it all
/// the same if a second one comes, or if that thread has waited for
/// [`REPORT_LIMIT`] for one piece of its output to be taken:
/// `writing_since` says since when it has been writing one.
pub fn on_signal_hand_over(
    ask: impl FnOnce() + Send + 'static,
    writing_since: impl Fn() -> Option<Instant> + Send + 'static,
) {
    last_of_all(Last::HandOver {
        ask: Box::new(ask),
        writing_since: Box::new(writing_since),
    });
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

/// Standard output for a program run by `stitchwort run`, and for a built
/// program (which also asks for [`write_held_output_soon`]): buffered like a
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

    /// The error of a write made on the program's behalf since its last
    /// write or flush, if there was one.
    fn late_error() -> io::Result<()> {
        if !FAILED_LATE.swap(false, Ordering::Relaxed) {
            return Ok(());
        }
        let error = LATE_ERROR
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .take();
        error.map_or(Ok(()), Err)
    }
}

/// From now on, what the program has printed is written within
/// [`HELD_FOR`] of its first held byte, not only when the buffer fills,
/// the program reads or it ends: so a line printed before a long
/// computation, or before waiting for something other than standard input,
/// is seen. For built programs; `stitchwort run` doesn't ask for it.
///
/// A thread does it, since a program that is computing makes no call that
/// could. It leaves the buffer alone in keys mode, where a frame is drawn
/// with many prints and shown whole at the next read. An error it meets is
/// the program's next write's ([`LATE_ERROR`]). If the thread can't be
/// started, output is held as before.
pub fn write_held_output_soon() {
    if SOON.swap(true, Ordering::Relaxed) {
        return;
    }
    let started = std::thread::Builder::new().name("output".into()).spawn(|| {
        loop {
            let mut buffer = ProgramOutput::pending();
            while buffer.is_empty() {
                buffer = HELD
                    .wait(buffer)
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
            }
            drop(buffer);
            std::thread::sleep(HELD_FOR);
            // Never both locks at once: the signal thread takes them
            // one after the other too.
            let in_keys_mode = KEYS.try_lock().is_ok_and(|keys| keys.is_some());
            if in_keys_mode {
                continue;
            }
            let mut buffer = ProgramOutput::pending();
            if let Err(e) = ProgramOutput::drain(&mut buffer) {
                *LATE_ERROR
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner()) = Some(e);
                FAILED_LATE.store(true, Ordering::Relaxed);
            }
        }
    });
    if started.is_err() {
        SOON.store(false, Ordering::Relaxed);
    }
}

impl Write for ProgramOutput {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.write_vectored(&[io::IoSlice::new(bytes)])
    }

    /// All of `parts` under one lock, so that a signal's flush
    /// ([`flush_program_output`]), which waits for the lock, can't come
    /// between a printed text and the end of its line.
    fn write_vectored(&mut self, parts: &[io::IoSlice<'_>]) -> io::Result<usize> {
        // The lock first: the output thread holds it until it has stored the
        // error of a write it is making.
        let mut buffer = Self::pending();
        Self::late_error()?;
        let mut written = 0;
        for bytes in parts {
            if buffer.len() + bytes.len() > PENDING_LIMIT {
                Self::drain(&mut buffer)?;
            }
            if bytes.len() >= PENDING_LIMIT {
                write_raw(bytes)?;
            } else {
                let first = buffer.is_empty() && !bytes.is_empty();
                buffer.extend_from_slice(bytes);
                if first && SOON.load(Ordering::Relaxed) {
                    HELD.notify_one();
                }
            }
            written += bytes.len();
        }
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        let mut buffer = Self::pending();
        Self::late_error()?;
        Self::drain(&mut buffer)
    }
}

impl Drop for ProgramOutput {
    fn drop(&mut self) {
        let _ = self.flush();
    }
}

/// How long a signal waits for what the program has printed to be written,
/// before it ends the process without the rest.
const LAST_OUTPUT_LIMIT: Duration = Duration::from_millis(500);

/// How long a signal waits for the report of an interrupted run
/// ([`on_signal`]). The report is what the run was for, and it may have to
/// wait for a text of the program's that a slow reader is still taking, so
/// this is much more than [`LAST_OUTPUT_LIMIT`]; but standard error may be a
/// pipe that nobody reads, and then the signal must still end the run. A
/// second signal ends the wait at once.
const REPORT_LIMIT: Duration = Duration::from_secs(10);

/// How soon after a signal another is the same request, not a second one:
/// `timeout` and a closing terminal can send one more than once. As under
/// `run --js` (`SAME_REQUEST_MS` in `crates/js/src/run.rs`).
const SAME_REQUEST: Duration = Duration::from_millis(200);

/// Whether a signal at `again` is the request that one at `first` made
/// already ([`SAME_REQUEST`]).
fn same_request(first: Instant, again: Instant) -> bool {
    again.saturating_duration_since(first) <= SAME_REQUEST
}

/// What the thread that ends the process waits for.
#[derive(PartialEq)]
enum Note {
    /// One of the streams has all that it was given ([`last_writes`]).
    Written,
    /// A second signal: wait no longer.
    Hurry,
    /// The report is written ([`last_report`]).
    Reported,
}

/// That the process is ending, for whichever thread takes the next signal:
/// two may be waiting for one, [`wait_for`]'s and [`last_writes`]'s, and the
/// system gives it to either.
struct Ending {
    /// When the signal that ends the process came.
    asked: Instant,
    notes: Sender<Note>,
}

impl Ending {
    /// Begins the end that a signal at `asked` asks for, with what will be
    /// noted of it. `None` if it has begun already: then this is a second
    /// signal, which is noted, unless it is the first one again
    /// ([`SAME_REQUEST`]).
    fn begin(
        ending: &Mutex<Option<Ending>>,
        asked: Instant,
    ) -> Option<(Sender<Note>, Receiver<Note>)> {
        let mut ending = ending
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(begun) = &*ending {
            if !same_request(begun.asked, asked) {
                let _ = begun.notes.send(Note::Hurry);
            }
            return None;
        }
        let (notes, noted) = channel();
        *ending = Some(Ending {
            asked,
            notes: notes.clone(),
        });
        Some((notes, noted))
    }
}

/// The end of this process, once it has begun.
static ENDING: Mutex<Option<Ending>> = Mutex::new(None);

/// Has what the program printed written before a signal ends the process,
/// and then `message`, for standard error, if there is one: what is held of
/// standard output, and before it a write to either stream that the program
/// has begun. A write holds its stream's lock ([`PENDING`], and Rust's own
/// for standard error), so waiting for the lock is waiting for the write: a
/// text larger than a pipe holds goes out as fast as its reader takes it
/// (SW-9008, SW-9040). [`LAST_OUTPUT_LIMIT`] is for both together, and a
/// second signal ends the wait at once. Whether one did.
fn last_writes(message: Option<String>, notes: &Sender<Note>, noted: &Receiver<Note>) -> bool {
    // Each on a thread of its own, waited for only so long: any of these
    // writes can wait for ever, when its stream is a pipe that is full and
    // nobody reads, and the signal must still end the process.
    let writer = |name: &str, write: Box<dyn FnOnce() + Send>| {
        let notes = notes.clone();
        std::thread::Builder::new()
            .name(name.into())
            .spawn(move || {
                write();
                let _ = notes.send(Note::Written);
            })
            .is_ok()
    };
    let begun = [
        writer(
            "last output",
            Box::new(|| {
                let _ = ProgramOutput::drain(&mut ProgramOutput::pending());
            }),
        ),
        writer(
            "last errors",
            Box::new(move || {
                let mut errors = io::stderr().lock();
                if let Some(message) = message {
                    let _ = writeln!(errors, "{message}");
                }
            }),
        ),
    ];
    let signals = crate::interrupt::heeded_signals();
    // Without this thread the limit still holds.
    let _ = std::thread::Builder::new()
        .name("second signal".into())
        .spawn(move || {
            while signals.wait().is_ok() {
                Ending::begin(&ENDING, Instant::now());
            }
        });
    let writes = begun.into_iter().filter(|begun| *begun).count();
    wait_for_notes(noted, &Note::Written, writes, LAST_OUTPUT_LIMIT)
}

/// Waits for `wanted` to be noted `times` times, for at most `limit` in all,
/// or until a second signal. Whether one came.
fn wait_for_notes(noted: &Receiver<Note>, wanted: &Note, times: usize, limit: Duration) -> bool {
    let since = Instant::now();
    let mut lacking = times;
    while lacking > 0 {
        let left = limit.saturating_sub(since.elapsed());
        match noted.recv_timeout(left) {
            Ok(Note::Hurry) => return true,
            Ok(note) => lacking -= usize::from(note == *wanted),
            Err(_) => return false,
        }
    }
    false
}

/// Does what [`on_signal`] or [`on_signal_hand_over`] asked for, for as long
/// as it may take. `hurried`: a second signal has come already, and a report
/// gets no more time than what was printed does.
fn last_report(hurried: bool, notes: &Sender<Note>, noted: &Receiver<Note>) {
    let last = ON_SIGNAL.try_lock().ok().and_then(|mut last| last.take());
    match last {
        None => {}
        Some(Last::Report(report)) => {
            let written = notes.clone();
            let started = std::thread::Builder::new()
                .name("report".into())
                .spawn(move || {
                    report();
                    let _ = written.send(Note::Reported);
                });
            if started.is_ok() {
                let limit = if hurried {
                    LAST_OUTPUT_LIMIT
                } else {
                    REPORT_LIMIT
                };
                wait_for_notes(noted, &Note::Reported, 1, limit);
            }
        }
        Some(Last::HandOver { ask, writing_since }) => {
            ask();
            if !hurried {
                wait_for_other_end(noted, &*writing_since, REPORT_LIMIT);
            }
        }
    }
}

/// Waits, while another thread ends the process, until a second signal or
/// until that thread has been writing one piece of its output for `limit`.
fn wait_for_other_end(
    noted: &Receiver<Note>,
    writing_since: &dyn Fn() -> Option<Instant>,
    limit: Duration,
) {
    let handed_over = Instant::now();
    loop {
        // Its whole end may take long, as saving a long profile does: only
        // a write that nobody takes is given up on.
        let stuck = writing_since().is_some_and(|since| since.max(handed_over).elapsed() > limit);
        if stuck || noted.recv_timeout(Duration::from_millis(100)) == Ok(Note::Hurry) {
            return;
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
    IN_FAULT.store(0, Ordering::Release);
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

/// Ends the process by `caught`, which came at `asked`, after writing out
/// what the program printed and `message`, putting the terminal back and
/// cleaning up. Whichever thread calls it first does it; another has a
/// second signal, which hurries the first, and waits for the end.
fn end_by(caught: signal::Signal, asked: Instant, message: Option<String>) -> ! {
    let Some((notes, noted)) = Ending::begin(&ENDING, asked) else {
        loop {
            std::thread::park();
        }
    };
    // First, so it lands before the screen is put back.
    let hurried = last_writes(message, &notes, &noted);
    restore();
    last_report(hurried, &notes, &noted);
    // After the report, which may still want a temporary file.
    crate::interrupt::clean_up(caught);
    // Unblocked in this thread only, with its default action, the
    // signal ends the process with the status a shell expects.
    let mut one = SigSet::empty();
    one.add(caught);
    let _ = one.thread_unblock();
    let _ = signal::raise(caught);
    std::process::exit(128 + caught as i32);
}

/// The next signal of `set` that isn't the request of `asked` once more
/// ([`SAME_REQUEST`]), and when it came. `None` if none can be waited for.
fn next_request(set: &SigSet, asked: Instant) -> Option<(signal::Signal, Instant)> {
    loop {
        let caught = set.wait().ok()?;
        let now = Instant::now();
        if !same_request(asked, now) {
            return Some((caught, now));
        }
    }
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
            let asked = Instant::now();
            // A program that asked for a clean stop
            // (`stitchwort_rt::host::stop`) has now been told, and has its
            // time limit to return from `main`, which ends the process with
            // its own status. The limit passing, or a second signal, ends
            // it as a signal always has. The first signal once more, which a
            // supervisor sends that signals the group and the process, takes
            // none of that time away.
            if let Some(limit) = stitchwort_rt::host::stop::ask() {
                let timer =
                    std::thread::Builder::new()
                        .name("stop-limit".into())
                        .spawn(move || {
                            std::thread::sleep(stitchwort_rt::host::stop::end_after(limit));
                            // Which request outlived the limit, in the
                            // program's own words for it.
                            let message = stitchwort_rt::host::stop::still_doing().map(|what| {
                                format!(
                                    "asked to stop {limit:?} ago, and still answering {what}: ended"
                                )
                            });
                            end_by(caught, asked, message);
                        });
                if timer.is_ok()
                    && let Some((second, asked)) = next_request(&set, asked)
                {
                    end_by(second, asked, None);
                }
            }
            end_by(caught, asked, None);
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
            let saved = Saved { settings, screen };
            note_for_fault(&saved);
            *keys = Some(saved);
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
            IN_FAULT.store(0, Ordering::Release);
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Whichever thread takes a second signal, the one that ends the process
    /// waits no longer (SW-9040); a copy of the first signal changes nothing.
    #[test]
    fn a_second_signal_hurries_the_end_the_first_began() {
        let ending = Mutex::new(None);
        let asked = Instant::now();
        let (_notes, noted) = Ending::begin(&ending, asked).expect("the first begins it");
        assert!(Ending::begin(&ending, asked + SAME_REQUEST).is_none());
        assert!(noted.try_recv().is_err(), "the same request again");
        let later = asked + SAME_REQUEST + Duration::from_millis(1);
        assert!(Ending::begin(&ending, later).is_none());
        let since = Instant::now();
        assert!(wait_for_notes(
            &noted,
            &Note::Written,
            2,
            Duration::from_secs(60)
        ));
        assert!(since.elapsed() < Duration::from_secs(30));
    }

    /// The process that another thread is ending is ended by the signal once
    /// a write of that thread's isn't taken (SW-9048), however long before
    /// the signal the write began, and not while there is none.
    #[test]
    fn a_write_that_nobody_takes_ends_the_wait_for_another_threads_end() {
        let (notes, noted) = channel();
        let limit = Duration::from_millis(300);
        let long_ago = Instant::now();
        std::thread::sleep(limit);
        let since = Instant::now();
        wait_for_other_end(&noted, &|| Some(long_ago), limit);
        assert!(since.elapsed() > limit);

        notes.send(Note::Written).expect("a note");
        notes.send(Note::Hurry).expect("a note");
        wait_for_other_end(&noted, &|| None, limit);
    }
}
