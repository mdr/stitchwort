//! Resource limits for one top-level operation: checking a declaration,
//! running a test, or evaluating an expression
//! (docs/proposals/stack-safe-evaluation.md).
//!
//! Running out isn't a type error or a failed test: there's no answer. So it's
//! a separate error, [`ResourceError`], which evaluation, conversion and
//! quotation return and their callers propagate. Once an operation has run
//! out, every later check fails too, until the next operation starts.
//!
//! An operation can also be **cancelled** from another thread, through a
//! flag the host installs ([`Budget::set_cancel_flag`]) and watches while a
//! check runs ([`Budget::watch_cancel`]): a language server stops a check
//! that an edit has made stale (docs/proposals/language-server.md §3.3).
//! While watched, the flag is read when an operation starts and every
//! [`POLL`] evaluation steps, on [`Budget::step`]'s slow path, so the fast
//! path is the same comparison as without it. Once seen, cancellation is
//! sticky: every later operation fails at once with
//! [`ResourceError::Cancelled`] until [`Budget::reset`]. It's never an
//! answer, so the session layer drops whatever the cancelled check reported
//! and rewinds.
//!
//! A host can also ask to be told when an operation runs long
//! ([`Budget::set_progress`]): while it is installed, the same polling on
//! the slow path calls it once the steps taken pass [`PROGRESS_FIRST`], and
//! again each time they double. That's how `stitchwort check` says what a
//! slow declaration is computing before it finishes or runs out (SW-2009).
//! It counts steps, not time, so it says the same thing on every run, and it
//! changes neither the steps taken nor the result.

use std::cell::{Cell, RefCell};
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
/// The clock deadlines are read from: the standard one, except in the
/// browser, which has none `std` can use.
#[cfg(not(target_family = "wasm"))]
pub use std::time::Instant;
#[cfg(target_family = "wasm")]
pub use web_time::Instant;

use stitchwort_syntax::stack::position as stack_position;
use stitchwort_syntax::{Diagnostic, Limit};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceError {
    /// Too many evaluation steps.
    Work,
    /// Recursion too deep for the stack this operation may use.
    Depth,
    /// A term or expression nested too deeply for one of the passes that
    /// recurse over them (named here) to follow.
    Nesting(&'static str),
    /// A value too large to turn back into a term or print: the most nodes
    /// a read-back may write ([`Limits::size`]).
    Size(u64),
    /// A running program needed a text longer than a text can hold: how many
    /// characters, where that is known. The runtime finds this out before it
    /// builds the text, whatever the step limit; to everything but the
    /// message it is running out of steps, as the definition the operation
    /// replaces would.
    TextTooLong(Option<u64>),
    /// As [`ResourceError::TextTooLong`], for a `Bytes` of this many bytes.
    BytesTooLong(u64),
    /// A running program needed an array whose making takes more steps than
    /// the whole limit, at one an element: how many elements, where that is
    /// known. An array has no longest length of its own.
    ArrayTooLong(Option<u64>),
    /// The wall-clock deadline the host set ([`Budget::set_deadline`]) passed
    /// while the operation was running. Like running out of stack, an
    /// attempt inside the operation passes it on rather than taking it as
    /// "no": that answer would depend on how fast the machine is.
    Deadline,
    /// The host asked for the check to stop ([`Budget::set_cancel_flag`]).
    /// Not a result: the session layer discards the check and rewinds, so
    /// this never reaches a user or a cache.
    Cancelled,
    /// Not a resource: a running program reached code it has no way to run.
    /// That is an open goal's assumption that isn't a proof (a `?` standing
    /// for data), or a branch the kernel found impossible, which a run
    /// reaches only through a false goal's erased proof
    /// (docs/core.md, "Assumptions (open goals)"). Where it was reached is
    /// kept by the runner that reached it: [`crate::erase::Erasure::reached`]
    /// for the evaluator, and the runtime's own for compiled code.
    Unreachable,
    /// Not a resource: the checker met a value of the wrong type where an
    /// elimination needed its own: a `J` given something that isn't a
    /// proof, an application of something that isn't a function, or a
    /// field of something that isn't a record (SW-6959). Only an ill-typed term gets there, which the kernel never
    /// evaluates; the elaborator can, before the kernel sees it, since
    /// unification's first-order rule may solve an unknown whose type it
    /// doesn't know with a value of another type (SW-919, SW-2961). Where
    /// the elaborator turns it into a `Diagnostic`, it stops elaboration
    /// (`undo::fatal`); inside a budgeted attempt it is a "no answer", like
    /// the attempt running out. It is never taken as "equal" or as a proof.
    /// Rule K comes first: a `J` into data whose ends are equal never looks
    /// at its proof, so it computes to its base whatever the proof is. A
    /// running program with one still panics.
    IllTyped,
}

/// The start of [`ResourceError::IllTyped`]'s message.
const WRONG_TYPE: &str = "internal error: the checker met a value of the wrong type";

/// The start of [`ResourceError::Size`]'s message.
const TOO_LARGE_TO_WRITE_OUT: &str = "a value was too large to write out";

/// `n` with a comma between each group of three digits: `10,000,000,000`.
pub fn with_commas(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

impl ResourceError {
    /// The limit this ran out of, or `None` for the two variants that
    /// aren't a resource ([`ResourceError::Unreachable`] and
    /// [`ResourceError::IllTyped`]).
    pub fn limit(&self) -> Option<Limit> {
        Some(match self {
            ResourceError::Work
            | ResourceError::TextTooLong(_)
            | ResourceError::BytesTooLong(_)
            | ResourceError::ArrayTooLong(_) => Limit::Work,
            ResourceError::Depth => Limit::Depth,
            ResourceError::Nesting(_) => Limit::Nesting,
            ResourceError::Size(_) => Limit::Size,
            ResourceError::Deadline => Limit::Deadline,
            ResourceError::Cancelled => Limit::Cancelled,
            ResourceError::Unreachable | ResourceError::IllTyped => return None,
        })
    }

    /// What ran out, in a word or two, for the header
    /// `STITCHWORT_TRACE_RESOURCE` prints (SW-4332).
    fn kind(&self) -> String {
        match self {
            ResourceError::Work => "steps".to_owned(),
            ResourceError::Depth => "depth".to_owned(),
            ResourceError::Nesting(pass) => format!("nesting ({pass})"),
            ResourceError::Size(_) => "size".to_owned(),
            ResourceError::TextTooLong(_) => "text length".to_owned(),
            ResourceError::BytesTooLong(_) => "bytes length".to_owned(),
            ResourceError::ArrayTooLong(_) => "array length".to_owned(),
            ResourceError::Deadline => "deadline".to_owned(),
            ResourceError::Cancelled => "cancelled".to_owned(),
            ResourceError::Unreachable => "unreachable".to_owned(),
            ResourceError::IllTyped => "ill-typed".to_owned(),
        }
    }
}

/// Whether `STITCHWORT_TRACE_RESOURCE=1`, read once so the check costs
/// nothing when the variable is unset.
fn trace_resource() -> bool {
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *TRACE.get_or_init(|| std::env::var("STITCHWORT_TRACE_RESOURCE").is_ok_and(|v| v == "1"))
}

/// Says, when `STITCHWORT_TRACE_RESOURCE=1`, where a budget first ran out: an
/// error that is dropped there (`.ok()`) is told only by a later step, whose
/// error says nothing of it (SW-9456).
#[cold]
#[inline(never)]
fn trace_first(what: &str, budget: &Budget) {
    if trace_resource() {
        let declaration = with_current_declaration(|name| name.unwrap_or("?").to_owned());
        eprintln!(
            "STITCHWORT_TRACE_RESOURCE: {what}, after {} of {} steps, in {declaration}\n{}",
            budget.work.get(),
            budget.limit.get(),
            std::backtrace::Backtrace::force_capture()
        );
    }
}

/// The node count `STITCHWORT_BIG_READBACK` reports read-backs over, if it is
/// set: read once, so that an unset variable costs one relaxed load.
fn big_readback() -> Option<u64> {
    static BIG: std::sync::OnceLock<Option<u64>> = std::sync::OnceLock::new();
    *BIG.get_or_init(|| {
        std::env::var("STITCHWORT_BIG_READBACK")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
    })
}

/// Whether [`Budget::note_readback`] reports, so the elaborator computes the
/// current declaration's name only when something will use it.
pub fn report_big_readbacks() -> bool {
    big_readback().is_some() || crate::proof_counts::on()
}

thread_local! {
    /// The declaration being elaborated, for `STITCHWORT_BIG_READBACK`'s
    /// report: the elaborator knows it, the budget doesn't. Unset outside a
    /// declaration (an expression typed in, say), and then the report leaves
    /// the declaration out.
    static CURRENT_DECLARATION: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Sets the declaration `STITCHWORT_BIG_READBACK` reports inside, returning
/// the previous one for a nested declaration (a library file loaded inside
/// one) to put back.
pub fn set_current_declaration(name: Option<String>) -> Option<String> {
    if stitchwort_syntax::stack::probe::enabled() {
        stitchwort_syntax::stack::probe::set_declaration(name.as_deref());
    }
    CURRENT_DECLARATION.with(|d| d.replace(name))
}

/// `f` of the declaration being checked on this thread, if any.
pub fn with_current_declaration<T>(f: impl FnOnce(Option<&str>) -> T) -> T {
    CURRENT_DECLARATION.with(|d| f(d.borrow().as_deref()))
}

thread_local! {
    /// The spans of the expressions being elaborated, outermost first, for
    /// `STITCHWORT_BIG_READBACK`'s report of which source line asked. Only
    /// kept when the variable is set.
    static SPAN_STACK: RefCell<Vec<stitchwort_syntax::Span>> = const { RefCell::new(Vec::new()) };
}

/// The elaborator starts on the expression at `span`. A no-op, but for one
/// cached read, unless `STITCHWORT_BIG_READBACK` is set. Pair with
/// [`pop_span`].
#[inline]
pub fn push_span(span: stitchwort_syntax::Span) {
    if big_readback().is_some() {
        SPAN_STACK.with(|s| s.borrow_mut().push(span));
    }
}

/// The elaborator is done with the expression last given to [`push_span`].
#[inline]
pub fn pop_span() {
    if big_readback().is_some() {
        SPAN_STACK.with(|s| {
            s.borrow_mut().pop();
        });
    }
}

/// The innermost spans being elaborated (up to `n`, innermost first,
/// skipping repeats of the same span), described as `file:line:col  text`.
fn current_spans(n: usize) -> Vec<String> {
    SPAN_STACK.with(|s| {
        let stack = s.borrow();
        let mut seen = Vec::new();
        for span in stack.iter().rev() {
            if seen.len() == n {
                break;
            }
            if !seen.contains(span) {
                seen.push(*span);
            }
        }
        seen.into_iter()
            .map(|span| {
                stitchwort_syntax::describe_span(span).unwrap_or_else(|| {
                    format!(
                        "file {} bytes {}..{}",
                        span.file.index(),
                        span.start,
                        span.end
                    )
                })
            })
            .collect()
    })
}

/// The elaborator phases `STITCHWORT_STEP_PHASES=1` splits a declaration's
/// steps into (`check --timings`); a step is charged to the innermost phase
/// running when it is taken.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase {
    /// Everything not in one of the others.
    Other = 0,
    /// A walk being elaborated: its search for steps.
    Walk = 1,
    /// Unification and the comparisons it runs.
    Unify = 2,
    /// An application being checked.
    Apply = 3,
    /// A value read back into a term.
    Readback = 4,
}

/// The number of [`Phase`]s.
pub const PHASES: usize = 5;

/// Whether `STITCHWORT_STEP_PHASES=1`, read once so that an unset variable
/// costs one relaxed load per phase entry.
#[inline]
pub fn step_phases() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("STITCHWORT_STEP_PHASES").is_ok_and(|v| v == "1"))
}

/// The steps charged so far, the current phase, and the budget's
/// [`Budget::total_work`] when steps were last charged: the next charge is
/// the difference. Steps are charged when a phase starts or ends, not one
/// at a time, so the evaluator's fast path is untouched.
struct PhaseState {
    current: Cell<usize>,
    mark: Cell<u64>,
    charged: [Cell<u64>; PHASES],
}

thread_local! {
    static PHASE_STATE: PhaseState = const {
        PhaseState {
            current: Cell::new(0),
            mark: Cell::new(0),
            charged: [const { Cell::new(0) }; PHASES],
        }
    };
}

/// Charges the steps since the last charge to the current phase.
#[cold]
fn flush_phase(budget: &Budget) {
    let total = budget.total_work();
    PHASE_STATE.with(|s| {
        let c = &s.charged[s.current.get()];
        c.set(c.get() + total.saturating_sub(s.mark.get()));
        s.mark.set(total);
    });
}

/// Makes the current phase the one it was before. See [`Budget::phase`].
#[must_use]
pub struct PhaseGuard<'b> {
    budget: &'b Budget,
    previous: Option<usize>,
}

impl Drop for PhaseGuard<'_> {
    fn drop(&mut self) {
        if let Some(previous) = self.previous {
            flush_phase(self.budget);
            PHASE_STATE.with(|s| s.current.set(previous));
        }
    }
}

/// Names the resource that ran out and prints a backtrace when
/// `STITCHWORT_TRACE_RESOURCE=1` (SW-4332). Every `E-RESOURCE` passes
/// through [`Diagnostic::from`], so this shows the elaborator site that
/// gave up.
#[cold]
#[inline(never)]
fn trace_resource_error(e: &ResourceError) {
    if trace_resource() {
        eprintln!(
            "STITCHWORT_TRACE_RESOURCE: resource error ({}): {e}\n{}",
            e.kind(),
            std::backtrace::Backtrace::force_capture()
        );
    }
}

impl fmt::Display for ResourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            ResourceError::Work => "it took more evaluation steps than allowed",
            ResourceError::Depth => "it recursed more deeply than allowed",
            ResourceError::Nesting("comparison") => {
                return f.write_str("the comparison of the two values went too deep");
            }
            ResourceError::Nesting(pass) => {
                return write!(f, "the program is nested too deeply for the {pass}");
            }
            ResourceError::Size(limit) => {
                return write!(
                    f,
                    "{TOO_LARGE_TO_WRITE_OUT} (over {} parts)",
                    with_commas(*limit)
                );
            }
            ResourceError::TextTooLong(Some(characters)) => {
                return write!(
                    f,
                    "it needed a text of {} characters, more than a text can hold",
                    with_commas(*characters)
                );
            }
            ResourceError::TextTooLong(None) => {
                "it needed a text of more characters than a text can hold"
            }
            ResourceError::BytesTooLong(bytes) => {
                return write!(
                    f,
                    "it needed a `Bytes` of {} bytes, more than a `Bytes` can hold",
                    with_commas(*bytes)
                );
            }
            ResourceError::ArrayTooLong(Some(elements)) => {
                return write!(
                    f,
                    "it needed an array of {} elements, which takes more evaluation steps than \
                     allowed",
                    with_commas(*elements)
                );
            }
            ResourceError::ArrayTooLong(None) => {
                "it needed an array of so many elements that making it takes more evaluation \
                 steps than allowed"
            }
            ResourceError::Deadline => "it took longer than the time allowed",
            ResourceError::Cancelled => "the check was cancelled",
            ResourceError::Unreachable => "it reached code with nothing to run",
            ResourceError::IllTyped => "it met a value of the wrong type",
        })
    }
}

/// The note every `E-RESOURCE` error starts with.
pub const NO_ANSWER: &str =
    "this isn't a type error or a failed test: there's no answer within the limits";

impl From<ResourceError> for Diagnostic {
    // Out of line: every `?` on a resource error in the kernel's recursive
    // passes would otherwise carry the message's formatting in its frame.
    #[cold]
    #[inline(never)]
    fn from(e: ResourceError) -> Diagnostic {
        if e == ResourceError::Unreachable {
            return Diagnostic::error(
                "E-UNREACHABLE",
                "the program reached code with nothing to run: an open goal (`?`), or a branch \
                 only a false goal can reach",
            );
        }
        if e == ResourceError::IllTyped {
            let mut d = Diagnostic::error(
                "E-INTERNAL",
                format!(
                    "{WRONG_TYPE} here (a `J` on something that isn't a proof, a call of \
                     something that isn't a function, or a field of something that isn't a \
                     record), so it can't go on checking this declaration"
                ),
            )
            .with_note("this is a bug in Stitchwort, not in your program: please report it");
            d.detail_mut().ill_typed = true;
            return d;
        }
        trace_resource_error(&e);
        let limit = e.limit().expect("the other variants returned above");
        Diagnostic::resource(limit, format!("ran out of resources: {e}")).with_note(NO_ANSWER)
    }
}

pub type Result<T> = std::result::Result<T, ResourceError>;

/// Limits for one operation.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Evaluation steps.
    pub work: u64,
    /// Bytes of Rust stack the operation may use, measured from where it
    /// started, and never below the floor of the operation it is started
    /// inside. Must be comfortably less than the thread's stack.
    pub stack: usize,
    /// Nodes in a quoted term. Each node a read-back writes is a heap
    /// allocation of 70 to 120 bytes, held until the error unwinds, so the
    /// limit bounds the memory a runaway read-back takes (2 million: about
    /// 0.3 GB). The largest read-back in the standard library, `aoc/` and
    /// `games/rogue` is under 400,000 nodes (SW-2681).
    pub size: u64,
    /// Frames of pending work in the evaluator: how deeply a program may
    /// recurse. A frame keeps its environment alive, so in practice each
    /// costs a few hundred bytes: `length (replicate 1000000 1)`, a million
    /// frames deep, peaks at about 750 MB.
    pub frames: usize,
    /// The most frames native code may have pending (the ceiling of its
    /// depth budget, `E-RESOURCE`): the machine keeps `frames`, since each
    /// machine frame costs heap and each native frame costs stack, which
    /// is reserved lazily and so is cheap to size generously. The limit a
    /// native run enforces is this, or less when the program's widest frame
    /// would need more stack than the cap
    /// (`stitchwort_rt::native_abi::native_frame_limit`). The one place the
    /// value is set; [`NATIVE_FRAMES`] is its default.
    pub native_frames: usize,
}

/// The default [`Limits::native_frames`]: 16 million, which runs
/// `bench/compare/const-fold` at depth 23 (SW-2471, D3450).
pub const NATIVE_FRAMES: usize = 16_000_000;

/// The default [`Limits::work`] before `STITCHWORT_WORK_LIMIT`: 10 billion
/// evaluation steps.
const DEFAULT_WORK: u64 = 10_000_000_000;

/// The default [`Limits::work`]: [`DEFAULT_WORK`], or the positive number
/// `STITCHWORT_WORK_LIMIT` gives, read once. For tests and debugging, so an
/// `E-RESOURCE` case can be reached in seconds. Unset or invalid (not a
/// positive integer), the 10 billion is unchanged.
fn default_work() -> u64 {
    static WORK: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *WORK.get_or_init(|| {
        std::env::var("STITCHWORT_WORK_LIMIT")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
            .filter(|n| *n > 0)
            .unwrap_or(DEFAULT_WORK)
    })
}

impl Limits {
    /// For a thread with `stack_size` bytes of stack, leaving a quarter (and
    /// at least 256 KiB) for whatever runs outside the guarded functions.
    pub fn for_stack(stack_size: usize) -> Limits {
        let reserve = (stack_size / 4).max(256 * 1024);
        Limits {
            work: default_work(),
            stack: stack_size.saturating_sub(reserve),
            size: 2_000_000,
            frames: 2_000_000,
            native_frames: NATIVE_FRAMES,
        }
    }

    /// These limits, with `work`, `size`, `frames` and `native_frames` raised to
    /// [`Limits::default`]'s where they are lower; `stack` as it is, since
    /// it depends on the thread. For checking what the program's limits
    /// shouldn't bound, the library.
    pub fn at_least_default_resources(self) -> Limits {
        let floor = Limits::default();
        Limits {
            work: self.work.max(floor.work),
            stack: self.stack,
            size: self.size.max(floor.size),
            frames: self.frames.max(floor.frames),
            native_frames: self.native_frames.max(floor.native_frames),
        }
    }

    /// Only `stack` bytes of stack: for passes over checked declarations
    /// (like generating JavaScript), whose only limit is how deeply they may
    /// recurse. Evaluating a checked type can't run out of anything else.
    pub fn stack_only(stack: usize) -> Limits {
        Limits {
            work: u64::MAX,
            stack,
            size: u64::MAX,
            frames: usize::MAX,
            native_frames: usize::MAX,
        }
    }
}

/// With the `stack-check` feature (on in the tests), for an outermost
/// operation: panics if `stack` bytes from here run past the end of this
/// thread's stack, where the guard couldn't stop the operation before the
/// thread overflowed (a hard abort). That's a session whose limits assume a
/// bigger thread than it runs on: run it on one of the size its limits were
/// made for (`stitchwort_driver::driver::with_session`).
#[cfg(feature = "stack-check")]
fn check_thread_fits(stack: usize) {
    let Some(low) = stitchwort_syntax::stack::thread_stack_low() else {
        return;
    };
    let here = stack_position();
    let room = here.saturating_sub(low);
    assert!(
        stack <= room,
        "an operation may use {stack} bytes of stack, but its thread has {room} left: \
         its session's limits assume a bigger thread than it runs on \
         (run it with stitchwort_driver::driver::with_session, docs/testing.md)"
    );
}

impl Default for Limits {
    /// Safe on a 2 MiB thread: Rust's default for spawned threads and tests.
    fn default() -> Limits {
        Limits::for_stack(2 * 1024 * 1024)
    }
}

/// The host's second way of asking for cancellation
/// ([`Budget::set_cancel_hook`]).
static CANCEL_HOOK: std::sync::OnceLock<fn() -> bool> = std::sync::OnceLock::new();

/// How many evaluation steps pass between two looks at the cancellation
/// flag: a fraction of a millisecond.
pub const POLL: u64 = 1 << 14;

/// The steps after which [`Budget::set_progress`]'s sink is first told of
/// an operation: 250 million, about 7 seconds of evaluation on a 2026
/// laptop (34 million steps a second, measured on a `countdown` loop). The
/// operation's whole budget, [`Limits::work`], is 40 times that.
pub const PROGRESS_FIRST: u64 = 250_000_000;

/// Why a [`ProgressSink`] is called.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Due {
    /// This many steps have just passed since it was installed: its first
    /// count, then twice that, and so on.
    Steps(u64),
    /// The point [`Budget::progress_at`] asked for has been reached.
    Asked,
}

/// What [`Budget::set_progress`] installs: called with why, and the
/// definition the evaluator last entered (its index), if any.
pub type ProgressSink = Rc<dyn Fn(Due, Option<usize>)>;

/// An installed [`ProgressSink`] and when it is next due.
pub struct Progress {
    sink: ProgressSink,
    /// [`Budget::steps_so_far`] when it was installed.
    start: u64,
    /// Steps since `start` at which the sink is next called.
    next: u64,
    /// [`Budget::steps_so_far`] at which it is called once besides
    /// ([`Budget::progress_at`]).
    asked: Option<u64>,
}

impl fmt::Debug for Progress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Progress")
            .field("start", &self.start)
            .field("next", &self.next)
            .finish_non_exhaustive()
    }
}

/// The largest read-back and deepest frames seen: [`Budget::take_peaks`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Peaks {
    /// Nodes in the largest single read-back, counted as the size limit is.
    pub readback: u64,
    /// The most frames of pending work the evaluator had at once.
    pub frames: usize,
}

/// What one operation has used so far. Lives in [`crate::machine::Machine`]; an
/// operation starts with [`Budget::operation`].
#[derive(Debug)]
pub struct Budget {
    work: Cell<u64>,
    /// Steps taken by operations that have ended, for [`Budget::total_work`].
    finished_work: Cell<u64>,
    /// Where a [`Budget::guess`] ran out since the innermost way with a limit
    /// of its own began, and the limit there was: that way still counts as run
    /// out if it fails ([`Budget::limited`], [`Budget::tentative`]).
    guess_ran_out: Cell<Option<(ResourceError, u64)>>,
    /// Whether what runs is an [`Budget::attempt`], whose running out is its
    /// answer, so that a guess in it gives nothing back.
    attempting: Cell<bool>,
    /// Those of [`Budget::total_work`] taken [aside](Budget::aside).
    aside_work: Cell<u64>,
    /// Calls to [`Budget::nesting`], ever: see [`Budget::total_visits`].
    visits: Cell<u64>,
    /// Where [`Budget::step`] leaves its fast path: `limit`, or the next
    /// look at the cancellation flag if that's sooner, and 0 once the
    /// operation has run out, so that the fast path is one comparison.
    work_limit: Cell<u64>,
    /// The steps the operation may take: `u64::MAX` outside one.
    limit: Cell<u64>,
    /// The limit [`Budget::tighten`] set, for the [`Budget::tentative`]
    /// running, if it did.
    tightened: Cell<Option<u64>>,
    /// The lowest stack address the operation may reach: 0 outside one.
    stack_floor: Cell<usize>,
    /// The highest stack address an outermost operation started at, on the
    /// one thread a budget is used on, and the most stack one was given: 0
    /// before the first ([`Budget::if_idle`]).
    top_start: Cell<usize>,
    most_stack: Cell<usize>,
    /// `usize::MAX` outside an operation.
    frame_limit: Cell<usize>,
    limits: Cell<Option<Limits>>,
    exhausted: Cell<Option<ResourceError>>,
    /// Whether the operation ran out because it reached its stack floor
    /// (rather than its steps, size or frames): what [`Budget::attempt`]
    /// passes on to the operation it is part of.
    out_of_stack: Cell<bool>,
    /// When the frame limit was hit: the definitions with the most frames
    /// pending, as (definition index, frames) pairs, most first.
    deepest: RefCell<Vec<(usize, usize)>>,
    /// When a value was too large to read back ([`ResourceError::Size`]): the
    /// definition its outermost call was of, if it was one.
    too_large: Cell<Option<usize>>,
    /// The most nodes any one read-back has counted, and the most frames
    /// pending at once, since [`Budget::take_peaks`]. Kept across
    /// operations: the timings report (`STITCHWORT_TIMINGS`) reads them per
    /// declaration. Each is one comparison where the limit is already
    /// checked.
    peak_readback: Cell<u64>,
    peak_frames: Cell<usize>,
    /// The definition whose case tree the reference evaluator last entered.
    entered: Cell<usize>,
    /// The definition outside std last entered: what a message names in
    /// preference to `entered`, since a std function (`List.length`
    /// alternating with `replicate`) says nothing of what the user wrote.
    entered_user: Cell<usize>,
    /// See [`Countdown`].
    countdown: Rc<Countdown>,
    /// The definition last entered when the operation ran out of steps or
    /// frames, for whoever reports it ([`Budget::take_ran_out_in`]).
    ran_out_in: Cell<Option<usize>>,
    /// The host's cancellation flag, if it installed one.
    cancel: RefCell<Option<Arc<AtomicBool>>>,
    /// Whether the flag is being watched: only a check the host can cancel
    /// looks at it, so that printing or running afterwards never stops.
    watching: Cell<bool>,
    /// Whether the flag has been seen set: from then on every operation
    /// fails with [`ResourceError::Cancelled`], until [`Budget::reset`].
    cancelled: Cell<bool>,
    /// Whether an operation on a big number costs a step per machine word
    /// it works through ([`Budget::number_words`]).
    number_words: Cell<bool>,
    /// The words of big-number work a read-back with a cheaper fallback may
    /// still do ([`Budget::limited_words`]), if one is running: counted
    /// apart from the steps, so the operation's own limit never sees them.
    read_words: Cell<Option<u64>>,
    /// Whether `read_words` ran out, stopping the operation until
    /// [`Budget::limited_words`] takes the stop back.
    read_words_out: Cell<bool>,
    /// A wall-clock deadline for the operations running, if the host set one
    /// ([`Budget::set_deadline`]), read every [`POLL`] steps like the
    /// cancellation flag.
    deadline: Cell<Option<Instant>>,
    /// Whether an operation was stopped by the deadline since
    /// [`Budget::take_timed_out`] last cleared it.
    timed_out: Cell<bool>,
    /// A cap on the [`Budget::clock`], standing in for a deadline where the
    /// stop must not depend on the machine's speed ([`Budget::set_work_cap`]).
    work_cap: Cell<Option<u64>>,
    /// The steps of the operations the running one interrupted, so that the
    /// clock doesn't run backwards inside a nested operation.
    suspended: Cell<u64>,
    /// Who to tell when an operation runs long, if anyone
    /// ([`Budget::set_progress`]).
    progress: RefCell<Option<Progress>>,
    /// Whether `progress` is set, read by [`Budget::arm`].
    progress_on: Cell<bool>,
}

impl Default for Budget {
    fn default() -> Budget {
        Budget {
            work: Cell::new(0),
            finished_work: Cell::new(0),
            guess_ran_out: Cell::new(None),
            attempting: Cell::new(false),
            aside_work: Cell::new(0),
            visits: Cell::new(0),
            work_limit: Cell::new(u64::MAX),
            limit: Cell::new(u64::MAX),
            tightened: Cell::new(None),
            stack_floor: Cell::new(0),
            top_start: Cell::new(0),
            most_stack: Cell::new(0),
            frame_limit: Cell::new(usize::MAX),
            limits: Cell::new(None),
            exhausted: Cell::new(None),
            out_of_stack: Cell::new(false),
            deepest: RefCell::new(Vec::new()),
            too_large: Cell::new(None),
            peak_readback: Cell::new(0),
            peak_frames: Cell::new(0),
            entered: Cell::new(usize::MAX),
            entered_user: Cell::new(usize::MAX),
            countdown: Rc::default(),
            ran_out_in: Cell::new(None),
            cancel: RefCell::new(None),
            watching: Cell::new(false),
            cancelled: Cell::new(false),
            number_words: Cell::new(false),
            read_words: Cell::new(None),
            read_words_out: Cell::new(false),
            deadline: Cell::new(None),
            timed_out: Cell::new(false),
            work_cap: Cell::new(None),
            suspended: Cell::new(0),
            progress: RefCell::new(None),
            progress_on: Cell::new(false),
        }
    }
}

/// The largest number that a definition's `match` has counted down from, for
/// a message about a check that takes long: a recursion on a large number
/// written in the program is unfolded a step at a time (SW-8747).
///
/// Written by the evaluator ([`Budget::note_countdown`]) and read only by the
/// elaborator's messages ([`Budget::countdown`]). Nothing in this crate reads
/// it but to write it: no result, step or error depends on it.
#[derive(Debug, Default)]
pub struct Countdown([Count; 4]);

/// A count of [`Countdown`]'s: definitions share the four by their numbers,
/// so that two whose counts alternate don't put each other out.
#[derive(Debug, Default)]
struct Count {
    definition: Cell<usize>,
    from: Cell<u64>,
    /// The number the definition's `match` was last given on the way down.
    reached: Cell<u64>,
}

/// Numbers up to this one aren't noted ([`Budget::note_countdown`]).
pub const COUNTDOWN_OVER: u64 = 100;

/// How many steps down make a count.
const COUNTDOWN_STEPS: u64 = 50;

impl Countdown {
    /// The definition that has gone down most steps, and the number it went
    /// down from; `None` if none has gone down [`COUNTDOWN_STEPS`]. It may
    /// have begun higher, if another number came between its first steps.
    pub fn from(&self) -> Option<(usize, u64)> {
        let steps = |count: &&Count| count.from.get() - count.reached.get();
        (self.0.iter().max_by_key(steps))
            .filter(|count| steps(count) >= COUNTDOWN_STEPS)
            .map(|count| (count.definition.get(), count.from.get()))
    }

    /// Forgets what was noted, for the next declaration.
    pub fn clear(&self) {
        for count in &self.0 {
            count.from.set(0);
            count.reached.set(0);
        }
    }

    #[inline(never)]
    fn note(&self, definition: usize, number: u64) {
        let count = &self.0[definition % self.0.len()];
        let (from, reached) = (count.from.get(), count.reached.get());
        if count.definition.get() == definition && number.wrapping_add(1) == reached {
            count.reached.set(number);
        } else if (number > from || reached == from) && from - reached < COUNTDOWN_STEPS {
            // A larger one, or the one noted was only looked at. (Not once it
            // is a count: what comes between would hide where that began.)
            count.definition.set(definition);
            count.from.set(number);
            count.reached.set(number);
        }
    }
}

/// While this is alive, an operation is running. Dropping it restores
/// whatever was running before (usually nothing).
#[must_use]
pub struct Operation<'b> {
    budget: &'b Budget,
    previous: Option<Saved>,
    /// Started by [`Budget::attempt`]: running out of stack is passed on.
    attempt: bool,
}

impl Drop for Operation<'_> {
    fn drop(&mut self) {
        let Some(saved) = self.previous.take() else {
            return;
        };
        if self.attempt {
            self.budget.restore_passing_on(saved);
        } else {
            self.budget.restore(saved);
        }
    }
}

/// What was running before [`Budget::start`], for [`Budget::restore`].
#[must_use]
pub struct Saved {
    work: u64,
    limit: u64,
    stack_floor: usize,
    frame_limit: usize,
    limits: Option<Limits>,
    exhausted: Option<ResourceError>,
    out_of_stack: bool,
    guess_ran_out: Option<(ResourceError, u64)>,
    attempting: bool,
}

/// A type that owns a [`Budget`] and knows what limits its own work runs with.
pub trait HasBudget {
    fn budget(&self) -> &Budget;

    /// The limits an operation for this work starts with.
    fn operation_limits(&self) -> Limits;
}

impl<T: HasBudget + ?Sized> HasBudget for &T {
    fn budget(&self) -> &Budget {
        (**self).budget()
    }

    fn operation_limits(&self) -> Limits {
        (**self).operation_limits()
    }
}

/// Runs `f` as an operation with `state`'s limits when none is running,
/// restoring what was running before even if `f` returns early through `?`.
pub fn within<T, S: HasBudget>(state: &mut S, f: impl FnOnce(&mut S) -> T) -> T {
    if state.budget().is_running() {
        return f(state);
    }
    let saved = state.budget().start(state.operation_limits());

    struct Restore<'a, S: HasBudget> {
        state: &'a mut S,
        saved: Option<Saved>,
    }

    impl<S: HasBudget> Drop for Restore<'_, S> {
        fn drop(&mut self) {
            if let Some(saved) = self.saved.take() {
                self.state.budget().restore(saved);
            }
        }
    }

    let restore = Restore {
        state,
        saved: Some(saved),
    };
    f(&mut *restore.state)
}

/// The most words of big-number work ([`stitchwort_core::native::number_words`])
/// a read-back with a fallback that computes nothing may do
/// (`within_read_work` (stitchwort-elab)). Steps alone don't bound its time: each
/// multiplication is one step, however large its numbers, so `tower 6 3 %
/// 7` (3^(16^6) mod 7) in a hypothesis took seconds per read-back in 96
/// steps (SW-7436). About the time `READ_STEPS` steps take: the count is
/// schoolbook's bound, while the numbers multiply faster, so a word costs
/// far less than a step (squaring up to 3^(2^21), 0.9 G words, took 50 ms
/// a read-back; 1.5 M steps of counting, 70 ms).
pub const READ_WORDS: u64 = 2_000_000_000;

/// [`READ_WORDS`], or the count `STITCHWORT_READ_WORDS` names: a test of what
/// happens to a read that is cut short needn't do 2 G words of work.
pub fn read_words() -> u64 {
    static WORDS: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *WORDS.get_or_init(|| {
        std::env::var("STITCHWORT_READ_WORDS")
            .ok()
            .and_then(|w| w.parse().ok())
            .unwrap_or(READ_WORDS)
    })
}

/// The steps [`crate::value::quote_as_written_or`] first gives each of its two
/// read-backs, with [`Budget::limited_work`]'s words of big-number work to
/// match; four times as many in each later round. Enough for an ordinary type
/// to be written in the first round, and few enough (under half a
/// millisecond) that failing it in every arm of a match costs little.
pub const FIRST_READ_STEPS: u64 = 20_000;

/// An allowance of big-number work that [`Budget::start_words`] started: what
/// was left of the one outside it, what it started with, and what was asked
/// for; nothing if the operation had run out already.
#[derive(Debug)]
pub struct WordAllowance(Option<(Option<u64>, u64, u64)>);

/// The steps that take about as long as [`READ_WORDS`] words of big-number
/// work.
const STEPS_LIKE_READ_WORDS: u64 = 2_000_000;

impl Budget {
    /// Whether an operation is running: a guard outside one can't fire.
    pub fn is_running(&self) -> bool {
        self.limits.get().is_some()
    }

    /// Whether [`Budget::if_idle`] starts an operation.
    #[inline]
    pub(crate) fn is_idle(&self) -> bool {
        !self.is_running() && self.most_stack.get() != 0
    }

    /// Where no operation is running, one bounded by the stack alone, so that
    /// a value forced between operations stops at the guard rather than
    /// overflowing the thread's stack (SW-9148). It may go as deep as the
    /// session's own operations may from where the shallowest of them
    /// started, which leaves what their limits keep in reserve
    /// ([`Limits::for_stack`]: a quarter of the thread's stack). Not simply
    /// the lowest floor any had: one that started deep in the stack has its
    /// floor in the reserve. `None` inside an operation, and before the
    /// first, when nothing has said how large the thread's stack is.
    pub(crate) fn if_idle(&self) -> Option<Operation<'_>> {
        if !self.is_idle() {
            return None;
        }
        let most = self.most_stack.get();
        let floor = self.top_start.get().saturating_sub(most);
        let left = stack_position().saturating_sub(floor);
        Some(self.operation(Limits::stack_only(left.min(most))))
    }

    /// Runs `f`, leaving what is noted of running out (where, what was too
    /// large, what was deepest) as it was: for an operation started between
    /// others, whose notes a later one's message would take for its own.
    pub(crate) fn keeping_notes<T>(&self, f: impl FnOnce() -> T) -> T {
        let ran_out_in = self.ran_out_in.get();
        let too_large = self.too_large.get();
        let deepest = self.take_deepest();
        let result = f();
        self.ran_out_in.set(ran_out_in);
        self.too_large.set(too_large);
        self.set_deepest(deepest);
        result
    }

    /// Starts an operation with fresh counters, measuring stack use from here.
    /// It ends when the guard is dropped.
    pub fn operation(&self, limits: Limits) -> Operation<'_> {
        Operation {
            budget: self,
            previous: Some(self.start(limits)),
            attempt: false,
        }
    }

    /// Starts an attempt inside the operation running: something tried
    /// whose failure to finish within `limits` the caller takes as "no"
    /// (a comparison, a cheap normal form). It has fresh counters for
    /// steps, size and frames, which are the same in every build, but no
    /// stack budget of its own: it may go as deep as the operation it is
    /// part of may. A budget in bytes of stack isn't the same in every
    /// build (a debug build's frames are several times larger, SW-962), so
    /// an attempt cut short by one would give a different "no", and a
    /// different elaborated term, in a debug build. If the attempt reaches
    /// the operation's stack floor, the operation has run out too, with
    /// the attempt's error: no answer, rather than a different one. Outside
    /// an operation, it may use `limits.stack` bytes from here.
    pub fn attempt(&self, limits: Limits) -> Operation<'_> {
        let floor = self.stack_floor.get();
        let saved = self.start(limits);
        self.attempting.set(true);
        if floor != 0 {
            self.stack_floor.set(floor);
        }
        Operation {
            budget: self,
            previous: Some(saved),
            attempt: true,
        }
    }

    /// Runs `f` as an [`Budget::attempt`] within `limits`, leaving no trace
    /// in what the running operation reports: where it ran out, and the
    /// definition last entered, are as they were. For a computation a
    /// message makes on the side, which may run out without saying so.
    pub fn aside<T>(&self, limits: Limits, f: impl FnOnce() -> T) -> T {
        let entered = self.entered.get();
        let entered_user = self.entered_user.get();
        let ran_out_in = self.ran_out_in.get();
        let (total, aside) = (self.total_work(), self.aside_work.get());
        let result = {
            let _attempt = self.attempt(limits);
            f()
        };
        // Set, not added: what `f` ran aside itself is part of this.
        let spent = self.total_work().saturating_sub(total);
        self.aside_work.set(aside.saturating_add(spent));
        self.entered.set(entered);
        self.entered_user.set(entered_user);
        self.ran_out_in.set(ran_out_in);
        result
    }

    /// Runs `f`, another way of doing what the running operation is for, as
    /// an operation of its own with the same limits. Whatever `f` runs out
    /// of, the running operation has all it had, for the caller to go on
    /// with what it would have done without `f`; only what it takes in
    /// [`Budget::total_work`] stays. Asked to stop, `f` stops, and the
    /// running operation finds that at its next step. Gives the steps `f`
    /// took too, for [`Budget::take_in`].
    pub fn apart<T>(&self, f: impl FnOnce() -> T) -> (T, u64) {
        let entered = self.entered.get();
        let entered_user = self.entered_user.get();
        let ran_out_in = self.ran_out_in.get();
        let result = {
            let _own = self.operation(self.limits.get().unwrap_or_default());
            let result = f();
            (result, self.work.get())
        };
        self.entered.set(entered);
        self.entered_user.set(entered_user);
        self.ran_out_in.set(ran_out_in);
        result
    }

    /// Counts the steps of what was done [apart](Budget::apart) as the
    /// running operation's after all, whose limit they may go over: for
    /// work that it goes on with.
    pub fn take_in(&self, steps: u64) -> Result<()> {
        // They are in the total already.
        (self.finished_work).set(self.finished_work.get().saturating_sub(steps));
        self.spend(steps)
    }

    /// Counts the last `steps` that the running operation took as done
    /// [apart](Budget::apart) after all: for work that it does over again.
    pub fn set_apart(&self, steps: u64) {
        let steps = steps.min(self.work.get());
        self.work.set(self.work.get() - steps);
        (self.finished_work).set(self.finished_work.get().saturating_add(steps));
    }

    /// Runs `f` as part of the running operation, except that running out
    /// of frames leaves the operation running: `Ok(None)`, for the caller to
    /// try another way. `f`'s steps are the operation's: it may take only
    /// the steps the operation has left, and those it takes are added to
    /// the operation's, so trying `f` first never raises the operation's
    /// step limit. Any other way of running out (steps, size, stack, the
    /// deadline, cancellation) ends the operation with that error, as if
    /// `f` had run in it directly. Outside an operation, `f` just runs.
    pub fn unless_out_of_frames<T>(&self, f: impl FnOnce() -> Result<T>) -> Result<Option<T>> {
        let Some(limits) = self.limits.get() else {
            return f().map(Some);
        };
        let left = self.limit.get().saturating_sub(self.work.get());
        let ran_out_in = self.ran_out_in.get();
        let deepest = self.deepest.borrow().clone();
        let (result, spent, frames_only, ran_out) = {
            let _attempt = self.attempt(Limits {
                work: left,
                ..limits
            });
            let result = f();
            // Running out of frames is the only error `too_much_pending`
            // reports as `Depth` without reaching the stack floor.
            let frames_only =
                matches!(result, Err(ResourceError::Depth)) && !self.out_of_stack.get();
            (result, self.work.get(), frames_only, self.exhausted.get())
        };
        // The attempt's steps went to `finished_work`; they are the
        // operation's, so they move to its count (the total is unchanged).
        self.finished_work
            .set(self.finished_work.get().saturating_sub(spent));
        self.work.set(self.work.get() + spent);
        self.arm();
        match result {
            Ok(value) => Ok(Some(value)),
            Err(_) if frames_only && self.exhausted.get().is_none() => {
                // Nothing ran out, as far as later messages go.
                self.ran_out_in.set(ran_out_in);
                *self.deepest.borrow_mut() = deepest;
                Ok(None)
            }
            // An error that isn't running out (`Unreachable`) is passed on
            // as it is.
            Err(e) => {
                if let Some(ran_out) = ran_out {
                    if self.exhausted.get().is_none() {
                        self.exhausted.set(Some(ran_out));
                    }
                    self.work_limit.set(0);
                }
                Err(e)
            }
        }
    }

    /// Charges the steps taken inside the returned guard's lifetime to
    /// `phase`, except those a phase nested in it takes. Does nothing unless
    /// `STITCHWORT_STEP_PHASES=1`.
    #[inline]
    pub fn phase(&self, phase: Phase) -> PhaseGuard<'_> {
        if !step_phases() {
            return PhaseGuard {
                budget: self,
                previous: None,
            };
        }
        self.enter_phase(phase)
    }

    #[cold]
    #[inline(never)]
    fn enter_phase(&self, phase: Phase) -> PhaseGuard<'_> {
        flush_phase(self);
        let previous = PHASE_STATE.with(|s| s.current.replace(phase as usize));
        PhaseGuard {
            budget: self,
            previous: Some(previous),
        }
    }

    /// The steps charged to each [`Phase`] on this thread so far, indexed by
    /// phase; all zero unless `STITCHWORT_STEP_PHASES=1`.
    pub fn phase_steps(&self) -> [u64; PHASES] {
        if !step_phases() {
            return [0; PHASES];
        }
        flush_phase(self);
        PHASE_STATE.with(|s| std::array::from_fn(|i| s.charged[i].get()))
    }

    /// Like [`Budget::attempt`], for callers that can't hold a borrow of the
    /// budget: the attempt ends with [`Budget::restore`].
    pub fn start_attempt(&self, limits: Limits) -> Saved {
        let floor = self.stack_floor.get();
        let saved = self.start(limits);
        self.attempting.set(true);
        if floor != 0 {
            self.stack_floor.set(floor);
        }
        saved
    }

    /// Ends an attempt started by [`Budget::start_attempt`]. Like dropping
    /// an [`Budget::attempt`], it passes out of stack on to the operation the
    /// attempt is part of; it also passes on a deadline that passed in the
    /// attempt (a dropped attempt leaves the next poll to find the deadline
    /// again). So a caller that takes the attempt's failure as "no" doesn't
    /// give a different answer by build or clock. Returns whether it passed
    /// an error on; running out of steps, size or frames is the attempt's
    /// own and isn't.
    pub fn restore_attempt(&self, saved: Saved) -> bool {
        self.restore_passing_on(saved)
    }

    /// [`Budget::restore`] for an attempt: what the attempt ran out of that
    /// is the enclosing operation's too (stack, a deadline) is set on it,
    /// never clearing what it already had, and its first error is kept.
    /// Returns whether anything was passed on.
    fn restore_passing_on(&self, saved: Saved) -> bool {
        let error = self.exhausted.get();
        let out_of_stack = self.out_of_stack.get();
        let passes_on = out_of_stack || error == Some(ResourceError::Deadline);
        self.restore(saved);
        let Some(error) = error.filter(|_| passes_on) else {
            return false;
        };
        if out_of_stack {
            self.out_of_stack.set(true);
        }
        if self.exhausted.get().is_none() {
            self.exhausted.set(Some(error));
        }
        self.arm();
        true
    }

    /// Like [`Budget::operation`], for callers that can't hold a borrow of
    /// the budget: the operation ends with [`Budget::restore`].
    pub fn start(&self, limits: Limits) -> Saved {
        #[cfg(feature = "stack-check")]
        if self.stack_floor.get() == 0 {
            check_thread_fits(limits.stack);
        }
        // Started inside an operation, this one may not reach below the
        // floor that operation was given, which was measured against the
        // thread: measured only from here, `limits.stack` bytes could run
        // past the thread's real stack.
        let outer = self.stack_floor.get();
        let here = stack_position();
        let floor = here.saturating_sub(limits.stack).max(outer);
        // One with no floor (`stack: usize::MAX`) says nothing of the thread.
        if floor != 0 && outer == 0 {
            self.top_start.set(self.top_start.get().max(here));
            self.most_stack.set(self.most_stack.get().max(limits.stack));
        }
        // The counted total drops while an operation runs inside another
        // (the outer one's steps are set aside), so phase charging brackets
        // that.
        if step_phases() {
            flush_phase(self);
        }
        self.suspended.set(self.suspended.get() + self.work.get());
        let saved = Saved {
            work: self.work.replace(0),
            limit: self.limit.replace(limits.work),
            stack_floor: self.stack_floor.replace(floor),
            frame_limit: self.frame_limit.replace(limits.frames),
            limits: self.limits.replace(Some(limits)),
            exhausted: self.exhausted.replace(None),
            out_of_stack: self.out_of_stack.replace(false),
            guess_ran_out: self.guess_ran_out.take(),
            attempting: self.attempting.replace(false),
        };
        self.entered.set(usize::MAX);
        self.entered_user.set(usize::MAX);
        if self.cancel_requested() {
            self.exhausted.set(Some(ResourceError::Cancelled));
        }
        if step_phases() {
            PHASE_STATE.with(|s| s.mark.set(self.total_work()));
        }
        self.arm();
        saved
    }

    /// Runs `f`, a check that only test builds make or a lint hint's trial,
    /// as if it took no steps and visited nothing: the counts benchmarks read, the
    /// operation's remaining steps and whether it has run out are as they
    /// were. Running out inside `f` is `f`'s to handle.
    pub fn uncounted<T>(&self, f: impl FnOnce() -> T) -> T {
        let finished = self.finished_work.get();
        let aside = self.aside_work.get();
        let work = self.work.get();
        let visits = self.visits.get();
        let exhausted = self.exhausted.get();
        let out_of_stack = self.out_of_stack.get();
        let result = f();
        self.finished_work.set(finished);
        self.aside_work.set(aside);
        self.work.set(work);
        self.visits.set(visits);
        self.out_of_stack.set(out_of_stack);
        self.exhausted.set(if self.cancelled.get() {
            Some(ResourceError::Cancelled)
        } else {
            exhausted
        });
        self.arm();
        result
    }

    /// Runs `f`, which makes what a trace prints, so that the budget is as if
    /// it hadn't run: as [`Budget::uncounted`], and with the
    /// allowances, the peaks and what is noted of running out as they were
    /// too. `f` has `limits` of its own, whatever the operation has left.
    pub fn unseen<T>(&self, limits: Limits, f: impl FnOnce() -> T) -> T {
        let read_words = self.read_words.take();
        let read_words_out = self.read_words_out.take();
        let tightened = self.tightened.get();
        let too_large = self.too_large.get();
        let timed_out = self.timed_out.get();
        let deepest = self.take_deepest();
        let peaks = self.take_peaks();
        let result = self.uncounted(|| self.aside(limits, f));
        self.read_words.set(read_words);
        self.read_words_out.set(read_words_out);
        self.tightened.set(tightened);
        self.too_large.set(too_large);
        self.timed_out.set(timed_out);
        self.set_deepest(deepest);
        self.peak_readback.set(peaks.readback);
        self.peak_frames.set(peaks.frames);
        result
    }

    pub fn restore(&self, saved: Saved) {
        if step_phases() {
            flush_phase(self);
        }
        self.finished_work
            .set(self.finished_work.get() + self.work.get());
        self.suspended
            .set(self.suspended.get().saturating_sub(saved.work));
        self.work.set(saved.work);
        self.limit.set(saved.limit);
        self.stack_floor.set(saved.stack_floor);
        self.frame_limit.set(saved.frame_limit);
        self.limits.set(saved.limits);
        self.out_of_stack.set(saved.out_of_stack);
        self.guess_ran_out.set(saved.guess_ran_out);
        self.attempting.set(saved.attempting);
        let exhausted = if self.cancelled.get() {
            Some(ResourceError::Cancelled)
        } else {
            saved.exhausted
        };
        self.exhausted.set(exhausted);
        if step_phases() {
            PHASE_STATE.with(|s| s.mark.set(self.total_work()));
        }
        self.arm();
    }

    /// Sets where [`Budget::step`] next leaves its fast path, from the
    /// limit, the cancellation flag and whether the operation has run out.
    fn arm(&self) {
        let at = if self.exhausted.get().is_some() {
            0
        } else if self.watching.get()
            || self.deadline.get().is_some()
            || self.work_cap.get().is_some()
            || self.progress_on.get()
        {
            self.limit.get().min(self.work.get().saturating_add(POLL))
        } else {
            self.limit.get()
        };
        self.work_limit.set(at);
    }

    /// Installs, for the whole program, a second way of asking for
    /// cancellation, read with the flag: for a host where no other thread
    /// can set the flag. In the browser it reads a counter in shared memory
    /// that the page bumps for each edit (docs/proposals/playground-editor.md
    /// §5.2.1). Only a budget with a flag installed consults it; the first
    /// hook installed stays.
    pub fn set_cancel_hook(hook: fn() -> bool) {
        let _ = CANCEL_HOOK.set(hook);
    }

    /// Installs the flag that cancels operations while it's watched (see
    /// the module's comment).
    pub fn set_cancel_flag(&self, flag: Arc<AtomicBool>) {
        *self.cancel.borrow_mut() = Some(flag);
        self.arm();
    }

    /// Sets (or clears) a wall-clock deadline: while it is set, an operation
    /// still running when it passes stops, within [`POLL`] steps, with
    /// [`ResourceError::Deadline`] (SW-1017). Unlike cancellation it isn't
    /// sticky: the next operation starts afresh, and its caller decides
    /// whether to try again. [`Budget::take_timed_out`] says whether it
    /// stopped one.
    pub fn set_deadline(&self, deadline: Option<Instant>) {
        self.deadline.set(deadline);
        self.arm();
    }

    /// Work done so far, in a unit that is the same on every run and never
    /// goes back: the evaluation steps of every operation (interrupted ones
    /// included) and the levels of the passes that recurse over terms
    /// ([`Budget::nesting`]). Where a test needs "the time is up" to mean
    /// the same on a loaded machine and an idle one.
    pub fn clock(&self) -> u64 {
        self.steps_so_far() + self.visits.get()
    }

    /// Sets (or clears) a cap on [`Budget::clock`]: once it has passed, the
    /// operation running stops as at a deadline ([`ResourceError::Deadline`],
    /// within [`POLL`] steps, noted by [`Budget::take_timed_out`]).
    pub fn set_work_cap(&self, cap: Option<u64>) {
        self.work_cap.set(cap);
        self.arm();
    }

    /// The cap [`Budget::set_work_cap`] set.
    pub fn work_cap(&self) -> Option<u64> {
        self.work_cap.get()
    }

    /// Whether the clock has reached the cap: for the loops that look
    /// between candidates, as they do at a deadline.
    pub fn work_cap_reached(&self) -> bool {
        self.work_cap.get().is_some_and(|cap| self.clock() >= cap)
    }

    /// Installs (or, with `None`, removes) a sink told when the work goes on
    /// long: after `first` steps from now ([`PROGRESS_FIRST`] for a check),
    /// then each time the steps double. Returns the one it replaces, for its
    /// owner to put back: a check started inside another (a library file
    /// loaded part way) installs its own. While one is installed,
    /// [`Budget::step`] leaves its fast path every [`POLL`] steps, as for a
    /// watched cancellation flag. Only the notes change: the steps taken,
    /// and where the operation runs out, are the same.
    pub fn set_progress(&self, sink: Option<ProgressSink>, first: u64) -> Option<Progress> {
        let progress = sink.map(|sink| Progress {
            sink,
            start: self.steps_so_far(),
            next: first.max(1),
            asked: None,
        });
        self.restore_progress(progress)
    }

    /// Puts back a sink [`Budget::set_progress`] returned, still due when it
    /// was, counting from when it was first installed. Returns the one it
    /// replaces.
    pub fn restore_progress(&self, progress: Option<Progress>) -> Option<Progress> {
        self.progress_on.set(progress.is_some());
        let old = self.progress.replace(progress);
        self.arm();
        old
    }

    /// Has the installed sink called once ([`Due::Asked`]) when
    /// [`Budget::steps_so_far`] reaches `at`, in place of the point asked for
    /// before, if any; at the next poll if it has already. When the sink is
    /// next due by its steps stays as it is.
    pub fn progress_at(&self, at: Option<u64>) {
        if let Some(p) = self.progress.borrow_mut().as_mut() {
            p.asked = at;
        }
    }

    /// Calls the progress sink if it is due.
    fn progress_due(&self) {
        let work = self.steps_so_far();
        let asked = {
            let mut progress = self.progress.borrow_mut();
            progress.as_mut().and_then(|p| {
                let reached = p.asked.is_some_and(|at| work >= at);
                reached.then(|| {
                    p.asked = None;
                    p.sink.clone()
                })
            })
        };
        if let Some(sink) = asked {
            sink(Due::Asked, self.last_entered());
        }
        let due = {
            let mut progress = self.progress.borrow_mut();
            let Some(p) = progress.as_mut() else {
                return;
            };
            let taken = work.saturating_sub(p.start);
            if taken < p.next {
                return;
            }
            let mut passed = p.next;
            while p.next <= taken {
                passed = p.next;
                p.next = p.next.saturating_mul(2);
            }
            (p.sink.clone(), passed)
        };
        // Not borrowed while it runs: it may look at the budget.
        (due.0)(Due::Steps(due.1), self.last_entered());
    }

    /// Whether the deadline stopped an operation since this was last called.
    pub fn take_timed_out(&self) -> bool {
        self.timed_out.replace(false)
    }

    /// Whether the deadline has passed, noting it so if so (and, through
    /// [`Budget::attempt`], ending the operations the one running is part of).
    fn deadline_passed(&self) -> bool {
        if self.deadline.get().is_some_and(|d| Instant::now() >= d) || self.work_cap_reached() {
            self.timed_out.set(true);
            self.out_of_stack.set(true);
            true
        } else {
            false
        }
    }

    /// Starts or stops watching the flag. While it's watched and another
    /// thread sets it, the operation running stops within [`POLL`] steps,
    /// and every later one at its start.
    pub fn watch_cancel(&self, on: bool) {
        self.watching.set(on && self.cancel.borrow().is_some());
        self.arm();
    }

    /// The flag installed, if any.
    pub fn cancel_flag(&self) -> Option<Arc<AtomicBool>> {
        self.cancel.borrow().clone()
    }

    /// Whether cancellation has been seen: what has been checked since
    /// isn't a result.
    pub fn cancelled(&self) -> bool {
        self.cancelled.get()
    }

    /// Whether the flag is watched and set (or was seen set), noting it if
    /// so: for a loop to stop between pieces of work that may take no
    /// steps.
    pub fn cancel_requested(&self) -> bool {
        if !self.cancelled.get()
            && self.watching.get()
            && (self
                .cancel
                .borrow()
                .as_ref()
                .is_some_and(|f| f.load(Ordering::Relaxed))
                || CANCEL_HOOK.get().is_some_and(|hook| hook()))
        {
            self.cancelled.set(true);
        }
        self.cancelled.get()
    }

    /// Back to no operation running, and not cancelled: for a session
    /// rewound after a check stopped part way (the operations it was in are
    /// gone). The totals and the flag stay; the flag's owner clears it.
    pub fn reset(&self) {
        self.work.set(0);
        self.limit.set(u64::MAX);
        self.stack_floor.set(0);
        self.frame_limit.set(usize::MAX);
        self.limits.set(None);
        self.exhausted.set(None);
        self.out_of_stack.set(false);
        self.guess_ran_out.set(None);
        self.attempting.set(false);
        self.cancelled.set(false);
        self.arm();
    }

    /// Every evaluation step taken so far, in all operations and outside
    /// them: a measure of work that, unlike time, is the same on every run
    /// (for benchmarks). Exact between operations; while one is running, it
    /// leaves out the steps of any operation it interrupted.
    pub fn total_work(&self) -> u64 {
        self.finished_work.get() + self.work.get()
    }

    /// The part of [`Budget::total_work`] taken [aside](Budget::aside), such
    /// as a search made for a message.
    pub fn aside_work(&self) -> u64 {
        self.aside_work.get()
    }

    /// [`Budget::total_work`] with the steps of the operations the running one
    /// interrupted: inside an attempt too, all that has been taken.
    pub fn steps_so_far(&self) -> u64 {
        self.total_work() + self.suspended.get()
    }

    /// Every level of every recursive pass so far (each call to
    /// [`Budget::nesting`]): the work of the elaborator, type checker,
    /// printer and so on, which isn't evaluation and so isn't counted as
    /// steps. Like [`Budget::total_work`], it's for benchmarks.
    pub fn total_visits(&self) -> u64 {
        self.visits.get()
    }

    /// Runs `f` allowed at most `*remaining` more evaluation steps, and
    /// takes what it used off `*remaining`. `Ok(None)` if `f` went over:
    /// that is the caller's own limit, not the operation running out, so
    /// the operation carries on (`rewrite`'s search budget). Running out of
    /// anything else, or of the operation's own steps, is an error as usual
    /// (`f`'s own error, if it converts the resource error to one).
    pub fn limited<T, E>(
        &self,
        remaining: &mut u64,
        f: impl FnOnce() -> std::result::Result<T, E>,
    ) -> std::result::Result<Option<T>, E> {
        let before = self.work.get();
        if self.exhausted.get().is_some() {
            return f().map(Some);
        }
        let outer = self.limit.get();
        let cap = before.saturating_add(*remaining).min(outer);
        self.limit.set(cap);
        self.arm();
        let guesses = self.guess_ran_out.take();
        let result = f();
        let guess_ran_out = self.guess_ran_out_within(guesses, cap < outer, |(out, limit)| {
            out == ResourceError::Work && limit == cap
        });
        let used = self.work.get().saturating_sub(before);
        *remaining = remaining.saturating_sub(used);
        if cap < outer && self.exhausted.get() == Some(ResourceError::Work) && self.work.get() > cap
        {
            self.exhausted.set(None);
            self.ran_out_in.set(None);
            self.limit.set(outer);
            self.arm();
            *remaining = 0;
            return Ok(None);
        }
        // A guess ran out of these steps and was given some back. They were
        // for finishing: a failure after that is still this running out, which
        // the caller may have another way for.
        if guess_ran_out && result.is_err() && self.exhausted.get().is_none() {
            self.limit.set(outer);
            self.arm();
            *remaining = 0;
            return Ok(None);
        }
        // Also where something ran out: a caller further out may take that
        // back (`limited_words`), and carries on with its own limit.
        self.limit.set(outer);
        self.arm();
        result.map(Some)
    }

    /// Runs `f`, a way of doing something that has another way to fall back
    /// to once it calls [`Budget::tighten`]: from there on it is allowed that
    /// many more steps. `Ok(None)` if it then took more, or recursed too
    /// deeply: the operation carries on, with the steps `f` took still
    /// charged. Without that call this is `f`.
    pub fn tentative<T, E>(
        &self,
        f: impl FnOnce() -> std::result::Result<T, E>,
    ) -> std::result::Result<Option<T>, E> {
        if self.exhausted.get().is_some() {
            return f().map(Some);
        }
        let outer = self.limit.get();
        let around = self.tightened.replace(None);
        let guesses = self.guess_ran_out.take();
        let result = f();
        let cap = self.tightened.replace(around);
        let guess_ran_out = self.guess_ran_out_within(guesses, cap.is_some(), |(out, limit)| {
            out == ResourceError::Depth || Some(limit) == cap
        });
        let Some(cap) = cap else {
            return result.map(Some);
        };
        let ran_out = match self.exhausted.get() {
            // Not where the limit is another's: a tightening inside
            // [`Budget::limited`] ends with it.
            Some(ResourceError::Work) => {
                cap < outer && self.limit.get() == cap && self.work.get() > cap
            }
            Some(ResourceError::Depth) => true,
            // As in [`Budget::limited`].
            None => guess_ran_out && result.is_err(),
            _ => false,
        };
        self.limit.set(outer);
        if ran_out {
            self.exhausted.set(None);
            self.out_of_stack.set(false);
            self.ran_out_in.set(None);
        }
        self.arm();
        match ran_out {
            true => Ok(None),
            false => result.map(Some),
        }
    }

    /// Runs `f` as a guess: something evaluated only to be shown, or to choose
    /// the better way, that the caller does without where it fails. Dropping the
    /// error alone isn't enough, since the operation stays run out
    /// ([`Budget::step`]), and the next step, which may be an innocent one,
    /// fails in its place (SW-9443, SW-9456). Here it goes on instead.
    ///
    /// The error ends here, which is why this gives an `Option`. If it were
    /// passed on with what ran out given back, no caller could tell any more
    /// that it was its own limit that was reached: a try of `cases` would end
    /// the whole proof where it should end that try.
    ///
    /// The steps `f` takes are the operation's, and nothing changes where `f`
    /// runs out of nothing. Where it ran out of steps, half of what there was
    /// before `f` is given back: however many guesses fail, all take at most
    /// twice what the operation may. A way with a limit of its own
    /// ([`Budget::limited`], [`Budget::tentative`]) in which that happened still
    /// counts as run out if it fails, and nothing is given back in an
    /// [`Budget::attempt`], whose running out is its answer. Running out of
    /// stack, the deadline and a cancellation stay: those are the operation's.
    pub fn guess<T, E>(&self, f: impl FnOnce() -> std::result::Result<T, E>) -> Option<T> {
        self.guess_shown(|| f().ok())
    }

    /// [`Budget::guess`] for a printer, which shows `…` for what it can't read
    /// and has no error to give. Not for an `f` whose result says that it failed.
    pub(crate) fn guess_shown<T>(&self, f: impl FnOnce() -> T) -> T {
        if self.exhausted.get().is_some() || self.attempting.get() {
            return f();
        }
        let before = self.work.get();
        let ran_out_in = self.ran_out_in.get();
        let too_large = self.too_large.get();
        let deepest = self.deepest.borrow().clone();
        let result = f();
        let Some(out @ (ResourceError::Work | ResourceError::Depth)) = self.exhausted.get() else {
            return result;
        };
        // The words that a caller further out allows are its own to take back
        // ([`Budget::limited_words`]).
        if self.out_of_stack.get() || self.read_words_out.get() {
            return result;
        }
        let (work, limit) = (self.work.get(), self.limit.get());
        if work > limit {
            let kept = limit - limit.saturating_sub(before) / 2;
            self.work.set(kept);
            (self.finished_work).set(self.finished_work.get().saturating_add(work - kept));
        }
        // Steps before depth: `limited` asks only for those.
        if out == ResourceError::Work || self.guess_ran_out.get().is_none() {
            self.guess_ran_out.set(Some((out, limit)));
        }
        self.exhausted.set(None);
        self.ran_out_in.set(ran_out_in);
        self.too_large.set(too_large);
        self.set_deepest(deepest);
        self.arm();
        let what = match out {
            ResourceError::Work => "steps",
            _ => "depth",
        };
        trace_first(
            &format!("a guess had run out ({what}), and the operation goes on"),
            self,
        );
        result
    }

    /// At the end of a way with a limit of its own, if `limited`: whether a
    /// guess in it ran out of what is the way's own (`owns`). What is further
    /// out's is noted for it, beside the guesses `before` the way.
    fn guess_ran_out_within(
        &self,
        before: Option<(ResourceError, u64)>,
        limited: bool,
        owns: impl FnOnce((ResourceError, u64)) -> bool,
    ) -> bool {
        let within = self.guess_ran_out.get();
        let own = limited && within.is_some_and(owns);
        let passed_on = if own { None } else { within };
        let steps = |(out, _): &(ResourceError, u64)| *out == ResourceError::Work;
        (self.guess_ran_out).set(before.filter(steps).or(passed_on).or(before));
        own
    }

    /// Allows the [`Budget::tentative`] around this at most `steps` more
    /// steps, and at most half of what the operation has left.
    pub fn tighten(&self, steps: u64) {
        if self.exhausted.get().is_some() {
            return;
        }
        let cap = self.work.get() + steps.min(self.work_left() / 2);
        self.limit.set(cap);
        self.tightened.set(Some(cap));
        self.arm();
    }

    /// Runs `f` within `steps` steps and as much big-number work as takes
    /// about as long ([`read_words`] for 2 million steps): [`Budget::limited`]
    /// and [`Budget::limited_words`] together, `Ok(None)` where it needs more
    /// of either. The steps taken stay charged. Where the operation has no
    /// more than `steps` left, running out of them is the operation's, an
    /// error as usual. Where `f` ran out in is noted only for that one.
    pub fn limited_work<T, E>(
        &self,
        steps: u64,
        f: impl FnOnce() -> std::result::Result<T, E>,
    ) -> std::result::Result<Option<T>, E> {
        let ran_out_in = self.ran_out_in.get();
        let words =
            u128::from(read_words()) * u128::from(steps) / u128::from(STEPS_LIKE_READ_WORDS);
        let words = u64::try_from(words).unwrap_or(u64::MAX).max(1);
        let mut left = steps;
        let read = self
            .limited(&mut left, || self.limited_words(words, f))?
            .flatten();
        if read.is_none() {
            self.ran_out_in.set(ran_out_in);
        }
        Ok(read)
    }

    /// Turns on or off whether a native operation on big numbers (past a
    /// machine word) also costs a step per word it works through
    /// ([`crate::native::number_words`]), so that the steps bound its time
    /// and memory: the counterexample search turns it on while it runs an
    /// input (SW-907), where a number at a word's edge, used as a count of
    /// doublings or an exponent, makes numbers of gigabytes in a few steps.
    /// Otherwise a native operation is one step. Returns what it was.
    pub fn count_number_words(&self, on: bool) -> bool {
        self.number_words.replace(on)
    }

    /// Charges `words` steps for a native operation on big numbers, when
    /// they count ([`Budget::count_number_words`]).
    /// Also takes them off a running [`Budget::limited_words`]'s
    /// allowance, stopping the operation where that runs out.
    #[inline]
    pub fn number_words(&self, words: impl FnOnce() -> u64) -> Result<()> {
        let counted = self.number_words.get();
        let left = self.read_words.get();
        if !counted && left.is_none() {
            return Ok(());
        }
        let words = words();
        if let Some(left) = left {
            if words > left {
                self.read_words.set(Some(0));
                return Err(self.run_out_of_words());
            }
            self.read_words.set(Some(left - words));
        }
        if !counted {
            return Ok(());
        }
        let work = self.work.get().saturating_add(words);
        self.work.set(work);
        if work > self.work_limit.get() {
            return self.slow_step(work);
        }
        Ok(())
    }

    /// Runs `f` allowed at most `words` words of big-number work (what
    /// [`crate::native::number_words`] counts for each native operation), and
    /// `Ok(None)` if it does more: for a read-back with a cheaper fallback,
    /// whose steps don't bound its time, since one multiplication of numbers
    /// of millions of digits is one step (`tower 6 3 % 7` in a hypothesis,
    /// SW-7436). The words are counted apart from the steps, so they never
    /// make the operation run out: going over stops `f` only, and the
    /// operation carries on as [`Budget::limited`]'s caller's does. Inside
    /// another, `f` has at most what that one has left, and going over that
    /// is the outer one's to take back. An attempt inside `f`
    /// ([`Budget::attempt`]) that runs out of `f`'s words takes that as its
    /// own running out, and `f` goes on with none left, so this can still
    /// give `Some`: a caller that must know (a test that nothing did too much)
    /// ends `f` by asking [`Budget::number_words`] for one word more.
    pub fn limited_words<T, E>(
        &self,
        words: u64,
        f: impl FnOnce() -> std::result::Result<T, E>,
    ) -> std::result::Result<Option<T>, E> {
        let allowance = self.start_words(words);
        let result = f();
        match self.end_words(allowance) {
            true => Ok(None),
            false => result.map(Some),
        }
    }

    /// Starts [`Budget::limited_words`]'s allowance of `words`, for a caller
    /// whose work needs the budget's owner mutably; [`Budget::end_words`]
    /// ends it.
    pub fn start_words(&self, words: u64) -> WordAllowance {
        if self.exhausted.get().is_some() {
            return WordAllowance(None);
        }
        let outer = self.read_words.get();
        let start = outer.map_or(words, |left| left.min(words));
        self.read_words.set(Some(start));
        WordAllowance(Some((outer, start, words)))
    }

    /// Ends `allowance`: whether the work since it started was stopped by
    /// running out of it, so that its result is none.
    #[must_use]
    pub fn end_words(&self, allowance: WordAllowance) -> bool {
        let Some((outer, start, words)) = allowance.0 else {
            return false;
        };
        let left = self.read_words.get().unwrap_or(0);
        let out = self.read_words_out.replace(false);
        self.read_words
            .set(outer.map(|o| o.saturating_sub(start.saturating_sub(left))));
        if out && outer.is_some_and(|o| o <= words) {
            // The outer allowance ran out with this one's: the outer
            // `limited_words` takes the stop back.
            self.read_words_out.set(true);
            return false;
        }
        if out && self.exhausted.get() == Some(ResourceError::Work) {
            self.exhausted.set(None);
            self.ran_out_in.set(None);
            self.arm();
            return true;
        }
        false
    }

    /// Stops the operation for [`Budget::limited_words`], as running out of
    /// steps does. An operation that had already run out stays out: that
    /// stop isn't the allowance's, so `limited_words` doesn't take it back.
    #[cold]
    fn run_out_of_words(&self) -> ResourceError {
        if self.exhausted.get().is_some() {
            return self.run_out(self.work.get());
        }
        self.read_words_out.set(true);
        self.note_ran_out();
        trace_first("first ran out (words of big numbers)", self);
        self.exhausted.set(Some(ResourceError::Work));
        self.work_limit.set(0);
        ResourceError::Work
    }

    /// The steps the running operation may still take before it runs out.
    pub fn work_left(&self) -> u64 {
        self.limit.get().saturating_sub(self.work.get())
    }

    /// Charges `steps` at once, failing as [`Budget::step`] would at the
    /// step that goes over: for a caller that knows how many steps a
    /// computation takes before taking them.
    pub fn spend(&self, steps: u64) -> Result<()> {
        let work = self.work.get().saturating_add(steps);
        self.work.set(work);
        if work > self.work_limit.get() {
            return self.slow_step(work);
        }
        Ok(())
    }

    /// The error the current operation ran out with, if it did.
    pub fn exhausted(&self) -> Option<ResourceError> {
        self.exhausted.get()
    }

    /// The lowest stack position the running operation may reach (0 outside
    /// one): what a rewind that keeps the operation must leave alone.
    pub fn stack_floor(&self) -> usize {
        self.stack_floor.get()
    }

    /// The running operation's limits ([`Limits::default`] outside one): for
    /// an attempt that may spend as much as the operation could.
    pub fn limits(&self) -> Limits {
        self.limits.get().unwrap_or_default()
    }

    /// The largest term [`crate::value::quote`] may build.
    pub fn size_limit(&self) -> u64 {
        self.limits.get().map_or(u64::MAX, |l| l.size)
    }

    /// One evaluation step, at the current depth. Called at the start of every
    /// recursive evaluation, conversion and quotation function. Once an
    /// operation has run out, every later step fails too.
    #[inline]
    pub fn step(&self) -> Result<()> {
        let work = self.work.get() + 1;
        self.work.set(work);
        if work > self.work_limit.get() || stack_position() < self.stack_floor.get() {
            return self.slow_step(work);
        }
        Ok(())
    }

    /// [`Budget::step`] off its fast path: out of steps or stack, or time
    /// to look at the cancellation flag.
    #[cold]
    #[inline(never)]
    fn slow_step(&self, work: u64) -> Result<()> {
        if self.exhausted.get().is_none()
            && work <= self.limit.get()
            && stack_position() >= self.stack_floor.get()
        {
            if self.cancel_requested() {
                self.exhausted.set(Some(ResourceError::Cancelled));
                self.work_limit.set(0);
                return Err(ResourceError::Cancelled);
            }
            if self.deadline_passed() {
                self.exhausted.set(Some(ResourceError::Deadline));
                self.work_limit.set(0);
                return Err(ResourceError::Deadline);
            }
            if self.progress_on.get() {
                self.progress_due();
            }
            self.arm();
            return Ok(());
        }
        Err(self.run_out(work))
    }

    /// One level of a pass that recurses on the Rust stack over terms or
    /// syntax (the elaborator, the type checker, the printer, …): fails once
    /// the operation has used the stack it may, or has run out of anything
    /// else. Not an evaluation step, so it doesn't count as work.
    #[inline]
    pub fn nesting(&self, pass: &'static str) -> Result<()> {
        // Outside an operation the floor is 0, so the check below always
        // passes: a pass that relies on it would never stop.
        // Opt-in until every path that reaches a guard opens an operation
        // (SW-4861): `STITCHWORT_CHECK_OPERATIONS=1` turns the check on.
        #[cfg(any(test, feature = "test-bypass"))]
        {
            static CHECK: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            if *CHECK.get_or_init(|| crate::env_flag::env_flag("STITCHWORT_CHECK_OPERATIONS")) {
                assert!(
                    self.is_running(),
                    "Budget::nesting(\"{pass}\") ran with no operation: start a Budget::operation first"
                );
            }
        }
        self.visits.set(self.visits.get() + 1);
        if stack_position() < self.stack_floor.get() {
            if self.exhausted.get().is_none() {
                self.out_of_stack.set(true);
            }
            return Err(self.too_deep(pass));
        }
        if self.work_limit.get() == 0 {
            return Err(self.too_deep(pass));
        }
        Ok(())
    }

    /// Whether the operation has used the stack it may, without stopping it:
    /// for printing, which shows what it can't reach as `…`.
    #[inline]
    pub fn stack_exhausted(&self) -> bool {
        stack_position() < self.stack_floor.get()
    }

    /// The reference evaluator is entering definition `id`'s case tree;
    /// `std` says it is from the standard library.
    #[inline]
    pub fn enter_definition(&self, id: usize, std: bool) {
        self.entered.set(id);
        if !std {
            self.entered_user.set(id);
        }
    }

    /// The evaluator is taking `number` apart for a `match` of definition
    /// `id`. Only writes a note ([`Countdown`]): it can't fail, takes no step
    /// and allocates nothing.
    #[inline]
    pub fn note_countdown(&self, id: usize, number: u64) {
        if number > COUNTDOWN_OVER {
            self.countdown.note(id, number);
        }
    }

    /// What [`Budget::note_countdown`] has noted, for the elaborator's
    /// messages.
    pub fn countdown(&self) -> Rc<Countdown> {
        self.countdown.clone()
    }

    /// The definition last entered that isn't from std, or if the operation
    /// has entered only std's, the last one; `None` if none.
    pub fn last_entered(&self) -> Option<usize> {
        let user = self.entered_user.get();
        Some(if user != usize::MAX {
            user
        } else {
            self.entered.get()
        })
        .filter(|id| *id != usize::MAX)
    }

    /// Notes the definition last entered as where the operation ran out,
    /// unless it had already run out: for whoever reports it
    /// ([`Budget::take_ran_out_in`]). Running out of steps or frames notes it
    /// here; a read-back that finds a value too large
    /// ([`ResourceError::Size`]) notes it itself, before it fails.
    pub fn note_ran_out(&self) {
        if self.exhausted.get().is_none() {
            self.ran_out_in.set(self.last_entered());
        }
    }

    /// The definition being unfolded when an operation last ran out of
    /// steps or frames, if known. Clears it.
    pub fn take_ran_out_in(&self) -> Option<usize> {
        self.ran_out_in.take()
    }

    /// Puts back what [`Budget::take_ran_out_in`] took: for a caller that
    /// tried something else after the operation ran out, and reports the
    /// first error.
    pub fn set_ran_out_in(&self, definition: Option<usize>) {
        self.ran_out_in.set(definition);
    }

    /// Records which definitions the pending frames belong to, for
    /// whoever reports the recursion limit ([`Budget::take_deepest`]).
    pub fn set_deepest(&self, deepest: Vec<(usize, usize)>) {
        *self.deepest.borrow_mut() = deepest;
    }

    /// The definitions with the most frames pending when the frame limit was
    /// hit (definition index, frames), most first; empty if it wasn't or
    /// they're not known. Clears them.
    pub fn take_deepest(&self) -> Vec<(usize, usize)> {
        std::mem::take(&mut self.deepest.borrow_mut())
    }

    /// Records the definition (by index) whose call was too large to read
    /// back, for whoever reports it ([`Budget::take_too_large`]).
    pub fn set_too_large(&self, definition: Option<usize>) {
        self.too_large.set(definition);
    }

    /// The definition whose call was last too large to read back, if the
    /// value was one. Clears it.
    pub fn take_too_large(&self) -> Option<usize> {
        self.too_large.take()
    }

    /// A read-back ([`crate::value::quote`], the unifier's `rename`) counted
    /// `nodes` nodes, whether it finished or ran over a limit. With
    /// `STITCHWORT_BIG_READBACK` set to a count, one over it also prints the
    /// count, the declaration being elaborated if known, the source
    /// position and text of the innermost expressions being elaborated, and a
    /// backtrace to standard error.
    #[inline]
    pub fn note_readback(&self, nodes: u64) {
        if nodes > self.peak_readback.get() {
            self.peak_readback.set(nodes);
        }
        if let Some(over) = big_readback()
            && nodes > over
        {
            let declaration = CURRENT_DECLARATION.with(|d| d.borrow().clone());
            let backtrace = std::backtrace::Backtrace::force_capture();
            let mut at = String::new();
            for (i, line) in current_spans(5).iter().enumerate() {
                at.push_str(if i == 0 { "  at:     " } else { "  inside: " });
                at.push_str(line);
                at.push('\n');
            }
            match declaration {
                Some(name) => eprintln!("big readback: {nodes} nodes in {name}\n{at}{backtrace}"),
                None => eprintln!("big readback: {nodes} nodes\n{at}{backtrace}"),
            }
        }
    }

    /// The largest read-back and the most frames pending since the last call
    /// (or the start), and starts counting again from zero.
    pub fn take_peaks(&self) -> Peaks {
        Peaks {
            readback: self.peak_readback.take(),
            frames: self.peak_frames.take(),
        }
    }

    /// Puts back peaks taken with [`Budget::take_peaks`], keeping any larger
    /// ones seen since.
    pub fn restore_peaks(&self, peaks: Peaks) {
        // Not a read-back itself: only record it, without reporting it.
        if peaks.readback > self.peak_readback.get() {
            self.peak_readback.set(peaks.readback);
        }
        if peaks.frames > self.peak_frames.get() {
            self.peak_frames.set(peaks.frames);
        }
    }

    /// The evaluator is about to have `frames` frames of pending work.
    #[inline]
    pub fn frames(&self, frames: usize) -> Result<()> {
        if frames > self.peak_frames.get() {
            self.peak_frames.set(frames);
        }
        if frames > self.frame_limit.get() {
            return Err(self.too_much_pending());
        }
        Ok(())
    }

    /// Stops the operation because the evaluator has too much pending work:
    /// over the frame limit ([`Budget::frames`]), or over a cap the evaluator
    /// keeps itself (`value.rs`'s pending segments). Returns the error to
    /// report, `Depth` unless the operation had already run out, which is the
    /// operation's, never an inner attempt's.
    #[cold]
    pub fn too_much_pending(&self) -> ResourceError {
        self.note_ran_out();
        if self.exhausted.get().is_none() {
            trace_first("first ran out (frames)", self);
        }
        let e = self.exhausted.get().unwrap_or(ResourceError::Depth);
        self.exhausted.set(Some(e));
        self.work_limit.set(0);
        e
    }

    /// Lets an operation that ran out of frames, and of nothing else, go on:
    /// for a caller that tries another way, with none pending. Whether it may.
    /// The stack isn't frames: it stays run out. To stop again with the same
    /// error, [`Budget::too_much_pending`].
    pub fn go_on_after_frames(&self) -> bool {
        let frames = !self.out_of_stack.get()
            && matches!(self.exhausted.get(), None | Some(ResourceError::Depth));
        if frames {
            self.exhausted.set(None);
            self.arm();
        }
        frames
    }

    /// Lets the running operation do over what it did since
    /// [`Budget::total_work`] was `since`: the steps are counted as done
    /// [apart](Budget::apart), and what it ran out of it has again, the stack
    /// too: nothing of what it did may be pending. `false`, and nothing
    /// changes, if it was stopped (a deadline, a cancellation).
    pub fn start_over(&self, since: u64) -> bool {
        use ResourceError::{Cancelled, Deadline};
        if matches!(self.exhausted.get(), Some(Deadline | Cancelled)) {
            return false;
        }
        self.set_apart(self.total_work().saturating_sub(since));
        self.exhausted.set(None);
        self.out_of_stack.set(false);
        self.arm();
        true
    }

    /// Stops the operation because `pass` can't go deeper. Returns the error
    /// to report: the first one, if the operation had already run out.
    #[cold]
    pub fn too_deep(&self, pass: &'static str) -> ResourceError {
        if self.exhausted.get().is_none() {
            trace_first(&format!("first ran out (nesting, {pass})"), self);
        }
        let e = self.exhausted.get().unwrap_or(ResourceError::Nesting(pass));
        self.exhausted.set(Some(e));
        self.work_limit.set(0);
        e
    }

    #[cold]
    fn run_out(&self, work: u64) -> ResourceError {
        self.note_ran_out();
        let e = self.exhausted.get().unwrap_or_else(|| {
            if work > self.limit.get() {
                trace_first("first ran out (steps)", self);
                ResourceError::Work
            } else {
                trace_first("first ran out (stack)", self);
                self.out_of_stack.set(true);
                ResourceError::Depth
            }
        });
        self.exhausted.set(Some(e));
        self.work_limit.set(0);
        e
    }
}

#[cfg(test)]
mod tests {
    use stitchwort_syntax::Kind;

    use super::*;

    /// Going over what [`Budget::tighten`] allows ends the attempt only, and
    /// the operation carries on; without it an attempt has the operation's
    /// limit, and one that runs out of that is out (SW-8550).
    #[test]
    fn a_tightened_attempt_that_runs_out_is_taken_back() {
        let budget = Budget::default();
        budget.limit.set(1000);
        budget.arm();
        let take = |steps: u64| (0..steps).try_for_each(|_| budget.step());
        assert_eq!(budget.tentative(|| take(100)), Ok(Some(())));
        let tightened = budget.tentative(|| {
            budget.tighten(50);
            take(60)
        });
        assert_eq!(tightened, Ok(None));
        assert_eq!(budget.exhausted(), None);
        // At most half of what is left.
        let half = budget.tentative(|| {
            budget.tighten(100_000);
            take(600)
        });
        assert_eq!(half, Ok(None));
        assert_eq!(take(100), Ok(()));
        assert_eq!(budget.tentative(|| take(1000)), Err(ResourceError::Work));
        assert_eq!(budget.exhausted(), Some(ResourceError::Work));
    }

    /// What a guess ran out of is given back, with half of the steps there
    /// were, and the notes of it are gone; running out of stack isn't, nor what
    /// had run out before. However many guesses fail, they end (SW-9456).
    #[test]
    fn a_guess_that_runs_out_is_given_back() {
        let budget = Budget::default();
        let limits = Limits {
            work: 1000,
            frames: 10,
            ..Limits::default()
        };
        let take = |steps: u64| (0..steps).try_for_each(|_| budget.step());
        {
            let _op = budget.operation(limits);
            assert_eq!(budget.guess(|| take(100)), Some(()));
            assert_eq!(budget.work_left(), 900);
            // Dropping the error alone leaves the operation run out.
            assert_eq!(budget.frames(11).ok(), None);
            assert_eq!(budget.step(), Err(ResourceError::Depth));
        }
        {
            let _op = budget.operation(limits);
            budget.enter_definition(7, false);
            assert_eq!(budget.guess(|| budget.frames(11)), None);
            assert_eq!((budget.take_ran_out_in(), take(100)), (None, Ok(())));
            let total = budget.total_work();
            assert_eq!(budget.guess(|| take(5000)), None);
            assert_eq!(budget.total_work() - total, 901);
            assert_eq!((budget.exhausted(), budget.work_left()), (None, 450));
            let mut guesses = 0;
            while take(1).is_ok() {
                budget.guess(|| take(5000));
                guesses += 1;
            }
            assert!(guesses < 10);
            assert!(budget.total_work() - total < 2000);
            assert_eq!(budget.guess(|| take(1)), None);
            assert_eq!(budget.exhausted(), Some(ResourceError::Work));
        }
        let _op = budget.operation(Limits { stack: 0, ..limits });
        assert_eq!(budget.guess(|| nest(&budget, 64)), None);
        assert!(budget.exhausted().is_some());
    }

    /// A way with a limit of its own in which a guess ran out may still
    /// succeed, but where it fails it has run out, as without the guess: its
    /// caller has another way for that, and none for the failure. An attempt's
    /// running out stays its answer (SW-9456).
    #[test]
    fn a_way_whose_guess_ran_out_and_that_fails_has_run_out() {
        let budget = Budget::default();
        let limits = Limits {
            work: 1000,
            ..Limits::default()
        };
        let take = |steps: u64| (0..steps).try_for_each(|_| budget.step());
        let failed = || Err::<(), _>(ResourceError::Nesting("test"));
        let _op = budget.operation(limits);
        let way = |left: &mut u64, end: &dyn Fn() -> Result<()>| {
            budget.limited(left, || {
                assert_eq!(budget.guess(|| take(500)), None);
                end()
            })
        };
        let mut left = 100;
        assert_eq!(way(&mut left, &|| take(10)), Ok(Some(())));
        assert_eq!(
            (way(&mut 100, &failed), budget.exhausted()),
            (Ok(None), None)
        );
        // One that ran out of nothing fails as it does.
        assert!(budget.limited(&mut 100, failed).is_err());
        // A way inside another: each has what ran out in it.
        let outer = budget.limited(&mut 300, || {
            assert_eq!(way(&mut 100, &failed), Ok(None));
            failed()
        });
        assert!(outer.is_err());
        let outer = budget.limited(&mut 100, || way(&mut 1000, &failed));
        assert_eq!(outer, Ok(None));
        // Also where a guess ran out of depth before.
        let outer = budget.limited(&mut 100, || {
            assert_eq!(
                budget.guess(|| Err::<(), _>(budget.too_much_pending())),
                None
            );
            way(&mut 1000, &failed)
        });
        assert_eq!(outer, Ok(None));
        let tentative = budget.tentative(|| {
            budget.tighten(50);
            assert_eq!(budget.guess(|| take(500)), None);
            failed()
        });
        assert_eq!((tentative, budget.exhausted()), (Ok(None), None));
        {
            let _attempt = budget.attempt(Limits { work: 10, ..limits });
            assert_eq!(budget.guess(|| take(500)), None);
            assert_eq!(budget.exhausted(), Some(ResourceError::Work));
        }
        assert_eq!(budget.guess(|| take(5000)), None);
        assert_eq!(take(1), Ok(()));
    }

    /// Between operations, the guard stops where a session's operation
    /// started from the top of the stack would (SW-9148): not lower for one
    /// that started deep in it, nor higher for one given little. There is
    /// none inside an operation, or before the first.
    #[test]
    fn between_operations_the_guard_stops_where_a_session_s_operation_would() {
        /// `f`, some `bytes` of stack further down.
        fn deeper<T>(bytes: usize, from: usize, f: &mut dyn FnMut() -> T) -> T {
            let frame = std::hint::black_box([0u8; 1024]);
            let result = match from - stack_position() < bytes {
                true => deeper(bytes, from, f),
                false => f(),
            };
            std::hint::black_box(&frame);
            result
        }
        const KIB: usize = 1024;
        const SLACK: usize = 16 * KIB;
        let budget = Budget::default();
        assert!(budget.if_idle().is_none());
        let here = stack_position();
        drop(budget.operation(Limits::stack_only(512 * KIB)));
        let idle_floor = || {
            let _idle = budget.if_idle().expect("none is running");
            assert!(budget.if_idle().is_none());
            budget.stack_floor.get()
        };
        let near = |floor: usize| floor.abs_diff(here - 512 * KIB) < SLACK;
        assert!(near(idle_floor()));
        deeper(256 * KIB, here, &mut || {
            drop(budget.operation(Limits::stack_only(512 * KIB)));
            assert!(near(idle_floor()));
        });
        assert!(near(idle_floor()));
        drop(budget.operation(Limits::stack_only(KIB)));
        assert!(near(idle_floor()));
        assert!(!budget.is_running());
    }

    /// Each resource error becomes an `E-RESOURCE` diagnostic of its own
    /// kind, and the kind isn't in the `Debug` form (SW-1972).
    #[test]
    fn a_resource_error_carries_its_limit_as_the_kind() {
        let cases = [
            (ResourceError::Work, Limit::Work),
            (ResourceError::Depth, Limit::Depth),
            (ResourceError::Nesting("print"), Limit::Nesting),
            (ResourceError::Size(7), Limit::Size),
            (ResourceError::TextTooLong(Some(7)), Limit::Work),
            (ResourceError::TextTooLong(None), Limit::Work),
            (ResourceError::BytesTooLong(7), Limit::Work),
            (ResourceError::ArrayTooLong(Some(7)), Limit::Work),
            (ResourceError::ArrayTooLong(None), Limit::Work),
            (ResourceError::Deadline, Limit::Deadline),
            (ResourceError::Cancelled, Limit::Cancelled),
        ];
        for (e, limit) in cases {
            assert_eq!(e.limit(), Some(limit));
            let d = Diagnostic::from(e);
            assert_eq!((d.code, d.kind), ("E-RESOURCE", Kind::Resource(limit)));
            assert!(d.is_resource());
            assert!(!format!("{d:?}").contains("Resource("), "{d:?}");
        }
        for e in [ResourceError::Unreachable, ResourceError::IllTyped] {
            assert_eq!(e.limit(), None);
            assert!(!Diagnostic::from(e).is_resource());
        }
    }

    #[test]
    fn the_size_message_names_the_limit() {
        for (limit, shown) in [(2_000_000, "2,000,000"), (100, "100"), (1_000, "1,000")] {
            let message = ResourceError::Size(limit).to_string();
            assert_eq!(
                message,
                format!("a value was too large to write out (over {shown} parts)")
            );
        }
        assert!(!ResourceError::Work.to_string().contains("write out"));
        assert_eq!(Limits::for_stack(1 << 20).size, 2_000_000);
    }

    #[test]
    fn a_text_too_long_says_how_long_where_that_is_known() {
        assert_eq!(
            ResourceError::TextTooLong(Some(6_000_000_000)).to_string(),
            "it needed a text of 6,000,000,000 characters, more than a text can hold"
        );
        assert_eq!(
            ResourceError::TextTooLong(None).to_string(),
            "it needed a text of more characters than a text can hold"
        );
    }

    #[test]
    fn bytes_or_an_array_too_long_say_how_long() {
        assert_eq!(
            ResourceError::BytesTooLong(5_000_000_000).to_string(),
            "it needed a `Bytes` of 5,000,000,000 bytes, more than a `Bytes` can hold"
        );
        assert_eq!(
            ResourceError::ArrayTooLong(Some(100_000_000_000)).to_string(),
            "it needed an array of 100,000,000,000 elements, which takes more evaluation steps \
             than allowed"
        );
        assert_eq!(
            ResourceError::ArrayTooLong(None).to_string(),
            "it needed an array of so many elements that making it takes more evaluation steps \
             than allowed"
        );
    }

    #[test]
    fn the_resource_kinds_are_named() {
        assert_eq!(ResourceError::Work.kind(), "steps");
        assert_eq!(ResourceError::Depth.kind(), "depth");
        assert_eq!(
            ResourceError::Nesting("elaborator").kind(),
            "nesting (elaborator)"
        );
        assert_eq!(ResourceError::Size(1).kind(), "size");
        assert_eq!(ResourceError::TextTooLong(None).kind(), "text length");
        assert_eq!(ResourceError::BytesTooLong(1).kind(), "bytes length");
        assert_eq!(ResourceError::ArrayTooLong(None).kind(), "array length");
        assert_eq!(ResourceError::Deadline.kind(), "deadline");
        assert_eq!(ResourceError::Cancelled.kind(), "cancelled");
    }

    #[test]
    fn tracing_is_off_when_the_variable_is_unset() {
        assert!(!trace_resource());
    }

    fn steps(b: &Budget, n: u32) -> Result<()> {
        (0..n).try_for_each(|_| b.step())
    }

    /// Recurses `depth` levels, each a [`Budget::nesting`] check with a
    /// kilobyte of its own stack.
    #[inline(never)]
    fn nest(b: &Budget, depth: usize) -> Result<()> {
        let pad = std::hint::black_box([0u8; 1024]);
        b.nesting("test")?;
        if depth > 0 {
            nest(b, depth - 1)?;
        }
        std::hint::black_box(pad);
        Ok(())
    }

    /// SW-1446: an operation started deep inside another gets what is left
    /// of the outer one's stack, not a full allowance from where it starts.
    #[test]
    fn a_nested_operation_may_not_go_below_the_outer_floor() {
        let b = Budget::default();
        let _op = b.operation(Limits::stack_only(64 * 1024));
        // Without the clamp, 1 MiB from here would be far past the outer
        // 64 KiB; with it, the inner operation stops where the outer would.
        fn inner(b: &Budget, depth: usize) -> Result<()> {
            if depth == 0 {
                let _inner = b.operation(Limits::stack_only(1024 * 1024));
                assert_eq!(nest(b, 4096), Err(ResourceError::Nesting("test")));
                assert_eq!(b.exhausted(), Some(ResourceError::Nesting("test")));
                return Ok(());
            }
            let pad = std::hint::black_box([0u8; 1024]);
            let r = inner(b, depth - 1);
            std::hint::black_box(pad);
            r
        }
        inner(&b, 32).unwrap();
        // The outer operation, whose floor is further away, is unaffected.
        assert_eq!(b.exhausted(), None);
        assert_eq!(nest(&b, 8), Ok(()));
    }

    /// SW-962: an attempt's own stack budget (here none at all) doesn't
    /// stop it; how deep it may go is the operation's, so the same attempt
    /// gives the same answer in a debug build, whose frames are larger.
    #[test]
    fn an_attempt_may_go_as_deep_as_its_operation() {
        let b = Budget::default();
        let _op = b.operation(Limits::for_stack(1024 * 1024));
        {
            let _attempt = b.attempt(Limits {
                stack: 0,
                ..Limits::default()
            });
            assert_eq!(nest(&b, 64), Ok(()));
        }
        // An operation with its own stack budget is stopped by it.
        {
            let _inner = b.operation(Limits {
                stack: 0,
                ..Limits::default()
            });
            assert_eq!(nest(&b, 64), Err(ResourceError::Nesting("test")));
        }
        assert_eq!(b.exhausted(), None);
    }

    /// Out of steps, it stays out.
    #[test]
    fn an_operation_goes_on_after_frames_only() {
        let b = Budget::default();
        let limits = Limits {
            work: 10,
            frames: 5,
            ..Limits::default()
        };
        let saved = b.start(limits);
        assert_eq!(b.frames(6), Err(ResourceError::Depth));
        assert_eq!(b.step(), Err(ResourceError::Depth));
        assert!(b.go_on_after_frames());
        assert_eq!((b.step(), b.exhausted()), (Ok(()), None));
        while b.step().is_ok() {}
        assert!(!b.go_on_after_frames());
        assert_eq!(b.exhausted(), Some(ResourceError::Work));
        b.restore(saved);
    }

    /// An attempt that reaches the operation's stack floor ends the
    /// operation too: it has no answer, not the one "no" would give. One
    /// that runs out of its own steps is just "no".
    #[test]
    fn an_attempt_out_of_stack_ends_its_operation() {
        let b = Budget::default();
        let _op = b.operation(Limits::for_stack(1024 * 1024));
        {
            let _attempt = b.attempt(Limits {
                work: 5,
                ..Limits::default()
            });
            assert_eq!(steps(&b, 10), Err(ResourceError::Work));
        }
        assert_eq!(b.exhausted(), None);
        assert_eq!(steps(&b, 10), Ok(()));
        {
            let _attempt = b.attempt(Limits::default());
            assert_eq!(nest(&b, 1024), Err(ResourceError::Nesting("test")));
        }
        assert_eq!(b.exhausted(), Some(ResourceError::Nesting("test")));
        assert!(b.step().is_err());
    }

    /// SW-6999: what a computation run aside takes, or runs out of, leaves
    /// the operation with all the steps it had (a hint trial must never
    /// make a declaration run out under `lint` when `check` passes it).
    #[test]
    fn work_run_aside_is_not_charged_to_the_operation() {
        let b = Budget::default();
        let _op = b.operation(Limits {
            work: 100,
            ..Limits::default()
        });
        assert_eq!(steps(&b, 60), Ok(()));
        let inside = b.aside(
            Limits {
                work: 50,
                ..Limits::default()
            },
            || steps(&b, 80),
        );
        assert_eq!(inside, Err(ResourceError::Work));
        assert_eq!(b.exhausted(), None);
        // Exactly the 40 steps left before the aside are still there.
        assert_eq!(steps(&b, 40), Ok(()));
        assert_eq!(steps(&b, 1), Err(ResourceError::Work));
    }

    /// SW-8917: the steps taken aside are told apart from the total, those
    /// of an aside inside another once, and none that aren't counted.
    #[test]
    fn work_run_aside_is_told_apart() {
        let b = Budget::default();
        let _op = b.operation(Limits::default());
        assert_eq!(steps(&b, 60), Ok(()));
        assert_eq!(b.aside_work(), 0);
        let within = b.aside(Limits::default(), || {
            steps(&b, 5)?;
            b.aside(Limits::default(), || steps(&b, 7))?;
            steps(&b, 3)
        });
        assert_eq!(within, Ok(()));
        assert_eq!((b.total_work(), b.aside_work()), (75, 15));
        let uncounted = b.uncounted(|| b.aside(Limits::default(), || steps(&b, 9)));
        assert_eq!(uncounted, Ok(()));
        assert_eq!((b.total_work(), b.aside_work()), (75, 15));
    }

    /// SW-8396: work done apart has the operation's own limits afresh, and
    /// whatever it runs out of, the operation has all it had.
    /// What a trace prints may take any number of steps, or run out: the
    /// attempt it is printed in has all it had (SW-8581).
    #[test]
    fn work_unseen_leaves_the_operation_as_it_was() {
        let b = Budget::default();
        let _operation = b.operation(Limits {
            work: 100,
            ..Limits::default()
        });
        let mut remaining = 20;
        let result = b.limited(&mut remaining, || -> Result<()> {
            steps(&b, 10)?;
            let before = (b.clock(), b.work_left());
            let within = Limits {
                work: 50,
                ..Limits::default()
            };
            assert_eq!(b.unseen(within, || steps(&b, 40)), Ok(()));
            assert_eq!(b.unseen(within, || steps(&b, 60)), Err(ResourceError::Work));
            assert_eq!((b.clock(), b.work_left()), before);
            assert_eq!(b.exhausted(), None);
            assert_eq!(b.take_ran_out_in(), None);
            steps(&b, 10)
        });
        assert_eq!(result, Ok(Some(())));
        assert_eq!(remaining, 0);
    }

    #[test]
    fn work_done_apart_leaves_the_operation_all_it_had() {
        let b = Budget::default();
        let _op = b.operation(Limits {
            work: 100,
            frames: 10,
            ..Limits::default()
        });
        assert_eq!(steps(&b, 60), Ok(()));
        let before = b.total_work();
        assert_eq!(b.apart(|| steps(&b, 90)), (Ok(()), 90));
        assert_eq!(b.total_work() - before, 90);
        assert_eq!(b.apart(|| steps(&b, 200)).0, Err(ResourceError::Work));
        assert_eq!(b.exhausted(), None);
        // Exactly the 40 steps left before are still there.
        assert_eq!(steps(&b, 40), Ok(()));
        assert_eq!(steps(&b, 1), Err(ResourceError::Work));
    }

    /// SW-8396: work done apart that the operation goes on with is the
    /// operation's, and in the total once.
    #[test]
    fn work_done_apart_and_taken_in_is_the_operations() {
        let b = Budget::default();
        let _op = b.operation(Limits {
            work: 100,
            ..Limits::default()
        });
        let before = b.total_work();
        for _ in 0..2 {
            let (done, taken) = b.apart(|| steps(&b, 45));
            assert_eq!(done, Ok(()));
            assert_eq!(b.take_in(taken), Ok(()));
        }
        assert_eq!(b.total_work() - before, 90);
        let (_, taken) = b.apart(|| steps(&b, 11));
        assert_eq!(b.take_in(taken), Err(ResourceError::Work));
        assert_eq!(b.exhausted(), Some(ResourceError::Work));
    }

    /// SW-4896: running out of frames leaves the operation running, and
    /// the steps taken count as the operation's either way; running out of
    /// steps ends the operation.
    #[test]
    fn unless_out_of_frames_charges_its_steps_to_the_operation() {
        let b = Budget::default();
        let _op = b.operation(Limits {
            work: 100,
            frames: 10,
            ..Limits::default()
        });
        let ran_out = b.unless_out_of_frames(|| {
            steps(&b, 30)?;
            b.frames(11)
        });
        assert_eq!(ran_out, Ok(None));
        assert_eq!(b.exhausted(), None);
        assert_eq!(steps(&b, 30), Ok(()));
        // 60 of the 100 used: the attempt may take only the 40 left.
        let over = b.unless_out_of_frames(|| steps(&b, 50));
        assert_eq!(over, Err(ResourceError::Work));
        assert_eq!(b.exhausted(), Some(ResourceError::Work));
        assert!(b.step().is_err());
    }

    #[test]
    fn a_limited_part_that_goes_over_ends_without_ending_the_operation() {
        let b = Budget::default();
        let _op = b.operation(Limits::default());
        let mut remaining = 5;
        assert_eq!(b.limited(&mut remaining, || steps(&b, 10)), Ok(None));
        assert_eq!(remaining, 0);
        // The operation itself is fine, and has its own limit again.
        assert_eq!(b.exhausted(), None);
        assert_eq!(steps(&b, 1000), Ok(()));
    }

    #[test]
    fn a_limited_part_that_stays_under_is_charged_what_it_used() {
        let b = Budget::default();
        let _op = b.operation(Limits::default());
        let mut remaining = 100;
        assert_eq!(b.limited(&mut remaining, || steps(&b, 10)), Ok(Some(())));
        assert_eq!(remaining, 90);
        // A second part draws on what is left.
        assert_eq!(b.limited(&mut remaining, || steps(&b, 95)), Ok(None));
        assert_eq!(remaining, 0);
    }

    /// Words of big-number work stop only the part allowed them, and cost
    /// the operation no steps (SW-7436).
    #[test]
    fn a_part_allowed_some_number_words_ends_without_ending_the_operation() {
        let b = Budget::default();
        let _op = b.operation(Limits {
            work: 1_000,
            ..Limits::default()
        });
        let words = |n: u64| b.number_words(|| n);
        assert_eq!(b.limited_words(100, || words(60)), Ok(Some(())));
        assert_eq!(b.limited_words(100, || words(60).and(words(60))), Ok(None));
        assert_eq!(b.exhausted(), None);
        // Outside such a part, and not counted otherwise, words are free.
        assert_eq!(words(10_000), Ok(()));
        assert_eq!(steps(&b, 990), Ok(()));
        // Inside another, a part has what the outer one has left, and going
        // over that ends the outer one.
        let nested = b.limited_words(100, || {
            words(70)?;
            b.limited_words(50, || words(40))
        });
        assert_eq!(nested, Ok(None));
        assert_eq!(b.exhausted(), None);
    }

    /// Going over a part's words after the operation ran out of its own
    /// steps leaves it out of steps: that stop isn't the part's to take
    /// back.
    #[test]
    fn a_part_over_its_words_after_the_operation_ran_out_keeps_it_out() {
        let b = Budget::default();
        let _op = b.operation(Limits {
            work: 10,
            ..Limits::default()
        });
        let read = b.limited_words(100, || {
            assert_eq!(steps(&b, 20), Err(ResourceError::Work));
            b.number_words(|| 200)
        });
        assert_eq!(read, Err(ResourceError::Work));
        assert_eq!(b.exhausted(), Some(ResourceError::Work));
    }

    #[test]
    fn a_watched_flag_stops_the_operation_within_a_poll_and_every_later_one() {
        let b = Budget::default();
        let flag = Arc::new(AtomicBool::new(false));
        b.set_cancel_flag(flag.clone());
        b.watch_cancel(true);
        {
            let _op = b.operation(Limits::default());
            assert_eq!(steps(&b, 3 * POLL as u32), Ok(()));
            flag.store(true, Ordering::Relaxed);
            let taken = (1..=POLL + 1).find(|_| b.step().is_err());
            assert!(taken.is_some(), "not stopped within a poll");
            assert_eq!(b.exhausted(), Some(ResourceError::Cancelled));
        }
        assert!(b.cancelled());
        // Sticky, even once the flag is cleared: the check is no result.
        flag.store(false, Ordering::Relaxed);
        {
            let _op = b.operation(Limits::default());
            assert_eq!(b.step(), Err(ResourceError::Cancelled));
        }
        b.reset();
        let _op = b.operation(Limits::default());
        assert_eq!(steps(&b, 3 * POLL as u32), Ok(()));
    }

    #[test]
    fn a_flag_that_isnt_watched_changes_nothing() {
        let b = Budget::default();
        let flag = Arc::new(AtomicBool::new(true));
        b.set_cancel_flag(flag);
        let _op = b.operation(Limits::default());
        assert_eq!(steps(&b, 3 * POLL as u32), Ok(()));
        assert!(!b.cancelled());
    }

    #[test]
    fn a_limited_part_still_runs_out_with_the_flag_watched() {
        let b = Budget::default();
        b.set_cancel_flag(Arc::new(AtomicBool::new(false)));
        b.watch_cancel(true);
        let _op = b.operation(Limits::default());
        let mut remaining = 3 * POLL;
        assert_eq!(
            b.limited(&mut remaining, || steps(&b, 4 * POLL as u32)),
            Ok(None)
        );
        assert_eq!(b.exhausted(), None);
        assert_eq!(steps(&b, 1000), Ok(()));
    }

    /// SW-1017: a deadline that passes stops the operation running, from
    /// inside, within a few polls; an attempt it stops ends the operation it
    /// is part of (the answer would depend on the machine's speed), and the
    /// next operation is unaffected.
    #[test]
    fn a_deadline_stops_the_operation_running_and_the_attempts_in_it() {
        let b = Budget::default();
        b.set_deadline(Some(Instant::now()));
        {
            let _op = b.operation(Limits::default());
            let _attempt = b.attempt(Limits::default());
            assert_eq!(steps(&b, 4 * POLL as u32), Err(ResourceError::Deadline));
        }
        assert!(b.take_timed_out());
        assert!(!b.take_timed_out());
        // The attempt was inside an operation: that ran out too.
        {
            let _op = b.operation(Limits::default());
            {
                let _attempt = b.attempt(Limits::default());
                assert_eq!(steps(&b, 4 * POLL as u32), Err(ResourceError::Deadline));
            }
            assert_eq!(b.exhausted(), Some(ResourceError::Deadline));
        }
        assert_eq!(b.exhausted(), None);
        b.set_deadline(None);
        let _op = b.operation(Limits::default());
        assert_eq!(steps(&b, 4 * POLL as u32), Ok(()));
        // A deadline far away costs nothing.
        b.set_deadline(Some(Instant::now() + std::time::Duration::from_secs(3600)));
        assert_eq!(steps(&b, 4 * POLL as u32), Ok(()));
    }

    /// SW-2049: a cap on the clock stops the operation like a deadline, at
    /// the same step on every run, and the clock keeps counting through a
    /// nested operation.
    #[test]
    fn a_work_cap_stops_at_the_same_work_and_the_clock_never_goes_back() {
        let b = Budget::default();
        let _op = b.operation(Limits::default());
        assert_eq!(steps(&b, 100), Ok(()));
        let before = b.clock();
        {
            let _inner = b.operation(Limits::default());
            assert!(
                b.clock() >= before,
                "the clock ran back inside an operation"
            );
            assert_eq!(steps(&b, 50), Ok(()));
        }
        assert_eq!(b.clock(), before + 50);
        b.set_work_cap(Some(before + 50 + 2 * POLL));
        assert!(!b.work_cap_reached());
        assert_eq!(steps(&b, 8 * POLL as u32), Err(ResourceError::Deadline));
        assert!(b.work_cap_reached());
        assert!(b.take_timed_out());
        // It stopped within a poll of the cap, not at a time.
        assert!(b.clock() <= before + 50 + 3 * POLL);
    }

    /// SW-2009: the sink is told when the steps pass its first count and
    /// each double of it, with the definition last entered, and taking the
    /// same steps with it installed runs out at the same point.
    #[test]
    fn a_progress_sink_is_told_at_each_doubling_and_changes_nothing() {
        let b = Budget::default();
        type Told = Rc<RefCell<Vec<(Due, Option<usize>)>>>;
        let told: Told = Rc::default();
        let sink = {
            let told = told.clone();
            Rc::new(move |due, entered| told.borrow_mut().push((due, entered)))
        };
        let limits = Limits {
            work: 10 * POLL,
            ..Limits::default()
        };
        let _op = b.operation(limits);
        assert!(b.set_progress(Some(sink), 2 * POLL).is_none());
        b.enter_definition(7, false);
        // Once more where it is asked for.
        b.progress_at(Some(b.total_work() + 5 * POLL));
        assert_eq!(steps(&b, 9 * POLL as u32), Ok(()));
        assert_eq!(
            *told.borrow(),
            [
                (Due::Steps(2 * POLL), Some(7)),
                (Due::Steps(4 * POLL), Some(7)),
                (Due::Asked, Some(7)),
                (Due::Steps(8 * POLL), Some(7))
            ]
        );
        assert_eq!(steps(&b, POLL as u32), Ok(()));
        assert_eq!(b.step(), Err(ResourceError::Work));
        // Put back, it is due when it was; removed, it is told nothing more.
        let taken = b.set_progress(None, 0);
        assert!(taken.is_some());
        assert!(b.restore_progress(taken).is_none());
        assert!(b.set_progress(None, 0).is_some());
        assert_eq!(told.borrow().len(), 4);
    }

    /// SW-8800: a declaration's second way has limits of its own, and what
    /// the first took still counts for when the sink is told.
    #[test]
    fn a_progress_sink_counts_the_steps_before_an_attempt() {
        let b = Budget::default();
        let told: Rc<RefCell<Vec<Due>>> = Rc::default();
        let sink = {
            let told = told.clone();
            Rc::new(move |due, _| told.borrow_mut().push(due))
        };
        let limits = Limits {
            work: 10 * POLL,
            ..Limits::default()
        };
        let _op = b.operation(limits);
        assert!(b.set_progress(Some(sink), 4 * POLL).is_none());
        assert_eq!(steps(&b, 6 * POLL as u32), Ok(()));
        b.progress_at(Some(b.steps_so_far() + POLL));
        {
            let _second = b.attempt(limits);
            assert_eq!(steps(&b, 6 * POLL as u32), Ok(()));
            assert_eq!(b.steps_so_far(), 12 * POLL);
        }
        assert_eq!(b.steps_so_far(), 12 * POLL);
        assert_eq!(
            *told.borrow(),
            [Due::Steps(4 * POLL), Due::Asked, Due::Steps(8 * POLL)]
        );
    }

    /// SW-8747: the number a count began at is kept while it goes down, and
    /// one that is only looked at gives way to the next.
    #[test]
    fn a_countdown_is_noted_from_where_it_began() {
        let b = Budget::default();
        let noted = b.countdown();
        b.note_countdown(3, 100);
        b.note_countdown(1, 5000);
        assert_eq!(noted.from(), None);
        for n in (101..=1000).rev() {
            b.note_countdown(2, n);
            b.note_countdown(1, 500);
        }
        b.note_countdown(2, 5000);
        assert_eq!(noted.from(), Some((2, 1000)));
        noted.clear();
        assert_eq!(noted.from(), None);
    }

    #[test]
    fn running_out_of_the_operations_own_steps_is_not_hidden() {
        let b = Budget::default();
        let _op = b.operation(Limits {
            work: 50,
            ..Limits::default()
        });
        let mut remaining = 1_000;
        // The caller's allowance is more than the operation has left.
        assert_eq!(
            b.limited(&mut remaining, || steps(&b, 100)),
            Err(ResourceError::Work)
        );
        assert_eq!(b.exhausted(), Some(ResourceError::Work));
    }

    /// Going over the steps or the words of a limited part is that part's to
    /// take back; the operation having fewer steps left isn't.
    #[test]
    fn work_limited_in_steps_and_words_gives_up_on_its_own_limits_only() {
        let b = Budget::default();
        let _op = b.operation(Limits::default());
        assert_eq!(b.limited_work(100, || steps(&b, 10)), Ok(Some(())));
        assert_eq!(b.limited_work(100, || steps(&b, 200)), Ok(None));
        assert_eq!(b.work.get(), 10 + 101, "charged");
        // Words for 100 steps: a twenty-thousandth of `read_words`.
        let words = |share: u64| b.limited_work(100, || b.number_words(|| read_words() / share));
        assert_eq!(words(20_000), Ok(Some(())));
        assert_eq!(words(10_000), Ok(None));
        assert_eq!(
            (b.exhausted(), b.limit.get()),
            (None, Limits::default().work)
        );
        let _op = b.operation(Limits {
            work: 50,
            ..Limits::default()
        });
        assert_eq!(
            b.limited_work(100, || steps(&b, 200)),
            Err(ResourceError::Work)
        );
        assert_eq!(b.exhausted(), Some(ResourceError::Work));
    }

    /// Inside a part limited to fewer steps or words, going over is that
    /// part's to take back, and the operation gets its own step limit back.
    #[test]
    fn limited_work_nests_in_a_limited_part() {
        let b = Budget::default();
        let _op = b.operation(Limits::default());
        let limit = b.limit.get();
        let mut few = 100;
        let read = b.limited(&mut few, || b.limited_work(1_000, || steps(&b, 200)));
        assert_eq!(read, Ok(None));
        assert_eq!((b.exhausted(), b.limit.get()), (None, limit));
        let read = b.limited_words(10, || b.limited_work(1_000, || b.number_words(|| 20)));
        assert_eq!(read, Ok(None));
        assert_eq!((b.exhausted(), b.limit.get()), (None, limit));
        assert_eq!(steps(&b, 3_000), Ok(()));
    }
}
