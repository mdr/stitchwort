//! What a runner of `main` shares with the host: how input is read, and the
//! errors a run can stop with. Used by both the reference runner
//! (`stitchwort_driver::run`) and the runtime's ([`crate::run`]), so that
//! they read input and report errors exactly alike.

use std::fmt;
use std::io::{self, BufRead, IoSlice, Read, Write};

use stitchwort_core::ResourceError;
use stitchwort_syntax::{Diagnostic, Span};

#[cfg(unix)]
pub mod net;
#[cfg(unix)]
pub mod stop;
pub mod table;
pub mod trace;

/// Why a run stopped early.
#[derive(Debug)]
pub enum RunError {
    /// Evaluating the program ran out of resources.
    Resource(ResourceError),
    /// Evaluating the program recursed too deeply: the same as
    /// `Resource(ResourceError::Depth)`, with which functions had the most
    /// pending calls.
    Deep(String),
    /// Reading standard input failed.
    Read(io::Error),
    /// Line `line` (counting from 1) of the input isn't valid UTF-8.
    /// For `readAll`, the first line that isn't.
    InvalidUtf8 { line: usize },
    /// Writing or flushing standard output failed.
    Write(io::Error),
    /// Changing the terminal's settings for keys mode failed.
    Terminal(io::Error),
    /// The program couldn't be lowered for the machine (`E-RESOURCE` for
    /// nesting too deep, or an internal error). Only the machine reports it.
    Lowering(Diagnostic),
    /// The program printed more than `max` bytes, its output limit: in the
    /// whole run, or since it last waited for input (a live run's
    /// [`crate::run::LimitScope`]).
    OutputLimit { max: usize },
    /// The run reached code it has no way to run
    /// ([`ResourceError::Unreachable`]), in the body of global `at` if
    /// known: an open goal's constant (named `half.?1`), or a branch the
    /// kernel found impossible, which only a false goal's erased proof
    /// reaches. The driver, which knows the goals, words it
    /// (`Session::unreachable_diagnostic`); [`RunError::diagnostic`] says
    /// what the runtime alone can.
    Unreachable { at: Option<std::rc::Rc<str>> },
    /// `main` failed with this message, and nothing handled it
    /// (`Fail`, docs/proposals/errors.md §3.5). The runner reports it as
    /// `error: <msg>` and exits with 1; it is not a runtime error.
    Failed(String),
    /// `main` returned this nonzero `ExitStatus`
    /// (docs/proposals/exit-status.md). Not a fault: the runner exits with
    /// the code and says nothing. A status of 0 is `Ok(())`.
    Exit(u8),
    /// The program asked for the host operation `name` (`IO.host`), which
    /// this runner can't perform: no such name, or one with no body in
    /// this build.
    NoHostOperation { name: String },
    /// The program gave a host operation (`IO.host`) an argument whose
    /// `Items` nest more than [`table::MAX_DEPTH`] deep.
    WireTooDeep,
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RunError::Resource(e) => write!(f, "ran out of resources: {e}"),
            RunError::Deep(_) => write!(f, "ran out of resources: {}", ResourceError::Depth),
            RunError::Read(e) => write!(f, "can't read standard input: {e}"),
            RunError::InvalidUtf8 { line } => {
                write!(f, "line {line} of standard input isn't valid UTF-8")
            }
            RunError::Write(e) => write!(f, "can't write standard output: {e}"),
            RunError::Terminal(e) => write!(f, "can't change the terminal's settings: {e}"),
            RunError::Lowering(d) => write!(f, "{}", d.message),
            RunError::OutputLimit { max } => {
                write!(f, "the program printed more than {max} bytes, its limit")
            }
            RunError::Failed(msg) => write!(f, "{msg}"),
            RunError::Exit(code) => write!(f, "exit status {code}"),
            RunError::NoHostOperation { name } => {
                write!(f, "this runner can't perform `{name}`")?;
                match table::operation(name) {
                    Some(op) => write!(f, ", which {}", op.does),
                    None => Ok(()),
                }
            }
            RunError::WireTooDeep => write!(
                f,
                "a host operation's argument nests more than {} deep",
                table::MAX_DEPTH
            ),
            RunError::Unreachable { at } => match at.as_deref().and_then(goal_of) {
                Some(_) if let Some(message) = at.as_deref().and_then(|a| split_goal_name(a).1) => {
                    write!(f, "{message}")
                }
                Some((owner, hole)) => write!(
                    f,
                    "the program reached open goal {hole} of `{owner}` (a `?`), which has no \
                     value to run"
                ),
                None => write!(
                    f,
                    "the program reached a branch that can't be reached{}: a proof it relies \
                     on is an open goal (`?`) whose statement is false",
                    at.as_ref()
                        .map_or(String::new(), |at| format!(" in `{at}`"))
                ),
            },
        }
    }
}

impl RunError {
    /// The error to report: `E-RESOURCE`, pointing at where `main` is
    /// defined, or `E-IO`.
    pub fn diagnostic(&self, main: impl Into<Span>) -> Diagnostic {
        let main = main.into();
        match self {
            RunError::Resource(e) => {
                Diagnostic::from(*e).with_label(main, "while running this program")
            }
            RunError::Deep(report) => Diagnostic::from(ResourceError::Depth)
                .with_label(main, "while running this program")
                .with_note(format!("the recursion was deepest in {report}")),
            RunError::Lowering(d) => d.clone(),
            RunError::OutputLimit { .. } => Diagnostic::error("E-OUTPUT", self.to_string())
                .with_label(main, "while running this program"),
            RunError::Failed(msg) => Diagnostic::error("E-FAIL", msg.clone()),
            RunError::Unreachable { .. } => Diagnostic::error("E-UNREACHABLE", self.to_string())
                .with_label(main, "while running this program"),
            _ => Diagnostic::error("E-IO", self.to_string()),
        }
    }
}

/// The declaration and number of the open goal whose assumption is named
/// `name` (`half.?1`: `half`'s first `?`), if it is one.
pub fn goal_of(name: &str) -> Option<(&str, u32)> {
    let (owner, hole) = split_goal_name(name).0.rsplit_once(".?")?;
    Some((owner, hole.parse().ok()?))
}

/// The messages of the open goals standing for data, by the goal's full
/// name: "reached `?` at a.sw:3:10 (`half` isn't written yet)". The driver
/// registers them before lowering a program ([`register_goal_message`]), so
/// that a program that no longer has the sources (a built executable, a JS
/// module) says where it stopped.
static GOAL_MESSAGES: std::sync::Mutex<Vec<(String, String)>> = std::sync::Mutex::new(Vec::new());

/// Remembers that reaching the goal named `name` (`half.?1`) is reported
/// as `message`.
pub fn register_goal_message(name: &str, message: String) {
    let mut all = GOAL_MESSAGES.lock().unwrap_or_else(|e| e.into_inner());
    all.retain(|(n, _)| n != name);
    all.push((name.to_string(), message));
}

/// What [`register_goal_message`] remembered for the goal named `name`.
pub fn goal_message(name: &str) -> Option<String> {
    let all = GOAL_MESSAGES.lock().unwrap_or_else(|e| e.into_inner());
    all.iter().find(|(n, _)| n == name).map(|(_, m)| m.clone())
}

/// Separates a lowered open goal's global name from its message (the unit
/// separator), so that the message goes wherever the name does: into a
/// built program's tables.
pub const GOAL_MESSAGE_SEPARATOR: char = '\u{1f}';

/// A global's name without the message a lowered open goal carries.
pub fn split_goal_name(name: &str) -> (&str, Option<&str>) {
    match name.split_once(GOAL_MESSAGE_SEPARATOR) {
        Some((name, message)) => (name, Some(message)),
        None => (name, None),
    }
}

impl From<ResourceError> for RunError {
    fn from(e: ResourceError) -> RunError {
        RunError::Resource(e)
    }
}

/// The next line of input without its line ending, or `None` at the end.
/// `lines` counts the lines read so far.
pub fn read_line(input: &mut impl BufRead, lines: &mut usize) -> Result<Option<String>, RunError> {
    read_line_within(input, lines, crate::text::MAX_LEN)
}

/// [`read_line`], for texts of at most `most` characters: a longer line ends
/// the run as any other text too long to hold does.
fn read_line_within(
    input: &mut impl BufRead,
    lines: &mut usize,
    most: usize,
) -> Result<Option<String>, RunError> {
    let mut bytes = Vec::new();
    if input
        .read_until(b'\n', &mut bytes)
        .map_err(RunError::Read)?
        == 0
    {
        return Ok(None);
    }
    *lines += 1;
    if bytes.last() == Some(&b'\n') {
        bytes.pop();
        if bytes.last() == Some(&b'\r') {
            bytes.pop();
        }
    }
    let line = String::from_utf8(bytes).map_err(|_| RunError::InvalidUtf8 { line: *lines })?;
    // A character is at least a byte, so nearly every line is let through
    // uncounted.
    if line.len() > most {
        let characters = line.chars().count();
        if characters > most {
            return Err(ResourceError::TextTooLong(Some(characters as u64)).into());
        }
    }
    Ok(Some(line))
}

#[cfg(test)]
mod read_line_tests {
    use super::*;

    #[test]
    fn a_line_longer_than_a_text_is_refused_by_its_characters() {
        let read = |input: &str| {
            let mut lines = 0;
            read_line_within(&mut input.as_bytes(), &mut lines, 4).map_err(|e| e.to_string())
        };
        assert_eq!(read("abcd\r\nrest"), Ok(Some("abcd".to_string())));
        // Eight bytes, but four characters.
        assert_eq!(
            read("\u{e9}\u{e9}\u{e9}\u{e9}\n"),
            Ok(Some("\u{e9}\u{e9}\u{e9}\u{e9}".to_string()))
        );
        assert_eq!(
            read("abcde\nrest"),
            Err(
                "ran out of resources: it needed a text of 5 characters, more than a text can \
                 hold"
                    .to_string()
            )
        );
    }
}

/// What `IO.console` reports (docs/proposals/terminal-io.md §4.2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConsoleInfo {
    pub input_is_terminal: bool,
    pub output_is_terminal: bool,
    /// The terminal's size; 0 by 0 when it isn't known.
    pub columns: u64,
    pub rows: u64,
}

/// The terminal side of the host: what `IO.console` and `IO.keysMode` do
/// (docs/proposals/terminal-io.md §4.6). `crates/rt` is also built for
/// WebAssembly, so the terminal implementation lives in `crates/cli`; here
/// there's only [`NoTerminal`].
pub trait Terminal {
    /// What `IO.console` gives.
    fn console(&mut self) -> ConsoleInfo;

    /// Enters (`on`) or leaves keys mode; nothing if it's already so. Any
    /// screen setup is written to `output`, which this flushes when it
    /// writes. `output` is the program's own, so the setup lands in order
    /// with what the program printed.
    fn keys_mode(&mut self, on: bool, output: &mut dyn Write) -> Result<(), RunError>;
}

impl<T: Terminal + ?Sized> Terminal for &mut T {
    fn console(&mut self) -> ConsoleInfo {
        (**self).console()
    }

    fn keys_mode(&mut self, on: bool, output: &mut dyn Write) -> Result<(), RunError> {
        (**self).keys_mode(on, output)
    }
}

/// A host without a terminal: `IO.console` says neither side is one, with
/// the size unknown, and keys mode changes nothing. The playground, the
/// tests, and every runner off Unix.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoTerminal;

impl Terminal for NoTerminal {
    fn console(&mut self) -> ConsoleInfo {
        ConsoleInfo::default()
    }

    fn keys_mode(&mut self, _on: bool, _output: &mut dyn Write) -> Result<(), RunError> {
        Ok(())
    }
}

/// The bytes of one read, for `IO.readBytes`: what `input` has buffered, or
/// one read if nothing is; `None` at the end. `lines` counts the line
/// endings taken, so that a later `readLine`'s errors name the right line.
pub fn read_bytes(
    input: &mut impl BufRead,
    lines: &mut usize,
) -> Result<Option<Vec<u8>>, RunError> {
    let bytes = input.fill_buf().map_err(RunError::Read)?.to_vec();
    input.consume(bytes.len());
    if bytes.is_empty() {
        return Ok(None);
    }
    *lines += bytes.iter().filter(|&&b| b == b'\n').count();
    Ok(Some(bytes))
}

/// `IO.print`: the text and a line ending, offered to `output` in one call,
/// so that one that a signal flushes takes the whole line or none of it.
pub fn write_line(output: &mut impl Write, text: &str) -> Result<(), RunError> {
    let mut parts = [IoSlice::new(text.as_bytes()), IoSlice::new(b"\n")];
    let mut left = &mut parts[..];
    // The line ending is never empty, so something is always left to write
    // until all of it is.
    while !left.is_empty() {
        match output.write_vectored(left) {
            Ok(0) => return Err(RunError::Write(io::ErrorKind::WriteZero.into())),
            Ok(n) => IoSlice::advance_slices(&mut left, n),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(RunError::Write(e)),
        }
    }
    Ok(())
}

/// `IO.write`: the text, with no line ending, then a flush.
pub fn write_text(output: &mut impl Write, text: &str) -> Result<(), RunError> {
    output
        .write_all(text.as_bytes())
        .and_then(|()| output.flush())
        .map_err(RunError::Write)
}

/// `IO.printError`: the text and a line ending on standard error, after
/// flushing `output`, so the two streams interleave as the program wrote
/// them where both go to one terminal. A standard error that can't be
/// written to is ignored: it is where the program would say so.
pub fn print_error(output: &mut impl Write, text: &str) -> Result<(), RunError> {
    output.flush().map_err(RunError::Write)?;
    let mut errors = io::stderr().lock();
    let _ = errors
        .write_all(text.as_bytes())
        .and_then(|()| errors.write_all(b"\n"))
        .and_then(|()| errors.flush());
    Ok(())
}

/// Everything that remains of the input. `lines` counts the lines read so
/// far, a last line without a line ending included.
pub fn read_all(input: &mut impl BufRead, lines: &mut usize) -> Result<String, RunError> {
    let mut bytes = Vec::new();
    // One byte past what a text can hold, so that a longer input is refused
    // without being read whole.
    input
        .by_ref()
        .take(crate::text::MAX_LEN as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(RunError::Read)?;
    if bytes.len() > crate::text::MAX_LEN {
        return Err(RunError::Read(io::Error::new(
            io::ErrorKind::InvalidData,
            crate::text::TOO_LONG,
        )));
    }
    match String::from_utf8(bytes) {
        Ok(text) => {
            *lines += text.lines().count();
            Ok(text)
        }
        Err(e) => {
            let valid = &e.as_bytes()[..e.utf8_error().valid_up_to()];
            let before = valid.iter().filter(|&&b| b == b'\n').count();
            Err(RunError::InvalidUtf8 {
                line: *lines + before + 1,
            })
        }
    }
}

/// Where a fresh random number comes from. A native build uses the
/// operating system's entropy (see [`random_seed`]); the browser, where the
/// standard library has none, installs `crypto.getRandomValues` with
/// [`set_random_source`].
static RANDOM_SOURCE: std::sync::OnceLock<fn() -> u64> = std::sync::OnceLock::new();

/// Replaces the source of [`random_seed`]. Only the first call has an effect.
pub fn set_random_source(source: fn() -> u64) {
    let _ = RANDOM_SOURCE.set(source);
}

/// The program's arguments, for `IO.args`: the runner sets them once,
/// before the run.
static ARGS: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

/// Sets the arguments [`args`] gives. Only the first call has an effect.
pub fn set_args(args: Vec<String>) {
    let _ = ARGS.set(args);
}

/// The program's arguments, after its name: none unless the runner set them.
pub fn args() -> &'static [String] {
    ARGS.get().map_or(&[], Vec::as_slice)
}

/// A fresh 64-bit number for `IO.randomSeed`. By default it is the output of
/// a hasher keyed by `std`'s `RandomState`, whose keys the standard library
/// takes from the operating system's entropy (`getrandom` on Linux,
/// `arc4random_buf` on macOS): no new dependency.
pub fn random_seed() -> u64 {
    use std::hash::{BuildHasher, Hasher};
    match RANDOM_SOURCE.get() {
        Some(source) => source(),
        None => std::collections::hash_map::RandomState::new()
            .build_hasher()
            .finish(),
    }
}
