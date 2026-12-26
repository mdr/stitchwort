//! The host operations `IO.host` reaches, by name: the one place a host
//! operation is written (docs/proposals/host-abilities.md §4.1).
//!
//! A runner turns its own value for a `Host.Wire` into a [`Wire`], calls
//! [`perform`], and turns the answer back. The reference runner, the
//! machine (so built executables and the playground too) share each
//! operation's Rust body; the JavaScript runner uses the JavaScript beside
//! it.
//!
//! This code is trusted and its callers are any program, so a body never
//! panics: an argument of the wrong shape gets [`Wire::Absent`], which the
//! library's wrappers read as their failure or default. Nothing here may
//! claim to be pure, and a body's answer is plain data that the wrapper
//! checks, so no operation can make a proof wrong.

use num_bigint::BigInt;

use super::trace;

/// Plain data, as `Host.Wire` in the library's core: what crosses to a host
/// operation and back. Owned, with nothing of a runner's in it, so that a
/// call can later be a request answered from elsewhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Wire {
    Absent,
    Number(BigInt),
    Words(String),
    Items(Vec<Wire>),
    /// What a file or a connection holds, as it is.
    Bytes(Vec<u8>),
}

/// How deeply `Items` may nest in an argument. Reading and building a
/// [`Wire`] recurse on nesting, and no operation needs more than a few
/// levels, so every runner refuses a deeper one with the same message
/// ([`crate::host::RunError::WireTooDeep`]).
pub const MAX_DEPTH: usize = 128;

/// What host operations keep between calls, one per running program, and
/// dropped when it ends, however it ends.
#[derive(Debug, Default)]
pub struct HostState {
    /// The listeners and connections the program has open, which dropping
    /// this closes.
    #[cfg(unix)]
    net: super::net::Net,
    /// Where `clock.elapsed` counts from, and how far it has got.
    elapsed: Elapsed,
}

/// The clock that only goes forward: microseconds since the program first
/// read it.
#[derive(Debug, Default)]
struct Elapsed {
    #[cfg(not(target_arch = "wasm32"))]
    start: Option<std::time::Instant>,
    /// In the browser, where the standard library has no such clock: the
    /// time of day at the first reading, and the furthest reading so far,
    /// below which a clock that was set back can't take it.
    #[cfg(target_arch = "wasm32")]
    start: Option<u64>,
    #[cfg(target_arch = "wasm32")]
    furthest: u64,
}

impl Elapsed {
    #[cfg(not(target_arch = "wasm32"))]
    fn micros(&mut self) -> u64 {
        let start = self.start.get_or_insert_with(std::time::Instant::now);
        u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX)
    }

    #[cfg(target_arch = "wasm32")]
    fn micros(&mut self) -> u64 {
        let now = unix_micros();
        let start = *self.start.get_or_insert(now);
        self.furthest = self.furthest.max(now.saturating_sub(start));
        self.furthest
    }
}

/// The longest `clock.pause` waits, in microseconds: a day, as the
/// network's waits.
#[cfg(not(target_arch = "wasm32"))]
const MAX_PAUSE_MICROS: u64 = 24 * 60 * 60 * 1_000_000;

/// `clock.pause`: waits `Number micros` microseconds, at most a day, or
/// until the program is asked to stop if that comes first, and answers
/// `Absent`. Anything but a number that is zero or more waits for nothing.
#[cfg(not(target_arch = "wasm32"))]
fn pause(state: &mut HostState, argument: Wire) -> Wire {
    let Wire::Number(micros) = argument else {
        return Wire::Absent;
    };
    if micros.sign() != num_bigint::Sign::Minus {
        let micros = u64::try_from(&micros).map_or(MAX_PAUSE_MICROS, |m| m.min(MAX_PAUSE_MICROS));
        let length = std::time::Duration::from_micros(micros);
        #[cfg(unix)]
        state.net.pause(length);
        #[cfg(not(unix))]
        {
            let _ = state;
            std::thread::sleep(length);
        }
    }
    Wire::Absent
}

/// The most bytes one `entropy.bytes` gives.
pub const MOST_ENTROPY: usize = 1024;

/// `entropy.bytes`: `count` bytes read from `/dev/urandom`, the kernel's
/// generator, which on Linux and macOS never blocks once the system has
/// started and needs no `unsafe` and no dependency to read.
#[cfg(unix)]
fn entropy(count: Wire) -> Wire {
    use std::io::Read;
    let Wire::Number(count) = count else {
        return Wire::Absent;
    };
    let Some(count) = usize::try_from(count).ok().filter(|n| *n <= MOST_ENTROPY) else {
        return Wire::Absent;
    };
    let mut bytes = vec![0; count];
    match std::fs::File::open("/dev/urandom").and_then(|mut source| source.read_exact(&mut bytes)) {
        Ok(()) => Wire::Bytes(bytes),
        Err(_) => Wire::Absent,
    }
}

/// A host operation.
pub struct Operation {
    /// Dotted, starting with a word that is ours (`clock.`, `env.`), so a
    /// later source of operations can't collide.
    pub name: &'static str,
    /// What it does, for somebody deciding whether to run a program that
    /// can reach it (`stitchwort audit --trust`): a verb phrase with the
    /// program as its subject, no capital and no full stop.
    pub does: &'static str,
    /// Its body, or `None` where this build can't perform it (sockets
    /// anywhere but Unix, a wait in a browser). The row is there all the
    /// same, so that every build can name the operation and say what it
    /// does.
    pub native: Option<fn(&mut HostState, Wire) -> Wire>,
    /// For the JavaScript runner: a function from the argument to the
    /// answer, with `null` for `Absent`, a `bigint`, a string, an array of
    /// these, or a `Uint8Array` for `Bytes`. `None` if that runner can't
    /// perform it.
    pub js: Option<&'static str>,
    /// Whether it may wait for something outside the program (a caller, a
    /// peer's bytes), as a read of the input does: a runner writes out the
    /// program's output before performing one, so that what was printed
    /// before the wait is seen during it. These are the operations that
    /// become requests answered later once a program does several things
    /// at a time, and that must never be performed in place.
    pub waits: bool,
}

/// A body where there are sockets, and none elsewhere.
#[cfg(unix)]
macro_rules! on_unix {
    ($body:expr) => {
        Some($body)
    };
}
#[cfg(not(unix))]
macro_rules! on_unix {
    ($body:expr) => {
        None
    };
}

/// A body everywhere but in a browser.
#[cfg(not(target_arch = "wasm32"))]
macro_rules! not_in_a_browser {
    ($body:expr) => {
        Some($body)
    };
}
#[cfg(target_arch = "wasm32")]
macro_rules! not_in_a_browser {
    ($body:expr) => {
        None
    };
}

/// Every host operation. A new one is a row here and a wrapper in the
/// library; the `host_table` test checks each name the library uses is one.
pub const TABLE: &[Operation] = &[
    // Microseconds since the start of 1970, as finely as the host tells it.
    Operation {
        name: "clock.now",
        does: "reads the date and time",
        native: Some(|_, _| Wire::Number(unix_micros().into())),
        js: Some("() => BigInt(Date.now()) * 1000n"),
        waits: false,
    },
    // Microseconds since the program first asked, on a clock that is never
    // set and never goes back: for time limits, where `clock.now` is for
    // saying when.
    Operation {
        name: "clock.elapsed",
        does: "reads how long the program has been running",
        native: Some(|state, _| Wire::Number(state.elapsed.micros().into())),
        // The first reading is kept, so that this one counts from it too.
        js: Some(
            "(() => { let start; return () => { const now = process.hrtime.bigint(); start ??= now; return (now - start) / 1000n; }; })()",
        ),
        waits: false,
    },
    // Not in the playground, which can't wait.
    Operation {
        name: "clock.pause",
        does: "waits for a length of time",
        native: not_in_a_browser!(pause),
        js: Some(
            "(micros) => { if (typeof micros === \"bigint\" && micros > 0n) { const most = 86400000n; const millis = micros / 1000n + (micros % 1000n === 0n ? 0n : 1n); Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, Number(millis > most ? most : millis)); } return null; }",
        ),
        waits: true,
    },
    // The value is never put in a message. Each part of one that isn't
    // Unicode reads as U+FFFD, which is what Node has already done to
    // `process.env`: the one rule every runner can keep.
    Operation {
        name: "env.get",
        does: "reads an environment variable",
        native: Some(|_, name| match name {
            Wire::Words(name) => variable(&name).map_or(Wire::Absent, Wire::Words),
            _ => Wire::Absent,
        }),
        js: Some(
            "(name) => (typeof name === \"string\" && typeof process.env[name] === \"string\" ? process.env[name] : null)",
        ),
        waits: false,
    },
    // Bytes nobody can guess, from the system's own source, for a nonce or
    // an identifier: `Number count`, at most [`MOST_ENTROPY`], answers
    // `Bytes` of that length. `Absent` for any other argument, and where
    // the source can't be read, so that a wrapper never takes fewer bytes,
    // or guessable ones, for random.
    Operation {
        name: "entropy.bytes",
        does: "reads random bytes from the system",
        native: on_unix!(|_, count| entropy(count)),
        js: Some(
            "(count) => (typeof count === \"bigint\" && count >= 0n && count <= 1024n && globalThis.crypto ? globalThis.crypto.getRandomValues(new Uint8Array(Number(count))) : null)",
        ),
        waits: false,
    },
    // The disk, for `Files.onDisk`: the answers' shapes are in
    // [`crate::files`], and Node's bodies are in [`crate::files::JS`],
    // which the JavaScript runner puts before its table.
    // They don't count as waiting: a regular file answers at once, and a
    // read refuses anything else. (A write to a pipe by its path can wait
    // for a reader; nothing depends on what was printed before it.)
    Operation {
        name: "file.read",
        does: "reads a file",
        native: Some(|_, argument| crate::files::read_operation(argument)),
        js: Some("__files.read"),
        waits: false,
    },
    Operation {
        name: "file.write",
        does: "writes a file",
        native: Some(|_, argument| crate::files::write_operation(argument)),
        js: Some("__files.write"),
        waits: false,
    },
    Operation {
        name: "file.list",
        does: "lists what a folder holds",
        native: Some(|_, argument| crate::files::list_operation(argument)),
        js: Some("__files.list"),
        waits: false,
    },
    Operation {
        name: "file.info",
        does: "asks whether a path is a file or a folder, and how big",
        native: Some(|_, argument| crate::files::info_operation(argument)),
        js: Some("__files.info"),
        waits: false,
    },
    // For tests only: the argument as it arrived, so that each runner's
    // reading and building of a `Host.Wire` can be compared. It must do
    // nothing but return its argument.
    Operation {
        name: "wire.echo",
        does: "gives its argument back, for tests of the runners",
        native: Some(|_, wire| wire),
        js: Some("(wire) => wire"),
        waits: false,
    },
    // Listening sockets (`super::net`, docs/proposals/net.md §2), where
    // there are sockets: on Unix, so not in the playground, and not under
    // Node. Elsewhere a program that asks for one stops.
    Operation {
        name: "net.listen",
        does: "starts listening for connections on a port",
        native: on_unix!(|state, argument| state.net.listen(argument)),
        js: None,
        waits: false,
    },
    Operation {
        name: "net.accept",
        does: "waits for the next caller on a port it listens on",
        native: on_unix!(|state, argument| state.net.accept(argument)),
        js: None,
        waits: true,
    },
    Operation {
        name: "net.connect",
        does: "connects to a port of a machine it names, on this network or beyond",
        native: on_unix!(|state, argument| state.net.connect(argument)),
        js: None,
        waits: true,
    },
    Operation {
        name: "net.receive",
        does: "reads what a caller has sent on a connection",
        native: on_unix!(|state, argument| state.net.receive(argument)),
        js: None,
        waits: true,
    },
    Operation {
        name: "net.send",
        does: "sends bytes to a caller on a connection",
        native: on_unix!(|state, argument| state.net.send(argument)),
        js: None,
        waits: true,
    },
    Operation {
        name: "net.sendWatching",
        does: "sends bytes to a caller on a connection, stopping if the caller says something",
        native: on_unix!(|state, argument| state.net.send_watching(argument)),
        js: None,
        waits: true,
    },
    Operation {
        name: "net.finish",
        does: "tells a caller it will send no more",
        native: on_unix!(|state, argument| state.net.finish(argument)),
        js: None,
        waits: false,
    },
    Operation {
        name: "net.close",
        does: "closes a connection",
        native: on_unix!(|state, argument| state.net.close(argument)),
        js: None,
        waits: false,
    },
    Operation {
        name: "net.stopListening",
        does: "stops listening on a port",
        native: on_unix!(|state, argument| state.net.stop_listening(argument)),
        js: None,
        waits: false,
    },
    // A clean stop: the first signal asks the program to stop, and ends it
    // only after this long (docs/proposals/running-a-service.md §3.2).
    Operation {
        name: "stop.heed",
        does: "asks to finish its work when told to stop (SIGTERM, Ctrl-C), not be ended at once",
        native: on_unix!(|state, argument| state.net.heed(argument)),
        js: None,
        waits: false,
    },
    // `Words` is what the program is in the middle of, anything else that
    // it has finished: said on the error stream if the stop's limit ends
    // the program meanwhile.
    Operation {
        name: "stop.doing",
        does: "notes what it is in the middle of, to say so if it is ended while stopping",
        native: on_unix!(|_, argument| {
            super::stop::doing(match argument {
                Wire::Words(what) => Some(what),
                _ => None,
            });
            Wire::Absent
        }),
        js: None,
        waits: false,
    },
    Operation {
        name: "stop.asked",
        does: "asks whether it has been told to stop",
        native: on_unix!(|state, argument| state.net.asked(argument)),
        js: None,
        waits: false,
    },
];

/// `IO`'s operations other than `host`, by name, each with what it does,
/// as [`Operation::does`] says it. `IO` is declared in the library
/// (`core/IO.sw`); a test in the driver checks that this lists each of its
/// operations.
pub const IO_OPERATIONS: &[(&str, &str)] = &[
    ("print", "writes a line to standard output"),
    ("readLine", "reads a line of standard input"),
    ("readAll", "reads all of standard input"),
    (
        "console",
        "asks whether it is run at a terminal, and the terminal's size",
    ),
    ("keysMode", "takes the keyboard key by key, without echo"),
    ("readBytes", "reads bytes of standard input"),
    ("write", "writes to standard output"),
    ("randomSeed", "takes a random number from the system"),
    ("args", "reads its command-line arguments"),
    ("printError", "writes a line to standard error"),
];

/// The operation called `name`, whether or not this build can perform it.
pub fn operation(name: &str) -> Option<&'static Operation> {
    TABLE.iter().find(|op| op.name == name)
}

/// Whether the operation called `name` may wait ([`Operation::waits`]): the
/// runner writes out the program's output before performing it.
pub fn waits(name: &str) -> bool {
    operation(name).is_some_and(|op| op.waits)
}

/// Performs the operation called `name` on `argument`: its answer, or
/// `None` if there is no such operation, or this build can't perform it.
pub fn perform(state: &mut HostState, name: &str, argument: Wire) -> Option<Wire> {
    let op = operation(name)?;
    let body = op.native?;
    if !trace::on() {
        return Some(body(state, argument));
    }
    let asked = trace::asked(op.name, &argument);
    if op.waits {
        trace::started(op.name, &asked);
    }
    let answer = body(state, argument);
    trace::done(op.name, &asked, &trace::answered(op.name, &answer));
    Some(answer)
}

/// Where the time comes from. A native build asks the operating system; the
/// browser, where the standard library has no clock, installs `Date.now`
/// with [`set_clock_source`].
static CLOCK_SOURCE: std::sync::OnceLock<fn() -> u64> = std::sync::OnceLock::new();

/// Replaces the source of `clock.now`: microseconds since the start of
/// 1970. Only the first call has an effect.
pub fn set_clock_source(source: fn() -> u64) {
    let _ = CLOCK_SOURCE.set(source);
}

/// Microseconds since the start of 1970; 0 for a clock set before then.
fn unix_micros() -> u64 {
    match CLOCK_SOURCE.get() {
        Some(source) => source(),
        #[cfg(not(target_arch = "wasm32"))]
        None => std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |since| {
                u64::try_from(since.as_micros()).unwrap_or(u64::MAX)
            }),
        // `SystemTime::now` panics on this target.
        #[cfg(target_arch = "wasm32")]
        None => 0,
    }
}

/// The environment variable `name`, if it is set, with U+FFFD for each
/// part of it that isn't Unicode. A name no
/// variable can have (empty, or with `=` or a NUL) isn't set, and in a
/// browser none is: there is no environment there.
fn variable(name: &str) -> Option<String> {
    if cfg!(target_arch = "wasm32") || name.is_empty() || name.contains(['=', '\0']) {
        return None;
    }
    Some(std::env::var_os(name)?.to_string_lossy().into_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(name: &str, argument: Wire) -> Option<Wire> {
        perform(&mut HostState::default(), name, argument)
    }

    #[test]
    fn names_are_distinct_and_dotted() {
        for (i, op) in TABLE.iter().enumerate() {
            assert!(op.name.contains('.'), "{}", op.name);
            assert!(TABLE[..i].iter().all(|other| other.name != op.name));
        }
    }

    /// `audit` prints each operation's line after "the program": it reads
    /// as the rest of that sentence.
    #[test]
    fn every_operation_says_what_it_does() {
        for op in TABLE {
            let first = op.does.split(' ').next().unwrap_or("");
            assert!(
                first.len() > 2 && first.ends_with('s'),
                "{}: {:?}",
                op.name,
                op.does
            );
            assert!(
                op.does.starts_with(|c: char| c.is_ascii_lowercase()),
                "{}",
                op.name
            );
            assert!(!op.does.ends_with('.'), "{}", op.name);
        }
        for (name, does) in IO_OPERATIONS {
            assert!(!name.contains('.') && does.ends_with(|c: char| c.is_ascii_alphabetic()));
        }
    }

    /// `IO_OPERATIONS` lists the operations the library's `IO` declares,
    /// but for `host`, in its order: one added there without a line here
    /// would be listed by `audit` with no word on what it does.
    #[test]
    fn io_s_operations_each_have_a_line() {
        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std/core/IO.sw");
        let source = std::fs::read_to_string(path).expect("read IO.sw");
        let declared: Vec<&str> = source
            .lines()
            .skip_while(|line| *line != "ability IO where")
            .skip(1)
            .take_while(|line| line.starts_with("  "))
            .filter_map(|line| line.trim().split_once(':').map(|(name, _)| name))
            .filter(|name| *name != "host")
            .collect();
        let listed: Vec<&str> = IO_OPERATIONS.iter().map(|(name, _)| *name).collect();
        assert!(declared.len() >= 10, "{declared:?}");
        assert_eq!(declared, listed);
    }

    /// Every name the library passes to `IO.host` is an operation here: a
    /// misspelt one would only be found when a program ran it.
    #[test]
    fn the_library_s_host_names_are_in_the_table() {
        fn visit(dir: &std::path::Path, found: &mut Vec<String>) {
            for entry in std::fs::read_dir(dir).expect("read the library") {
                let path = entry.expect("an entry").path();
                if path.is_dir() {
                    visit(&path, found);
                } else if path.extension().is_some_and(|e| e == "sw") {
                    let source = std::fs::read_to_string(&path).expect("read a library file");
                    for (at, _) in source.match_indices("IO.host (\"") {
                        let rest = &source[at + "IO.host (\"".len()..];
                        found.push(rest[..rest.find('"').expect("a closing quote")].to_string());
                    }
                }
            }
        }
        let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
        let mut found = Vec::new();
        visit(&std, &mut found);
        assert!(found.len() >= 2, "{found:?}");
        for name in found {
            assert!(operation(&name).is_some(), "`{name}` is not in the table");
        }
    }

    #[test]
    fn only_the_operations_that_wait_are_marked() {
        let waiting: Vec<&str> = TABLE
            .iter()
            .filter(|op| op.waits)
            .map(|op| op.name)
            .collect();
        let expected: &[&str] = if cfg!(unix) {
            &[
                "clock.pause",
                "net.accept",
                "net.connect",
                "net.receive",
                "net.send",
                "net.sendWatching",
            ]
        } else {
            &["clock.pause"]
        };
        assert_eq!(waiting, expected);
        assert!(!waits("net.close"));
        assert!(!waits("net.nothing"));
    }

    #[test]
    fn the_elapsed_clock_starts_at_nothing_and_never_goes_back() {
        let mut state = HostState::default();
        let mut read = || match perform(&mut state, "clock.elapsed", Wire::Absent) {
            Some(Wire::Number(micros)) => micros,
            other => panic!("not a number: {other:?}"),
        };
        let first = read();
        assert!(first < BigInt::from(1_000_000), "{first}");
        let mut last = first;
        for _ in 0..1000 {
            let next = read();
            assert!(next >= last);
            last = next;
        }
    }

    #[test]
    fn a_pause_waits_about_that_long_and_a_malformed_one_not_at_all() {
        let mut state = HostState::default();
        let started = std::time::Instant::now();
        let answer = perform(&mut state, "clock.pause", Wire::Number(30_000.into()));
        assert_eq!(answer, Some(Wire::Absent));
        assert!(started.elapsed() >= std::time::Duration::from_millis(30));
        let started = std::time::Instant::now();
        for argument in [
            Wire::Absent,
            Wire::Number((-5_000_000).into()),
            Wire::Words("5000000".into()),
            Wire::Number(0.into()),
        ] {
            assert_eq!(
                perform(&mut state, "clock.pause", argument),
                Some(Wire::Absent)
            );
        }
        assert!(started.elapsed() < std::time::Duration::from_secs(2));
    }

    /// The whole of a connection through `perform`, as a runner calls it,
    /// and the end of the program: dropping its state hangs up.
    #[cfg(unix)]
    #[test]
    fn a_program_s_connections_close_with_its_state() {
        use std::io::{Read, Write};
        let mut state = HostState::default();
        let mut call = |name: &str, argument: Wire| perform(&mut state, name, argument);
        let listening = call(
            "net.listen",
            Wire::Items(vec![Wire::Number(0.into()), Wire::Number(0.into())]),
        );
        let Some(Wire::Items(listening)) = listening else {
            panic!("not listening")
        };
        let [listener, Wire::Number(port)] = listening.as_slice() else {
            panic!("not a handle and a port")
        };
        let port = u16::try_from(port).expect("a port");
        let mut caller = std::net::TcpStream::connect(("127.0.0.1", port)).expect("connect");
        let socket = call("net.accept", listener.clone()).expect("an answer");
        caller.write_all(b"ping").expect("write");
        let limit = || Wire::Number(5000.into());
        assert_eq!(
            call("net.receive", Wire::Items(vec![socket.clone(), limit()])),
            Some(Wire::Bytes(b"ping".to_vec()))
        );
        let pieces = Wire::Items(vec![Wire::Bytes(b"pong".to_vec())]);
        assert_eq!(
            call("net.send", Wire::Items(vec![socket, pieces, limit()])),
            Some(Wire::Number(0.into()))
        );
        drop(state);
        let mut rest = String::new();
        caller.read_to_string(&mut rest).expect("read to the end");
        assert_eq!(rest, "pong");
    }

    /// The rows don't depend on the build; only whether each has a body
    /// does, and on Unix each has.
    #[cfg(unix)]
    #[test]
    fn every_row_has_a_body_where_there_are_sockets() {
        for op in TABLE {
            assert!(op.native.is_some(), "{}", op.name);
        }
    }

    #[test]
    fn an_unknown_name_is_no_operation() {
        assert_eq!(call("net.nothing", Wire::Absent), None);
        assert_eq!(call("", Wire::Absent), None);
    }

    #[test]
    fn the_clock_reads_a_time_after_2020() {
        let Some(Wire::Number(now)) = call("clock.now", Wire::Items(vec![Wire::Absent])) else {
            panic!("not a number")
        };
        assert!(now > BigInt::from(1_577_836_800_000_000u64));
    }

    /// As many bytes as asked, different each time; and nothing, never
    /// fewer bytes, for a count over the limit or an argument of another
    /// shape.
    #[cfg(unix)]
    #[test]
    fn entropy_gives_the_bytes_asked_for_or_nothing() {
        let bytes = |count: usize| call("entropy.bytes", Wire::Number(count.into()));
        let Some(Wire::Bytes(first)) = bytes(32) else {
            panic!("not bytes")
        };
        let Some(Wire::Bytes(second)) = bytes(32) else {
            panic!("not bytes")
        };
        assert_eq!((first.len(), second.len()), (32, 32));
        assert_ne!(first, second);
        assert_eq!(bytes(0), Some(Wire::Bytes(Vec::new())));
        assert_eq!(bytes(MOST_ENTROPY + 1), Some(Wire::Absent));
        assert_eq!(
            call("entropy.bytes", Wire::Number((-1).into())),
            Some(Wire::Absent)
        );
        assert_eq!(call("entropy.bytes", Wire::Absent), Some(Wire::Absent));
    }

    /// Malformed arguments get `Absent`, never a panic.
    #[test]
    fn env_get_of_anything_but_a_usable_name_is_absent() {
        for argument in [
            Wire::Absent,
            Wire::Number(3.into()),
            Wire::Items(vec![Wire::Words("PATH".into())]),
            Wire::Words(String::new()),
            Wire::Words("A=B".into()),
            Wire::Words("A\0B".into()),
            Wire::Words("NO_SUCH_VARIABLE_7670".into()),
        ] {
            assert_eq!(
                call("env.get", argument.clone()),
                Some(Wire::Absent),
                "{argument:?}"
            );
        }
    }

    #[test]
    fn the_depth_limit_is_what_the_library_s_doc_says() {
        let io =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std/core/IO.sw");
        let doc = std::fs::read_to_string(io).expect("read IO.sw");
        assert!(
            doc.contains(&format!("may nest {MAX_DEPTH}\n--| deep"))
                || doc.contains(&format!("may nest {MAX_DEPTH} deep"))
        );
    }

    #[test]
    fn env_get_reads_a_variable_that_is_set() {
        // Cargo sets this one for every test.
        let expected = std::env::var("CARGO_PKG_NAME").expect("set by cargo");
        assert_eq!(
            call("env.get", Wire::Words("CARGO_PKG_NAME".into())),
            Some(Wire::Words(expected))
        );
    }
}
