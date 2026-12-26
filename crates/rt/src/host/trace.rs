//! `STITCHWORT_TRACE_HOST`: a line on standard error for each operation a
//! program has the host perform.
//!
//! A line says what was called, never what was in it. A `Secret` is ordinary
//! text by the time it reaches the host (`Secret.reveal`), and `env.get`'s
//! answer isn't one yet, so nothing here can tell a password from any other
//! text. So every argument and answer is described by its shape and size, but
//! for the few [`asked`] lists (a host, a port, a path and a variable's name)
//! and the kind of a failure, from the lists [`answered`] has.

use std::io::Write;
use std::sync::OnceLock;

use num_bigint::BigInt;

use super::table::Wire;

/// The most characters of a host, a path or a name a line shows.
const LONGEST: usize = 200;

/// Whether the trace is on. The variable is read once.
pub fn on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| stitchwort_core::env_flag::env_flag("STITCHWORT_TRACE_HOST"))
}

/// The line for an operation that may wait, before it does, so that one
/// which never answers is seen. `argument` is already described.
pub fn started(name: &str, argument: &str) {
    line(&format!("[host] {name}({argument}) started\n"));
}

/// The line for an operation that has answered, its argument and answer
/// already described.
pub fn done(name: &str, argument: &str, answer: &str) {
    line(&format!("[host] {name}({argument}) => {answer}\n"));
}

/// A standard error that can't be written to is ignored, as `printError`
/// ignores it.
fn line(line: &str) {
    let _ = std::io::stderr().lock().write_all(line.as_bytes());
}

/// The argument of the operation `name` of the table: what this lists of it
/// as it is, everything else by its size. An operation that isn't here, or
/// an argument of another shape, shows sizes only, so that a new operation
/// shows nothing of its argument until somebody decides it may.
pub fn asked(name: &str, argument: &Wire) -> String {
    match (name, argument) {
        ("env.get", Wire::Words(variable)) => named("variable", variable),
        ("file.read" | "file.list" | "file.info", Wire::Words(path)) => named("path", path),
        ("file.write", Wire::Items(items)) => match items.as_slice() {
            [Wire::Words(path), text] => format!("{}, {}", named("path", path), size(text)),
            _ => size(argument),
        },
        ("net.connect", Wire::Items(items)) => match items.as_slice() {
            [Wire::Words(host), Wire::Number(to), limit] => {
                format!("{}, {}, {}", named("host", host), port(to), size(limit))
            }
            _ => size(argument),
        },
        // Interface 0 or 1 (`super::net`), the host listened on.
        ("net.listen", Wire::Items(items)) => match items.as_slice() {
            [Wire::Number(interface), Wire::Number(on)] => {
                let host = match u8::try_from(interface) {
                    Ok(0) => named("host", "127.0.0.1"),
                    Ok(1) => named("host", "0.0.0.0"),
                    _ => "a number".into(),
                };
                format!("{host}, {}", port(on))
            }
            _ => size(argument),
        },
        (_, argument) => size(argument),
    }
}

/// `FileError`'s kinds by their numbers from 1, as `answer` in
/// `crate::files` writes them: every failure `file.*` answers. The last has
/// the system's message beside it, the others nothing.
const FILE_KINDS: [&str; 6] = [
    "NotFound",
    "NotPermitted",
    "NotAFile",
    "NotAFolder",
    "NotText",
    "OtherError",
];

/// Every code that `super::net` gives its `failure` (its `system_failure`
/// included), so every failure `net.*` answers; a test compares the two.
const NET_KINDS: [&str; 11] = [
    "NoSuchName",
    "NotAllowed",
    "Other",
    "PeerGone",
    "PortInUse",
    "Refused",
    "Stale",
    "Stopping",
    "TimedOut",
    "TooMany",
    "TooSlow",
];

/// The answer of the operation `name` of the table: a failure's kind, if it
/// is one listed here, with the size of its message; everything else by its
/// size. Which answers are failures is decided by the operation: another
/// one's answer of the same shape may be anything, and is only a size.
pub fn answered(name: &str, answer: &Wire) -> String {
    let Wire::Items(items) = answer else {
        return size(answer);
    };
    let (kind, message) = match (name, items.as_slice()) {
        // Nothing here succeeds with a number other than 0 in front.
        (
            "file.read" | "file.write" | "file.list" | "file.info",
            [Wire::Number(kind), rest @ ..],
        ) => {
            let kind = usize::try_from(kind)
                .ok()
                .and_then(|kind| FILE_KINDS.get(kind.checked_sub(1)?));
            match (kind, rest) {
                (Some(&"OtherError"), [Wire::Words(message)]) => (kind, Some(message)),
                (Some(&"OtherError"), _) => (None, None),
                (kind, []) => (kind, None),
                _ => (None, None),
            }
        }
        // None of these succeeds with two texts: they answer handles, a
        // port, 0 or 1, and bytes.
        (
            "net.listen" | "net.accept" | "net.connect" | "net.receive" | "net.send"
            | "net.sendWatching",
            [Wire::Words(code), Wire::Words(message)],
        ) => (NET_KINDS.iter().find(|kind| *kind == code), Some(message)),
        _ => (None, None),
    };
    match (kind, message) {
        (Some(kind), Some(message)) => format!("error {kind}, {}", characters(message)),
        (Some(kind), None) => format!("error {kind}"),
        (None, _) => size(answer),
    }
}

/// `path "a/b.txt"`: escaped, so that it stays on its line, and cut.
fn named(what: &str, text: &str) -> String {
    if text.chars().count() <= LONGEST {
        return format!("{what} {text:?}");
    }
    let start: String = text.chars().take(LONGEST).collect();
    format!("{what} {start:?}… of {}", characters(text))
}

/// A port, or only that it is a number if it is no port.
fn port(number: &BigInt) -> String {
    u16::try_from(number).map_or_else(|_| "a number".into(), |port| format!("port {port}"))
}

/// Plain data by its shape and sizes: the parts of `Items` where there are
/// few and they aren't nested, else how many.
pub fn size(wire: &Wire) -> String {
    let part = |wire: &Wire| match wire {
        Wire::Absent => "nothing".into(),
        Wire::Number(_) => "a number".into(),
        Wire::Words(words) => characters(words),
        Wire::Bytes(bytes) => count(bytes.len(), "byte"),
        Wire::Items(items) => count(items.len(), "item"),
    };
    match wire {
        Wire::Items(items) if items.len() <= 8 => {
            let parts: Vec<String> = items.iter().map(part).collect();
            format!("[{}]", parts.join(", "))
        }
        other => part(other),
    }
}

/// A text, by its size.
pub fn characters(text: &str) -> String {
    count(text.chars().count(), "character")
}

/// `count` of `what`: `1 byte`, `3 characters`.
pub fn count(count: usize, what: &str) -> String {
    let s = if count == 1 { "" } else { "s" };
    format!("{count} {what}{s}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::table::TABLE;

    const SECRET: &str = "hünter2";

    fn words(text: &str) -> Wire {
        Wire::Words(text.into())
    }

    fn number(n: i64) -> Wire {
        Wire::Number(n.into())
    }

    #[test]
    fn what_an_operation_acts_on_is_shown_and_the_rest_by_size() {
        let said = |name, argument| asked(name, &argument);
        assert_eq!(said("env.get", words("HOME")), "variable \"HOME\"");
        assert_eq!(said("file.read", words("a\nb")), "path \"a\\nb\"");
        assert_eq!(
            said("file.write", Wire::Items(vec![words("a"), words(SECRET)])),
            "path \"a\", 7 characters"
        );
        assert_eq!(
            said(
                "net.connect",
                Wire::Items(vec![words("db"), number(5432), number(9)])
            ),
            "host \"db\", port 5432, a number"
        );
        assert_eq!(
            said("net.listen", Wire::Items(vec![number(1), number(80)])),
            "host \"0.0.0.0\", port 80"
        );
        let send = Wire::Items(vec![
            number(1),
            Wire::Items(vec![Wire::Bytes(SECRET.into())]),
            number(9),
        ]);
        assert_eq!(said("net.send", send), "[a number, 1 item, a number]");
        let long = said("file.read", words(&"x".repeat(5000)));
        assert!(long.len() < 250 && long.ends_with("… of 5000 characters"));
    }

    #[test]
    fn a_failure_shows_its_kind_and_never_its_message() {
        for (kind, name) in (1..).zip(&FILE_KINDS[..5]) {
            let answer = Wire::Items(vec![number(kind)]);
            assert_eq!(answered("file.read", &answer), format!("error {name}"));
        }
        let other = Wire::Items(vec![number(6), words(SECRET)]);
        assert_eq!(
            answered("file.info", &other),
            "error OtherError, 7 characters"
        );
        let gone = Wire::Items(vec![words("PeerGone"), words(SECRET)]);
        assert_eq!(answered("net.send", &gone), "error PeerGone, 7 characters");
    }

    #[test]
    fn an_answer_that_is_no_listed_failure_shows_as_a_size() {
        let two = |code: &str| Wire::Items(vec![words(code), words("why")]);
        let sizes = "[7 characters, 3 characters]";
        // A kind on no list, and a listed one with something beside it.
        assert_eq!(answered("net.send", &two(SECRET)), sizes);
        assert_eq!(answered("net.send", &two("Refuse ")), sizes);
        for unknown in [0, 7, -1] {
            let answer = Wire::Items(vec![number(unknown)]);
            assert_eq!(answered("file.read", &answer), "[a number]");
        }
        // A failure's kind with another payload than it has.
        for answer in [vec![number(1), words(SECRET)], vec![number(6), number(1)]] {
            let answer = Wire::Items(answer);
            assert_eq!(answered("file.read", &answer), size(&answer));
        }
        // A success, whatever it holds.
        let read = Wire::Items(vec![number(0), words("Refused")]);
        assert_eq!(answered("file.read", &read), "[a number, 7 characters]");
        // A failure's shape from an operation that has none, or has others.
        for name in ["wire.echo", "env.get", "net.close", "file.read", "new.one"] {
            assert_eq!(answered(name, &two("Refused")), sizes, "{name}");
        }
        for name in ["wire.echo", "net.listen", "new.one"] {
            let answer = Wire::Items(vec![number(1)]);
            assert_eq!(answered(name, &answer), "[a number]", "{name}");
        }
    }

    /// `net.rs`'s only capitalised one-word texts, its tests apart, are the
    /// codes of its failures.
    #[test]
    fn the_network_s_kinds_are_those_its_code_gives() {
        let source = include_str!("net.rs");
        let body = source.split("\nmod tests {").next().expect("a first part");
        let code = body
            .lines()
            .filter(|line| !line.trim_start().starts_with("//"));
        let mut given: Vec<&str> = code
            .flat_map(|line| line.split('"').skip(1).step_by(2))
            .filter(|text| {
                text.starts_with(|c: char| c.is_ascii_uppercase())
                    && text.chars().all(|c| c.is_ascii_alphabetic())
            })
            .collect();
        given.sort_unstable();
        given.dedup();
        assert_eq!(given, NET_KINDS);
    }

    /// Whatever is passed to whichever operation, one not in the table
    /// included, only a text where [`asked`] expects a host, a path or a
    /// name is shown.
    #[test]
    fn an_argument_of_no_listed_shape_shows_no_content() {
        let names = TABLE.iter().map(|op| op.name).chain(["new.operation"]);
        for name in names {
            for argument in [
                Wire::Bytes(SECRET.into()),
                number(271_828),
                Wire::Items(vec![words(SECRET)]),
                Wire::Items(vec![number(271_828), words(SECRET)]),
                Wire::Items(vec![Wire::Items(vec![words(SECRET)]), words(SECRET)]),
                Wire::Items(vec![words(SECRET); 4]),
            ] {
                let said = asked(name, &argument);
                assert!(
                    !said.contains("nter2") && !said.contains("271828"),
                    "{name}: {said}"
                );
            }
            let listed = ["env.get", "file.read", "file.list", "file.info"];
            assert_eq!(
                asked(name, &words(SECRET)).contains(SECRET),
                listed.contains(&name),
                "{name}"
            );
        }
    }
}
