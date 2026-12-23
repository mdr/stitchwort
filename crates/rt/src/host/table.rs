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

/// Plain data, as `Host.Wire` in the library's core: what crosses to a host
/// operation and back. Owned, with nothing of a runner's in it, so that a
/// call can later be a request answered from elsewhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Wire {
    Absent,
    Number(BigInt),
    Words(String),
    Items(Vec<Wire>),
}

/// How deeply `Items` may nest in an argument. Reading and building a
/// [`Wire`] recurse on nesting, and no operation needs more than a few
/// levels, so every runner refuses a deeper one with the same message
/// ([`crate::host::RunError::WireTooDeep`]).
pub const MAX_DEPTH: usize = 128;

/// What host operations keep between calls, one per running program. Empty
/// until an operation needs some (open connections, by number).
#[derive(Debug, Default)]
pub struct HostState {}

/// A host operation.
pub struct Operation {
    /// Dotted, starting with a word that is ours (`clock.`, `env.`), so a
    /// later source of operations can't collide.
    pub name: &'static str,
    pub native: fn(&mut HostState, Wire) -> Wire,
    /// For the JavaScript runner: a function from the argument to the
    /// answer, with `null` for `Absent`, a `bigint`, a string, or an array
    /// of these. `None` if that runner can't perform it.
    pub js: Option<&'static str>,
}

/// Every host operation. A new one is a row here and a wrapper in the
/// library; the `host_table` test checks each name the library uses is one.
pub const TABLE: &[Operation] = &[
    // Microseconds since the start of 1970, as finely as the host tells it.
    Operation {
        name: "clock.now",
        native: |_, _| Wire::Number(unix_micros().into()),
        js: Some("() => BigInt(Date.now()) * 1000n"),
    },
    // The value is never put in a message. Each part of one that isn't
    // Unicode reads as U+FFFD, which is what Node has already done to
    // `process.env`: the one rule every runner can keep.
    Operation {
        name: "env.get",
        native: |_, name| match name {
            Wire::Words(name) => variable(&name).map_or(Wire::Absent, Wire::Words),
            _ => Wire::Absent,
        },
        js: Some(
            "(name) => (typeof name === \"string\" && typeof process.env[name] === \"string\" ? process.env[name] : null)",
        ),
    },
    // The disk, for `Files.onDisk`: the answers' shapes are in
    // [`crate::files`]. Node has no bodies for them yet, so `run --js`
    // refuses a program that reads or writes files.
    Operation {
        name: "file.read",
        native: |_, argument| crate::files::read_operation(argument),
        js: None,
    },
    Operation {
        name: "file.write",
        native: |_, argument| crate::files::write_operation(argument),
        js: None,
    },
    Operation {
        name: "file.list",
        native: |_, argument| crate::files::list_operation(argument),
        js: None,
    },
    Operation {
        name: "file.info",
        native: |_, argument| crate::files::info_operation(argument),
        js: None,
    },
    // For tests only: the argument as it arrived, so that each runner's
    // reading and building of a `Host.Wire` can be compared. It must do
    // nothing but return its argument.
    Operation {
        name: "wire.echo",
        native: |_, wire| wire,
        js: Some("(wire) => wire"),
    },
];

/// The operation called `name`, if this runner has it.
pub fn operation(name: &str) -> Option<&'static Operation> {
    TABLE.iter().find(|op| op.name == name)
}

/// Performs the operation called `name` on `argument`: its answer, or
/// `None` if there is no such operation.
pub fn perform(state: &mut HostState, name: &str, argument: Wire) -> Option<Wire> {
    Some((operation(name)?.native)(state, argument))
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
    fn an_unknown_name_is_no_operation() {
        assert_eq!(call("net.connect", Wire::Absent), None);
        assert_eq!(call("", Wire::Absent), None);
    }

    #[test]
    fn the_clock_reads_a_time_after_2020() {
        let Some(Wire::Number(now)) = call("clock.now", Wire::Items(vec![Wire::Absent])) else {
            panic!("not a number")
        };
        assert!(now > BigInt::from(1_577_836_800_000_000u64));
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
            Wire::Words("STITCHWORT_NO_SUCH_VARIABLE_7670".into()),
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
