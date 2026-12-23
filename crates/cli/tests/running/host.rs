//! `IO.host`, the one operation through which the library reaches the host
//! (docs/proposals/host-abilities.md §4): the clock and the environment
//! through `Clock.real` and `Env.real`, a `Host.Wire` there and back, and
//! a name the runner doesn't have, the same on every runner.

use std::path::Path;
use std::process::{Command, Output};

use super::build::{CACHE, have_cc, run_with_input, runtime_library, text, work_dir};

/// The real clock and environment, read through their abilities.
const CLOCK_AND_ENV: &str = r#"import Std (Clock, Env, IO)

def main(): {IO} () := Clock.real (() => Env.real (() =>
  let now := Clock.now ()
  IO.print (if now.toSeconds > 1600000000 then "the clock reads a time after 2020" else "the clock reads ${now.toMicros}")
  IO.print "set: ${Env.getOr "STITCHWORT_HOST_TEST" "nothing"}"
  IO.print "not set: ${Env.getOr "STITCHWORT_HOST_TEST_NOT_SET" "nothing"}"
  IO.print "no such name: ${Env.getOr "A=B" "nothing"}"
  IO.print "not Unicode: ${Env.getOr "STITCHWORT_HOST_TEST_BAD" "nothing"}"))
"#;

const CLOCK_AND_ENV_SAYS: &str = "the clock reads a time after 2020\nset: a värde = 1\nnot set: nothing\nno such name: nothing\nnot Unicode: ab\u{fffd}cd\n";

/// Sends each shape of `Host.Wire` to the host and prints what comes back.
const ECHO: &str = r#"import Std (Host, IO, List)

def samples: List Host.Wire := [
  Host.Wire.Absent,
  Host.Wire.Number 0,
  Host.Wire.Number 42,
  Host.Wire.Number (-1),
  Host.Wire.Number (-9223372036854775809),
  Host.Wire.Number 340282366920938463463374607431768211456,
  Host.Wire.Words "",
  Host.Wire.Words "héllo, wörld ✓",
  Host.Wire.Items [],
  Host.Wire.Items [Host.Wire.Absent, Host.Wire.Number 7, Host.Wire.Words "x", Host.Wire.Items [Host.Wire.Items [], Host.Wire.Number (-7)]]
]

def leaf: (wire: Host.Wire) → Text
  | Host.Wire.Absent => "absent"
  | Host.Wire.Number value => "${value}"
  | Host.Wire.Words text => "'${text}'"
  | Host.Wire.Items _ => "deeper"
  | Host.Wire.Bytes _ => "bytes"

def inner: (wire: Host.Wire) → Text
  | Host.Wire.Items items => "[${(items.map leaf).joinWith " "}]"
  | wire => leaf wire

def middle: (wire: Host.Wire) → Text
  | Host.Wire.Items items => "[${(items.map inner).joinWith " "}]"
  | wire => leaf wire

def render: (wire: Host.Wire) → Text
  | Host.Wire.Items items => "[${(items.map middle).joinWith " "}]"
  | wire => leaf wire

def main(): {IO} () := samples.forEach (sample => IO.print (render (IO.host ("wire.echo", sample))))
"#;

const ECHO_SAYS: &str = "absent\n0\n42\n-1\n-9223372036854775809\n340282366920938463463374607431768211456\n''\n'héllo, wörld ✓'\n[]\n[absent 7 'x' [[] -7]]\n";

/// Sends bytes to the host and compares and prints what comes back, in a
/// program that doesn't import the library's `Bytes`: a `Host.Wire` can
/// hand any program one, so `==` and printing are in the core.
const WIRE_BYTES: &str = r#"import Std (Host, IO)

def sample (): Std.Bytes := {
  toList = [
    { value = 0, small = byComputing },
    { value = 13, small = byComputing },
    { value = 10, small = byComputing },
    { value = 128, small = byComputing },
    { value = 255, small = byComputing }
  ]
}

def back: (wire: Host.Wire) → Text
  | Host.Wire.Bytes bytes => "${bytes == sample ()} ${bytes}"
  | _ => "not bytes"

def main(): {IO} () :=
  IO.print (back (IO.host ("wire.echo", Host.Wire.Bytes (sample ()))))
  IO.print (back (IO.host ("wire.echo", Host.Wire.Bytes { toList = [] })))
  match IO.host ("wire.echo", Host.Wire.Items [Host.Wire.Bytes (sample ()), Host.Wire.Number 1]) with
    | Host.Wire.Items [inner, Host.Wire.Number 1] => IO.print "inside items: ${back inner}"
    | _ => IO.print "inside items: lost"
"#;

const WIRE_BYTES_SAYS: &str = "True Bytes.fromNats [0, 13, 10, 128, 255]\nFalse Bytes.fromNats []\ninside items: True Bytes.fromNats [0, 13, 10, 128, 255]\n";

/// Every byte value, a text's UTF-8 and a buffer of 10,240 bytes, there and
/// back, read with the library's `Bytes`.
const MANY_BYTES: &str = r#"import Std (Bytes, Host, IO, List)

def every: Bytes := Bytes.fromNats (List.range 0 256)

def back (sent: Bytes): {IO} Text := match IO.host ("wire.echo", Host.Wire.Bytes sent) with
  | Host.Wire.Bytes bytes => "${bytes == sent} ${bytes.length} ${(bytes.drop (bytes.length - 3)).toNats}"
  | _ => "not bytes"

def main(): {IO} () :=
  IO.print (back every)
  IO.print (back (Bytes.concat (List.replicate 40 every)))
  IO.print (back (every.slice 7 9))
  match IO.host ("wire.echo", Host.Wire.Bytes "héllo, wörld ✓".utf8) with
    | Host.Wire.Bytes bytes => IO.print "${bytes.toText}"
    | _ => IO.print "not bytes"
"#;

const MANY_BYTES_SAYS: &str = "True 256 [253, 254, 255]\nTrue 10240 [253, 254, 255]\nTrue 2 [7, 8]\nSome \"héllo, wörld ✓\"\n";

/// Asks for a host operation no runner has.
const UNKNOWN: &str = r#"import Std (Host, IO)

def main(): {IO} () :=
  IO.print "before"
  let answer := IO.host ("net.connect", Host.Wire.Words "example.org")
  IO.print "after ${answer.asNat}"
"#;

/// Sends `Items` nested as deep as is allowed, then one deeper.
const DEEP: &str = r#"import Std (Host, IO)

def nest: (depth: Nat) → Host.Wire
  | Zero => Host.Wire.Absent
  | Succ less => Host.Wire.Items [nest less]

def shape: (wire: Host.Wire) → Text
  | Host.Wire.Items _ => "items"
  | _ => "something else"

def main(): {IO} () :=
  IO.print "128 deep comes back as ${shape (IO.host ("wire.echo", nest 128))}"
  IO.print "129 deep comes back as ${shape (IO.host ("wire.echo", nest 129))}"
"#;

/// The clock that only goes forward, across a real wait.
const PAUSE: &str = r#"import Std (Clock, Duration, IO)

def main(): {IO} () := Clock.real (() =>
  let before := Clock.elapsed ()
  Clock.pause (Duration.ofMillis 60)
  let between := Clock.elapsed ()
  Clock.pause (Duration.ofMicros 0)
  let after := Clock.elapsed ()
  let took := between.toMicros - before.toMicros
  IO.print (if took >= 60000 && took < 60000000 then "a pause of 60 ms took that, and under a minute" else "a pause of 60 ms took ${took} µs")
  IO.print (if before.toMicros <= between.toMicros && between.toMicros <= after.toMicros then "never back" else "the clock went back")
  IO.print (if before.toMicros < 1000000 then "the first reading is where it counts from" else "the first reading was ${before.toMicros} µs"))
"#;
const PAUSE_SAYS: &str = "a pause of 60 ms took that, and under a minute\nnever back\nthe first reading is where it counts from\n";

/// Sets the variables [`CLOCK_AND_ENV`] reads: one with text, and one whose
/// value isn't Unicode (a lone 0xFF between letters).
fn with_variables(command: &mut Command) {
    use std::os::unix::ffi::OsStrExt;
    command.env("STITCHWORT_HOST_TEST", "a värde = 1").env(
        "STITCHWORT_HOST_TEST_BAD",
        std::ffi::OsStr::from_bytes(b"ab\xffcd"),
    );
}

/// `stitchwort ARGS` in `dir`, linking with the test build's library.
fn stitchwort(dir: &Path, args: &[&str]) -> Command {
    let (subcommand, flags) = args.split_first().expect("a subcommand");
    let mut command = crate::common::cli_with(subcommand, flags);
    command
        .current_dir(dir)
        .env("STITCHWORT_RUNTIME", runtime_library());
    command
}

/// `stitchwort run FLAGS NAME` in `dir`, with the variables set.
fn run(dir: &Path, flags: &[&str], name: &str) -> Output {
    let mut args = vec!["run"];
    args.extend_from_slice(flags);
    args.extend_from_slice(&["--cache-dir", CACHE, name]);
    let mut command = stitchwort(dir, &args);
    with_variables(&mut command);
    run_with_input(command, b"")
}

/// Builds `name` in `dir` with `flags` and runs the executable, with the
/// variables set.
fn build_and_run(dir: &Path, flags: &[&str], name: &str) -> Output {
    let mut args = vec!["build", name];
    args.extend_from_slice(flags);
    args.extend_from_slice(&["--cache-dir", CACHE, "-o", "program"]);
    let built = run_with_input(stitchwort(dir, &args), b"");
    assert!(
        built.status.success(),
        "build {flags:?}: {}",
        text(&built.stderr)
    );
    let mut command = Command::new(dir.join("program"));
    command.current_dir(dir);
    with_variables(&mut command);
    run_with_input(command, b"")
}

/// What each of the programs does, given a way to run one.
fn check(how: &str, run: impl Fn(&str) -> Output) {
    let ran = run("host.sw");
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), CLOCK_AND_ENV_SAYS, "{how}");
    let ran = run("echo.sw");
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), ECHO_SAYS, "{how}");
    for (name, says) in [
        ("wire-bytes.sw", WIRE_BYTES_SAYS),
        ("many-bytes.sw", MANY_BYTES_SAYS),
        ("pause.sw", PAUSE_SAYS),
    ] {
        let ran = run(name);
        assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
        assert_eq!(text(&ran.stdout), says, "{how}: {name}");
    }
    // What was printed first still appears; the variable's value, which the
    // run has, is in neither stream.
    let ran = run("unknown.sw");
    assert_eq!(text(&ran.stdout), "before\n", "{how}");
    let said = text(&ran.stderr);
    assert!(
        said.contains("this runner can't perform `net.connect`"),
        "{how}: {said}"
    );
    assert!(!said.contains("värde"), "{how}: {said}");
    assert!(!ran.status.success(), "{how}");
    // Nesting as deep as is allowed crosses; one deeper is refused in the
    // same words everywhere.
    let ran = run("deep.sw");
    assert_eq!(text(&ran.stdout), "128 deep comes back as items\n", "{how}");
    let said = text(&ran.stderr);
    assert!(
        said.contains("a host operation's argument nests more than 128 deep"),
        "{how}: {said}"
    );
    assert!(!ran.status.success(), "{how}");
}

fn sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    for (file, source) in [
        ("host.sw", CLOCK_AND_ENV),
        ("echo.sw", ECHO),
        ("wire-bytes.sw", WIRE_BYTES),
        ("many-bytes.sw", MANY_BYTES),
        ("pause.sw", PAUSE),
        ("unknown.sw", UNKNOWN),
        ("deep.sw", DEEP),
    ] {
        std::fs::write(dir.join(file), source).expect("write the source");
    }
    dir
}

#[test]
fn host_operations_on_the_machine() {
    let dir = sources("host-machine");
    check("run", |name| run(&dir, &[], name));
}

#[test]
fn host_operations_on_the_reference_runner() {
    let dir = sources("host-reference");
    check("run --reference", |name| run(&dir, &["--reference"], name));
}

#[test]
fn host_operations_under_node() {
    let dir = sources("host-js");
    check("run --js", |name| run(&dir, &["--js"], name));
}

#[test]
fn host_operations_in_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = sources("host-build");
    check("build", |name| build_and_run(&dir, &[], name));
}

#[cfg(feature = "native")]
#[test]
fn host_operations_in_native_code() {
    if !have_cc() {
        return;
    }
    let dir = sources("host-native");
    check("run --native", |name| run(&dir, &["--native"], name));
    check("build --native", |name| {
        build_and_run(&dir, &["--native"], name)
    });
}

#[cfg(feature = "native")]
#[test]
fn host_operations_in_optimized_native_code() {
    if !super::optimize::have_clang() {
        return;
    }
    let dir = sources("host-optimize");
    check("build --optimize", |name| {
        build_and_run(&dir, &["--optimize"], name)
    });
}
