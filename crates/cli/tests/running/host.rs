//! `IO.host`, the one operation through which the library reaches the host
//! (docs/proposals/host-abilities.md §4): the clock and the environment
//! through `Clock.real` and `Env.real`, a `Host.Wire` there and back, and
//! a name the runner doesn't have, the same on every runner.

use std::path::Path;
use std::process::{Command, Output};

use super::build::{CACHE, have_cc, run_with_input, stitchwort_with_env, text, work_dir};

/// The real clock and environment, read through their abilities.
const CLOCK_AND_ENV: &str = r#"import Std (Clock, Env, IO)

def main(): {IO} () := Clock.real (() => Env.real (() =>
  let now := Clock.now ()
  IO.print (if now.toSeconds > 1600000000 then "the clock reads a time after 2020" else "the clock reads ${now.toMicros}")
  IO.print "set: ${Env.getOr "STITCHWORT_HOST_TEST" "nothing"}"
  IO.print "not set: ${Env.getOr "STITCHWORT_HOST_TEST_NOT_SET" "nothing"}"
  IO.print "no such name: ${Env.getOr "A=B" "nothing"}"))
"#;

const CLOCK_AND_ENV_SAYS: &str = "the clock reads a time after 2020\nset: a värde = 1\nnot set: nothing\nno such name: nothing\n";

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

/// Asks for a host operation no runner has.
const UNKNOWN: &str = r#"import Std (Host, IO)

def main(): {IO} () :=
  IO.print "before"
  let answer := IO.host ("net.connect", Host.Wire.Words "example.org")
  IO.print "after ${answer.asNat}"
"#;

/// The variable [`CLOCK_AND_ENV`] reads, and no other of its names.
const ENV: &[(&str, &str)] = &[("STITCHWORT_HOST_TEST", "a värde = 1")];

/// `stitchwort run FLAGS NAME` in `dir`, with [`ENV`] set.
fn run(dir: &Path, flags: &[&str], name: &str) -> Output {
    let mut args = vec!["run"];
    args.extend_from_slice(flags);
    args.extend_from_slice(&["--cache-dir", CACHE, name]);
    stitchwort_with_env(dir, &args, b"", ENV)
}

/// Builds `name` in `dir` with `flags` and runs the executable, with
/// [`ENV`] set.
fn build_and_run(dir: &Path, flags: &[&str], name: &str) -> Output {
    let mut args = vec!["build", name];
    args.extend_from_slice(flags);
    args.extend_from_slice(&["--cache-dir", CACHE, "-o", "program"]);
    let built = stitchwort_with_env(dir, &args, b"", &[]);
    assert!(
        built.status.success(),
        "build {flags:?}: {}",
        text(&built.stderr)
    );
    let mut command = Command::new(dir.join("program"));
    command.current_dir(dir).envs(ENV.iter().copied());
    run_with_input(command, b"")
}

/// What each of the three programs does, given a way to run one.
fn check(how: &str, run: impl Fn(&str) -> Output) {
    let ran = run("host.sw");
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), CLOCK_AND_ENV_SAYS, "{how}");
    let ran = run("echo.sw");
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), ECHO_SAYS, "{how}");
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
}

fn sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    for (file, source) in [
        ("host.sw", CLOCK_AND_ENV),
        ("echo.sw", ECHO),
        ("unknown.sw", UNKNOWN),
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
