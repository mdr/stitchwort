//! `Bytes` (std/Bytes/Bytes.sw) on every runner. Its natives are trusted
//! code, so `bytes/agree.sw` works each operation out twice, on a `Bytes`
//! and on the plain list of numbers by the definition, and compares: empty,
//! whole, out-of-range and overlapping pieces, pieces of pieces, bytes above
//! 127, and UTF-8 at every boundary. The reference evaluator, which has no
//! natives, says what is printed; the machine, native code (Cranelift, and
//! clang under `--optimize`) and JavaScript must print the same.

use std::path::{Path, PathBuf};
use std::process::Stdio;

use crate::library::{FRESH, Fresh as _, assert_natives_on};

/// What the program prints when every native agrees with its definition.
const EXPECTED: &str = include_str!("bytes/agree.out");

fn program() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/running/bytes/agree.sw")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// What `stitchwort run FLAG bytes/agree.sw` prints.
fn printed(flag: Option<&str>) -> String {
    let mut command = crate::common::cli_plain("run");
    command.args(flag).arg(FRESH).arg(program());
    let output = command.fresh_output();
    assert!(
        output.status.success(),
        "run {flag:?}: {}",
        text(&output.stderr)
    );
    text(&output.stdout)
}

#[test]
fn the_reference_evaluator_says_what_bytes_operations_give() {
    assert_eq!(printed(Some("--reference")), EXPECTED);
}

#[test]
fn bytes_natives_agree_with_their_definitions_on_the_machine() {
    assert_eq!(printed(Some("--machine")), EXPECTED);
}

#[cfg(feature = "native")]
#[test]
fn bytes_natives_agree_with_their_definitions_in_native_code() {
    assert_eq!(printed(Some("--native")), EXPECTED);
}

/// Under `--js` a `Bytes` is its list and the definitions run as written.
#[test]
fn bytes_definitions_run_in_javascript() {
    assert_eq!(printed(Some("--js")), EXPECTED);
}

/// clang's code calls the same runtime natives as Cranelift's.
#[cfg(feature = "native")]
#[test]
fn bytes_natives_agree_with_their_definitions_under_optimize() {
    use super::build::{CACHE, have_cc, run_executable, stitchwort, work_dir};
    let clang = std::process::Command::new("clang")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success());
    if !clang || !have_cc() {
        eprintln!("skipped: no clang");
        return;
    }
    let dir = work_dir("bytes-optimize");
    std::fs::copy(program(), dir.join("agree.sw")).expect("copy the program");
    for how in ["--native", "--optimize"] {
        let out = format!("agree{how}");
        let built = stitchwort(
            &dir,
            &["build", "agree.sw", how, "--cache-dir", CACHE, "-o", &out],
            b"",
        );
        assert!(built.status.success(), "{how}: {}", text(&built.stderr));
        assert_natives_on(&built);
        let ran = run_executable(&dir.join(&out), b"");
        assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
        assert_eq!(text(&ran.stdout), EXPECTED, "built with {how}");
    }
}

/// `bytes/hole.sw` makes a `Bytes` of a `Byte` whose bound is an open goal,
/// and false: 300. A buffer can't hold it, so the runners with buffers stop
/// as they do wherever only a false goal's proof leads (`E-UNREACHABLE`),
/// with no internal error; the reference evaluator and JavaScript, where a
/// `Bytes` is its list, go on with the number.
fn hole(flag: &str) -> std::process::Output {
    let program = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/running/bytes/hole.sw");
    let mut command = crate::common::cli_plain("run");
    command.arg(flag).arg(FRESH).arg(program);
    command.fresh_output()
}

fn stops_at_the_open_goal(flag: &str) {
    let output = hole(flag);
    let (out, err) = (text(&output.stdout), text(&output.stderr));
    assert!(!output.status.success(), "{flag}: {out}{err}");
    assert!(err.contains("E-UNREACHABLE"), "{flag}: {err}");
    assert!(err.contains("open goal"), "{flag}: {err}");
    assert!(
        !err.contains("internal error") && !err.contains("panicked"),
        "{flag}: {err}"
    );
    assert_eq!(out, "", "{flag}");
}

#[test]
fn a_byte_with_an_unproved_bound_stops_the_machine_cleanly() {
    stops_at_the_open_goal("--machine");
}

#[cfg(feature = "native")]
#[test]
fn a_byte_with_an_unproved_bound_stops_native_code_cleanly() {
    stops_at_the_open_goal("--native");
}

#[test]
fn a_byte_with_an_unproved_bound_is_its_number_to_the_reference_evaluator() {
    let output = hole("--reference");
    assert_eq!(
        text(&output.stdout),
        "2 [300, 300]\n",
        "{}",
        text(&output.stderr)
    );
}

/// `bytes/too-long.sw` joins more bytes than a `Bytes` can hold, from pieces
/// that share a megabyte: the run ends out of resources before any buffer
/// is made, not with a panic after asking for four gigabytes.
fn too_long_is_out_of_resources(flag: &str) {
    let program = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/running/bytes/too-long.sw");
    let mut command = crate::common::cli_plain("run");
    command.arg(flag).arg(FRESH).arg(program);
    let output = command.fresh_output();
    let (out, err) = (text(&output.stdout), text(&output.stderr));
    assert_eq!(out, "1048576\n", "{flag}: {err}");
    assert!(
        err.starts_with(
            "[E-RESOURCE] Error: ran out of resources: it needed a `Bytes` of 4,613,734,400 \
             bytes, more than a `Bytes` can hold"
        ),
        "{flag}: {err}"
    );
    assert!(
        !err.contains("internal error") && !err.contains("panicked"),
        "{flag}: {err}"
    );
}

#[test]
fn bytes_too_long_to_hold_end_the_machine_s_run_out_of_resources() {
    too_long_is_out_of_resources("--machine");
}

#[cfg(feature = "native")]
#[test]
fn bytes_too_long_to_hold_end_native_code_s_run_out_of_resources() {
    too_long_is_out_of_resources("--native");
}
