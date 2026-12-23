//! `Bytes` (std/Bytes/Bytes.sw) on every runner. Its natives are trusted
//! code, so `bytes/agree.sw` works each operation out twice, on a `Bytes`
//! and on the plain list of numbers by the definition, and compares: empty,
//! whole, out-of-range and overlapping pieces, pieces of pieces, bytes above
//! 127, and UTF-8 at every boundary. The reference evaluator, which has no
//! natives, says what is printed; the machine, native code (Cranelift, and
//! clang under `--optimize`) and JavaScript must print the same.

use std::path::{Path, PathBuf};
use std::process::Stdio;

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
    command.args(flag).arg("--no-cache").arg(program());
    let output = command
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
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
        let ran = run_executable(&dir.join(&out), b"");
        assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
        assert_eq!(text(&ran.stdout), EXPECTED, "built with {how}");
    }
}
