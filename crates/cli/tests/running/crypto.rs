//! `Crypto` (std/Crypto/Crypto.sw) on every runner. Its natives are trusted
//! library code (`stitchwort_rt::crypto`: the `sha2`, `hmac` and `subtle`
//! crates), so each is held to its definition three ways:
//!
//! - `crypto/vectors.sw` prints the standards' own examples, and
//!   `crypto/vectors.out` is what the standards say: every runner,
//!   the reference evaluator and JavaScript included, where the definitions
//!   run as written.
//! - `crypto/agree.sw` works each function out twice, by the native and by
//!   the definition as written, on every length from 0 to 130 bytes and on
//!   random inputs whose seed it prints: the machine, native code
//!   (Cranelift, and clang under `--optimize`) and JavaScript.
//! - `crypto/slow.sw` is what only library code finishes: PBKDF2's
//!   80,000-iteration vector and RFC 7677's SCRAM exchange; and
//!   `crypto/scram.sw` signs in to scripted PostgreSQL servers, honest and
//!   lying; `crypto/forged.sw` is the review's dishonest servers, each
//!   refused.
//!
//! `crypto/entropy.sw` is `Entropy.system` on each runner.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Stdio;

use crate::library::{FRESH, Fresh as _, RunCache, assert_natives_on};

fn program(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/running/crypto")
        .join(name)
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// What `stitchwort run FLAG crypto/NAME` prints, given `input`.
fn printed(flag: &str, name: &str, input: &str) -> String {
    let cache = RunCache::new();
    let mut child = crate::common::cli_plain("run")
        .arg(flag)
        .args(cache.flags())
        .arg(program(name))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run stitchwort");
    child
        .stdin
        .take()
        .expect("piped")
        .write_all(input.as_bytes())
        .expect("write the input");
    let output = child.wait_with_output().expect("run stitchwort");
    assert_natives_on(&output);
    assert!(
        output.status.success(),
        "run {flag} {name}: {}",
        text(&output.stderr)
    );
    text(&output.stdout)
}

const VECTORS: &str = include_str!("crypto/vectors.out");
const SLOW: &str = include_str!("crypto/slow.out");

/// A seed for the random inputs, different each run; the program prints it,
/// so a failure names the seed to run again (`STITCHWORT_CRYPTO_SEED`).
fn seed() -> u64 {
    match std::env::var("STITCHWORT_CRYPTO_SEED") {
        Ok(seed) => seed.parse().expect("a number"),
        Err(_) => std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |since| since.as_nanos() as u64),
    }
}

/// What `crypto/agree.sw` prints when every native agrees.
fn agreed(seed: u64) -> String {
    format!(
        "seed {seed}\nevery length from 0 to 130: 393 agree\nrandom inputs: 60 agree\nno rounds and one: 3 agree\n"
    )
}

fn agrees(flag: &str) {
    let seed = seed();
    assert_eq!(
        printed(flag, "agree.sw", &format!("{seed}\n")),
        agreed(seed)
    );
}

#[test]
fn the_reference_evaluator_gives_the_standards_vectors() {
    assert_eq!(printed("--reference", "vectors.sw", ""), VECTORS);
}

#[test]
fn the_machine_gives_the_standards_vectors() {
    assert_eq!(printed("--machine", "vectors.sw", ""), VECTORS);
}

#[cfg(feature = "native")]
#[test]
fn native_code_gives_the_standards_vectors() {
    assert_eq!(printed("--native", "vectors.sw", ""), VECTORS);
}

/// Under `--js` the definitions run as written.
#[test]
fn javascript_gives_the_standards_vectors() {
    assert_eq!(printed("--js", "vectors.sw", ""), VECTORS);
}

#[test]
fn crypto_natives_agree_with_their_definitions_on_the_machine() {
    agrees("--machine");
}

#[cfg(feature = "native")]
#[test]
fn crypto_natives_agree_with_their_definitions_in_native_code() {
    agrees("--native");
}

#[test]
fn crypto_definitions_agree_with_themselves_in_javascript() {
    agrees("--js");
}

#[test]
fn the_machine_s_library_code_does_the_long_vectors() {
    assert_eq!(printed("--machine", "slow.sw", ""), SLOW);
}

#[cfg(feature = "native")]
#[test]
fn native_code_s_library_code_does_the_long_vectors() {
    assert_eq!(printed("--native", "slow.sw", ""), SLOW);
}

/// The 57 dishonest servers of the review (docs/reviews/SW-8000-scram-review.md)
/// and two that name too few iterations, with seven honest ones at the
/// grammar's edges: what the client says to each is `crypto/forged.out`.
/// Whatever that file comes to say, nothing but the honest seven is signed
/// in to, no script is left by more than
/// the one message an early refusal skips, and the password is in nothing.
#[test]
fn a_dishonest_server_is_refused_every_way_it_was_tried() {
    let out = printed("--machine", "forged.sw", "");
    assert_eq!(out, include_str!("crypto/forged.out"));
    let honest = [
        "honest:",
        "nonce exactly ours (server adds nothing):",
        "empty salt:",
        "count 1, where the settings accept it:",
        "i twice:",
        "leading zeros:",
        "m= after i:",
    ];
    assert_eq!(out.lines().count(), 66);
    for line in out.lines() {
        let signed_in = line.contains(": signed in |");
        assert_eq!(
            signed_in,
            honest.iter().any(|case| line.starts_with(case)),
            "{line}"
        );
        assert!(line.ends_with("| password seen: False"), "{line}");
        assert!(
            line.contains("| left script: 0 |") || line.contains("| left script: 1 |"),
            "{line}"
        );
    }
}

/// `Entropy.system` gives the lengths asked for, or nothing, and the host
/// operation answers a count that isn't one with nothing, on each runner
/// (under `--js` a negative count once threw).
#[test]
fn entropy_gives_what_was_asked_or_nothing_on_the_machine() {
    assert_eq!(
        printed("--machine", "entropy.sw", ""),
        include_str!("crypto/entropy.out")
    );
}

#[test]
fn entropy_gives_what_was_asked_or_nothing_in_javascript() {
    assert_eq!(
        printed("--js", "entropy.sw", ""),
        include_str!("crypto/entropy.out")
    );
}

/// `crypto/scram.sw`'s tests: RFC 7677's exchange and whole sign-ins
/// against scripted servers, which need the library code's speed.
fn signs_in(flags: &[&str]) {
    let output = crate::common::cli_plain("test")
        .args(flags)
        .arg(FRESH)
        .arg(program("scram.sw"))
        .fresh_output();
    let out = text(&output.stdout);
    assert!(output.status.success(), "{out}{}", text(&output.stderr));
    assert!(out.contains("5 test(s): 5 passed, 0 failed"), "{out}");
}

#[test]
fn scram_signs_in_to_scripted_servers_on_the_machine() {
    signs_in(&["--machine"]);
}

#[cfg(feature = "native")]
#[test]
fn scram_signs_in_to_scripted_servers_in_native_code() {
    signs_in(&[]);
}

/// clang's code and a built executable call the same runtime natives as
/// Cranelift's.
#[cfg(feature = "native")]
#[test]
fn crypto_natives_agree_with_their_definitions_in_built_programs() {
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
    let dir = work_dir("crypto-built");
    for name in ["agree.sw", "slow.sw", "vectors.sw"] {
        std::fs::copy(program(name), dir.join(name)).expect("copy the program");
    }
    let seed = seed();
    for how in ["--native", "--optimize"] {
        for (name, input, expected) in [
            ("agree.sw", format!("{seed}\n"), agreed(seed)),
            ("slow.sw", String::new(), SLOW.to_string()),
            ("vectors.sw", String::new(), VECTORS.to_string()),
        ] {
            let out = format!("{name}{how}");
            let built = stitchwort(
                &dir,
                &["build", name, how, "--cache-dir", CACHE, "-o", &out],
                b"",
            );
            assert!(built.status.success(), "{how}: {}", text(&built.stderr));
            assert_natives_on(&built);
            let ran = run_executable(&dir.join(&out), input.as_bytes());
            assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
            assert_eq!(text(&ran.stdout), expected, "{name} built with {how}");
        }
    }
}
