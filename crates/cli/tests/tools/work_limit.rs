//! `STITCHWORT_WORK_LIMIT`: the per-declaration evaluation-step limit, lowered
//! for tests and debugging (crates/core/src/budget.rs).

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// A file whose theorem computes for real: `countBig` takes 1.6 million
/// evaluation steps.
fn source() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("work-limit");
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    let path = dir.join("work-limit.sw");
    std::fs::write(
        &path,
        "import Std (Eq, Nat)\n\n\
         def count: Nat -> Nat\n  \
         | Zero => Zero\n  \
         | Succ n => Succ (count n)\n\n\
         theorem countBig: count 100000 = 100000 := byComputing\n",
    )
    .expect("write source");
    path
}

/// Checks `path` with `STITCHWORT_WORK_LIMIT` set to `limit`, or removed.
fn check(path: &Path, limit: Option<&str>) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
    command.args(["check", "--no-cache"]).arg(path);
    match limit {
        Some(limit) => command.env("STITCHWORT_WORK_LIMIT", limit),
        None => command.env_remove("STITCHWORT_WORK_LIMIT"),
    };
    command
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
}

#[test]
fn a_low_work_limit_reproduces_e_resource() {
    let path = source();

    for limit in [None, Some("not-a-number"), Some("0")] {
        let out = check(&path, limit);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "the file checks fine with the variable {limit:?}:\n{stderr}"
        );
        assert!(!stderr.contains("E-RESOURCE"), "{stderr}");
    }

    let out = check(&path, Some("100000"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "100,000 steps are not enough for the theorem:\n{stderr}"
    );
    assert!(
        stderr.contains("E-RESOURCE"),
        "the failure is E-RESOURCE:\n{stderr}"
    );
    assert!(
        stderr.contains("countBig"),
        "E-RESOURCE names the computing declaration:\n{stderr}"
    );
}

/// A wrong theorem whose call is checked in two ways, each of which counts to
/// 100,000 (1.6 million steps or more), and another wrong theorem.
const TWO_WAYS: &str = "import Std (Eq, Nat)\n\n\
    def count: Nat → Nat\n  | Zero => Zero\n  | Succ n => Succ (count n)\n\n\
    def both [p q: Prop] (first: p) (second: q): p ∧ q := (first, second)\n\n\
    theorem three: 3 = 3 := byComputing\n\n\
    theorem wrong (n: Nat): (count 100000 = 100000) ∧ (n = 2) :=\n  match n with\n    \
    | Zero => both (byComputing: count 100000 = 100000) three\n    \
    | Succ m => both (byComputing: count 100000 = 100000) three\n\n\
    theorem afterwards: 1 = 2 := byComputing\n";

/// Where one way of checking a theorem found what is wrong with it and the
/// next ran out of steps, what is wrong is reported, and that the check isn't
/// finished (SW-8807).
#[test]
fn an_error_found_before_another_way_ran_out_is_reported() {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("two-ways.sw");
    std::fs::write(&path, TWO_WAYS).expect("write source");

    // Enough for the first way, and not for the second.
    let out = check(&path, Some("3000000"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    for said in [
        "[E-TYPE-MISMATCH] Error",
        "one way of checking `wrong` found. Another way ran out of resources: it took more \
         evaluation steps than allowed, so the check isn't finished",
        "it ran out while unfolding `count`",
        // What comes after it is checked, as ever.
        "2 errors: in `wrong` and `afterwards`",
        "check stopped early: ran out of resources: it took more evaluation steps than \
         allowed, while checking `wrong`",
    ] {
        assert!(stderr.contains(said), "no `{said}` in:\n{stderr}");
    }
    assert!(!stderr.contains("[E-RESOURCE]"), "{stderr}");
    assert_eq!(out.status.code(), Some(3), "{stderr}");

    // Not enough for the first: no error of the program is known.
    let out = check(&path, Some("1000000"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("[E-RESOURCE] Error"), "{stderr}");
    assert!(!stderr.contains("E-TYPE-MISMATCH"), "{stderr}");
    assert!(!stderr.contains("Another way"), "{stderr}");
}
