//! Errors that took minutes to get past: a file here fails to check, or
//! checks only on a second try, and either must happen within a step limit
//! far below what it once took. Counted in evaluation steps
//! (`STITCHWORT_WORK_LIMIT`), not seconds.

use std::path::Path;
use std::process::{Command, Stdio};

/// Checks `source` with at most `limit` evaluation steps a declaration:
/// whether it checked, and what it printed. Running out of steps is
/// `E-RESOURCE`.
fn checked_within(name: &str, source: &str, limit: u64) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("slow-failures");
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    let path = dir.join(format!("{name}.sw"));
    std::fs::write(&path, source).expect("write source");
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache"])
        .arg(&path)
        .env("STITCHWORT_WORK_LIMIT", limit.to_string())
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// Two stuck handler trees that differ deep inside were compared again at
/// every level of the calls around them, in their arguments and then in
/// their unfoldings: 166,467,674 steps for the theorem on 24 Dec 2026, and
/// 15,673,452 once a pair that fails only when a part put aside does is
/// remembered (SW-7990). Whether the file checks is another question
/// (docs/proposals/row-tail-order.md): only the cost is asserted.
#[test]
fn two_stuck_handler_trees_are_found_different_within_the_limit() {
    let (_, stderr) = checked_within(
        "stuck-handler-trees",
        include_str!("slow_failures/stuck-handler-trees.sw.txt"),
        STUCK_TREES_LIMIT,
    );
    assert!(
        !stderr.contains("E-RESOURCE"),
        "the comparison ran past {STUCK_TREES_LIMIT} steps:\n{stderr}"
    );
}

const STUCK_TREES_LIMIT: u64 = 40_000_000;

/// An arm whose body fails was checked again in every other case it is
/// the body of, with every retry, though the `match` had failed already
/// and was about to be checked another way: over 300 million steps for
/// `item` on 24 Dec 2026, and 23,411,258 once a failed arm is left alone
/// for the rest of that try (SW-7996). The arms failed at first because
/// the `match` is read by `<-`, whose `Result.map` had its type unknown
/// where `tokens` is in scope: 8,912,838 once the arms are checked with
/// that unknown kept from depending on `tokens`, which no retry follows
/// (SW-8043).
#[test]
fn an_arm_of_many_cases_that_fails_at_first_checks_within_the_limit() {
    let (checked, stderr) = checked_within(
        "arm-of-many-cases",
        include_str!("slow_failures/arm-of-many-cases.sw.txt"),
        MANY_CASES_LIMIT,
    );
    assert!(
        !stderr.contains("E-RESOURCE"),
        "checking ran past {MANY_CASES_LIMIT} steps:\n{stderr}"
    );
    assert!(checked, "the file checks:\n{stderr}");
}

const MANY_CASES_LIMIT: u64 = 15_000_000;

/// Two tries of the `cases` split what was left of an unknown program again
/// and again, until each had made all its cases or taken all its steps, before
/// the one that closes the goal was made: 27,725,064 steps for the theorem on
/// 27 Dec 2026, and 931,449 once that one is made at the second such split
/// (SW-8870).
#[test]
fn an_unknown_program_is_not_split_without_end() {
    let (checked, stderr) = checked_within(
        "unknown-program",
        include_str!("slow_failures/unknown-program.sw.txt"),
        UNKNOWN_PROGRAM_LIMIT,
    );
    assert!(checked, "the file checks in the steps it has:\n{stderr}");
}

const UNKNOWN_PROGRAM_LIMIT: u64 = 20_000_000;

/// Looking inside the calls early takes more steps than the tries it comes
/// before, on each of the theorem's four parts: 2,659,536 steps on 27 Dec
/// 2026, where 2,170,500 were enough without. A declaration that has only
/// those is checked without the looks (SW-8870).
#[test]
fn an_early_look_takes_no_steps_that_a_declaration_needs() {
    let (checked, stderr) = checked_within(
        "early-look-costs-more",
        include_str!("slow_failures/early-look-costs-more.sw.txt"),
        LOOKS_LIMIT,
    );
    assert!(checked, "the file checks in the steps it has:\n{stderr}");
}

const LOOKS_LIMIT: u64 = 2_400_000;

/// Nothing proves `rule ys`, and the rest of the goal takes a few steps, or more
/// than a try has: either way the error names that part, and not only the steps
/// (SW-8888).
#[test]
fn a_part_that_nothing_can_prove_is_named_whether_or_not_the_steps_run_out() {
    for doublings in ["2", "22"] {
        let source = include_str!("slow_failures/open-part-and-steps.sw.txt");
        let (checked, stderr) = checked_within(
            &format!("open-part-and-steps-{doublings}"),
            &source.replace("DOUBLINGS", doublings),
            OPEN_PART_LIMIT,
        );
        assert!(!checked, "{stderr}");
        assert!(
            stderr.contains("nothing proves `rule ys`"),
            "with {doublings} doublings:\n{stderr}"
        );
    }
}

/// The same where a value in scope holds a proof that the two are the same, or
/// that the case can't happen: running out mustn't say that nothing proves it.
#[test]
fn a_part_that_a_value_may_prove_is_not_said_to_have_no_proof() {
    let source = include_str!("slow_failures/part-a-value-proves.sw.txt");
    let (checked, stderr) = checked_within("part-a-value-proves", source, OPEN_PART_LIMIT);
    assert!(!checked, "{stderr}");
    assert!(stderr.contains("4 errors"), "{stderr}");
    assert!(!stderr.contains("nothing proves"), "{stderr}");
}

const OPEN_PART_LIMIT: u64 = 100_000_000;
