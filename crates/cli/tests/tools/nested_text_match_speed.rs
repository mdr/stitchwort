//! Matches on text nested 150 deep are checked in a few seconds: each leaf
//! ranks the variables in scope for the helper it lifts from the arm
//! (`written_order`) in one pass over the order, not one search per
//! variable (SW-7082, where depth 200 took 8.6 s of CPU and the ranking was
//! half of it).

use std::process::Command;
use std::time::{Duration, Instant};

/// A program whose `run` nests `depth` matches on one text, each in the
/// arm of the one before.
fn nested_text_program(depth: usize) -> String {
    let mut body = "7".to_string();
    for i in 0..depth {
        body = format!("(match t with | \"a{i}\" => {body} | \"b{i}\" => {i} | _ => 0)");
    }
    format!(
        "namespace Probe\n\nexport def run (n: Nat): Nat :=\n  let t := \"a${{n}}\"\n  {body}\n"
    )
}

/// Checking the program takes about 2.5 s with the fix and 4 s without, on
/// an idle machine: the fastest of three runs, so a busy one doesn't fail
/// it.
#[test]
fn nested_text_matches_check_in_a_few_seconds() {
    let dir = std::env::temp_dir().join(format!("stitchwort-nested-text-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("nested.sw");
    std::fs::write(&path, nested_text_program(150)).expect("write source");
    let mut best = Duration::MAX;
    for _ in 0..3 {
        let start = Instant::now();
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("check")
            .arg("--cache-dir")
            .arg(dir.join("cache"))
            .arg(&path)
            .env("STITCHWORT_JOBS", "2")
            .output()
            .expect("run stitchwort");
        best = best.min(start.elapsed());
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(best < Duration::from_millis(3200), "took {best:?}");
}
