//! A statement whose body isn't a type is refused about as fast under many
//! binders as under few: the error from the innermost codomain isn't
//! elaborated again at each binder it passes out through (SW-4931, where
//! each binder doubled the time: eight conjuncts with a binder each took two
//! minutes).

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

/// Checking a file in `dir` with a theorem over `count` lists, stating that
/// each contains `x`, with the last but one `contains` missing its argument;
/// the time it took. The library comes from a check cache in `dir`, so only
/// the first run checks it.
fn check_chain(dir: &Path, count: usize) -> Duration {
    let lists: Vec<String> = (0..count).map(|n| format!("l{n}")).collect();
    let binders: String = lists.iter().map(|l| format!(" ({l}: List Nat)")).collect();
    let conjuncts: Vec<String> = lists
        .iter()
        .enumerate()
        .map(|(n, l)| {
            if n + 2 == count {
                format!("{l}.contains")
            } else {
                format!("{l}.contains x")
            }
        })
        .collect();
    let source = format!(
        "import Std (Bool, List, Nat)\n\ntheorem t ∀ (x: Nat){binders}:\n    {} :=\n  sorry\n",
        conjuncts.join(" ∧ ")
    );
    let path = dir.join(format!("chain{count}.sw"));
    std::fs::write(&path, source).expect("write source");
    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("check")
        .arg("--cache-dir")
        .arg(dir.join("cache"))
        .arg(&path)
        .output()
        .expect("run stitchwort");
    let elapsed = start.elapsed();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && stderr.contains("E-NOT-A-TYPE"),
        "{count} lists: expected E-NOT-A-TYPE:\n{stderr}"
    );
    elapsed
}

/// Times are only compared with each other: the fastest of three
/// alternating runs of each size, so a busy machine slows both alike. Before
/// the fix, 8 lists took about 50 times as long as 3.
#[test]
fn a_statement_refused_under_many_binders_costs_little_more_than_under_few() {
    let dir = std::env::temp_dir().join(format!("stitchwort-binder-chain-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let (mut short, mut long) = (Duration::MAX, Duration::MAX);
    for _ in 0..3 {
        short = short.min(check_chain(&dir, 3));
        long = long.min(check_chain(&dir, 8));
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(long < short * 3, "3 lists took {short:?}, 8 took {long:?}");
}
