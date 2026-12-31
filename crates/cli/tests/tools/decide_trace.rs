//! `STITCHWORT_TRACE_DECIDE`: what the search for a decision tried
//! (crates/elab/src/trace.rs).

use std::process::Command;

use crate::library::{FRESH, Fresh as _};
use crate::temp_folder::TempFolder;

const PROGRAM: &str = "\
import Std (List, Nat, byDecision)

theorem small: 3 + 4 = 7 ∧ ¬(5 ≤ 2) := byDecision

theorem square (n: Nat): n * n = 7 := byDecision

def among (n: Nat) (ns: List Nat): Nat := if n ∈ ns then 1 else 0
";

/// The trace has each proposition, the ways tried for it, what each took, and
/// what the decision found computes to; a name traces that declaration alone;
/// and without the variable nothing is printed (SW-9251).
#[test]
fn the_ways_tried_for_a_decision_are_told_with_their_steps() {
    let folder = TempFolder::new("stitchwort-decide-trace");
    let file = folder.join("probe.sw");
    std::fs::write(&file, PROGRAM).unwrap();
    let traced = |of: Option<&str>| -> Vec<String> {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command.args(["check", FRESH]).arg(&file);
        if let Some(of) = of {
            command.env("STITCHWORT_TRACE_DECIDE", of);
        }
        let stderr = String::from_utf8(command.fresh_output().stderr).unwrap();
        (stderr.lines().filter(|l| l.starts_with("[decide]")))
            .map(str::to_string)
            .collect()
    };
    assert_eq!(traced(None), [""; 0]);

    let small = traced(Some("small"));
    let has = |lines: &[String], text: &str| lines.iter().any(|l| l.contains(text));
    assert!(
        has(&small, "by `Decidable.not`: found a decision ("),
        "{small:#?}"
    );
    assert!(has(&small, "=> true ("), "{small:#?}");
    assert!(has(&small, " steps, "), "{small:#?}");
    assert!(!has(&small, "n * n = 7"), "{small:#?}");

    let square = traced(Some("square"));
    assert!(has(&square, "`n * n = 7`"), "{square:#?}");
    assert!(has(&square, "=> stuck ("), "{square:#?}");

    let among = traced(Some("among"));
    assert!(
        has(&among, "by `List.decMem`: found a decision ("),
        "{among:#?}"
    );
}
