//! `STITCHWORT_SHADOW_MEMO=1`: every answer the effects pre-pass finds in its
//! memo is worked out again, and a difference panics
//! (crates/elab/src/performs_memo.rs).

use std::path::Path;
use std::process::{Command, Stdio};

const HEADER: &str = "\
import Std (List, Nat, Option)

type Box = { val: Option Nat, items: List Nat }

def mk (n: Nat) (m: Nat := 2): Box := { val = Some n, items = [n, m] }

def Box.next (b: Box): Box := b

";

/// Each block's last line calls a function with a row, `Option.map`, on what
/// is read through a name whose own type isn't known until it is in the
/// context: `mk` has a parameter with a default. So the answer for that line
/// changes once the name is in the context, and the memo gave the old one
/// (SW-8701).
#[test]
fn an_answer_read_through_a_name_of_unknown_type_is_not_reused() {
    let blocks = [
        // Through the value of a `let`.
        "  let start := mk 1\n  let fed := start.next\n  fed.val.map (n => n + 1)\n",
        // Through another name for it.
        "  let start := mk 1\n  let fed := start\n  fed.val.map (n => n + 1)\n",
        // Through a pattern.
        "  let start := mk 1\n  let both := (start, 2)\n  let (fed, _) := both\n\
         \x20 fed.val.map (n => n + 1)\n",
        // Through a number literal's name.
        "  let n := 3\n  let start := mk n\n  let fed := start.next\n\
         \x20 fed.val.map (n => n + 1)\n",
        // Through a bound function, judged at its first use.
        "  let start := mk 1\n  let up := (k: Nat) => start.val.map (n => n + k)\n\
         \x20 let one := up 1\n  up 2\n",
    ];
    let mut program = String::from(HEADER);
    for (i, block) in blocks.iter().enumerate() {
        program += &format!("def f{i}: Option Nat :=\n{block}\n");
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("effects-memo");
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    let path = dir.join("through-names.sw");
    std::fs::write(&path, program).expect("write source");
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-project-cache"])
        .arg(&path)
        .env("STITCHWORT_SHADOW_MEMO", "1")
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}
