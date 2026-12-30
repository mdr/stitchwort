//! `stitchwort dev verdicts FILE NAME`: a definition's time, the last-use
//! analysis's verdicts and the machine's copies.

use std::process::{Command, Output};

use crate::temp_folder::TempFolder;

/// `usedLater` changes an array it reads afterwards, in the arm of a
/// `match`, which is lifted; `inPlace` changes one at its last use.
const PROGRAM: &str = "import Std (Array, List, Nat, Option)

def usedLater (a: Array Nat) (o: Option Nat): Nat :=
  let n := match o with
    | None => 0
    | Some x => (a.set 0 x).getOr 0 0
  n + a.getOr 1 0

def inPlace (a: Array Nat): Array Nat := a.set 0 1

def main(): {IO} () :=
  let args := IO.args()
  let a := (List.replicate (args.length + 9) 1).toArray
  IO.print \"${usedLater a (Some args.length)} ${(inPlace (Array.replicate 5 args.length)).size}\"
";

fn verdicts(program: &str, name: &str) -> Output {
    let dir = TempFolder::new("stitchwort-dev-verdicts");
    std::fs::write(dir.join("probe.sw"), program).expect("write the program");
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .current_dir(&*dir)
        .env("STITCHWORT_JOBS", "2")
        .args(["dev", "verdicts", "probe.sw", name])
        .output()
        .expect("run stitchwort")
}

#[test]
fn shows_the_time_the_verdicts_and_the_copies() {
    let out = verdicts(PROGRAM, "Main.usedLater");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    for part in [
        "Main.usedLater.time\n",
        "Main.usedLater.%match1, as it is analysed and run\n",
        "a copy, it is used again",
        ": 1, of 9 elements in all",
    ] {
        assert!(stdout.contains(part), "no {part:?} in:\n{stdout}");
    }
}
