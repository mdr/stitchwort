//! Programs whose loops the optimiser copies for a capturing closure
//! (`opt::Simp::specialise`), its captures passed as parameters, run on
//! the machine and natively: the copies compute what the closures did,
//! with the same allocations. The values captured come from a loop, so
//! that they stay open in the copy rather than being put in as constants.

use stitchwort_driver::driver::with_stack;
use stitchwort_rt::host::RunError;
use stitchwort_rt::{array_copies, reset_array_copies, run_main};

use crate::common::{STACK, agrees, lowered, same_trace};

/// Two different captures, used where swapping them changes the result: a
/// copy that took its open values in the wrong order would print other
/// numbers.
#[test]
fn two_captures_used_non_commutatively_keep_their_order() {
    let source = r#"import Std (IO, Nat, List)

def total (a: Nat) (b: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc * a + x - b)

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 6) (a => total (a + 1) a [7, 9, 4, 8])}"
"#;
    assert_eq!(agrees(source), "[93, 210, 361, 504, 573]\n");
    same_trace(source);
}

/// Two arguments specialised at once, each with its own capture: the
/// second's open values come after the first's.
#[test]
fn two_specialised_arguments_each_keep_their_captures() {
    let source = r#"import Std (IO, Nat, List)

def fold2 (f: Nat → Nat) (g: Nat → Nat) (acc: Nat): List Nat → Nat
  | [] => acc
  | [x, ..r] => fold2 f g (g (acc + f x)) r

def total (a: Nat) (b: Nat) (xs: List Nat): Nat := fold2 (x => x * a + 1) (y => y * b - a) 0 xs

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 6) (a => total (a + 1) (a + 2) [7, 9, 4, 8])}"
"#;
    assert_eq!(agrees(source), "[1780, 7477, 22716, 56299, 121276]\n");
    same_trace(source);
}

/// An array captured by the loop's closure, then updated after the loop:
/// passed to the copy as a parameter, it is still unique there, so the
/// update is in place, on both runners.
#[test]
fn an_array_captured_by_a_loop_is_updated_in_place_after_it() {
    let source = r#"import Std (IO, Nat, List, Array)

def sumAt (arr: Array Nat) (is: List Nat): Nat := is.foldLeft 0 (acc i => acc + arr.getOr i 0)

def round (n: Nat): Nat :=
  let arr := Array.tabulate (count := 6) (i => i * n + 1)
  let s := sumAt arr [0, 2, 4, 5]
  let arr := arr.set 0 s
  arr.foldLeft 0 (acc x => acc + x)

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 5) round}"
"#;
    assert_eq!(agrees(source), "[35, 61, 87, 113]\n");
    same_trace(source);
    let copies = with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        reset_array_copies();
        run_main(&program, limits, &mut "".as_bytes(), &mut Vec::new()).expect("runs");
        array_copies()
    });
    assert_eq!(copies.count, 0, "{copies:?}");
}

/// The depth note of a program recursing through a copy of `List.map`
/// names the functions in the source, not the optimiser's copies.
#[test]
fn the_depth_note_names_source_functions_not_copies() {
    let source = r#"import Std (IO, Nat, List)

def deep (k: Nat): Nat → Nat
  | 0 => k
  | Succ n => List.sum ([k, k + 1].map (x => x + deep k n))

def main(): {IO} () :=
  let k := match IO.readLine() with
    | Some line => line.length
    | None => 0
  IO.print (Nat.toText (deep k 100000))
"#;
    let report = with_stack(STACK, move || {
        let (program, mut limits) = lowered(source);
        limits.frames = 3000;
        match run_main(&program, limits, &mut "".as_bytes(), &mut Vec::new()) {
            Err(RunError::Deep(report)) => report,
            other => panic!("{other:?}"),
        }
    });
    assert!(
        report.contains("`Main.deep` (") && report.contains("`Std.List.map[empty]` ("),
        "{report}"
    );
    assert!(
        !report
            .split('[')
            .skip(1)
            .any(|part| part.starts_with(|c: char| c.is_ascii_digit())),
        "{report}"
    );
}
