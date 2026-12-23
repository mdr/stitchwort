//! Arrays natively (SW-1946, N10 of docs/reviews/code-review-js-native.md):
//! native code is its own path to the array primitives (`prim_owned` moves
//! the operands, so that an unshared array changes in place), and must give
//! the machine's results and make the machine's copies. The copy counter
//! (`stitchwort_rt::array_copies`) is what shows an in-place `set` or `push`
//! (no copy) from a shared array's (one copy): the allocation trace sees
//! only constructor cells, not arrays.

use crate::common::*;
use stitchwort_driver::driver::with_stack;
use stitchwort_rt::alloc_trace;
use stitchwort_rt::{ArrayCopies, array_copies, reset_array_copies};

/// What `main` in `source` prints and how many arrays it copies, on the
/// machine and natively; the two agree, and it ran natively.
fn both(source: &str) -> (String, ArrayCopies) {
    let source = format!("import Std (Array)\n\n{source}");
    with_stack(STACK, move || {
        let (program, limits) = lowered(&source);
        reset_array_copies();
        let machine = on_machine(&program, limits);
        let machine_copies = array_copies();
        reset_array_copies();
        let (native, notes) = native(&program, limits, false);
        let native_copies = array_copies();
        assert!(ran_natively(&notes), "nothing ran natively: {notes:#?}");
        assert_eq!(native, machine, "{notes:#?}");
        assert_eq!(native_copies, machine_copies, "copies differ");
        (machine.0.trim_end().to_string(), machine_copies)
    })
}

/// A threaded array changes in place: `set` and `push` on an array nothing
/// else holds copy nothing.
#[test]
fn set_and_push_on_an_unshared_array_change_it_in_place() {
    let (out, copies) = both(
        "def fill: (n: Nat) → (array: Array Nat) → Array Nat\n  \
         | Zero, array => array\n  \
         | Succ k, array => fill k ((array.set k (k * 2)).push k)\n\n\
         def main (): {IO} () :=\n  \
         let filled := fill 1000 (Array.replicate (count := 1000) 0)\n  \
         IO.print (Show.toText (filled.getOr 999 0) ++ \" \" ++ Show.toText filled.size)\n",
    );
    assert_eq!(out, "1998 2000");
    assert_eq!(copies, ArrayCopies::default());
}

#[test]
fn replicate_makes_the_machines_array() {
    let (out, copies) = both(
        "def main (): {IO} () :=\n  \
         let a := Array.replicate (count := 6) 7\n  \
         IO.print (Show.toText a.toList ++ \" \" ++ Show.toText a.size ++ \" \" ++ Show.toText (Array.replicate (count := 0) 1).size)\n",
    );
    assert_eq!(out, "[7, 7, 7, 7, 7, 7] 6 0");
    assert_eq!(copies, ArrayCopies::default());
}

/// Changing an array something else still holds copies it, and leaves the
/// other holder's array as it was.
#[test]
fn a_shared_array_is_copied_not_changed() {
    let (out, copies) = both(
        "def main (): {IO} () :=\n  \
         let a := Array.replicate (count := 5) 0\n  \
         let b := a.set 0 1\n  let c := a.push 7\n  \
         IO.print (Show.toText a.toList ++ \" \" ++ Show.toText b.toList ++ \" \" ++ Show.toText c.toList)\n",
    );
    assert_eq!(out, "[0, 0, 0, 0, 0] [1, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7]");
    // `set` and `push` each found `a` held by a later use.
    assert_eq!(copies.count, 2, "{copies:?}");
    assert_eq!(copies.largest, 5);
}

#[test]
fn matches_on_an_element_agree() {
    let source = crate::array_matches::program();
    assert_eq!(agrees(&source).trim_end(), crate::array_matches::EXPECTED);
    same_trace(&source);
}

/// Swapping, reading for a match and copying make no cells: as many are made
/// for 200 turns as for 100. The array is changed in place even where the
/// change is between the read and the match on it.
#[test]
fn matches_on_an_element_make_no_cells() {
    for (step, what) in [
        ("array.swap (n % 3) 2", "a swap"),
        (
            "match array.get (n % 4) with\n    | Some x => array.set 0 (x + 1)\n    | None => array",
            "a match",
        ),
        ("laterMatch array (n % 4)", "a match after a change"),
        // The original is read after the copy is changed.
        ("(array.copy.set 0 n).set 1 (array.getOr 2 0)", "a copy"),
    ] {
        let allocs = |turns: u32| {
            let source = format!(
                "import Std (Array)\n\n\
                 def laterMatch (array: Array Nat) (i: Nat): Array Nat :=\n  \
                 let old := array.get i\n  let array := array.set i 7\n  \
                 match old with\n    | Some x => array.set 1 x\n    | None => array\n\n\
                 def step (array: Array Nat) (n: Nat): Array Nat :=\n  {step}\n\n\
                 def go (array: Array Nat): Nat → Array Nat\n  | Zero => array\n  \
                 | Succ n => go (step array n) n\n\n\
                 def main(): {{IO}} () := IO.print (Show.toText (go (Array.tabulate 3 (i => i)) {turns}).toList)\n"
            );
            with_stack(STACK, move || {
                let (program, limits) = lowered(&source);
                let mut counts = Vec::new();
                // A run's first use of the runtime's caches makes cells.
                let _ = on_machine(&program, limits);
                let _ = native(&program, limits, false);
                for native_code in [false, true] {
                    reset_array_copies();
                    alloc_trace::start();
                    let ran = if native_code {
                        native(&program, limits, false).0
                    } else {
                        on_machine(&program, limits)
                    };
                    assert!(ran.1.is_ok(), "{what}: {ran:?}");
                    counts.push(alloc_trace::finish().count("alloc"));
                    assert_eq!(array_copies(), ArrayCopies::default(), "{what}");
                }
                counts
            })
        };
        assert_eq!(allocs(200), allocs(100), "{what} makes cells");
    }
}

/// Matches on an element stop at the machine's step and frame limits, and
/// free what they hold there.
#[test]
fn matches_on_an_element_stop_where_the_machine_does() {
    let source = r#"import Std (Array, IO, List, Nat)

def go (rows: Array (List Nat)) (sum: Nat): Nat → Nat
  | Zero => sum
  | Succ n => go ((rows.swap n 1).copy) (match rows.get n with
    | Some row => row.foldLeft sum (acc x => acc + x)
    | None => sum + 100) n

def main(): {IO} () := IO.print "${go (Array.fromList [[1, 2], [3], []]) 0 5}"
"#;
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        let (steps, frames) = every_limit_agrees(&program, limits);
        eprintln!("least steps {steps}, frames {frames}");
    });
}
