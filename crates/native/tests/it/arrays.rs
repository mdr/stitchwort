//! Arrays natively (SW-1946, N10 of docs/reviews/code-review-js-native.md):
//! native code is its own path to the array primitives (`prim_owned` moves
//! the operands, so that an unshared array changes in place), and must give
//! the machine's results and make the machine's copies. The copy counter
//! (`stitchwort_rt::array_copies`) is what shows an in-place `set` or `push`
//! (no copy) from a shared array's (one copy): the allocation trace sees
//! only constructor cells, not arrays.

use crate::common::*;
use stitchwort_driver::driver::with_stack;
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
