//! Values built in the branches that read them (crates/rt/src/sink.rs): a
//! loop allocates nothing on the turns that don't need one, and prints what
//! it did.

use crate::common::*;
use stitchwort_driver::driver::with_stack;
use stitchwort_rt::{alloc_trace, array_copies, reset_array_copies};

/// The cells the machine makes running `program` for `turns` turns, which
/// native code makes and frees alike, and the arrays it copies.
fn costs(program: fn(u32) -> String, turns: u32) -> (usize, u64) {
    let source = program(turns);
    agrees(&source);
    same_trace(&source);
    with_stack(STACK, move || {
        let (program, limits) = lowered(&source);
        reset_array_copies();
        alloc_trace::start();
        let (_, result) = on_machine(&program, limits);
        result.expect("runs");
        (alloc_trace::finish().count("alloc"), array_copies().count)
    })
}

/// What to do after the print is a closure of the turn's variables, made
/// only on the turn that prints.
#[test]
fn a_print_that_does_not_happen_makes_no_closure() {
    let program = |turns| {
        format!(
            r#"import Std (IO, Nat)
def loop (i acc: Nat): Nat → {{IO}} Nat
  | Zero => acc
  | Succ rest =>
    let next := (acc + i * i % 7) % 1000
    if i == 5000 then IO.print "half" else ()
    loop (i + 1) next rest
def main(): {{IO}} () := IO.print "${{loop 0 0 {turns}}}"
"#
        )
    };
    assert_eq!(costs(program, 10), costs(program, 60));
}

/// The same for a record around an array: the branch that doesn't read it
/// still changes the array in place.
#[test]
fn a_record_only_one_branch_reads_is_not_made() {
    let program = |turns| {
        format!(
            r#"import Std (Array, IO, Nat)
type Held = {{ cells: Array Nat, size: Nat }}
def loop (cells: Array Nat) (i: Nat): Nat → Held
  | Zero => {{ cells, size = i }}
  | Succ rest =>
    let same: Held := {{ cells, size = i }}
    if i == 5000 then same else loop (cells.set (i % 5) i) (i + 1) rest
def main(): {{IO}} () :=
  let last := loop (Array.replicate 5 0) 0 {turns}
  IO.print "${{last.size}} ${{last.cells.getOr 3 0}}"
"#
        )
    };
    let few = costs(program, 10);
    assert_eq!(few, costs(program, 60));
    assert_eq!(few.1, 0, "arrays copied");
}
