//! A loop's record carried as its fields (crates/rt/src/loop_records.rs):
//! which loops are, and that nothing a program does changes. The reference
//! evaluator never sees the pass, so it says what each program prints; the
//! machine and native code run it with the pass on and off.

use std::collections::BTreeSet;

use crate::common::*;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::run::Policy;
use stitchwort_rt::loop_records::with_switch;
use stitchwort_rt::{Limits, Program, alloc_trace};

fn on_reference(source: &str) -> String {
    let mut session = Session::for_stack(STACK);
    session.use_test_std_cache();
    session
        .load("test.sw", source)
        .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
    let main = session.main().expect("`main` has the right type");
    let mut output = Vec::new();
    session
        .run_main_with(
            &main,
            &mut std::io::empty(),
            &mut output,
            &Policy::default(),
            &mut |_| {},
        )
        .expect("runs");
    String::from_utf8(output).expect("text")
}

/// The program's functions that take a record as its fields.
fn carried(program: &Program) -> BTreeSet<String> {
    (program.globals.iter())
        .map(|g| g.name.to_string())
        .filter(|n| n.ends_with("[fields]") && n.starts_with("Main."))
        .collect()
}

/// `source` with a `main` that prints `result` for loops of 0, 1, 2 and 7
/// turns.
fn program(source: &str, result: &str) -> String {
    format!(
        "import Std (Array, IO, List, Nat, Option)\n{source}\ndef main(): {{IO}} () :=\n  \
         IO.print \"${{[0, 1, 2, 7].map (turns => {result})}}\"\n"
    )
}

/// The cells the machine makes, not counting those it fills again.
fn cells(program: &Program, limits: Limits) -> usize {
    let _ = on_machine(program, limits);
    alloc_trace::start();
    let _ = on_machine(program, limits);
    alloc_trace::finish().count("alloc")
}

/// `source` prints what the reference evaluator prints, on the machine and
/// natively, with the pass on and off; stops at the same step and frame on
/// both under every limit too small for it, freeing every cell; and with
/// the pass on takes no more steps, frames or cells. The loops carried, and
/// the steps the pass saves.
fn agrees_carrying(source: &str) -> (BTreeSet<String>, u64) {
    let source = source.to_string();
    with_stack(STACK, move || {
        let expected = on_reference(&source);
        let run = |on: bool| {
            let (program, limits) = with_switch(on, || lowered(&source));
            assert_eq!(on_machine(&program, limits), (expected.clone(), Ok(())));
            let (ran, notes) = native(&program, limits, false);
            assert!(ran_natively(&notes), "{notes:#?}");
            assert_eq!(ran, (expected.clone(), Ok(())), "native, pass: {on}");
            let least = every_limit_agrees(&program, limits);
            (carried(&program), least, cells(&program, limits))
        };
        let (none, off, cells_off) = run(false);
        assert!(none.is_empty(), "{none:?}");
        let (carried, on, cells_on) = run(true);
        assert!(on.0 <= off.0, "steps: {} on, {} off", on.0, off.0);
        assert!(on.1 <= off.1, "frames: {} on, {} off", on.1, off.1);
        assert!(
            cells_on <= cells_off,
            "cells: {cells_on} on, {cells_off} off"
        );
        if carried.is_empty() {
            assert_eq!((on, cells_on), (off, cells_off), "nothing carried");
        }
        (carried, off.0 - on.0)
    })
}

fn names(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|n| format!("Main.{n}[fields]")).collect()
}

const STATE: &str = r#"
type State = { sum: Nat, at: Nat }

def State.total (state: State): Nat := state.sum * 100 + state.at
"#;

/// Checks that `source`'s loop, `loop turns { sum = 1, at = turns }`, whose
/// result `State.total` reads, is carried or not.
fn state_loop(source: &str, carried: &[&str]) -> u64 {
    let source = program(
        &format!("{STATE}{source}"),
        "(loop turns { sum = 1, at = turns }).total",
    );
    let (found, saved) = agrees_carrying(&source);
    assert_eq!(found, names(carried));
    saved
}

/// The record is rebuilt every turn, and returned at the end.
#[test]
fn a_record_rebuilt_every_turn_is_carried() {
    let saved = state_loop(
        r#"
def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | { sum, at } => loop left { sum = sum + at * left, at = at + 1 }
"#,
        &["loop"],
    );
    assert_eq!(saved, 0, "a turn is a step either way");
}

/// Some turns pass it on unchanged, and one starts again from a constant.
#[test]
fn a_record_kept_on_some_turns_is_carried() {
    state_loop(
        r#"
def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | { sum, at } =>
      loop left (if left == 5 then { sum = 3, at = 4 }
        else if left % 2 == 0 then state
        else { sum = sum + at, at = at + left })
"#,
        &["loop"],
    );
}

/// A start of constants is shared by every run, so the first turn takes it
/// apart: a loop of no turns returns it, and builds nothing.
#[test]
fn a_constant_start_is_not_built_again() {
    let source = program(
        &format!(
            r#"{STATE}
def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | {{ sum, at }} => loop left {{ sum = sum + at * left, at = at + 1 }}
"#
        ),
        "(loop turns { sum = 0, at = 1 }).total + (loop 0 { sum = 0, at = 1 }).total",
    );
    assert_eq!(agrees_carrying(&source).0, names(&["loop"]));
}

/// The list a loop walks has cells of the record's size: they aren't kept
/// from turn to turn for the record built at the end.
#[test]
fn a_fold_with_a_running_pair_is_carried() {
    let source = program(
        "",
        "(((List.range 0 turns).map (n => n * n)).foldLeft (0, 1) \
         ((sum, at) n => (sum + at * n, at + 1))).fst",
    )
    .replace("((sum, at) n =>", "(running n =>")
    .replace(
        "(sum + at * n, at + 1)",
        "(running.fst + running.snd * n, running.snd + 1)",
    );
    with_stack(STACK, {
        let source = source.clone();
        move || {
            let (program, _) = lowered(&source);
            assert!(
                (program.globals.iter()).any(
                    |g| g.name.starts_with("Std.List.foldLeft") && g.name.ends_with("[fields]")
                ),
                "the fold isn't carried"
            );
        }
    });
    agrees_carrying(&source);
}

const REPLY: &str = r#"
def reply (state: State) (left: Nat): Nat := match state with
  | { sum, at } =>
    if sum < left * 3 then (if at < left + 7 then sum + 1 else if at == left + 9 then at + 3 else sum + left + 2)
    else if at < left then (at + sum + left + 5) % 1000
    else if sum == left * 3 then at + 2
    else (sum + left * 3 + 1) % 1000
"#;

/// A helper called once a turn, which only takes the record apart, is
/// written in place, and its step with it.
#[test]
fn a_helper_with_one_caller_is_written_in_place() {
    let saved = state_loop(
        &format!(
            r#"{REPLY}
def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | {{ sum, at }} => loop left {{ sum = reply state left, at = at + 1 }}
"#
        ),
        &["loop"],
    );
    assert!(saved > 0, "the helper's calls are gone");
}

/// Called twice, it's a copy that takes the fields.
#[test]
fn a_helper_with_two_callers_takes_the_fields() {
    let saved = state_loop(
        &format!(
            r#"{REPLY}
def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | {{ sum, at }} => loop left {{ sum = reply state left + reply state 4, at = at + 1 }}
"#
        ),
        &["loop", "reply"],
    );
    assert_eq!(saved, 0);
}

/// A helper that takes apart a record inside another it's given is called:
/// written in the loop, it would count that record on every turn.
#[test]
fn a_helper_reading_a_record_in_a_record_is_called() {
    let source = program(
        &format!(
            r#"{STATE}
type Box = {{ low: State, high: State }}

def outside (box: Box) (state: State): Nat := match box with
  | {{ low, high }} =>
    if state.sum < low.sum then (if state.at < low.at then low.sum + 1 else state.at + 2)
    else if high.sum < state.sum then (if high.at < state.at then high.sum + 3 else state.at + 4)
    else state.sum + state.at + 5

def loop: (left: Nat) → Box → State → State
  | Zero, box, state => state
  | Succ left, box, state => match state with
    | {{ sum, at }} => loop left box {{ sum = outside box state, at = at + 1 }}
"#
        ),
        "(loop turns { low = { sum = 2, at = turns }, high = { sum = 9, at = 5 } } \
         { sum = 1, at = turns }).total",
    );
    let (found, saved) = agrees_carrying(&source);
    assert_eq!(found, names(&["loop", "outside"]));
    assert_eq!(saved, 0);
}

/// An array in the record is changed in place each turn, though the caller
/// keeps the record it started with.
#[test]
fn an_array_in_a_record_is_carried() {
    let source = program(
        r#"
type Board = { cells: Array Nat, at: Nat }

def loop: (left: Nat) → Board → Board
  | Zero, board => board
  | Succ left, board => match board with
    | { cells, at } => loop left { cells = cells.set at (left + 10), at = at + 1 }

def both (turns: Nat): List Nat :=
  let start := { cells = Array.fromList [1, 2, 3, 4], at = turns % 2 }
  let done := loop turns start
  start.cells.toList ++ done.cells.toList
"#,
        "both turns",
    );
    assert_eq!(agrees_carrying(&source).0, names(&["loop"]));
}

#[test]
fn a_stored_record_is_refused() {
    let source = program(
        &format!(
            r#"{STATE}
def loop: (left: Nat) → State → List State → List State
  | Zero, state, seen => seen
  | Succ left, state, seen => match state with
    | {{ sum, at }} => loop left {{ sum = sum + at, at = at + 1 }} [state, ..seen]
"#
        ),
        "(loop turns { sum = 1, at = turns } []).map State.total",
    );
    assert_eq!(agrees_carrying(&source).0, names(&[]));
}

#[test]
fn a_captured_record_is_refused() {
    let source = program(
        &format!(
            r#"{STATE}
def loop: (left: Nat) → State → List (Nat → Nat) → List (Nat → Nat)
  | Zero, state, seen => seen
  | Succ left, state, seen => match state with
    | {{ sum, at }} =>
      loop left {{ sum = sum + at, at = at + 1 }} [(n => n + state.total * n), ..seen]
"#
        ),
        "(loop turns { sum = 1, at = turns } []).map (f => f 3)",
    );
    assert_eq!(agrees_carrying(&source).0, names(&[]));
}

#[test]
fn a_record_given_to_a_function_value_is_refused() {
    // The function is chosen at run time, so no copy of the loop is made
    // for it.
    let source = program(
        &format!(
            r#"{STATE}
def loop: (left: Nat) → (State → Nat) → State → State
  | Zero, f, state => state
  | Succ left, f, state => match state with
    | {{ sum, at }} => loop left f {{ sum = f state % 1000, at = at + 1 }}
"#
        ),
        "(loop turns (if turns == 2 then State.total else (state => state.sum * turns + 1)) \
         { sum = 1, at = turns }).total",
    );
    assert_eq!(agrees_carrying(&source).0, names(&[]));
}

/// The function it's passed to calls itself, so it isn't a helper.
#[test]
fn a_record_passed_on_whole_is_refused() {
    state_loop(
        r#"
def again: (times: Nat) → State → Nat
  | Zero, state => state.sum
  | Succ times, state => again times state + state.at

def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | { sum, at } => loop left { sum = again 3 state % 50 + sum, at = at + 1 }
"#,
        &[],
    );
}

/// On one path the next record comes from a call.
#[test]
fn a_record_built_only_on_some_paths_is_refused() {
    state_loop(
        r#"
def other: (times: Nat) → State → State
  | Zero, state => state
  | Succ times, state => if state.at == 100 then state else other times { sum = state.sum, at = state.at + 2 }

def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state =>
    if left % 3 == 1 then loop left (other 2 state)
    else match state with
      | { sum, at } => loop left { sum = sum + at, at = at + 1 }
"#,
        &["other"],
    );
}

/// The turn's result is added to: carrying the record would take the first
/// turn's frame as well as the copy's.
#[test]
fn a_loop_that_is_not_a_tail_call_is_refused() {
    let source = program(
        &format!(
            r#"{STATE}
def loop: (left: Nat) → State → List Nat
  | Zero, state => [state.total]
  | Succ left, state => match state with
    | {{ sum, at }} => [sum, ..loop left {{ sum = sum + at, at = at + 1 }}]
"#
        ),
        "loop turns { sum = 1, at = turns }",
    );
    assert_eq!(agrees_carrying(&source).0, names(&[]));
}

/// A record of [`stitchwort_rt::loop_records::MAX_FIELDS`] fields is
/// carried, and one of more isn't.
#[test]
fn a_record_is_carried_up_to_the_bound() {
    let most = stitchwort_rt::loop_records::MAX_FIELDS;
    for (fields, carried) in [(most, &["loop"][..]), (most + 1, &[])] {
        let list =
            |f: &dyn Fn(usize) -> String, by: &str| (0..fields).map(f).collect::<Vec<_>>().join(by);
        let source = program(
            &format!(
                "\ntype Wide = {{ {} }}\n\ndef loop: (left: Nat) → Wide → Wide\n  \
                 | Zero, wide => wide\n  | Succ left, wide => match wide with\n    \
                 | {{ {} }} => loop left {{ {} }}\n",
                list(&|i| format!("f{i}: Nat"), ", "),
                list(&|i| format!("f{i}"), ", "),
                list(&|i| format!("f{i} = f{} + 1", (i + 1) % fields), ", "),
            ),
            &format!(
                "(loop turns {{ {} }}).f0",
                list(&|i| format!("f{i} = turns + {i}"), ", ")
            ),
        );
        assert_eq!(
            agrees_carrying(&source).0,
            names(carried),
            "{fields} fields"
        );
    }
}

/// A program that fails after some turns of a carried loop: the failure is
/// the same, and so is what was printed before it.
#[test]
fn a_failure_among_carried_loops_is_the_same() {
    let source = format!(
        r#"import Std (Fail, IO, List, Nat, Option)
{STATE}
def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | {{ sum, at }} => loop left {{ sum = sum + at * left, at = at + 1 }}

def step: (left: Nat) → State → {{Fail}} State
  | Zero, state => state
  | Succ left, state =>
    let next := loop left state
    if next.sum > 200 then Fail.fail "too much at ${{left}}: ${{next.sum}}"
    else step left {{ sum = next.sum + 1, at = next.at }}

def main(): {{IO, Fail}} () :=
  IO.print "${{(step 3 {{ sum = List.length IO.args(), at = 1 }}).total}}"
  IO.print "${{(step 9 {{ sum = List.length IO.args(), at = 1 }}).total}}"
"#
    );
    with_stack(STACK, move || {
        let run = |on: bool| {
            let (program, limits) = with_switch(on, || lowered(&source));
            assert_eq!(!carried(&program).is_empty(), on);
            let machine = on_machine(&program, limits);
            let (native, notes) = native(&program, limits, false);
            assert!(ran_natively(&notes), "{notes:#?}");
            assert_eq!(machine, native, "pass: {on}");
            machine
        };
        let (output, result) = run(true);
        assert_eq!((output.clone(), result.clone()), run(false));
        assert_eq!(output.lines().count(), 1, "{output}");
        assert!(result.is_err_and(|e| e.contains("too much at")));
    });
}

/// The machine's trace and native code's are the same with a loop carried.
#[test]
fn traces_of_a_carried_loop_are_the_same() {
    same_trace(&program(
        &format!(
            r#"{STATE}{REPLY}
def loop: (left: Nat) → State → State
  | Zero, state => state
  | Succ left, state => match state with
    | {{ sum, at }} => loop left {{ sum = reply state left, at = at + 1 }}
"#
        ),
        "(loop turns { sum = 1, at = turns }).total",
    ));
}
