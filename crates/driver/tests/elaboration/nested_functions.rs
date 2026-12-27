//! How often a mistake inside local functions, each in the last, is found:
//! the retry `pure_first` of a block that starts with such a function
//! (`crates/elab/src/unavoidable.rs`, "In a block"). Counted, not timed: the
//! numbers are those of `STITCHWORT_RETRY_METRICS`.

use stitchwort_driver::driver::Session;
use stitchwort_syntax::Diagnostic;

use crate::diagnostics::error_codes;

const STACK: usize = 64 << 20;

/// How a level of the nest is written: its function, named `f` with a type or
/// none, and the call after it.
struct Level {
    function: &'static str,
    call: &'static str,
}

const LEVELS: [Level; 3] = [
    Level {
        function: "f := () =>",
        call: "f ()",
    },
    // The type written.
    Level {
        function: "f: () → Nat := () =>",
        call: "f ()",
    },
    // A block that calls a function in a bare row, which is tried both ways in
    // a declaration's first check too.
    Level {
        function: "f: () → Nat := () =>",
        call: "(xs.map (x => x + f ())).length",
    },
];

/// `depth` functions, each in the last, around `innermost`.
fn nested(level: &Level, depth: usize, innermost: &str) -> String {
    let mut text =
        String::from("import Std (List, Nat, Text)\n\ndef nested (xs: List Nat): Nat :=\n");
    let mut indent = String::from("  ");
    for _ in 0..depth {
        text += &format!("{indent}let {}\n", level.function);
        indent += "  ";
    }
    text += &format!("{indent}{innermost}\n");
    for _ in 0..depth {
        indent.truncate(indent.len() - 2);
        text += &format!("{indent}{}\n", level.call);
    }
    text
}

/// The errors of `source`, and how often `pure_first` fired.
fn check(source: String) -> (Vec<Diagnostic>, usize) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            stitchwort_elab::metrics::start_collecting();
            let loaded = session.load("nested_functions.sw", &source);
            let lines = stitchwort_elab::metrics::finish_collecting();
            let fired = lines.iter().filter(|l| *l == "retry pure_first: fired");
            (loaded.err().unwrap_or_default(), fired.count())
        })
        .unwrap()
        .join()
        .unwrap()
}

/// Before SW-8796 the first kind of nest fired 243 times at six levels, three
/// times as often for each level more, and the others more than that.
#[test]
fn a_mistake_in_nested_functions_is_not_run_at_every_level() {
    for level in &LEVELS {
        let (errors, fired) = check(nested(level, 4, "1 + \"text\""));
        assert_eq!(error_codes(&errors), ["E-TYPE-MISMATCH"], "{errors:#?}");
        assert!(fired <= 4, "{}: fired {fired} times", level.function);
    }
}

#[test]
fn nested_functions_without_the_mistake_check() {
    for level in &LEVELS {
        let (errors, _) = check(nested(level, 4, "1"));
        assert!(errors.is_empty(), "{}: {errors:#?}", level.function);
    }
}

/// Each checks only because the block is run after all: a plain way fails, or
/// takes what a call performs for a value.
const RIGHT_WHEN_RUN: &str = "\
import Std (List, Nat)

ability Ask where
  ask: () → {Ask} Nat

def twice (n: Nat): {Ask} Nat := Ask.ask () + n

def tell (n: Nat): {Ask} () :=
  let _ := Ask.ask ()
  ()

-- the call at the bottom performs
def bottom (c: Bool): {Ask} Nat :=
  let f0 := () =>
    let one := 1
    let f1 := () =>
      let f2 := () => (if c then twice else twice) one
      f2 () + 1
    f1 () + one
  f0 () + 1

-- `f2` adds what the calls before it give
def after (c: Bool): {Ask} Nat :=
  let f0 := () =>
    let y := (if c then twice else twice) 1
    let one := 1
    let f1 := () =>
      let z := (if c then twice else twice) y
      let f2 := () => y + z + one
      f2 ()
    f1 ()
  f0 ()

-- `f1` is wrong where `y` is a computation, as it is until the call is run
def early (c: Bool) (n: Nat): {Ask} Nat :=
  let f0 := () =>
    let y := (if c then twice else twice) n
    let f1 := () => match y with
      | 0 => 1
      | _ => 2
    f1 ()
  f0 ()

-- `done` is `()` once `tell` has run
def unit (c: Bool): {Ask} Nat :=
  let f0 := () =>
    let done := (if c then tell else tell) 1
    let one := 1
    let f1 := () =>
      let f2 := () => match done with
        | () => one + 1
      f2 ()
    f1 ()
  f0 ()

-- the call says what `none` is a list of
def solved (c: Bool): {Ask} Nat :=
  let f0 := () =>
    let none := []
    let n := (if c then twice else twice) none.length
    let more := [n, ..none]
    let f1 := () => more.length + n
    f1 ()
  f0 ()
";

#[test]
fn nested_functions_that_are_right_when_run_check() {
    let (errors, _) = check(RIGHT_WHEN_RUN.to_string());
    assert!(errors.is_empty(), "{errors:#?}");
}

/// The run that isn't made would have found the second one too.
#[test]
fn a_function_not_run_reports_every_wrong_arm() {
    let program = "\
import Std (List, Nat, Option, Text)

def two (xs: List Nat) (n: Nat): Text :=
  let choose := (a: Nat) =>
    let more := (b: Nat) => n + 1
    match xs with
      | [] =>
        match n with
          | 0 => xs
          | _ => Some n
      | [_, .._] =>
        match xs with
          | [] => n.toText
          | [_, .._] => xs.map (z => z + 1)
  let chosen := (if n == 1 then choose else choose) n
  \"a\"
";
    let (errors, _) = check(program.to_string());
    let codes = error_codes(&errors);
    assert_eq!(codes, ["E-TYPE-MISMATCH", "E-TYPE-MISMATCH"], "{errors:#?}");
}
