//! A function bound by a `match` arm, a `let`, a lambda or a local `def`,
//! and called where it was bound, in a definition whose row has the ability
//! it performs (SW-8531).
//!
//! Every program here is correct, and each should be accepted whatever the
//! name is. Today most are accepted only when the bound name is also the
//! name of something global that performs: the pre-pass that asks whether an
//! expression performs (`may_perform_at`) goes into the arm or the rest of
//! the block without the name in scope, and finds the global.
//!
//! The tables pin what happens today. A refused entry is SW-8531's bug, to be
//! flipped to `None` by its fix, and isn't behaviour to keep. An accepted
//! entry must stay accepted.

use stitchwort_driver::driver::Session;
use stitchwort_syntax::Severity;

const HEADER: &str = "\
import Std (List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

def helper(): {Ask} Nat := ask() + 1

type Box = | MkBox (run: () → {Ask} Nat)

type Rec = { run: () → {Ask} Nat, size: Nat }

def Rec.go (r: Rec): {Ask} Nat := r.run()

def gone: Rec := { run = () => ask(), size = 1 }

type Wrapped = | MkWrapped (r: Rec)

type P = { x: Nat }

def add (a b: Nat): Nat := a + b

def twice (f: () → {Ask} Nat): {Ask} Nat := f() + f()

def answer (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return x => x
    | ask(), k => k 3

";

/// The error's code, or `None` for a program that is accepted.
type Outcome = Option<&'static str>;

const ABILITY: Outcome = Some("E-ABILITY");
const MISMATCH: Outcome = Some("E-TYPE-MISMATCH");

/// Each program, with `NAME` for the bound function, and what comes of it
/// when that is `ask` (an operation), `helper` (a definition that performs)
/// and `zork` (nothing global).
const CALLED: &[(&str, [Outcome; 3])] = &[
    // Bound by an arm.
    (
        "def t (b: Box): {Ask} Nat := match b with | MkBox NAME => NAME()",
        [None, None, None],
    ),
    (
        "def t (b: Box): {Ask} Nat := 1 + (match b with | MkBox NAME => NAME())",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat :=
  (match b with | MkBox NAME => NAME()) + (match b with | MkBox NAME => NAME())",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat := add 1 (match b with | MkBox NAME => NAME())",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat :=
  let x := match b with | MkBox NAME => NAME()
  x + 1",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat := match (match b with | MkBox NAME => NAME()) with
  | 0 => 1
  | n => n",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat := if (match b with | MkBox NAME => NAME()) == 3 then 1 else 2",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} List Nat := [1, match b with | MkBox NAME => NAME()]",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} (Nat, Nat) := (1, match b with | MkBox NAME => NAME())",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} P := { x = match b with | MkBox NAME => NAME() }",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat := (match b with | MkBox NAME => NAME()).max 2",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat := (match b with | MkBox NAME => NAME()) |> add 1",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Option Box): {Ask} Nat := 1 + (match b with
  | Some (MkBox NAME) => NAME()
  | None => 0)",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): Nat := answer (() => match b with | MkBox NAME => NAME())",
        [None, None, None],
    ),
    (
        "def t (b: Box): Nat := answer (() => 1 + (match b with | MkBox NAME => NAME()))",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat := 1 + (match b with | MkBox NAME => twice NAME)",
        [None, None, None],
    ),
    (
        "def t (b: Box): {Ask} Nat :=
  let y := add 1 (match b with
    | MkBox NAME =>
      let z := NAME()
      z + 1)
  y",
        [None, None, ABILITY],
    ),
    (
        "def t (b: Box): {Ask} Nat :=
  let y := (match b with | MkBox NAME => NAME(), 2)
  y.fst",
        [None, None, ABILITY],
    ),
    // Bound by a `let`.
    (
        "def t (r: Rec): {Ask} Nat := 1 + (let NAME := r.run; NAME())",
        [None, None, ABILITY],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let x :=
    let NAME := r.run
    NAME()
  x + 1",
        [None, None, ABILITY],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let x := add 1 (
    let NAME := r.run
    NAME())
  x",
        [None, None, ABILITY],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let NAME := r.run
  NAME()",
        [None, None, None],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let x :=
    let NAME := () => ask()
    NAME()
  x + 1",
        [None, None, None],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let x :=
    let { run = NAME, size = s } := r
    NAME()
  x + 1",
        [None, None, ABILITY],
    ),
    // Bound by a lambda.
    (
        "def t (r: Rec): {Ask} Nat := 1 + (r.run |> NAME => NAME())",
        [None, None, ABILITY],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let x := r.run |> NAME => NAME()
  x + 1",
        [None, None, ABILITY],
    ),
    (
        "def t (r: Rec): {Ask} Nat := 1 + ((NAME => NAME()) r.run)",
        [None, None, MISMATCH],
    ),
    (
        "def t (r: Rec): {Ask} Nat := 1 + (((NAME: () → {Ask} Nat) => NAME()) r.run)",
        [None, None, MISMATCH],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let x :=
    let f := (NAME: () → {Ask} Nat) => NAME()
    f r.run
  x + 1",
        [None, None, ABILITY],
    ),
    // A local definition.
    (
        "def t (r: Rec): {Ask} Nat :=
  let x :=
    def NAME(): {Ask} Nat := r.run() + 1
    NAME()
  x + 1",
        [None, None, ABILITY],
    ),
];

/// Each program, with `NAME` for a bound record whose method performs, and
/// what comes of it when that is `gone` (a global record of the same type)
/// and `zork`.
const RECEIVERS: &[(&str, [Outcome; 2])] = &[
    (
        "def t (w: Wrapped): {Ask} Nat := 1 + (match w with | MkWrapped NAME => NAME.go)",
        [None, ABILITY],
    ),
    (
        "def t (r: Rec): {Ask} Nat :=
  let x :=
    let NAME := r
    NAME.go
  x + 1",
        [None, ABILITY],
    ),
];

/// What comes of `program` after [`HEADER`], with `name` for `NAME`.
fn outcome(program: &str, name: &str) -> Outcome {
    let text = format!("{HEADER}{}\n", program.replace("NAME", name));
    match Session::new().load("test.sw", &text) {
        Ok(_) => None,
        Err(diagnostics) => (diagnostics.iter())
            .find(|d| d.severity == Severity::Error)
            .map(|d| d.code),
    }
}

/// Checks every program with `name` for `NAME` against the outcomes in
/// `column`, and reports every difference together.
fn assert_column<const N: usize>(programs: &[(&str, [Outcome; N])], column: usize, name: &str) {
    let mut wrong = Vec::new();
    for (program, expected) in programs {
        let expected = expected[column];
        let found = outcome(program, name);
        if found != expected {
            wrong.push(format!(
                "`{name}`: expected {expected:?}, found {found:?}\n{program}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

// A test for each name, so that they run side by side.

#[test]
fn a_bound_function_named_as_an_operation_is_called() {
    assert_column(CALLED, 0, "ask");
}

#[test]
fn a_bound_function_named_as_a_definition_that_performs_is_called() {
    assert_column(CALLED, 1, "helper");
}

#[test]
fn a_bound_function_named_as_nothing_global_is_called() {
    assert_column(CALLED, 2, "zork");
}

#[test]
fn a_bound_receiver_has_a_method_that_performs() {
    assert_column(RECEIVERS, 0, "gone");
    assert_column(RECEIVERS, 1, "zork");
}
