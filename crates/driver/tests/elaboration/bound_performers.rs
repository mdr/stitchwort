//! A function bound by a `match` arm, a `let`, a lambda or a local `def`,
//! and called where it was bound, performs what its own type says, whatever
//! global has its name (docs/proposals/bound-names-perform.md; SW-8531).
//!
//! The pre-pass that asks whether an expression performs (`may_perform_at`)
//! goes into the arm or the rest of the block before the name is in scope.
//! It once looked such a name up among the globals: a call of a function
//! named as an operation was taken to perform, and the same call under
//! another name to perform nothing.
//!
//! Every program here is correct, and is accepted whatever `NAME` is.

use stitchwort_driver::driver::Session;
use stitchwort_syntax::Severity;

const HEADER: &str = "\
import Std (Effect, List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

ability Tell where
  tell: Nat → {Tell} ()

def helper(): {Ask} Nat := ask() + 1

def loose (f: () → {e} Nat): {e} Nat := f()

type Box = | MkBox (run: () → {Ask} Nat)

type Rec = { run: () → {Ask} Nat, size: Nat }

def Rec.go (r: Rec): {Ask} Nat := r.run()

def gone: Rec := { run = () => ask(), size = 1 }

type Wrapped = | MkWrapped (r: Rec)

type Curried = | MkCurried (run: Nat → () → {Ask} Nat)

type P = { x: Nat }

type Fun = | MkFun (run: Nat → Nat)

type Fn (a: Type) = | MkFn (run: a → a)

type Two = | First (run: Nat → Nat) | Second (c: Bool)

def Small (n: Nat): Prop := n ≤ n + 1

type Proves = | MkProves (go: (n: Nat) → Small n)

def given (n: Nat) (h: n = n): Nat := n

def add (a b: Nat): Nat := a + b

def twice (f: () → {Ask} Nat): {Ask} Nat := f() + f()

def pick (o: Option a) (d: a): a := match o with
  | Some x => x
  | None => d

def orZero (o: Option (() → {e} Nat)): {e} Nat := match o with
  | Some f => f()
  | None => 0

def answer (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return x => x
    | ask(), k => k 3

def konst (x: a) (y: b): a := x

def konst2 (x: a) (y: b) (z: c): a := x

def same (x y: a): a := x

-- How often `prog` asks.
def asked (prog: () → {Ask} a): Nat :=
  handle prog() with
    | return x => 0
    | ask(), k => k 3 + 1

";

/// What `NAME` is in turn: an operation, a definition that performs, one
/// that performs when its argument does, and nothing global.
const NAMES: [&str; 4] = ["ask", "helper", "loose", "zork"];

/// Programs, defining `TEST`, where the bound function `NAME` performs.
const PERFORMING: &[&str] = &[
    // Bound by an arm.
    "def TEST (b: Box): {Ask} Nat := match b with | MkBox NAME => NAME()",
    "def TEST (b: Box): {Ask} Nat := 1 + (match b with | MkBox NAME => NAME())",
    "def TEST (b: Box): {Ask} Nat :=
  (match b with | MkBox NAME => NAME()) + (match b with | MkBox NAME => NAME())",
    "def TEST (b: Box): {Ask} Nat := add 1 (match b with | MkBox NAME => NAME())",
    "def TEST (b: Box): {Ask} Nat :=
  let x := match b with | MkBox NAME => NAME()
  x + 1",
    "def TEST (b: Box): {Ask} Nat := match (match b with | MkBox NAME => NAME()) with
  | 0 => 1
  | n => n",
    "def TEST (b: Box): {Ask} Nat := if (match b with | MkBox NAME => NAME()) == 3 then 1 else 2",
    "def TEST (b: Box): {Ask} List Nat := [1, match b with | MkBox NAME => NAME()]",
    "def TEST (b: Box): {Ask} (Nat, Nat) := (1, match b with | MkBox NAME => NAME())",
    "def TEST (b: Box): {Ask} P := { x = match b with | MkBox NAME => NAME() }",
    "def TEST (b: Box): {Ask} Nat := (match b with | MkBox NAME => NAME()).max 2",
    "def TEST (b: Box): {Ask} Nat := (match b with | MkBox NAME => NAME()) |> add 1",
    "def TEST (b: Option Box): {Ask} Nat := 1 + (match b with
  | Some (MkBox NAME) => NAME()
  | None => 0)",
    "def TEST (b: Box): Nat := answer (() => match b with | MkBox NAME => NAME())",
    "def TEST (b: Box): Nat := answer (() => 1 + (match b with | MkBox NAME => NAME()))",
    "def TEST (b: Box): {Ask} Nat := 1 + (match b with | MkBox NAME => twice NAME)",
    "def TEST (b: Box): {Ask} Nat :=
  let y := add 1 (match b with
    | MkBox NAME =>
      let z := NAME()
      z + 1)
  y",
    "def TEST (b: Box): {Ask} Nat :=
  let y := (match b with | MkBox NAME => NAME(), 2)
  y.fst",
    // Bound by a `let`.
    "def TEST (r: Rec): {Ask} Nat := 1 + (let NAME := r.run; NAME())",
    "def TEST (r: Rec): {Ask} Nat :=
  let x :=
    let NAME := r.run
    NAME()
  x + 1",
    "def TEST (r: Rec): {Ask} Nat :=
  let x := add 1 (
    let NAME := r.run
    NAME())
  x",
    "def TEST (r: Rec): {Ask} Nat :=
  let NAME := r.run
  NAME()",
    "def TEST (r: Rec): {Ask} Nat :=
  let x :=
    let NAME := () => ask()
    NAME()
  x + 1",
    "def TEST (r: Rec): {Ask} Nat :=
  let x :=
    let { run = NAME, size = s } := r
    NAME()
  x + 1",
    // Bound by a lambda.
    "def TEST (r: Rec): {Ask} Nat := 1 + (r.run |> NAME => NAME())",
    "def TEST (r: Rec): {Ask} Nat :=
  let x := r.run |> NAME => NAME()
  x + 1",
    "def TEST (r: Rec): {Ask} Nat := 1 + ((NAME => NAME()) r.run)",
    "def TEST (r: Rec): {Ask} Nat := 1 + (((NAME: () → {Ask} Nat) => NAME()) r.run)",
    "def TEST (r: Rec): {Ask} Nat :=
  let x :=
    let f := (NAME: () → {Ask} Nat) => NAME()
    f r.run
  x + 1",
    // A local definition.
    "def TEST (r: Rec): {Ask} Nat :=
  let x :=
    def NAME(): {Ask} Nat := r.run() + 1
    NAME()
  x + 1",
    // Beside a function that only elaborating it tells.
    "def TEST (b: Two): {Ask} Nat := 1 + (match b with
  | First NAME => NAME 1
  | Second c => (if c then helper else (() => ask())) ())",
    "def TEST (b: Two): {Ask} Nat :=
  let x := match b with
    | First NAME => NAME 1
    | Second c => (if c then helper else (() => ask())) ()
  x + 1",
    "def TEST (b: Two): {Ask} Nat := add 1 (match b with
  | First NAME => NAME 1
  | Second c => (if c then helper else (() => ask())) ())",
    // A type that comes from what is matched, or isn't known.
    "def TEST (xs: List (() → {Ask} Nat)): {Ask} Nat := 1 + (match xs with
  | [] => 0
  | [NAME, ..rest] => NAME())",
    "def TEST (xs: List (() → {Ask} Nat)): {Ask} Nat := 1 + (match xs.reverse with
  | [] => 0
  | [NAME, ..rest] => NAME())",
    "def TEST (o: Option (() → {e} Nat)): {e} Nat := 1 + (match o with
  | Some NAME => NAME()
  | None => 0)",
    "def TEST (o: Option (() → {Ask} Nat)): {Ask} Nat :=
  1 + ((pick o (() => ask())) |> NAME => NAME())",
    // Two bindings, and a function that takes two arguments.
    "def TEST (b: Box) (c: Box): {Ask} Nat := 1 + (match b with
  | MkBox NAME => 1 + (match c with | MkBox m => NAME() + m()))",
    "def TEST (b: Curried): {Ask} Nat := 1 + (match b with | MkCurried NAME => NAME 1 ())",
    // A variable outside the arm has the name too.
    "def TEST (NAME: Nat) (b: Box): {Ask} Nat := NAME + (match b with | MkBox NAME => NAME())",
];

/// The same, where the bound function `NAME` performs nothing.
const PURE: &[&str] = &[
    "def TEST: Nat := orZero (Some (() => 3))",
    "def TEST (b: Fun): {Ask} Nat := 1 + (match b with | MkFun NAME => NAME 1)",
    "def TEST (b: Fun): {Ask} Nat :=
  let x := match b with | MkFun NAME => NAME 1
  x + ask()",
    "def TEST (b: Fun): {Ask} Nat := add (ask()) (match b with | MkFun NAME => NAME 1)",
    "def TEST (b: Fun): {Ask} Nat := if (match b with | MkFun NAME => NAME 1) == 3 then ask() else 2",
    "def TEST (b: Fun): Nat := 1 + (match b with | MkFun NAME => NAME 1)",
    "def TEST (p: Proves) (x: Nat): Small x := match p with | MkProves NAME => NAME x",
    "def TEST (b: Fun) (xs: List Nat): List Nat := match b with | MkFun NAME => xs.map (x => NAME x)",
    // A condition that is a proposition can't perform.
    "def TEST (b: Fun): {Ask} Nat :=
  if h: (match b with | MkFun NAME => NAME 1) = 3 then ask() else 2",
    "def TEST (b: Fun): Nat :=
  let g := x => match b with | MkFun NAME => NAME x
  g 1 + 2",
    "def TEST (b: Fun): Nat :=
  let g := (x: Nat) => match b with | MkFun NAME => NAME x
  g 1 + 2",
    "def TEST (b: Fun): {Ask} Nat :=
  let g := (x: Nat) => match b with | MkFun NAME => NAME x
  g 1 + ask()",
    "def TEST (b: Fun): {Ask} Nat :=
  let g := x => match b with | MkFun NAME => NAME x
  g 1 + ask()",
    "def TEST (b: Fun) (xs: List Nat): List Nat := xs.map (x => match b with | MkFun NAME => NAME x)",
    "def TEST (b: Fun) (xs: List Nat): {Ask} Nat :=
  (xs.map (x => match b with | MkFun NAME => NAME x)).sum + ask()",
    "def TEST (b: Fun): {Ask} Nat :=
  let _ := match b with | MkFun NAME => NAME 1
  ask()",
    "def TEST (b: Fun): {Ask} Bool := ((match b with | MkFun NAME => NAME 1) == 1) && (ask() == 2)",
    "def TEST (b: Fun): {Ask} Bool := (ask() == 2) || ((match b with | MkFun NAME => NAME 1) == 1)",
    "def TEST (b: Fun): {Ask} Option Nat := Some (match b with | MkFun NAME => NAME 1)",
    "def TEST (b: Fun): {Ask} Option Nat :=
  let _ := ask()
  Some (match b with | MkFun NAME => NAME 1)",
    "def TEST (b: Fun): {Ask} List Nat := [match b with | MkFun NAME => NAME 1, ask()]",
    "def TEST (b: Fun): {Ask} (Nat, Nat) := (match b with | MkFun NAME => NAME 1, ask())",
    "def TEST (b: Fun): {Ask} Nat := ask() + List.sum [match b with | MkFun NAME => NAME 1, 2]",
    "def TEST (b: Fun): {Ask} Text := \"${(match b with | MkFun NAME => NAME 1)} and ${ask()}\"",
    "theorem TEST (b: Fun):
    (match b with | MkFun NAME => NAME 1) = (match b with | MkFun NAME => NAME 1) :=
  byComputing",
    "def TEST_f (b: Fun): Nat := match b with | MkFun NAME => NAME 1
theorem TEST: TEST_f (MkFun (x => x + 1)) = 2 := byComputing",
    "def TEST_go (b: Fun): (n: Nat) → {Ask} Nat
  | 0 => ask()
  | Succ n => (match b with | MkFun NAME => NAME n) + TEST_go b n
def TEST (b: Fun): {Ask} Nat := TEST_go b 3",
    "def TEST_go (b: Fun) (xs: List Nat): {Ask} Nat decreasing xs.length :=
  match xs with
    | [] => ask()
    | [x, ..rest] => (match b with | MkFun NAME => NAME x) + TEST_go b rest
def TEST (b: Fun): {Ask} Nat := TEST_go b [1]",
    "def TEST (b: Fun): {Ask} Nat :=
  let y := match b with | MkFun NAME => NAME 1
  if h: y = 3 then y + ask() else y",
    "def TEST (b: Fun): {Ask} Nat :=
  let y := match b with | MkFun NAME => NAME 1
  given y (byComputing) + ask()",
    "def TEST (b: Fun): {Ask} Nat := given (match b with | MkFun NAME => NAME 1) byComputing + ask()",
    "def TEST (o: Fn a) (x: a): a := match o with | MkFn NAME => NAME x",
    "def TEST (b: Fun): Nat := answer (() => add (match b with | MkFun NAME => NAME 1) (ask()))",
    "def TEST (b: Fun): {Tell} () := tell (match b with | MkFun NAME => NAME 1)",
    "def TEST (b: Fun): {Tell} () :=
  tell (match b with | MkFun NAME => NAME 1)
  tell 2",
    "def TEST (b: Fun): {Ask} Nat := (match b with | MkFun NAME => NAME 1) |> add (ask())",
    "def TEST (b: Fun): {Ask} Nat := match (match b with | MkFun NAME => NAME 1) with
  | 0 => ask()
  | n => n",
    "def TEST (b: Fun): {Ask} Nat := match h: (match b with | MkFun NAME => NAME 1) with
  | 0 => ask()
  | n => n",
];

/// Programs with `NAME` for a bound record whose method performs.
const RECEIVERS: &[&str] = &[
    "def TEST (w: Wrapped): {Ask} Nat := 1 + (match w with | MkWrapped NAME => NAME.go)",
    "def TEST (r: Rec): {Ask} Nat :=
  let x :=
    let NAME := r
    NAME.go
  x + 1",
];

/// Calls of a function that isn't a name, which only elaborating it judges.
const COMPUTED: &[&str] = &[
    "def TEST (c: Bool) (f g: () → {Ask} Nat): {Ask} Nat := 1 + ((if c then f else g) ())",
    "def TEST (c: Bool) (f g: () → {Ask} Nat): {Ask} Nat := add 1 ((if c then f else g) ())",
    "def TEST (c: Bool) (f g: Nat → Nat): {Ask} Nat := ask() + ((if c then f else g) 1)",
];

/// Calls that ask once if they are run, and that can't be judged before they
/// are elaborated: of a bound function whose type isn't read off, of one
/// that an `if` gives, and of one that a function returns. The first is the
/// only one with a `NAME`.
const CALLS: [&str; 3] = [
    "(NAME => NAME()) (pick None r.run)",
    "(if r.size == 1 then r.run else r.run) ()",
    "pick None r.run ()",
];

/// Bodies with one of [`CALLS`] for `CALL`, and how often each asks. Whether
/// `CALL` runs depends only on the place it stands in: not on the name bound
/// in it, nor on whether the declaration is accepted by its first check,
/// which none is that has [`SECOND`] in it.
const ASKS: &[(&str, usize)] = &[
    // Places that take a value of any type: `CALL` stays as written.
    ("let _ := CALL\n  ask()", 1),
    ("let _ := if r.size == 1 then CALL else CALL\n  ask()", 1),
    ("match CALL with | n => ask()", 1),
    ("match ask(), CALL with | _, _ => 1", 1),
    (
        "match ask(), CALL with\n    | 0, _ => 1\n    | _, _ => 2",
        1,
    ),
    ("konst (ask()) (CALL)", 1),
    ("konst (ask()) (konst 1 (CALL))", 1),
    ("konst (ask()) (Some (CALL))", 1),
    ("konst (ask()) [CALL]", 1),
    ("konst (ask()) (CALL, 2)", 1),
    // The same beside a call that is run, in the same expression.
    ("konst2 (ask()) (1 + CALL) (CALL)", 2),
    ("konst2 (ask()) (CALL) (1 + CALL)", 2),
    ("ask() + konst (1 + CALL) (CALL)", 2),
    ("match CALL, 1 + CALL with | _, _ => ask()", 2),
    // Lines, a `let`'s value, a tail.
    ("CALL\n  ask()", 2),
    ("let x := CALL\n  ask()", 2),
    ("let _ := ask()\n  CALL", 2),
    // The end of a branch of one of those.
    ("let x := if r.size == 1 then CALL else CALL\n  ask()", 2),
    ("let x := if r.size == 1 then CALL else 3\n  ask()", 2),
    ("let x: Nat := if r.size == 1 then CALL else 3\n  ask()", 2),
    // The end of a branch or a block in an argument that is run, because
    // something else in it performs.
    ("konst 1 (if ask() == 3 then CALL else 2)", 2),
    ("konst 1 (if ask() == 0 then CALL else 2)", 1),
    ("konst 1 (if ask() == 0 then 2 else CALL)", 2),
    ("konst 1 (if ask() == 3 then CALL else CALL)", 2),
    ("konst 1 (if r.size == 1 then CALL else ask())", 1),
    ("konst 1 (match ask() with | 3 => CALL | n => n)", 2),
    ("konst 1 (let y := ask(); CALL)", 2),
    (
        "konst 1 (let y := ask(); if r.size == 1 then CALL else y)",
        2,
    ),
    ("konst 1 (add (ask()) 2 |> (n => CALL))", 2),
    // One in which nothing else does stays as written.
    ("konst (ask()) (if r.size == 1 then CALL else CALL)", 1),
    // Places that need a value.
    ("ask() + CALL", 2),
    ("add (ask()) (CALL)", 2),
    ("if CALL == 3 then ask() else 2", 2),
    ("(\"${CALL}\").length + ask()", 2),
    ("match CALL with\n    | 0 => 1\n    | n => ask()", 2),
    (
        "match CALL, 1 with\n    | 0, _ => 1\n    | _, _ => ask()",
        2,
    ),
    ("(CALL).max (ask())", 2),
    // Places whose type something beside them says.
    ("same (ask()) (CALL)", 2),
    ("(CALL) |> konst (ask())", 2),
    ("konst (ask()) \"${CALL}\"", 2),
    ("konst (ask()) [1, CALL]", 2),
    ("konst (ask()) (same 1 (CALL))", 2),
    // The same, said after the call (SW-8815).
    ("konst (ask()) [CALL, 1]", 2),
    ("konst (ask()) [CALL, CALL, 1]", 3),
    ("konst (ask()) (same (CALL) 1)", 2),
    ("konst (ask()) [[CALL], [1]]", 2),
    ("konst (ask()) [(CALL, 1), (1, 1)]", 2),
    ("konst (ask()) [Some (CALL), Some 1]", 2),
    ("konst (ask()) (if r.size == 1 then CALL else 1)", 2),
    ("konst (ask()) (if r.size == 0 then CALL else 1)", 1),
    (
        "konst (ask()) (if r.size == 1 then CALL else if r.size == 2 then 1 else CALL)",
        2,
    ),
    ("konst (ask()) (match r.size with | 1 => CALL | n => n)", 2),
    (
        "konst (ask()) (let y := 1; if r.size == 1 then CALL else y)",
        2,
    ),
    // In a literal at the end of a branch, and given back by a function that
    // takes any type (SW-9035).
    (
        "konst (ask()) (if r.size == 1 then [CALL] else [r.size])",
        2,
    ),
    (
        "konst (ask()) (if r.size == 0 then [r.size] else [CALL])",
        2,
    ),
    ("konst (ask()) (if r.size == 1 then [CALL] else [1])", 2),
    ("konst (ask()) (if r.size == 1 then [CALL] else [])", 1),
    (
        "konst (ask()) (if r.size == 1 then Some (CALL) else Some 1)",
        2,
    ),
    (
        "konst (ask()) (match r.size with | 1 => [CALL] | n => [n])",
        2,
    ),
    ("konst (ask()) (if r.size == 0 then [1] else [CALL])", 2),
    (
        "konst (ask()) (match r.size with | 0 => [1] | n => [CALL])",
        2,
    ),
    (
        "let ys := if r.size == 1 then [CALL] else [r.size]\n  konst (ask()) ys",
        2,
    ),
    // The branch before the literal is empty, so says only that it is a list
    // (SW-9054).
    (
        "konst (ask()) (if r.size == 0 then [] else if r.size == 1 then [CALL] else [r.size])",
        2,
    ),
    (
        "konst (ask()) (match r.size with | 0 => [] | 1 => [CALL] | n => [n])",
        2,
    ),
    (
        "konst (ask()) (if r.size == 0 then None else if r.size == 1 then Some (CALL) else Some 5)",
        2,
    ),
    (
        "konst (ask()) (if r.size == 0 then [] else if r.size == 1 then [CALL] else if r.size == 2 then [] else if r.size == 3 then [CALL] else [r.size])",
        2,
    ),
    // The value of a `let` in a block that is part of something else, with
    // the name unused (SW-8151), and where it keeps its value as written.
    (
        "let x := if r.size == 1 then (let y := CALL; 5) else 3\n  ask()",
        2,
    ),
    (
        "let x: Nat := if r.size == 1 then (let y := CALL; 5) else 3\n  ask()",
        2,
    ),
    ("ask() + (let y := CALL; 5)", 2),
    ("konst (ask()) (let y := CALL; 5)", 2),
    ("konst (ask()) (let _ := CALL; 5)", 1),
    // A list or a `Some` that is used for what is in it (SW-8123).
    ("ask() + [CALL].sum", 2),
    (
        "ask() + (match Some (CALL) with | Some n => n | None => 0)",
        2,
    ),
    ("konst (ask()) [konst (CALL) 1, 1]", 2),
    ("konst (ask()) [1, konst (CALL) 1]", 2),
    ("konst (ask()) [konst (CALL) 1]", 1),
];

/// A line that asks once, and that a declaration's first check refuses: an
/// operand that isn't taken to perform.
const SECOND: &str = "let zz := 1 + (if r.size == 1 then r.run else r.run) ()";

/// The codes of the errors in `text` after [`HEADER`].
fn errors(text: &str) -> Vec<&'static str> {
    match Session::new().load("test.sw", &format!("{HEADER}{text}\n")) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => (diagnostics.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect(),
    }
}

/// Checks that every program is accepted with `name` for `NAME`: all in one
/// file, and one by one only to say which aren't.
fn assert_accepted(programs: &[&str], name: &str) {
    let named = |(i, program): (usize, &&str)| {
        (program.replace("NAME", name)).replace("TEST", &format!("test{i}"))
    };
    let programs: Vec<String> = programs.iter().enumerate().map(named).collect();
    let all = errors(&programs.join("\n\n"));
    if all.is_empty() {
        return;
    }
    let refused: Vec<String> = (programs.iter())
        .map(|program| (errors(program), program))
        .filter(|(errors, _)| !errors.is_empty())
        .map(|(errors, program)| format!("{errors:?}\n{program}"))
        .collect();
    panic!(
        "with `{name}`, together: {all:?}\n\n{}",
        refused.join("\n\n")
    );
}

#[test]
fn a_bound_function_that_performs_is_run_whatever_its_name() {
    for name in NAMES {
        assert_accepted(PERFORMING, name);
    }
}

#[test]
fn a_bound_function_that_performs_nothing_is_called_whatever_its_name() {
    for name in NAMES {
        assert_accepted(PURE, name);
    }
}

#[test]
fn a_bound_receiver_has_a_method_that_performs() {
    for name in ["gone", "zork"] {
        assert_accepted(RECEIVERS, name);
    }
}

#[test]
fn a_computed_function_is_run_in_an_operand() {
    assert_accepted(COMPUTED, "zork");
}

/// Parts whose plain way fails, and which are right once run, by an
/// argument's type or by what a lambda's variable is: such an error isn't one
/// that a run can't avoid (`unavoidable.rs`, SW-8725).
const RIGHT_WHEN_RUN: &[&str] = &[
    // An argument of another type, before it is run.
    "xs.take (CALL)",
    "idl [CALL, 1]",
    "orNone (Some (CALL))",
    "xs.take n",
    "n.min 2 |> xs.take",
    // The function, before it is run.
    "((if c then taker else taker) ()) 2",
    "((k: Nat → List Nat) => k 2) ((if c then taker else taker) ())",
    // A lambda's variable, a computation before the list is run.
    "([CALL, CALL].map (x => x.max 1)).reverse",
    "(((if c then lists else lists) ()).map (x => x.length)).reverse",
    "((xs.map asks).map (x => x.max 1)).reverse",
    "((xs.map (if c then asks else asks)).map (x => x.max 1)).reverse",
    "(xs.map (x => (CALL).max x)).reverse",
    "(xs.map (x => x.max n)).reverse",
];

#[test]
fn a_part_that_is_right_when_run_is_run_however_deep() {
    let mut programs = Vec::new();
    for part in RIGHT_WHEN_RUN {
        let part = part.replace("CALL", "(if c then helper else helper) ()");
        for (before, after) in [
            ("", ""),
            ("(if c then idl else idl) ((if c then idl else idl) (", "))"),
            ("((q: Nat) => ((q: Nat) => ", ") 1) 1"),
            ("idl (if c then xs else idl (if c then xs else ", "))"),
            ("(xs.flatMap (q => ", ")).reverse"),
        ] {
            programs.push(format!(
                "def idl (ys: List Nat): List Nat := ys
def orNone (o: Option Nat): List Nat := match o with | Some x => [x] | None => []
def lists(): {{Ask}} List (List Nat) := [[ask()]]
def asks (n: Nat): {{Ask}} Nat := ask() + n
def taker(): {{Ask}} (Nat → List Nat) :=
  let n := ask()
  k => [n, k]
def TEST (c: Bool) (xs: List Nat): {{Ask}} List Nat :=
  let n := (if c then helper else helper) ()
  {before}{part}{after}"
            ));
        }
    }
    let names = ["idl", "orNone", "lists", "asks", "taker"];
    let programs: Vec<String> = (programs.iter())
        .map(|p| {
            names
                .iter()
                .fold(p.clone(), |p, n| p.replace(n, &format!("TEST_{n}")))
        })
        .collect();
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    assert_accepted(&programs, "zork");
}

/// [`ASKS`] for `call`, each body alone and after [`SECOND`]: a function, and
/// a theorem that says how often it asks.
fn asking(call: &str) -> Vec<String> {
    let mut programs = Vec::new();
    for (body, asks) in ASKS {
        let body = body.replace("CALL", call);
        for (before, asks) in [(String::new(), *asks), (format!("{SECOND}\n  "), asks + 1)] {
            programs.push(format!(
                "def TEST (r: Rec): {{Ask}} Nat :=\n  {before}{body}\n\n\
                 theorem TESTAsks: asked (() => TEST gone) = {asks} := byComputing"
            ));
        }
    }
    programs
}

/// [`assert_accepted`] for [`asking`]'s programs.
fn assert_asks(call: &str, name: &str) {
    let programs = asking(call);
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    assert_accepted(&programs, name);
}

#[test]
fn a_bound_call_runs_by_the_place_it_is_in_whatever_its_name() {
    for name in NAMES {
        assert_asks(CALLS[0], name);
    }
}

#[test]
fn a_computed_call_runs_by_the_place_it_is_in() {
    for call in &CALLS[1..] {
        assert_asks(call, "zork");
    }
}

/// The branch `[f x]` may come after many that say only that they are lists:
/// each `[] else if` before it doubled the steps, since the `if` after it was
/// checked as plain code and run in both the plain check and the run of the one
/// around it (SW-9071). Ten took 1.5 s, and sixteen ran out.
#[test]
fn empty_branches_before_a_computed_call_take_even_steps() {
    let steps = |empty: usize| {
        let branches: String = (0..empty)
            .map(|n| format!("if n == {n} then [] else "))
            .collect();
        let call = "(if n == 0 then helper else helper) ()";
        let text = format!(
            "{HEADER}\ndef dropped (value: a): () := ()\n\ndef chain (n: Nat): {{Ask}} () :=\n  \
             dropped ({branches}if n == {empty} then [{call}] else [n])\n  helper()\n  ()\n"
        );
        let mut session = Session::with_test_library();
        let mut load = |text: &str| {
            let before = session.elab.kernel.machine.budget.total_work();
            let mark = session.mark();
            let errors = session.load("test.sw", text).err().unwrap_or_default();
            let refused = errors.iter().any(|d| d.severity == Severity::Error);
            assert!(!refused, "{errors:#?}\n{text}");
            session.rewind(&mark);
            session.elab.kernel.machine.budget.total_work() - before
        };
        // Once unmeasured: what the program needs of the library is loaded by
        // the first load in the process, and read from its cache after.
        load(&text);
        load(&text)
    };
    let (none, five, ten) = (steps(0), steps(5), steps(10));
    println!("{none} steps with no empty branch, {five} with five, {ten} with ten");
    let (first, second) = (five.saturating_sub(none), ten.saturating_sub(five));
    assert!(
        second < 5 * first,
        "five empty branches add {first} steps, and five more {second}"
    );
}

/// An unrun call of an ability the function doesn't have changes nothing for
/// the one before it.
#[test]
fn an_unrun_call_that_could_not_run_leaves_the_others_unrun() {
    assert_accepted(
        &["def TEST (r: Rec): {Ask} Nat :=
  let _ := (if r.size == 1 then r.run else r.run) ()
  let _ := (if r.size == 1 then tell else tell) 1
  ask()

theorem TESTAsks: asked (() => TEST gone) = 1 := byComputing"],
        "zork",
    );
}

/// The second parameter's type is the first's, `a`, which the argument run
/// first doesn't stand for.
#[test]
fn a_list_goes_to_a_parameter_whose_type_an_earlier_one_says() {
    assert_accepted(
        &[
            "def TEST_to (x: a) (xs: List a): List a := [x, ..xs]
def TEST: {Ask} List Nat := TEST_to (ask()) [ask()]
theorem TESTAsks: asked (() => TEST) = 2 := byComputing",
            "def TEST_to (x: a) (xs: List a): List a := [x, ..xs]
def TEST (r: Rec): {Ask} List Nat := TEST_to (ask()) [1 + (if r.size == 1 then r.run else r.run) ()]
theorem TESTAsks: asked (() => TEST gone) = 2 := byComputing",
        ],
        "zork",
    );
}

/// The errors in `text` after [`HEADER`]: each one's code, message, labels'
/// texts and notes, but not the places.
fn told(text: &str) -> Vec<String> {
    match Session::new().load("test.sw", &format!("{HEADER}{text}\n")) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => (diagnostics.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(|d| {
                let labels: Vec<&str> = d.labels.iter().map(|l| l.message.as_str()).collect();
                format!("{} {} {labels:?} {:?}", d.code, d.message, d.notes)
            })
            .collect(),
    }
}

/// Mistakes in what is done with the list that `CALL` gives in the row `ROW`,
/// or beside it.
const MISTAKES: &[&str] = &[
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat := CALL.take \"a\"",
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat := CALL.tak 1",
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat := CALL.tak",
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat := CALL.take 1 2",
    "def TEST (g: () → {ROW} List Nat): {ROW} Nat := CALL.take 1",
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat := CALL.reverse.tak 1",
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat := [1] ++ CALL.take \"a\"",
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat :=
  let y := CALL.tak 1
  y",
    "def TEST (g: () → {ROW} List Nat): {ROW} List Nat :=
  let y := CALL.take 1
  let z: Nat := \"a\"
  y",
    "def TEST (g: () → {ROW} List Nat) (b: Bool): {ROW} List Nat := match b with
  | True => (g ()).take \"a\"
  | False => CALL.tak 1",
];

/// An ability, alone and with a variable; a variable alone, and
/// nontermination, whose computations have other types than `Effect.Comp`.
const ROWS: &[&str] = &["Ask", "Ask | e", "e", "Partial"];

/// A mistake after a call that can't be judged is told as after one that can,
/// about what the call gives. The declaration's first check takes the call to
/// perform nothing, and looks for the field on the computation (SW-8734).
#[test]
fn a_mistake_after_a_computed_call_is_told_as_after_a_plain_one() {
    let with = |call: &str| {
        let mut programs = String::new();
        for (i, row) in ROWS.iter().enumerate() {
            for (j, mistake) in MISTAKES.iter().enumerate() {
                let mistake = mistake.replace("ROW", row).replace("CALL", call);
                programs.push_str(&mistake.replace("TEST", &format!("test{i}x{j}")));
                programs.push_str("\n\n");
            }
        }
        told(&programs)
    };
    let plain = with("(g ())");
    // The last has one in each arm.
    assert_eq!(plain.len(), ROWS.len() * (MISTAKES.len() + 1), "{plain:#?}");
    let computed = with("((pick (Some g) g) ())");
    for (computed, plain) in computed.iter().zip(&plain) {
        assert_eq!(computed, plain);
    }
    assert_eq!(computed.len(), plain.len(), "{computed:#?}");
}

/// What is done with the number that `CALL` gives, where a computation won't
/// do: each is right once the call is run.
const USES: &[&str] = &[
    "xs.filter (v => CALL == v)",
    "xs.filter (v => CALL != v)",
    "xs.filter (v => CALL < v)",
    "(if CALL == 1 then xs else [])",
    "(match CALL with | 0 => xs | _ => [])",
];

/// The one mistake of a program that has a use of a call too: each a list of
/// numbers but for that.
const BESIDE: &[&str] = &[
    "xs.tak 1",
    "(xs.take \"a\")",
    "(\"a\": List Nat)",
    "[1, \"a\"]",
    "(xs.take 1 2)",
    "(xs.map (z => z.nope))",
    "(if xs.length then xs else xs)",
    "nosuch",
];

/// Where the two stand: `USE` before `BAD`, and after.
const PLACES: &[&str] = &[
    "two (USE) (BAD)",
    "two (BAD) (USE)",
    "
  let a: List Nat := USE
  let b: List Nat := BAD
  two a b",
];

/// A comparison of a computation that the first check took as a value isn't
/// reported where running it leaves another mistake (SW-8762).
#[test]
fn a_mistake_beside_a_comparison_of_a_computed_call_is_the_one_told() {
    let with = |call: &str, beside: &[&str]| {
        let mut programs = "def two (x y: List Nat): Nat := x.length + y.length\n\n".to_string();
        for (i, used) in USES.iter().enumerate() {
            for (j, place) in PLACES.iter().enumerate() {
                for (k, bad) in beside.iter().enumerate() {
                    let body = place.replace("USE", used).replace("BAD", bad);
                    programs.push_str(&format!(
                        "def test{i}x{j}x{k} (g: () → {{Ask}} Nat) (xs: List Nat): {{Ask}} Nat := {}\n\n",
                        body.replace("CALL", call)
                    ));
                }
            }
        }
        told(&programs)
    };
    let (plain, computed) = ("(g ())", "((pick (Some g) g) ())");
    assert_eq!(with(computed, &["xs"]), Vec::<String>::new());
    let expected = with(plain, BESIDE);
    assert_eq!(expected.len(), USES.len() * PLACES.len() * BESIDE.len());
    let told = with(computed, BESIDE);
    for (told, expected) in told.iter().zip(&expected) {
        assert_eq!(told, expected);
    }
    assert_eq!(told.len(), expected.len(), "{told:#?}");
}

/// A comparison that nothing runs is told as it was.
#[test]
fn a_comparison_of_an_unrun_computation_alone_is_told() {
    let told = told(
        "def test0 (g: () → {Ask} Nat): {Ask} Bool :=
  let v := (1, (pick (Some g) g) ())
  v == v",
    );
    assert_eq!(told.len(), 1, "{told:#?}");
    assert!(
        told[0].contains("no `DecEq` instance for `{Ask} Nat`"),
        "{told:#?}"
    );
}

/// A computation left as written, in a place that takes any type, has no
/// field: the error is about its result, and says so where that has one.
#[test]
fn a_field_of_an_unrun_computation_is_looked_for_on_its_result() {
    let mut programs = String::new();
    for (i, row) in ROWS.iter().enumerate() {
        for field in ["tak", "take"] {
            programs.push_str(&format!(
                "def {field}{i} (g: () → {{{row}}} List Nat): {{{row}}} List Nat :=
  let v := (1, (pick (Some g) g) ())
  v.snd.{field} 1

"
            ));
        }
    }
    let told = told(&programs);
    assert_eq!(told.len(), 2 * ROWS.len(), "{told:#?}");
    for of_a_row in told.chunks(2) {
        assert!(
            of_a_row[0].contains("`List` has no field or function `tak`"),
            "{told:#?}"
        );
        assert!(
            of_a_row[1].contains("`v.snd` is a computation that hasn't been run"),
            "{told:#?}"
        );
    }
}

/// An `Effect.Comp` of operations that are no ability's isn't a computation
/// that code can run: it has that type's fields, and no others.
#[test]
fn a_tree_of_other_operations_keeps_its_own_fields() {
    let told = told(
        "type Op = | Get

def Op.Result (op: Op): Type := Nat

def atLeast (c: Effect.Comp Op Op.Result Nat) (f: Nat → Nat): Nat :=
  let one := (if True then f else f) 1
  c.nope one

def second (c: Effect.Comp Op Op.Result Nat) (f: Nat → Nat): Nat :=
  let v := (1, c)
  v.snd.nope ((if True then f else f) 1)",
    );
    assert_eq!(told.len(), 2, "{told:#?}");
    for e in &told {
        assert!(
            e.contains("`Effect.Comp` has no field or function `nope`"),
            "{told:#?}"
        );
    }
}

/// A declaration whose second check is a tactic's, not a call's.
#[test]
fn a_call_stays_unrun_where_a_tactic_needs_the_second_check() {
    assert_accepted(
        &[
            "def TEST (r: Rec) (n: Nat) (p: Nat → Bool) (h: ¬(p n = True))
    (rule: p n = False → n ≤ 6): {Ask} Nat :=
  let _ := (if r.size == 1 then r.run else r.run) ()
  let small: n ≤ 6 := byFacts
  ask()

theorem TESTAsks ∀ (n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6):
    asked (() => TEST gone n p h rule) = 1 :=
  byComputing",
        ],
        "zork",
    );
}
