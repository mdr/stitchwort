//! Every arm that is wrong by itself is reported at once, each once, though
//! the try that found them was undone (SW-8823); and no arm that another way of
//! checking got past. `n.nope` ends the search for another way at once, as a
//! signature says what `n` is (SW-8849); the arms before and after it are
//! told all the same.

use stitchwort_driver::driver::Session;

const STACK: usize = 64 << 20;

/// The lines of `body`, put after the declarations below, that have an error,
/// in the order reported. An arm that is wrong ends in `-- wrong`.
fn lines(body: &str) -> Vec<String> {
    let source = format!(
        "import Std (List, Nat, Text)\n\n\
         ability Ask where\n  ask: () → {{Ask}} Nat\n\n\
         def twice (n: Nat): {{Ask}} Nat := Ask.ask () + n\n\n{body}\n"
    );
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let errors = (Session::for_stack(STACK).load("other_arms.sw", &source))
                .err()
                .unwrap_or_default();
            for e in &errors {
                let ran_out = e.notes.iter().any(|n| n.contains("ran out"));
                assert!(!ran_out, "nothing here runs out: {e:?}");
            }
            let line = |at: u32| {
                let before = &source[..at as usize];
                source.lines().nth(before.matches('\n').count()).unwrap()
            };
            (errors.iter())
                .map(|e| line(e.primary_span().unwrap().start).trim().to_string())
                .collect()
        })
        .unwrap()
        .join()
        .unwrap()
}

/// `body` has an error at each line that ends in `-- wrong`, and no other.
fn each_wrong_arm_once(body: &str) {
    let mut found = lines(body);
    found.sort();
    let mut wrong: Vec<String> = (body.lines().map(str::trim))
        .filter(|line| line.ends_with("-- wrong"))
        .map(str::to_string)
        .collect();
    wrong.sort();
    assert_eq!(found, wrong, "{body}");
}

/// The argument of a call that can't be judged before it is elaborated: it is
/// checked in both checks, plainly and run, and each is undone.
#[test]
fn of_an_argument_checked_in_several_ways() {
    each_wrong_arm_once(
        "def choose (c: Bool) (f: Nat → Nat) (n: Nat): Nat :=
  (if c then f else f) (match n with
    | 0 => n + \"a\" -- wrong
    | 1 => 7
    | 2 => n.nope -- wrong
    | _ => \"b\") -- wrong",
    );
}

/// Where one names something unknown, which ends the search for the function a
/// dot call is of.
#[test]
fn of_a_receiver_beside_an_unknown_name() {
    each_wrong_arm_once(
        "def larger (f: Nat → Nat) (n: Nat): Nat :=
  (f (match n + 1 with
    | 0 => n + \"a\" -- wrong
    | 1 => nothing -- wrong
    | _ => n)).max 3",
    );
}

/// In a `match` inside an arm of another.
#[test]
fn of_nested_matches() {
    each_wrong_arm_once(
        "def nested (c: Bool) (f: Nat → Nat) (n m: Nat): Nat :=
  match n with
    | 0 => \"zero\" -- wrong
    | 1 => (if c then f else f) (match m with
      | 0 => \"a\" -- wrong
      | _ => \"b\") -- wrong
    | _ => m + \"c\" -- wrong",
    );
}

/// The same beside an unknown name, which is certain, so that nothing is run.
#[test]
fn not_an_arm_that_was_not_run_beside_a_certain_error() {
    each_wrong_arm_once(
        "def asked (c: Bool) (n: Nat): {Ask} Nat :=
  match n with
    | 0 => nothing -- wrong
    | 1 => ((if c then twice else twice) 2).max n
    | 2 => n + \"a\" -- wrong
    | _ => n",
    );
}

/// The arms that aren't marked fail in the first check, which leaves the calls
/// in them as written, and pass once they are run.
#[test]
fn not_an_arm_that_is_right_once_it_is_run() {
    each_wrong_arm_once(
        "def asked (c: Bool) (n: Nat): {Ask} Nat :=
  let y := (if c then twice else twice) n
  (if c then twice else twice) (match y with
    | 0 => n.nope -- wrong
    | 1 => ((if c then twice else twice) 2).max y
    | _ => match (if c then twice else twice) y with
      | 0 => y
      | _ => y + 1)",
    );
}

/// The branches of an `if`, which stops at the first wrong one: the other is
/// checked once the definition has failed (SW-8899). `n.nope` ends the search,
/// `n + "a"` doesn't.
#[test]
fn of_both_branches_of_an_if() {
    each_wrong_arm_once(
        "def both (c: Bool) (n: Nat): Nat :=
  if c
    then n + \"a\" -- wrong
    else if h: n < 3
      then n.nope -- wrong
      else \"b\" -- wrong

def inside (c: Bool) (f: Nat → Nat) (n: Nat): Nat :=
  (if c then f else f) (match n with
    | 0 => \"zero\" -- wrong
    | _ => if c
      then 3
      else \"b\") -- wrong

def value (n: Nat): Nat :=
  let y := if n < 2
    then n.nope -- wrong
    else n + \"a\" -- wrong
  y

def receiver (c: Bool) (xs: List Nat): Nat :=
  if c
    then (xs.map (x => x.nope)).length -- wrong
    else \"b\" -- wrong

theorem same (n: Nat): n = n :=
  if n < 3
    then n -- wrong
    else \"b\" -- wrong",
    );
}

/// The arms below a guarded one are the `else` of its guard.
#[test]
fn of_the_arms_below_a_guard() {
    each_wrong_arm_once(
        "def guarded (n: Nat): Nat :=
  match n with
    | k if k < 3 => \"a\" -- wrong
    | k if k < 5 => k + 1
    | k if k < 7 => k.nope -- wrong
    | _ => n + \"b\" -- wrong",
    );
}

/// The other branch is right: by itself, once it is run, with the fact of a
/// plain test, or once the first says what its type is.
#[test]
fn not_a_right_branch_of_an_if() {
    each_wrong_arm_once(
        "def plain (c: Bool) (n: Nat): Nat :=
  if c
    then \"a\" -- wrong
    else n

def asked (c: Bool) (n: Nat): {Ask} Nat :=
  if c
    then \"a\" -- wrong
    else ((if c then twice else twice) 2).max n

def after (c: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  match n with
    | 0 => if c
      then \"a\" -- wrong
      else twice n
    | k if k < 3 => match n with
      | k if k < 3 => 1 + (n + \"b\") -- wrong
      | _ => f ((if c then twice else twice) 1 + 1)
    | _ => 1

def fact (xs: List Nat) (n: Nat): Nat :=
  if n != 0 && True
    then n.nope -- wrong
    else if n == 0
      then 1
      else 10 / n

def typed (c: Bool) (n: Nat): Nat :=
  let g := if c
    then ((k: Nat) => k.nope) -- wrong
    else (k => k.max 2)
  g n",
    );
}

/// Beside an unknown name nothing is run: a sum with a call that wasn't, or
/// the call as an argument, may be right (SW-8904).
#[test]
fn not_a_sum_that_was_not_run_beside_a_certain_error() {
    each_wrong_arm_once(
        "def asked (c: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  match n with
    | 0 => nothing -- wrong
    | 1 => (if c then twice else twice) 1 + 1
    | 2 => f ((if c then twice else twice) 1)
    | 3 => n + \"a\" -- wrong
    | 4 => (if c then twice else twice) 1 |> f
    | 5 => if (if c then twice else twice) 1 < 3
      then 1
      else 2
    | _ => n",
    );
}

/// With no type expected of it, a `match` has the type that its first arm
/// gives it, here a wrong one, and the others are then compared with that. A
/// way that knows the type, and one that runs the last arm, find nothing wrong
/// with it (SW-8900).
#[test]
fn not_an_arm_compared_with_the_type_of_a_wrong_one() {
    each_wrong_arm_once(
        "def run (h: () → {e} Nat): {e} Nat := h ()

def given (h: Nat → {e} Nat): {e} Nat := h 2

def plainly (c: Bool) (f: Nat → Nat) (n: Nat): Nat :=
  f (match n with
    | 0 => \"a\" -- wrong
    | 1 => (if c then given else given) (x => x + 1)
    | _ => given (x => x + 1))

def below (c: Bool) (f: Nat → Nat) (n: Nat): Nat :=
  f (match n with
    | 0 => if c
      then \"a\" -- wrong
      else (run (() => (if c then f else f) n)).max 2
    | _ => f ((if c then run else run) (() => n)))",
    );
}

/// A wrong condition or guard hid its branches, and the arms below it
/// (SW-8920).
#[test]
fn of_what_is_behind_a_wrong_condition() {
    each_wrong_arm_once(
        "def nested (n: Nat): Nat :=
  if n.nope -- wrong
    then n + \"a\" -- wrong
    else if n < \"a\" -- wrong
      then 1
      else match n with
        | k if k.nope => 2 -- wrong
        | 0 => n + \"b\" -- wrong
        | _ => 3",
    );
    each_wrong_arm_once(
        "def performing (n: Nat): {Ask} Nat :=
  if Ask.ask () < \"a\" -- wrong
    then twice n
    else n + \"b\" -- wrong",
    );
}

/// What fails for want of a run, where the condition's error ends the search
/// before anything is run, isn't told; what is wrong beside it is.
#[test]
fn not_a_branch_that_was_not_run_behind_a_wrong_condition() {
    each_wrong_arm_once(
        "def sum (c: Bool) (n: Nat): {Ask} Nat :=
  if n < \"a\" -- wrong
    then 1 + (n + (if c then twice else twice) 2)
    else match n + 1 with
      | 0 => n.nope -- wrong
      | _ => match (if c then twice else twice) n with
        | 0 => 1
        | _ => n",
    );
}

/// An arm that awaits a run hid the arms below its guard, where the search ends
/// before it is run.
#[test]
fn of_the_arms_below_one_that_was_not_run() {
    each_wrong_arm_once(
        "def below (c: Bool) (n: Nat): {Ask} Nat :=
  match n with
    | 0 => n.nope -- wrong
    | k if k < 3 => match (if c then twice else twice) n with
        | 0 => 1
        | _ => 2
    | k if k < 5 => k + \"a\" -- wrong
    | _ => n + \"b\" -- wrong",
    );
}

/// The lines below a wrong `let`, and below a wrong line run for its effects
/// (SW-8932).
#[test]
fn of_the_lines_below_a_wrong_one() {
    each_wrong_arm_once(
        "def below (n: Nat): Nat :=
  let a: Nat := n.nope -- wrong
  let b := a + 1
  let c := a + \"x\" -- wrong
  match a with
    | 0 => nothing -- wrong
    | k => if a < k then k + \"b\" else 4 -- wrong

def called (n: Nat) (xs: List Nat): Nat :=
  let a := xs.take \"a\" -- wrong
  let b := a.length
  let c := a.nope -- wrong
  if b < 3 then b + \"x\" else 4 -- wrong",
    );
    each_wrong_arm_once(
        "def performing (n: Nat): {Ask} Nat :=
  let a := twice \"a\" -- wrong
  let b := twice a
  twice nothing -- wrong
  let c := twice b
  c + \"a\" -- wrong",
    );
}

/// What hangs on the value or the type that isn't known isn't told, nor what
/// a call that wasn't run gives.
#[test]
fn not_a_right_line_below_a_wrong_one() {
    each_wrong_arm_once(
        "def untyped (n: Nat): Nat :=
  let a := n + \"a\" -- wrong
  let b := a.whatever
  if a then b 2 else b.other

def ofValue (n: Nat): Nat :=
  let a: Nat := n.nope -- wrong
  let p: a = 3 := byComputing
  if a = 3 then n else a

def asked (c: Bool) (f: Nat → Nat) (n: Nat): {Ask} Nat :=
  let a := f \"a\" -- wrong
  f (let b := f \"b\"; -- wrong
    f ((if c then twice else twice) a))",
    );
}

/// An `if` line's condition hid its branch and the lines below, and so did a
/// wrong branch.
#[test]
fn of_the_lines_below_a_wrong_if_line() {
    each_wrong_arm_once(
        "def lines (n: Nat): {Ask} Nat :=
  if n.nope then () -- wrong
  if twice n < 3 then 5 -- wrong
  if n < 3 then ()
  n + \"a\" -- wrong",
    );
}

/// A guard on what a computation that wasn't run gives (SW-8933).
#[test]
fn not_a_guard_on_what_was_not_run() {
    each_wrong_arm_once(
        "def guarded (c: Bool) (f: Nat → Nat) (xs: List Nat) (n: Nat): {Ask} Nat :=
  f (match (if c then twice else twice) n with
    | 0 => match (if c then twice else twice) n with
      | k if k < 3 => 1
      | _ => nothing -- wrong
    | _ => xs) -- wrong",
    );
}
