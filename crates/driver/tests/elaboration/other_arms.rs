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
