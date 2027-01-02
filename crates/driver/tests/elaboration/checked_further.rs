//! What fails with a note left that a `byFacts` or an `arithmetic` had more
//! to try is checked once more, with each that fails trying further
//! (`Elaborator::checked_further`, `checked_further` in
//! `STITCHWORT_RETRY_METRICS`; SW-8340, SW-8311). What checks never is.

use stitchwort_core::Limits;
use stitchwort_driver::driver::Session;

use crate::diagnostics::error_codes;

/// Stack for the thread the source is checked on, so that a debug build has
/// room as a release build does.
const STACK: usize = 64 << 20;

/// Loads `source` in a fresh session on a thread of its own: its error
/// codes, and what the further checks came to.
fn load(source: &str) -> (Vec<&'static str>, Vec<String>) {
    load_within(Limits::default().work, source)
}

/// [`load`], each declaration within `work` steps.
fn load_within(work: u64, source: &str) -> (Vec<&'static str>, Vec<String>) {
    let (errors, lines) = load_collecting(work, source);
    let further = (lines.iter())
        .filter_map(|l| l.strip_prefix("retry checked_further: "))
        .map(str::to_string)
        .collect();
    (errors, further)
}

/// [`load_within`], with every line the metrics collected.
fn load_collecting(work: u64, source: &str) -> (Vec<&'static str>, Vec<String>) {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            session.elab.options.limits.work = work;
            stitchwort_elab::metrics::start_collecting();
            let loaded = session.load("test.sw", &source);
            let lines = stitchwort_elab::metrics::finish_collecting();
            let errors = loaded.err().unwrap_or_default();
            (error_codes(&errors), lines)
        })
        .unwrap()
        .join()
        .unwrap()
}

/// `n ≤ 6` follows by `rule`, once `h` is read as `p n = False`, and from
/// nothing else.
const FACTS: &str = "(n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6)";

const OUT: &str = "type Out (n: Nat) = | A (k: Nat) (ok: n ≤ 6) | B (first: n ≤ 6 ∨ 6 < n)\n\n\
    theorem same ∀ (n: Nat): (7 <= n) = (7 <= n) := byComputing\n\n";

/// Its `byFacts` fails until the arms are checked again with the equation
/// `n <= 6`.
const ARMS: &str = "match 7 <= n with\n    | False => A 1 (byFacts)\n    \
    | True => B (cases then (same n))";

#[test]
fn a_body_that_checks_is_checked_once() {
    let (errors, further) = load(&format!(
        "{OUT}def noted {FACTS}: Out n := {ARMS}\n\n\
         theorem plain ∀ (a b: Prop) (h: a ∧ b): b := byFacts\n"
    ));
    assert_eq!((errors, further), (vec![], vec![]));
}

#[test]
fn a_body_or_a_statement_that_fails_is_checked_once_more() {
    let (errors, further) = load(&format!(
        "theorem body ∀ {FACTS}: n ≤ 6 := byFacts\n\n\
         def at (n: Nat) (ok: n ≤ 6): Nat := n\n\n\
         theorem statement ∀ {FACTS}: at n (byFacts) = n := byComputing\n"
    ));
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued", "fired", "rescued"]);
}

#[test]
fn the_first_errors_are_reported_when_both_checks_fail() {
    let (errors, further) = load(&format!(
        "theorem both ∀ {FACTS}: n ≤ 5 ∧ n ≤ 6 := byFacts\n"
    ));
    assert_eq!(errors, ["E-FACTS"]);
    assert_eq!(further, ["fired", "failed again"]);
}

/// `waits` and `broken` with it wait for `table`, so no other way is looked for
/// to check them (SW-9308). Where the error is `broken`'s own, `waits` may check
/// with nothing but its type, and is given a second check.
#[test]
fn what_waits_for_a_declaration_with_an_error_is_checked_once() {
    let waits = |broken: &str| {
        load(&format!(
            "import Std (Bool, Fail, Nat, Option)\n\n\
             def whole (by n: Nat): {{Fail}} Nat := Option.orFail (Some (by * n)) \"none\"\n\n\
             def table: Nonsense := 3\n\n\
             def broken (n: Nat): Nat := {broken}\n\n\
             def waits (u: ()): {{Fail}} Nat :=\n  \
             let n: Nat := (if True then whole else whole) 3 4\n  \
             let p: broken 2 = 3 := byComputing\n  n\n"
        ))
    };
    let (errors, further) = waits("table + n");
    assert_eq!(errors, ["E-UNKNOWN-NAME"]);
    assert_eq!(further, [""; 0]);
    let (errors, further) = waits("\"text\"");
    assert_eq!(errors, ["E-UNKNOWN-NAME", "E-TYPE-MISMATCH"]);
    assert!(further.contains(&"fired".to_string()), "{further:?}");
}

/// A call of a function with an error is an unknown program to `cases`, which
/// splits it without end: 32 million steps. Nothing it proves of one is accepted,
/// so it has one try, which stops early (SW-9318). What is written after one that
/// closes its goal is still checked.
#[test]
fn cases_tries_once_on_what_has_an_error() {
    let source = "import Std (Effect, Nat, State)\n\n\
        def table: Nonsense := 3\n\n\
        def step (n: Nat): {State Nat} Nat :=\n  \
        let before := State.get ()\n  before + table + n\n\n\
        theorem small ∀ (n: Nat): Effect.Always (m => m < 9) (step n) := cases\n\n\
        theorem after ∀ (n: Nat): step n = step n :=\n  \
        let same: step n = step n := cases\n  missing same\n";
    let (errors, steps) = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            // So that the library's files aren't counted.
            let library = "import Std (Effect, State)\n\n\
                theorem kept ∀ (n: Nat): Effect.Always (m => m = n) (State.runPure n n) := cases\n";
            let _ = session.load("library.sw", library);
            let before = session.elab.kernel.machine.budget.total_work();
            let errors = session.load("test.sw", source).err().unwrap_or_default();
            let steps = session.elab.kernel.machine.budget.total_work() - before;
            (error_codes(&errors), steps)
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(errors, ["E-UNKNOWN-NAME", "E-UNKNOWN-NAME"]);
    assert!(steps < 15_000_000, "{steps} steps");
}

/// The first check stops at the `byFacts`, which the second closes: the
/// error is what else is wrong.
#[test]
fn an_error_the_second_check_gets_to_is_the_one_reported() {
    let (errors, further) = load(&format!(
        "theorem later ∀ {FACTS}: n ≤ 6 ∧ 1 = 2 :=\n  \
         let small: n ≤ 6 := byFacts\n  (small, byComputing)\n"
    ));
    assert_eq!(errors, ["E-REFL"]);
    assert_eq!(further, ["fired", "failed again"]);
}

/// What was made without a further search may be what is wrong, so all is
/// made again; the error is still the first check's. The look for mistakes below
/// the wrong `let` (`both_branches.rs`) then does the same.
#[test]
fn an_error_elsewhere_is_a_reason_too() {
    let (errors, further) = load(&format!(
        "{OUT}def noted {FACTS}: Out n :=\n  let out: Out n := {ARMS}\n  \
         let wrong: 1 = 2 := byComputing\n  out\n"
    ));
    assert_eq!(errors, ["E-REFL"]);
    assert_eq!(further, ["fired", "failed again", "fired", "failed again"]);
}

/// Each case is checked with the same `byFacts`: the one that needs a further
/// search leaves its note, whichever comes first.
#[test]
fn a_note_outlasts_a_success_at_the_same_place() {
    let (errors, further) = load(
        "theorem before ∀ (n: Nat) (p: Nat → Bool) (q: Prop) (h: ¬(p n = True) ∨ q)\n    \
         (one: q → n ≤ 6) (rule: p n = False → n ≤ 6): n ≤ 6 :=\n  cases h then byFacts\n\n\
         theorem after ∀ (n: Nat) (p: Nat → Bool) (q: Prop) (h: q ∨ ¬(p n = True))\n    \
         (one: q → n ≤ 6) (rule: p n = False → n ≤ 6): n ≤ 6 :=\n  cases h then byFacts\n",
    );
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued", "fired", "rescued"]);
}

/// Each part of a type's declaration: its header, and then its constructors.
#[test]
fn a_type_declaration_is_checked_once_more_too() {
    let (errors, further) = load(&format!(
        "def at (n: Nat) (ok: n ≤ 6): Nat := n\n\n\
         type Header {FACTS} (is: at n (byFacts) = n) = | Any\n\n\
         type Field {FACTS} = {{ is: at n (byFacts) = n }}\n\n\
         type Refused {FACTS} = {{ is: at n (byFacts) = n, no: at n (byFacts [n]) = 1 2 }}\n\n\
         type Plain (n: Nat) (ok: n ≤ 6) = {{ is: at n (byFacts) = n }}\n"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(
        further,
        [
            "fired",
            "rescued",
            "fired",
            "rescued",
            "fired",
            "failed again"
        ]
    );
}

/// `count n` takes about 27 steps for each of `n`.
const COUNT: &str = "def count: (n: Nat) → Nat\n  | Zero => 0\n  | Succ n => Succ (count n)\n\n";

/// The first check stops at the `byFacts`, early, so the second isn't held to
/// what the first cost: what follows takes 26 million steps, in the last also
/// between two of them.
#[test]
fn what_follows_a_by_facts_that_closes_may_cost_any_amount() {
    let (errors, further) = load(&format!(
        "{COUNT}theorem costly ∀ {FACTS}: n ≤ 6 ∧ count 1000000 = 1000000 :=\n  \
         let small: n ≤ 6 := byFacts\n  (small, byComputing)\n\n\
         theorem arms ∀ {FACTS} (c: Bool): n ≤ 6 ∧ count 500000 = 500000 :=\n  \
         match c with\n    \
         | True =>\n      let small: n ≤ 6 := byFacts\n      (small, byComputing)\n    \
         | False =>\n      let small: n ≤ 6 := byFacts\n      (small, byComputing)\n"
    ));
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued", "fired", "rescued"]);
}

/// The other part of the pair isn't left open in the second check
/// (`failed_part.rs`): that would take a third to make the proof.
#[test]
fn a_pair_that_the_second_check_closes_is_not_checked_a_third_time() {
    let (errors, further) = load(&format!(
        "theorem pair ∀ {FACTS}: 1 = 1 ∧ n ≤ 6 := (byComputing, byFacts)\n"
    ));
    assert_eq!((errors, further.len()), (vec![], 2));
    assert_eq!(further, ["fired", "rescued"]);
}

/// Where the steps run out after it closed, that is the error, not the
/// `byFacts`.
#[test]
fn running_out_after_a_by_facts_that_closed_is_the_error() {
    let (errors, further) = load_within(
        5_000_000,
        &format!(
            "{COUNT}theorem costly ∀ {FACTS}: n ≤ 6 ∧ count 1000000 = 1000000 :=\n  \
             let small: n ≤ 6 := byFacts\n  (small, byComputing)\n"
        ),
    );
    assert_eq!(errors, ["E-RESOURCE"]);
    assert_eq!(further, ["fired", "failed again"]);
}

/// In the first check each arm fails after some work, and isn't checked again
/// where the `match` around it is (`known_arms.rs`, SW-8326); the second check
/// still searches further in it. The arms with the work come first, where `False`
/// does: a try that is undone stops at the first arm that fails (SW-9470).
#[test]
fn an_arm_known_to_fail_is_searched_further_in_the_second_check() {
    let (errors, lines) = load_collecting(
        Limits::default().work,
        &format!(
            "{COUNT}def Fine (n: Nat): Prop := n ≤ 6\n\n\
             theorem nested ∀ {FACTS} (q r s: Nat → Bool): Fine n :=\n  \
             match q n with\n    \
             | True => byFacts\n    \
             | False =>\n      match r n with\n        \
             | True => byFacts\n        \
             | False =>\n          match s n with\n            \
             | True => byFacts\n            \
             | False =>\n              let big: count 40000 = 40000 := byComputing\n              \
             byFacts\n"
        ),
    );
    assert_eq!(errors, [""; 0]);
    let count = |line: &str| lines.iter().filter(|l| *l == line).count();
    assert!(count("arm: known to fail") > 0, "{lines:#?}");
    assert_eq!(count("retry checked_further: rescued"), 1);
}

/// A library type of one number, whose order is on what `Date.compare` gives
/// (a program's own such record has the order of its field, which the first
/// check reads, SW-5311).
const DATE: &str = "import Std (Date)\n\n";

/// `n ≤ 6` follows once `h` is read as a fact about the two numbers.
const SIZES: &str = "(n: Nat) (a b: Date) (h: a ≤ b) (low: a.days = n.toInt) (high: b.days = 6)";

#[test]
fn arithmetic_reads_a_type_of_one_number_in_the_second_check_only() {
    let arms = ARMS.replace("byFacts", "arithmetic");
    let (errors, further) = load(&format!("{DATE}{OUT}def noted {SIZES}: Out n := {arms}\n"));
    assert_eq!((errors, further), (vec![], vec![]));
    let (errors, further) = load(&format!(
        "{DATE}theorem body ∀ {SIZES}: n ≤ 6 := arithmetic\n\n\
         theorem not ∀ {SIZES}: n ≤ 5 := arithmetic\n"
    ));
    assert_eq!(errors, ["E-ARITHMETIC"]);
    assert_eq!(further, ["fired", "rescued"]);
}

#[test]
fn arithmetic_in_a_field_s_type_reads_one_in_the_second_check() {
    let (errors, further) = load(&format!(
        "{DATE}def at (n: Nat) (ok: n ≤ 6): Nat := n\n\n\
         type Kept = {{ n: Nat, a: Date, b: Date, h: a ≤ b, low: a.days = n.toInt, \
         high: b.days = 6, same: at n (arithmetic) = n }}\n"
    ));
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued"]);
}

/// `x / p * p ≤ x` is known only where nothing else was left for the second
/// check: a definition that takes it anyway is checked as it was without
/// (SW-8015).
#[test]
fn arithmetic_bounds_a_quotient_only_where_nothing_else_was_left() {
    let (errors, further) =
        load("theorem alone ∀ (m p: Nat): m = m / p * p + m % p := arithmetic\n");
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued"]);
    let (errors, further) = load(&format!(
        "{DATE}theorem both ∀ {SIZES} (m p: Nat): m / p * p ≤ m :=\n  \
         let six: n ≤ 6 := arithmetic\n  \
         arithmetic\n"
    ));
    assert_eq!(errors, ["E-ARITHMETIC"]);
    assert!(!further.iter().any(|l| l == "rescued"), "{further:?}");
}

/// Dates whose order is no help to an `arithmetic`, and a call of a method of
/// a difference, leave nothing for the second check (SW-9428).
#[test]
fn arithmetic_notes_only_what_helps() {
    let whole = "m = m / p * p + m % p";
    for program in [
        format!("{DATE}theorem dates ∀ {SIZES} (m p: Nat): {whole} := arithmetic\n"),
        format!(
            "theorem named ∀ (x y: Int) (m p: Nat): {whole} :=\n  \
             let size := (x - y).toNat\n  \
             arithmetic\n"
        ),
    ] {
        let (errors, further) = load(&program);
        assert_eq!(errors, [""; 0], "{program}");
        assert_eq!(further, ["fired", "rescued"], "{program}");
    }
    let (errors, further) = load(&format!(
        "{DATE}theorem wrong ∀ {SIZES}: n ≤ 5 := arithmetic\n"
    ));
    assert_eq!(errors, ["E-ARITHMETIC"]);
    assert_eq!(further, [""; 0]);
}

/// At the place that needs no further search, `g` is given a sum that is a
/// successor, and has a million frames to compute; at the other it is stuck.
/// The frames are the first check's alone.
#[test]
fn a_first_check_out_of_frames_is_made_again() {
    let (errors, further) = load(
        "import Std (List)

type Loan = { book: Nat, reader: Nat }

def flip (n: Nat): Nat := match n with
  | Zero => 0
  | Succ j => j

def count: (n: Nat) → Nat
  | Zero => 0
  | Succ n => flip (count n)

def g (b: Nat): Nat := match b with
  | Zero => 0
  | Succ _ => count 1000000

theorem t ∀ (x: Nat) (xs: List Nat) (low: Nat → Nat → Prop) (rel: Nat → Nat → Nat → Prop) (mk: ∀ (a b: Nat) => low a b → rel a b b)
    (free: Nat → Bool) (saved: Loan → Prop) (b r: Nat) (rule: ∀ (new: Loan) => free new.book = True → saved new → low (x + xs.sum) ([1, ..xs].sum))
    (out: free b = True) (done: saved { book = b, reader = r }) (ok: low (x + xs.sum) (1 + xs.sum)) (seven: g ([1, ..xs].sum) = 7): ∃ (k: Nat) => rel ([x, ..xs].sum) ([1, ..xs].sum) k ∧ g k = 7 :=
  Witness _ (rewrite List.sumCons, List.sumCons then mk _ _ (byFacts), seven)\n",
    );
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued"]);
}

/// A name that means nothing anywhere ends the tries at a declaration: no
/// other way of checking it gives the name a meaning (SW-8667). One that is a
/// constructor somewhere may get one.
#[test]
fn a_name_that_means_nothing_is_not_tried_again() {
    let (errors, lines) = load_collecting(
        Limits::default().work,
        "def half (n: Nat): Option Nat := if n ≤ 4 then Some n else None\n\n\
         def Fits (n: Nat): Prop := match half n with\n  | Some k => k ≤ 9\n  | None => True\n\n\
         theorem fits ∀ (n: Nat): Fits n := match seen: half n with\n  \
         | Some k => nowhere seen\n  | None => byComputing\n",
    );
    assert_eq!(errors, ["E-UNKNOWN-NAME"]);
    let tried: Vec<&String> = lines.iter().filter(|l| l.contains(": fired")).collect();
    assert_eq!(tried, [""; 0]);
}

/// So does a member that its type or namespace doesn't have (SW-9288): under
/// nested calls each level tried it about five times more often.
#[test]
fn a_member_that_does_not_exist_is_not_tried_again() {
    for nested in [
        "use _ (use _ (List.nosuch _).left)",
        "use _ (use _ (use _ (use _ (use _ (List.nosuch _).left))))",
        "use _ (use _ ((m => (List.nosuch m).left) n))",
        "use _ (use _ (Option.nosuch n).left)",
    ] {
        let (errors, lines) = load_collecting(
            Limits::default().work,
            &format!(
                "import Std (List, Nat, Option)\n\n\
                 theorem use ∀ (n: Nat) (p: n = n): n = n := p\n\n\
                 theorem wrong ∀ (n: Nat): n = n := {nested}\n"
            ),
        );
        assert_eq!(errors, ["E-UNKNOWN-FIELD"], "{nested}");
        let tried: Vec<&String> = lines.iter().filter(|l| l.contains(": fired")).collect();
        assert_eq!(tried, [""; 0], "{nested}");
    }
}

/// An unknown is solved from the arguments of the calls as written only in a
/// check made once the others have failed (SW-9289, SW-9290), and accepts nothing
/// that is wrong.
#[test]
fn a_hole_is_solved_from_the_goals_call_last() {
    let program = |under: usize, below: usize, added: usize| {
        load_collecting(
            Limits::default().work,
            &format!(
                "import Std (List, Nat)

def weigh (xs: List Nat): Nat := (xs.filter (> 3)).sumBy (+ 1)

theorem small: (0 ..< 5).all (< 9) := byComputing

theorem low ∀ (n: Nat) (inside: n ∈ 0 ..< {under}): n < {below} :=
  (List.allMember _ _ small n inside).read

theorem sum ∀ (x: Nat) (rest: List Nat):
    weigh [x, ..rest] = [x, ..rest].sumBy (n => if n > 3 then n + {added} else 0) :=
  List.sumByFilter _ (+ 1) (> 3)\n"
            ),
        )
    };
    let rescued = |lines: &[String]| {
        let last = lines.iter().filter(|l| *l == "retry last_check: rescued");
        last.count()
    };
    let (errors, lines) = program(5, 9, 1);
    assert_eq!(errors, [""; 0]);
    assert_eq!(rescued(&lines), 2);
    for (under, below, added) in [(6, 9, 2), (5, 8, 2)] {
        let (errors, lines) = program(under, below, added);
        assert_eq!(errors, ["E-TYPE-MISMATCH"; 2]);
        assert_eq!(rescued(&lines), 0);
    }
}

/// A `_` of a rule that only a call of the goal says, once opened, is solved from
/// it where the `rewrite` found nothing else (SW-9298), and proves nothing wrong.
#[test]
fn a_rules_hole_is_solved_from_a_call_of_the_goal() {
    let program = |added: usize| {
        load_collecting(
            Limits::default().work,
            &format!(
                "import Std (List, Nat)

def weigh (xs: List Nat): Nat := (xs.filter (> 3)).sumBy (+ 1)

def twice (xs: List Nat): Nat := weigh xs + weigh xs

theorem once ∀ (x: Nat) (rest: List Nat):
    weigh [x, ..rest] = [x, ..rest].sumBy (n => if n > 3 then n + {added} else 0) :=
  rewrite List.sumByFilter _ (+ 1) (> 3) then byComputing

theorem deeper ∀ (x: Nat) (rest: List Nat):
    twice [x, ..rest] = 2 * [x, ..rest].sumBy (n => if n > 3 then n + {added} else 0) :=
  rewrite List.sumByFilter _ (+ 1) (> 3) then arithmetic\n"
            ),
        )
    };
    let (errors, _) = program(1);
    assert_eq!(errors, [""; 0]);
    let (errors, _) = program(2);
    assert_eq!(errors.len(), 2, "{errors:?}");
}

/// Each lambda gives `Nat → ?r n` where `(x: Nat) → ?r x` is expected, and the
/// ability's row says only later that `?r` is `_ => Nat`. The two are compared
/// then, in a check made only once all others have failed (SW-9270).
#[test]
fn a_type_waits_for_an_unknown_applied_on_both_sides() {
    let (errors, lines) = load_collecting(
        Limits::default().work,
        "import Std (Fail, State)

def one (n: Nat): {State (Nat → Nat), Fail} Nat :=
  Fail.orElse 1 (() =>
    State.modify (g => ((x: Nat) => g n))
    2)

def two (n: Nat): {State (Nat → Nat → Nat), Fail} Nat :=
  Fail.orElse 1 (() =>
    State.modify (g => ((x: Nat) => (y: Nat) => g y n))
    2)\n",
    );
    assert_eq!(errors, [""; 0]);
    let last: Vec<&str> = (lines.iter())
        .filter_map(|l| l.strip_prefix("retry last_check: "))
        .collect();
    assert_eq!(last.iter().filter(|l| **l == "rescued").count(), 2);
}

/// Waiting accepts nothing that is wrong: the error is the one there was.
#[test]
fn a_type_that_waited_and_differs_is_a_mismatch() {
    for lambda in ["(x: Text) => g n", "(x: Nat) => (y: Nat) => g n"] {
        let (errors, _) = load(&format!(
            "import Std (Fail, State, Text)

def wrong (n: Nat): {{State (Nat → Nat), Fail}} Nat :=
  Fail.orElse 1 (() =>
    State.modify (g => ({lambda}))
    2)\n"
        ));
        assert_eq!(errors, ["E-TYPE-MISMATCH"], "{lambda}");
    }
}
