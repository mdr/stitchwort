//! `rewrite` (docs/proposals/calc-rewrite.md §6, stage 2): what the examples
//! can't say, because it needs a setting of the elaborator or a look at the
//! terms produced.

use crate::diagnostics::{error_codes, first_error};
use stitchwort_driver::driver::Session;

/// The codes of the errors loading `text` gives, with the search budget set
/// (`None`: the default).
fn codes(budget: Option<u64>, text: &str) -> Vec<&'static str> {
    let mut session = Session::new();
    session.elab.options.rewrite_budget = budget;
    match session.load("test.sw", text) {
        Ok(_) => Vec::new(),
        Err(errors) => error_codes(&errors),
    }
}

/// A rule whose left side computes to a long term: `sumMap g 40` is
/// `g 40 + (g 39 + …)`.
const LONG_LEFT_SIDE: &str = "\
def sumMap (g: Nat -> Nat): Nat -> Nat
  | Zero => 0
  | Succ n => g (Succ n) + sumMap g n

theorem t (g: Nat -> Nat) (f: Nat -> Nat) (h: ∀ (n: Nat) => f (sumMap g n) = 0) (q: Nat -> Prop) (k: q 0):
    q (f (sumMap g 41)) :=
  rewrite h 40 then k
";

#[test]
fn the_budget_message_shows_both_terms_shortened() {
    let mut session = Session::new();
    session.elab.options.rewrite_budget = Some(20);
    let Err(errors) = session.load("test.sw", LONG_LEFT_SIDE) else {
        panic!("expected an error");
    };
    let e = first_error(&errors).expect("an error");
    assert_eq!(e.code, "E-REWRITE-BUDGET");
    // The terms are in notes, not the message, and cut short with a pointer
    // to seeing them whole (SW-207).
    assert_eq!(
        e.message,
        "`rewrite` couldn't decide whether a part of the goal is the rule's left side"
    );
    let note = |start: &str| {
        e.notes
            .iter()
            .find(|n| n.starts_with(start))
            .unwrap_or_else(|| panic!("a note starting `{start}` in {:#?}", e.notes))
    };
    assert!(note("the part of the goal, as it computes: `f (g 41 + ").contains('…'));
    assert!(note("the rule's left side: `f (g 40 + ").contains('…'));
    note("the terms are shortened (`…`); set `STITCHWORT_FULL_TERMS=1`");
}

/// Two occurrences that need an unfolding to compare: the second candidate
/// has to be taken apart to be told from the rule's left side.
const NEEDS_COMPARING: &str = "\
theorem t (m: [a: Type] -> a -> a -> a) (h: [a: Type] -> [x: a] -> m x x = x) (q: Bool -> Nat -> Prop)
    (k: q (m False True) 3): q (m False True) (m 3 3) :=
  rewrite h then k
";

#[test]
fn running_out_of_the_search_budget_is_its_own_error() {
    assert_eq!(codes(None, NEEDS_COMPARING), Vec::<&str>::new());
    // The comparisons of one `rewrite` share a budget, and running out of it
    // is neither "no match" (`E-REWRITE-NOTHING`) nor a resource error that
    // stops the declaration: it's `E-REWRITE-BUDGET`.
    assert_eq!(codes(Some(20), NEEDS_COMPARING), vec!["E-REWRITE-BUDGET"]);
}

#[test]
fn the_budget_is_for_one_rewrite_not_for_the_declaration() {
    // A second `rewrite` has the whole budget again.
    let two = format!(
        "{NEEDS_COMPARING}\n{}",
        NEEDS_COMPARING.replacen("theorem t ", "theorem u ", 1)
    );
    assert_eq!(codes(Some(1_000), &two), Vec::<&str>::new());
    // And an exhausted search doesn't poison what comes after it: the next
    // declaration is checked as usual.
    let after = format!("{NEEDS_COMPARING}\ntheorem v (a: Nat): a = a := byComputing\n");
    assert_eq!(codes(Some(20), &after), vec!["E-REWRITE-BUDGET"]);
}

/// A motive that doesn't type-check is reported with its body, which is
/// under the motive's two binders: the goal's outermost variable `g` sits
/// past the goal's own context there (SW-2842: an index went below zero
/// printing it).
#[test]
fn a_motive_mentioning_the_outermost_variable_is_reported() {
    let text = "\
theorem bad (g: (d: Nat) → [auto ok: d ≠ 0] → Nat) (d: Nat) (e: Nat) (h: d = e) [auto p: d ≠ 0]:
    g d + 1 = g d + 1 :=
  rewrite h
";
    assert_eq!(codes(None, text), vec!["E-REWRITE-MOTIVE"]);
}

#[test]
fn rewrite_is_a_keyword() {
    assert_eq!(codes(None, "def rewrite: Nat := 1\n"), vec!["E-PARSE"]);
    // So is `in`, since membership (`x in xs`, SW-461); `at` is not.
    assert_eq!(codes(None, "def f (in: Nat): Nat := in\n"), vec!["E-PARSE"]);
    assert_eq!(
        codes(None, "def f (at: Nat): Nat := at\n"),
        Vec::<&str>::new()
    );
}

#[test]
fn a_rewrite_is_a_j_term_the_kernel_rechecks() {
    // `rewrite` produces `J`, which the kernel checks again: a rule whose
    // proof doesn't fit is an error in the rule's own elaboration, not a
    // kernel error.
    let text = "\
theorem t (a: Nat) (b: Nat) (h: a = b) (p: b + 1 = 1 + b): a + 1 = 1 + a :=
  rewrite h then p
";
    assert_eq!(codes(None, text), Vec::<&str>::new());
}

/// `f (sumMap g 40)` is shown in the goal; `hide f g` computes to another
/// `f` of a long sum, which only a comparison tells apart from the rule's
/// left side.
const CHECK_RUNS_OUT: &str = "\
def sumMap (g: Nat -> Nat): Nat -> Nat
  | Zero => 0
  | Succ n => g (Succ n) + sumMap g n

def hide (f: Nat -> Nat) (g: Nat -> Nat): Nat := f (sumMap g 39)

theorem t (g: Nat -> Nat) (f: Nat -> Nat) (h: ∀ (n: Nat) => f (sumMap g n) = 0) (q: Nat -> Nat -> Prop)
    (k: q 0 (hide f g)): q (f (sumMap g 40)) (hide f g) :=
  rewrite h 40 then k
";

/// The codes of the errors and warnings loading `text` gives, with the
/// search budget set.
fn codes_and_warnings(budget: Option<u64>, text: &str) -> (Vec<&'static str>, Vec<&'static str>) {
    let mut session = Session::new();
    session.elab.options.rewrite_budget = budget;
    let errors = match session.load("test.sw", text) {
        Ok(_) => Vec::new(),
        Err(errors) => error_codes(&errors),
    };
    let warnings = session.warnings.iter().map(|w| w.code).collect();
    (errors, warnings)
}

#[test]
fn a_rewrite_whose_check_runs_out_of_the_budget_is_used_as_written() {
    // With the whole budget, the completeness check finds no hidden copy.
    assert_eq!(codes_and_warnings(None, CHECK_RUNS_OUT), (vec![], vec![]));
    // With a small one (but enough for the search as written, which finds
    // `f (sumMap g 40)` without computing), the check, comparing `hide f g`'s
    // unfolding, and the usual search both run out, where the `rewrite`
    // failed with `E-REWRITE-BUDGET`: the rewrite as written is used, with a
    // warning (goal-as-written.md, stage 4).
    assert_eq!(
        codes_and_warnings(Some(100), CHECK_RUNS_OUT),
        (vec![], vec!["W-REWRITE-UNCONFIRMED"])
    );
}

/// `f (f n)` is plain to see, and beside it is a long sum, which the usual
/// search unfolds: putting its result back together takes some 2,000 steps,
/// and the rewrite as written 20.
const BESIDE_A_SUM: &str = "\
def sumMap (g: Nat -> Nat): Nat -> Nat
  | Zero => 0
  | Succ n => g (Succ n) + sumMap g n

theorem t (g: Nat -> Nat) (f: Nat -> Nat) (h: ∀ (n: Nat) => f (f n) = f n) (q: Nat -> Nat -> Prop) (n: Nat)
    (k: q (f (f n)) (sumMap g 60)): q (f n) (sumMap g 60) :=
  rewrite RULE at k then k
";

/// A rule whose argument is left open is asked of the unfolded goal first, for
/// which argument it takes there. That is known long before the result of that
/// search is checked, which ran out of the budget (SW-9342).
#[test]
fn a_rule_left_open_needs_no_more_than_the_same_rule_given_its_argument() {
    for rule in ["h n", "h"] {
        let text = BESIDE_A_SUM.replace("RULE", rule);
        assert_eq!(
            codes_and_warnings(Some(500), &text),
            (vec![], vec![]),
            "{rule}"
        );
    }
}

/// `run (x => …)`, about any function, is inside the call `hidden run g`,
/// where only the search with the calls on the path unfolded finds it as
/// written. What the function computes to is a long sum, which the usual
/// search takes in to solve the rule's `f` (SW-8297: a handler's transaction,
/// whose body holds a table's whole record).
const HIDDEN_PLACE: &str = "\
def sumMap (g: Nat -> Nat): Nat -> Nat
  | Zero => 0
  | Succ n => g (Succ n) + sumMap g n

def long (g: Nat -> Nat) (x: Nat): Nat := sumMap g 60 + x

def hidden (run: (Nat -> Nat) -> Nat) (g: Nat -> Nat): Nat := run (x => long g x)

def other (run: (Nat -> Nat) -> Nat) (n: Nat): Nat := run (x => x + n)

theorem t (run: (Nat -> Nat) -> Nat) (g: Nat -> Nat) (h: [f: Nat -> Nat] -> run f = 0) (q: Nat -> Nat -> Prop)
    (k: q 0 OTHER): q (hidden run g) OTHER :=
  rewrite h then k
";

#[test]
fn a_place_found_on_a_path_is_used_when_the_usual_search_runs_out() {
    let one = HIDDEN_PLACE.replace("OTHER", "1");
    assert_eq!(codes_and_warnings(None, &one), (vec![], vec![]));
    // The usual search needs about 3,000 steps. Nowhere else in the goal is
    // there a `run`, so it could only have chosen the same place: no warning.
    assert_eq!(codes_and_warnings(Some(1_000), &one), (vec![], vec![]));
}

#[test]
fn a_place_found_on_a_path_beside_another_is_used_with_a_warning() {
    // The usual search could have solved `f` at `other`'s `run`. With a sum
    // of 400 it needs over 20,000 steps, and telling the two places apart
    // more than one comparison gets (`BOUNDED_COMPARISON`, 10,000): the
    // search on the path gives that up and keeps the place it has. Any
    // budget from 11,000 to 20,000 gives this.
    let two = HIDDEN_PLACE
        .replace("OTHER", "(other run 7)")
        .replace("sumMap g 60", "sumMap g 400");
    assert_eq!(codes_and_warnings(None, &two), (vec![], vec![]));
    assert_eq!(
        codes_and_warnings(Some(15_000), &two),
        (vec![], vec!["W-REWRITE-UNCONFIRMED"])
    );
}

/// The left side is stuck on the unknown `m` until a place solves it. At
/// `hidden`, `m` is known and `by` computes to `run f`; at `other` it is the
/// variable, and only that place looks like the left side to the usual
/// search.
const HEAD_CHANGES: &str = "\
type Mode = { flag: Bool }

def sumMap (g: Nat -> Nat): Nat -> Nat
  | Zero => 0
  | Succ n => g (Succ n) + sumMap g n

def long (g: Nat -> Nat) (x: Nat): Nat := sumMap g 60 + x

def by (run: (Nat -> Nat) -> Nat) (m: Mode) (f: Nat -> Nat): Nat :=
  match m.flag with
    | True => run f
    | False => run f + 0

def hidden (run: (Nat -> Nat) -> Nat) (g: Nat -> Nat): Nat := by run { flag = True } (x => long g x)

def other (run: (Nat -> Nat) -> Nat) (g: Nat -> Nat) (m: Mode): Nat := by run m (x => long g x)

theorem t (run: (Nat -> Nat) -> Nat) (g: Nat -> Nat) (m: Mode)
    (h: [f: Nat -> Nat] -> [m: Mode] -> by run m f = 0) (q: Nat -> Nat -> Prop)
    (k: LEFT): q (hidden run g) (other run g m) :=
  rewrite h then k
";

#[test]
fn a_place_whose_head_the_unknowns_change_is_used_with_a_warning() {
    let usual = HEAD_CHANGES.replace("LEFT", "q (hidden run g) 0");
    assert_eq!(codes_and_warnings(None, &usual), (vec![], vec![]));
    // The search on the path needs about 2,500 steps, the usual one over
    // 4,000.
    let path = HEAD_CHANGES.replace("LEFT", "q 0 (other run g m)");
    assert_eq!(
        codes_and_warnings(Some(3_300), &path),
        (vec![], vec!["W-REWRITE-UNCONFIRMED"])
    );
}

/// A goal holding a step computed on a variable, whose unfolding is large
/// (two hundred stuck rounds of `settle` per cell): `b.step.step` is a
/// `Board` like the left side `b.after`, so the completeness check and the
/// usual search take its type. The shape of AoC 2021 day 11's `programRun`
/// over `Cavern.step` (SW-5010).
const BESIDE_A_LARGE_STEP: &str = "\
import Std (List, Nat)

type Board = { cells: List Nat }

def settle (x k: Nat): (rounds: Nat) → Nat
  | Zero => x
  | Succ more =>
    let next := x * k + 1
    if next == x then x else settle next k more

def Board.step (b: Board): Board := { cells = b.cells.map (x => settle x (k := 3) (rounds := 200)) }

def Board.after (b: Board): Board := { cells = b.cells.reverse.reverse }

theorem t (b: Board) (same: b.step = b.after) (p: Board → Board → Prop)
    (h: p b.step b.step.step): p b.after b.step.step :=
  rewrite <- same then h
";

#[test]
fn a_large_part_of_the_goal_is_typed_by_its_head() {
    // Checking `b.step.step` as a whole term took most of the search budget
    // for each copy, so the rewrite was only used as written, with
    // `W-REWRITE-UNCONFIRMED`; its type read off its head costs a few steps.
    assert_eq!(
        codes_and_warnings(None, BESIDE_A_LARGE_STEP),
        (vec![], vec![])
    );
}

/// Laws nested in lambdas take steps for each, not twice as many for each: this
/// takes 51 million, and took over a thousand million (SW-8584). The steps are
/// counted: `rewrite_budget` limits each `rewrite` alone (SW-8709).
#[test]
fn nested_laws_are_checked_in_steps_for_each() {
    let example = include_str!("../../../../examples/accept/lambda-laws-nested.sw");
    let (codes, steps) = codes_and_steps(example);
    assert_eq!(codes, Vec::<&str>::new());
    assert!(steps < 80_000_000, "{steps} steps");
}

/// Three laws nested in lambdas, each with a `_` that only its lambda's type
/// mentions, and a proof inside them that fails wherever it is checked.
const FAILS_UNDER_LAWS: &str = "\
import Std (Bool, Nat)

def slow: Nat -> Nat
  | Zero => 0
  | Succ n => slow n

--| `slow n` is known only once it is computed.
def Runs (n: Nat): Prop := slow n + n = n

theorem asking ∀ (asks: Bool) (rest: Nat) (no: asks = False → Runs rest) (yes: Runs 0):
    Runs (if asks then 0 else rest) :=
  match asks with
    | True => yes
    | False => no byComputing

theorem nested (a b c: Bool) (zero: Runs 0):
    Runs (if a then 0 else if b then 0 else if c then 0 else 3000) :=
  asking a _ (_ => asking b _ (_ => asking c _ (_ =>
    (byComputing: slow 3000 = 1)) zero) zero) zero
";

/// A call with a `_` that fails isn't elaborated again to learn the `_` from a
/// later argument where that argument is a lambda, which can't say: that took
/// 2.7 million steps more (SW-8621). Of the 5.9 million this takes, 1 million
/// is the one last check of a body in which a lambda failed (SW-3437).
#[test]
fn a_call_is_not_elaborated_again_for_what_a_lambda_cannot_say() {
    let (codes, steps) = codes_and_steps(FAILS_UNDER_LAWS);
    assert_eq!(codes, vec!["E-REFL"]);
    assert!(steps < 6_500_000, "{steps} steps");
}

/// `spin 30000 1` is computed wherever `done`'s proof is checked, and the goal
/// holds that proof as an argument. The `match` is on nothing the goal has.
const SPUN_IN_THE_GOAL: &str = "import Std (Nat)

def spin: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => spin rounds ((n * 31 + 7) % 65536)

theorem apart ∀ (n: Nat) (rule: ∀ (least: Nat) => spin 30000 1 ≥ least → Prop) (h: rule 0 byComputing):
    rule 0 byComputing :=
  match n + 1 == 3 with
    | True => h
    | False => h
";

/// SW-8912: a `match` whose expression isn't in the goal asks whether that is a
/// proposition, for its warning. Of `rule 0 proof` that is read off the type of
/// `rule`, without checking `proof` again: 18.5 M steps, and 20.2 M with it.
#[test]
fn whether_a_goal_is_a_proposition_is_read_off_its_head() {
    let (codes, steps) = codes_and_steps(SPUN_IN_THE_GOAL);
    assert_eq!(codes, Vec::<&str>::new());
    assert!(steps < 19_500_000, "{steps} steps");
}

/// The errors of `text`, and the evaluation steps it takes in a session that
/// has loaded the library, and all but its last theorem in another namespace.
fn codes_and_steps(text: &str) -> (Vec<&'static str>, u64) {
    codes_and_steps_within(None, text)
}

/// A session with every library file loaded, so that no load after it has a
/// library file's steps in its own, and which checks what it is given
/// whatever an earlier run left in the tests' cache.
fn with_the_library_loaded() -> Session {
    let mut session = Session::eager();
    session.use_test_library();
    session
}

/// [`codes_and_steps`], with the search budget set for the measured load.
/// Only for that one: it is part of a library entry's key.
fn codes_and_steps_within(budget: Option<u64>, text: &str) -> (Vec<&'static str>, u64) {
    let mut session = with_the_library_loaded();
    let (first, _) = text.rsplit_once("\ntheorem ").expect("a theorem");
    let first = session.load("first.sw", &in_namespace("First", first));
    assert!(first.is_ok(), "what comes before the last theorem");
    session.elab.options.rewrite_budget = budget;
    let before = session.elab.kernel.machine.budget.total_work();
    let found = session.load("second.sw", &in_namespace("Second", text));
    let steps = session.elab.kernel.machine.budget.total_work() - before;
    println!("{steps} steps");
    let codes = found.err().map(|errors| error_codes(&errors));
    (codes.unwrap_or_default(), steps)
}

/// SW-8957: what a declaration takes, and so what runs out in it, is the same
/// whether the library was checked in this run or came from the cache: whether
/// a declaration before it asked the same of the library, and however many steps
/// were taken before.
#[test]
fn a_check_takes_the_same_steps_whatever_was_checked_before() {
    let program = "import Std (List, Nat)\n\n\
        theorem more (n m: Nat) (h: n < m): n + 1 ≤ m := arithmetic\n\n\
        theorem kept (xs ys: List Nat) (h: xs = ys): xs.length = ys.length := cases\n\n\
        def wrong (xs: List Nat): List Nat := xs.map (x => (xs.take \"a\").length)\n";
    let check = |before: bool| {
        let mut session = with_the_library_loaded();
        if before {
            let _ = session.load("first.sw", &in_namespace("First", program));
            let budget = &session.elab.kernel.machine.budget;
            let _operation = budget.operation(stitchwort_core::Limits::default());
            budget.spend(1_000_000_000).expect("within the limits");
        }
        let start = session.elab.kernel.machine.budget.total_work();
        let found = session.load("second.sw", &in_namespace("Second", program));
        let steps = session.elab.kernel.machine.budget.total_work() - start;
        (error_codes(&found.expect_err("one is wrong")), steps)
    };
    assert_eq!(check(false), check(true));
}

/// `example` in `namespace`, so that one session can load it twice.
fn in_namespace(namespace: &str, example: &str) -> String {
    let import = "import Std (";
    assert_eq!(example.matches(import).count(), 1, "{import}");
    example.replace(import, &format!("namespace {namespace}\n\n{import}"))
}

/// `handler-rule-false.sw` with `tests` tests before its write, where the
/// file has two, in `namespace`.
fn wrong_rule_after(tests: usize, namespace: &str) -> String {
    let example = include_str!("../../../../examples/reject/handler-rule-false.sw");
    let step = "  if pence == 2 then Throw.throw 2\n";
    let law = "    testing _ _ _ (_ => before) (_ =>\n";
    let end = "rewrite is then before)))";
    for part in [step, law, end] {
        assert_eq!(example.matches(part).count(), 1, "{part}");
    }
    let more = tests - 1;
    let steps: String = (2..=tests)
        .map(|n| format!("  if pence == {n} then Throw.throw {n}\n"))
        .collect();
    in_namespace(namespace, example)
        .replace(step, &steps)
        .replace(law, &law.repeat(more))
        .replace(
            end,
            &format!("rewrite is then before)){}", ")".repeat(more)),
        )
}

/// A wrong rule is refused for what is wrong with it, in steps that don't
/// double with each test before the write: 15, 82 and 198 million for the first
/// reading of the proof, where two tests took 216 and three 582 (SW-8596), and
/// two had taken 324 (SW-8584). With the second reading that a refused proof
/// gets (SW-8756) it is 24, 143 and 361, and with the last check that reads a `_`
/// from the calls as they are written (SW-9289) 48, 267 and 630. The steps are counted, since
/// `rewrite_budget` doesn't limit them here.
#[test]
fn a_wrong_rule_about_a_handler_is_refused_in_time() {
    let mut session = with_the_library_loaded();
    let _ = session.load("first.sw", &wrong_rule_after(1, "First"));
    for (tests, most) in [(1, 62_000_000), (2, 347_000_000), (3, 820_000_000)] {
        let before = session.elab.kernel.machine.budget.total_work();
        let text = wrong_rule_after(tests, &format!("Rule{tests}"));
        let found = session.load(&format!("rule{tests}.sw"), &text);
        let steps = session.elab.kernel.machine.budget.total_work() - before;
        println!("{tests} tests: {steps} steps");
        let codes = found.err().map(|errors| error_codes(&errors));
        assert_eq!(codes, Some(vec!["E-TYPE-MISMATCH"]), "{tests} tests");
        assert!(steps < most, "{tests} tests took {steps} steps");
    }
}

/// A goal about a list sorted as a request asks holds every order it may
/// ask for, once for each field of `Sql.Ordered` that is read. The `match`
/// here takes 71,000 steps, 341,000 when the test was written, when one more
/// field read for the statement refused a service's larger proof (SW-8578).
/// That field alone would add 6,000 today, too few for this limit to see: it
/// is for a goal that grows by half.
#[test]
fn a_list_sorted_as_asked_stays_small_enough_to_match_on() {
    let example = include_str!("../../../../examples/accept/sql-sorted-as-asked.sw");
    let (codes, _) = codes_and_steps_within(Some(106_000), example);
    assert_eq!(codes, Vec::<&str>::new());
}
