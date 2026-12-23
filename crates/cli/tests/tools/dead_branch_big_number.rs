//! Checking a definition doesn't compute a huge number that only a branch
//! the check can't rule out would use (SW-7434): `tower 6 3` is 3^(16^6),
//! which took the kernel 57 s to multiply out while reading back the goal
//! of `loop`'s equations, though no run ever reaches the call. Nor does
//! generating a definition's equations compute one in a hypothesis's type
//! (SW-7436), nor does entering an arm of a case on an indexed family compute
//! one in the goal (SW-7439) or in a hypothesis's type (SW-7440), nor does
//! the kernel compute one in a case's goal (SW-7450). Nor does
//! printing an open goal or a type mismatch (SW-7446), nor comparing `0 +
//! x` with `x` compute `x` (SW-7448). Where not computing a call would write
//! out an argument the call drops, too large as a term, it is computed after
//! all (SW-7455). Nor do the arms of a plain match each
//! compute a call in the goal again (SW-7451). Nor does folding a `let`'s
//! value back to its variable compute it past a bound on big-number work
//! (SW-7595).

use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const SOURCE: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

def loop (k: Nat) (acc: Nat): Nat := match k with
  | 0 => acc
  | Succ j => if k == 1000 then loop j (acc + (tower 6 3) % 7) else loop j (acc + 1)
";

/// `tower 7 3` (3^(16^7)) in a hypothesis's type, under a test on a
/// parameter: reading the type back to write `f`'s equations multiplied it
/// out each time (over 45 s; `tower 6 3` took 17 s), and the kernel did it
/// again to compare the computed remainder with `f`'s own type.
const HYPOTHESIS: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

def f (k: Nat) (h: ∀ (u: Nat) => (if k == 1000 then tower 7 3 % 7 else u) = u): Nat := match k with
  | 0 => 0
  | Succ j => j
";

/// `tower 7 5` (5^(16^7)) in the goal of a case on an indexed family:
/// entering the `N` arm read the goal back unfolded, multiplying the number
/// out (minutes), and checking the arm against it did again. The `C` arm's
/// error keeps the definition from the kernel, so only the elaborator is
/// timed; [`FAMILY_GOAL_KERNEL`] times the kernel.
const FAMILY_GOAL: &str = "namespace Probe

type V (a: Type): Nat → Type =
  | N: V a 0
  | C (x: a) (xs: V a n): V a (Succ n)

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def base (k: Nat): Big k := MkBig 0

def pick (m: Nat) (v: V Nat m): Big ((tower 7 5) % 7) := match v with
  | N => base ((tower 7 5) % 7)
  | C x xs => nosuch
";

/// `tower 7 3` (3^(16^7)) in the type of a hypothesis in scope at a case
/// on an indexed family: entering each arm read the whole context back
/// unfolded, multiplying the number out (`tower 6 3` took 47 s, most of it
/// generating `size`'s equations, and the kernel again on terms holding
/// the result).
const FAMILY_CONTEXT: &str = "namespace Probe

type V (a: Type): Nat → Type =
  | N: V a 0
  | C (x: a) (xs: V a n): V a (Succ n)

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def size (m: Nat) (b: Big ((tower 7 3) % 7)) (v: V Nat m): Nat := match v with
  | N => 0
  | C x xs => 1
";

/// [`FAMILY_GOAL`] with a `C` arm that checks, so the kernel sees `pick`:
/// it read the case's goal back with `tower 7 5 % 7` computed, and then
/// computed it again for each arm, to compare the arm's call with the
/// number (`tower 6 3` took 14 s). Its equations still compute it
/// (docs/proposals/kernel-kept-calls.md, stages 2 and 3), so the test
/// leaves them out.
const FAMILY_GOAL_KERNEL: &str = "namespace Probe

type V (a: Type): Nat → Type =
  | N: V a 0
  | C (x: a) (xs: V a n): V a (Succ n)

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def base (k: Nat): Big k := MkBig 0

def pick (m: Nat) (v: V Nat m): Big ((tower 7 5) % 7) := match v with
  | N => base ((tower 7 5) % 7)
  | C x xs => base ((tower 7 5) % 7)
";

#[test]
fn a_huge_number_in_a_family_case_goal_is_not_computed_by_the_kernel() {
    let (status, stderr) = run_with(
        FAMILY_GOAL_KERNEL,
        "family-goal-kernel",
        &[("STITCHWORT_NO_EQUATIONS", "1")],
    );
    assert!(status.success(), "check failed: {status}: {stderr}");
}

/// A goal holding a call that takes 2 M steps, in the arms of a match that
/// each case-split and use `arithmetic`: the goal the split reads back holds
/// the number, so the search, which takes its attempts back, doesn't compute
/// the call after each one. Kept as written it was refused with
/// E-ARITHMETIC.
const SPLIT_THEN_SEARCH: &str = "namespace Probe

import Std (Nat)

def sumTo: Nat -> Nat
  | 0 => 0
  | Succ n => Succ n + sumTo n

type Tag = | Red | Green | Blue

def Tag.num: Tag -> Nat
  | Red => 0
  | Green => 1
  | Blue => 2

theorem t (b: Bool): ∀ (s t u: Tag) (n: Nat) => n < 5 → n + s.num * n + t.num * n + u.num * n < sumTo 117000 := match b with
  | True => cases then arithmetic
  | False => cases then arithmetic
";

#[test]
fn a_call_in_a_split_goal_is_not_computed_after_each_search_attempt() {
    checks_within_30_s(SPLIT_THEN_SEARCH, "split-then-search");
}

/// A goal that stays a call after the split reads it back (`count` steps to
/// `sumTo 30000`), which every arm has to compute to compare a number with
/// it. The arms share one goal, so the elaborator computes it once; once an
/// arm, beside the kernel's once an arm, takes 30.6 M of a 20 M step limit.
#[test]
fn a_goal_every_arm_needs_is_computed_once_by_the_elaborator() {
    let arms: String = (0..30)
        .map(|i| format!("  | E{i} => mk 450015000\n"))
        .collect();
    let ctors: String = (0..30).map(|i| format!(" | E{i}")).collect();
    let source = format!(
        "namespace Probe

def sumTo: Nat -> Nat
  | 0 => 0
  | Succ n => Succ n + sumTo n

def count (n: Nat): Nat := sumTo n

type Big (k: Nat) = | MkBig (n: Nat)

def mk (k: Nat): Big k := MkBig 0

type E ={ctors}

def pick (e: E): Big (count 30000) := match e with
{arms}"
    );
    let (status, stderr) = run_with(
        &source,
        "shared-goal",
        &[
            ("STITCHWORT_NO_EQUATIONS", "1"),
            ("STITCHWORT_WORK_LIMIT", "20000000"),
        ],
    );
    assert!(status.success(), "check failed: {status}: {stderr}");
}

/// Writing a definition's equations asks whether its type performs abilities.
/// One that calls only numbers can't, so nothing in it is computed to ask:
/// `sumTo 30000` here is 0.5 M steps, beside the 1.5 M the equations take.
#[test]
fn a_call_in_a_type_is_not_computed_to_ask_whether_it_performs_abilities() {
    let dir = std::env::temp_dir().join(format!("stitchwort-asks-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("probe.sw");
    std::fs::write(
        &path,
        "namespace Probe

def sumTo: Nat -> Nat
  | 0 => 0
  | Succ n => Succ n + sumTo n

type Big (k: Nat) = | MkBig (n: Nat)

def f (h: Big (sumTo 30000 % 1000003)) (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k => k
",
    )
    .expect("write source");
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--timings=all", "--cache-dir"])
        .arg(dir.join("cache"))
        .arg(&path)
        .output()
        .expect("run stitchwort");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(output.status.success(), "check failed: {output:?}");
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    // The first row of that name has the time columns, then the steps.
    let row = report
        .lines()
        .find(|line| line.starts_with("Probe.f (equations)"))
        .expect("a row for the equations");
    let steps: u64 = row
        .split_whitespace()
        .nth(5)
        .and_then(|steps| steps.parse().ok())
        .expect("a step count");
    assert!(steps < 1_800_000, "{steps} steps: {row}");
}

#[test]
fn a_huge_number_in_a_hypothesis_is_not_computed_entering_a_family_case_arm() {
    checks_within_30_s(FAMILY_CONTEXT, "family-context");
}

/// `0 + tower 7 3 % 7` and `tower 7 3 % 7 + 0` where `tower 7 3 % 7` is
/// expected: unifying the two types, and the kernel comparing them, forced
/// the sum, which multiplied out 3^(16^7) (over 100 s).
const ZERO_SUMMAND: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def use (b: Big ((tower 7 3) % 7)): Nat := 0

def g (b: Big (0 + (tower 7 3) % 7)): Nat := use b

def h (b: Big ((tower 7 3) % 7 + 0)): Nat := use b
";

/// The same comparison where the zero comes from the case: in the `N` arm
/// the index `m` is `0`, so `b`'s type is `Big (0 + tower 7 3 % 7)`.
const ZERO_SUMMAND_FAMILY: &str = "namespace Probe

type V (a: Type): Nat → Type =
  | N: V a 0
  | C (x: a) (xs: V a n): V a (Succ n)

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def use (b: Big ((tower 7 3) % 7)): Nat := 0

def pick (m: Nat) (b: Big (m + (tower 7 3) % 7)) (v: V Nat m): Nat := match v with
  | N => use b
  | C x xs => 1
";

#[test]
fn a_huge_number_plus_a_zero_index_is_not_computed_in_a_family_case_arm() {
    checks_within_30_s(ZERO_SUMMAND_FAMILY, "zero-summand-family");
}

#[test]
fn a_huge_number_in_an_unreachable_branch_is_not_computed_by_check() {
    checks_within_30_s(SOURCE, "dead-branch");
}

/// `tower 6 3 % 7` in an open goal's hypothesis and target: the "computes
/// to" lines and the lemma suggestion read them back computed, 90 s of
/// multiplying (SW-7446).
const HOLE: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (n: Nat) = | MkBig

def goalHole (b: Big (tower 6 3 % 7)): Big (tower 6 3 % 7) := ?
";

/// `tower 7 3 % 7` (3^(16^7)) in an open goal's hypothesis: ordering the
/// goal's hypotheses read each type back whole (SW-7453).
const HOLE_ORDER: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (n: Nat) = | MkBig

def goalHole (b: Big (tower 7 3 % 7)): Big (tower 7 3 % 7) := ?
";

#[test]
fn a_huge_number_is_not_computed_to_order_a_goals_hypotheses() {
    let (status, stderr) = run_within_30_s(HOLE_ORDER, "hole-order");
    assert!(status.success(), "check failed: {status}: {stderr}");
    assert!(stderr.contains("b: Big (tower 7 3 % 7)"), "{stderr}");
}

/// The same call in the two types of a mismatch: its message read them
/// back computed (SW-7446). What remains is the unifier's own work.
const MISMATCH: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (n: Nat) = | MkBig

def wrong (b: Big (tower 6 3 % 7)): Big (tower 6 3 % 8) := b
";

#[test]
fn a_huge_number_in_an_open_goal_is_not_computed_to_print_it() {
    let (status, stderr) = run_within_30_s(HOLE, "hole");
    assert!(status.success(), "check failed: {status}: {stderr}");
    assert!(stderr.contains("⊢ Big (tower 6 3 % 7)"), "{stderr}");
}

#[test]
fn a_huge_number_in_a_type_mismatch_is_not_computed_to_print_it() {
    let (status, stderr) = run_within_30_s(MISMATCH, "mismatch");
    assert!(!status.success(), "check passed: {stderr}");
    assert!(stderr.contains("E-TYPE-MISMATCH"), "{stderr}");
    assert!(stderr.contains("Big (tower 6 3 % 8)"), "{stderr}");
}

#[test]
fn a_huge_number_in_a_family_case_goal_is_not_computed_entering_an_arm() {
    let (status, stderr) = run_within_30_s(FAMILY_GOAL, "family-goal");
    assert!(!status.success(), "check passed: {stderr}");
    assert!(stderr.contains("E-UNKNOWN-NAME"), "{stderr}");
}

#[test]
fn a_huge_number_in_a_hypothesis_is_not_computed_for_its_equations() {
    checks_within_30_s(HYPOTHESIS, "hypothesis");
}

#[test]
fn a_huge_number_plus_zero_is_not_computed_to_compare_it() {
    checks_within_30_s(ZERO_SUMMAND, "zero-summand");
}

/// `ignore True t` as a term of type `Nat`, `t` a tree of 2^40 nodes made of
/// 40 that share their parts, over the leaf `leaf`: small as a value, too
/// large to write out unless the call is computed, which drops `t`.
fn dropping_a_huge_tree(leaf: &str) -> String {
    let mut term = "ignore True v40".to_owned();
    for i in (1..40).rev() {
        term = format!("(v{} => {term}) (Node v{i} v{i})", i + 1);
    }
    format!("((v1 => {term}) (Node {leaf} {leaf}))")
}

const DROPPING: &str = "namespace Probe

type V (a: Type): Nat → Type =
  | N: V a 0
  | C (x: a) (xs: V a n): V a (Succ n)

type T = | Leaf | Num (n: Nat) | Node (l: T) (r: T)

def ignore: Bool -> T -> Nat
  | True, t => 0
  | False, t => 1

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (j: Nat) (k: Nat) = | MkBig (n: Nat)
";

/// The goal and a hypothesis of a case on an indexed family, and in a plain
/// match a hypothesis that is a function type, which is read back whole, and
/// one that mentions the matched variable.
#[test]
fn a_huge_argument_a_call_drops_is_not_written_out_entering_a_branch() {
    let (tree, mentions) = (
        dropping_a_huge_tree("Leaf"),
        dropping_a_huge_tree("(Num n)"),
    );
    let source = format!(
        "{DROPPING}
def familyGoal (m: Nat) (v: V Nat m): Big 0 {tree} := match v with
  | N => MkBig 0
  | C x xs => MkBig 1

def familyHypothesis (m: Nat) (b: Big 0 {tree}) (v: V Nat m): Nat := match v with
  | N => 0
  | C x xs => 1

def functionHypothesis (b: Nat -> Big 0 {tree}) (v: Bool): Nat := match v with
  | True => 0
  | False => 1

def mentionsMatched (n: Nat) (b: Big 0 {mentions}): Nat := match n with
  | 0 => 0
  | Succ k => k
"
    );
    checks_within_30_s(&source, "dropped-argument");
}

/// Beside a call whose number takes more words of work than a read-back is
/// allowed (here 100), so that the read-back first falls back to the calls
/// as written.
#[test]
fn a_huge_argument_a_call_drops_is_not_written_out_beside_a_large_number() {
    let tree = dropping_a_huge_tree("Leaf");
    let source = format!(
        "{DROPPING}
def f (b: Big ((tower 4 3) % 7) {tree}) (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k => k
"
    );
    let vars = [("STITCHWORT_READ_WORDS", "100")];
    let (status, stderr) = run_with(&source, "dropped-beside-number", &vars);
    assert!(status.success(), "check failed: {status}: {stderr}");
}

/// `ignore True (u => {body})` as a term of type `Nat`, small to write, where
/// `body` may use `f{levels}`, which applies `{f0}` 2^`levels` times.
fn dropping_a_costly_lambda(levels: usize, ty: &str, f0: &str, body: &str) -> String {
    let mut term = format!("ignore True ((u: Nat) => {body})");
    for i in (1..=levels).rev() {
        let f = i - 1;
        term = format!("((f{i}: {ty} -> {ty}) => {term}) ((x: {ty}) => f{f} (f{f} x))");
    }
    format!("(((f0: {ty} -> {ty}) => {term}) ((x: {ty}) => {f0}))")
}

/// A call that drops a lambda whose body is costly to evaluate, 2^30 steps
/// or squaring 3 that many times, in a goal and in a hypothesis: kept as the
/// call, it was written out with the lambda, evaluating it, and refused with
/// E-RESOURCE after minutes (SW-7450).
#[test]
fn a_costly_lambda_a_call_drops_is_not_evaluated_entering_a_branch() {
    let steps = dropping_a_costly_lambda(30, "Nat", "x", "f30 0");
    let digits = dropping_a_costly_lambda(30, "Nat", "x * x", "f30 3");
    for (name, call) in [("costly-steps", steps), ("costly-digits", digits)] {
        let source = format!(
            "namespace Probe

type V (a: Type): Nat → Type =
  | N: V a 0
  | C (x: a) (xs: V a n): V a (Succ n)

def ignore: Bool -> (Nat -> Nat) -> Nat
  | True, t => 0
  | False, t => 1

type Big (k: Nat) = | MkBig (n: Nat)

def goal (v: Bool): Big {call} := match v with
  | True => MkBig 0
  | False => MkBig 1

def hypothesis (h: Big {call}) (v: Bool): Nat := match v with
  | True => 0
  | False => 1

def familyGoal (m: Nat) (v: V Nat m): Big {call} := match v with
  | N => MkBig 0
  | C x xs => MkBig 1

def familyHypothesis (m: Nat) (h: Big {call}) (v: V Nat m): Nat := match v with
  | N => 0
  | C x xs => 1
"
        );
        checks_within_30_s(&source, name);
    }
}

/// Many arms, each reading back a hypothesis too large as written, and one
/// that holds a huge number, which stays the call however many of the first
/// have been read back computed (SW-7450). Without its equations, which
/// read each arm's types back once more, up to a limit of their own.
#[test]
fn a_huge_number_is_not_computed_after_many_read_backs_too_large() {
    let tree = dropping_a_huge_tree("Leaf");
    let (mut data, mut arms) = (String::new(), String::new());
    for i in 0..20 {
        data += &format!(" | E{i}");
        arms += &format!("  | E{i} => {i}\n");
    }
    let source = format!(
        "{DROPPING}
type E ={data}

def f (h: Nat -> Big 0 {tree}) (k: Nat -> Big 0 ((tower 7 3) % 7)) (e: E): Nat := match e with
{arms}"
    );
    let vars = [("STITCHWORT_NO_EQUATIONS", "1")];
    let (status, stderr) = run_with(&source, "many-arms", &vars);
    assert!(status.success(), "check failed: {status}: {stderr}");
}

/// The same two hypotheses, generating the equations: each arm is probed
/// under a predicate whose type holds every parameter's, so it was too large
/// to write out and held a huge number to compute, and reading it back at
/// each split computed the number (SW-7473). A match on an indexed family
/// reads its context back another way.
#[test]
fn a_huge_number_beside_a_huge_term_is_not_computed_for_the_equations() {
    let tree = dropping_a_huge_tree("Leaf");
    let hypotheses = format!("(h: Nat -> Big 0 {tree}) (k: Nat -> Big 0 ((tower 7 3) % 7))");
    let source = format!(
        "{DROPPING}
def plain {hypotheses} (v: Bool): Nat := match v with
  | True => 0
  | False => 1

def family (m: Nat) {hypotheses} (v: V Nat m): Nat := match v with
  | N => 0
  | C x xs => 1
"
    );
    checks_within_30_s(&source, "equations-huge-and-large");
}

/// A type that holds both a call that drops a costly lambda and a number, so
/// that neither way of reading it back is free (SW-7450). `tower 7 3` takes
/// minutes to compute: beside a lambda of 2^18 steps it is left as written,
/// and so is one beside a lambda of 2^12 steps, though in each of the 30 arms
/// another hypothesis takes the first turn's steps and more to write. `tower
/// 5 3` takes milliseconds, and is computed beside a lambda of 2^30 steps,
/// which would take all the operation has to write.
#[test]
fn a_type_costly_to_write_and_to_compute_is_read_back_the_cheaper_way() {
    let costly = |levels| dropping_a_costly_lambda(levels, "Nat", "x", &format!("f{levels} 0"));
    let two = "  | True => 0\n  | False => 1\n";
    let hypothesis = |levels, number| {
        format!(
            "(h{levels}: Nat -> Big ({}) ({number} % 7))",
            costly(levels)
        )
    };
    let arms: String = (0..30).map(|i| format!("  | E{i} => {i}\n")).collect();
    let data: String = (0..30).map(|i| format!(" | E{i}")).collect();
    let programs = [
        (
            "number-costlier",
            format!(
                "def f {} (v: Bool): Nat := match v with\n{two}",
                hypothesis(18, "tower 7 3")
            ),
        ),
        (
            "number-costlier-in-arms",
            format!(
                "type E ={data}\n\ndef f {} {} (e: E): Nat := match e with\n{arms}",
                hypothesis(18, "1"),
                hypothesis(12, "tower 7 3")
            ),
        ),
        (
            "lambda-costlier",
            format!(
                "def f {} (v: Bool): Nat := match v with\n{two}",
                hypothesis(30, "tower 5 3")
            ),
        ),
    ];
    for (name, program) in programs {
        let source = format!(
            "namespace Probe

def ignore: Bool -> (Nat -> Nat) -> Nat
  | True, t => 0
  | False, t => 1

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (j: Nat) (k: Nat) = | MkBig (n: Nat)

{program}"
        );
        let vars = [("STITCHWORT_NO_EQUATIONS", "1")];
        let (status, stderr) = run_with(&source, name, &vars);
        assert!(status.success(), "{name}: check failed: {status}: {stderr}");
    }
}

/// A power by squaring whose fuel is a literal, its exponent unknown until
/// the program runs. Unfolded with `e` stuck, each of the 40 levels squares
/// the base in its recursive call: 3^(2^40) in about 40 steps.
const SQUARING: &str = "namespace Probe

def fastPow: (fuel: Nat) → (b: Nat) → (e: Nat) → Nat
  | Zero, _, _ => 1
  | Succ fuel, b, e =>
    if e == 0 then 1
    else
      let half := fastPow fuel (b * b) (e / 2)
      if e % 2 == 1 then half * b else half

def scaled (bits: Nat): Nat :=
  let n := fastPow 40 3 (bits * 100 / 158)
  n + n
";

/// Looking for a `let`'s value in the terms after it, to fold it back to
/// the variable, read the value back computed as well as written. That
/// read is limited in steps, which the squarings hardly use, so `check`
/// multiplied on for minutes (SW-7595).
#[test]
fn a_let_of_a_power_by_squaring_is_not_computed_to_fold_it_back() {
    checks_within_30_s(SQUARING, "squaring-let");
}

fn checks_within_30_s(source: &str, name: &str) {
    let (status, stderr) = run_within_30_s(source, name);
    assert!(status.success(), "check failed: {status}: {stderr}");
}

/// Checks `source`, killing the check if it takes over 30 s (a failure: it
/// computed the huge number); its exit status and error output.
fn run_within_30_s(source: &str, name: &str) -> (std::process::ExitStatus, String) {
    run_with(source, name, &[])
}

/// [`run_within_30_s`] with the environment variables `vars` set.
fn run_with(source: &str, name: &str, vars: &[(&str, &str)]) -> (std::process::ExitStatus, String) {
    let dir = std::env::temp_dir().join(format!("stitchwort-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("probe.sw");
    std::fs::write(&path, source).expect("write source");
    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("check")
        .arg("--cache-dir")
        .arg(dir.join("cache"))
        .arg(&path)
        .envs(vars.iter().copied())
        .stdout(Stdio::null())
        .stderr(std::fs::File::create(dir.join("stderr")).expect("create stderr file"))
        .spawn()
        .expect("run stitchwort");
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait") {
            break Some(status);
        }
        if start.elapsed() > Duration::from_secs(30) {
            child.kill().expect("kill the check");
            child.wait().expect("reap");
            break None;
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let stderr = std::fs::read_to_string(dir.join("stderr")).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&dir);
    let status = status.expect("check took over 30 s: it computed the huge number");
    (status, stderr)
}
