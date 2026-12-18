//! The type checker computes only what it needs
//! (docs/proposals/checker-evaluation.md): checking a program whose types
//! don't need the value of a closed expression must not compute it. So the
//! deterministic counts (evaluation steps, recursive-pass visits) and the
//! size and depth of the elaborated program must be the same whatever the
//! size of that expression's input.

use stitchwort_bench::STACK;
use stitchwort_core::Term;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::render::render;

/// What checking one program took and made.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
struct Measured {
    /// Evaluation steps (`Budget::total_work`).
    steps: u64,
    /// Levels of recursive passes (`Budget::total_visits`).
    visits: u64,
    /// Nodes in the program's elaborated definitions (types and bodies).
    size: usize,
    /// The deepest of them.
    depth: usize,
}

/// The number of nodes in `term`, and its depth.
fn size_and_depth(term: &Term) -> (usize, usize) {
    let (mut size, mut depth) = (0, 0);
    let mut pending = vec![(term, 1)];
    while let Some((t, d)) = pending.pop() {
        size += 1;
        depth = depth.max(d);
        t.for_each_child(|child, _| pending.push((child, d + 1)));
    }
    (size, depth)
}

/// Checks `program`, which must check, and measures it.
fn measure(program: String) -> Measured {
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let g = &session.elab.ev();
        let (steps, visits) = (
            g.machine.budget.total_work(),
            g.machine.budget.total_visits(),
        );
        let defs = g.env.defs().len();
        if let Err(ds) = session.load("work.sw", &program) {
            let shown: String = ds
                .iter()
                .map(|d| render(&session.sources, d, false))
                .collect();
            panic!("{program}\ndidn't check:\n{shown}");
        }
        let g = &session.elab.ev();
        let (mut size, mut depth) = (0, 0);
        for def in &g.env.defs()[defs..] {
            for term in std::iter::once(def.ty()).chain(def.body().map(|b| &**b)) {
                let (s, d) = size_and_depth(term);
                size += s;
                depth = depth.max(d);
            }
        }
        Measured {
            steps: g.machine.budget.total_work() - steps,
            visits: g.machine.budget.total_visits() - visits,
            size,
            depth,
        }
    })
}

/// `body`, after a definition `cost` whose value takes work proportional to
/// `n` to compute.
fn with_cost(n: usize, body: &str) -> String {
    format!(
        "import Std (List, Nat, Result, Text)\ndef cost : Nat := List.length (List.range 0 {n})\n{body}\n"
    )
}

/// Programs whose checking must not compute `cost`: the note's table, rows
/// 4–7 and 12 (operation calls, dot notation, decisions).
const CONSTANT: &[(&str, &str)] = &[
    (
        "print",
        "def main () : {IO} () := IO.print (Nat.toText cost)",
    ),
    (
        "two prints",
        "def main () : {IO} () :=\n  IO.print (Nat.toText cost)\n  IO.print (Nat.toText cost)",
    ),
    ("dot", "def x : Text := cost.toText"),
    ("dot, then an argument", "def x : Nat := cost.max 3"),
    ("==", "def b : Bool := cost == 5"),
    ("!=", "def b : Bool := cost != 5"),
    ("if ==", "def y : Nat := if cost == 5 then 1 else 2"),
    ("&& on comparisons", "def b : Bool := cost < 5 && 3 < 4"),
    ("not", "def b : Bool := not (cost <= 5)"),
    (
        "a comparison as a Bool",
        "def b : Bool := List.any [1, 2] (n => n < cost)",
    ),
    ("test", "test \"length\" := cost == 200000"),
    // Types that mention `cost` without needing its value. These used to
    // compute it, in the kernel; it now compares `cost` with `cost` as a
    // call, by its (no) arguments (docs/proposals/folded-calls.md, stage 4).
    // The branches assume a proof of `cost < 5`.
    ("if <", "def y : Nat := if cost < 5 then 1 else 2"),
    (
        "V cost",
        "type V (n : Nat) = { xs : List Nat }\n\ndef mk (n : Nat) : V n := { xs = [] }\n\n\
         def big (u : ()) : V cost := mk cost",
    ),
    (
        "byComputing",
        "def big (u : ()) : cost = cost := byComputing",
    ),
    // A closed statement proved by a general lemma: the kernel compares the
    // lemma's instance with the statement call by call (D3680).
    (
        "a closed statement by a general lemma",
        "type Box = { n : Nat }\n\ndef Box.same (b : Box) : b = b := byComputing\n\n\
         def box : Box := { n = cost }\n\ndef p : box = box := box.same",
    ),
    // A `match` looks for its scrutinee in the goal and hypotheses, but
    // needn't compute it to see it can't be there: `main`'s goal mentions no
    // `Nat` or `Result` (SW-1096). The second ran `cost` handled operations
    // in the checker's evaluator.
    (
        "match in main",
        "def main () : {IO} () :=\n  match cost with\n    | 0 => IO.print \"none\"\n    \
         | _ => IO.print \"some\"",
    ),
    (
        "match in main on a handled computation",
        "ability C where\n  next : () -> {C} Nat\n\n\
         def C.run (prog : () -> {C} Nat) : Result Nat Text :=\n  \
         handle prog () with\n    | return x => Ok x\n    | C.next u, k => k 1\n\n\
         def loop (n : Nat) (acc : Nat) : {C} Nat :=\n  match n with\n    \
         | Zero => acc\n    | Succ m => loop m (acc + C.next ())\n\n\
         def main () : {IO} () :=\n  match C.run (() => loop cost 0) with\n    \
         | Ok n => IO.print \"done\"\n    | Err e => IO.print \"failed\"",
    ),
];

/// The same shapes where the type depends on the value: they must still
/// check, computing it.
const NEEDED: &[(&str, &str)] = &[
    (
        "an operation whose result type depends on its argument",
        "def T : Nat -> Type\n  | 0 => Nat\n  | _ => Text\n\n\
         ability Dep where\n  fetch : (n : Nat) -> {Dep} T n\n\n\
         def f () : {Dep} Text := fetch (cost + 1)",
    ),
    // The result type `T box.n` is `Text` only once `box.n` is known. One
    // that only mentions the receiver (`box = box`) is compared as calls and
    // doesn't need its value (D3680).
    (
        "dot notation whose result type depends on the receiver",
        "type Box = { n : Nat }\n\ndef T : Nat -> Type\n  | 0 => Nat\n  | _ => Text\n\n\
         ability Dep where\n  fetch : (n : Nat) -> {Dep} T n\n\n\
         def Box.fetch (b : Box) : {Dep} T b.n := fetch b.n\n\n\
         def box : Box := { n = cost + 1 }\n\ndef f () : {Dep} Text := box.fetch",
    ),
];

/// Measures each program with `cost` over 2,000 and 20,000 elements.
fn measured(cases: &[(&'static str, &str)]) -> Vec<(&'static str, Measured, Measured)> {
    cases
        .iter()
        .map(|(name, body)| {
            let small = measure(with_cost(2_000, body));
            let large = measure(with_cost(20_000, body));
            println!("{name}: {small:?} / {large:?}");
            (*name, small, large)
        })
        .collect()
}

#[test]
fn checking_does_not_compute_unneeded_values() {
    let grew: Vec<String> = measured(CONSTANT)
        .into_iter()
        .filter(|(_, small, large)| small != large)
        .map(|(name, small, large)| format!("{name}: {small:?} became {large:?}"))
        .collect();
    assert!(
        grew.is_empty(),
        "checking grew with the input:\n{}",
        grew.join("\n")
    );
}

/// Where the type needs the value, it's computed as before.
#[test]
fn checking_computes_needed_values() {
    for (name, small, large) in measured(NEEDED) {
        assert!(
            large.steps > small.steps,
            "{name}: expected checking to compute `cost`"
        );
    }
}

/// The note's row 13: the decision search used to solve the hidden list
/// arguments of `List.decEq` to the computed lists, which became 100,000-deep
/// literals in the program, too deep for the kernel.
#[test]
fn comparing_closed_lists_keeps_the_program_small() {
    let program = |n: usize| {
        format!(
            "import Std (List)\ndef big (u : ()) : Bool := List.range 0 {n} == List.range 0 {n}\n"
        )
    };
    let small = measure(program(20_000));
    let large = measure(program(100_000));
    println!("List.range == List.range: {small:?} / {large:?}");
    assert_eq!(small, large);
}

/// Checks `program(n)` for 5, 7, 9 and 11 elements: the growth from 7 to 9
/// and from 9 to 11, in steps and in size.
fn growth(what: &str, program: impl Fn(usize) -> String) -> [(u64, usize); 2] {
    let m: Vec<Measured> = [5, 7, 9, 11].iter().map(|&n| measure(program(n))).collect();
    println!("{what}: {m:?}");
    [1, 2].map(|i| (m[i + 1].steps - m[i].steps, m[i + 1].size - m[i].size))
}

/// Section 9.2 of the note: a library function that wrote its recursive call
/// (or its accumulator) in both branches of an `if` made a value that
/// doubled with every element when the condition couldn't be decided, here
/// because it mentions variables, and solving the hidden argument of
/// `Eq.trans` copied it into the program. `List.filter` and `List.count` now
/// write it once, so checking grows linearly: two more elements add about as
/// much as the two before did (they used to add four times as much).
#[test]
fn stuck_conditions_keep_filter_and_count_linear() {
    let theorem = |f: &str, n: usize| {
        let side = format!("List.{f} (List.rangeFrom {n} 2) (n => k * n <= size)");
        format!(
            "import Std (List)\ntheorem t (k : Nat) (size : Nat) : {side} = {side} := Std.Eq.trans byComputing byComputing\n"
        )
    };
    for f in ["filter", "count"] {
        let [(steps1, size1), (steps2, size2)] = growth(f, |n| theorem(f, n));
        assert!(
            steps2 <= steps1 * 3 / 2 && size2 <= size1 * 3 / 2,
            "{f}: checking grew faster than linearly: steps +{steps1} then +{steps2}, \
             size +{size1} then +{size2}"
        );
    }
}

/// SW-321: `k * x` for a literal `k` and an unknown `x` stays folded as the
/// call (`value.rs` `folds_call`), so a type that mentions it costs the same
/// whatever `k` is. It used to unfold `k` times, into `x + (x + ... + 0)`:
/// 14.4M steps for `100000 * x`, and a stack overflow for `1000000 * x`.
#[test]
fn literal_times_unknown_stays_folded() {
    let program = |k: u64| format!("theorem t (x: Nat) (h: {k} * x <= 5): {k} * x <= 5 := h\n");
    let small = measure(program(1_000));
    let large = measure(program(100_000));
    let huge = measure(program(1_000_000));
    println!("k * x: {small:?} / {large:?} / {huge:?}");
    assert_eq!(small, large);
    assert_eq!(small, huge);
}

/// SW-5634: `arithmetic` on `k * t` for a literal `k` and a `t` that isn't a
/// variable, which computes to `k` copies of `t` added up. It recognises the
/// copies by reading them back with their calls folded, and also when `t`
/// is itself a sum (here `(m + 1) * (l + 1)` computes to
/// `Succ (m + (m + 1) * l)`), so `t` is quoted once. It used to read each
/// copy back unfolded, and to quote a sum's copies one by one: with
/// `Nat.log2 (m + 1)` in `t`, whose unfolding is some hundreds of thousands
/// of steps, that was 362 million steps for `k = 686` (a cost bound's
/// constant, AoC 2026 day 1).
#[test]
fn arithmetic_reads_the_copies_of_a_literal_multiple_once() {
    let program = |k: u64| {
        let bound = format!("{k} * ((m + 1) * (Nat.log2 (m + 1) + 1))");
        format!(
            "import Std (Nat)\n\ntheorem t ∀ (m t: Nat) (h: t ≤ {bound}): t ≤ {bound} + 2 := arithmetic [h]\n"
        )
    };
    let small = measure(program(86));
    let large = measure(program(686));
    println!("k * (a sum with a log): {small:?} / {large:?}");
    // Both counts include loading the library `arithmetic` uses.
    let grew = large.steps - small.steps;
    assert!(
        grew < 6_000_000,
        "checking took {grew} more steps for 600 more copies"
    );
    // Copies of a sum written out are read the same way, and still prove;
    // so do more copies of a sum than the 1000 `k * t` is taken up to,
    // the ones past it read as sums.
    let written = [
        "theorem over ∀ (x y t: Nat) (h: t ≤ 1001 * (x + y)): t ≤ 1001 * (x + y) + 1 := arithmetic [h]",
        "theorem two ∀ (x y: Nat): (x + y) + (x + y) = 2 * (x + y) := arithmetic",
        "theorem three ∀ (x y: Nat): (x + y) + ((x + y) + (x + y)) = x * 3 + y * 3 := arithmetic",
        "theorem notCopies ∀ (x y z: Nat): (x + y) + ((x + y) + (x + z)) = x * 3 + y * 2 + z := arithmetic",
    ];
    measure(written.join("\n") + "\n");
}

/// SW-5979: `arithmetic` asks of every sum `a + (b + …)` in a fact whether
/// it is copies of `a`, and so compares `a` and `b`. It used to read them
/// back unfolded when they differed folded, which for a bound such as
/// `(3 * Nat.log2 (size + 1) + 3) * (b + 35)`, with `size` a fold's, is some
/// hundreds of thousands of steps a fact: 221 million steps for std's
/// `Set.foldInsertTimeAtMost`, whose local lemmas each read every such fact
/// in scope. Here each fact in scope costs what reading its atom does.
#[test]
fn arithmetic_compares_the_parts_of_a_sum_folded() {
    let program = |facts: u32| {
        let hypotheses: String = (0..facts)
            .map(|i| {
                format!(
                    "    (h{i}: t ≤ (3 * Nat.log2 ((List.foldLeft xs s (s x => s.insert x)).size + 1) + 3) * (b + {}))\n",
                    35 + i
                )
            })
            .collect();
        format!(
            "import Std (List, Nat, Set)\n\ntheorem t ∀ (xs: List Nat) (s: Set Nat) (b t: Nat)\n{hypotheses}    : t + 1 ≤ t + 2 := arithmetic\n"
        )
    };
    let one = measure(program(1));
    let eight = measure(program(8));
    println!("facts with a fold's log in scope, 1 / 8: {one:?} / {eight:?}");
    let grew = eight.steps - one.steps;
    // 3.4 million with the parts compared folded, 8.0 million before.
    assert!(
        grew < 5_000_000,
        "checking took {grew} more steps for 7 more facts in scope"
    );
}

/// SW-1153: a `match` with a `let`-bound list before it, whose arm returns
/// the list's length. The arm's generated equation is proved by comparing
/// `f.%match1 0 xs`, unfolded to `Succ (List.length …)`, with `List.length
/// (List.replicate n 'a')`; comparing them as numbers forced every `Succ`,
/// counting the whole list on both sides (1.7M steps for 20,000 elements),
/// where unfolding the other side a step makes both `Succ` of the same call
/// (`native::compare_lazily`). What's left grows a little with the list,
/// outside that comparison, so this bounds the growth rather than asking
/// for none.
#[test]
fn comparing_a_counted_list_counts_it_only_as_needed() {
    let program = |n: usize| {
        format!(
            "import Std (List)\n\ndef f (n : Nat) : Nat :=\n  let xs := List.replicate {n} 'a'\n  \
             match n with\n    | 0 => List.length xs\n    | 1 => 2\n    | _ => 1\n"
        )
    };
    let small = measure(program(2_000));
    let large = measure(program(20_000));
    println!("length of a let-bound list: {small:?} / {large:?}");
    let grew = large.steps - small.steps;
    assert!(
        grew < 50_000,
        "checking took {grew} more steps for 18,000 more elements"
    );
}

// test-alloc: global allocator is stitchwort_bench::alloc::Counting, which wraps mimalloc.

// Lazy natives (docs/proposals/lazy-natives.md, SW-6074, SW-6110, SW-6111):
// a native such as `<` over a definition that takes work to compute ran as
// soon as it had its arguments, which computed the definition even where the
// statement only mentions it; now it waits as a glued call. These are the
// note's probes as step budgets. The budget is what the lazy design should
// meet; the probes that miss it are ignored, naming what they wait for, with
// the counts measured (5 Dec 2026) beside each.

/// The most evaluation steps one operation of a probe may take, so a probe
/// that misses its budget fails in seconds instead of running on.
const PROBE_CAP: u64 = 400_000_000;

/// What the probes use from the library. The library's definitions are
/// elaborated the first time a program names them, which took 63 million
/// steps for `Set` alone, so a probe loads this first and counts only its own
/// program.
const WARM_UP: &str = "import Std (Exists, Graph, List, Nat, Set)\n\n\
    def warm1 (k: Set Nat): Nat := (k.filter (< 3)).union k |> .sum\n\n\
    def warm2: Graph Nat := Graph.fromNeighbours (v => [v]) (0 ..< 3)\n\n\
    def warm3: Nat := (warm2.reachable [0]).sum\n\n\
    theorem warm4 ∀ (s: Set Nat): Set.sum s = List.sum s.toList :=\n  \
    Std.Eq.trans (Set.sumByToList s (k => k)) (Std.Eq.flipped (List.sumIsSumBy s.toList))\n\n\
    def warm5 (k: Set Nat): Nat := (0 ..< 3).count (value => value ∉ k)\n";

/// The steps checking `program` takes after [`WARM_UP`], or what stopped it.
/// The program is checked under `PROBE_CAP` steps.
fn probe_steps(program: &str) -> Result<u64, String> {
    let program = program.to_string();
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        session.elab.options.limits.work = PROBE_CAP;
        if let Err(ds) = session.load("warm.sw", WARM_UP) {
            let shown: String = ds
                .iter()
                .map(|d| render(&session.sources, d, false))
                .collect();
            panic!("the warm-up didn't check:\n{shown}");
        }
        let before = session.elab.ev().machine.budget.total_work();
        let loaded = session.load("work.sw", &program);
        let steps = session.elab.ev().machine.budget.total_work() - before;
        match loaded {
            Ok(_) => Ok(steps),
            Err(ds) => Err(format!(
                "after {steps} steps: {}",
                ds.iter()
                    .map(|d| render(&session.sources, d, false))
                    .collect::<String>()
            )),
        }
    })
}

/// Checks `program` and asserts it took fewer than `budget` steps.
fn assert_steps_under(name: &str, program: &str, budget: u64) {
    match probe_steps(program) {
        Ok(steps) => {
            println!("{name}: {steps} steps (budget {budget})");
            assert!(steps < budget, "{name}: {steps} steps, budget {budget}");
        }
        Err(why) => panic!("{name} didn't check within {PROBE_CAP} steps, {why}"),
    }
}

/// A count over 10,000 values, as day 5's measure of how much is left to
/// find, and a set that grows.
const UNSEEN: &str = "import Std (Exists, Graph, List, Nat, Set)\n\n\
    def limit: Nat := 10000\n\n\
    def unseen (known: Set Nat): Nat := (0 ..< limit).count (value => value ∉ known)\n\n\
    def grow (known: Set Nat): Set Nat := known.filter (< limit)\n\n";

fn unseen_program(theorems: &str) -> String {
    format!("{UNSEEN}{theorems}\n")
}

/// a1: a hypothesis of exactly the statement's type is the proof. With an
/// ordinary definition in place of `<` the same theorem takes 397 steps.
///
/// Main: 23.6 M steps; the experiment patch: 4,373; lazy natives (stage 1):
/// 4.1 M, all in the unifier's `native::compare`; with the unifier on
/// `compare_lazily` (stage 2): 4,373.
#[test]
fn a_comparison_of_counts_is_a_hypothesis_without_counting() {
    assert_steps_under(
        "a1",
        &unseen_program(
            "theorem a1 ∀ (known: Set Nat) (h: unseen (known.union (grow known)) < unseen known):\n    \
             unseen (known.union (grow known)) < unseen known :=\n  h",
        ),
        100_000,
    );
}

/// a8: the native itself, `Nat.leq 1 (unseen known) = True`.
///
/// Main: 17.6 M steps; the experiment patch and lazy natives (stage 1):
/// 3,296.
#[test]
fn nat_leq_over_a_count_is_a_hypothesis_without_counting() {
    assert_steps_under(
        "a8",
        &unseen_program(
            "theorem a8 ∀ (known: Set Nat) (h: Nat.leq 1 (unseen known) = True):\n    \
             Nat.leq 1 (unseen known) = True :=\n  h",
        ),
        100_000,
    );
}

/// a9: the shape `decreasing` generates, `measure x < k`: the call is under
/// the `Succ` of `Nat.leq (Succ (unseen known)) k`, which is not itself a
/// call (the note's section 1, correction 2).
///
/// Main: 11.9 M steps; the experiment patch: 11.7 M, unchanged, as the
/// note's correction 2 says; lazy natives (stage 1): 4.1 M, in the
/// unifier; with stage 2: 3,405.
#[test]
fn a_count_below_a_bound_is_a_hypothesis_without_counting() {
    assert_steps_under(
        "a9",
        &unseen_program(
            "theorem a9 ∀ (known: Set Nat) (k: Nat) (h: unseen known < k): unseen known < k := h",
        ),
        100_000,
    );
}

/// A `decreasing` definition whose measure is the 10,000-count, with the
/// obligation taken from a hypothesis: checking the recursion computes the
/// measure in the kernel for each recursive call (the diagnosis's site 4).
///
/// Main: 220 M steps; the experiment patch: 95 M; lazy natives (stage 1):
/// 61 M; with stage 2: 57 M. What is left is conversion between
/// `Nat.leq (Succ (unseen x)) (Succ k)` (from `h: unseen x < Succ k`) and
/// `Nat.leq (unseen x) k`: two calls of the native with different
/// arguments are both run, and the native reads each number in full,
/// `unseen x` included, before taking off the shared `Succ`
/// (docs/proposals/lazy-natives.md, finding 3).
#[test]
#[ignore = "lazy natives: the kernel's check of decreasing code (the note's site 4)"]
fn a_decreasing_measure_is_not_computed_by_checking_the_recursion() {
    assert_steps_under(
        "decreasing",
        &unseen_program(
            "def explore (known: Set Nat) (next: Set Nat → Set Nat)\n    \
             (shrinks: ∀ (s: Set Nat) => unseen (next s) < unseen s): Nat\n    \
             decreasing unseen known\n:=\n  \
             if known.contains 0 then 0\n  \
             else explore (next known) next shrinks [decreasing := shrinks known]",
        ),
        100_000,
    );
}

/// a4: a `match` on an ∃ under a goal `unseen … < unseen …` (it ran out of
/// resources on main for day 5).
///
/// Main: 39.4 M steps; the experiment patch: 7,004; lazy natives (stage 1):
/// 6.2 M; with stage 2: 7,004.
#[test]
fn matching_on_an_exists_under_a_count_comparison_does_not_count() {
    assert_steps_under(
        "a4",
        &unseen_program(
            "theorem a4 ∀ (known: Set Nat) (e: ∃ (v: Nat) => v ∈ known)\n    \
             (h: ∀ (v: Nat) (m: v ∈ known) => unseen (known.union (grow known)) < unseen known):\n    \
             unseen (known.union (grow known)) < unseen known :=\n  \
             match e with\n    | Witness v m => h v m",
        ),
        100_000,
    );
}

/// a4 as AoC 2026 day 5 first wrote it (SW-6074): the scrutinee mentions
/// `known`, as the hypothesis `h` does, so the generalisation reads `h`'s
/// type unfolded to look for the scrutinee in it, and the count makes that
/// read run to the size limit (2,000,000 nodes) before the type is read as
/// written. The budget pins that this happens once a `match`: it happened
/// twice, once to look for unknowns (`blocker`) and once for the
/// occurrence test.
///
/// Main: 45.2 M steps; reading the type once (SW-6113): 25.2 M; that read
/// capped at 2 M steps (SW-6127): 7.2 M.
#[test]
fn matching_on_a_proof_about_the_counted_set_reads_a_hypothesis_once() {
    assert_steps_under(
        "a4b",
        &unseen_program(
            "theorem a4b ∀ (known: Set Nat) (ne: known.isEmpty = False)\n    \
             (h: ∀ (v: Nat) (m: v ∈ known) => unseen (known.union (grow known)) < unseen known):\n    \
             unseen (known.union (grow known)) < unseen known :=\n  \
             match Set.memOfNotEmpty known ne with\n    | Witness v m => h v m",
        ),
        35_000_000,
    );
}

/// a3: the same through `Exists.elim`; one more place in the unifier forces
/// the comparison (3.9 M under the experiment).
///
/// Main: 39.6 M steps; the experiment patch: 3.9 M; lazy natives (stage 1):
/// 8.4 M; with stage 2: 7,561.
#[test]
fn exists_elim_under_a_count_comparison_does_not_count() {
    assert_steps_under(
        "a3",
        &unseen_program(
            "theorem a3 ∀ (known: Set Nat) (e: ∃ (v: Nat) => v ∈ known)\n    \
             (h: ∀ (v: Nat) (m: v ∈ known) => unseen (known.union (grow known)) < unseen known):\n    \
             unseen (known.union (grow known)) < unseen known :=\n  \
             Exists.elim e (v m => h v m)",
        ),
        100_000,
    );
}

/// Day 5's step in a std-only program: a graph over 10,000 vertices from
/// `Graph.fromNeighbours`, and a theorem about its `reachable` set whose
/// proof only unfolds `total` once. The `<` in the filter that keeps edges
/// onto listed vertices (`List.memRange`) must not run the search.
///
/// Main: out of resources at 400 M steps (`PROBE_CAP`), and the same under
/// the experiment patch and lazy natives (stage 1). Neither place that
/// runs the search is a native: `byComputing` on two closed sides compares
/// them evaluated unglued (`same_unglued` in the elaborator's `check.rs`),
/// which runs the search by design; and checking `Std.Eq.trans`'s
/// arguments, the unifier forces two values it couldn't match by their
/// parts (`forced_rules` in `unify.rs`, from `unifies_with_instances`).
///
/// The unifier's part is fixed (SW-6198, the probe below). What is left is
/// `byComputing` on two closed sides, which the elaborator and the kernel
/// both decide by computing them (SW-3930): over 2,000 M steps.
#[test]
#[ignore = "byComputing on closed sides computes them, by design (SW-3930)"]
fn unfolding_a_definition_over_a_reachable_set_does_not_search() {
    assert_steps_under(
        "graph",
        &unseen_program(
            "def chain: Graph Nat := Graph.fromNeighbours (v => [v + 1, v * 2]) (0 ..< limit)\n\n\
             def total: Nat := (chain.reachable [0]).sum\n\n\
             theorem totalIsListSum: total = ((chain.reachable [0]).toList).sum :=\n  \
             Std.Eq.trans (byComputing: total = Set.sumBy (chain.reachable [0]) (k => k))\n    \
             (Std.Eq.trans (Set.sumByToList (chain.reachable [0]) (k => k))\n      \
             (Std.Eq.flipped (List.sumIsSumBy ((chain.reachable [0]).toList))))",
        ),
        1_000_000,
    );
}

/// The graph probe above with its `byComputing` step a hypothesis: the
/// rest of the chain of equations, over the closed graph, with the set
/// written out (`inline`) and named (`named`). Checking `Std.Eq.trans`'s
/// second argument, the unifier compared two calls of `Set.sumBy` (then
/// `List.sum`) whose arguments unify only by solving the set's order
/// dictionary, still to be found, so it compared their unfoldings first,
/// which ran the search; and, with the set named, it met `?y`, solved as
/// `List.sumBy reached.toList (k => k)`, against that call made again, and
/// forced both sides.
///
/// Main: over 2,000 M steps each by `check --timings`; with the type reads
/// capped (SW-6198): `inline` 2,191.8 M, `named` 1,308.1 M; with the
/// unfoldings of such calls capped at 2 M steps (then solved from their
/// arguments) and a solved unknown compared with a call of its solution's
/// definition by arguments, solving nothing (SW-6198): 8.0 M and 2.0 M.
#[test]
fn a_chain_of_equations_over_a_closed_graph_does_not_search() {
    assert_steps_under(
        "closed chain",
        &unseen_program(
            "def chain: Graph Nat := Graph.fromNeighbours (v => [v + 1, v * 2]) (0 ..< limit)\n\n\
             def total: Nat := (chain.reachable [0]).sum\n\n\
             theorem inline ∀ (h: total = Set.sumBy (chain.reachable [0]) (k => k)):\n    \
             total = ((chain.reachable [0]).toList).sum :=\n  \
             Std.Eq.trans h\n    \
             (Std.Eq.trans (Set.sumByToList (chain.reachable [0]) (k => k))\n      \
             (Std.Eq.flipped (List.sumIsSumBy ((chain.reachable [0]).toList))))\n\n\
             def reached: Set Nat := chain.reachable [0]\n\n\
             theorem named ∀ (h: total = Set.sumBy reached (k => k)): total = reached.toList.sum :=\n  \
             Std.Eq.trans h\n    \
             (Std.Eq.trans (Set.sumByToList reached (k => k))\n      \
             (Std.Eq.flipped (List.sumIsSumBy reached.toList)))",
        ),
        15_000_000,
    );
}

/// AoC 2026 day 5's last `calc` step (SW-6122): a lemma about the listed
/// reachable set, used through a dot call, leaves its `Add` dictionary to
/// find, and the scan for dictionaries ready to find reads the lemma's
/// type back. Unfolded, that read builds the graph's 10,000 vertices. The
/// neighbours are a variable, as day 5's buttons are, so the search itself
/// is stuck and the unifier (which only forces the head) stays cheap.
///
/// Main: 442.9 M steps by `check --timings` (over `PROBE_CAP` here; day 5's
/// own graph: 221.6 M); the scan's read capped at 2 M steps (SW-6122): 4.0 M.
#[test]
fn finding_a_dictionary_does_not_build_the_graph_its_type_mentions() {
    assert_steps_under(
        "dictionary scan",
        &unseen_program(
            "def listed (next: Nat → List Nat): List Nat :=\n  \
             ((Graph.fromNeighbours next (0 ..< limit)).reachable [0]).toList\n\n\
             theorem listedSum ∀ (next: Nat → List Nat):\n    \
             (listed next).sumBy (key => key) = (listed next).sum :=\n  \
             (List.sumIsSumBy (listed next)).flipped",
        ),
        5_000_000,
    );
}

/// AoC 2026 day 5's `part2Members` as first written (SW-6127): a `match`
/// on a proof that a value is reachable, under a hypothesis that it is in
/// the listed reachable set. The occurrence test reads the hypothesis's
/// type, the scrutinee's type and the scrutinee itself back in normal
/// form, and each read builds the graph's 10,000 vertices; so does the
/// kernel's check of the motive, which evaluated the scrutinee's type with
/// calls unglued. As in the dictionary probe, the neighbours are a
/// variable.
///
/// Main: 2,428.1 M steps by `check --timings` (over `PROBE_CAP` here);
/// those reads capped at 2 M steps each: 109.1 M, 96.7 M of it the motive
/// check; that check glued (SW-6127): 12.4 M, 8 M of it the four capped
/// reads.
#[test]
fn matching_on_a_proof_of_reachability_does_not_build_the_graph() {
    assert_steps_under(
        "reachability match",
        &unseen_program(
            "theorem fromZero ∀ (next: Nat → List Nat) (value: Nat)\n    \
             (member: value ∈ ((Graph.fromNeighbours next (0 ..< limit)).reachable [0]).toList):\n    \
             ∃ (source: Nat) => source ∈ [0] :=\n  \
             let graph := Graph.fromNeighbours next (0 ..< limit)\n  \
             let reached := graph.reachable [0]\n  \
             let listed: (value ∈ reached.toList) ↔ (value ∈ reached) := Set.memToList reached value\n  \
             let found: (value ∈ reached) ↔ graph.Reachable [0] value := \
             Graph.reachableIff graph [0] value\n  \
             let Witness source (Witness path (Both isSource walked)) := \
             found.forward (listed.forward member)\n  \
             Witness source isSource",
        ),
        20_000_000,
    );
}

/// A type that mentions a call whose value is small but takes about 115 M
/// steps to compute (`heavy`), read back where the elaborator keeps a term
/// that need only be convertible (`check::quote_or_written`): the type a
/// `calc` is at, an equation's type, a `match`'s scrutinee type. Each read
/// computed `heavy` before the node cap could stop it.
///
/// Main: over `PROBE_CAP` (`check --timings`: `viaCalc` 459.6 M steps,
/// `sameWrap` 229.8 M, `size` 114.9 M); the read capped at 2 M steps inside
/// `quote_or_written` (SW-6198): 4.0 M, 2.0 M and 2.0 M.
#[test]
fn reading_a_type_that_mentions_a_slow_call_does_not_compute_it() {
    assert_steps_under(
        "slow type",
        "import Std (Eq, Nat)\n\n\
         type Tree = | Leaf (n: Nat) | Node (left: Tree) (right: Tree)\n\n\
         def heavy: Nat := (0 ..< 300000).count (v => v % 7 == 0)\n\n\
         def slow (x: Nat): Tree := Node (Leaf x) (Leaf heavy)\n\n\
         type Wrap (t: Tree) = | MkWrap (n: Nat)\n\n\
         def make (x: Nat): Wrap (slow x) := MkWrap x\n\n\
         theorem viaCalc ∀ (x: Nat): make x = make x := calc make x\n  _ = make x\n\n\
         theorem sameWrap ∀ (x: Nat) (w: Wrap (slow x)): w = w := byComputing\n\n\
         def size (x: Nat) (w: Wrap (slow x)): Nat := match w with | MkWrap n => n\n",
        12_000_000,
    );
}

/// A variable whose type mentions a call that takes about 115 M steps to
/// compute (`w: Wrap (slow x)`), used in a statement that a check only
/// accepts or rejects. Unglued, the kernel evaluates `w`'s type with its
/// calls computed to check `size x w`. The program costs about 2.17 M steps
/// without the theorem, 2.0 M of it `size`'s own capped type read.
fn glued_program(theorem: &str) -> String {
    format!(
        "import Std (Eq, Nat)\n\n\
         type Tree = | Leaf (n: Nat) | Node (left: Tree) (right: Tree)\n\n\
         def heavy: Nat := (0 ..< 300000).count (v => v % 7 == 0)\n\n\
         def slow (x: Nat): Tree := Node (Leaf x) (Leaf heavy)\n\n\
         type Wrap (t: Tree) = | MkWrap (n: Nat)\n\n\
         def size (x: Nat) (w: Wrap (slow x)): Nat := match w with | MkWrap n => n\n\n\
         {theorem}\n"
    )
}

/// `rewrite`'s motive check (`rewrite::check_motive`).
///
/// The theorem (`check --timings`), main: 302.4 M steps; checked glued
/// (SW-6200): 2,100.
#[test]
fn a_rewrite_motive_is_checked_without_computing_a_variables_type() {
    assert_steps_under(
        "rewrite motive",
        &glued_program(
            "theorem motive ∀ (x a b: Nat) (w: Wrap (slow x)) (h: a = b): \
             size x w + a = size x w + b := rewrite h",
        ),
        4_000_000,
    );
}

/// Whether an `if`'s expected type is a proposition (`check::proof_expected`).
///
/// The theorem (`check --timings`), main: 201.6 M steps; checked glued
/// (SW-6200): 1,552.
#[test]
fn an_if_proving_a_proposition_does_not_compute_a_variables_type() {
    assert_steps_under(
        "if proof",
        &glued_program(
            "theorem viaIf ∀ (p: Nat → Prop) (x: Nat) (w: Wrap (slow x)) (h: p (size x w)): \
             p (size x w) := if x == 0 then h else h",
        ),
        4_000_000,
    );
}

/// Whether `byFacts`'s goal is a proposition (`cases::is_proposition`).
///
/// The theorem (`check --timings`), main: 201.6 M steps; checked glued
/// (SW-6200): 1,116.
#[test]
fn by_facts_tells_a_proposition_without_computing_a_variables_type() {
    assert_steps_under(
        "byFacts proposition",
        &glued_program(
            "theorem facts ∀ (p: Nat → Prop) (x: Nat) (w: Wrap (slow x)) (h: p (size x w)): \
             p (size x w) := byFacts",
        ),
        4_000_000,
    );
}

/// Computing through `xs.map f` in a proof costs a small multiple of a
/// hand-written recursion's steps (SW-6505). `List.map`'s pure use goes
/// through two `Effect.bindDv` (six arguments) and two `Effect.bindIn` an
/// element; applied one argument at a time, those arguments made a pass
/// over 400 elements cost 5.4 times the hand recursion's (178k steps against
/// 33k); taken as one call, 2.7 times; with the row eliminators at the pure
/// row taken straight to their reducts (SW-7230), 1.7 times (30.6k against
/// 17.7k).
#[test]
fn a_pass_of_list_map_costs_about_what_hand_recursion_does() {
    let program = |pass: &str| {
        format!(
            "import Std (Int, List)\n\n\
             def scaleHand (k: Int): (xs: List Int) → List Int\n  \
             | [] => []\n  \
             | [a, ..rest] => [k * a, ..scaleHand k rest]\n\n\
             def scaleMap (k: Int) (xs: List Int): List Int := xs.map (a => k * a)\n\n\
             def big: List Int := List.replicate 400 (OfNat 1)\n\n\
             theorem t: List.length ({pass}) = 400 := byComputing\n"
        )
    };
    let steps = |pass: &str| probe_steps(&program(pass)).expect("the probe checks");
    let base = steps("big");
    let hand = steps("scaleHand 3 big") - base;
    let map = steps("scaleMap 3 big") - base;
    println!("a pass over 400 elements: hand {hand} steps, map {map}");
    assert!(
        map < 2 * hand,
        "a `List.map` pass took {map} steps, a hand-written one {hand}"
    );
}

/// The probes' shared definitions on their own, so each probe's count can be
/// read against what its setup costs.
#[test]
fn the_count_probes_setup_is_cheap() {
    assert_steps_under(
        "setup",
        &unseen_program("theorem unit: 1 = 1 := byComputing"),
        100_000,
    );
}
