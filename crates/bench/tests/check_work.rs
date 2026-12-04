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
    // which stay sums.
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
