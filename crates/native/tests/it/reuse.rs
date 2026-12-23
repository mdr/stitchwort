//! Reuse across calls (crates/rt/src/reuse.rs): a cell taken apart in one
//! function and rebuilt in place by a copy of another that is given it. For
//! each program, native code prints what the machine prints, makes the same
//! allocation trace and frees every cell (`same_trace`), and the cells are
//! counted: how many `Bin` nodes of a `Map` are new, and how many reused.

use crate::common::*;
use stitchwort_driver::driver::with_stack;
use stitchwort_rt::alloc_trace;
use stitchwort_rt::ir::Reuse;
use stitchwort_rt::{Limits, Program};

/// Inserts in increasing, decreasing and scattered order, which between
/// them rebalance with every rotation, then pops every entry.
const MAP_PATHS: &str = r#"import Std (IO, List, Map, Nat, Option)

def build (keys: List Nat): Map Nat Nat :=
  List.foldLeft keys Map.empty (m i => Map.insert m i i)

def drain: Nat → Map Nat Nat → Nat
  | Zero, m => Map.size m
  | Succ fuel, m => match Map.popMin m with
    | None => 0
    | Some found => found.fst.snd + drain fuel found.snd

def run (keys: List Nat): Nat := drain (keys.length + 1) (build keys)

def main(): {IO} () :=
  let up := List.range 0 300
  let scattered := up.map (i => (i * 7919) % 1009)
  IO.print "${run up} ${run (List.reverse up)} ${run scattered}"
"#;

/// The new and reused cells of `arity` fields in a machine run of
/// `program`, and what it printed.
fn cells(program: &Program, limits: Limits, arity: usize) -> (String, usize, usize) {
    alloc_trace::start();
    let ran = on_machine(program, limits);
    let trace = alloc_trace::finish();
    assert_eq!(ran.1, Ok(()));
    let count = |kind: &str| {
        trace
            .events
            .iter()
            .filter(|e| e.arity == arity && e.to_string().starts_with(kind))
            .count()
    };
    (ran.0, count("alloc "), count("reuse "))
}

/// `program` with its copies taking reuse tokens left unused: the bytecode
/// is as it was before reuse across calls.
fn without_copies(mut program: Program) -> Program {
    for global in &mut program.globals {
        if let Reuse::Copies(_) = global.reuse {
            global.reuse = Reuse::None;
        }
    }
    program
}

fn copy_named(program: &Program, name: &str) -> bool {
    program
        .globals
        .iter()
        .any(|g| &*g.name == name && matches!(g.reuse, Reuse::Copy { .. }))
}

/// Every insert builds one new node, its leaf, and rebuilds the rest of its
/// path in the cells it took apart, through `balance` (with `shape` and
/// `rebuild` inlined into it) and the rotations; every pop builds none. Without the copies, every node on the
/// path is new.
#[test]
fn map_paths_reuse_their_nodes() {
    with_stack(STACK, || {
        let (program, limits) = lowered(MAP_PATHS);
        for name in [
            "Std.Map.Tree.balance[reuse]",
            "Std.Map.Tree.singleL[reuse]",
            "Std.Map.Tree.doubleL[reuse]",
            "Std.Map.Tree.singleR[reuse]",
            "Std.Map.Tree.doubleR[reuse]",
        ] {
            assert!(copy_named(&program, name), "no {name}");
        }
        // `balance` rebuilds each node the walk to the least key takes apart.
        assert!(!copy_named(&program, "Std.Map.Tree.minView[reuse]"));
        let (out, fresh, reused) = cells(&program, limits, 5);
        let expected = "44850 44850 151509\n";
        assert_eq!(out, expected);
        // 900 inserts, each of a new key, and 900 pops: at most one new
        // node each (an insert's leaf; a pop's root, when the map's root
        // is still held).
        assert!(fresh <= 1_800, "{fresh} new, {reused} reused");
        let (out, fresh_before, reused_before) = cells(&without_copies(program), limits, 5);
        assert_eq!(out, expected);
        assert!(fresh_before > 10_000, "{fresh_before}");
        assert!(
            reused > 10 * reused_before,
            "{reused} against {reused_before}"
        );
        assert_eq!(fresh + reused, fresh_before + reused_before);
    });
    same_trace(MAP_PATHS);
}

/// A map used again after an insert: the insert finds every node on its
/// path shared, so it copies the path and changes no cell of the old map,
/// which still reads as before.
#[test]
fn a_shared_map_is_left_alone() {
    let source = r#"import Std (IO, List, Map, Nat, Option)

def build (keys: List Nat): Map Nat Nat :=
  List.foldLeft keys Map.empty (m i => Map.insert m i (i * 2))

def total (m: Map Nat Nat): Nat := Map.foldLeft m 0 (acc k v => acc + k + v)

def both (m: Map Nat Nat) (k: Nat): Nat :=
  let pair := (m, Map.insert m k 1000)
  total pair.fst * 100000 + total pair.snd

def run: Nat → Map Nat Nat → Nat → Nat
  | Zero, m, acc => acc
  | Succ n, m, acc => run n m (acc + both m (n * 3))

def main(): {IO} () :=
  let m := build (List.range 0 50)
  IO.print "${run 40 m 0} ${total m}"
"#;
    with_stack(STACK, || {
        let (program, limits) = lowered(source);
        let (out, _, _) = cells(&program, limits, 5);
        let (before, _, _) = cells(&without_copies(program), limits, 5);
        assert_eq!(out, before);
        assert_eq!(out, "14700188116 3675\n");
    });
    same_trace(source);
}

/// Tokens held across a call of a closure (`insertWith`'s `f`, on keys
/// already there), and across recursion (`minView`).
#[test]
fn tokens_held_across_closures_and_recursion() {
    let source = r#"import Std (IO, List, Map, Nat, Option)

def count (keys: List Nat): Map Nat Nat :=
  List.foldLeft keys Map.empty (m i => Map.insertWith m (i % 37) 1 (new old => new + old * 2))

def drain: Nat → Map Nat Nat → Nat
  | Zero, m => 0
  | Succ fuel, m => match Map.popMin m with
    | None => 0
    | Some found => found.fst.fst + found.fst.snd + drain fuel found.snd

def main(): {IO} () :=
  IO.print "${drain 100 (count (List.range 0 400))}"
"#;
    with_stack(STACK, || {
        let (program, limits) = lowered(source);
        let (out, fresh, reused) = cells(&program, limits, 5);
        let (before, fb, rb) = cells(&without_copies(program), limits, 5);
        assert!(fb > 10 * fresh, "{fb} new before");
        let _ = rb;
        assert_eq!(out, before);
        // At most one new node per new key (37) and per pop (37): every
        // other insert, and every node on a path, reuses its cell.
        assert!(fresh <= 74, "{fresh} new, {reused} reused");
        assert!(reused > 1_500, "{reused}");
    });
    same_trace(source);
}

/// A copy reached by a tail call, and a copy calling itself in tail
/// position (a jump in native code), with the token passed round the loop
/// until the constructor at its end fills it.
#[test]
fn tokens_go_round_tail_calls() {
    let source = r#"import Std (IO, Nat)

type Box =
  | MkBox (a: Nat) (b: Nat)

def fill: Nat → Nat → Box
  | Zero, x => MkBox (x % 1000) (x % 7)
  | Succ n, x => fill n (x + 1)

def step (b: Box): Box :=
  match b with
    | MkBox x y => fill 3 (x + y)

def run: Nat → Box → Nat
  | Zero, b => (match b with | MkBox x y => x * 1000 + y)
  | Succ n, b => run n (step b)

def main(): {IO} () :=
  IO.print "${run 50 (MkBox 1 2)}"
"#;
    with_stack(STACK, || {
        let (program, limits) = lowered(source);
        assert!(copy_named(&program, "Main.fill[reuse]"));
        let (out, fresh, reused) = cells(&program, limits, 2);
        let (before, fresh_before, rb) = cells(&without_copies(program), limits, 2);
        assert_eq!(rb, 0);
        assert_eq!(out, before);
        // The constant box is shared, so the first step builds a new one;
        // every later step rebuilds its box in place.
        assert_eq!((fresh, reused), (2, 50));
        assert_eq!(fresh_before, 52);
    });
    same_trace(source);
}

/// A constructor whose field is a call that could take the token gets it
/// first (`Node (s + 1) (insert key l) kk r`): the A/B pair of
/// docs/research/in-place-reuse.md §2.2, with the node built in the arm
/// (A, 80.6% reused before) and in a recursive helper (B, 6.9%).
#[test]
fn constructors_take_the_token_before_their_fields() {
    let pair = |node: &str| {
        format!(
            r#"import Std (IO, List, Nat)

type Tree =
  | Leaf
  | Node (size: Nat) (left: Tree) (key: Nat) (right: Tree)

def size: Tree → Nat
  | Leaf => 0
  | Node s _ _ _ => s

def mk: Nat → Tree → Nat → Tree → Tree
  | Zero, l, k, r => Node (size l + size r + 1) l k r
  | Succ n, l, k, r => mk n l k r

def ins (key: Nat): Tree → Tree
  | Leaf => Node 1 Leaf key Leaf
  | Node s l kk r =>
    if key < kk then {node_l}
    else if kk < key then {node_r}
    else Node s l kk r

def main(): {{IO}} () :=
  let keys := (List.range 0 1000).map (i => (i * 7919) % 1009)
  IO.print "${{size (List.foldLeft keys Leaf (t k => ins k t))}}"
"#,
            node_l = node.replace("SIDE", "(ins key l) kk r"),
            node_r = node.replace("SIDE", "l kk (ins key r)"),
        )
    };
    let a = pair("Node (s + 1) SIDE");
    let b = pair("mk 0 SIDE");
    for (source, at_least) in [(a, 0.806), (b, 0.806)] {
        with_stack(STACK, {
            let source = source.clone();
            move || {
                let (program, limits) = lowered(&source);
                alloc_trace::start();
                let ran = on_machine(&program, limits);
                let trace = alloc_trace::finish();
                assert_eq!(ran, ("1000\n".to_string(), Ok(())));
                let (fresh, reused) = (trace.count("alloc"), trace.count("reuse"));
                let share = reused as f64 / (fresh + reused) as f64;
                assert!(share >= at_least, "{share:.3} reused ({fresh} new)");
            }
        });
        same_trace(&source);
    }
}

/// Runs `program`, which prints `printed`, under every step limit and every
/// frame limit it runs out of: native code stops where the machine does and
/// frees every cell. The steps and frames it needs.
fn stopped_everywhere(program: &Program, limits: Limits, printed: &str) -> (u64, u64) {
    let sweep = |limits_at: &dyn Fn(u64) -> Limits| {
        let mut k = 0;
        loop {
            let limits = limits_at(k);
            let expected = on_machine(program, limits);
            alloc_trace::start();
            let (ran, notes) = native(program, limits, false);
            let trace = alloc_trace::finish();
            assert!(ran_natively(&notes), "{notes:#?}");
            assert_eq!(ran, expected, "at limit {k}");
            assert_eq!(trace.leaks(), Vec::<u32>::new(), "leaked at limit {k}");
            if expected.1.is_ok() {
                assert_eq!(expected.0, printed);
                return k;
            }
            k += 1;
        }
    };
    let steps = sweep(&|n| Limits { steps: n, ..limits });
    let frames = sweep(&|n| Limits {
        frames: n as usize,
        ..limits
    });
    (steps, frames)
}

/// A run stopped by the step or frame limit at every point of a chain of
/// copies passing tokens frees every cell, natively, and stops where the
/// machine does.
#[test]
fn early_exits_mid_chain_free_every_cell() {
    let source = r#"import Std (IO, List, Map, Nat, Option)

def build (keys: List Nat): Map Nat Nat :=
  List.foldLeft keys Map.empty (m i => Map.insert m i i)

def drain: Nat → Map Nat Nat → Nat
  | Zero, m => 0
  | Succ fuel, m => match Map.popMin m with
    | None => 0
    | Some found => found.fst.snd + drain fuel found.snd

def main(): {IO} () :=
  IO.print "${drain 20 (build (List.range 0 12))}"
"#;
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        let (steps, frames) = stopped_everywhere(&program, limits, "66\n");
        assert!(steps > 100, "{steps}");
        assert!(frames > 5, "{frames}");
    });
}

/// The depth note counts a copy's frames as its original's: a recursion
/// that enters `deep` once and then its copy `deep[reuse]` is one entry,
/// named `Main.deep`, with all its frames.
#[test]
fn the_depth_note_counts_copies_as_their_original() {
    let source = r#"import Std (IO, Nat)

type Box =
  | MkBox (a: Nat) (b: Nat)

def deep: Nat → Nat → Box
  | Zero, x => MkBox x x
  | Succ n, x => match deep n x with
    | MkBox a b => MkBox (a + 1) b

def start: Nat → Box → Box
  | Zero, MkBox x y => deep (x + y + 100000) y
  | Succ n, b => start n b

def main(): {IO} () :=
  match start 1 (MkBox 1 2) with
    | MkBox a b => IO.print "${a}"
"#;
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        assert!(copy_named(&program, "Main.deep[reuse]"));
        let limits = Limits {
            frames: 5_000,
            ..limits
        };
        let mut output = Vec::new();
        let error = stitchwort_rt::run_main(&program, limits, &mut "".as_bytes(), &mut output)
            .expect_err("runs out of frames");
        let text = format!("{error} {error:?}");
        assert!(text.contains("`Main.deep` ("), "{text}");
        assert!(!text.contains("[reuse]"), "{text}");
        let (ran, _) = native(&program, limits, false);
        assert_eq!(ran.1, Err("out of frames".to_string()));
    });
}

/// `List.map`'s loop (a TRMC twin) is left alone: no copy of a twin, a
/// twin's helpers or its wrapper.
#[test]
fn loops_get_no_copies() {
    with_stack(STACK, || {
        let (program, _) = lowered(MAP_PATHS);
        for global in &program.globals {
            if global.name.contains("[cells") || global.name.starts_with("Std.List.map") {
                assert_eq!(global.reuse, Reuse::None, "{}", global.name);
            }
        }
    });
}

/// What `source` prints, and the cells of `size` fields it makes new and fills
/// again. The functions named in `copies` have a copy (`true`) or none.
fn cells_and_copies(source: &str, size: usize, copies: &[(&str, bool)]) -> (String, usize, usize) {
    with_stack(STACK, || {
        let (program, limits) = lowered(source);
        for (name, made) in copies {
            let copied = (program.globals.iter())
                .any(|g| g.name.starts_with(name) && matches!(g.reuse, Reuse::Copy { .. }));
            assert_eq!(copied, *made, "{name}");
        }
        cells(&program, limits, size)
    })
}

/// A cell is kept for the call that is given the results of others, not
/// handed to the first of them: `rebuild` fills the cell that `grow` takes
/// apart, so every node but the new leaf is rebuilt in place, and `grow`
/// needs no copy (SW-7508).
#[test]
fn a_cell_is_kept_for_the_call_that_rebuilds_it() {
    let source = r#"import Std (IO, List, Nat)

type Tree =
  | Leaf
  | Node (size: Nat) (left: Tree) (key: Nat) (right: Tree)

def size: Tree → Nat
  | Leaf => 0
  | Node s _ _ _ => s

def rebuild: Nat → Tree → Nat → Tree → Tree
  | Zero, l, k, r => Node (size l + size r + 1) l k r
  | Succ n, l, k, r => rebuild n l k r

def grow (key: Nat): Tree → Tree
  | Leaf => Node 1 Leaf key Leaf
  | Node s l k r => if key < k then rebuild 1 (grow key l) k r else rebuild 1 l k (grow key r)

def main(): {IO} () :=
  let keys := (List.range 0 100).map (i => (i * 37) % 101)
  IO.print "${size (List.foldLeft keys Leaf (t k => grow k t))}"
"#;
    let copies = [("Main.rebuild", true), ("Main.grow", false)];
    let (out, fresh, reused) = cells_and_copies(source, 4, &copies);
    assert_eq!(out, "100\n");
    // A leaf for each key.
    assert_eq!(fresh, 100, "{reused} reused");
    same_trace(source);
}

/// No copy is made of a function that seldom uses the cell, or of a loop
/// that only passes it round: the cell is freed where it is taken apart
/// (SW-7508).
#[test]
fn a_function_that_seldom_uses_a_cell_gets_no_copy() {
    let source = r#"import Std (IO, List, Nat)

type Pair =
  | MkPair (a: Nat) (b: Nat)

def seldom: Nat → Nat → Pair → Pair
  | Zero, x, other => MkPair x x
  | Succ Zero, x, other => other
  | Succ (Succ Zero), x, MkPair a b => MkPair a b
  | Succ n, x, other => seldom n (x + 1) other

def often: Nat → Nat → Pair → Pair
  | Zero, x, other => MkPair x x
  | Succ Zero, x, other => MkPair 1 x
  | Succ (Succ Zero), x, other => other
  | Succ n, x, other => often n (x + 1) other

def flip: List Nat → List Nat → List Nat
  | [], done => done
  | [x, ..rest], done => flip rest [x, ..done]

def spare: Pair := MkPair 5 6

def first: List Nat → Nat
  | [] => 0
  | [x, ..rest] => x

def turn: Nat → Pair → List Nat → Nat
  | Zero, MkPair a b, xs => a + b + first xs
  | Succ n, MkPair a b, xs =>
    match seldom (n % 5) (a + b) spare with
      | MkPair c d =>
        let ys := flip xs []
        turn n (often (n % 5) (c + d + first ys) spare) ys

def main(): {IO} () :=
  IO.print "${turn 30 (MkPair 1 2) [1, 2, 3]}"
"#;
    let copies = [
        ("Main.often", true),
        ("Main.seldom", false),
        ("Main.flip", false),
    ];
    cells_and_copies(source, 2, &copies);
    same_trace(source);
}

/// Copies given no cell and cells they must leave alone: a shared one (the
/// constant, on the first turn, and `kept`), one of another size, and those
/// held where a handler resumes twice.
#[test]
fn copies_given_no_cell_build_a_new_one() {
    let source = r#"import Std (Bool, IO, List, Nat)

ability Choice where
  fork: () → {Choice} Bool

type Shape =
  | Two (a: Nat) (b: Nat)
  | Three (a: Nat) (b: Nat) (c: Nat)

def shape: Nat → Nat → Shape
  | Zero, x => Two x (x + 1)
  | Succ Zero, x => Three x (x + 1) (x + 2)
  | Succ (Succ n), x => shape n (x + 1)

def total: Shape → Nat
  | Two a b => a + b
  | Three a b c => a + b + c

def step (n: Nat): Shape → Shape
  | Two a b => shape (n % 5) (a + b)
  | Three a b c => shape (n % 3) (a + c)

def turn: Nat → Shape → Nat → Nat
  | Zero, s, acc => acc + total s
  | Succ n, s, acc =>
    let next := step n s
    if n % 4 == 0 then turn n next (acc + total s) else turn n next acc

def twice (n: Nat) (s: Shape): {Choice} Nat :=
  let first := step n s
  let left := fork ()
  total (step (if left then n else n + 1) first)

def collect (prog: () → {Choice} Nat): List Nat :=
  handle prog() with
    | return x => [x]
    | fork (), k => List.append (k True) (k False)

def main(): {IO} () :=
  let kept := step 4 (Two 3 4)
  let both := collect (() => twice 3 kept)
  IO.print "${turn 6 (Two 1 2) 0} ${List.sum both} ${total kept}"
"#;
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        for size in [2, 3] {
            let name = format!("Main.shape[reuse{size}]");
            assert!(copy_named(&program, &name), "no {name}");
        }
        let printed = on_machine(&program, limits).0;
        let (steps, frames) = stopped_everywhere(&program, limits, &printed);
        assert!(steps > 20, "{steps}");
        assert!(frames > 2, "{frames}");
    });
    same_trace(source);
}

/// Two cells held at once, with two calls that can fill one each: each call
/// is given its own, and nothing is made new after the first turn's. A cell
/// already passed on that was offered again would hide the other: its
/// register is empty by then, so nothing breaks, but the second call would
/// make a new cell (SW-7508's review).
#[test]
fn a_cell_passed_on_is_not_offered_again() {
    let source = r#"import Std (IO, List, Nat)

type Pair =
  | MkPair (a: Nat) (b: Nat) (extra: Nat)

type Both =
  | MkBoth (first: Pair) (second: Pair)

def slide: Nat → Nat → Nat → Pair
  | Zero, a, b => MkPair b (a + 1) 0
  | Succ n, a, b => slide n a b

def turn: Nat → Pair → Pair → Both
  | Zero, p, q => MkBoth p q
  | Succ n, MkPair a b x, MkPair c d y => turn n (slide (n % 2) a c) (slide (n % 3) b d)

def main(): {IO} () :=
  let n := IO.args().length
  match turn 50 (MkPair n 2 0) (MkPair n 4 0) with
    | MkBoth (MkPair a b x) (MkPair c d y) => IO.print "${a} ${b} ${c} ${d}"
"#;
    let (out, fresh, reused) = cells_and_copies(source, 3, &[("Main.slide", true)]);
    assert_eq!(out, "28 25 27 26\n");
    // The two that `main` makes.
    assert_eq!((fresh, reused), (2, 100));
    same_trace(source);
}

/// A cell taken apart inside a branch is gone after it, so what comes later
/// doesn't keep it from the branch's own call; and what comes later still
/// has the cell taken apart before the branch (SW-7508's review).
#[test]
fn a_cell_of_a_branch_is_used_in_the_branch() {
    let source = r#"import Std (IO, List, Nat)

type Pair =
  | MkPair (a: Nat) (b: Nat) (extra: Nat)

def slide: Nat → Nat → Nat → Pair
  | Zero, a, b => MkPair b (a + 1) 0
  | Succ n, a, b => slide n a b

def total: Pair → Nat
  | MkPair a b x => a + b

def turn: Nat → Pair → Pair → Nat
  | Zero, p, q => total p + total q
  | Succ n, MkPair a b x, q =>
    let next := (match q with | MkPair c d y => slide (n % 2) (c % 100) d)
    turn n next (slide (n % 3) b a)

def main(): {IO} () :=
  let n := IO.args().length
  IO.print "${turn 50 (MkPair n 2 0) (MkPair n 4 0)}"
"#;
    let (out, fresh, reused) = cells_and_copies(source, 3, &[("Main.slide", true)]);
    assert_eq!(out, "106\n");
    assert_eq!((fresh, reused), (2, 100));
    same_trace(source);
}

/// A loop that builds in the cells its own turns take apart, and only passes
/// on the one it is given, gets no copy, however many ways it has into the
/// next turn (SW-7508's review).
#[test]
fn a_loop_that_only_passes_a_cell_round_gets_no_copy() {
    let source = r#"import Std (IO, List, Nat)

type Pair =
  | MkPair (a: Nat) (b: Nat)

def sift: List Nat → List Nat → List Nat
  | [], done => done
  | [x, ..rest], done =>
    if x % 3 == 0 then sift rest [x + 1, ..done]
    else if x % 3 == 1 then sift rest [x + 2, ..done]
    else sift rest [x, ..done]

def turn: Nat → Pair → List Nat → Nat
  | Zero, MkPair a b, xs => a + b + List.sum xs
  | Succ n, MkPair a b, xs => turn n (MkPair b (a + 1)) (sift xs [])

def last: Nat → Pair → List Nat → List Nat
  | Zero, MkPair _ _, xs => sift xs []
  | Succ n, p, xs => last n p xs

def main(): {IO} () :=
  let n := IO.args().length
  IO.print "${turn 9 (MkPair n 2) [1, 2, 3]} ${last 2 (MkPair n 5) [4, 5, 6]}"
"#;
    cells_and_copies(source, 2, &[("Main.sift", false)]);
    same_trace(source);
}

/// Of two cells held at an `if`, one is kept for its branches, which need one
/// between them, and the other goes to the call in its condition (SW-7508's
/// review).
#[test]
fn a_condition_may_use_a_cell_its_branches_dont_need() {
    let source = r#"import Std (IO, List, Nat)

type Pair =
  | MkPair (a: Nat) (b: Nat) (extra: Nat)

def slide: Nat → Nat → Nat → Pair
  | Zero, a, b => MkPair b (a + 1) 0
  | Succ n, a, b => slide n a b

def total: Pair → Nat
  | MkPair a b x => a + b

def once: Nat → Pair → Pair → Pair
  | Zero, MkPair a b x, MkPair c d y =>
    if total (slide (a % 2) b c) % 2 == 0 then slide (b % 2) a d else slide (c % 2) d b
  | Succ n, p, q => once n p q

def main(): {IO} () :=
  let n := IO.args().length
  IO.print "${total (once 2 (MkPair n 2 0) (MkPair n 4 0))}"
"#;
    let (_, fresh, reused) = cells_and_copies(source, 3, &[("Main.slide", true)]);
    // The two that `main` makes.
    assert_eq!((fresh, reused), (2, 2));
    same_trace(source);
}

/// Two cells held, with two calls to come that fill one each, aren't given
/// to a call before them, which here would leave its cell unused (SW-7508's
/// review).
#[test]
fn each_later_call_has_a_cell_kept_for_it() {
    let source = r#"import Std (IO, List, Nat)

type Pair =
  | MkPair (a: Nat) (b: Nat) (extra: Nat)

type Four =
  | MkFour (p: Pair) (q: Pair) (r: Pair) (n: Nat)

def slide: Nat → Nat → Nat → Pair
  | Zero, a, b => MkPair b (a + 1) 0
  | Succ n, a, b => slide n a b

def often: Nat → Nat → Pair → Pair
  | Zero, x, other => MkPair x x 1
  | Succ Zero, x, other => MkPair 1 x 2
  | Succ (Succ Zero), x, other => other
  | Succ n, x, other => often n (x + 1) other

def spare: Pair := MkPair 5 6 7

def total: Pair → Nat
  | MkPair a b x => a + b

def once: Nat → Pair → Pair → Four
  | Zero, MkPair a b x, MkPair c d y =>
    MkFour (often (x + 2) a spare) (slide (b % 2) a c) (slide (d % 2) b d) 1
  | Succ n, p, q => once n p q

def main(): {IO} () :=
  let n := IO.args().length
  match once 2 (MkPair n 2 0) (MkPair n 4 0) with
    | MkFour p q r n => IO.print "${total p} ${total q} ${total r}"
"#;
    // `often` is worth a copy, but no call has a cell to spare for it.
    let copies = [("Main.slide", true), ("Main.often", false)];
    let (_, fresh, reused) = cells_and_copies(source, 3, &copies);
    // The two that `main` makes, and the constant.
    assert_eq!((fresh, reused), (3, 2));
    same_trace(source);
}

/// A cell isn't kept for a call that only one arm of a later `if` makes:
/// `flush` runs once in 16 turns, so `tally` fills the cell on every turn
/// (SW-7508's review, finding 1).
#[test]
fn a_cell_is_not_kept_for_a_call_that_may_not_run() {
    let source = r#"import Std (IO, Nat)

type Acc =
  | MkAcc (total: Nat) (count: Nat)

def tally: Nat → Nat → Nat → Acc
  | Zero, t, c => MkAcc (t + 1) (c + 1)
  | Succ n, t, c => tally n (t + 2) c

def flush: Nat → Nat → Nat → Acc
  | Zero, t, c => MkAcc (t % 1000) c
  | Succ n, t, c => flush n t (c + 1)

def total: Acc → Nat
  | MkAcc t c => t

def loop: Nat → Nat → Acc → Nat
  | Zero, sum, MkAcc t c => sum + t + c
  | Succ n, sum, MkAcc t c =>
    let next := tally (c % 2) t c
    if n % 16 == 0 then loop n (sum + total next) (flush 1 t c)
    else loop n (sum + c % 2) next

def main(): {IO} () :=
  IO.print "${loop 160 0 (MkAcc 0 0)}"
"#;
    let (_, fresh, reused) = cells_and_copies(source, 2, &[("Main.tally", true)]);
    // The constant to begin with, and `flush`'s, once in 16 turns.
    assert!(fresh <= 12, "{fresh} new, {reused} reused");
    assert!(reused >= 158, "{fresh} new, {reused} reused");
    same_trace(source);
}
