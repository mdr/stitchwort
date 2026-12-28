//! The machine (docs/proposals/fast-runtime.md, stage 2): its differential
//! cases against the reference evaluator (`differential.rs`, shared with
//! the native backend's copy), the outcomes of the library's `test`s on the
//! machine, and what only the machine does: step and frame counts, deep
//! recursion, long lists and reuse.

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_rt::{Limits, Program};

use crate::differential::*;

differential_tests!();

fn machine(program: &Program, limits: Limits, input: &[u8]) -> Run {
    let mut output = Vec::new();
    let result = stitchwort_rt::run_main(program, limits, &mut &input[..], &mut output);
    (
        String::from_utf8_lossy(&output).into_owned(),
        result.map_err(|e| e.to_string()),
    )
}

/// The library's own tests (many of them of the text and integer natives)
/// have the same outcomes on the machine.
#[test]
fn library_tests_agree() {
    with_stack(STACK, || {
        let session = Session::with_library_tests();
        let program = everything(&session, "the library");
        let ran = run_tests(&session, &program, "the library", true);
        eprintln!("{ran} library tests agree");
        assert!(ran >= 70, "{ran}");
    });
}
/// A small program's `main`, on the machine only (for what the reference
/// evaluator takes too long over).
fn on_the_machine(source: &str, limits: Limits) -> Run {
    on_the_machine_with(source, limits, b"")
}

/// A small program's `main`, on the machine only, with `input`.
fn on_the_machine_with(source: &str, limits: Limits, input: &[u8]) -> Run {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let program = lowered(&session, &main, "test.sw");
        machine(&program, limits, input)
    })
}

/// Binds the simplifier reassociates and reduces (`opt::Simp::bind`) run as
/// on the reference evaluator, in the same order of operations: `walk`'s
/// inner and outer continuations each capture a variable (the new
/// continuation captures both, the outer one's after the inner one's), and
/// `pick`'s binds of a branch that may be `Done` go into the branches. The
/// handler's state depends on the order of the operations.
#[test]
fn reassociated_binds_agree_with_the_reference() {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", BINDS)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let program = lowered(&session, &main, "test.sw");
        same_both_ways(&session, &main, &program, b"", "test.sw");
    });
}

const BINDS: &str = r#"
import Std (Nat, Text, List)

ability Counter where
  bump: Nat → {Counter} Nat

def step (x: Nat) (y: Nat): {Counter} Nat :=
  let a := Counter.bump x
  let b := Counter.bump y
  a * 10 + b

def walk (n: Nat) (acc: Nat): {Counter} Nat := match n with
  | 0 => acc
  | Succ m =>
    let r := step m acc
    walk m (r % 1000 + m)

def pick (n: Nat): {Counter} Nat :=
  let x := if n % 3 == 0 then Counter.bump n else n + 7
  let y := if n % 2 == 0 then n * 2 else Counter.bump (n + 1)
  x * 100 + y

def picks: Nat → {Counter} Nat
  | 0 => 0
  | Succ m =>
    let here := pick m
    let rest := picks m
    here % 997 + rest

def run (program: () → {Counter} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value * 100000 + state
      | Counter.bump by, k => state => k (state + by) (state + by % 13)
  go 1

def main(): {IO} () :=
  IO.print "${run (() => walk 30 1)} ${run (() => picks 20)}"
"#;

/// A list of a million numbers, built and searched by non-tail recursion
/// (a sum would be a loop, `stitchwort_rt::sums`): a million frames deep,
/// on the machine's own stack, then freed.
#[test]
fn deep_recursion_over_a_long_list() {
    let (out, result) = on_the_machine(
        r#"
import Std (Nat, Text)

def build: Nat -> List Nat
  | 0 => []
  | Succ n => Cons (n + 1) (build n)

def largest: List Nat -> Nat
  | [] => 0
  | [x, ..rest] => Nat.max x (largest rest)

def main(): {IO} () := IO.print (Nat.toText (largest (build 1000000)))
"#,
        Limits::default(),
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "1000000\n");
}

/// Recursing more deeply than the frame limit allows is `E-RESOURCE`, not a
/// crash. (A product, not a sum, which would be a loop:
/// `stitchwort_rt::sums`.)
#[test]
fn recursing_too_deeply_runs_out() {
    let (out, result) = on_the_machine(
        r#"
import Std (Nat, Text)

def count: Nat -> Nat
  | 0 => 0
  | Succ n => 2 * count n

def main(): {IO} () :=
  IO.print "before"
  IO.print (Nat.toText (count 100000))
"#,
        Limits {
            steps: u64::MAX,
            frames: 10_000,
            native_frames: 10_000,
            number_words: false,
        },
    );
    assert_eq!(out, "before\n");
    assert_eq!(
        result,
        Err("ran out of resources: it recursed more deeply than allowed".into())
    );
}

/// With `number_words` (the counterexample search's, SW-907), an operation
/// on a big number costs a step per word: squaring 2 twenty times, 20
/// frames, would make a number of 2^20 bits, but runs out of steps first.
/// Without it, the same steps are plenty.
#[test]
fn big_numbers_cost_their_words_when_they_count() {
    let source = r#"
import Std (Nat, Text)

def square: Nat -> Nat -> Nat
  | 0, n => n
  | Succ k, n => square k (n * n)

def main(): {IO} () := IO.print (Nat.toText (square 20 2 % 1000))
"#;
    let limits = |number_words| Limits {
        steps: 10_000,
        frames: 100,
        native_frames: 100,
        number_words,
    };
    let (out, result) = on_the_machine(source, limits(false));
    assert_eq!(result, Ok(()));
    assert_eq!(out, "136\n");
    let (out, result) = on_the_machine(source, limits(true));
    assert_eq!(out, "");
    assert_eq!(
        result,
        Err("ran out of resources: it took more evaluation steps than allowed".into())
    );
}

/// Showing a list takes steps in proportion to its text (SW-7523): with
/// `number_words`, `a ++ b` costs a step per eight characters it copies, so
/// 4,000 elements would take about 6 million if each element's text were
/// appended to the text of the elements after it.
#[test]
fn a_long_list_shows_in_linear_steps() {
    let source = r#"
import Std (IO, List, Nat, Text)

def main(): {IO} () := IO.print "${List.replicate 4000 2}"
"#;
    let (out, result) = on_the_machine(
        source,
        Limits {
            steps: 100_000,
            frames: 10_000,
            native_frames: 10_000,
            number_words: true,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, format!("[{}]\n", vec!["2"; 4000].join(", ")));
}

/// `Nat.log2` of a long number takes steps for each doubling of its length,
/// not for each bit (SW-7588): halving a 131,072-bit number would take
/// hundreds of thousands.
#[test]
fn the_logarithm_of_a_long_number_takes_few_steps() {
    let source = r#"
import Std (IO, List, Nat, Text)

def squared: (times: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ times, n => squared times (n * n)

def main(): {IO} () := IO.print "${Nat.log2 (squared 17 2)}"
"#;
    let (out, result) = on_the_machine(
        source,
        Limits {
            steps: 2_000,
            frames: 10_000,
            native_frames: 10_000,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "131072\n");
}

/// `Crypto.pbkdf2HmacSha256`'s native is charged a hundred steps a round before it
/// runs, so an iteration count no run could finish ends as out of
/// resources at once, where the library code would otherwise loop for
/// years; a count within the limit runs.
#[test]
fn an_absurd_pbkdf2_count_runs_out_of_steps() {
    let run = |rounds: &str| {
        let source = format!(
            "import Std (Bytes, Crypto, IO, Text)\n\n\
             def main(): {{IO}} () :=\n  \
             IO.print \"${{(Crypto.pbkdf2HmacSha256 \"passwd\".utf8 \"salt\".utf8 {rounds}).length}}\"\n"
        );
        on_the_machine(
            &source,
            Limits {
                steps: 100_000,
                frames: 10_000,
                native_frames: 10_000,
                number_words: true,
            },
        )
    };
    let (out, result) = run("500");
    assert_eq!((out.as_str(), result), ("32\n", Ok(())));
    for absurd in ["5000", "1000000000000000", "100000000000000000000000000"] {
        let (out, result) = run(absurd);
        assert_eq!(out, "");
        assert!(result.is_err(), "{absurd}: {result:?}");
    }
}

/// The `Show` derived for a type held in lists of itself prints such a list
/// in steps in proportion to its text too (SW-7567).
#[test]
fn a_derived_show_of_many_children_takes_linear_steps() {
    let source = r#"
import Std (IO, List, Nat, Text)

type Tree = | Node (label: Nat) (children: List Tree)

def main(): {IO} () := IO.print "${Tree.Node 1 (List.replicate 4000 (Tree.Node 2 []))}"
"#;
    let (out, result) = on_the_machine(
        source,
        Limits {
            steps: 500_000,
            frames: 10_000,
            native_frames: 10_000,
            number_words: true,
        },
    );
    assert_eq!(result, Ok(()));
    let children = vec!["Node 2 []"; 4000].join(", ");
    assert_eq!(out, format!("Node 1 [{children}]\n"));
}

/// A loop in tail position runs in constant space, however long.
#[test]
fn tail_calls_dont_grow_the_stack() {
    let (out, result) = on_the_machine(
        r#"
import Std (Nat, Text)

def loop: Nat -> Nat -> Nat
  | 0, acc => acc
  | Succ n, acc => loop n (acc + 2)

def main(): {IO} () := IO.print (Nat.toText (loop 3000000 0))
"#,
        Limits {
            steps: u64::MAX,
            frames: 100,
            native_frames: 100,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "6000000\n");
}

/// A function that adds to a call of itself runs as a loop carrying the
/// sum (`stitchwort_rt::sums`): 100,000 elements in 100 frames.
#[test]
fn calls_plus_a_number_dont_grow_the_stack() {
    let source = r#"
import Std (Int, List, Nat, Text)

def size: List Nat -> Nat
  | [] => 0
  | [x, ..rest] => Succ (size rest)

def total: List Nat -> Nat
  | [] => 0
  | [x, ..rest] => x + total rest

def signed: List Nat -> Int
  | [] => -7
  | [x, ..rest] => signed rest + (Nat.toInt x - 3)

def build: Nat -> List Nat -> List Nat
  | 0, acc => acc
  | Succ n, acc => build n (Cons n acc)

def main(): {IO} () :=
  let xs := build 100000 []
  IO.print (Text.join [Nat.toText (size xs), Nat.toText (total xs), Int.toText (signed xs)] ' ')
"#;
    let (out, result) = on_the_machine(
        source,
        Limits {
            steps: u64::MAX,
            frames: 100,
            native_frames: 100,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "100000 4999950000 4999649993\n");
}

/// `List.length` runs as a loop (`List.lengthOnto`), so a list longer than
/// the frame limit has a length.
#[test]
fn list_length_doesnt_grow_the_stack() {
    let (out, result) = on_the_machine(
        r#"
import Std (Nat, Text)

def build: Nat -> List Nat -> List Nat
  | 0, acc => acc
  | Succ n, acc => build n (Cons n acc)

def main(): {IO} () := IO.print (Nat.toText (build 100000 []).length)
"#,
        Limits {
            steps: u64::MAX,
            frames: 100,
            native_frames: 100,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "100000\n");
}

/// `List.foldRight` is structural, so proofs compute through its cons case,
/// but runs as a loop (`List.foldRightLoop`), so a list longer than the
/// frame limit folds; `concat` goes through it.
#[test]
fn list_fold_right_doesnt_grow_the_stack() {
    let (out, result) = on_the_machine(
        r#"
import Std (List, Nat, Text)

def main(): {IO} () :=
  let xs := List.range 0 100000
  let total := xs.foldRight 0 (x acc => x + acc)
  let joined := (xs.map (x => [x])).concat
  IO.print "${Nat.toText total} ${Nat.toText joined.length}"
"#,
        Limits {
            steps: u64::MAX,
            frames: 100,
            native_frames: 100,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "4999950000 100000\n");
}

/// The list functions that build their result around a call to themselves
/// (`map`, `filter`, `append`, `concat` and `flatMap` through it, `zip`,
/// `take`, `range`) run as loops, so a list
/// longer than the default frame limit (2,000,000) goes through each.
#[test]
fn list_builders_dont_grow_the_stack() {
    let (out, result) = on_the_machine(
        r#"
import Std (List, Nat, Text)

def count (xs: List a): Nat := xs.length

def mapped (xs: List Nat): List Nat := xs.map (x => x + 1)
def kept (xs: List Nat): List Nat := xs.filter (x => x % 3 != 0)
def joined (xs: List Nat): List Nat := xs ++ xs
def single (x: Nat): List Nat := [x, x]
def flat (xs: List Nat): List Nat := xs.flatMap single
def wrapped (xs: List Nat): List (List Nat) := xs.map single
def concatenated (xss: List (List Nat)): List Nat := List.concat xss
def zipped (xs: List Nat): List (Pair Nat Nat) := List.zip xs xs
def taken (xs: List Nat): List Nat := xs.take 2500000

def main(): {IO} () :=
  let xs := List.range 0 3000000
  IO.print (Text.join [
    Nat.toText (count xs),
    Nat.toText (count (mapped xs)),
    Nat.toText (count (kept xs)),
    Nat.toText (count (joined xs)),
    Nat.toText (count (flat xs)),
    Nat.toText (count (concatenated (wrapped xs))),
    Nat.toText (count (zipped xs)),
    Nat.toText (count (taken xs))
  ] ' ')
"#,
        Limits {
            steps: u64::MAX,
            frames: Limits::default().frames,
            native_frames: Limits::default().frames,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(
        out,
        "3000000 3000000 2000000 6000000 6000000 6000000 3000000 2500000\n"
    );
}

/// The source of [`list_builders_restarting_on_a_literal_dont_grow_the_stack`]
/// and its native agreement: builders over a literal that start the
/// literal again, with a text literal or a list one, a counter that grows
/// or not. Each list has `n * 2 + 3` elements.
pub const RESTARTING_BUILDERS: &str = r#"
import Std (Char, List, Nat, Text)

def b1 (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..b1 n r (k + 1)]
  | [] => match n with
    | 0 => []
    | Succ m => b1 m "ab".toList (k + 1)

def b2 (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..b2 n r k]
  | [] => match n with
    | 0 => []
    | Succ m => b2 m "ab".toList k

def b3 (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..b3 n r k]
  | [] => match n with
    | 0 => []
    | Succ m => b3 m ['a', 'b'] k

def b4 (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..b4 n r (k + 1)]
  | [] => match n with
    | 0 => []
    | Succ m => b4 m ['a', 'b'] (k + 1)

def main(): {IO} () :=
  let n := (List.range 0 2000000).length
  IO.print (Text.join [
    Nat.toText (b1 n "xyz".toList 0).length,
    Nat.toText (b2 n "xyz".toList 0).length,
    Nat.toText (b3 n "xyz".toList 0).length,
    Nat.toText (b4 n ['x', 'y', 'z'] 0).length,
    Nat.toText (b3 n ['x', 'y', 'z'] 0).length
  ] ' ')
"#;

/// A list builder over a literal that starts the literal again runs as a
/// loop, as [`list_builders_dont_grow_the_stack`]'s do: unrolled over the
/// literal, the copies would recurse among themselves where `trmc` can't
/// see the recursion, a frame per round (SW-7392 review).
#[test]
fn list_builders_restarting_on_a_literal_dont_grow_the_stack() {
    let (out, result) = on_the_machine(
        RESTARTING_BUILDERS,
        Limits {
            steps: u64::MAX,
            frames: Limits::default().frames,
            native_frames: Limits::default().frames,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "4000003 4000003 4000003 4000003 4000003\n");
}

/// The source of [`list_builders_restarting_each_other_dont_grow_the_stack`]
/// and its native agreement: `evens` and `odds` start each other on a
/// literal, small enough for the optimiser to make them one function whose
/// call is inside a `match` in a field (`e`), or big enough to stay two
/// that build around each other (`f`); `build` comes back to itself
/// through a helper. Each list has `n * 2 + 3` elements.
pub const MUTUAL_BUILDERS: &str = r#"
import Std (Char, List, Nat, Text)

def evens (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..evens n r (k + 1)]
  | [] => match n with
    | 0 => []
    | Succ m => odds m "ab".toList (k + 1)

def odds (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..odds n r k]
  | [] => match n with
    | 0 => []
    | Succ m => evens m "cd".toList k

def fEvens (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k * 3 + c.code * 7 + (c.code % 5) * (k % 11) + k / 3, ..fEvens n r (k + 1)]
  | [] => match n with
    | 0 => []
    | Succ m => [m % 7 + k * 2 + m / 3 + (m % 13) * (k % 17), ..fOdds m "abcde".toList (k + 1)]

def fOdds (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k * 5 + c.code * 3 + (c.code % 7) * (k % 13) + k / 5, ..fOdds n r k]
  | [] => match n with
    | 0 => []
    | Succ m => [m % 11 + k * 3 + m / 5 + (m % 19) * (k % 23), ..fEvens m "cdefg".toList k]

def build (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..build n r (k + 1)]
  | [] => match n with
    | 0 => []
    | Succ m => restart m k

def restart (m: Nat) (k: Nat): List Nat := build m "ab".toList (k + 1)

def main(): {IO} () :=
  let n := (List.range 0 2000000).length
  let third := n / 3
  IO.print (Text.join [
    Nat.toText (evens n "xyz".toList 0).length,
    Nat.toText (fEvens third "xyz".toList 0).length,
    Nat.toText (build n "xyz".toList 0).length,
    Nat.toText (evens 3 "xyz".toList 0).sum,
    Nat.toText (fEvens 3 "xyz".toList 0).sum,
    Nat.toText (build 3 "xyz".toList 0).sum
  ] ' ')
"#;

/// List builders that start each other again (`evens` and `odds`), or
/// themselves through a helper, run as loops, as
/// [`list_builders_restarting_on_a_literal_dont_grow_the_stack`]'s do
/// (SW-7400).
#[test]
fn list_builders_restarting_each_other_dont_grow_the_stack() {
    let (out, result) = on_the_machine(
        MUTUAL_BUILDERS,
        Limits {
            steps: u64::MAX,
            frames: Limits::default().frames,
            native_frames: Limits::default().frames,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "4000003 3999999 4000003 986 9795 996\n");
}

/// A `let` used in a `match` arm inside a lambda is computed once, as a
/// closure's capture would be, not once per call of the lambda: the helper
/// the `match` is lifted to takes its value. Counted in steps: twenty
/// computations of `slow` would take far more than the limit.
#[test]
fn a_let_in_a_lifted_match_is_computed_once() {
    let (out, result) = on_the_machine(
        r#"
import Std (List, Nat, Text)

def slow (n: Nat): Nat := List.range 0 n |> .sumBy (i => i % 7)

def total (n: Nat) (flag: Option Nat): Nat :=
  let big := slow n
  List.range 0 20 |> .sumBy (i =>
    match flag with
      | Some first => big + i + first
      | None => 0)

def main(): {IO} () := IO.print (Nat.toText (total 20000 (Some 1)))
"#,
        Limits {
            steps: 500_000,
            frames: 1_000_000,
            native_frames: 1_000_000,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "1200150\n");
}

/// A `let` whose value is in the type of an operator's operands is computed
/// once, not once per operation: `*` and `+` on `Mod m` are `Mod.mul [m]`
/// and `Mod.add [m]`, the `let`'s variable, not its value `slow n` (SW-5953:
/// AoC 2026 day 4 ran its modulus search at every product). Counted in
/// steps: sixty computations of `slow` would take far more than the limit.
#[test]
fn a_let_in_an_operators_type_is_computed_once() {
    let (out, result) = on_the_machine(
        r#"
import Std (List, Mod, Nat, Text)

def slow (n: Nat): Nat := List.range 0 n |> .sumBy (i => i % 7)

def total (n: Nat): Nat :=
  let m := slow n
  List.range 0 20 |> .map (i => (Mod.ofNat i: Mod m)) |> .map (x => x * x + x) |> .sumBy .value

def main(): {IO} () := IO.print (Nat.toText (total 20000))
"#,
        Limits {
            steps: 500_000,
            frames: 1_000_000,
            native_frames: 1_000_000,
            number_words: false,
        },
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "2660\n");
}

/// On a million characters, each of `Text.take`, `Text.drop` and
/// `Text.contains` is one native step, not one step per character as its
/// definition would be.
#[test]
fn text_take_drop_and_contains_are_native() {
    let input = "\u{1F600}".repeat(999_999) + "b";
    let (out, result) = on_the_machine_with(
        r#"
import Std (Nat, Text, IO)

def main(): {IO} () :=
  let input := IO.readAll()
  let rest := Text.drop input 500000
  IO.print (Nat.toText (Text.length (Text.take rest 250000)))
  IO.print (Nat.toText (Text.length rest))
  IO.print (if Text.contains input "\u{1F600}b" then "found" else "missing")
  IO.print (if Text.contains input "ba" then "found" else "missing")
"#,
        Limits {
            steps: 10_000,
            frames: 100,
            native_frames: 100,
            number_words: false,
        },
        input.as_bytes(),
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "250000\n500000\nfound\nmissing\n");
}

/// Tier 3 of docs/proposals/file-io-and-text.md §4.4: on a text of a
/// million characters, in a two-byte buffer, reading every position with
/// `get`, cutting a 5-character slice at every position, peeling it with
/// `uncons`, and asking its length a million times each take linear time
/// in all. Each was quadratic on the old representation (20,000 `get`s
/// took 21 s), so the bound is loose: a quadratic loop wouldn't finish in
/// hours.
#[test]
fn reading_a_long_text_by_position_is_linear() {
    let input = "abcdefghi\u{2192}".repeat(100_000);
    let started = std::time::Instant::now();
    let (out, result) = on_the_machine_with(
        r#"
import Std (Nat, Text, IO, Char, Option)

@[tailrec]
def getLoop (text: Text) (i acc: Nat): (fuel: Nat) → Nat
  | Zero => acc
  | Succ fuel => match text.get i with
    | Some c => getLoop text (i + 1) (acc + c.toNat) fuel
    | None => acc

@[tailrec]
def sliceLoop (text: Text) (i acc: Nat): (fuel: Nat) → Nat
  | Zero => acc
  | Succ fuel => sliceLoop text (i + 1) (acc + (text.slice i (i + 5)).length) fuel

@[tailrec]
def unconsLoop (text: Text) (acc: Nat): (fuel: Nat) → Nat
  | Zero => acc
  | Succ fuel => match text.uncons with
    | None => acc
    | Some (c, rest) => unconsLoop rest (acc + c.toNat) fuel

@[tailrec]
def lengthLoop (text: Text) (acc: Nat): (fuel: Nat) → Nat
  | Zero => acc
  | Succ fuel => lengthLoop text (acc + text.length) fuel

def main(): {IO} () :=
  let text := IO.readAll()
  let n := text.length
  IO.print (Nat.toText (getLoop text 0 0 n))
  IO.print (Nat.toText (sliceLoop text 0 0 n))
  IO.print (Nat.toText (unconsLoop text 0 (n + 1)))
  IO.print (Nat.toText (lengthLoop text 0 n))
"#,
        Limits::default(),
        input.as_bytes(),
    );
    assert_eq!(result, Ok(()));
    let codes: u64 = input.chars().map(|c| u64::from(u32::from(c))).sum();
    assert_eq!(
        out,
        format!(
            "{codes}\n{}\n{codes}\n{}\n",
            5 * 1_000_000 - 10,
            1_000_000u64 * 1_000_000
        )
    );
    let took = started.elapsed();
    assert!(took.as_secs() < 120, "took {took:?}");
}

/// `Text.repeat` with a count that would need more memory than exists ends
/// the run before the text is built, instead of panicking or asking for the
/// memory: as a text too long to hold, or, for the empty text, out of steps
/// like the definition's loop.
#[test]
fn text_repeat_with_a_huge_count_ends_the_run() {
    for count in [
        "18446744073709551616",
        "18446744073709551615",
        "4611686018427387904",
    ] {
        for text in ["a", "h\\u{E9}\\u{1F600}", ""] {
            let (out, result) = on_the_machine_with(
                &format!(
                    r#"
import Std (Nat, Text, IO)

def main(): {{IO}} () := IO.print (Nat.toText (Text.length (Text.repeat "{text}" {count})))
"#
                ),
                Limits {
                    steps: 1_000_000,
                    frames: 100,
                    native_frames: 100,
                    number_words: false,
                },
                b"",
            );
            assert_eq!(out, "", "{text:?} {count}");
            let error = result.expect_err("ends the run");
            let expected = match (text, count) {
                ("", _) => "evaluation steps",
                ("a", "4611686018427387904") => {
                    "4,611,686,018,427,387,904 characters, more than a text can hold"
                }
                (_, "4611686018427387904") => {
                    "13,835,058,055,282,163,712 characters, more than a text can hold"
                }
                _ => "a text of more characters than a text can hold",
            };
            assert!(error.contains(expected), "{text:?} {count}: {error}");
        }
    }
}

/// A result longer than a text can hold (2^32 - 1 characters) ends the run,
/// however many steps it is given, rather than coming back cut short: here
/// 2^32 characters cost 2^32 steps, well inside the limit.
#[test]
fn text_repeat_past_the_longest_text_says_how_long_it_is() {
    let (out, result) = on_the_machine_with(
        r#"
import Std (Nat, Text, IO)

def main(): {IO} () := IO.print (Nat.toText (Text.length (Text.repeat "ab" 2147483648)))
"#,
        Limits {
            steps: 10_000_000_000,
            frames: 100,
            native_frames: 100,
            number_words: false,
        },
        b"",
    );
    assert_eq!(out, "");
    let error = result.expect_err("ends the run");
    assert!(
        error.contains("a text of 4,294,967,296 characters, more than a text can hold"),
        "{error}"
    );
}

/// `Text.joinWith` adds up what it would make, the separators too, before
/// it makes it. (SW-9000: it had no native, so here it ran out of steps part
/// way through the definition, and given more it filled the memory.)
#[test]
fn a_join_past_the_longest_text_says_how_long_it_is() {
    for (part, separator, characters) in [
        ("long", "\", \"", "5,000,099,998"),
        ("\"\"", "long", "4,999,900,000"),
    ] {
        let (out, result) = on_the_machine_with(
            &format!(
                r#"
import Std (IO, List, Nat, Text)

def main(): {{IO}} () :=
  let long := Text.repeat "a" 100000
  let parts := (List.range 0 50000).map (_ => {part})
  IO.print (Nat.toText (Text.joinWith parts {separator}).length)
"#
            ),
            Limits {
                steps: 1_000_000,
                frames: 100,
                native_frames: 100,
                number_words: false,
            },
            b"",
        );
        assert_eq!(out, "");
        let error = result.expect_err("ends the run");
        assert!(
            error.contains(&format!(
                "a text of {characters} characters, more than a text can hold"
            )),
            "{error}"
        );
    }
}

/// `Parse.many` is linear in what it reads: 20,000 digits (AoC 2024 day
/// 9's input) take a few steps each. Its end value was once computed every
/// round, quadratic: about 2×10⁸ steps here (SW-1055; 0.6 s to 12 s on the
/// day's input, and 21 GB on the reference evaluator).
#[test]
fn many_is_linear_in_what_it_reads() {
    let input = "12345".repeat(4_000) + "\n";
    let (out, result) = on_the_machine_with(
        r#"
import Std (Fail, IO, List, Nat, Parse, Text)
import Std.Parse (digit, many1)

def main(): {IO, Fail} () :=
  let digits := Parse.all IO.readAll() (() => many1 (() => digit().toNat))
  IO.print (Nat.toText digits.length)
"#,
        Limits {
            steps: 20_000_000,
            frames: 1_000_000,
            native_frames: 1_000_000,
            number_words: false,
        },
        input.as_bytes(),
    );
    assert_eq!(result, Ok(()));
    assert_eq!(out, "20000\n");
}

/// `map` builds each new cell in the one it takes apart, when that one is
/// uniquely owned: its code (the loop of the empty-row variant, for a pure callback)
/// reuses the cell.
#[test]
fn map_reuses_its_cells() {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load(
                "test.sw",
                "import Std (Nat, Text, List)\n\
                 def main(): {IO} () := IO.print (Text.join ((List.range 0 3).map Nat.toText) ',')\n",
            )
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let program = lowered(&session, &main, "test.sw");
        let image = stitchwort_rt::code::compile(&program);
        let map = program
            .globals
            .iter()
            .position(|g| &*g.name == "Std.List.map[empty][cells]")
            .expect("map is used");
        let code = &image.codes[image.global_code[map].expect("map has code") as usize];
        assert!(
            code.instrs
                .iter()
                .any(|i| matches!(i, stitchwort_rt::code::Instr::CtorReuse { .. })),
            "{:?}",
            code.instrs
        );
    });
}

/// A call's arguments read for the last time are moved in, even when a
/// later argument binds the same slot for its own variable: here `a` and `c`
/// share a slot, and each `total` call is the last read of its list
/// (SW-2388: `a` was copied, so the list passed on had a count of 2 and
/// couldn't be reused in place).
#[test]
fn arguments_are_moved_past_siblings_sharing_slots() {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load(
                "test.sw",
                "import Std (Nat, Text, List)\n\
                 def total (xs: List Nat) (ys: List Nat): Nat :=\n\
                 \x20 match xs with\n\
                 \x20   | [] => ys.length\n\
                 \x20   | [x, ..rest] => x + total rest ys\n\
                 def step (n: Nat) (m: Nat): Nat :=\n\
                 \x20 (let a := List.range 0 n; total a (a.map (x => x + m)))\n\
                 \x20   * (let c := List.range 0 m; total c (c.map (x => x + n)))\n\
                 def main(): {IO} () := IO.print (Nat.toText (step 3 4))\n",
            )
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let program = lowered(&session, &main, "test.sw");
        let image = stitchwort_rt::code::compile(&program);
        let global = |name: &str| {
            program
                .globals
                .iter()
                .position(|g| &*g.name == name)
                .unwrap_or_else(|| panic!("{name} is used"))
        };
        let total = u32::try_from(global("Main.total")).expect("fits");
        let step = global("Main.step");
        let code = &image.codes[image.global_code[step].expect("step has code") as usize];
        let calls: Vec<_> = code
            .instrs
            .iter()
            .filter_map(|i| match i {
                stitchwort_rt::code::Instr::Call { g, args, .. }
                | stitchwort_rt::code::Instr::TailCall { g, args }
                    if *g == total =>
                {
                    Some(*args)
                }
                _ => None,
            })
            .collect();
        assert_eq!(calls.len(), 2, "{:?}", code.instrs);
        for args in calls {
            let ops = &code.ops[args.start as usize..(args.start + args.len) as usize];
            assert!(
                ops.iter().all(|r| r & stitchwort_rt::code::MOVE != 0),
                "copied: {ops:?} in {:?}",
                code.instrs
            );
        }
    });
}

/// `total` walks a list it borrows (no counting), and `twice` (inlined into
/// `check`, which makes the list) lends it its list before matching on it. The run is right as compiled; with the
/// call made to hand over `twice`'s only reference instead of lending it
/// (as a wrong inference or rewrite would), the machine's check, which
/// native code relies on, catches the walk outliving its owner.
#[test]
fn the_machine_catches_a_loan_outliving_its_owner() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use stitchwort_rt::code::{Instr, MOVE};
    use stitchwort_rt::ir::GlobalId;
    use stitchwort_rt::value::Value;
    let source = "import Std (Nat, Text, List)\n\
                  def total (xs: List Nat): Nat :=\n\
                  \x20 match xs with\n\
                  \x20   | [] => 0\n\
                  \x20   | [x, ..rest] => x + total rest\n\
                  def twice (xs: List Nat): Nat :=\n\
                  \x20 total xs + (match xs with | [] => 0 | _ => 1)\n\
                  def check (n: Nat): Nat := twice (List.range 0 n)\n\
                  def main(): {IO} () := IO.print (Nat.toText (check 5))\n";
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let program = lowered(&session, &main, "test.sw");
        let limits = Limits::from_core(session.elab.options.limits);
        let global = |name: &str| {
            program
                .globals
                .iter()
                .position(|g| &*g.name == name)
                .unwrap_or_else(|| panic!("{name} is used"))
        };
        let (total, check) = (global("Main.total"), global("Main.check"));
        let run = |tamper: bool| {
            let mut image = stitchwort_rt::code::compile(&program);
            let code_of = |g: usize| image.global_code[g].expect("has code") as usize;
            assert!(image.codes[code_of(total)].borrows(0), "total borrows");
            if tamper {
                let code = code_of(check);
                let code = &mut image.codes[code];
                let args = code
                    .instrs
                    .iter()
                    .find_map(|i| match i {
                        Instr::Call { g, args, .. } if *g as usize == total => Some(*args),
                        _ => None,
                    })
                    .expect("check calls total");
                code.ops[args.start as usize] |= MOVE;
            }
            let mut m = stitchwort_rt::Machine::with_image(&program, image, limits);
            let f = m.global(GlobalId(check as u32)).expect("check");
            match m.call(f, [Value::Nat(5)]).expect("runs") {
                Value::Nat(n) => n,
                other => panic!("{other:?}"),
            }
        };
        assert_eq!(run(false), 11);
        let caught = catch_unwind(AssertUnwindSafe(|| run(true))).expect_err("caught");
        let message = caught
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| caught.downcast_ref::<&str>().copied())
            .unwrap_or_default();
        assert!(
            message.contains("a borrowed value outlived its owner"),
            "{message}"
        );
    });
}

/// The register stack's capacity after a deep recursion is a power of two,
/// whatever the size of the first frame's window: grown by `Vec`'s doubling
/// from that window it was the window's size times a power of two, so a
/// change to `main`'s registers alone moved peak heap by up to the whole
/// stack (SW-7268: AoC 2021 day 15, 8.3 → 9.5 MB).
#[test]
fn the_register_stack_grows_by_powers_of_two() {
    use stitchwort_rt::ir::GlobalId;
    use stitchwort_rt::value::Value;
    // `deepest` isn't a loop in disguise (no accumulator), so each element
    // is a frame; `check`'s lets give the first window a size that isn't a
    // power of two (13 registers, 26,624 = 13 * 2^11 before the fix).
    let source = "import Std (Nat, Text, List)\n\
                  def deepest (xs: List Nat): Nat :=\n\
                  \x20 match xs with\n\
                  \x20   | [] => 0\n\
                  \x20   | [x, ..rest] =>\n\
                  \x20     let d := deepest rest\n\
                  \x20     if x < d then d else x + 1\n\
                  def check (n: Nat): Nat :=\n\
                  \x20 let a := n * 3\n\
                  \x20 let b := n * 5\n\
                  \x20 let c := n * 7\n\
                  \x20 let d := n * 11\n\
                  \x20 let e := n * 13\n\
                  \x20 let f := n * 17\n\
                  \x20 let g := n * 19\n\
                  \x20 let h := n * 23\n\
                  \x20 let i := n * 29\n\
                  \x20 deepest (List.range 0 n) + deepest [n, n + 1] + a + b + c + d + e + f + g + h + i\n\
                  def main(): {IO} () := IO.print (Nat.toText (check 5))\n";
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let program = lowered(&session, &main, "test.sw");
        let limits = Limits::from_core(session.elab.options.limits);
        let check = program
            .globals
            .iter()
            .position(|g| &*g.name == "Main.check")
            .expect("check is used");
        let mut m = stitchwort_rt::Machine::new(&program, limits);
        let f = m.global(GlobalId(check as u32)).expect("check");
        let n = 3000;
        match m.call(f, [Value::Nat(n)]).expect("runs") {
            Value::Nat(got) => assert_eq!(got, n + n + 2 + n * 127),
            other => panic!("{other:?}"),
        }
        let capacity = m.register_capacity();
        assert!(capacity >= 3000, "{capacity}");
        assert!(capacity.is_power_of_two(), "{capacity}");
    });
}

/// Out of frames deep in a recursive walk over a list it borrows (the
/// caller keeps it), at the default frame limit: the error exit forgets
/// each frame's loan from one table per body, so it is reported promptly
/// (it was a pass over the body per frame, two million of them).
#[test]
fn running_out_of_frames_in_a_borrowing_walk_is_prompt() {
    let started = std::time::Instant::now();
    let (out, result) = on_the_machine(
        r#"
import Std (List, Nat, Text)

def build: Nat -> List Nat
  | 0 => []
  | Succ n => Cons (n + 1) (build n)

def largest (xs: List Nat): Nat :=
  match xs with
    | [] => 0
    | [x, ..rest] => Nat.max x (largest rest)

def walk (xs: List Nat): Nat := largest xs + xs.length

def main(): {IO} () :=
  IO.print "before"
  IO.print (Nat.toText (walk (build 2100000)))
"#,
        Limits::default(),
    );
    let took = started.elapsed();
    assert_eq!(out, "before\n");
    assert_eq!(
        result,
        Err("ran out of resources: it recursed more deeply than allowed".into())
    );
    eprintln!("ran out of frames and released them in {took:?}");
    assert!(took.as_secs() < 20, "{took:?}");
}
