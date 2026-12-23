//! Programs whose loops the optimiser copies for a capturing closure
//! (`opt::Simp::specialise`), its captures passed as parameters, run on
//! the machine and natively: the copies compute what the closures did,
//! with the same allocations. The values captured come from a loop, so
//! that they stay open in the copy rather than being put in as constants.

use stitchwort_driver::driver::with_stack;
use stitchwort_rt::host::RunError;
use stitchwort_rt::{array_copies, reset_array_copies, run_main};

use crate::common::{STACK, agrees, every_limit_agrees, lowered, same_trace};

/// Two different captures, used where swapping them changes the result: a
/// copy that took its open values in the wrong order would print other
/// numbers.
#[test]
fn two_captures_used_non_commutatively_keep_their_order() {
    let source = r#"import Std (IO, Nat, List)

def total (a: Nat) (b: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc * a + x - b)

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 6) (a => total (a + 1) a [7, 9, 4, 8])}"
"#;
    assert_eq!(agrees(source), "[93, 210, 361, 504, 573]\n");
    same_trace(source);
}

/// A fold step given a function and an order built from others, both put in
/// the loop's copy, which has the step in line (SW-7513): native
/// code stops where the machine does at every step and frame limit. The key
/// takes its two captures apart, so a swap would show.
#[test]
fn a_step_copied_for_its_function_and_order_agrees_at_every_limit() {
    let source = r#"import Std (IO, Nat, List)

def step [auto bOrd: Ord b] (f: a → b) (best: (Option a, b)) (x: a): (Option a, b) :=
  let score := f x
  match best with
    | (_, old) => match Ord.compare old score with
      | Greater => (Some x, score)
      | _ => best

def least [auto bOrd: Ord b] (f: a → b) (worst: b) (xs: List a): Option a :=
  (xs.foldLeft (None, worst) (step f)).fst

def pick (w: Nat) (k: Nat): Nat := match least (x => (x * w % 11, x + k)) (10, 99) [7, 9, 4, 8, 5] with
  | None => 0
  | Some x => x * 10 + k

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 5) (a => pick (a + 1) a)}"
"#;
    assert_eq!(agrees(source), "[71, 42, 93, 94]\n");
    same_trace(source);
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        let text = program.to_string();
        let folds = (text.split("\nfn ")).filter(|f| f.starts_with("Std.List.foldLeft[empty]["));
        assert!(
            folds.clone().count() > 0 && folds.clone().all(|f| !f.contains("apply")),
            "{text}"
        );
        every_limit_agrees(&program, limits);
    });
}

/// A call rebuilt where copies may no longer be checked never uses an
/// argument left out because the first copy didn't read it (SW-7513).
/// `walk`'s copy for `i j => i + c` reads no `p`, so `run` leaves it out.
/// Eight loops deep (`EARLY_DEPTH` in `opt.rs`), `c` is found to be 5, but a
/// copy of `walk` can be made there only for `dbl`: that one would multiply
/// the missing `p` by 3. One loop fewer or more doesn't get there, so the
/// depths around it are tried too, should that limit move.
#[test]
fn a_call_is_not_rebuilt_from_an_argument_left_out() {
    for depth in 7..=10 {
        let mut inner = "run (cfg 0) (x0 + w) ys".to_string();
        for i in 0..depth {
            inner = format!("each (x{i} => {inner} + x{i}) ys {i}");
        }
        let source = format!(
            r#"import Std (IO, List, Nat)

def dbl (x: Nat): Nat := x * 2 + 1
def five (x: Nat): Nat := x + 5

def walk (f: Nat → Nat → Nat) (k: Nat → Nat) (p: Nat): List Nat → Nat → Nat
  | [], acc => acc
  | [x, ..rest], acc => walk f k (x + 1) rest (f (k acc) (p * 3 + 1) % 1009)

def run (c p: Nat) (xs: List Nat): Nat := walk (i j => i + c) dbl p xs 0

def each (f: Nat → Nat): List Nat → Nat → Nat
  | [], acc => acc
  | [x, ..rest], acc => each f rest (acc + f x)

def nest (cfg: Nat → Nat) (w: Nat) (ys: List Nat): Nat := {inner}

def main(): {{IO}} () :=
  let w := List.length IO.args() + 1
  IO.print "${{nest five w (List.range 0 (w + 1))}}"
"#
        );
        // As printed without the copies of SW-7513.
        let expected = (20 << depth) - (depth + 2);
        assert_eq!(agrees(&source), format!("{expected}\n"), "{depth} deep");
    }
}

/// Two arguments specialised at once, each with its own capture: the
/// second's open values come after the first's.
#[test]
fn two_specialised_arguments_each_keep_their_captures() {
    let source = r#"import Std (IO, Nat, List)

def fold2 (f: Nat → Nat) (g: Nat → Nat) (acc: Nat): List Nat → Nat
  | [] => acc
  | [x, ..r] => fold2 f g (g (acc + f x)) r

def total (a: Nat) (b: Nat) (xs: List Nat): Nat := fold2 (x => x * a + 1) (y => y * b - a) 0 xs

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 6) (a => total (a + 1) (a + 2) [7, 9, 4, 8])}"
"#;
    assert_eq!(agrees(source), "[1780, 7477, 22716, 56299, 121276]\n");
    same_trace(source);
}

/// An array captured by the loop's closure, then updated after the loop:
/// passed to the copy as a parameter, it is still unique there, so the
/// update is in place, on both runners.
#[test]
fn an_array_captured_by_a_loop_is_updated_in_place_after_it() {
    let source = r#"import Std (IO, Nat, List, Array)

def sumAt (arr: Array Nat) (is: List Nat): Nat := is.foldLeft 0 (acc i => acc + arr.getOr i 0)

def round (n: Nat): Nat :=
  let arr := Array.tabulate (count := 6) (i => i * n + 1)
  let s := sumAt arr [0, 2, 4, 5]
  let arr := arr.set 0 s
  arr.foldLeft 0 (acc x => acc + x)

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 5) round}"
"#;
    assert_eq!(agrees(source), "[35, 61, 87, 113]\n");
    same_trace(source);
    let copies = with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        reset_array_copies();
        run_main(&program, limits, &mut "".as_bytes(), &mut Vec::new()).expect("runs");
        array_copies()
    });
    assert_eq!(copies.count, 0, "{copies:?}");
}

/// The depth note of a program recursing through a copy of `List.map`
/// names the functions in the source, not the optimiser's copies.
#[test]
fn the_depth_note_names_source_functions_not_copies() {
    let source = r#"import Std (IO, Nat, List)

def deep (k: Nat): Nat → Nat
  | 0 => k
  | Succ n => List.sum ([k, k + 1].map (x => x + deep k n))

def main(): {IO} () :=
  let k := match IO.readLine() with
    | Some line => line.length
    | None => 0
  IO.print (Nat.toText (deep k 100000))
"#;
    let report = with_stack(STACK, move || {
        let (program, mut limits) = lowered(source);
        limits.frames = 3000;
        match run_main(&program, limits, &mut "".as_bytes(), &mut Vec::new()) {
            Err(RunError::Deep(report)) => report,
            other => panic!("{other:?}"),
        }
    });
    assert!(
        report.contains("`Main.deep` (") && report.contains("`Std.List.map[empty]` ("),
        "{report}"
    );
    assert!(
        !report
            .split('[')
            .skip(1)
            .any(|part| part.starts_with(|c: char| c.is_ascii_digit())),
        "{report}"
    );
}

/// Maps keyed by pairs, updated with a closure capturing `k` and keys
/// removed, and maps of sets updated through `Map.insertIn` and
/// `removeIn`, which are copied for their constant dictionaries
/// (SW-6662): the copies compute what the generic code did, with the same
/// allocations.
#[test]
fn map_updates_with_captured_functions_and_known_dictionaries() {
    let source = r#"import Std (IO, Nat, List, Map, Set)

def tally (k: Nat) (xs: List Nat): Map (Nat, Nat) Nat :=
  xs.foldLeft Map.empty (m x => m.insertWith (x % 3, x % 2) x (a b => a * k + b))

def thin (m: Map (Nat, Nat) Nat) (keys: List (Nat, Nat)): Map (Nat, Nat) Nat :=
  keys.foldLeft m (acc key => acc.remove key)

def spread (k: Nat) (xs: List Nat): Map Nat (Set Nat) :=
  let filled := xs.foldLeft Map.empty (m x => m.insertIn (x % k) x)
  xs.take 3 |> .foldLeft filled (m x => m.removeIn (x % k) x)

def main(): {IO} () :=
  let xs := [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5]
  IO.print "${List.map (2 ..< 5) (k => (thin (tally k xs) [(0, 1), (2, 0)]).toList)}"
  IO.print "${List.map (2 ..< 5) (k => (spread k xs).toList.map (e => (e.fst, e.snd.toList)))}"
"#;
    assert_eq!(
        agrees(source),
        "[[((0, 0), 6), ((1, 0), 4), ((1, 1), 3), ((2, 1), 25)], \
         [((0, 0), 6), ((1, 0), 4), ((1, 1), 4), ((2, 1), 35)], \
         [((0, 0), 6), ((1, 0), 4), ((1, 1), 5), ((2, 1), 45)]]\n\
         [[(0, [2, 6]), (1, [5, 9])], [(0, [6, 9]), (2, [2, 5])], [(1, [5, 9]), (2, [2, 6])]]\n"
    );
    same_trace(source);
}

/// A map keyed by pairs, inserted into where `Pair.instOrd` given
/// `Nat`'s is built: the instance is seen through, and the map's loop
/// compares through `Pair.compareWith` copied for `Nat.compare` (SW-6662).
#[test]
fn a_map_keyed_by_pairs_compares_through_known_methods() {
    let source = r#"import Std (IO, Nat, List, Map)

def push (m: Map (Nat, Nat) Nat) (x: Nat): Map (Nat, Nat) Nat := m.insert (x % 3, x * 5 % 7) x

def main(): {IO} () :=
  IO.print "${List.map (2 ..< 5) (k => (List.map (0 ..< 6) (x => x * k % 11) |> .foldLeft Map.empty push).toList)}"
"#;
    assert_eq!(
        agrees(source),
        "[[((0, 0), 0), ((0, 2), 6), ((1, 1), 10), ((1, 6), 4), ((2, 3), 2), ((2, 5), 8)], \
         [((0, 0), 0), ((0, 1), 3), ((0, 2), 6), ((0, 3), 9), ((1, 5), 1), ((1, 6), 4)], \
         [((0, 0), 0), ((0, 3), 9), ((1, 5), 1), ((1, 6), 4), ((2, 4), 5), ((2, 5), 8)]]\n"
    );
    same_trace(source);
}

/// Derived equality of records holding lists of lists, whose instance is
/// built from the elements' inside the outer list's (SW-6662).
#[test]
fn derived_nested_list_equality_agrees() {
    let source = r#"import Std (IO, Nat, List, Bool)

type Board (a: Type) = { rows: List (List a), size: Nat }

type Lights = { board: Board Bool }

def lights (k: Nat): Lights :=
  { board = { rows = List.map (0 ..< 5) (r => List.map (0 ..< 4) (c => (r * c + k) % 3 == 0)), size = 5 } }

def same (k: Nat): Nat :=
  List.map (0 ..< 6) (j => if lights k == lights j then 1 else 0) |> .sum

def main(): {IO} () :=
  IO.print "${List.map (0 ..< 6) same}"
"#;
    assert_eq!(agrees(source), "[2, 2, 2, 2, 2, 2]\n");
    same_trace(source);
}

/// `(let a = e; f) x` is `let a = e; f x`: with the same name bound on
/// both sides and both sides allocating, the results and allocations are
/// as before (SW-6662 review).
#[test]
fn applying_through_a_let_keeps_both_sides() {
    let source = r#"import Std (IO, Nat, List)

def both (k: Nat): Nat := (let a := (k, k + 1); (y: Nat) => y + a.snd) (let a := [k, k, k]; a.length)

def main(): {IO} () :=
  IO.print "${List.map (1 ..< 5) both}"
"#;
    assert_eq!(agrees(source), "[5, 6, 7, 8]\n");
    same_trace(source);
}

/// `Map.insertIn` with `Nat` keys and with `Text` keys in one program:
/// two copies, each with its own comparisons (SW-6662 review).
#[test]
fn map_insert_in_at_two_key_types_agrees() {
    let source = r#"import Std (IO, Nat, Text, List, Map, Set)

def byNat (xs: List Nat): Map Nat (Set Nat) := xs.foldLeft Map.empty (m x => m.insertIn (x % 3) x)

def byText (xs: List Nat): Map Text (Set Nat) := xs.foldLeft Map.empty (m x => m.insertIn (if x % 2 == 0 then "even" else "odd") x)

def main(): {IO} () :=
  let xs := [3, 1, 4, 1, 5, 9, 2, 6]
  IO.print "${(byNat xs).toList.map (e => (e.fst, e.snd.toList))} ${(byText xs).toList.map (e => (e.fst, e.snd.toList))}"
"#;
    assert_eq!(
        agrees(source),
        "[(0, [3, 6, 9]), (1, [1, 4]), (2, [2, 5])] [(\"even\", [2, 4, 6]), (\"odd\", [1, 3, 5, 9])]\n"
    );
    same_trace(source);
}

/// `decreasing` loops with a `match`, and two, before the recursive call,
/// given a record of functions and a closure: the optimiser simplifies the
/// step while it is copying it (SW-7500). Native code stops where the
/// machine does under every step and frame limit, freeing every cell.
#[test]
fn matches_before_a_decreasing_call_agree_at_every_limit() {
    let rest = "walk cave f (a % 1000) (f b % 1000) k [decreasing := arithmetic]";
    let two = format!("match relax cave f (cave.near k) b a with\n        | (a, b) => {rest}");
    for (body, expected) in [(rest, "69\n"), (&two, "112\n")] {
        let source = format!(
            r#"import Std (IO, List, Nat)

type Cave = {{ after: Nat → List (Nat, Nat), weigh: Nat → Nat → Nat }}

def Cave.near (cave: Cave) (i: Nat): List (Nat, Nat) := cave.after i

def relax: (cave: Cave) → (f: Nat → Nat) → (edges: List (Nat, Nat)) → (cost total: Nat) → (Nat, Nat)
  | cave, f, [], cost, total => (f cost % 1009, total)
  | cave, f, [(i, w), ..rest], cost, total =>
    relax cave f rest ((cost + cave.weigh w i) % 997) ((total + f w) % 991)

def walk (cave: Cave) (f: Nat → Nat) (cost total n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => cost
    | Succ k =>
      match relax cave f (cave.near k) cost total with
        | (a, b) => {body}

def main(): {{IO}} () :=
  let a := List.length IO.args() + 2
  let cave: Cave := {{ after = i => [(i, a), (i + 4, 2)], weigh = x y => if y % 2 == 0 then y * a else x }}
  IO.print "${{walk cave (x => x + a) 3 a (a + 3)}}"
"#
        );
        assert_eq!(agrees(&source), expected);
        same_trace(&source);
        with_stack(STACK, move || {
            let (program, limits) = lowered(&source);
            every_limit_agrees(&program, limits);
        });
    }
}

/// Two matches before a `decreasing` call, and a known function passed
/// along: `walk`, its step and the matches are one loop, copied for the
/// function, with every call direct. The limit is the steps it took when
/// this was written (117 before SW-7500); a copy refused for the applies it takes over from the
/// functions it inlines leaves the function passed round and applied, at
/// 179 (SW-7500).
#[test]
fn two_matches_before_a_decreasing_call_are_one_loop() {
    let source = r#"import Std (IO, List, Nat)

type Cave = { after: Nat → List (Nat, Nat), weigh: Nat → Nat → Nat }

def Cave.near (cave: Cave) (i: Nat): List (Nat, Nat) := cave.after i

def relax: (cave: Cave) → (f: Nat → Nat) → (edges: List (Nat, Nat)) → (cost total: Nat) → (Nat, Nat)
  | cave, f, [], cost, total => (f cost % 1009, total)
  | cave, f, [(i, w), ..rest], cost, total =>
    relax cave f rest ((cost + cave.weigh w i) % 997) ((total + f w) % 991)

def walk (cave: Cave) (f: Nat → Nat) (cost total n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => cost
    | Succ k =>
      match relax cave f (cave.near k) cost total with
        | (a, b) =>
          match relax cave f (cave.near k) cost total with
            | (c, d) => walk cave f (a % 1000) (f d % 1000) k [decreasing := arithmetic]

def main(): {IO} () :=
  let a := List.length IO.args() + 2
  let cave: Cave := { after = i => [(i, a), (i + 4, 2)], weigh = x y => if y % 2 == 0 then y * a else x }
  IO.print "${walk cave (x => x + 2) 3 a (a + 6)}"
"#;
    assert_eq!(agrees(source), "115\n");
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        let (steps, _) = every_limit_agrees(&program, limits);
        assert!(steps <= 106, "{steps} steps\n{program}");
    });
}

/// A `decreasing` loop over a list written out in it: the list is never
/// built, and going along it takes no more steps than when it was (28), as
/// the copy for its end is inlined (SW-7500).
#[test]
fn a_list_written_out_in_a_decreasing_loop_costs_no_step_more() {
    let source = r#"import Std (IO, List, Nat)

type Cave = { after: Nat → List (Nat, Nat), weigh: Nat → Nat → Nat }

def Cave.near (cave: Cave) (i: Nat): List (Nat, Nat) := cave.after i

def relax: (f: Nat → Nat) → (edges: List (Nat, Nat)) → (cost total: Nat) → (Nat, Nat)
  | f, [], cost, total => (f cost % 1009, total)
  | f, [(i, w), ..rest], cost, total => match relax (x => x) rest (3 % 997) total with
    | (a, b) => (a + w, (b + i * i) % 1000)

def walk (cave: Cave) (f: Nat → Nat) (cost total n: Nat): Nat
    decreasing n
:=
  match n with
    | Zero => total
    | Succ k => match relax f (cave.near k) cost total with
      | (a, b) => walk cave f (if f total % 2 == 0 then b else (k + total) % 50) (cave.weigh 6 a) k [decreasing := arithmetic]

def main(): {IO} () :=
  let a := List.length IO.args() + 2
  IO.print "${walk { after = i => [(i, a), (i + 2, 2)], weigh = x y => x + y } (x => x - 8) 5 (a + 2) (a + 6)}"
"#;
    assert_eq!(agrees(source), "13\n");
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        let (steps, _) = every_limit_agrees(&program, limits);
        assert!(steps <= 28, "{steps} steps\n{program}");
    });
}

/// Whether an unread constant takes work to compute is found without
/// walking what it is made of over and over: each of these holds the one
/// before twice, so reading them all through would never end (SW-7513).
#[test]
fn an_unread_constant_of_shared_constants_builds_and_runs() {
    let levels = 40;
    let mut source = String::from(
        "import Std (IO, Nat)\n\
         type Tree = | Leaf | Node (left right: Tree)\n\
         def t0: Tree := Leaf\n",
    );
    for i in 1..=levels {
        let before = i - 1;
        source += &format!("def t{i}: Tree := Node t{before} t{before}\n");
    }
    source += &format!(
        r#"
def skip (unused: a) (n: Nat): Nat := match n with
  | Zero => 7
  | Succ m => skip (m, n) m

def main(): {{IO}} () :=
  let k := match IO.readLine() with
    | Some line => line.length
    | None => 3
  IO.print "${{skip (t{levels}, k) k}}"
"#
    );
    assert_eq!(agrees(&source), "7\n");
}
