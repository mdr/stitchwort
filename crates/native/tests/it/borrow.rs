//! Borrowed parameters (stage B1 of docs/proposals/borrow-inference.md):
//! a walk over a value its caller keeps takes no references, and a part of
//! it that escapes is counted once, where it escapes. Native code makes the
//! machine's allocation trace (`same_trace`), and the references taken are
//! counted in native code's own trace.

use crate::common::*;
use stitchwort_driver::driver::with_stack;
use stitchwort_rt::alloc_trace;

/// `passes` sums of a list `main` keeps, then the first of one of its
/// lists picked `depth` cells in, `lookups` times. (`total` is only ever
/// lent its list: a caller handing it an owned list at its last use would
/// make it own its parameter.)
fn walks(passes: u64, depth: u64, lookups: u64) -> String {
    format!(
        "import Std (IO, List, Nat, Option, Text)

def total (xs: List Nat): Nat :=
  match xs with
    | [] => 0
    | [x, ..rest] => x + total rest

def sums (xs: List Nat): Nat → Nat
  | Zero => 0
  | Succ more => total xs + sums xs more

def nth (rows: List (List Nat)) (i: Nat): Option (List Nat) :=
  match rows with
    | [] => None
    | [row, ..rest] => if i == 0 then Some row else nth rest (i - 1)

def first (xs: List Nat): Nat :=
  match xs with
    | [] => 0
    | [x, .._] => x

def picks (rows: List (List Nat)) (i: Nat): Nat → Nat
  | Zero => 0
  | Succ more => (match nth rows i with | Some row => first row | None => 0) + picks rows i more

def main(): {{IO}} () :=
  let xs := List.range 0 100
  let rows := (List.range 0 50).map (i => List.range i (i + 3))
  -- The same text whatever the counts: printing a number takes
  -- references to the runtime's cached `Char` cells, one per digit.
  let sum := sums xs {passes} + picks rows {depth} {lookups} + xs.length + rows.length
  IO.print (if sum > 0 then \"ran\" else \"nothing\")
"
    )
}

/// The references native code takes in a run of `source` (counting through
/// the runtime, so each is in the trace).
fn incs(source: &str) -> usize {
    let source = source.to_string();
    with_stack(STACK, move || {
        let (program, limits) = lowered(&source);
        // Out of the trace: what the first run in a process sets up once.
        let _ = native(&program, limits, true);
        alloc_trace::start();
        let (ran, notes) = native(&program, limits, true);
        let trace = alloc_trace::finish();
        assert!(ran_natively(&notes), "{notes:#?}");
        assert_eq!(ran.1, Ok(()));
        trace.count("inc")
    })
}

#[test]
fn borrowed_walks_agree_with_the_machine() {
    same_trace(&walks(3, 20, 3));
}

/// Walking a kept list again and again takes no references.
#[test]
fn a_borrowed_walk_takes_no_references() {
    assert_eq!(incs(&walks(11, 12, 13)), incs(&walks(41, 12, 13)));
}

/// A row found deep in a kept list and returned is counted once, however
/// deep it was: not at every level of the walk.
#[test]
fn an_escaping_part_is_counted_once() {
    let shallow = incs(&walks(11, 12, 13));
    assert_eq!(incs(&walks(11, 42, 13)), shallow);
    assert_eq!(incs(&walks(11, 12, 33)), shallow + 20);
}

/// `pick x x`, with `x` lent and `pick` borrowing its first parameter and
/// owning its second (it rebuilds it in place), in a tail
/// call and a non-tail call: compiles, and native code makes the machine's
/// trace.
#[test]
fn a_lent_value_lent_and_handed_over_in_one_call() {
    same_trace(
        "import Std (IO, List, Nat, Text)

def total (xs: List Nat): Nat :=
  match xs with
    | [] => 0
    | [x, ..rest] => x + total rest

def pick (a: List Nat) (b: List Nat): List Nat :=
  match b with
    | [] => [total a]
    | [y, ..ys] => if y > 100 then pick a ys else [y + total a, ..ys]

def tail (x: List Nat): List Nat := pick x x

def notTail (x: List Nat): Nat := (pick x x).length + 1

def main(): {IO} () :=
  let xs := List.range 0 5
  IO.print \"${(tail xs).length} ${notTail xs} ${xs.length}\"
",
    );
}

/// Out of steps or frames anywhere in bodies that borrow (at a call, a
/// tail call to a global, a tail application of a function value):
/// native code stops where the machine does and releases exactly what is
/// live, lent registers forgotten, not dropped.
#[test]
fn every_error_exit_in_a_borrowing_body_agrees() {
    with_stack(STACK, || {
        let (program, limits) = lowered(
            "import Std (IO, List, Nat, Text)

def total (xs: List Nat): Nat :=
  match xs with
    | [] => 0
    | [x, ..rest] => x + total rest

def largest (xs: List Nat): Nat :=
  match xs with
    | [] => 0
    | [x, ..rest] => Nat.max x (largest rest)

def applyTo (xs: List Nat) (f: Nat → Nat): Nat := f (total xs + largest xs)

def main(): {IO} () :=
  let xs := List.range 0 6
  let fs := [(n: Nat) => n + 1, (n: Nat) => n * 2]
  IO.print \"${fs.map (f => applyTo xs f)} ${xs.length}\"
",
        );
        every_limit_agrees(&program, limits);
    });
}

/// `lookups` lookups in a tree `main` keeps, beside `last`, which hands its
/// tree over: `find` owns its tree for `last`, and the lookups call its
/// lending copy ([`stitchwort_rt::lend`]). `drain` is a walk whose turns hand over
/// what they made, and `both` calls `find` with a tree it keeps and one it
/// doesn't.
fn one_owner(lookups: u64) -> String {
    format!(
        "import Std (Bool, IO, List, Nat, Text)

type Tree =
  | Leaf
  | Node (live: Nat) (left: Tree) (key: Nat) (right: Tree)

ability Choice where
  fork: () → {{Choice}} Bool

def build: Nat → Nat → Nat → Tree
  | Zero, lo, w => Leaf
  | Succ d, lo, w => Node 1 (build d lo (w / 2)) (lo + w) (build d (lo + w) (w / 2))

def find (key: Nat): Tree → Nat
  | Leaf => 0
  | Node live l k r =>
    if live == 0 then 1
    else if key < k then find key l
    else if k < key then find key r
    else k + live

def many: Nat → Nat → Tree → Nat
  | Zero, acc, t => acc
  | Succ n, acc, t => many n (acc + find ((n * 7) % 32) t) t

def last: Nat → Nat → Tree → Nat
  | Zero, k, t => find k t
  | Succ n, k, t => last n (k + 1) t

def both (t: Tree): Nat := find 3 t + find 5 (build 3 0 4) + find 6 t

def forked (t: Tree): {{Choice}} Nat :=
  let b := Choice.fork()
  find (if b then 4 else 9) t + find 2 t

def collect (prog: () → {{Choice}} Nat): List Nat :=
  handle prog() with
    | return x => [x]
    | fork (), k => List.append (k True) (k False)

def main(): {{IO}} () :=
  let t := build 5 0 16
  let some := many {lookups} 0 t
  let twice := collect (() => forked t)
  let sum := some + both t + List.sum twice + last (some % 5) 2 t
  IO.print (if sum > 0 then \"ran\" else \"nothing\")
"
    )
}

/// One caller that hands its tree over doesn't make the others count: the
/// lookups in a kept tree take no references, however many there are.
#[test]
fn a_caller_that_hands_over_leaves_the_others_lending() {
    assert_eq!(incs(&one_owner(40)), incs(&one_owner(3)));
}

/// The copy and the original drop what the machine drops, also when a
/// handler resumes twice over a tree that is lent.
#[test]
fn lending_copies_agree_with_the_machine() {
    same_trace(&one_owner(6));
}

#[test]
fn every_error_exit_beside_a_lending_copy_agrees() {
    with_stack(STACK, || {
        let (program, limits) = lowered(&one_owner(3));
        assert!(
            (program.globals.iter()).any(|g| g.name.ends_with("find[lend]")),
            "`find` has no lending copy"
        );
        every_limit_agrees(&program, limits);
    });
}

/// Out of frames in a lending copy: the depth note counts its frames with its
/// original's and names that.
#[test]
fn the_depth_note_counts_a_lending_copy_as_its_original() {
    let source = "import Std (IO, Nat)

type Tree =
  | Leaf
  | Node (left: Tree) (key: Nat) (right: Tree)

def deep: Nat → Tree → Nat
  | Zero, t => 1
  | Succ n, t => match t with
    | Leaf => 1
    | Node l k r =>
      let x := deep n (if k == n then l else t)
      let y := deep n r
      if x > y then x / 2 else y + k

def last: Nat → Tree → Nat
  | Zero, t => deep 5 t
  | Succ n, t => last n t

def main(): {IO} () :=
  let t := Node Leaf 1 Leaf
  IO.print \"${deep 100000 t} ${last 2 t}\"
";
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        assert!(
            (program.globals.iter()).any(|g| &*g.name == "Main.deep[lend]"),
            "`deep` has no lending copy"
        );
        let limits = stitchwort_rt::Limits {
            frames: 5_000,
            ..limits
        };
        let error = stitchwort_rt::run_main(&program, limits, &mut "".as_bytes(), &mut Vec::new())
            .expect_err("runs out of frames");
        let text = format!("{error} {error:?}");
        assert!(text.contains("`Main.deep` ("), "{text}");
        assert!(!text.contains("[lend]"), "{text}");
    });
}

/// `turn` reads the state out of a pack that is then freed, so the array in it
/// has one holder when `step` is called, though the bytecode marks it shared
/// (`St::Shared`). `step` must change it in place, as it does when it owns
/// its state; `cold` is the owner that makes `step[lend]` worth having.
#[test]
fn a_field_whose_holder_is_gone_is_not_lent() {
    let source = "import Std (IO, List, Nat, Array)

type State =
  | MkState (cells: Array Nat) (at: Nat)

type Pack =
  | MkPack (state: State) (size: Nat)

type Out =
  | MkOut (cells: Array Nat) (sum: Nat) (extra: Nat)

def step: Nat → State → Nat → Out
  | Zero, MkState cells at, n =>
    let i := (at + n) % 100
    let old := cells.getOr i 0
    MkOut (cells.set i n) old n
  | Succ k, s, n => step k s (n + k)

def sizeOf: Pack → Nat → Nat
  | MkPack state size, Zero => size
  | MkPack state size, Succ n => sizeOf (MkPack state (size + 1)) n

def turn (p: Pack) (n: Nat): Pack :=
  let state := p.state
  let s := sizeOf p (n % 3)
  match step (n % 2) state n with
    | MkOut cells sum extra => MkPack (MkState cells extra) ((s + sum) % 1000)

def loop: Nat → Pack → Nat
  | Zero, p => sizeOf p 0
  | Succ n, p => loop n (turn p n)

def cold (k: Nat): Nat :=
  match step (k % 5) (MkState (Array.replicate 10 k) k) k with
    | MkOut cells sum extra => sum + extra

def main(): {IO} () :=
  IO.print \"${loop 50 (MkPack (MkState (Array.replicate 100 1) 0) 0)} ${cold 12}\"
";
    with_stack(STACK, move || {
        let (program, limits) = lowered(source);
        stitchwort_rt::reset_array_copies();
        let (_, ran) = on_machine(&program, limits);
        assert!(ran.is_ok(), "{ran:?}");
        assert_eq!(stitchwort_rt::array_copies().count, 0);
    });
}

/// Anonymous functions choose for themselves too: one that hands its tree
/// over calls the original, though `many`'s calls go to the copy.
#[test]
fn an_anonymous_function_that_hands_over_calls_the_original() {
    let source = "import Std (IO, List, Nat)

type Tree =
  | Leaf
  | Node (left: Tree) (key: Nat) (right: Tree)

type Run =
  | MkRun (run: Nat → Nat)

def build: Nat → Nat → Tree
  | Zero, k => Leaf
  | Succ d, k => Node (build d (k * 2)) k (build d (k * 2 + 1))

def find (key: Nat): Tree → Nat
  | Leaf => 0
  | Node l k r => if key < k then find key l else if k < key then find key r else k

def runs (t: Tree) (n: Nat): List Run :=
  if n % 2 == 0 then [MkRun (x => find x (build 3 (x + n)))]
  else [MkRun (x => find x t + find n t), MkRun (x => find (x + n) (build 2 x))]

def sum: List Run → Nat → Nat
  | [], x => 0
  | [MkRun f, ..rest], x => f x + sum rest (x + 1)

def many: Nat → Nat → Tree → Nat
  | Zero, acc, t => acc
  | Succ n, acc, t => many n (acc + find n t) t

def main(): {IO} () :=
  let t := build 4 1
  IO.print \"${sum (runs t 3) 2} ${sum (runs t 4) 5} ${many 5 0 t}\"
";
    with_stack(STACK, move || {
        let (program, _) = lowered(source);
        let image = stitchwort_rt::code::compile(&program);
        let named = |g: u32| &*program.globals[g as usize].name;
        let called = |name: &str| {
            image.lambda_code.iter().any(|c| {
                (image.codes[*c as usize].instrs.iter()).any(|i| {
                    use stitchwort_rt::code::Instr;
                    matches!(i, Instr::Call { g, .. } | Instr::TailCall { g, .. } if named(*g) == name)
                })
            })
        };
        assert!((program.globals.iter()).any(|g| &*g.name == "Main.find[lend]"));
        assert!(called("Main.find") && !called("Main.find[lend]"));
    });
    same_trace(source);
}

/// The same for a parameter the copy isn't there to borrow: `put` walks its
/// tree, which `main` lends, and changes an array whose other holder is gone.
#[test]
fn a_copy_owns_what_its_original_owns_elsewhere() {
    let source = "import Std (IO, Nat, Array)

type Tree =
  | Leaf
  | Node (left: Tree) (key: Nat) (right: Tree)

type Pack =
  | MkPack (cells: Array Nat) (size: Nat)

def build: Nat → Tree
  | Zero => Leaf
  | Succ d => Node (build d) d (build d)

def put (n: Nat): Tree → Array Nat → Array Nat
  | Leaf, cells => cells.set (n % 100) n
  | Node l k r, cells => if n % 2 == 0 then put n l cells else put (n + k) r cells

def sizeOf: Pack → Nat → Nat
  | MkPack cells size, Zero => size
  | MkPack cells size, Succ n => sizeOf (MkPack cells (size + 1)) n

def loop: Nat → Tree → Pack → Nat
  | Zero, t, p => sizeOf p 0
  | Succ n, t, p =>
    let cells := p.cells
    let s := sizeOf p (n % 3)
    let next := put n t cells
    loop n t (MkPack next (s % 1000))

def cold (k: Nat): Nat := (put k (build (k % 5)) (Array.replicate 10 k)).getOr 3 0

def main(): {IO} () :=
  let t := build 4
  IO.print \"${loop 50 t (MkPack (Array.replicate 100 1) 0)} ${cold 12} ${loop 1 t (MkPack (Array.replicate 100 1) 0)}\"
";
    changes_in_place(source, "put");
}

/// `name` has a lending copy, `source` copies no array on its way, and no body,
/// original or copy, borrows a parameter that is owned when there are no
/// lending copies, but for a copy at the parameters it was made to lend.
fn changes_in_place(source: &str, name: &str) {
    use stitchwort_rt::ir::Reuse;
    let (source, copy) = (source.to_string(), format!(".{name}[lend]"));
    with_stack(STACK, move || {
        let (program, limits) = lowered(&source);
        assert!(
            (program.globals.iter()).any(|g| g.name.ends_with(&copy)),
            "there is no {copy}"
        );
        let (mut alone, _) = lowered(&source);
        (alone.globals).retain(|g| !matches!(g.reuse, Reuse::Lends { .. }));
        let image = stitchwort_rt::code::compile(&program);
        let image_alone = stitchwort_rt::code::compile(&alone);
        let borrows = |image: &stitchwort_rt::code::Image, g: usize, p: usize| {
            image.global_code[g]
                .is_some_and(|c| image.codes[c as usize].borrowed.get(p) == Some(&true))
        };
        for (g, global) in program.globals.iter().enumerate() {
            let Some(code) = image.global_code[g] else {
                continue;
            };
            let (of, lends) = match &global.reuse {
                Reuse::Lends { of, params } => (of.0 as usize, &params[..]),
                _ => (g, &[][..]),
            };
            for p in 0..image.codes[code as usize].params as usize {
                assert!(
                    !borrows(&image, g, p)
                        || borrows(&image_alone, of, p)
                        || lends.contains(&(p as u32)),
                    "{} borrows parameter {p}, owned without the copies",
                    global.name
                );
            }
        }
        for program in [&program, &alone] {
            stitchwort_rt::reset_array_copies();
            let (_, ran) = on_machine(program, limits);
            assert!(ran.is_ok(), "{ran:?}");
            assert_eq!(stitchwort_rt::array_copies().count, 0);
        }
    });
}

/// Types and functions the next four tests share. In each, `many` keeps its
/// tree and makes its array, so its call goes to a lending copy, and `loop`
/// hands its tree over beside an array whose other holder is gone by the call.
/// The original must own its array though only `many`'s call says so.
const PACKS: &str = "import Std (IO, List, Nat, Array)

type Tree =
  | Leaf
  | Node (left: Tree) (key: Nat) (right: Tree)

type Pack =
  | MkPack (cells: Array Nat) (size: Nat)

def build: Nat → Tree
  | Zero => Leaf
  | Succ d => Node (build d) d (build d)

def sizeOf: Pack → Nat → Nat
  | MkPack cells size, Zero => size
  | MkPack cells size, Succ n => sizeOf (MkPack cells (size + 1)) n

";

#[test]
fn an_original_owns_what_its_lenders_hand_over() {
    let source = "def put (n: Nat): Tree → Array Nat → Array Nat
  | Leaf, cells => cells.set (n % 100) n
  | Node l k r, cells => if n % 2 == 0 then put n l cells else put (n + k) r cells

def loop: Nat → Pack → Nat
  | Zero, p => sizeOf p 0
  | Succ n, p =>
    let cells := p.cells
    let s := sizeOf p (n % 3)
    let next := put n (build (n % 2)) cells
    loop n (MkPack next (s % 1000))

def many: Nat → Nat → Tree → Nat
  | Zero, acc, t => acc
  | Succ n, acc, t => many n (acc + (put n t (Array.replicate 100 n)).getOr 2 0) t

def main(): {IO} () :=
  let t := build 3
  IO.print \"${loop 50 (MkPack (Array.replicate 100 1) 0)} ${many 3 0 t} ${many 2 1 t}\"
";
    changes_in_place(&format!("{PACKS}{source}"), "put");
}

/// The same through a second function that tail-calls the first.
#[test]
fn an_original_owns_it_through_a_tail_call() {
    let source = "def put (n: Nat): Tree → Array Nat → Array Nat
  | Leaf, cells => cells.set (n % 100) n
  | Node l k r, cells => if n % 2 == 0 then put n l cells else put (n + k) r cells

def via (n: Nat) (t: Tree) (cells: Array Nat): Array Nat :=
  match t with
    | Leaf => put n t cells
    | Node l k r => if n % 3 == 0 then via (n / 3) l cells else put n r cells

def loop: Nat → Pack → Nat
  | Zero, p => sizeOf p 0
  | Succ n, p =>
    let cells := p.cells
    let s := sizeOf p (n % 3)
    let next := via n (build (n % 3)) cells
    loop n (MkPack next (s % 1000))

def many: Nat → Nat → Tree → Nat
  | Zero, acc, t => acc
  | Succ n, acc, t => many n (acc + (via n t (Array.replicate 100 n)).getOr 2 0) t

def main(): {IO} () :=
  let t := build 3
  IO.print \"${loop 50 (MkPack (Array.replicate 100 1) 0)} ${many 3 0 t} ${many 2 1 t}\"
";
    changes_in_place(&format!("{PACKS}{source}"), "via");
}

/// The same for two functions that call each other.
#[test]
fn an_original_owns_it_in_a_group() {
    let source = "def even (n: Nat): Tree → Array Nat → Array Nat
  | Leaf, cells => cells.set (n % 100) n
  | Node l k r, cells => if n % 3 == 0 then odd n l cells else even (n + k) r cells

def odd (n: Nat): Tree → Array Nat → Array Nat
  | Leaf, cells => cells.set (n % 100) (n + 1)
  | Node l k r, cells => if n % 2 == 0 then even n l cells else even (n + 1) r cells

def loop: Nat → Pack → Nat
  | Zero, p => sizeOf p 0
  | Succ n, p =>
    let cells := p.cells
    let s := sizeOf p (n % 3)
    let next := odd n (build (n % 3)) cells
    loop n (MkPack next (s % 1000))

def many: Nat → Nat → Tree → Nat
  | Zero, acc, t => acc
  | Succ n, acc, t => many n (acc + (even n t (Array.replicate 100 n)).getOr 2 0) t

def main(): {IO} () :=
  let t := build 3
  IO.print \"${loop 50 (MkPack (Array.replicate 100 1) 0)} ${many 3 0 t} ${many 2 1 t}\"
";
    changes_in_place(&format!("{PACKS}{source}"), "even");
}

/// The same with the array's other holder a closure.
#[test]
fn an_original_owns_what_a_closure_held() {
    let source = "def put (n: Nat): Tree → Array Nat → Array Nat
  | Leaf, cells => cells.set (n % 100) n
  | Node l k r, cells => if n % 2 == 0 then put n l cells else put (n + k) r cells

type Run =
  | MkRun (run: Nat → Nat)

def go: List Run → Nat → Nat
  | [], x => x
  | [MkRun f, ..rest], x => go rest (f x)

def loop: Nat → Pack → Nat
  | Zero, p => sizeOf p 0
  | Succ n, p =>
    let cells := p.cells
    let s := sizeOf p (n % 3)
    let g := go [MkRun (x => x + cells.getOr (x % 5) 0), MkRun (x => x + 1)] s
    let next := put n (build (n % 2)) cells
    loop n (MkPack next (g % 1000))

def many: Nat → Nat → Tree → Nat
  | Zero, acc, t => acc
  | Succ n, acc, t => many n (acc + (put n t (Array.replicate 100 n)).getOr 2 0) t

def main(): {IO} () :=
  let t := build 3
  IO.print \"${loop 50 (MkPack (Array.replicate 100 1) 0)} ${many 3 0 t} ${many 2 1 t}\"
";
    changes_in_place(&format!("{PACKS}{source}"), "put");
}
