//! Arrays on the machine (docs/proposals/arrays.md §4.2): a `set`, `push` or
//! `pop` on an array nothing else holds changes it in place, and one on an
//! array something else holds copies it first, so that what the other holder
//! sees never changes. The copy counter counts exactly those copies.

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_rt::{ArrayCopies, Limits, array_copies, lower_main, run_main};

const STACK: usize = 256 * 1024 * 1024;

/// What `main` in `source` prints on the machine, and the copies it made.
fn run(source: &str) -> (String, ArrayCopies) {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", &format!("import Std (Array)\n\n{source}"))
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("`main` has the right type");
        let program = lower_main(
            &session.elab.ev(),
            session.elab.options.limits,
            main.term(),
            main.row,
        )
        .expect("lowers");
        let mut output = Vec::new();
        run_main(
            &program,
            Limits::from_core(session.elab.options.limits),
            &mut "".as_bytes(),
            &mut output,
        )
        .expect("runs");
        (
            String::from_utf8(output)
                .expect("text")
                .trim_end()
                .to_string(),
            array_copies(),
        )
    })
}

fn show(parts: &[&str]) -> String {
    parts
        .iter()
        .map(|p| format!("Show.toText ({p})"))
        .collect::<Vec<_>>()
        .join(" ++ \" \" ++ ")
}

/// The soundness test: changing an array that another variable still holds
/// leaves that variable's array as it was, and is one counted copy.
#[test]
fn a_shared_array_is_copied_not_changed() {
    let (out, copies) = run(&format!(
        "def main (): {{IO}} () :=\n  let a := Array.replicate (count := 5) 0\n  \
         let b := a.set 0 1\n  let c := a.push 7\n  \
         IO.print ({})\n",
        show(&[
            "a.toList",
            "b.toList",
            "c.toList",
            "a.pop.map (.snd)",
            "a.size"
        ])
    ));
    assert_eq!(
        out,
        "[0, 0, 0, 0, 0] [1, 0, 0, 0, 0] [0, 0, 0, 0, 0, 7] Some 0 5"
    );
    // `set`, `push` and `pop` each found `a` held by later uses.
    assert_eq!(copies.count, 3, "{copies:?}");
    assert_eq!(copies.largest, 5);
}

/// A loop that passes its array on changes it in place: no copies, however
/// many steps.
#[test]
fn a_threaded_array_is_changed_in_place() {
    let (out, copies) = run("def fill: (n: Nat) → (array: Array Nat) → Array Nat\n  \
         | Zero, array => array\n  \
         | Succ k, array => fill k ((array.set k (k * 2)).push k)\n\n\
         def drain: (n: Nat) → (array: Array Nat) → Nat → Nat\n  \
         | Zero, array, acc => acc\n  \
         | Succ k, array, acc => match array.pop with\n    \
         | Some (rest, x) => drain k rest (acc + x)\n    \
         | None => acc\n\n\
         def main (): {IO} () :=\n  \
         let filled := fill 100000 (Array.replicate (count := 100000) 0)\n  \
         IO.print (Show.toText (filled.getOr 99999 0) ++ \" \" ++ Show.toText filled.size ++ \" \" ++ Show.toText (drain 100000 filled 0))\n");
    assert_eq!(out, "199998 200000 4999950000");
    assert_eq!(copies, ArrayCopies::default());
}

/// The natives work as function values too (the machine's `enter`), and
/// still change an unshared array in place.
#[test]
fn natives_as_function_values() {
    let (out, copies) = run(&format!(
        "def main (): {{IO}} () :=\n  \
         let a := [1, 2, 3].foldLeft (Array.empty: Array Nat) Array.push\n  \
         let sizes := [a, a].map Array.size\n  \
         IO.print ({})\n",
        show(&[
            "a.toList",
            "sizes",
            "[1, 2, 3].toArray.getLt 2",
            "a.get 3",
            "(a.set 9 0).toList"
        ])
    ));
    assert_eq!(out, "[1, 2, 3] [3, 3] 3 None [1, 2, 3]");
    assert_eq!(copies.count, 0, "{copies:?}");
}

/// A `foldLeft` callback whose `match` arm holds an `if` returning the
/// accumulator in one branch and changing it in the other copies nothing:
/// the arms never both run (SW-6630; `array-copy-none.sw` is its check that
/// `W-ARRAY-COPY` agrees).
#[test]
fn an_if_in_a_callback_arm_changes_in_place() {
    let (out, copies) = run("type Wake = | Always | Sometimes\n\n\
         def bumpAll (wakes: List Wake) (flag: Bool) (start: Array Nat): Array Nat :=\n  \
           wakes.foldLeft start (acc wake =>\n    \
             match wake with\n      \
               | Always => acc.set 0 1\n      \
               | Sometimes => if flag then acc.set 1 1 else acc)\n\n\
         def main (): {IO} () :=\n  \
           let a := bumpAll [Always, Sometimes, Always, Sometimes] True (Array.replicate 4 0)\n  \
           let b := bumpAll [Always, Sometimes] False (Array.replicate 4 0)\n  \
           IO.print (Show.toText a.toList ++ \" \" ++ Show.toText b.toList)\n");
    assert_eq!(out, "[1, 1, 0, 0] [1, 0, 0, 0]");
    assert_eq!(copies.count, 0, "{copies:?}");
}

/// An array kept in a record and changed as the record is rebuilt, as 2020
/// day 15's `Game.say` does (arrays.md §5, item 2): the field's read is the
/// record's last use, so the array is moved out of it and changed in place.
#[test]
fn an_array_in_a_record_is_changed_in_place() {
    let (out, copies) = run("type Game = { turn: Nat, last: Nat, seen: Array Nat }\n\n\
         def Game.say (game: Game) (number: Nat): Game :=\n  \
         { turn = game.turn + 1, last = number, seen = game.seen.set game.last game.turn }\n\n\
         def Game.reply (game: Game): Nat :=\n  \
         let before := game.seen.getOr game.last 0\n  \
         if before == 0 then 0 else game.turn - before\n\n\
         def play: (n: Nat) → (game: Game) → Game\n  \
         | Zero, game => game\n  \
         | Succ k, game => play k (game.say game.reply)\n\n\
         def main (): {IO} () :=\n  \
         let game := play 20000 { turn = 1, last = 0, seen = Array.replicate (count := 20010) 0 }\n  \
         IO.print (Show.toText game.last)\n");
    assert_eq!(out, "7");
    assert_eq!(copies, ArrayCopies::default());
}

/// Std's Dijkstra search with a numbering (`Graph.distances (numbering := …)`)
/// keeps its costs in one array and changes it in place, never copying it
/// however many vertices are found (dense-distances.md §7, risk 1).
#[test]
fn an_indexed_search_changes_its_table_in_place() {
    let (out, copies) = run(
        "import Std (Graph, List, Map, Nat, Numbering, Option, Void)\n\n\
         def chain (n: Nat): Graph Nat := Graph.fromEdges (k => [(k + 1, 2), (k + 2, 3)]) (List.range 0 n)\n\n\
         def main (): {IO} () :=\n  \
         let found := (chain 5000).distances (numbering := Numbering.ofList (List.range 0 5000)) [(0, 0)]\n  \
         IO.print (Show.toText (found.get 4999) ++ \" \" ++ Show.toText found.size)\n",
    );
    assert_eq!(out, "Some 7499 5000");
    assert_eq!(copies, ArrayCopies::default());
}

/// A fresh array changed at its last use is changed in place, whatever the
/// shape around the change, as the time functions charge it (SW-5935): a
/// function that only sets it, one that reads it first, and the second of
/// two pushes on the same array (the first, with the array used after it,
/// copies once).
#[test]
fn an_array_at_its_last_use_is_not_copied() {
    let cases = [
        (
            "def v1 (array: Array Nat) (i: Nat): Array Nat := array.set i 7\n\n\
             def main (): {IO} () := IO.print (Show.toText (v1 (Array.replicate (count := 50) 0) 3).size)\n",
            "50",
            0,
        ),
        (
            "def bumpAt (array: Array Nat) (i: Nat): Array Nat := array.set i (array.getOr i 0 + 1)\n\n\
             def main (): {IO} () := IO.print (Show.toText ((bumpAt (Array.replicate (count := 50) 0) 3).getOr 3 0))\n",
            "1",
            0,
        ),
        (
            "def pushTwo (count: Nat): Nat :=\n  \
             let array := Array.replicate count 0\n  \
             let (first, second) := (array.push 1, array.push 2)\n  \
             first.size + second.size\n\n\
             def main (): {IO} () := IO.print (Show.toText (pushTwo 50))\n",
            "102",
            1,
        ),
        (
            "def pushSum (count: Nat): Nat :=\n  \
             let array := Array.replicate count 0\n  \
             (array.push 1).size + (array.push 2).size\n\n\
             def main (): {IO} () := IO.print (Show.toText (pushSum 50))\n",
            "102",
            1,
        ),
        (
            "type Table = { cells: Array Nat, total: Nat }\n\n\
             def Table.mark (table: Table) (i: Nat): Table :=\n  \
             { cells = table.cells.set i 1, total = table.total + 1 }\n\n\
             def main (): {IO} () :=\n  \
             let table := Table.mark { cells = Array.replicate (count := 50) 0, total = 0 } 3\n  \
             IO.print (Show.toText table.total)\n",
            "1",
            0,
        ),
    ];
    let mut wrong = Vec::new();
    for (source, expected, copies) in cases {
        let (out, made) = run(source);
        assert_eq!(out, expected, "{source}");
        if made.count != copies {
            wrong.push((
                source.lines().next().unwrap_or_default().to_string(),
                made.count,
                copies,
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "(first line, copies made, expected): {wrong:#?}"
    );
}

/// A `let` read from an array before the array is changed, then used in a
/// `match` after the change, as a constraint solver's agenda reads and
/// clears an entry (SW-6608): the `match`'s helper takes the `let`'s value,
/// so nothing still holds the array at the `set`, which changes it in
/// place on every step of the loop.
#[test]
fn a_let_read_before_a_set_and_used_in_a_match_keeps_no_copy() {
    let (out, copies) = run("import Std (List, Nat)\n\n\
         def loop (fuel: Nat) (queue: List Nat) (changed: Array Nat) (total: Nat): Nat :=\n  \
         match fuel with\n    \
         | Zero => total\n    \
         | Succ more =>\n      \
         match queue with\n        \
         | [] => total\n        \
         | [key, ..queue] =>\n          \
         let told := changed.getOr key 0\n          \
         let cleared := changed.set key 0\n          \
         match queue with\n            \
         | [] => total + told\n            \
         | _ => loop more queue cleared (total + told)\n\n\
         def main (): {IO} () :=\n  \
         IO.print (Show.toText (loop 5000 (List.range 0 1000) (Array.replicate (count := 2000) 1) 0))\n");
    assert_eq!(out, "1000");
    assert_eq!(copies, ArrayCopies::default());
}

/// A fold's callback inside a search, where a `let` read from the array is
/// used in the callback: the `match` helpers the callback calls take that
/// `let`'s source, the array, so the closure captured it, though only to
/// pass it on unread, and the array was copied at the first `set` of every
/// branch (SW-6615: the array solver's search). An unread capture is now
/// `Erased`, as an unread parameter is.
#[test]
fn a_closure_capturing_an_array_only_to_pass_it_on_keeps_no_copy() {
    let (out, copies) = run("import Std (List, Nat, Option, Set)\n\n\
         def bump (array: Array Nat) (key: Nat): (Array Nat, Bool) := match array.get key with\n  \
         | Some count => (array.set key (count + 1), True)\n  \
         | None => (array, False)\n\n\
         def walk (pending: Set Nat) (array: Array Nat) (keys: List Nat): (Array Nat, Nat)\n    \
         decreasing pending.size\n\
         :=\n  \
         match pending.min with\n    \
         | None => (array, 0)\n    \
         | Some chosen =>\n      \
         match present: chosen ∈ pending with\n        \
         | True =>\n          \
         let width := array.size\n          \
         let (out, total) := keys.foldLeft (array, 0) (acc key =>\n            \
         match acc with\n              \
         | (current, total) =>\n                \
         match bump current key with\n                  \
         | (next, True) =>\n                    \
         match walk (pending.remove chosen) next keys [decreasing := Set.removeSmaller pending chosen present] with\n                      \
         | (back, more) => (back, total + more + width)\n                  \
         | (next, False) => (next, total))\n          \
         (out, total)\n        \
         | False => (array, 0)\n\n\
         def main (): {IO} () := IO.print (Show.toText (walk [0, 1, 2].toSet (Array.replicate 4 0) [0, 1]).snd)\n");
    assert_eq!(out, "56");
    assert_eq!(copies, ArrayCopies::default());
}

/// A record's array read, then the record passed on in the same function:
/// the field copied out for the read is a variable that must not hold the
/// array once the read is done, or the first change below copies it (SW-6643;
/// the array solver's store). The `let` read from it is carried into the
/// callback's `match` as well.
#[test]
fn an_array_read_before_the_record_is_passed_on_holds_nothing() {
    let (out, copies) = run("import Std (List, Nat)\n\n\
         type Store = { turn: Nat, cells: Array Nat }\n\n\
         def Store.put (store: Store) (i: Nat) (m: Nat): Store := { store | cells = store.cells.set i m }\n\n\
         def Store.step (store: Store) (i: Nat): Store :=\n  \
         let told := store.cells.getOr i 0\n  \
         [i, i + 1].foldLeft store (acc j =>\n    \
         match told with\n      \
         | Zero => acc.put j 1\n      \
         | Succ _ => acc.put j told)\n\n\
         def sweep (store: Store) (keys: List Nat): Store := keys.foldLeft store (acc key => acc.step key)\n\n\
         def main (): {IO} () :=\n  \
         let store := sweep { turn = 1, cells = Array.replicate (count := 1000) 0 } (List.range 0 500)\n  \
         IO.print (Show.toText store.cells.size)\n");
    assert_eq!(out, "1000");
    assert_eq!(copies, ArrayCopies::default());
}

/// A method called on a fold's accumulator, whose type is not known yet
/// (`acc.step key`), then a later use of the `let` the fold is bound to
/// (`store.cells`): that use waits for the accumulator's type, and resumed,
/// it must use the variable, not the `let`'s value read back with `step`
/// unfolded into it, whose `told` read the array again after each `set`
/// (SW-6657: 500 copies).
#[test]
fn a_waiting_method_call_keeps_a_let_shared() {
    let (out, copies) = run("import Std (List, Nat)\n\n\
         type Store = { turn: Nat, cells: Array Nat }\n\n\
         def Store.put (store: Store) (i: Nat) (m: Nat): Store := { store | cells = store.cells.set i m }\n\n\
         def Store.step (store: Store) (i: Nat): Store :=\n  \
         let told := store.cells.getOr i 0\n  \
         [i, i + 1].foldLeft store (acc j =>\n    \
         match told with\n      \
         | Zero => acc.put j 1\n      \
         | Succ _ => acc.put j told)\n\n\
         def main (): {IO} () :=\n  \
         let store := (List.range 0 500).foldLeft { turn = 1, cells = Array.replicate (count := 1000) 0 } (acc key => acc.step key)\n  \
         IO.print (Show.toText store.cells.size)\n");
    assert_eq!(out, "1000");
    assert_eq!(copies, ArrayCopies::default());
}

/// A change to one field of an unshared record in an `if`'s condition or a
/// `match`'s scrutinee, with another field read in a branch, is in place:
/// the record is taken apart before the `if`, as the time functions charge
/// it (SW-7286; `array-copy-condition.sw` pins the `time` values). The
/// records come through `hide`, a recursion the optimiser can't see
/// through, so it can't build their fields at the change.
#[test]
fn a_change_in_a_condition_with_a_field_read_in_a_branch_is_in_place() {
    let prelude = "type Duo = { left: Array Nat, right: Array Nat }\n\n\
         type Boxed = { inner: Duo, tag: Nat }\n\n\
         def hide [a: Type] (x: a) (fuel: Nat): a := match fuel with\n  \
         | 0 => x\n  \
         | Succ k => hide x k\n\n\
         def mkDuo (n: Nat): Duo := { left = Array.replicate n 0, right = Array.replicate n 1 }\n\n\
         def mk (n: Nat): Boxed := { inner = mkDuo n, tag = 0 }\n\n\
         def whole (duo: Duo): Nat := duo.left.size + duo.right.size\n\n";
    let cases = [
        (
            "def f (duo: Duo): Nat := if (duo.left.push 1).size > 3 then duo.right.size else 0\n\n\
             def main (): {IO} () := IO.print (Show.toText (f (hide (mkDuo 50) 3)))\n",
            "50",
        ),
        (
            "def f (duo: Duo): Nat :=\n  \
             if (duo.left.push 1).size > duo.right.size then duo.right.size + 1 else duo.right.size\n\n\
             def main (): {IO} () := IO.print (Show.toText (f (hide (mkDuo 50) 3)))\n",
            "51",
        ),
        (
            "def f (b: Boxed): Nat := if (b.inner.left.push 1).size > 3 then b.inner.right.size else 0\n\n\
             def main (): {IO} () := IO.print (Show.toText (f (hide (mk 50) 3)))\n",
            "50",
        ),
        (
            "def f (b: Boxed): Nat :=\n  \
             let r := b.inner\n  \
             if (b.inner.left.push 1).size > 3 then r.right.size else 0\n\n\
             def main (): {IO} () := IO.print (Show.toText (f (hide (mk 50) 3)))\n",
            "50",
        ),
        (
            "def f (duo: Duo): Nat := match (duo.left.push 1).size with\n  \
             | 0 => 0\n  \
             | Succ k => k + duo.right.size\n\n\
             def main (): {IO} () := IO.print (Show.toText (f (hide (mkDuo 50) 3)))\n",
            "100",
        ),
        (
            "def f (duo: Duo) (c: Bool): Nat := if c then whole duo else (duo.left.push duo.right.size).size\n\n\
             def main (): {IO} () :=\n  \
             IO.print (Show.toText (f (hide (mkDuo 50) 3) (hide False 2) + f (hide (mkDuo 50) 3) (hide True 2)))\n",
            "151",
        ),
    ];
    let mut wrong = Vec::new();
    for (source, expected) in cases {
        let (out, made) = run(&format!("{prelude}{source}"));
        assert_eq!(out, expected, "{source}");
        if made.count != 0 {
            wrong.push((
                source.lines().next().unwrap_or_default().to_string(),
                made.count,
            ));
        }
    }
    assert!(wrong.is_empty(), "(first line, copies made): {wrong:#?}");
}

/// A projection of an array field at the record's last use takes the array,
/// whether the record is rebuilt around it or not, so nothing is copied
/// (SW-6585; `array-copy-none.sw` is its check that `W-ARRAY-COPY` agrees).
#[test]
fn a_projection_at_a_records_last_use_changes_in_place() {
    let (out, copies) = run("type Game = { turn: Nat, seen: Array Nat }\n\n\
         def Game.mark (game: Game) (i: Nat): Game := { game | seen = game.seen.set i game.turn }\n\n\
         def Game.marks (game: Game) (i: Nat): Array Nat := game.seen.set i 1\n\n\
         def main (): {IO} () :=\n  \
           let game := { turn = 3, seen = Array.replicate 4 0 }\n  \
           let a := (game.mark 1).mark 2\n  \
           let b := (game.mark 0).marks 3\n  \
           IO.print (Show.toText a.seen.toList ++ \" \" ++ Show.toText b.toList)\n");
    assert_eq!(out, "[0, 3, 3, 0] [3, 0, 0, 1]");
    assert_eq!(copies.count, 1, "{copies:?}");
}

/// A `foldLeft` callback with a tuple-pattern accumulator changes the array
/// in place (SW-6644; `array-copy-none.sw` is its check that `W-ARRAY-COPY`
/// agrees).
#[test]
fn a_tuple_pattern_accumulator_changes_in_place() {
    let (out, copies) = run(
        "def tally (xs: List (Nat, Nat)) (start: (Array Nat, Nat)): (Array Nat, Nat) :=\n  \
           xs.foldLeft start ((acc, count) x => (acc.set x.fst x.snd, count + 1))\n\n\
         def main (): {IO} () :=\n  \
           let r := tally [(0, 5), (2, 7)] (Array.replicate 3 0, 0)\n  \
           IO.print (Show.toText r.fst.toList ++ \" \" ++ Show.toText r.snd)\n",
    );
    assert_eq!(out, "[5, 0, 7] 2");
    assert_eq!(copies, ArrayCopies::default());
}

/// A match inside an argument is a function of its own, inlined where it is
/// given the `get` (`stitchwort_rt::array_matches`): it keeps its other
/// arguments apart, and what one of them needs still fails or runs as before.
#[test]
fn a_lifted_match_beside_an_argument_that_fails() {
    let source = r#"import Std (Array, Fail, IO, List, Nat, Option)

def positive (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n

def slow (n: Nat): {Partial} Nat := if n == 0 then 7 else slow (n - 1)

def climb (array: Array Nat) (extra: Nat): Nat → Array Nat
  | Zero => array
  | Succ n => climb (match array.get n with
    | Some x => array.set 1 (x * 2 + extra)
    | None => array.push (n * 10 + extra)) (extra + 2) n

def stride (array: Array Nat) (sum i: Nat): Nat → {Partial} Nat
  | Zero => sum
  | Succ n =>
    let more := slow i
    stride array (match array.get i with
      | Some x => sum + x * more
      | None => sum * 2 + more) (i + 1) n

def checked (array: Array Nat) (sum i: Nat): Nat → {Fail} Nat
  | Zero => sum
  | Succ n =>
    let more := positive (3 - i)
    checked array (match array.get i with
      | Some x => sum + x * more
      | None => sum * 2 + more) (i + 1) n

def main(): {Fail, IO, Partial} () :=
  let array := Array.fromList [10, 20]
  IO.print "${(climb array 100 4).toList} ${stride array 1 0 3} ${checked array 1 0 3}"
  IO.print "${checked array 1 0 4}"
"#;
    assert_eq!(
        crate::differential::both_ways(source, b""),
        ("[10, 126, 130] 429 143\n".into(), Err("zero".into()))
    );
}
