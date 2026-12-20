//! The profiler's accounting (`stitchwort_rt::profile`, `run --profile`),
//! on small programs sampled at every frame entry, so every count is
//! exact: calls, self and total per definition, through recursion, nested
//! calls, tail calls and lambdas.

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::run::NoTerminal;
use stitchwort_rt::profile::{Row, Sampling};

const STACK: usize = 256 * 1024 * 1024;

/// Runs `main` of `source`, profiled at every entry: what it printed, and
/// the profile's rows.
fn profiled(source: &str) -> (String, Vec<Row>) {
    let source = source.to_string();
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", &source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("`main` has the right type");
        let mut output = Vec::new();
        let (result, profile) = session.run_main_fast_profiling_on(
            &main,
            Sampling::EachEntry,
            &mut "".as_bytes(),
            &mut output,
            &mut NoTerminal,
            |_| {},
        );
        result.expect("runs");
        let rows = profile.expect("lowered").rows();
        (String::from_utf8(output).expect("text"), rows)
    })
}

/// The row named `name`, as (calls, self, total).
fn row(rows: &[Row], name: &str) -> (u64, u64, u64) {
    let found = rows.iter().find(|row| row.name == name);
    let row = found.unwrap_or_else(|| panic!("no row `{name}` in {rows:#?}"));
    (row.calls, row.self_time, row.total_time)
}

#[test]
fn recursion_counts_each_call_but_each_sample_once() {
    let (output, rows) = profiled(
        r#"import Std (IO, Nat, Text)

def fact (n: Nat): Nat :=
  match n with
    | 0 => 1
    | Succ m => n * fact m

def main(): {IO} () := IO.print (fact 5).toText
"#,
    );
    assert_eq!(output, "120\n");
    // Six calls, each a sample with `fact` on top; with up to six `fact`
    // frames pending, its total still counts each sample once.
    assert_eq!(row(&rows, "Main.fact"), (6, 6, 6));
}

#[test]
fn a_callee_s_time_is_in_its_caller_s_total() {
    let (output, rows) = profiled(
        r#"import Std (IO, Nat, Text)

def countDown (n: Nat): Nat :=
  match n with
    | 0 => 0
    | Succ m => countDown m

-- Recursive, so not inlined: entered once, with `countDown` below it.
def outer (k: Nat) (n: Nat): Nat :=
  match k with
    | 0 => countDown n + 1
    | Succ j => outer j n

def main(): {IO} () := IO.print (outer 0 9).toText
"#,
    );
    assert_eq!(output, "1\n");
    // `countDown`'s ten entries (nine of them tail calls) are its own...
    assert_eq!(row(&rows, "Main.countDown"), (10, 10, 10));
    // ... and in `outer`'s total, with `outer`'s own entry.
    assert_eq!(row(&rows, "Main.outer"), (1, 1, 11));
}

#[test]
fn a_tail_call_leaves_its_caller_on_the_stack() {
    let (output, rows) = profiled(
        r#"import Std (IO, Nat, Text)

def countDown (n: Nat): Nat :=
  match n with
    | 0 => 0
    | Succ m => countDown m

-- Its call of `countDown` is a tail call, which replaces its frame.
def viaTail (k: Nat) (n: Nat): Nat :=
  match k with
    | 0 => countDown n
    | Succ j => viaTail j n

def main(): {IO} () := IO.print (viaTail 0 9 + 1).toText
"#,
    );
    assert_eq!(output, "1\n");
    assert_eq!(row(&rows, "Main.countDown"), (10, 10, 10));
    assert_eq!(row(&rows, "Main.viaTail"), (1, 1, 11));
}

#[test]
fn a_lambda_is_charged_to_the_definition_it_was_written_in() {
    let (output, rows) = profiled(
        r#"import Std (IO, List, Nat, Text)

-- The closure is built after a `let`, so the optimiser can't merge it into
-- `applyAll` as a parameter, and `applyAll` calls it as an unknown function.
-- `main` inlines `shifted`, so a copy of `map` makes the closure, but the
-- lambda is still `shifted`'s.
def shifted (by: Nat): Nat -> Nat :=
  let step := by + 1
  x => x + step

def applyAll (fs: List (Nat -> Nat)) (x: Nat): Nat :=
  match fs with
    | [] => x
    | [f, ..rest] => applyAll rest (f x)

def main(): {IO} () :=
  let xs := List.range 0 4
  IO.print (applyAll (xs.map shifted) 0).toText
"#,
    );
    assert_eq!(output, "10\n");
    let (calls, own, total) = row(&rows, "Main.shifted.λ");
    assert_eq!(calls, 4, "{rows:#?}");
    assert_eq!((own, total), (4, 4));
}

#[test]
fn self_times_add_up_to_the_samples() {
    let (_, rows) = profiled(
        r#"import Std (IO, List, Nat, Text)

def main(): {IO} () := IO.print (List.range 0 50).sum.toText
"#,
    );
    let samples: u64 = rows.iter().map(|row| row.self_time).sum();
    assert!(samples > 0);
    for row in &rows {
        assert!(row.total_time <= samples, "{row:?} over {samples}");
        assert!(row.self_time <= row.total_time, "{row:?}");
    }
    // Every frame entry is a sample; a native has no frame.
    let entries = (rows.iter().filter(|row| !row.name.ends_with("(native)"))).map(|row| row.calls);
    assert_eq!(samples, entries.sum::<u64>());
}

#[test]
fn a_text_native_has_a_row_of_calls() {
    let (output, rows) = profiled(
        r#"import Std (IO, Nat, Text)

def letters (n: Nat) (t: Text): Nat :=
  match n with
    | 0 => 0
    | Succ m => (Text.toList t).length + letters m (Text.fromList ['x', ..Text.toList t])

def main(): {IO} () := IO.print (letters 3 "ab").toText
"#,
    );
    assert_eq!(output, "9\n");
    // Natives have no frame, so their time stays with the caller's.
    assert_eq!(row(&rows, "TextToList (native)"), (6, 0, 0));
    assert_eq!(row(&rows, "TextFromList (native)"), (3, 0, 0));
}

/// An `Array` read is the array native, never the list model it is proved
/// against: a `Std.List.get` frame per step would make each read linear
/// (SW-6648: day 9's solver spent a third of its time there, through
/// `Grid.at` on lists, which looked like this).
#[test]
fn an_array_read_is_a_native_not_a_list_walk() {
    let (output, rows) = profiled(
        r#"import Std (Array, IO, List, Nat, Text)

def read (a: Array Nat) (i: Nat): Nat := a.getOr i 0 + (a.get i).getOrElse 0

def main(): {IO} () :=
  let a := Array.replicate 500 2
  IO.print ((List.range 0 500).foldLeft 0 (total i => total + read a i)).toText
"#,
    );
    assert_eq!(output, "2000\n");
    assert!(
        rows.iter()
            .all(|r| r.name != "Std.List.get" && r.name != "Std.List.getOr"),
        "{rows:#?}"
    );
}

/// A row says who called it, and how often (SW-6652): `leaf` is entered
/// three times from `viaA` and once from `viaB`; `leaf`'s own recursion
/// is a loop, which is nobody's call of it.
#[test]
fn a_row_names_its_callers() {
    let source = r#"import Std (IO, Nat, Text)

def leaf (n: Nat): Nat :=
  match n with
    | 0 => 0
    | Succ m => leaf m

-- Recursive, so not inlined into `main`.
def viaA (k: Nat) (n: Nat): Nat :=
  match k with
    | 0 => leaf n + 1
    | Succ j => viaA j n

def viaB (k: Nat) (n: Nat): Nat :=
  match k with
    | 0 => leaf n + 2
    | Succ j => viaB j n

def main(): {IO} () := IO.print (viaA 1 1 + viaA 2 2 + viaA 0 3 + viaB 1 4).toText
"#
    .to_string();
    let (callers, text) = with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        session.load("test.sw", &source).expect("checks");
        let main = session.main().expect("`main` has the right type");
        let (result, profile) = session.run_main_fast_profiling_on(
            &main,
            Sampling::EachEntry,
            &mut "".as_bytes(),
            &mut Vec::new(),
            &mut NoTerminal,
            |_| {},
        );
        result.expect("runs");
        let profile = profile.expect("lowered");
        let callers = profile.callers("Main.leaf");
        (callers, profile.report(0))
    });
    assert_eq!(
        callers,
        (
            vec![("Main.viaA".to_string(), 3), ("Main.viaB".to_string(), 1)],
            0
        )
    );
    assert!(
        text.contains("called from: Main.viaA 75%, Main.viaB 25%\n"),
        "{text}"
    );
}

/// A row's calls from itself are not callers (SW-6656): `fact` recurses
/// without a tail call, but its line names its caller (`main` is inlined
/// into the entry) alone.
#[test]
fn a_row_does_not_name_itself_a_caller() {
    let source = r#"import Std (IO, Nat, Text)

def fact (n: Nat): Nat :=
  match n with
    | 0 => 1
    | Succ m => n * fact m

def main(): {IO} () := IO.print (fact 5).toText
"#
    .to_string();
    let (callers, text) = with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        session.load("test.sw", &source).expect("checks");
        let main = session.main().expect("`main` has the right type");
        let (result, profile) = session.run_main_fast_profiling_on(
            &main,
            Sampling::EachEntry,
            &mut "".as_bytes(),
            &mut Vec::new(),
            &mut NoTerminal,
            |_| {},
        );
        result.expect("runs");
        let profile = profile.expect("lowered");
        let callers = profile.callers("Main.fact");
        (callers, profile.report(0))
    });
    assert_eq!(callers, (vec![("(entry)".to_string(), 1)], 0));
    assert!(text.contains("called from: (entry) 100%\n"), "{text}");
}

/// SW-7167: a function's calls of itself are not counted for the
/// compute-once hint, whether or not they are tail calls: a tail-recursive
/// loop (`walk`) and a non-tail recursion (`deep`) each have one call from
/// outside, though both are entered 1,201 times.
#[test]
fn a_function_s_own_calls_are_not_counted_for_the_hint() {
    let (output, rows) = profiled(
        r#"import Std (IO, Nat, Text)

def walk (ctx: Nat) (n: Nat) (acc: Nat): Nat :=
  match n with
    | 0 => acc
    | Succ k => walk ctx k (acc + ctx)

def deep (ctx: Nat) (n: Nat): Nat :=
  match n with
    | 0 => 1
    | Succ k => ctx * deep ctx k

def main(): {IO} () := IO.print (walk 1 1200 0 + deep 1 1200).toText
"#,
    );
    assert_eq!(output, "1201\n");
    let find = |name: &str| rows.iter().find(|row| row.name == name).expect(name);
    let walk = find("Main.walk");
    assert_eq!(walk.calls, 1201);
    assert_eq!(walk.external_calls, 1);
    assert_eq!(walk.distinct_args, 1);
    let deep = find("Main.deep");
    assert_eq!(deep.calls, 1201);
    assert_eq!(deep.external_calls, 1);
    assert_eq!(deep.distinct_args, 1);
}

/// A parser whose alternative starts with an operation on a text literal
/// (`Parse.pick`'s `"do()"`, 2024 day 3's `instruction`) runs wholly in
/// handler twins: the optimiser keeps the request whole rather than
/// binding the parts of its now constant argument to `let`s, which left
/// that alternative without a twin and its operations on the effect
/// runtime (SW-7388).
#[test]
fn an_operation_on_a_literal_stays_off_the_effect_runtime() {
    let source = r#"import Std (Char, IO, List, Nat, Parse, Result, Text)

type Instruction = | Mul (left: Nat) (right: Nat) | Do | Dont

def instruction(): {Parse Char} Instruction := Parse.oneOf [
  () => Parse.between "mul(" ")" (() => Mul Parse.nat() (Parse.char ','; Parse.nat())),
  () => Parse.pick [("do()", Do), ("don't()", Dont)]
]

def show (r: Result (List Instruction) Parse.Failure): Text := match r with
  | Ok xs => "${xs.length}"
  | Err _ => "failed"

def main(): {IO} () := IO.print (show (Parse.run "xmul(2,3)do()?don't()mul(4,5]".toList (() => Parse.findAll instruction)))
"#
    .to_string();
    let (output, text) = with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        session.load("test.sw", &source).expect("checks");
        let main = session.main().expect("`main` has the right type");
        let mut output = Vec::new();
        let (result, profile) = session.run_main_fast_profiling_on(
            &main,
            Sampling::EachEntry,
            &mut "".as_bytes(),
            &mut output,
            &mut NoTerminal,
            |_| {},
        );
        result.expect("runs");
        (
            String::from_utf8(output).expect("text"),
            profile.expect("lowered").report(0),
        )
    });
    assert_eq!(output, "3\n");
    assert!(text.contains(" 0 operations routed"), "{text}");
}
