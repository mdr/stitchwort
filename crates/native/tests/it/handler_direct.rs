//! Handler removal, stage 1 (docs/proposals/handler-removal.md;
//! `stitchwort_rt::direct::handlers`): code under a state handler in view
//! compiled as plain code, on the machine and natively, against the
//! reference runner and against the same program with the pass off
//! (`STITCHWORT_DIRECT=0`, here `direct::handlers::with_switch`).

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::run::{Outcome as RefOutcome, Policy as RefPolicy};
use stitchwort_native::n1::{Options, compile, stack_for};
use stitchwort_rt::{
    Limits, Outcome, Policy, Program, lower_main, run_main_native_with, run_main_with,
};

use crate::common::STACK;

fn session(source: &str) -> Session {
    let mut session = Session::for_stack(STACK);
    session.use_test_std_cache();
    session
        .load("test.sw", source)
        .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
    session
}

/// `session`'s `main` lowered, with the pass on or off.
/// The program lowered with the pass on or off, and with or without
/// direct entries (off with `STITCHWORT_DIRECT_ENTRY=0`).
fn lowered(session: &mut Session, direct: bool, entries: bool) -> (Program, Limits) {
    use stitchwort_rt::direct::handlers::{with_entries, with_switch};
    let main = session.main().expect("`main` has the right type");
    let program = with_switch(direct, || {
        with_entries(entries, || {
            lower_main(
                &session.elab.ev(),
                session.elab.options.limits,
                main.term(),
                main.row,
            )
        })
    })
    .expect("lowers");
    program.validate().expect("well formed");
    (program, Limits::from_core(session.elab.options.limits))
}

fn reference(session: &mut Session) -> String {
    let main = session.main().expect("`main` has the right type");
    let mut output = Vec::new();
    let result = session.run_main_with(
        &main,
        &mut "".as_bytes(),
        &mut output,
        &RefPolicy { max_ticks: None },
        &mut |_| {},
    );
    assert!(matches!(result, Ok(RefOutcome::Finished)), "{result:?}");
    String::from_utf8(output).expect("text")
}

fn machine(program: &Program, limits: Limits) -> String {
    let mut output = Vec::new();
    let result = run_main_with(
        program,
        limits,
        &Policy { max_ticks: None },
        &mut "".as_bytes(),
        &mut output,
    );
    assert!(matches!(result, Ok(Outcome::Finished)), "{result:?}");
    String::from_utf8(output).expect("text")
}

fn native(program: &Program, limits: Limits) -> String {
    let image = stitchwort_rt::code::compile(program);
    let islands = compile(program, image, Options::default()).expect("compiles");
    let stack =
        stack_for(limits.frames as u64, islands.max_frame, &islands.widest).expect("fits the cap");
    let mut output = Vec::new();
    let result = run_main_native_with(
        Box::new(islands),
        limits,
        stack.min(STACK),
        &Policy { max_ticks: None },
        &mut "".as_bytes(),
        &mut output,
    );
    assert!(matches!(result, Ok(Outcome::Finished)), "{result:?}");
    String::from_utf8(output).expect("text")
}

/// How many handler twins `program` has.
fn twins(program: &Program) -> usize {
    (program.globals.iter())
        .filter(|g| g.name.ends_with(stitchwort_rt::direct::handlers::MARK))
        .count()
}

/// `source` prints `expected` on the reference runner, and on the machine
/// and natively with the pass on and off; with it on, `twinned` says
/// whether handler twins were made (`None`: not checked).
fn agrees(source: &str, expected: &str, twinned: impl Into<Option<bool>>) {
    agrees_with(source, expected, twinned.into(), true)
}

fn agrees_with(source: &str, expected: &str, twinned: Option<bool>, with_reference: bool) {
    let (source, expected) = (source.to_string(), expected.to_string());
    with_stack(STACK, move || {
        let mut session = session(&source);
        if with_reference {
            assert_eq!(reference(&mut session), expected, "reference");
        }
        for (direct, entries) in [(true, false), (true, true), (false, false)] {
            let (program, limits) = lowered(&mut session, direct, entries);
            let made = twins(&program);
            if direct && !entries {
                if let Some(twinned) = twinned {
                    assert_eq!(made > 0, twinned, "twins made: {made}");
                }
            } else if !direct {
                assert_eq!(made, 0, "twins with the pass off");
            }
            let on = format!("on: {direct}, entries: {entries}");
            assert_eq!(machine(&program, limits), expected, "machine, {on}");
            assert_eq!(native(&program, limits), expected, "native, {on}");
        }
    });
}

/// A state handler whose `bump` resumes last and whose `quit` never does:
/// the operation is answered in place and `quit` is an early return. The
/// second run quits; the third runs a function value under the handler,
/// which falls back to today's runtime from inside the twin.
const COUNTER: &str = r#"
import Std (Empty, IO, List, Nat)

ability Counter where
  bump: Nat → {Counter} Nat
  quit: () → {Counter} Empty

def sumUp (xs: List Nat) (total: Nat): {Counter} Nat := match xs with
  | [] => total
  | [x, ..rest] =>
    let seen := Counter.bump x
    if seen > 10 then Empty.absurd Counter.quit() else sumUp rest (total + seen)

def each (xs: List Nat) (f: Nat → {Counter} ()): {Counter} () := match xs with
  | [] => ()
  | [x, ..rest] =>
    f x
    each rest f

def runCounter (program: () → {Counter} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Counter.bump by, k => state => k state (state + by)
      | Counter.quit u, k => state => 0
  go 0

def main(): {IO} () :=
  IO.print "${runCounter (() => sumUp [1, 2, 3] 0)} ${runCounter (() => sumUp [5, 6, 7] 0)}"
  let second := runCounter (() =>
    each [1, 2, 3] (x =>
      let _ := Counter.bump x
      ())
    7)
  IO.print "${second}"
"#;

#[test]
fn resuming_last_and_never_agree_with_the_pass_off() {
    agrees(COUNTER, "10 0\n13\n", true);
}

/// A clause that resumes on one path only isn't in stage 1's scope: the
/// handler keeps today's path whole.
#[test]
fn a_clause_that_resumes_on_some_paths_keeps_todays_path() {
    let source = r#"
import Std (IO, Nat)

ability Ask where
  ask: Nat → {Ask} Nat

def asks (n: Nat): {Ask} Nat := Ask.ask n + Ask.ask (n + 1)

def runAsk (program: () → {Ask} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => if n > 5 then 100 else k n (state + 1)
  go 0

def main(): {IO} () := IO.print "${runAsk (() => asks 1)} ${runAsk (() => asks 5)}"
"#;
    agrees(source, "5 100\n", false);
}

/// A handler inside the handled computation, a computation stored and run
/// twice, and one built and never run.
#[test]
fn nested_handlers_and_stored_computations_agree() {
    let source = format!(
        "{COUNTER}\n{}",
        r#"
def twice (c: () → {Counter} Nat): {Counter} Nat := c() + c()

def nested(): {Counter} Nat :=
  let inner := runCounter (() => sumUp [1, 2] 0)
  let outer := Counter.bump inner
  outer + inner

def check(): {IO} () :=
  let unused: List (() → {Counter} Nat) := [() => sumUp [100] 0]
  IO.print "${runCounter (() => twice (() => sumUp [1, 1] 0))} ${runCounter nested} ${unused.length}"
"#
    )
    .replace("def main(): {IO} () :=\n", "def main(): {IO} () :=\n  check()\n");
    agrees(&source, "10 8 1\n10 0\n13\n", true);
}

/// A parser: `Parse.run`'s handler, with `many` and `optional` (a handler
/// nested inside, function values) and a failure. The parser reaches the
/// handler as a function value, run by its direct entry or, with entries
/// off, by the residual fold; twins are made either way, for the code
/// `Parse.whole` wraps around it.
#[test]
fn a_parser_agrees_with_the_pass_off() {
    let source = r#"
import Std (Char, IO, List, Nat, Parse, Result, Text)

def item(): {Parse Char} Nat :=
  let n := Parse.nat()
  let _ := Parse.optional (() => Parse.char ',')
  n

def items(): {Parse Char} List Nat := Parse.many item

def total: List Nat → Nat
  | [] => 0
  | [n, ..rest] => n + total rest

def show (r: Result (List Nat) Parse.Failure): Text := match r with
  | Ok ns => "${ns.length} ${total ns}"
  | Err _ => "failed"

def main(): {IO} () :=
  IO.print (show (Parse.whole "1,22,333".toList items))
  IO.print (show (Parse.whole "1,x".toList items))
"#;
    agrees(source, "3 356\nfailed\n", true);
}

/// `Parse.optional`'s handler inside `Parse.run`'s, with the parsers
/// called directly: the inner handler forwards every operation but `stop`
/// (which it catches, resetting the outer state) and `fatal` (which it
/// raises again), so it is a match on the result, and nothing runs by the
/// effect runtime. A stop inside it, one outside it, and none.
#[test]
fn a_transparent_inner_handler_agrees_with_the_pass_off() {
    let source = r#"
import Std (Char, IO, List, Nat, Option, Parse, Result, Text)

def item(): {Parse Char} Nat :=
  let n := Parse.nat()
  let comma := Parse.optional (() => Parse.char ',')
  match comma with
    | Some _ => n + 1000
    | None => n

def pair(): {Parse Char} Nat :=
  let a := item()
  let b := item()
  let c := Parse.optional (() => Parse.char ';')
  a + b

def show (r: Result Nat Parse.Failure): Text := match r with
  | Ok n => "${n}"
  | Err _ => "failed"

def main(): {IO} () :=
  IO.print (show (Parse.run "1,22;".toList pair))
  IO.print (show (Parse.run "1,x".toList pair))
  IO.print (show (Parse.run "7,8".toList pair))
"#;
    agrees(source, "1023\nfailed\n1015\n", None);
}

/// A handled recursion that isn't a tail call holds a frame per level
/// (D4112); a hundred thousand levels fit the default limits.
#[test]
fn a_deep_handled_recursion_fits_the_default_limits() {
    let source = r#"
import Std (IO, Nat)

ability Counter where
  bump: Nat → {Counter} Nat

def deep: Nat → {Counter} Nat
  | 0 => 0
  | Succ below =>
    let _ := Counter.bump 1
    1 + deep below

def counted (n: Nat): Nat :=
  let go: Nat → Nat :=
    handle deep n with
      | return value => state => value + state
      | Counter.bump by, k => state => k state (state + by)
  go 0

def main(): {IO} () := IO.print "${counted 100000}"
"#;
    // The reference runner takes gigabytes for this depth.
    agrees_with(source, "200000\n", Some(true), false);
}

/// A function of the program held as a value and applied under the
/// handler (`Parse.findAll instruction`'s shape; a list keeps the
/// optimiser from specialising it away) runs by its direct entry: its twin
/// is listed in the table of entries, and the program agrees. Its
/// continuation is a lifted constant (`Done(UnitValue)`), read in place.
#[test]
fn a_function_used_as_a_value_runs_by_its_direct_entry() {
    use stitchwort_rt::ir::{Expr, GlobalKind};
    let source = format!(
        "{COUNTER}\n{}",
        r#"
def bumpBy (x: Nat): {Counter} () :=
  let _ := Counter.bump x
  ()

def runAll (fs: List (Nat → {Counter} ())) (x: Nat): {Counter} () := match fs with
  | [] => ()
  | [f, ..rest] =>
    f x
    runAll rest x

def bumpAll(): {Counter} Nat :=
  runAll [bumpBy, bumpBy] 5
  7

def check(): {IO} () := IO.print "${runCounter bumpAll}"
"#
    )
    .replace(
        "def main(): {IO} () :=\n",
        "def main(): {IO} () :=\n  check()\n",
    );
    agrees(&source, "17\n10 0\n13\n", true);
    let source = source.clone();
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, _) = lowered(&mut session, true, true);
        let twin = (program.globals.iter())
            .position(|g| g.name.ends_with(".bumpBy[handled]"))
            .expect("bumpBy has a twin");
        let listed = program.globals.iter().any(|g| {
            matches!(&g.kind, GlobalKind::Constant { body }
                if matches!(&body.expr, Expr::Ctor(_, _, fields)
                    if fields.iter().any(|f| matches!(f, Expr::Global(id) if id.0 as usize == twin))))
        });
        assert!(listed, "bumpBy's twin is a direct entry");
    });
}

/// A handled function wide rather than deep (forty arms of six operations
/// each): its twin calls its continuations' twins once it would pass the
/// pass's size budget, so no body is on native code's slow path for large
/// ones (over 128 registers or 512 instructions), and the program agrees.
#[test]
fn a_wide_twin_stays_within_native_codes_limits() {
    let mut source = String::from(
        r#"
import Std (IO, Nat)

ability Counter where
  bump: Nat → {Counter} Nat

def wide (n: Nat): {Counter} Nat := match n with
"#,
    );
    let arms = 40;
    for arm in 0..arms {
        let pattern = if arm + 1 == arms {
            "_".to_string()
        } else {
            arm.to_string()
        };
        source.push_str(&format!("  | {pattern} =>\n"));
        for i in 1..=6 {
            source.push_str(&format!("    let a{i} := Counter.bump {}\n", arm + i));
        }
        source.push_str("    a1 + a2 + a3 + a4 + a5 + a6\n");
    }
    source.push_str(
        r#"
def counted (n: Nat): Nat :=
  let go: Nat → Nat :=
    handle wide n with
      | return value => state => value + state
      | Counter.bump by, k => state => k (by + state) (state + 1)
  go 0

def main(): {IO} () := IO.print "${counted 0} ${counted 17} ${counted 99}"
"#,
    );
    agrees(&source, "42 144 276\n", true);
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, _) = lowered(&mut session, true, true);
        let image = stitchwort_rt::code::compile(&program);
        let regs = image.codes.iter().map(|c| c.regs).max().unwrap_or(0);
        let instrs = (image.codes.iter())
            .map(|c| c.instrs.len())
            .max()
            .unwrap_or(0);
        assert!(
            regs <= 128 && instrs <= 512,
            "largest body: {regs} registers, {instrs} instructions"
        );
    });
}

/// A body nested more deeply than the pass follows: past the depth cap the
/// rest is a residual fold, and the program runs the same.
#[test]
fn a_body_nested_too_deeply_falls_back_and_agrees() {
    let mut source = String::from(
        r#"
import Std (IO, Nat)

ability Counter where
  bump: Nat → {Counter} Nat

def long (n: Nat): {Counter} Nat :=
  let a0 := n
"#,
    );
    let lets = 400;
    for i in 1..=lets {
        source.push_str(&format!("  let a{i} := Counter.bump a{}\n", i - 1));
    }
    source.push_str(&format!(
        "  a{lets}\n{}",
        r#"
def counted (n: Nat): Nat :=
  let go: Nat → Nat :=
    handle long n with
      | return value => state => value + state
      | Counter.bump by, k => state => k (by + 1) state
  go 0

def main(): {IO} () := IO.print "${counted 3}"
"#
    ));
    // The optimiser may inline `long` into the handle site, so whether a
    // twin is made isn't the point here.
    agrees(&source, "403\n", None);
}
