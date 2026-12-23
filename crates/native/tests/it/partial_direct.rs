//! `{Partial}` code run as ordinary recursion (stage 1 of
//! docs/proposals/partial-as-recursion.md, `stitchwort_rt::direct`), on the
//! machine and natively, against the reference runner: the same ticks at
//! every limit, the same output, and the ordinary depth limit for a
//! recursion that never ends (D4112).

use stitchwort_core::native::Native;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::run::{
    Event, Outcome as RefOutcome, Policy as RefPolicy, RunError as RefError,
};
use stitchwort_native::n1::{Options, compile, stack_for};
use stitchwort_rt::host::RunError;
use stitchwort_rt::ir::{Body, Expr, Global, GlobalId, GlobalKind, Lit, PrimOp, Reuse, TypeId};
use stitchwort_rt::{
    Limits, Outcome, Policy, Program, lower_main, run_main_native_with, run_main_with,
};

use crate::common::STACK;

/// How a run ended, the same for every runner.
#[derive(Debug, PartialEq, Eq)]
enum Ended {
    Finished,
    OutOfTicks,
    Failed(String),
}

fn session(source: &str) -> Session {
    let mut session = Session::for_stack(STACK);
    session.use_test_std_cache();
    session
        .load("test.sw", source)
        .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
    session
}

fn lowered(session: &mut Session) -> (Program, Limits) {
    let main = session.main().expect("`main` has the right type");
    let program = lower_main(
        &session.elab.ev(),
        session.elab.options.limits,
        main.term(),
        main.row,
    )
    .expect("lowers");
    (program, Limits::from_core(session.elab.options.limits))
}

/// The reference runner under `limit` ticks: how it ended, what it printed,
/// and the ticks in its trace.
fn reference(session: &mut Session, limit: Option<u64>) -> (Ended, String, u64) {
    let main = session.main().expect("`main` has the right type");
    let mut output = Vec::new();
    let mut ticks = 0;
    let result = session.run_main_with(
        &main,
        &mut "".as_bytes(),
        &mut output,
        &RefPolicy { max_ticks: limit },
        &mut |event| ticks += u64::from(event == Event::Tick),
    );
    let ended = match result {
        Ok(RefOutcome::Finished) => Ended::Finished,
        Ok(RefOutcome::OutOfTicks) => Ended::OutOfTicks,
        Err(RefError::Failed(message)) => Ended::Failed(message),
        Err(other) => panic!("{other}"),
    };
    (ended, String::from_utf8(output).expect("text"), ticks)
}

fn fast_ended(result: Result<Outcome, RunError>) -> Result<Ended, RunError> {
    match result {
        Ok(Outcome::Finished) => Ok(Ended::Finished),
        Ok(Outcome::OutOfTicks) => Ok(Ended::OutOfTicks),
        Err(e) => Err(e),
    }
}

fn machine(
    program: &Program,
    limits: Limits,
    limit: Option<u64>,
) -> (Result<Ended, RunError>, String) {
    let mut output = Vec::new();
    let result = run_main_with(
        program,
        limits,
        &Policy { max_ticks: limit },
        &mut "".as_bytes(),
        &mut output,
    );
    (fast_ended(result), String::from_utf8(output).expect("text"))
}

fn native(
    program: &Program,
    limits: Limits,
    limit: Option<u64>,
) -> (Result<Ended, RunError>, String) {
    let image = stitchwort_rt::code::compile(program);
    let islands = compile(program, image, Options::default()).expect("compiles");
    let stack =
        stack_for(limits.frames as u64, islands.max_frame, &islands.widest).expect("fits the cap");
    let mut output = Vec::new();
    let result = run_main_native_with(
        Box::new(islands),
        limits,
        stack.min(STACK),
        &Policy { max_ticks: limit },
        &mut "".as_bytes(),
        &mut output,
    );
    (fast_ended(result), String::from_utf8(output).expect("text"))
}

/// Whether `program` has a direct twin: its partial code runs as ordinary
/// recursion.
fn has_twins(program: &Program) -> bool {
    program
        .globals
        .iter()
        .any(|g| stitchwort_rt::direct::is_twin(&g.name))
}

/// `source` needs `expected` ticks on the reference runner, the machine and
/// native code, which end the same way and print the same at every limit
/// up to one past it.
fn needs(source: &str, expected: u64) {
    let source = source.to_string();
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, limits) = lowered(&mut session);
        assert!(has_twins(&program), "no direct twins");
        for limit in 0..=expected + 1 {
            let (ref_ended, ref_output, ref_ticks) = reference(&mut session, Some(limit));
            let (machine_ended, machine_output) = machine(&program, limits, Some(limit));
            let (native_ended, native_output) = native(&program, limits, Some(limit));
            let machine_ended = machine_ended.expect("the machine runs it");
            let native_ended = native_ended.expect("native code runs it");
            assert_eq!(machine_ended, ref_ended, "machine, limit {limit}");
            assert_eq!(native_ended, ref_ended, "native, limit {limit}");
            assert_eq!(ref_ticks, limit.min(expected), "limit {limit}");
            if limit < expected {
                assert_eq!(ref_ended, Ended::OutOfTicks, "limit {limit}");
            } else {
                assert_eq!(ref_ended, Ended::Finished, "limit {limit}");
            }
            assert_eq!(machine_output, ref_output, "machine, limit {limit}");
            assert_eq!(native_output, ref_output, "native, limit {limit}");
        }
    });
}

/// As [`needs`], for a program with a handler around partial code that
/// runs as plain code (SW-7582), whose ticks are counted on the reference
/// runner: at every limit the three stop at the same tick having printed
/// the same, so the limit stops the same call.
fn handled_needs(source: &str, at_least: u64) {
    let source = source.to_string();
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, limits) = lowered(&mut session);
        let handled = stitchwort_rt::direct::handlers::MARK;
        assert!(
            (program.globals.iter())
                .any(|g| g.name.contains(handled) && stitchwort_rt::direct::is_twin(&g.name)),
            "no handler twin that ticks"
        );
        let (ended, _, expected) = reference(&mut session, None);
        assert_eq!(ended, Ended::Finished);
        assert!(expected >= at_least, "{expected} ticks");
        for limit in 0..=expected + 1 {
            let (ref_ended, ref_output, ref_ticks) = reference(&mut session, Some(limit));
            let (machine_ended, machine_output) = machine(&program, limits, Some(limit));
            let (native_ended, native_output) = native(&program, limits, Some(limit));
            let machine_ended = machine_ended.expect("the machine runs it");
            let native_ended = native_ended.expect("native code runs it");
            assert_eq!(machine_ended, ref_ended, "machine, limit {limit}");
            assert_eq!(native_ended, ref_ended, "native, limit {limit}");
            assert_eq!(ref_ticks, limit.min(expected), "limit {limit}");
            let finished = if limit < expected {
                Ended::OutOfTicks
            } else {
                Ended::Finished
            };
            assert_eq!(ref_ended, finished, "limit {limit}");
            assert_eq!(machine_output, ref_output, "machine, limit {limit}");
            assert_eq!(native_output, ref_output, "native, limit {limit}");
        }
    });
}

/// Loops under a state handler, printing between them: a tail call, a call
/// that isn't one, two functions calling each other, and a catch each
/// step.
const HANDLED: &str = r#"
import Std (Fail, IO, List, Nat, Pair, Result, State)

def spin (i n: Nat): {State Nat, Partial} () :=
  if i == n then () else (State.modify (acc => acc + i); spin (i + 1) n)

def down: Nat → {State Nat, Partial} Nat
  | Zero => State.get ()
  | Succ m =>
    State.modify (n => n + 1)
    let below := down m
    State.modify (n => n + 1000)
    below + 1

def ping: Nat → {State Nat, Partial} Nat
  | Zero => 0
  | Succ m =>
    State.modify (n => n + m)
    pong m + 1

def pong: Nat → {State Nat, Partial} Nat
  | Zero => 100
  | Succ m => ping m

def one (i: Nat): {State Nat, Fail} Nat :=
  Fail.ensure (i % 2 ≠ 0) "even"
  State.modify (n => n + 10)
  i

def steps (i n: Nat): {State Nat, Partial} () :=
  if i == n then ()
  else
    let r := Fail.toResult (() => one i)
    steps (i + 1) n

def spun (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n)

def deep (n: Nat): {Partial} Pair Nat Nat := State.run 0 (() => down n)

def played (n: Nat): {Partial} Pair Nat Nat := State.run 0 (() => ping n)

def stepped (n: Nat): {Partial} Nat := State.exec 0 (() => steps 0 n)

def main(): {IO, Partial} () :=
  IO.print "${spun 5}"
  IO.print "${deep 3}"
  IO.print "${played 4}"
  IO.print "${stepped 4}"
"#;

#[test]
fn the_limit_stops_the_same_call_under_a_state_handler() {
    handled_needs(HANDLED, 16);
}

const RECURSION: &str = r#"
import Std (IO, Nat)

-- Not a tail call: each level waits for the one below.
def sumTo: Nat -> {Partial} Nat
  | 0 => 0
  | Succ below => Succ below + sumTo below

def isEven: Nat -> {Partial} Bool
  | 0 => True
  | Succ below => isOdd below

def isOdd: Nat -> {Partial} Bool
  | 0 => False
  | Succ below => isEven below

def main(): {IO, Partial} () :=
  IO.print "${sumTo 10} ${isEven 7} ${isEven 10}"
"#;

#[test]
fn recursion_and_mutual_recursion_tick_the_same_natively() {
    needs(RECURSION, 27);
}

/// `examples/accept/collatz.sw`'s function, from a partial loop over a
/// few numbers, as the SW-7244 probe sums it: 7 + 16 + 111 + the loop's 3.
const COLLATZ: &str = r#"
import Std (IO, Nat)

def next (n: Nat): Nat := if n % 2 == 0 then n / 2 else 3 * n + 1

def collatzSteps: Nat → {Partial} Nat
  | 1 => 0
  | n => 1 + collatzSteps (next n)

def total (ns: List Nat) (sum: Nat): {Partial} Nat := match ns with
  | [] => sum
  | [n, ..rest] => total rest (sum + collatzSteps n)

def main(): {IO, Partial} () := IO.print (Nat.toText (total [3, 7, 27] 0))
"#;

#[test]
fn collatz_ticks_the_same_natively() {
    needs(COLLATZ, 7 + 16 + 111 + 3);
}

/// Native code takes a tick the limit allows inline (SW-7265): in the
/// compiled twin, the generic operation call (`sw_prim`, the signature
/// `(ctx, op, args, n, dst)`) is only on cold paths, where the limit
/// refuses a tick or a number overflows a word. Ticking the same at every
/// limit is `collatz_ticks_the_same_natively`.
#[test]
fn a_twins_tick_calls_the_runtime_only_to_refuse_it() {
    with_stack(STACK, || {
        let mut session = session(COLLATZ);
        let (program, _) = lowered(&mut session);
        let image = stitchwort_rt::code::compile(&program);
        let listing = stitchwort_native::n1::listing(&program, &image, Options::default())
            .unwrap_or_else(|e| panic!("{e:#?}"));
        let twin = listing
            .split(";; ")
            .find(|f| f.starts_with("Main.collatzSteps.description[direct]\n"))
            .unwrap_or_else(|| panic!("no compiled twin in {listing}"));
        let prim_sigs: Vec<&str> = twin
            .lines()
            .filter_map(|l| l.trim().split_once(" = (i64, i32, i64, i64, i64) "))
            .map(|(sig, _)| sig)
            .collect();
        let prim_fns: Vec<String> = twin
            .lines()
            .filter_map(|l| l.trim().split_once(" = "))
            .filter(|(f, rest)| {
                f.starts_with("fn") && prim_sigs.iter().any(|s| rest.ends_with(&format!(" {s}")))
            })
            .map(|(f, _)| format!("call {f}("))
            .collect();
        assert!(!prim_fns.is_empty(), "no operation call in {twin}");
        let mut cold = false;
        let mut hot_calls = Vec::new();
        for line in twin.lines() {
            if line.starts_with("block") {
                cold = line.contains(" cold");
            } else if !cold && prim_fns.iter().any(|f| line.contains(f.as_str())) {
                hot_calls.push(line.trim());
            }
        }
        assert!(hot_calls.is_empty(), "{hot_calls:?} in\n{twin}");
    });
}

const WEIGHTS: &str = r#"
import Std (IO, List, Nat)

def weights: List Nat := List.range 0 50

def score (n: Nat): Nat := weights.length + n

def total (ns: List Nat): Nat := (ns.map score).sum

def main(): {IO} () := IO.print (Nat.toText (total [3, 7, 27]))
"#;

/// A global read takes the value from the run's cache of globals with no
/// call (SW-6725): `sw_global`, the signature `(ctx, g, out)`, is only on
/// cold paths, the first use of a global.
#[test]
fn a_global_read_calls_the_runtime_only_for_the_first_use() {
    with_stack(STACK, || {
        let mut session = session(WEIGHTS);
        let (program, _) = lowered(&mut session);
        let image = stitchwort_rt::code::compile(&program);
        let listing = stitchwort_native::n1::listing(&program, &image, Options::default())
            .unwrap_or_else(|e| panic!("{e:#?}"));
        let mut reads = 0;
        let mut hot_calls = Vec::new();
        for function in listing.split(";; ") {
            let sigs: Vec<&str> = function
                .lines()
                .filter_map(|l| l.trim().split_once(" = (i64, i32, i64) -> i64"))
                .map(|(sig, _)| sig)
                .collect();
            let global_fns: Vec<String> = function
                .lines()
                .filter_map(|l| l.trim().split_once(" = "))
                .filter(|(f, rest)| {
                    f.starts_with("fn") && sigs.iter().any(|s| rest.ends_with(&format!(" {s}")))
                })
                .map(|(f, _)| format!("call {f}("))
                .collect();
            let mut cold = false;
            for line in function.lines() {
                if line.starts_with("block") {
                    cold = line.contains(" cold");
                } else if global_fns.iter().any(|f| line.contains(f.as_str())) {
                    reads += 1;
                    if !cold {
                        hot_calls.push(line.trim().to_string());
                    }
                }
            }
        }
        assert!(reads > 0, "no global read in\n{listing}");
        assert!(hot_calls.is_empty(), "{hot_calls:?} in\n{listing}");
    });
}

/// A loop that never ends, written as a tail call, and a call whose result
/// nothing reads: both run until the tick limit stops them.
#[test]
fn a_runaway_loop_and_an_unread_call_stop_at_the_tick_limit() {
    let spin = r#"
import Std (IO, Nat)

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def main(): {IO, Partial} () := IO.print (Nat.toText (spin 0))
"#;
    let unread = r#"
import Std (IO, Nat)

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def five (n: Nat): {Partial} Nat :=
  let _ := spin n
  5

def main(): {IO, Partial} () := IO.print (Nat.toText (five 0))
"#;
    // A call that one branch doesn't read, in a list built after it and in
    // a sum after it: the passes that make such code a loop
    // (`stitchwort_rt::trmc`, `stitchwort_rt::sums`) would drop the call
    // from that branch, so they leave partial code alone.
    let built = r#"
import Std (IO, List, Nat)

def build (n: Nat): {Partial} List Nat :=
  let rest := build (n + 1)
  if n == 3 then [] else [n, ..rest]

def main(): {IO, Partial} () := IO.print (Nat.toText (build 0).length)
"#;
    let summed = r#"
import Std (IO, Nat)

def count (n: Nat): {Partial} Nat :=
  let rest := count (n + 1)
  if n == 3 then 0 else 1 + rest

def main(): {IO, Partial} () := IO.print (Nat.toText (count 0))
"#;
    for source in [spin, unread, built, summed] {
        let source = source.to_string();
        with_stack(STACK, move || {
            let mut session = session(&source);
            let (program, limits) = lowered(&mut session);
            assert!(has_twins(&program), "no direct twins");
            for limit in [0, 1, 1000] {
                let (ref_ended, _, ref_ticks) = reference(&mut session, Some(limit));
                assert_eq!(ref_ended, Ended::OutOfTicks);
                assert_eq!(ref_ticks, limit);
                let (on_machine, printed) = machine(&program, limits, Some(limit));
                assert_eq!(
                    on_machine.expect("runs"),
                    Ended::OutOfTicks,
                    "limit {limit}"
                );
                assert_eq!(printed, "");
                let (natively, printed) = native(&program, limits, Some(limit));
                assert_eq!(natively.expect("runs"), Ended::OutOfTicks, "limit {limit}");
                assert_eq!(printed, "");
            }
        });
    }
}

/// A partial computation that is made and never run runs nothing.
#[test]
fn a_partial_call_never_made_runs_nothing() {
    let source = r#"
import Std (IO, List, Nat)

def spin (n: Nat): {Partial} Nat := spin (n + 1)

def main(): {IO, Partial} () :=
  let calls: List (Nat → {Partial} Nat) := [spin, spin]
  IO.print (Nat.toText calls.length)
"#;
    with_stack(STACK, move || {
        let mut session = session(source);
        let (program, limits) = lowered(&mut session);
        let (ref_ended, ref_output, _) = reference(&mut session, Some(10));
        assert_eq!(ref_ended, Ended::Finished);
        let (on_machine, printed) = machine(&program, limits, Some(10));
        assert_eq!(
            (on_machine.expect("runs"), printed),
            (ref_ended, ref_output.clone())
        );
        let (natively, printed) = native(&program, limits, Some(10));
        assert_eq!(
            (natively.expect("runs"), printed),
            (Ended::Finished, ref_output)
        );
    });
}

/// A function `name` of one parameter with the shape `sums` and `trmc`
/// rewrite, a `let` of a call of itself that one branch doesn't read:
/// `let r := name n; switch n | 3 => <base> | _ => <step with r>`.
fn unread_call_function(
    program: &mut Program,
    name: &str,
    base: Expr,
    step: impl FnOnce(Expr) -> Expr,
) -> usize {
    let at = program.globals.len();
    let me = GlobalId(u32::try_from(at).expect("globals fit"));
    let body = Expr::Let(
        1,
        Box::new(Expr::Call(me, vec![Expr::Local(0)])),
        Box::new(Expr::NumSwitch(
            Box::new(Expr::Local(0)),
            vec![(3u32.into(), base)],
            Box::new(step(Expr::Local(1))),
        )),
    );
    let def = program.globals[0].def;
    program.globals.push(Global {
        name: name.into(),
        def,
        kind: GlobalKind::Function {
            params: 1,
            body: Body {
                frame: 2,
                expr: body,
            },
        },
        reuse: Reuse::None,
    });
    at
}

/// Whether global `at` is still as it was built, its `let` of a call
/// first, not turned into a wrapper of a twin (a bare call for `sums`, a
/// `let` of a new cell for `trmc`).
fn is_untouched(program: &Program, at: usize) -> bool {
    matches!(
        &program.globals[at].kind,
        GlobalKind::Function { body, .. }
            if matches!(&body.expr, Expr::Let(_, value, _) if matches!(**value, Expr::Call(..)))
    )
}

/// `sums` and `trmc` drop a `let` of a call that one branch doesn't read,
/// which would skip a call that never ends. The twins `direct` makes bind
/// every recursive call inside a block with its tick, a shape neither pass
/// matches, so the shape is built by hand here: the same function is
/// rewritten when it isn't a twin, and left as it is when it is.
#[test]
fn sums_and_trmc_leave_a_twins_unread_call_alone() {
    with_stack(STACK, || {
        let mut session = session(
            "import Std (IO, Nat)\n\n\
             def spin (n: Nat): {Partial} Nat := spin (n + 1)\n\n\
             def main(): {IO, Partial} () := IO.print (Nat.toText (spin 0))\n",
        );
        let (mut program, _) = lowered(&mut session);
        assert!(has_twins(&program), "no direct twins");
        let one = || Expr::Lit(Lit::Nat(1u32.into()));
        let sum = |r: Expr| Expr::Prim(PrimOp::Nat(Native::Add), vec![one(), r]);
        let list = |r: Expr| Expr::Ctor(TypeId(0), 1, vec![Expr::Local(0), r]);
        let zero = || Expr::Lit(Lit::Nat(0u32.into()));
        let nil = || Expr::Ctor(TypeId(0), 0, Vec::new());

        let plain_sum = unread_call_function(&mut program, "plain.sum", zero(), sum);
        let twin_sum = unread_call_function(&mut program, "twin[direct].sum", zero(), sum);
        stitchwort_rt::sums::apply(&mut program);
        assert!(!is_untouched(&program, plain_sum), "sums didn't rewrite it");
        assert!(is_untouched(&program, twin_sum), "sums dropped the call");

        let plain_list = unread_call_function(&mut program, "plain.list", nil(), list);
        let twin_list = unread_call_function(&mut program, "twin[direct].list", nil(), list);
        stitchwort_rt::trmc::apply(&mut program);
        assert!(
            !is_untouched(&program, plain_list),
            "trmc didn't rewrite it"
        );
        assert!(is_untouched(&program, twin_list), "trmc dropped the call");
    });
}

const RUNAWAY: &str = r#"
import Std (IO, Nat)

def down (n: Nat): {Partial} Nat := 1 + down (n + 1)

def main(): {IO, Partial} () := IO.print (Nat.toText (down 0))
"#;

/// A recursion that never ends and isn't a tail call holds a frame per
/// call, so it stops at the depth limit, as the same recursion written
/// without `Partial` does (D4112), with a note naming the function.
#[test]
fn a_runaway_recursion_stops_at_the_depth_limit() {
    with_stack(STACK, || {
        let mut session = session(RUNAWAY);
        let (program, limits) = lowered(&mut session);
        assert!(has_twins(&program), "no direct twins");
        let limits = Limits {
            frames: 10_000,
            native_frames: 10_000,
            ..limits
        };
        for (runner, (result, printed)) in [
            ("machine", machine(&program, limits, None)),
            ("native", native(&program, limits, None)),
        ] {
            assert_eq!(printed, "", "{runner}");
            match result {
                Err(RunError::Deep(note)) => {
                    assert!(note.contains("`Main.down`"), "{runner}: {note}");
                    assert!(!note.contains("effect runtime"), "{runner}: {note}");
                }
                other => panic!("{runner}: {other:?}"),
            }
        }
    });
}

/// A finishing non-tail recursion a million levels deep fits the default
/// limits on both.
#[test]
fn a_deep_recursion_that_finishes_fits_the_default_limits() {
    let source = r#"
import Std (IO, Nat)

def sumTo: Nat -> {Partial} Nat
  | 0 => 0
  | Succ below => Succ below + sumTo below

def main(): {IO, Partial} () := IO.print (Nat.toText (sumTo 1000000))
"#;
    with_stack(STACK, move || {
        let mut session = session(source);
        let (program, limits) = lowered(&mut session);
        assert!(has_twins(&program), "no direct twins");
        let expected = "500000500000\n".to_string();
        let (on_machine, printed) = machine(&program, limits, None);
        assert_eq!(
            (on_machine.expect("runs"), printed),
            (Ended::Finished, expected.clone())
        );
        let (natively, printed) = native(&program, limits, None);
        assert_eq!(
            (natively.expect("runs"), printed),
            (Ended::Finished, expected)
        );
    });
}

/// A body nested more deeply than the pass follows keeps today's path, and
/// runs the same.
#[test]
fn a_body_nested_too_deeply_keeps_the_runners_path() {
    let program = |lets: usize| {
        let mut source = String::from(
            "import Std (IO, Nat)\n\ndef deep (n: Nat): {Partial} Nat :=\n  let a0 := n\n",
        );
        for i in 1..=lets {
            let p = i - 1;
            source.push_str(&format!("  let a{i} := a{p} + a{p} - a{p}\n"));
        }
        source.push_str(&format!(
            "  if n == 0 then a{lets} else deep (n - 1)\n\n\
             def main(): {{IO, Partial}} () := IO.print (Nat.toText (deep 3))\n"
        ));
        source
    };
    for (lets, twinned) in [(20, true), (400, false)] {
        let source = program(lets);
        with_stack(STACK, move || {
            let mut session = session(&source);
            let (program, limits) = lowered(&mut session);
            assert_eq!(has_twins(&program), twinned, "{lets} lets");
            let (ref_ended, ref_output, ref_ticks) = reference(&mut session, None);
            assert_eq!((ref_ended, ref_ticks), (Ended::Finished, 3));
            for limit in [2, 3] {
                let (r, _, _) = reference(&mut session, Some(limit));
                let (m, _) = machine(&program, limits, Some(limit));
                let (n, _) = native(&program, limits, Some(limit));
                assert_eq!(m.expect("runs"), r, "machine, {lets} lets, limit {limit}");
                assert_eq!(n.expect("runs"), r, "native, {lets} lets, limit {limit}");
            }
            let (m, printed) = machine(&program, limits, None);
            assert_eq!(
                (m.expect("runs"), printed),
                (Ended::Finished, ref_output.clone())
            );
            let (n, printed) = native(&program, limits, None);
            assert_eq!((n.expect("runs"), printed), (Ended::Finished, ref_output));
        });
    }
}
