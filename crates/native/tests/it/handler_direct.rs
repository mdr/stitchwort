//! Handler removal, stage 1 (docs/proposals/handler-removal.md;
//! `stitchwort_rt::direct::handlers`): code under a state handler in view
//! compiled as plain code, on the machine and natively, against the
//! reference runner and against the same program with the pass off
//! (`STITCHWORT_DIRECT_HANDLERS=0`, here `direct::handlers::with_handlers`,
//! which leaves SW-7245's `{Partial}` twins on; and the whole pass,
//! `STITCHWORT_DIRECT=0`, `with_switch`).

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
    lowered_with(session, direct, direct, entries)
}

/// As [`lowered`], with handler removal switched apart from the rest of
/// the pass (`direct`: the whole pass, so SW-7245's `{Partial}` twins too).
fn lowered_with(
    session: &mut Session,
    direct: bool,
    handlers: bool,
    entries: bool,
) -> (Program, Limits) {
    use stitchwort_rt::direct::handlers::{with_entries, with_handlers, with_switch};
    let main = session.main().expect("`main` has the right type");
    let program = with_switch(direct, || {
        with_handlers(handlers, || {
            with_entries(entries, || {
                lower_main(
                    &session.elab.ev(),
                    session.elab.options.limits,
                    main.term(),
                    main.row,
                )
            })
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

/// Three functions of a smaller row, called from a larger one six times:
/// each call converts between the same two rows, and that mapping is read
/// off its code once (SW-8257).
#[test]
fn a_mapping_many_calls_share_is_read_once() {
    let source = r#"
import Std (Empty, Fail, IO, Nat, State)

ability Quit where
  quit: Nat → {Quit} Empty

def Quit.caught (prog: () → {Quit | e} Nat): {e} Nat :=
  handle prog() with
    | return x => x
    | Quit.quit n, _ => 1000 + n

def low: Nat → {State Nat, Quit} Nat
  | Zero => State.get ()
  | Succ n =>
    State.modify (s => s + 1)
    if State.get () > 90 then Empty.absurd (Quit.quit n) else low n

def high: Nat → {State Nat, Quit, Fail} Nat
  | Zero => low 1 + low 2 + low 3
  | Succ n =>
    let a := low n + low 1 + low 2
    if a > 900 then Fail.fail "big" else high n

def main(): {IO} () :=
  IO.print "${Fail.orElse 7 (() => Quit.caught (() => State.eval 0 (() => high 4)))}"
"#;
    agrees(source, "64\n", true);
    with_stack(STACK, move || {
        use stitchwort_rt::direct::handlers::mappings_read;
        let mut session = session(source);
        let before = mappings_read();
        let (program, _) = lowered(&mut session, true, true);
        let read = mappings_read() - before;
        assert!(has_twin(&program, "low"), "`low` runs under the state");
        assert!((1..=4).contains(&read), "{read} readings");
    });
}

/// A state under eight abilities that only stop: the mappings of its nine
/// abilities are read, though each names its rest's twice (SW-8257).
#[test]
fn a_state_among_nine_abilities_is_removed() {
    use std::fmt::Write;
    let mut source = String::from("import Std (Empty, IO, Nat, State)\n");
    let (mut row, mut tests) = (String::new(), String::new());
    let mut run = String::from("State.eval 0 (() => loop 20 0)");
    for i in 0..8 {
        write!(
            source,
            r#"
ability E{i} where
  stop{i}: Nat → {{E{i}}} Empty

def caught{i} (prog: () → {{E{i} | e}} Nat): {{e}} Nat :=
  handle prog() with
    | return x => x
    | E{i}.stop{i} n, _ => 100{i} + n
"#
        )
        .expect("writes");
        write!(row, "E{i}, ").expect("writes");
        writeln!(
            tests,
            "    let _ := if s == {} then Empty.absurd (E{i}.stop{i} s) else 0",
            13 + i
        )
        .expect("writes");
        run = format!("caught{i} (() => {run})");
    }
    write!(
        source,
        r#"
def loop: Nat → Nat → {{{row}State Nat}} Nat
  | 0, acc => acc
  | Succ n, acc =>
    State.modify (s => s + 1)
    let s := State.get ()
{tests}    loop n (acc + s)

def main(): {{IO}} () :=
  IO.print "${{{run}}}"
"#
    )
    .expect("writes");
    agrees(&source, "1013\n", true);
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        assert!(has_twin(&program, "loop"), "`loop` runs under the state");
    });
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
        // Handler removal off keeps the `{Partial}` twins on, so the
        // comparison isolates handler removal; the last row is the whole
        // pass off.
        for (direct, handlers, entries) in [
            (true, true, false),
            (true, true, true),
            (true, false, false),
            (false, false, false),
        ] {
            let (program, limits) = lowered_with(&mut session, direct, handlers, entries);
            let made = twins(&program);
            if handlers && !entries {
                if let Some(twinned) = twinned {
                    assert_eq!(made > 0, twinned, "twins made: {made}");
                }
            } else if !handlers {
                assert_eq!(made, 0, "handler twins with handler removal off");
            }
            let on = format!("pass: {direct}, handlers: {handlers}, entries: {entries}");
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

/// A function value that has no direct entry, beside one that has: a
/// partial application of a two-parameter function is a `Pap`, which the
/// run-time lookup misses, so it runs by the residual fold while entries
/// are on.
#[test]
fn a_function_value_with_no_entry_runs_by_the_fold() {
    let source = format!(
        "{COUNTER}\n{}",
        r#"
def bumpBy (x: Nat): {Counter} () :=
  let _ := Counter.bump x
  ()

def addThen (y: Nat) (x: Nat): {Counter} () :=
  let _ := Counter.bump (x + y)
  ()

def runAll (fs: List (Nat → {Counter} ())) (x: Nat): {Counter} () := match fs with
  | [] => ()
  | [f, ..rest] =>
    f x
    runAll rest x

def bumpAll(): {Counter} Nat :=
  runAll [addThen 3, bumpBy] 5
  7

def check(): {IO} () := IO.print "${runCounter bumpAll}"
"#
    )
    .replace(
        "def main(): {IO} () :=\n",
        "def main(): {IO} () :=\n  check()\n",
    );
    agrees(&source, "20\n10 0\n13\n", true);
}

/// Two handle sites in sibling arms of one body, where the lowerer may give
/// a slot bound inside the first site's computation the number of a
/// variable the second reads from outside its own. Built by hand from
/// `runBoth`'s IR (recursive and reached through a list built at run time,
/// so the optimiser neither inlines, specialises nor unrolls it, and the
/// edited body is the one that runs), since the optimiser removes such
/// `let`s from source probes: the `else` arm's site (translated first)
/// binds `v4` to a closure inside its computation; the `then` arm binds
/// `v4` to the parameter `f` outside its site and runs it. What the first
/// site learned about `v4` must not be read through at the second, which
/// runs `f`.
#[test]
fn a_slot_bound_at_one_handle_site_is_not_read_at_the_next() {
    use stitchwort_rt::direct::{Facts, handlers::with_switch};
    use stitchwort_rt::effect::EffectOp;
    use stitchwort_rt::ir::{Body, Expr, GlobalKind, Lambda, LambdaId, PrimOp};
    const K: u32 = 4;

    /// The computation of the handle site `let v2 = fold(…, c); apply v2(0)`.
    fn site_comp(e: &mut Expr) -> &mut Expr {
        let Expr::Let(_, v, _) = e else {
            panic!("a handle site: {e:?}")
        };
        let Expr::Prim(PrimOp::Effect(EffectOp::RunPure), a) = &mut **v else {
            panic!("RunPure")
        };
        let Expr::Prim(PrimOp::Effect(EffectOp::FoldStateComp), a) = &mut a[0] else {
            panic!("FoldStateComp")
        };
        &mut a[2]
    }

    let source = format!(
        "{COUNTER}\n{}",
        r#"
def runBoth (n: Nat) (b: Bool) (f: () → {Counter} Nat): Nat := match n with
  | Succ m => runBoth m b f
  | Zero => if b then runCounter (() => sumUp [1, 2] 0) else runCounter f

def runEach (fs: List (() → {Counter} Nat)) (b: Bool): List Nat := match fs with
  | [] => []
  | [f, ..rest] => [runBoth 1 b f, ..runEach rest b]

def jobs (n: Nat): List (() → {Counter} Nat) := List.replicate n (() => sumUp [5] 0)

def check(): {IO} () :=
  let fs := jobs (IO.args().length + 1)
  IO.print "${runEach fs True} ${runEach fs False}"
"#
    )
    .replace("import Std (Empty,", "import Std (Bool, Empty,")
    .replace(
        "def main(): {IO} () :=\n",
        "def main(): {IO} () :=\n  check()\n",
    );
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (mut program, limits) = lowered(&mut session, false, false);
        let at = (program.globals.iter())
            .position(|g| g.name.ends_with(".runBoth"))
            .expect("runBoth");
        let lambda = LambdaId(program.lambdas.len() as u32);
        let GlobalKind::Function { body, .. } = &mut program.globals[at].kind else {
            panic!("a function")
        };
        let Expr::Match(_, _, arms) = &mut body.expr else {
            panic!("a match on n: {:?}", body.expr)
        };
        let zero = (arms.iter_mut())
            .find_map(|a| match &mut a.body {
                e @ Expr::If(..) => Some(e),
                _ => None,
            })
            .expect("the `Zero` arm");
        let Expr::If(_, then, other) = zero else {
            unreachable!()
        };
        // `apply v2(UnitValue)`: the `else` site's computation.
        let Expr::Apply(f, args) = site_comp(other).clone() else {
            panic!("an apply")
        };
        assert!(matches!(*f, Expr::Local(2)), "f is v2");
        // The `then` site's computation, `sumUp [1, 2] 0`, becomes a lambda
        // the `else` site binds to v4 and runs.
        let sum = std::mem::replace(
            site_comp(then),
            Expr::Apply(Box::new(Expr::Local(K)), args.clone()),
        );
        **then = Expr::Let(K, Box::new(Expr::Local(2)), then.clone());
        *site_comp(other) = Expr::Let(
            K,
            Box::new(Expr::Closure(lambda, vec![])),
            Box::new(Expr::Apply(Box::new(Expr::Local(K)), args)),
        );
        body.frame = body.frame.max(K + 1);
        program.lambdas.push(Lambda {
            params: 1,
            captures: 0,
            body: Body {
                frame: 1,
                expr: sum,
            },
            dispatch: false,
            origin: None,
        });
        program.validate().expect("well formed by hand");
        let expected = machine(&program, limits);
        assert_eq!(expected, "[5] [4]\n10 0\n13\n", "the program as built");
        let type_named = |name: &str| {
            (program.types.iter())
                .position(|t| &*t.name == name)
                .map(|i| stitchwort_rt::ir::TypeId(i as u32))
        };
        let facts = Facts {
            pure_partial: vec![false; program.globals.len()],
            comp: Some(type_named("Effect.Comp").expect("Comp")),
            plus: Some(type_named("Effect.Plus").expect("Plus")),
            rec: None,
            from_no: None,
            optimize: None,
        };
        with_switch(true, || stitchwort_rt::direct::apply(&mut program, &facts));
        program.validate().expect("well formed after the pass");
        assert!(twins(&program) > 0, "the pass translated the sites");
        assert_eq!(machine(&program, limits), expected, "machine");
        assert_eq!(native(&program, limits), expected, "native");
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

/// `COUNTER` with `main` preceded by `check()`, which `body` defines.
fn with_check(body: &str) -> String {
    format!("{COUNTER}\n{body}").replace(
        "def main(): {IO} () :=\n",
        "def main(): {IO} () :=\n  check()\n",
    )
}

/// Two handle sites in one body, one after the other, each with lets of
/// its own in its computation, the second reading the first's result: the
/// source-level counterpart of the IR test above, which pins what the
/// first site learns about a slot staying out of the second.
#[test]
fn two_handle_sites_in_sequence_agree() {
    let source = with_check(
        r#"
def both (a: Nat) (b: Nat): Nat :=
  let first := runCounter (() =>
    let x := Counter.bump a
    let y := Counter.bump (x + 1)
    x + y)
  let second := runCounter (() =>
    let y := Counter.bump b
    let z := Counter.bump (y + first)
    y * 10 + z)
  first * 100 + second

def check(): {IO} () := IO.print "${both 2 3} ${both 0 0}"
"#,
    );
    agrees(&source, "511 101\n10 0\n13\n", true);
}

/// One function called under the handler with the same constructor for
/// different parameters gets two twins, which native code tells apart by
/// name (SW-7294: both were `pick[True][handled]`, a duplicate definition).
#[test]
fn twins_for_one_constructor_in_different_places_have_their_own_names() {
    let source = with_check(
        r#"
def pick (a: Bool) (b: Bool) (xs: List Nat): {Counter} Nat := match xs with
  | [] => if a then 0 else if b then 100 else 1000
  | [x, ..rest] =>
    let seen := Counter.bump x
    seen + pick a b rest

def both (flag: Bool): Nat := runCounter (() =>
  let x := pick True flag [1]
  let y := pick flag True [2]
  x + y)

def check(): {IO} () := IO.print "${both False} ${both True}"
"#,
    );
    let probe = source.clone();
    with_stack(STACK, move || {
        let mut session = session(&probe);
        let (program, _) = lowered(&mut session, true, false);
        let mut names: Vec<&str> = (program.globals.iter())
            .map(|g| &*g.name)
            .filter(|name| name.contains(".pick"))
            .collect();
        let all = names.len();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), all, "twins share a name: {names:?}");
    });
    agrees(&source, "104 4\n10 0\n13\n", true);
}

/// A closure of a lambda whose twin isn't wholly direct (it applies a
/// partial application, which has no entry, so its twin holds a fallback
/// fold), beside a function that is: the closure is not listed, and runs
/// by the residual fold with entries on.
#[test]
fn a_closure_whose_twin_is_not_wholly_direct_agrees() {
    let source = with_check(
        r#"
def bumpBy (x: Nat): {Counter} () :=
  let _ := Counter.bump x
  ()

def addThen (y: Nat) (x: Nat): {Counter} () :=
  let _ := Counter.bump (x + y)
  ()

def runAll (fs: List (Nat → {Counter} ())) (x: Nat): {Counter} () := match fs with
  | [] => ()
  | [f, ..rest] =>
    f x
    runAll rest x

def bumpAll(): {Counter} Nat :=
  runAll [bumpBy, x => runAll [addThen 3] x] 5
  7

def check(): {IO} () := IO.print "${runCounter bumpAll}"
"#,
    );
    agrees(&source, "20\n10 0\n13\n", true);
}

/// A lambda used both inlined (the optimiser lifts it to a global,
/// `{owner}.λ{l}`) and as a closure lowers with unique global names, which
/// `validate` checks (SW-7295). This doesn't reproduce a clash with the old
/// twin name; it guards the naming.
#[test]
fn a_lifted_lambda_and_a_lambdas_twin_have_their_own_names() {
    let source = with_check(
        r#"
def bumpTwice (y: Nat): {Counter} Nat :=
  let step := (x: Nat) => Counter.bump (x + y)
  let a := step 1
  each [1, 2] (x =>
    let _ := step x
    ())
  a + y

def check(): {IO} () := IO.print "${runCounter (() => bumpTwice 10)}"
"#,
    );
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, _) = lowered(&mut session, true, false);
        program.validate().expect("lowered program is well formed");
    });
}

/// The twins of `program` that nothing reaches from its own code (its
/// globals before the first twin, its lambdas and its entry) but that
/// still have a body of their own.
fn unreachable_twins_with_code(program: &Program) -> Vec<String> {
    use stitchwort_rt::ir::{Expr, GlobalKind};
    let is_twin =
        |i: usize| (program.globals[i].name).ends_with(stitchwort_rt::direct::handlers::MARK);
    let mut seen = vec![false; program.globals.len()];
    let mut stack: Vec<usize> = (0..program.globals.len())
        .filter(|&i| !is_twin(i))
        .collect();
    let mut bodies: Vec<&Expr> = program.lambdas.iter().map(|l| &l.body.expr).collect();
    bodies.push(&program.entry.expr);
    loop {
        for body in bodies.drain(..) {
            let mut exprs = vec![body];
            while let Some(e) = exprs.pop() {
                if let Expr::Call(g, _) | Expr::PartialApp(g, _) | Expr::Global(g) = e {
                    stack.push(g.0 as usize);
                }
                match e {
                    Expr::Local(_)
                    | Expr::Captured(_)
                    | Expr::Global(_)
                    | Expr::Erased
                    | Expr::Lit(_)
                    | Expr::DoneK
                    | Expr::Unreachable => {}
                    Expr::Call(_, a)
                    | Expr::Prim(_, a)
                    | Expr::PartialApp(_, a)
                    | Expr::Closure(_, a)
                    | Expr::Ctor(_, _, a) => exprs.extend(a),
                    Expr::Apply(f, a) => {
                        exprs.push(f);
                        exprs.extend(a);
                    }
                    Expr::Let(_, v, b) => exprs.extend([&**v, &**b]),
                    Expr::Match(x, _, arms) => {
                        exprs.push(x);
                        exprs.extend(arms.iter().map(|a| &a.body));
                    }
                    Expr::NumSwitch(x, cases, default) => {
                        exprs.push(x);
                        exprs.extend(cases.iter().map(|(_, e)| e));
                        exprs.push(default);
                    }
                    Expr::If(c, t, e) => exprs.extend([&**c, &**t, &**e]),
                }
            }
        }
        let Some(i) = stack.pop() else { break };
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } =
            &program.globals[i].kind
        {
            bodies.push(&body.expr);
        }
    }
    (0..program.globals.len())
        .filter(|&i| is_twin(i) && !seen[i])
        .filter(|&i| match &program.globals[i].kind {
            GlobalKind::Function { body, .. } => !matches!(body.expr, Expr::Unreachable),
            _ => true,
        })
        .map(|i| program.globals[i].name.to_string())
        .collect()
}

/// A twin asked for by a table of direct entries but left out of it (not
/// wholly direct), which nothing else calls, keeps no code: the image is
/// built at the start of every run and lives as long as it, so code for
/// twins that never run cost a parser's run its peak heap (SW-7298).
#[test]
fn a_twin_no_table_lists_and_nothing_calls_has_no_code() {
    let source = with_check(
        r#"
def addThen (y: Nat) (x: Nat): {Counter} () :=
  let _ := Counter.bump (x + y)
  ()

def runAll (fs: List (Nat → {Counter} ())) (x: Nat): {Counter} () := match fs with
  | [] => ()
  | [f, ..rest] =>
    f x
    runAll rest x

def bumpAll(): {Counter} Nat :=
  runAll [x => runAll [addThen 3] x] 5
  7

def check(): {IO} () := IO.print "${runCounter bumpAll}"
"#,
    );
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, limits) = lowered(&mut session, true, true);
        assert_eq!(unreachable_twins_with_code(&program), Vec::<String>::new());
        assert_eq!(machine(&program, limits), "15\n10 0\n13\n");
    });
}

/// A lambda only another lambda makes a closure of (the inner `y => ..`
/// closure, made in the body of `x => ..`) is named after the definition
/// both were written in, `bumpAll`, in its twin's name and so in profiles;
/// not after the program's first global (SW-7376).
#[test]
fn a_lambda_made_in_a_lambda_is_named_after_its_definition() {
    let source = with_check(
        r#"
def addThen (y: Nat) (x: Nat): {Counter} () :=
  let _ := Counter.bump (x + y)
  ()

def runAll (fs: List (Nat → {Counter} ())) (x: Nat): {Counter} () := match fs with
  | [] => ()
  | [f, ..rest] =>
    f x
    runAll rest x

def bumpAll(): {Counter} Nat :=
  runAll [x => runAll [y => addThen (x + y) y] x] 5
  7

def check(): {IO} () := IO.print "${runCounter bumpAll}"
"#,
    );
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, _) = lowered(&mut session, true, true);
        let closures: Vec<String> = (program.globals.iter())
            .map(|g| g.name.to_string())
            .filter(|name| name.contains("[closure]"))
            .collect();
        assert!(!closures.is_empty(), "no closure twins");
        assert!(
            closures.iter().all(|name| name.contains("bumpAll.λ")),
            "{closures:?}"
        );
    });
}

/// A table of direct entries lists the twin of a lambda whose closure is a
/// value (here in a list, applied by `runAll`), and none of a lambda that
/// is only ever a continuation (`bumpTwice`'s, after each `bump`): no
/// lookup can reach those, and their twins were most of a parser's code
/// (SW-7272).
#[test]
fn a_table_lists_no_twin_of_a_continuation() {
    let source = with_check(
        r#"
def bumpTwice (x: Nat): {Counter} () :=
  let a := Counter.bump x
  let _ := Counter.bump (a + 1)
  ()

def runAll (fs: List (Nat → {Counter} ())) (x: Nat): {Counter} () := match fs with
  | [] => ()
  | [f, ..rest] =>
    f x
    runAll rest x

def bumpAll(): {Counter} Nat :=
  runAll [x => bumpTwice (x + 1)] 5
  7

def check(): {IO} () := IO.print "${runCounter bumpAll}"
"#,
    );
    agrees(&source, "14\n10 0\n13\n", true);
    with_stack(STACK, move || {
        use stitchwort_rt::ir::{Expr, GlobalKind};
        let mut session = session(&source);
        let (program, _) = lowered(&mut session, true, true);
        let listed: Vec<String> = (program.globals.iter())
            .filter(|g| g.name.contains("%directEntries"))
            .flat_map(|g| match &g.kind {
                GlobalKind::Constant { body } => match &body.expr {
                    Expr::Ctor(_, _, fields) => fields.clone(),
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            })
            .filter_map(|f| match f {
                Expr::Global(id) => Some(program.globals[id.0 as usize].name.to_string()),
                _ => None,
            })
            .filter(|name| name.contains("[closure]"))
            .collect();
        assert_eq!(listed.len(), 1, "one lambda is a value: {listed:?}");
    });
}

/// A parser looks up direct entries in many places, each with the same
/// index (a text of four digits per lambda of the program): the image
/// holds it once, and its code with no room to spare (SW-7298).
#[test]
fn a_parsers_image_holds_each_text_once() {
    let source = r#"
import Std (Char, IO, List, Nat, Parse, Result, Text)

def item(): {Parse Char} Nat :=
  let n := Parse.nat()
  let _ := Parse.optional (() => Parse.char ',')
  n

def items(): {Parse Char} List Nat := Parse.many item

def main(): {IO} () := match Parse.whole "1,22,333".toList items with
  | Ok ns => IO.print "${ns.length}"
  | Err _ => IO.print "failed"
"#;
    with_stack(STACK, move || {
        use stitchwort_rt::value::Value;
        let mut session = session(source);
        let (program, limits) = lowered(&mut session, true, true);
        let image = stitchwort_rt::code::compile(&program);
        let mut texts: Vec<String> = (image.pool.iter())
            .filter_map(|v| match v {
                Value::Text(t) => Some(t.to_string()),
                _ => None,
            })
            .collect();
        assert!(
            texts
                .iter()
                .any(|t| t.len() > 8 && t.as_bytes()[..8].iter().all(u8::is_ascii_hexdigit)),
            "a lookup's index is in the pool"
        );
        let all = texts.len();
        texts.sort();
        texts.dedup();
        assert_eq!(texts.len(), all, "a text is in the pool more than once");
        for code in &image.codes {
            assert_eq!(code.instrs.len(), code.instrs.capacity());
            assert_eq!(code.ops.len(), code.ops.capacity());
        }
        assert_eq!(machine(&program, limits), "3\n");
    });
}

/// A closure with a capture from outside reaches its entry as a partial
/// application of the twin and the capture.
#[test]
fn a_closure_with_captures_reaches_its_entry() {
    let source = with_check(
        r#"
def shifted (y: Nat): {Counter} Nat :=
  each [1, 2, 3] (x =>
    let _ := Counter.bump (x + y)
    ())
  y

def check(): {IO} () := IO.print "${runCounter (() => shifted 10)}"
"#,
    );
    agrees(&source, "46\n10 0\n13\n", true);
}

/// A state handler for `Counter` over a program whose row also has `Stop`
/// (the row's second ability), which an outer handler catches with an
/// Abort clause: `Stop`'s operation is forwarded past the state handler.
#[test]
fn a_handler_for_two_abilities_with_an_abort_in_the_second_agrees() {
    let source = r#"
import Std (Empty, IO, List, Nat)

ability Counter where
  bump: Nat → {Counter} Nat

ability Stop where
  stop: () → {Stop} Empty

def walk (xs: List Nat): {Counter, Stop} Nat := match xs with
  | [] => 0
  | [x, ..rest] =>
    let seen := Counter.bump x
    if seen > 10 then Empty.absurd Stop.stop() else walk rest

def counting (program: () → {Counter, Stop} Nat): {Stop} Nat :=
  let go: Nat → {Stop} Nat :=
    handle program() with
      | return value => state => value + state
      | Counter.bump by, k => state => k state (state + by)
  go 0

def stopping (program: () → {Stop} Nat): Nat :=
  handle program() with
    | return value => value
    | Stop.stop u, k => 999

def runBoth (xs: List Nat): Nat := stopping (() => counting (() => walk xs))

def main(): {IO} () :=
  IO.print "${runBoth [1, 2, 3]} ${runBoth [5, 6, 7]}"
"#;
    agrees(source, "6 999\n", None);
}

const ASK: &str = r#"
import Std (IO, Nat)

ability Ask where
  ask: Nat → {Ask} Nat

def asks (n: Nat): {Ask} Nat := Ask.ask n + Ask.ask (n + 1)
"#;

/// A clause that resumes twice isn't in scope: the handler keeps today's
/// path whole, and the continuation runs twice as before.
#[test]
fn a_clause_that_resumes_twice_keeps_todays_path() {
    let source = format!(
        "{ASK}\n{}",
        r#"
def runAsk (program: () → {Ask} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => k n (state + 1) + k n (state + 2)
  go 0

def main(): {IO} () := IO.print "${runAsk (() => asks 1)}"
"#
    );
    agrees(&source, "24\n", false);
}

/// A clause that resumes inside a lambda isn't in scope either: a closure
/// capturing `k` is neither a jump nor a `let` or `match`.
#[test]
fn a_clause_that_resumes_inside_a_lambda_keeps_todays_path() {
    let source = format!(
        "{ASK}\n{}",
        r#"
def runAsk (program: () → {Ask} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state =>
        let later := () => k n (state + 1)
        later()
  go 0

def main(): {IO} () := IO.print "${runAsk (() => asks 1)}"
"#
    );
    agrees(&source, "5\n", false);
}

/// The optimiser's second run, over the twins (stage 5, step 1;
/// `STITCHWORT_DIRECT_OPT=0` turns it off): `many`'s twin, a loop that
/// applies a closure and threads the state, comes out smaller, and the
/// program prints the same with the run on and off, on the machine and
/// natively.
#[test]
fn twins_the_optimiser_simplifies_agree_with_the_run_off() {
    use stitchwort_rt::direct::handlers::with_optimise;
    let source = r#"
import Std (Empty, IO, List, Nat)

ability Counter where
  bump: Nat → {Counter} Nat
  quit: () → {Counter} Empty

def many (step: () → {Counter} Nat) (n: Nat) (total: Nat): {Counter} Nat := match n with
  | Zero => total
  | Succ k =>
    let got := step()
    many step k (total + got)

def twice (first: () → {Counter} Nat) (second: () → {Counter} Nat): {Counter} Nat :=
  let a := first()
  let b := second()
  a + b

def runCounter (program: () → {Counter} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Counter.bump by, k => state => k state (state + by)
      | Counter.quit u, k => state => 0
  go 0

def main(): {IO} () :=
  let xs := [1, 2, 3]
  IO.print "${xs.map (x => runCounter (() => many (() => twice (() => Counter.bump x) (() => Counter.bump 1)) 4 0))}"
"#
    .to_string();
    let expected = "[36, 56, 76]\n";
    with_stack(STACK, move || {
        let mut session = session(&source);
        assert_eq!(reference(&mut session), expected, "reference");
        let twin_code = |program: &Program| program.display_named("*[handled]*").len();
        let mut sizes = Vec::new();
        for on in [false, true] {
            let (program, limits) = with_optimise(on, || lowered(&mut session, true, true));
            assert!(twins(&program) > 0, "twins made, optimised: {on}");
            assert_eq!(
                machine(&program, limits),
                expected,
                "machine, optimised: {on}"
            );
            assert_eq!(
                native(&program, limits),
                expected,
                "native, optimised: {on}"
            );
            sizes.push(twin_code(&program));
        }
        assert!(
            sizes[1] < sizes[0],
            "the twins' code, off and on: {sizes:?}"
        );
    });
}

/// Literal lists of alternatives unrolled (stage 5, step 2;
/// `STITCHWORT_UNROLL=0` turns it off): a recursive function over a
/// literal list is copied for the list, each copy taking one element, in
/// plain code (`firstSome`) and in handler twins (`oneOf`, `pick`). The
/// program prints the same with the rule on and off, on the machine and
/// natively: alternatives that fail, an empty list, a list built at run
/// time (not unrolled), alternatives that abort, and a list longer than
/// the rule takes. And a recursion over a long list through a literal
/// (`flatMap pair`, `pair x = [x, x]`) still runs in constant stack.
#[test]
fn literal_lists_of_alternatives_unroll_and_agree() {
    use stitchwort_rt::opt::with_unroll;
    let source = r#"
import Std (Char, Empty, IO, List, Nat, NonEmptyList, Option, Parse, Result, Text)

ability Stop where
  stop: () → {Stop} Empty

def firstSome (tries: List (Nat → Option Nat)) (n: Nat): Option Nat := match tries with
  | [] => None
  | [t, ..rest] => match t n with
    | Some v => Some v
    | None => firstSome rest n

def attempt (tries: List (Nat → {Stop} Nat)) (n: Nat): {Stop} Nat := match tries with
  | [] => Empty.absurd Stop.stop()
  | [t, ..rest] => if n > 100 then t n else attempt rest (n + t n)

def guarded (program: () → {Stop} Nat): Option Nat :=
  handle program() with
    | return v => Some v
    | Stop.stop u, k => None

def word(): {Parse Char} Nat := Parse.pick [("mul(", 1), ("do()", 2), ("don't()", 3)]

def atom(): {Parse Char} Nat :=
  Parse.oneOf [() => Parse.fail "never", word, Parse.nat, () => Parse.between "(" ")" Parse.nat]

def built (n: Nat): List (() → {Parse Char} Nat) := List.replicate n (() => Parse.nat())

def letters(): {Parse Char} Nat :=
  Parse.oneOf [() => Parse.char 'a' |> (c => 1), () => Parse.char 'b' |> (c => 2), () => Parse.char 'c' |> (c => 3),
    () => Parse.char 'd' |> (c => 4), () => Parse.char 'e' |> (c => 5), () => Parse.char 'f' |> (c => 6),
    () => Parse.char 'g' |> (c => 7), () => Parse.char 'h' |> (c => 8), () => Parse.char 'i' |> (c => 9),
    () => Parse.char 'j' |> (c => 10)]

def show (r: Result Nat Parse.Failure): Text := match r with
  | Ok n => "${n}"
  | Err _ => "failed"

def pair (x: Nat): List Nat := [x, x]

def main(): {IO} () :=
  let k := 3
  IO.print "${firstSome [m => if m > 5 then Some (m + k) else None, m => Some (m * 2)] 4}"
  IO.print "${firstSome [m => None, m => None] 4}"
  IO.print "${firstSome [] 4}"
  IO.print "${guarded (() => attempt [m => m + 1, m => m * k, m => Empty.absurd Stop.stop()] 7)}"
  IO.print "${guarded (() => attempt [m => m + 1, m => m * k, m => m + 50, m => m * 2] 7)}"
  IO.print "${guarded (() => attempt [] 7)}"
  IO.print "${["do()", "don't()", "42", "(7)", "x", "(8"].map (line => show (Parse.whole line.toList atom))}"
  IO.print (show (Parse.whole "12".toList (() => Parse.oneOf (NonEmptyList.cons (() => Parse.fail "no") (built 3)))))
  IO.print "${["a", "f", "j", "z"].map (line => show (Parse.whole line.toList letters))}"
  IO.print "${(List.range 0 40000 |>.flatMap pair).length}"
"#
    .to_string();
    let expected = "Some 8\nNone\nNone\nNone\nSome 340\nNone\n\
        [\"2\", \"3\", \"42\", \"7\", \"failed\", \"failed\"]\n12\n\
        [\"1\", \"6\", \"10\", \"failed\"]\n80000\n";
    with_stack(STACK, move || {
        let mut session = session(&source);
        assert_eq!(reference(&mut session), expected, "reference");
        let mut copies = Vec::new();
        for on in [false, true] {
            for (direct, handlers) in [(true, true), (false, false)] {
                let (program, limits) =
                    with_unroll(on, || lowered_with(&mut session, direct, handlers, true));
                // Few frames: `flatMap` over 40,000 elements runs only
                // in constant stack, as `trmc` makes it, which a copy of
                // `append` unrolled over `pair`'s `[x, x]` would undo.
                let limits = Limits {
                    frames: 10_000,
                    native_frames: 10_000,
                    ..limits
                };
                let what = format!("unrolled: {on}, handler removal: {handlers}");
                assert_eq!(machine(&program, limits), expected, "machine, {what}");
                assert_eq!(native(&program, limits), expected, "native, {what}");
                if handlers {
                    // Copies of `firstSome` (plain code) and of the
                    // twins of `oneOfFrom` and `List.find`.
                    let of = |name: &str| {
                        (program.globals.iter())
                            .filter(|g| {
                                g.name.contains(name)
                                    && g.name.contains('[')
                                    && !g.name.ends_with("[reuse]")
                            })
                            .count()
                    };
                    copies.push([
                        of("firstSome"),
                        of("Std.Parse.oneOfFrom"),
                        of("Std.List.find"),
                    ]);
                }
            }
        }
        // `oneOfFrom` is copied without unrolling too, for alternatives
        // whose literals and comparisons are known (`"("`, `pick`'s words:
        // SW-7388), so unrolling need not add to its copies.
        let [off, on] = [copies[0], copies[1]];
        assert!(
            on[0] > off[0] && on[1] >= off[1] && on[2] > off[2],
            "copies of firstSome, oneOfFrom and List.find, off and on: {off:?}, {on:?}"
        );
    });
}

/// A character list literal is a known constructor, and a recursive
/// function over a short one is unrolled (`STITCHWORT_UNROLL_CHARS=0`
/// turns it off): `lengthOnto` of `"mul("` is 4 and `stripPrefixBy` with
/// it compares in straight-line code. The program prints the same with the
/// rule on and off, on the machine and natively: an empty literal, a
/// non-ASCII one, one of seven characters (the most the rule takes), one
/// of eight (left a loop), a literal reversed and turned back into text,
/// and a parser matching literal words.
#[test]
fn character_literals_unroll_and_agree() {
    use stitchwort_rt::opt::with_unroll_chars;
    let source = r#"
import Std (Char, IO, List, Nat, Option, Parse, Result, Text)

def strip (input: List Char) (prefix: List Char): Text := match input.stripPrefixBy prefix Text.sameChar with
  | Some rest => "${rest.length}"
  | None => "no"

@[allow "fold"]
def count (c: Char) (xs: List Char): Nat := match xs with
  | [] => 0
  | [x, ..rest] => (if Text.sameChar x c then 1 else 0) + count c rest

def word(): {Parse Char} Nat := Parse.pick [("mul(", 1), ("do()", 2), ("don't()", 3)]

def show (r: Result Nat Parse.Failure): Text := match r with
  | Ok n => "${n}"
  | Err _ => "failed"

def main(): {IO} () :=
  let line := match IO.readLine() with
    | Some l => l
    | None => "mul(2,3)é→ß!"
  let input := line.toList
  IO.print "${"".toList.length} ${"é→ß".toList.length} ${"don't()".toList.length} ${"abcdefgh".toList.length}"
  IO.print "${strip input "mul(".toList} ${strip input "".toList} ${strip input "mux(".toList} ${strip input "mul(2,3)".toList}"
  IO.print "${strip "é→ß!".toList "é→ß".toList} ${strip "é→".toList "é→ß".toList} ${strip "don't()x".toList "don't()".toList}"
  IO.print "${count 'a' "banana".toList} ${count 'ß' "é→ß".toList} ${count 'a' "".toList}"
  IO.print (Text.fromList "é→ß".toList.reverse)
  IO.print "${["do()", "don't()", "mul(", "mux(", ""].map (w => show (Parse.whole w.toList word))}"
"#
    .to_string();
    let expected = "0 3 7 8\n8 12 no 4\n1 no 1\n3 1 0\nß→é\n\
        [\"2\", \"3\", \"1\", \"failed\", \"failed\"]\n";
    with_stack(STACK, move || {
        let mut session = session(&source);
        assert_eq!(reference(&mut session), expected, "reference");
        let mut calls = Vec::new();
        for on in [false, true] {
            for (direct, handlers) in [(true, true), (false, false)] {
                let (program, limits) =
                    with_unroll_chars(on, || lowered_with(&mut session, direct, handlers, true));
                let what = format!("characters unrolled: {on}, handler removal: {handlers}");
                assert_eq!(machine(&program, limits), expected, "machine, {what}");
                assert_eq!(native(&program, limits), expected, "native, {what}");
                if handlers {
                    let text = program.display_named("*").to_string();
                    calls.push(text.matches("Std.List.lengthOnto(chars").count());
                }
            }
        }
        assert!(
            calls[0] > 0 && calls[1] == 0,
            "calls of lengthOnto on a literal, off and on: {calls:?}"
        );
    });
}

/// List builders over a literal that start the literal again (rt's
/// `machine::list_builders_restarting_on_a_literal_dont_grow_the_stack`,
/// smaller) print the same on the machine and natively, with character
/// literals unrolled and not, in few frames: their recursion stays the
/// function's own, a loop, and isn't unrolled into copies calling one
/// another (SW-7392 review).
#[test]
fn builders_restarting_on_a_literal_agree_in_few_frames() {
    use stitchwort_rt::opt::with_unroll_chars;
    let source = r#"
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
  let n := (List.range 0 50000).length
  IO.print (Text.join [
    Nat.toText (b1 n "xyz".toList 0).sum,
    Nat.toText (b2 n "xyz".toList 0).sum,
    Nat.toText (b3 n "xyz".toList 0).sum,
    Nat.toText (b4 n ['x', 'y', 'z'] 0).sum,
    Nat.toText (b3 n ['x', 'y', 'z'] 0).length
  ] ' ')
"#
    .to_string();
    with_stack(STACK, move || {
        let mut session = session(&source);
        let mut outputs = Vec::new();
        for on in [false, true] {
            let (program, limits) =
                with_unroll_chars(on, || lowered_with(&mut session, false, false, true));
            let limits = Limits {
                frames: 10_000,
                native_frames: 10_000,
                ..limits
            };
            let what = format!("characters unrolled: {on}");
            let out = machine(&program, limits);
            assert_eq!(native(&program, limits), out, "native, {what}");
            outputs.push(out);
        }
        assert_eq!(outputs[0], outputs[1]);
        assert!(outputs[0].ends_with(" 100003\n"), "{}", outputs[0]);
    });
}

/// List builders that start each other again on a literal, or themselves
/// through a helper (rt's
/// `machine::list_builders_restarting_each_other_dont_grow_the_stack`,
/// smaller), print the same on the machine and natively, with character
/// literals unrolled and not, in few frames: `trmc` loops them together
/// (SW-7400).
#[test]
fn builders_restarting_each_other_agree_in_few_frames() {
    use stitchwort_rt::opt::with_unroll_chars;
    let source = r#"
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
  let n := (List.range 0 50000).length
  IO.print (Text.join [
    Nat.toText (evens n "xyz".toList 0).sum,
    Nat.toText (fEvens (n / 3) "xyz".toList 0).sum,
    Nat.toText (build n "xyz".toList 0).sum,
    Nat.toText (evens n "xyz".toList 0).length
  ] ' ')
"#
    .to_string();
    with_stack(STACK, move || {
        let mut session = session(&source);
        let mut outputs = Vec::new();
        for on in [false, true] {
            let (program, limits) =
                with_unroll_chars(on, || lowered_with(&mut session, false, false, true));
            let limits = Limits {
                frames: 10_000,
                native_frames: 10_000,
                ..limits
            };
            let what = format!("characters unrolled: {on}");
            let out = machine(&program, limits);
            assert_eq!(native(&program, limits), out, "native, {what}");
            outputs.push(out);
        }
        assert_eq!(outputs[0], outputs[1]);
        assert!(outputs[0].ends_with(" 100003\n"), "{}", outputs[0]);
    });
}

/// Twins past the allowance are not made: the calls that would have gone to
/// them are residual folds, which run as today, and `--profile` reports the
/// refusals (SW-7369). An allowance of nothing makes no twin at all; a small
/// one makes some and refuses the rest.
#[test]
fn twins_past_the_allowance_are_residual_folds_and_agree() {
    use stitchwort_rt::direct::handlers::{stats, with_allowance};
    let source = r#"
import Std (Char, IO, List, Nat, Parse, Result, Text)

def item(): {Parse Char} Nat :=
  let n := Parse.nat()
  let _ := Parse.optional (() => Parse.char ',')
  n

def items(): {Parse Char} List Nat := Parse.many item

def show (r: Result (List Nat) Parse.Failure): Text := match r with
  | Ok ns => "${ns.length}"
  | Err _ => "failed"

def main(): {IO} () :=
  IO.print (show (Parse.whole "1,22,333".toList items))
  IO.print (show (Parse.whole "1,x".toList items))
"#
    .to_string();
    with_stack(STACK, move || {
        let mut session = session(&source);
        let mut run = |allowance: usize| {
            let (program, limits) = with_allowance(allowance, || lowered(&mut session, true, true));
            assert_eq!(
                machine(&program, limits),
                "3\nfailed\n",
                "machine, {allowance}"
            );
            assert_eq!(
                native(&program, limits),
                "3\nfailed\n",
                "native, {allowance}"
            );
            stats(&program)
        };
        let all = run(usize::MAX / 2);
        // The allowance counts the originals' nodes, a third of the twins':
        // the first twin or two are made, then it is spent.
        let some = run(40);
        let none = run(0);
        assert_eq!(all.refused, 0, "{all:?}");
        assert!(all.twins > 0 && all.size > 0, "{all:?}");
        assert!(some.refused > 0 && some.twins > 0, "{some:?}");
        assert!(some.twins < all.twins, "{some:?} {all:?}");
        assert_eq!(none.twins, 0, "{none:?}");
        assert!(none.refused > 0, "{none:?}");
    });
}

/// Where the allowance is spent, continuations refused a twin are inlined, but
/// not without end (SW-9255). `drain 8` is inlined eight turns deep, and the
/// two branches of each turn go on with the same continuation, so inlining it
/// in each would make the site 2^8 turns long. A handler around such code of a
/// thousand turns never finished compiling.
#[test]
fn continuations_refused_a_twin_do_not_double_the_code() {
    use stitchwort_rt::direct::handlers::with_allowance;
    use stitchwort_rt::ir::{Expr, GlobalKind};
    let source = r#"
import Std (IO, Nat, Option, State)

def drain (limit: Nat): (fuel: Nat) → {State Nat} Nat
  | Zero => 0
  | Succ fuel =>
    let now := State.get ()
    if limit ≤ now then limit
    else
      match (if now == 7 then None else Some now) with
        | Some n =>
          State.put (n + 1)
          drain limit fuel
        | None =>
          State.put 9
          drain limit fuel

def main(): {IO} () :=
  let (after, n) := State.run 1 (() => drain 1000 8)
  IO.print "${after} ${n}"
"#
    .to_string();
    with_stack(STACK, move || {
        let mut session = session(&source);
        let mut site = |allowance: usize| {
            let (program, limits) = with_allowance(allowance, || lowered(&mut session, true, true));
            assert_eq!(machine(&program, limits), "10 0\n", "machine, {allowance}");
            assert_eq!(native(&program, limits), "10 0\n", "native, {allowance}");
            let written = |e: &Expr| format!("{e:?}").len();
            let bodies = program.globals.iter().filter_map(|g| match &g.kind {
                GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => {
                    Some(written(&body.expr))
                }
                GlobalKind::Native(_) => None,
            });
            bodies.sum::<usize>() + written(&program.entry.expr)
        };
        let twins = site(usize::MAX / 2);
        let refused = site(0);
        assert!(refused < 2 * twins, "{refused} against {twins}");
    });
}

/// Every operation of std's `State` in one loop, under `State.run`: a
/// handler written for any row, used where nothing else is performed.
#[test]
fn a_loop_under_std_state_run_is_translated_and_agrees() {
    let source = r#"
import Std (IO, List, Nat, State)

def loop: Nat → {State Nat} Nat
  | Zero => State.get ()
  | Succ rest =>
    State.modify (n => n * 2)
    let seen := State.get ()
    State.put (seen + rest)
    let before := State.update (n => (n, n % 1000 + 1))
    loop rest + before

def nothing (n: Nat): {State Nat} Nat := n + 1

def main(): {IO} () :=
  let (final, result) := State.run 3 (() => loop 5)
  let (same, five) := State.run 7 (() => nothing 4)
  IO.print "${final} ${result} ${same} ${five}"
"#;
    agrees(source, "225 649 7 5\n", true);
}

/// A handler for any row whose `halt` never resumes, reached and not, and
/// whose clauses use the state twice.
#[test]
fn a_row_generic_handler_that_never_resumes_agrees() {
    let source = r#"
import Std (Empty, IO, List, Nat)

ability Budget where
  spend: Nat → {Budget} Nat
  halt: () → {Budget} Empty

def runBudget (init: Nat) (program: () → {Budget | e} Nat): {e} List Nat :=
  let go: Nat → {e} List Nat :=
    handle program() with
      | return value => left => [value, left, left]
      | Budget.spend n, k => left => k (left + left) (left - n)
      | Budget.halt u, k => left => [left, left]
  go init

def shop (items: List Nat) (total: Nat): {Budget} Nat := match items with
  | [] => total
  | [item, ..rest] =>
    let had := Budget.spend item
    if had < 10 then Empty.absurd Budget.halt() else shop rest (total + had)

def main(): {IO} () :=
  IO.print "${runBudget 20 (() => shop [1, 2, 3] 0)} ${runBudget 9 (() => shop [2, 3, 4] 1)}"
"#;
    agrees(source, "[112, 14, 14] [0, 0]\n", true);
}

/// Handle sites of different state types in one body, one inside the
/// other's computation, and a handler inside a computation it handles.
#[test]
fn state_runs_of_different_types_and_nested_agree() {
    let source = r#"
import Std (IO, List, Nat, State, Text)

def count: List Nat → {State Nat} ()
  | [] => ()
  | [x, ..rest] =>
    State.modify (n => n + x)
    count rest

def spell: List Nat → {State Text} ()
  | [] => ()
  | [x, ..rest] =>
    State.modify (t => "${t}${x}")
    spell rest

def both (xs: List Nat): Text := "${State.exec 0 (() => count xs)}${State.exec "=" (() => spell xs)}"

def outer: List Nat → {State Nat} Nat
  | [] => State.get ()
  | [x, ..rest] =>
    let seen := State.get ()
    let inner := State.exec seen (() => count [x, x])
    State.put (inner + State.eval 1 (() => outer rest))
    outer rest

def main(): {IO} () := IO.print "${both [1, 2, 3]} ${State.run 10 (() => outer [1, 2, 3])}"
"#;
    agrees(source, "6=123 (51, 51)\n", true);
}

/// Computations reached only as function values under `State.run`: from a
/// list, partly applied, and performing nothing. With direct entries off
/// each would run by a residual fold, so the loop over them has no twin.
#[test]
fn stored_computations_under_state_run_agree() {
    let source = r#"
import Std (IO, List, Nat, State)

def add (x y: Nat): {State Nat} () := State.modify (n => n * 10 + x + y)

def each (fs: List (Nat → {State Nat} ())) (x: Nat): {State Nat} () := match fs with
  | [] => ()
  | [f, ..rest] =>
    f x
    each rest x
    f x

def runs (fs: List (Nat → {State Nat} ())): Nat := State.exec 0 (() => each fs 1)

def main(): {IO} () :=
  let fs := [add 2, x => State.put (State.get () + x), x => ()]
  IO.print "${runs fs} ${runs (fs ++ fs)}"
"#;
    agrees(source, "53 4543\n", None);
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(source), true, true);
        assert!(twins(&program) > 0);
    });
}

/// A handler for any row with a clause that resumes twice stays with the
/// runtime.
#[test]
fn a_row_generic_handler_that_resumes_twice_keeps_todays_path() {
    let source = format!(
        "{ASK}\n{}",
        r#"
def runAsk (program: () → {Ask | e} Nat): {e} Nat :=
  let go: Nat → {e} Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => if n == 1 then k n (state + 1) + k n (state + 2) else k n state
  go 0

def main(): {IO} () := IO.print "${runAsk (() => asks 1)}"
"#
    );
    agrees(&source, "9\n", false);
}

/// States that are a function and an array written in place.
#[test]
fn function_and_array_states_agree() {
    let source = r#"
import Std (Array, IO, List, Nat, State)

def compose: Nat → {State (Nat → Nat)} ()
  | Zero => ()
  | Succ rest =>
    let f := State.get ()
    State.put (n => f (f n + rest))
    compose rest

def tally: List Nat → {State (Array Nat)} ()
  | [] => ()
  | [x, ..rest] =>
    let before := State.get ()
    State.modify (a => a.set x (a.getOr x 0 + 1))
    let after := State.get ()
    State.put (after.set 0 (after.getOr 0 0 + before.getOr x 0))
    tally rest

def main(): {IO} () :=
  let start: Nat → Nat := n => n + 1
  let f := State.exec start (() => compose 4)
  let a := State.exec (Array.replicate 4 0) (() => tally [1, 2, 1, 3, 1])
  IO.print "${f 0} ${a.toList}"
"#;
    agrees(source, "50 [3, 3, 1, 1]\n", true);
}

/// A handler run inside a computation another one handles is translated
/// there too: the only runtime folds left are the direct entries'
/// fallbacks, of which this program has none.
#[test]
fn a_handle_site_inside_a_twin_is_translated() {
    let source = r#"
import Std (IO, Nat, State)

ability Source where
  next: () → {Source} Nat

def total: Nat → {Source} Nat
  | Zero => 0
  | Succ rest => Source.next () + total rest

def runSource (init: Nat) (program: () → {Source} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value
      | Source.next u, k => state => k state (state + 1)
  go init

def outer: Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    let seen := State.get ()
    State.put (seen + runSource seen (() => total 3))
    outer rest

def main(): {IO} () := IO.print "${State.exec 1 (() => outer 3)}"
"#;
    agrees(source, "127\n", true);
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(source), true, true);
        assert_eq!(stitchwort_rt::direct::handlers::stats(&program).folds, 0);
    });
}

/// What `STITCHWORT_DIRECT_RESIDUALS` says of the handlers the pass leaves.
#[test]
fn handlers_left_to_the_runtime_are_named_with_the_reason() {
    let source = format!(
        "{ASK}\n{}",
        r#"
def twice (program: () → {Ask} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => if n == 1 then k n state + k n (state + 2) else k n state
  go 0

def adding (by: Nat) (program: () → {Ask} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => k n (state + by)
  go 0

def plain (program: () → {Ask} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => k n (state + 1)
  go 0

def always (program: () → {Ask} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => k n state + k n (state + 2)
  go 0

def stateless (program: () → {Ask} Nat): Nat :=
  handle program() with
    | return value => value
    | Ask.ask n, k => k (n + 1)

def failing (program: () → {Ask, Fail} Nat): {Fail} Nat :=
  let go: Nat → {Fail} Nat :=
    handle program() with
      | return value => state => value + state
      | Ask.ask n, k => state => k n (state + 1)
  go 0

def main(): {IO, Fail} () :=
  let by := IO.args().length
  IO.print "${twice (() => asks 1)} ${adding by (() => asks 1)} ${plain (() => asks 1)}"
  IO.print "${always (() => asks 1)} ${stateless (() => asks 1)} ${failing (() => asks 1)}"
"#
    )
    .replace("import Std (IO,", "import Std (Fail, IO,");
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), false, false);
        let plus = (program.types.iter())
            .position(|t| &*t.name == "Effect.Plus")
            .expect("Plus");
        let plus = stitchwort_rt::ir::TypeId(plus as u32);
        let mut why: Vec<&str> = stitchwort_rt::direct::handlers::declined(&program, plus)
            .iter()
            .map(|handler| handler.why)
            .collect();
        why.sort();
        why.dedup();
        assert_eq!(
            why,
            [
                "a clause doesn't resume last on every path, or never",
                "a clause uses a variable from outside the handler",
                "it has no state",
                "its row may hold an operation that can be resumed",
                "no clause of it resumes last",
            ]
        );
    });
}

/// An operation's argument with a `let` of its own (`%`'s), which has the
/// slot the operation itself is bound to: read in place, the argument gets
/// slots of its own, or the validator finds one bound twice.
#[test]
fn an_operation_whose_argument_binds_its_slot_agrees() {
    let source = r#"
import Std (Array, IO, List, Nat, State)

def step (x: Nat): Nat :=
  State.eval (Array.replicate 4 1) (() =>
    let cells := State.get ()
    State.put (cells.set (x % 1009 % 4) 1)
    x)

def main(): {IO} () := IO.print "${step (IO.args().length + 2)}"
"#;
    agrees(source, "2\n", None);
}

/// A handler written directly inside another's computation, inlined there
/// with it, is translated too: no state fold is left where they were.
#[test]
fn a_handle_site_written_inside_another_is_translated() {
    use stitchwort_rt::ir::GlobalKind;
    let source = r#"
import Std (IO, Nat, State)

ability Source where
  next: () → {Source} Nat

def total: Nat → Nat → {Source} Nat
  | Zero, sum => sum
  | Succ rest, sum => total rest (sum + Source.next ())

def runSource (init: Nat) (program: () → {Source} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value
      | Source.next u, k => state => k state (state + 1)
  go init

def go: Nat → Nat → Nat
  | Zero, n => n
  | Succ more, n =>
    go more (State.exec 1 (() =>
      let seen := State.get ()
      State.put (seen + runSource seen (() => total n 0))))

def main(): {IO} () := IO.print "${go 2 3}"
"#;
    agrees(source, "29\n", true);
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(source), true, true);
        let folds = (program.globals.iter())
            .filter(|g| g.name.starts_with("Main.go"))
            .filter_map(|g| match &g.kind {
                GlobalKind::Function { body, .. } => Some(format!("{:?}", body.expr)),
                _ => None,
            })
            .map(|body| body.matches("FoldState").count())
            .sum::<usize>();
        assert_eq!(folds, 0);
    });
}

/// A loop that would start a runtime fold on each round, answering nothing
/// itself, isn't translated, nor is the loop around it; one that answers as
/// many operations as it starts folds is.
/// The handler inside resumes, so it is such a fold (one that only catches
/// is read in place: SW-7581).
#[test]
fn a_loop_of_residual_folds_is_left_to_one_fold() {
    let source = r#"
import Std (IO, Nat, State)

ability Ask where
  ask: () → {Ask} Nat

def answered (prog: () → {Ask | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Ask.ask _, k => k 0

def one (i: Nat): {State Nat, Ask} () :=
  let a := Ask.ask ()
  if i > 0 then State.modify (n => (n * 3 + i + a) % 1009) else ()

def caught: Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    let result := answered (() => one rest)
    caught rest

def around: Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    caught 3
    around rest

def mixed: Nat → {State Nat} ()
  | Zero => ()
  | Succ rest =>
    State.modify (n => n + rest)
    let result := answered (() => one rest)
    mixed rest

def main(): {IO} () :=
  IO.print "${State.exec 1 (() => around 2)} ${State.exec 1 (() => mixed 4)}"
"#;
    agrees(source, "151 163\n", true);
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(source), true, true);
        let made = |name: &str| {
            let twin = format!("Main.{name}[handled]");
            program.globals.iter().any(|g| *g.name == *twin)
        };
        assert_eq!(
            [made("caught"), made("around"), made("mixed")],
            [false, false, true]
        );
    });
}

// ------------------------------------------ beside operations that never
// resume (SW-7580, docs/proposals/open-row-handlers.md §8)

/// A state-like and a failing ability of the program's own, with handlers
/// written for any row.
const OWN: &str = r#"
import Std (Array, Bool, Empty, Fail, IO, List, Nat, Option, Pair, Result, State, Text)

ability Counter where
  look: () → {Counter} Nat
  bump: Nat → {Counter} Nat

ability Quit where
  quit: Nat → {Quit} Empty

def Counter.over (init: Nat) (prog: () → {Counter | e} a): {e} Pair Nat a :=
  let go: Nat → {e} Pair Nat a :=
    handle prog() with
      | return x => total => (total, x)
      | Counter.look _, k => total => k total total
      | Counter.bump n, k => total => k total (total + n)
  go init

def Quit.caught (prog: () → {Quit | e} a): {e} Result a Nat :=
  handle prog() with
    | return x => Ok x
    | Quit.quit n, k => Err n

def said (r: Result Nat Text): Text := match r with
  | Ok n => "ok ${n}"
  | Err e => "err ${e}"
"#;

/// Whether function `name`, or a `match` lifted out of it, has a twin.
fn has_twin(program: &Program, name: &str) -> bool {
    use stitchwort_rt::direct::handlers::MARK;
    let name = format!(".{name}");
    (program.globals.iter()).any(|g| g.name.contains(&name) && g.name.ends_with(MARK))
}

/// Std's `State` with `Fail`, the program's own abilities, and one of each:
/// loops that finish and loops that fail, both ways round. Caught outside
/// the state, the failure is all that is left; caught inside, the state is
/// as it was when it failed.
#[test]
fn state_beside_failures_agrees() {
    let loops = [
        (
            "stdStd",
            "State Nat, Fail",
            "State.get ()",
            "State.put (n + m)",
            "Fail.ensure (n < 20) \"${n}\"",
        ),
        (
            "ownStd",
            "Counter, Fail",
            "Counter.look ()",
            "let _ := Counter.bump m",
            "Fail.ensure (n < 20) \"${n}\"",
        ),
        (
            "stdOwn",
            "State Nat, Quit",
            "State.get ()",
            "State.put (n + m)",
            "if n < 20 then () else Empty.absurd (Quit.quit n)",
        ),
        (
            "ownOwn",
            "Counter, Quit",
            "Counter.look ()",
            "let _ := Counter.bump m",
            "if n < 20 then () else Empty.absurd (Quit.quit n)",
        ),
    ];
    for (name, row, look, bump, check) in loops {
        let (run, done) = if row.starts_with("State") {
            ("State.run", "State.get ()")
        } else {
            ("Counter.over", "Counter.look ()")
        };
        let catch = if row.ends_with("Fail") {
            "Fail.toResult"
        } else {
            "ownCaught"
        };
        let source = format!(
            r#"{OWN}
def ownCaught (prog: () → {{Quit | e}} Nat): {{e}} Result Nat Text :=
  match Quit.caught prog with
    | Ok n => Ok n
    | Err n => Err "${{n}}"

def {name}: Nat → {{{row}}} Nat
  | Zero => {done}
  | Succ m =>
    let n := {look}
    {check}
    {bump}
    {name} m

def outside (n: Nat): Text :=
  said ({catch} (() =>
    let (total, last) := {run} 1 (() => {name} n)
    total * 100 + last))

def inside (n: Nat): Text :=
  let (total, last) := {run} 1 (() => {catch} (() => {name} n))
  "${{total}} ${{said last}}"

def main(): {{IO}} () :=
  IO.print "${{outside 5}}, ${{outside 9}}"
  IO.print "${{inside 5}}, ${{inside 9}}"
"#
        );
        // 0+1+2+3+4 from 1; and 1+8+7 = 16, then 22 fails.
        agrees(&source, "ok 1111, err 22\n11 ok 11, 22 err 22\n", true);
        with_stack(STACK, move || {
            let (program, _) = lowered(&mut session(&source), true, true);
            assert!(has_twin(&program, name), "{name} has no twin");
        });
    }
}

/// A failure caught inside another state's computation: what that state's
/// handler was told before stays, and what the failing one held is gone.
#[test]
fn a_failure_leaves_the_state_outside_as_it_was() {
    let source = format!(
        r#"{OWN}
def pour: Nat → {{State Nat, Fail}} Nat
  | Zero => State.get ()
  | Succ m =>
    State.modify (n => n * 2)
    Fail.ensure (State.get () < 30) "over at ${{m}}"
    pour m

def tries: List Nat → {{State (List Nat)}} ()
  | [] => ()
  | [x, ..rest] =>
    State.modify (seen => [x, ..seen])
    match Fail.toResult (() => State.run x (() => pour 3)) with
      | Ok (a, b) => State.modify (seen => [a + b, ..seen])
      | Err e => State.modify (seen => [e.length, ..seen])
    tries rest

def main(): {{IO}} () := IO.print "${{State.exec [] (() => tries [1, 4, 2, 9])}}"
"#
    );
    agrees(&source, "[9, 9, 32, 2, 9, 4, 16, 1]\n", true);
}

/// Nothing after a failure runs, in the function that fails or in those
/// waiting for it, at the bottom of a recursion that isn't a tail call
/// too; and the first failure in order is the one reported, also inside an
/// operation's argument.
#[test]
fn the_first_failure_is_the_last_thing_done() {
    let source = format!(
        r#"{OWN}
def down: Nat → {{State Nat, Fail}} Nat
  | Zero => Fail.fail "bottom"
  | Succ m =>
    State.modify (n => n + 1)
    let below := down m
    State.modify (n => n + 1000)
    below + 1

def down2 (stop: Nat): Nat → {{State Nat, Fail}} Nat
  | Zero => State.get ()
  | Succ m =>
    State.modify (n => n + 1)
    let below := down2 stop m
    State.modify (n => n + 1000)
    Fail.ensure (m != stop) "at ${{State.get ()}}"
    below + 1

def needs (a b c: Option Nat): {{State Nat, Fail}} Nat :=
  State.put (Fail.need a "first")
  State.put (Fail.need b "second" + Fail.need c "third")
  State.get ()

def shown (prog: () → {{State Nat, Fail}} Nat): Text :=
  let (left, r) := State.run 0 (() => Fail.toResult prog)
  "${{left}} ${{said r}}, ${{said (Fail.toResult (() => State.eval 0 prog))}}"

def main(): {{IO}} () :=
  IO.print (shown (() => down 4))
  IO.print (shown (() => down2 2 5))
  IO.print (shown (() => down2 7 3))
  IO.print (shown (() => needs None None None))
  IO.print (shown (() => needs (Some 1) None None))
  IO.print (shown (() => needs (Some 1) (Some 2) None))
  IO.print (shown (() => needs (Some 1) (Some 2) (Some 3)))
"#
    );
    agrees(
        &source,
        "4 err bottom, err bottom\n\
         3005 err at 3005, err at 3005\n\
         3003 ok 6, ok 6\n\
         0 err first, err first\n\
         1 err second, err second\n\
         1 err third, err third\n\
         5 ok 5, ok 5\n",
        None,
    );
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        for name in ["down", "down2"] {
            assert!(has_twin(&program, name), "{name} has no twin");
        }
    });
}

/// What catches the failure acts on it once, and performs operations of its
/// own when it does.
#[test]
fn what_catches_a_failure_acts_once() {
    let source = format!(
        r#"{OWN}
def loud (prog: () → {{Quit}} Nat): {{IO}} Nat :=
  handle prog() with
    | return x =>
      IO.print "returned ${{x}}"
      x
    | Quit.quit n, k =>
      IO.print "quit ${{n}}"
      n + 1

def climb: Nat → {{Counter, Quit}} Nat
  | Zero => Counter.look ()
  | Succ m =>
    if Counter.bump m > 6 then Empty.absurd (Quit.quit (Counter.bump 1)) else climb m

def main(): {{IO}} () :=
  let a := loud (() => (Counter.over 0 (() => climb 3)).snd)
  let b := loud (() => (Counter.over 3 (() => climb 4)).snd)
  IO.print "${{a}} ${{b}}"
"#
    );
    // From 3: 3, 6, 8 > 6, so `bump 1` answers 9 (3+3+2+1).
    agrees(&source, "returned 3\nquit 9\n3 10\n", true);
}

/// Failing functions held in a list and a record, called there by direct
/// entry or, with those off, by a residual fold: its `Raised` is passed on.
#[test]
fn stored_functions_that_fail_agree() {
    let source = format!(
        r#"{OWN}
type Step = {{ name: Text, act: Nat → {{State Nat, Fail}} Nat }}

def add (x: Nat): {{State Nat, Fail}} Nat :=
  State.modify (n => n + x)
  x

def limit (x: Nat): {{State Nat, Fail}} Nat :=
  Fail.ensure (State.get () < x) "past ${{x}}"
  State.update (n => (n, n + 1))

def steps: List Step → Nat → {{State Nat, Fail}} Nat
  | [], x => x
  | [step, ..rest], x =>
    let y := step.act x
    State.modify (n => n * 2)
    steps rest (x + y) + 1

def each: List (Nat → {{State Nat, Fail}} Nat) → {{State Nat, Fail}} Nat
  | [] => State.get ()
  | [f, ..rest] =>
    let a := f 5
    let b := each rest
    a * b

def shown (prog: () → {{State Nat, Fail}} Nat): Text :=
  let (left, r) := State.run 0 (() => Fail.toResult prog)
  "${{left}} ${{said r}}, ${{said (Fail.toResult (() => State.eval 0 prog))}}"

def main(): {{IO}} () :=
  let adds: Step := {{ name = "add", act = add }}
  let limits: Step := {{ name = "limit", act = limit }}
  IO.print (shown (() => steps [adds, limits, adds] 3))
  IO.print (shown (() => steps [adds, adds, limits, adds] 3))
  IO.print (shown (() => each [add, limit]))
  IO.print (shown (() => each [limit, add, limit, add]))
"#
    );
    // steps: 3 → 6 (x 6); `limit 6` fails at 6.
    agrees(
        &source,
        "6 err past 6, err past 6\n24 err past 12, err past 12\n5 err past 5, err past 5\n6 err past 5, err past 5\n",
        None,
    );
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        assert!(twins(&program) > 0);
    });
}

/// Beside an ability whose operations are resumed, std's or the program's
/// own, whichever way round: the runtime's folds, as before.
#[test]
fn state_beside_operations_that_resume_keeps_todays_path() {
    let source = format!(
        r#"{OWN}
ability Flip where
  flip: () → {{Flip}} Nat

def bothWays (prog: () → {{Flip | e}} List Nat): {{e}} List Nat :=
  handle prog() with
    | return xs => xs
    | Flip.flip _, k => k 1 ++ k 2

def coins: Nat → {{State Nat, Flip}} Nat
  | Zero => State.get ()
  | Succ m =>
    let side := Flip.flip ()
    State.modify (n => n * 10 + side)
    coins m

def main(): {{IO}} () :=
  IO.print "${{bothWays (() => [State.eval 0 (() => coins 2)])}}"
"#
    );
    agrees(&source, "[11, 12, 21, 22]\n", false);
}

/// Union-find's loop: the array in the state is only ever held once, so no
/// run of it copies one, though a failure may leave with it at any step.
#[test]
fn an_array_in_a_state_beside_failures_is_not_copied() {
    let source = format!(
        r#"{OWN}
def root: Nat → Nat → {{State (Array Nat), Fail}} Nat
  | Zero, _ => Fail.fail "out of fuel"
  | Succ fuel, n =>
    let up := Fail.need ((State.get ()).get n) "no ${{n}}"
    if up == n then n
    else
      let top := root fuel up
      State.modify (a => a.set n top)
      top

def link: Nat → {{State (Array Nat), Fail}} ()
  | Zero => ()
  | Succ m =>
    let a := root 99 m
    let b := root 99 (m / 2)
    State.modify (up => up.set a b)
    link m

def tops: Nat → Nat → {{State (Array Nat), Fail}} Nat
  | Zero, sum => sum
  | Succ m, sum => tops m (sum + root 99 m + 1)

def linked (n: Nat): Text :=
  said (Fail.toResult (() =>
    State.eval (Array.replicate 40 0) (() =>
      link n
      tops n 0)))

def main(): {{IO}} () := IO.print "${{linked 40}}, ${{linked 41}}"
"#
    );
    agrees(&source, "ok 40, err no 40\n", true);
    with_stack(STACK, move || {
        let (program, limits) = lowered(&mut session(&source), true, true);
        machine(&program, limits);
        assert_eq!(stitchwort_rt::array_copies().count, 0);
    });
}

/// Handlers beside failures in shapes the pass leaves alone, or only partly
/// reads: a value from outside, a clause that fails on some paths, one that
/// resumes twice, a state that may itself fail, and a failure between the
/// fold and its state, which comes after one inside the fold.
#[test]
fn other_handlers_beside_failures_agree() {
    let source = format!(
        r#"{OWN}
def by (step init: Nat) (prog: () → {{Counter, Fail}} Nat): {{Fail}} Nat :=
  let go: Nat → {{Fail}} Nat :=
    handle prog() with
      | return x => total => x * 100 + total
      | Counter.look _, k => total => k total (total + step)
      | Counter.bump n, k => total => k total (total + n)
  go init

def capped (init: Nat) (prog: () → {{Counter, Fail}} Nat): {{Fail}} Nat :=
  let go: Nat → {{Fail}} Nat :=
    handle prog() with
      | return x => total => if total == 13 then Fail.fail "unlucky" else x * 100 + total
      | Counter.look _, k => total => k total total
      | Counter.bump n, k => total =>
        if total > 20 then Fail.fail "capped at ${{total}}" else k total (total + n)
  go init

def twice (init: Nat) (prog: () → {{Counter, Fail}} Nat): {{Fail}} Nat :=
  let go: Nat → {{Fail}} Nat :=
    handle prog() with
      | return x => total => x * 100 + total
      | Counter.look _, k => total => k total total + k 1 total
      | Counter.bump n, k => total => k total (total + n)
  go init

def late (why: Bool) (prog: () → {{Counter, Fail}} Nat): {{Fail}} Nat :=
  let go: Nat → {{Fail}} Nat :=
    handle prog() with
      | return x => total => x * 100 + total
      | Counter.look _, k => total => k total total
      | Counter.bump n, k => total => k total (total + n)
  Fail.ensure why "late"
  go 1

def needy (init: Option Nat) (prog: () → {{Counter, Fail}} Nat): {{Fail}} Nat :=
  (Counter.over (Fail.need init "no state") prog).snd

def loop: Nat → {{Counter, Fail}} Nat
  | Zero => Counter.look ()
  | Succ m =>
    let n := Counter.bump m
    Fail.ensure (n < 30) "past ${{n}}"
    loop m

def stops (): {{Counter, Fail}} Nat := Fail.fail "at once"

def main(): {{IO}} () :=
  let tell := (r: () → {{Fail}} Nat) => IO.print (said (Fail.toResult r))
  tell (() => by 2 1 (() => loop 5))
  tell (() => by 2 1 (() => loop 12))
  tell (() => capped 1 (() => loop 5))
  tell (() => capped 3 (() => loop 5))
  tell (() => capped 1 (() => loop 9))
  tell (() => twice 1 (() => loop 5))
  tell (() => late True (() => loop 5))
  tell (() => late False (() => loop 5))
  tell (() => late False stops)
  tell (() => needy None stops)
  tell (() => needy (Some 4) (() => loop 3))
"#
    );
    let expected = [
        "ok 1113",
        "err past 31",
        "ok 1111",
        "err unlucky",
        "err capped at 22",
        "ok 1222",
        "ok 1111",
        "err late",
        "err at once",
        "err no state",
        "ok 7\n",
    ];
    agrees(&source, &expected.join("\n"), None);
}

/// Two handlers in one program, each running a list of functions: a table
/// of entries asks for a twin of every lambda of its arity, so for one that
/// performs the other handler's operation, whose answer has another type.
/// The optimiser panicked taking the answer apart (SW-7580), though such a
/// twin never runs: no table lists one.
#[test]
fn functions_of_another_handlers_row_have_no_entry() {
    use stitchwort_rt::ir::{Expr, GlobalKind};
    let source = r#"
import Std (IO, List, Nat, Pair, Text)

ability Log where
  say: Nat → {Log} ()

ability Screen where
  size: () → {Screen} Pair Nat Nat

def logged (prog: () → {Log} Nat): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => x * 100 + st
      | Log.say n, k => st => k () st
  go 0

def shown (prog: () → {Screen} Nat): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => x * 100 + st
      | Screen.size _, k => st => k (st, 7) (st + 1)
  go 3

def logs: List (Nat → {Log} Nat) → Nat → {Log} Nat
  | [], x => x
  | [f, ..rest], x => logs rest (f x)

def shows: List (Nat → {Screen} Nat) → Nat → {Screen} Nat
  | [], x => x
  | [f, ..rest], x => shows rest (f x)

def main(): {IO} () :=
  let n := IO.args().length + 2
  let a := logged (() => logs [x => (Log.say x; x + 1), x => (Log.say (x * n); x + n)] n)
  let b := shown (() => shows [x => (let (w, h) := Screen.size (); w * h + x), x => (let (w, h) := Screen.size (); w + h * x)] n)
  IO.print "${a} ${b}"
"#;
    agrees(source, "500 16505\n", None);
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(source), true, true);
        let tables: Vec<usize> = (program.globals.iter())
            .filter(|g| g.name.contains(".%directEntries"))
            .map(|g| match &g.kind {
                GlobalKind::Constant { body } => match &body.expr {
                    Expr::Ctor(_, _, entries) => entries.len(),
                    _ => panic!("{} isn't a table", g.name),
                },
                _ => panic!("{} isn't a constant", g.name),
            })
            .collect();
        assert_eq!(tables, [2, 2], "each its own two functions");
    });
}

/// The same with one ability at two types: the operation is the same, and
/// only its answer tells the rows apart.
#[test]
fn functions_of_one_ability_at_two_types_agree() {
    let source = r#"
import Std (IO, List, Nat, Option, Pair, Text)

ability Cell (s: Type) where
  look: () → {Cell s} s

def never (prog: () → {Cell (Option Nat)} Nat): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => x * 100 + st
      | Cell.look _, k => st => k None st
  go 3

def pairs (prog: () → {Cell (Pair Nat Nat)} Nat): Nat :=
  let go: Nat → Nat :=
    handle prog() with
      | return x => st => x * 100 + st
      | Cell.look _, k => st => k (st, 7) (st + 1)
  go 3

def eachO: List (Nat → {Cell (Option Nat)} Nat) → Nat → {Cell (Option Nat)} Nat
  | [], x => x
  | [f, ..rest], x => eachO rest (f x)

def eachP: List (Nat → {Cell (Pair Nat Nat)} Nat) → Nat → {Cell (Pair Nat Nat)} Nat
  | [], x => x
  | [f, ..rest], x => eachP rest (f x)

def main(): {IO} () :=
  let n := IO.args().length + 2
  let a := never (() => eachO [x => (match Cell.look () with | None => x + 1 | Some y => x + y), x => (match Cell.look () with | None => x * n | Some y => y)] n)
  let b := pairs (() => eachP [x => (let (w, h) := Cell.look (); w * h + x), x => (let (w, h) := Cell.look (); w + h * x)] n)
  IO.print "${a} ${b}"
"#;
    agrees(source, "603 16505\n", None);
}

/// `source`'s program with the whole pass on: what handler removal left to
/// residual folds, and whether each of `names` has a twin.
fn caught_in_place(source: &str, names: &[&str]) {
    let (source, names) = (
        source.to_string(),
        names.iter().map(|n| n.to_string()).collect::<Vec<_>>(),
    );
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        for name in names {
            assert!(has_twin(&program, &name), "{name} has no twin");
        }
    });
}

/// A catch inside a state's computation (std's `Fail.toResult`, written for
/// any row) is a match on the direct code's result (SW-7581): the state is
/// as it was at the failure, where a catch outside the state loses it. Both
/// inside a second state of the program's own, changed before the failure
/// and read after. Nothing after a failure runs, at the bottom of a
/// recursion that isn't a tail call too, and the first failure in order is
/// the one caught, also in an operation's argument. `down` runs only under
/// a catch, so its twin shows the catch was read.
#[test]
fn a_catch_inside_a_state_keeps_the_state_at_the_failure() {
    let source = format!(
        r#"{OWN}
-- 1. Kept and lost, inside an outer state changed before and read after.
def kept (u: Nat): {{Counter}} Text :=
  let _ := Counter.bump u
  let (s, r) := State.run 0 (() => Fail.toResult (() =>
    State.put 1
    let _ := Counter.bump 100
    Fail.ensure (u > 5) "x${{u}}"
    State.put 2
    7))
  "${{s}} ${{said r}} ${{Counter.look ()}}"

def lost (u: Nat): {{Counter}} Text :=
  let _ := Counter.bump u
  let r := Fail.toResult (() =>
    let (s, v) := State.run 0 (() =>
      State.put 1
      let _ := Counter.bump 100
      Fail.ensure (u > 5) "x${{u}}"
      State.put 2
      7)
    s * 10 + v)
  "${{said r}} ${{Counter.look ()}}"

-- 2. Nothing after the failure runs; a recursion that isn't a tail call.
def down: Nat → {{State Nat, Fail}} Nat
  | Zero => Fail.fail "bottom ${{State.get ()}}"
  | Succ m =>
    State.modify (n => n + 1)
    let below := down m
    State.modify (n => n + 1000)
    below + 1

def deep (n: Nat): Text :=
  let (s, r) := State.run 0 (() => Fail.toResult (() => down n))
  "${{s}} ${{said r}}"

-- 3. Which failure: one in an operation's argument.
def which (a b: Option Nat): {{State Nat, Fail}} Nat :=
  State.put (Fail.need a "first" + Fail.need b "second")
  State.get ()

def whichOf (a b: Option Nat): Text :=
  let (s, r) := State.run 9 (() => Fail.toResult (() => which a b))
  "${{s}} ${{said r}}"


def main(): {{IO}} () :=
  let (seen, a) := Counter.over 0 (() => [kept 3, kept 8, lost 3, lost 8])
  IO.print "${{a}} ${{seen}}"
  IO.print "${{deep 3}}; ${{deep 0}}"
  IO.print "${{whichOf (Some 1) (Some 2)}}; ${{whichOf None None}}; ${{whichOf (Some 1) None}}; ${{whichOf None (Some 1)}}"
"#
    );
    agrees(
        &source,
        "[\"1 err x3 103\", \"2 ok 7 211\", \"err x3 314\", \"ok 27 422\"] 422\n\
         3 err bottom 3; 0 err bottom 0\n\
         3 ok 3; 9 err first; 9 err second; 9 err first\n",
        true,
    );
    caught_in_place(&source, &["down"]);
}

/// A loop that catches on every step and goes on, with std's abilities and
/// with the program's own: the state counts every step, and the results
/// have the failures in place. Before SW-7581 such a loop started a
/// residual fold a step, so it had no twin.
#[test]
fn a_loop_that_catches_each_step_agrees() {
    let source = format!(
        r#"{OWN}
def saidN (r: Result Nat Nat): Text := match r with
  | Ok n => "ok ${{n}}"
  | Err e => "quit ${{e}}"
-- 6. A catch each step, failing on some.
def one (i: Nat): {{State Nat, Fail}} Nat :=
  State.modify (n => n + 1)
  Fail.ensure (i % 3 ≠ 0) "no ${{i}}"
  State.modify (n => n + 10)
  i * 2

def steps: Nat → {{State Nat}} (List (Result Nat Text))
  | Zero => []
  | Succ m =>
    let r := Fail.toResult (() => one m)
    [r, ..steps m]

def stepped (n: Nat): Text :=
  let (s, rs) := State.run 0 (() => steps n)
  "${{s}} ${{rs.map said}}"

-- The program's own abilities, the same shapes.
def ownOne (i: Nat): {{Counter, Quit}} Nat :=
  let _ := Counter.bump 1
  if i % 3 = 0 then Empty.absurd (Quit.quit i) else ()
  let _ := Counter.bump 10
  i * 2

def ownSteps: Nat → {{Counter}} (List (Result Nat Nat))
  | Zero => []
  | Succ m =>
    let r := Quit.caught (() => ownOne m)
    [r, ..ownSteps m]

def ownStepped (n: Nat): Text :=
  let (s, rs) := Counter.over 0 (() => ownSteps n)
  "${{s}} ${{rs.map saidN}}"


def main(): {{IO}} () :=
  IO.print (stepped 7)
  IO.print (ownStepped 7)
"#
    );
    agrees(
        &source,
        "47 [\"err no 6\", \"ok 10\", \"ok 8\", \"err no 3\", \"ok 4\", \"ok 2\", \"err no 0\"]\n\
         47 [\"quit 6\", \"ok 10\", \"ok 8\", \"quit 3\", \"ok 4\", \"ok 2\", \"quit 0\"]\n",
        true,
    );
    caught_in_place(&source, &["steps", "ownSteps"]);
}

/// Two catches, one inside the other, under one state: each takes its own
/// failure, and one meant for the outer catch passes the inner one.
#[test]
fn nested_catches_each_take_their_own() {
    let source = format!(
        r#"{OWN}
def saidN (r: Result Nat Nat): Text := match r with
  | Ok n => "ok ${{n}}"
  | Err e => "quit ${{e}}"
-- Nested catches under one state: each catches its own.
def nested (i: Nat): {{State Nat}} Text :=
  let outer := Fail.toResult (() =>
    State.modify (n => n + 1)
    let inner := Quit.caught (() =>
      State.modify (n => n + 10)
      if i = 1 then Empty.absurd (Quit.quit 5) else ()
      Fail.ensure (i ≠ 2) "outer from inside"
      State.modify (n => n + 100)
      i)
    Fail.ensure (i ≠ 3) "after ${{saidN inner}}"
    State.modify (n => n + 1000)
    saidN inner)
  match outer with
    | Ok t => "ok(${{t}}) ${{State.get ()}}"
    | Err t => "err(${{t}}) ${{State.get ()}}"

def nestedAll: Nat → {{State Nat}} (List Text)
  | Zero => []
  | Succ m => [nested m, ..nestedAll m]


def main(): {{IO}} () := IO.print "${{State.run 0 (() => nestedAll 5)}}"
"#
    );
    agrees(
        &source,
        "(3355, [\"ok(ok 4) 1111\", \"err(after ok 3) 1222\", \"err(outer from inside) 1233\", \
         \"ok(quit 5) 2244\", \"ok(ok 0) 3355\"])\n",
        true,
    );
    caught_in_place(&source, &["nestedAll"]);
    // Neither catch is left as a fold in the direct code.
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        let twins = program.display_named("*nested*[handled]*");
        assert!(
            !twins.is_empty() && !twins.contains("%EffectFoldIn("),
            "{twins}"
        );
    });
}

/// A catching handler of the program's own, written for one row, whose
/// clauses act on the state outside it: the clause for the failure and the
/// return clause each run once, from the state at that point. `climb` runs
/// only under it.
#[test]
fn a_catch_whose_clauses_use_the_state_acts_once() {
    let source = format!(
        r#"{OWN}
-- 4. A catching handler of the program's own that acts in its clauses on
-- the state outside it, and in its return clause.
def tallied (prog: () → {{Quit, Counter}} Nat): {{Counter}} Nat :=
  handle prog() with
    | return x =>
      let _ := Counter.bump 1000
      x
    | Quit.quit n, k =>
      let seen := Counter.bump (n * 100)
      seen + 1

def climb: Nat → {{Quit, Counter}} Nat
  | Zero => Counter.look ()
  | Succ m =>
    if Counter.bump m > 6 then Empty.absurd (Quit.quit (Counter.bump 1)) else climb m

def acts (n: Nat): Text :=
  let (s, r) := Counter.over 0 (() => (tallied (() => climb n), tallied (() => climb (n + 1))))
  "${{s}} ${{r}}"


def main(): {{IO}} () := IO.print "${{acts 2}}; ${{acts 4}}"
"#
    );
    agrees(&source, "101304 (1, 1005); 102011 (6, 1012)\n", true);
    caught_in_place(&source, &["climb"]);
}

/// Failing functions held in a list and a record, called under a catch
/// inside a state: by direct entry, or with entries off by a residual fold
/// under the catch, whose `Raised` names the failure for the catch.
#[test]
fn stored_functions_that_fail_under_a_catch_agree() {
    let source = format!(
        r#"{OWN}
type Step = {{ name: Text, run: Nat → {{State Nat, Fail}} Nat }}

def halve (n: Nat): {{State Nat, Fail}} Nat :=
  Fail.ensure (n % 2 = 0) "odd ${{n}}"
  State.modify (s => s + n)
  n / 2

def lower (n: Nat): {{State Nat, Fail}} Nat :=
  State.modify (s => s + 1)
  Fail.ensure (n > 0) "zero after ${{State.get ()}}"
  n - 1

def through (fs: List (Nat → {{State Nat, Fail}} Nat)) (n: Nat): {{State Nat, Fail}} Nat := match fs with
  | [] => n
  | [f, ..rest] => through rest (f n)

def stored (n: Nat): Text :=
  let step: Step := {{ name = "halve", run = halve }}
  let (s, r) := State.run 0 (() =>
    let a := Fail.toResult (() => through [halve, lower, halve, lower] n)
    let b := Fail.toResult (() => step.run (State.get () + n))
    [a, b])
  "${{s}} ${{r.map said}}"


def main(): {{IO}} () := IO.print "${{stored 8}}; ${{stored 6}}; ${{stored 3}}"
"#
    );
    agrees(
        &source,
        "9 [\"err odd 3\", \"err odd 17\"]; 26 [\"ok 0\", \"ok 8\"]; 0 [\"err odd 3\", \"err odd 3\"]\n",
        // With entries off the loop starts a fold a step, and has no twin.
        None,
    );
    caught_in_place(&source, &["through"]);
}

/// What must be left alone, or read with care. An ability with an operation
/// that never resumes and one that does: a handler that resumes the second
/// (once, or twice) isn't a catch; one that answers neither is. An answer
/// type that is a parameter, at a type with values (resumed twice) and at
/// `Empty`. And a state given late that would itself fail, against a
/// program that fails first: the tree performs whichever comes first.
#[test]
fn handlers_that_resume_inside_a_state_keep_todays_path() {
    let source = format!(
        r#"{OWN}
ability Mixed where
  halt: Nat → {{Mixed}} Empty
  ask: () → {{Mixed}} Nat

ability Ask (a: Type) where
  ask: () → {{Ask a}} a

def saidN (r: Result Nat Nat): Text := match r with
  | Ok n => "ok ${{n}}"
  | Err e => "quit ${{e}}"
-- An ability with an operation that never resumes and one that does: a
-- handler that resumes `ask`, and one that answers neither.
def mixed (i: Nat): {{State Nat, Mixed}} Nat :=
  State.modify (s => s + 1)
  let a := Mixed.ask ()
  State.modify (s => s + a)
  if i = 0 then Empty.absurd (Mixed.halt 7) else ()
  State.modify (s => s + 100)
  a + i

def resumed (prog: () → {{Mixed | e}} Nat): {{e}} Result Nat Nat :=
  handle prog() with
    | return x => Ok x
    | Mixed.halt n, k => Err n
    | Mixed.ask _, k => k 5

def refused (prog: () → {{Mixed | e}} Nat): {{e}} Result Nat Nat :=
  handle prog() with
    | return x => Ok x
    | Mixed.halt n, k => Err n
    | Mixed.ask _, k => Err 99

def twice (prog: () → {{Mixed | e}} Nat): {{e}} Result Nat Nat :=
  handle prog() with
    | return x => Ok x
    | Mixed.halt n, k => Err n
    | Mixed.ask _, k => match k 1 with
      | Ok a => match k 2 with
        | Ok b => Ok (a * 10 + b)
        | Err e => Err e
      | Err e => Err e

def mixedAll (i: Nat): Text :=
  let (s, r) := State.run 0 (() => [resumed (() => mixed i), refused (() => mixed i), twice (() => mixed i)])
  "${{s}} ${{r.map saidN}}"

-- An answer type that is a parameter, at Empty and at Nat.
def asks (i: Nat): {{State Nat, Ask Nat}} Nat :=
  State.modify (s => s + 1)
  let a: Nat := Ask.ask ()
  State.modify (s => s + a)
  a + i

def never (i: Nat): {{State Nat, Ask Empty}} Nat :=
  State.modify (s => s + 1)
  if i = 0 then Empty.absurd (Ask.ask ()) else ()
  State.modify (s => s + 10)
  i

def answered (prog: () → {{Ask Nat | e}} Nat): {{e}} Nat :=
  handle prog() with
    | return x => x
    | Ask.ask _, k => k 3 + k 4

def unanswered (prog: () → {{Ask Empty | e}} Nat): {{e}} Nat :=
  handle prog() with
    | return x => x
    | Ask.ask _, k => 77

def parametric (i: Nat): Text :=
  let (s, r) := State.run 0 (() => [answered (() => asks i), unanswered (() => never i)])
  "${{s}} ${{r}}"

-- A state given late that would itself fail, against a program that fails first.
def late (first: Bool) (start: Option Nat): Text :=
  said (Fail.toResult (() =>
    let (s, v) := State.run (Fail.need start "no state") (() =>
      if first then Fail.fail "program" else ()
      State.modify (s => s + 1)
      State.get ())
    s + v))


def main(): {{IO}} () :=
  IO.print "${{mixedAll 0}}; ${{mixedAll 2}}"
  IO.print "${{parametric 0}}; ${{parametric 2}}"
  IO.print "${{late True None}}; ${{late False None}}; ${{late True (Some 1)}}; ${{late False (Some 1)}}"
"#
    );
    agrees(
        &source,
        "9 [\"quit 7\", \"quit 99\", \"quit 7\"]; 311 [\"ok 7\", \"quit 99\", \"ok 34\"]\n\
         9 [7, 77]; 19 [11, 2]\n\
         err no state; err no state; err program; ok 4\n",
        None,
    );
    // The handlers that resume are still folds in the site's code: three
    // (`resumed`, `twice`, `answered`), where the two that never resume
    // (`refused`, `unanswered`) are gone.
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        for (name, folds) in [("mixedAll", 2), ("parametric", 1)] {
            let body = program.display_named(name);
            assert!(!body.is_empty(), "{name} isn't printed");
            assert_eq!(
                body.matches("%EffectFoldIn(").count(),
                folds,
                "{name}:\n{body}"
            );
        }
    });
}

/// A recursion that isn't a tail call, under a catch inside a state, deeper
/// than the limit: direct code stops with the depth error on the machine
/// and natively, as the same recursion without effects does.
#[test]
fn a_deep_recursion_under_a_catch_stops_at_the_depth_limit() {
    let source = format!(
        r#"{OWN}
def climb: Nat → {{State Nat, Fail}} Nat
  | Zero => State.get ()
  | Succ m =>
    State.modify (n => n + 1)
    Fail.ensure (m ≠ 7) "seven"
    1 + climb m

def main(): {{IO}} () :=
  let n := IO.args().length + 100000
  let (s, r) := State.run 0 (() => Fail.toResult (() => climb n))
  IO.print "${{s}} ${{said r}}"
"#
    );
    with_stack(STACK, move || {
        let mut session = session(&source);
        let (program, mut limits) = lowered(&mut session, true, true);
        assert!(has_twin(&program, "climb"));
        limits.frames = 10_000;
        limits.native_frames = 10_000;
        let policy = Policy { max_ticks: None };
        let mut output = Vec::new();
        let on_machine = run_main_with(&program, limits, &policy, &mut "".as_bytes(), &mut output);
        let image = stitchwort_rt::code::compile(&program);
        let islands = compile(&program, image, Options::default()).expect("compiles");
        let stack = stack_for(limits.frames as u64, islands.max_frame, &islands.widest)
            .expect("fits the cap");
        let natively = run_main_native_with(
            Box::new(islands),
            limits,
            stack.min(STACK),
            &policy,
            &mut "".as_bytes(),
            &mut output,
        );
        for (route, result) in [("machine", on_machine), ("native", natively)] {
            let said = format!("{result:?}");
            assert!(
                result.is_err() && (said.contains("Depth") || said.contains("Deep")),
                "{route}: {said}"
            );
        }
        assert!(output.is_empty());
    });
}

/// A function that catches around a call of itself asks for a view per
/// level: past the cap the catch is a residual fold under the catches
/// before it, whose dispatch raises their failures. And functions of a row
/// in another order than the catch's, held in a list, run under a catch by
/// direct entry or by that fold.
#[test]
fn a_catch_around_its_own_recursion_agrees() {
    let source = format!(
        r#"{OWN}
-- A catch around a call of itself: deeper than the views go.
def retry: Nat → {{State Nat}} Nat
  | Zero => State.get ()
  | Succ m =>
    State.modify (n => n + 1)
    match Fail.toResult (() => (Fail.ensure (m % 2 = 0) "odd ${{m}}"; State.modify (n => n + 10); retry m)) with
      | Ok v => v + 1
      | Err e => retry m + e.length * 1000

-- Functions of a row in another order, held in a list, under a catch.
def bumpy (n: Nat): {{Quit, Counter}} Nat :=
  let seen := Counter.bump n
  if seen > 20 then Empty.absurd (Quit.quit seen) else seen + 1

def looky (n: Nat): {{Quit, Counter}} Nat :=
  if n % 5 = 0 then Empty.absurd (Quit.quit (Counter.look () + 500)) else n + Counter.look ()

def through (fs: List (Nat → {{Quit, Counter}} Nat)) (n: Nat): {{Quit, Counter}} Nat := match fs with
  | [] => n
  | [f, ..rest] => through rest (f n)

def listed (n: Nat): {{Counter}} Text :=
  match Quit.caught (() => through [bumpy, looky, bumpy] n) with
    | Ok v => "ok ${{v}} at ${{Counter.look ()}}"
    | Err e => "quit ${{e}} at ${{Counter.look ()}}"


def main(): {{IO}} () :=
  IO.print "${{State.run 0 (() => retry 9)}}"
  IO.print "${{Counter.over 0 (() => [listed 1, listed 2, listed 4, listed 9])}}"
"#
    );
    agrees(
        &source,
        "(59, 20064)\n\
         (73, [\"ok 2 at 3\", \"ok 6 at 14\", \"quit 518 at 18\", \"quit 27 at 73\"])\n",
        true,
    );
    caught_in_place(&source, &["retry", "through"]);
    // The catch past the cap is a fold in the deepest twin, and only there.
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        let folds = |text: String| text.matches("%EffectFoldIn(").count();
        assert_eq!(folds(program.display_named("*retry*[handled]*")), 1);
    });
}

// Stage 3: a handler around code that may not finish (SW-7582,
// docs/proposals/open-row-handlers.md §8)

/// Whether function `name`, or something lifted out of it, has a twin that
/// ticks: it runs under a handler around partial code.
fn has_ticking_twin(program: &Program, name: &str) -> bool {
    use stitchwort_rt::direct::handlers::MARK;
    let name = format!(".{name}");
    (program.globals.iter()).any(|g| {
        g.name.contains(&name) && g.name.contains(MARK) && stitchwort_rt::direct::is_twin(&g.name)
    })
}

/// `source`'s functions `names` have ticking twins, and `left` have none.
fn ticking(source: &str, names: &[&str], left: &[&str]) {
    let source = source.to_string();
    let own = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    let (names, left) = (own(names), own(left));
    with_stack(STACK, move || {
        let (program, _) = lowered(&mut session(&source), true, true);
        for name in names {
            assert!(has_ticking_twin(&program, &name), "{name} has no twin");
        }
        for name in left {
            assert!(!has_ticking_twin(&program, &name), "{name} has a twin");
        }
    });
}

const PARTIAL_LOOPS: &str = r#"
def modulus: Nat := 1009

-- 1. `modify`; `get` and `put` through a helper that isn't partial.
def spin (i n: Nat): {State Nat, Partial} () :=
  if i == n then () else (State.modify (acc => (acc + i * i) % modulus); spin (i + 1) n)

def add (i: Nat): {State Nat} () :=
  let acc := State.get ()
  State.put ((acc + i * 3) % modulus)

def viaGet (i n: Nat): {State Nat, Partial} Nat :=
  if i == n then State.get () * 2
  else
    add i
    viaGet (i + 1) n

-- 2. Not a tail call, and two functions that call each other.
def down: Nat → {State Nat, Partial} Nat
  | Zero => State.get ()
  | Succ m =>
    State.modify (n => n + 1)
    let below := down m
    State.modify (n => n + 1000)
    below + 1

def ping: Nat → {State (List Nat), Partial} Nat
  | Zero => 0
  | Succ m =>
    State.modify (seen => [m, ..seen])
    pong m + 1

def pong: Nat → {State (List Nat), Partial} Nat
  | Zero => 100
  | Succ m =>
    State.modify (seen => [m * 10, ..seen])
    ping m

-- 3. `forEach` inside each step.
def each (i n: Nat): {State Nat, Partial} () :=
  if i == n then ()
  else
    [i, i + 1].forEach (j => State.modify (acc => (acc + j) % modulus))
    each (i + 1) n

-- 4. A state-like ability of the program's own.
def counted (i n: Nat): {Counter, Partial} Nat :=
  if i == n then Counter.look () else (let _ := Counter.bump i; counted (i + 1) n)

def spun (n: Nat): {Partial} Nat := State.exec 0 (() => spin 0 n)

def got (n: Nat): {Partial} Pair Nat Nat := State.run 5 (() => viaGet 0 n)

def deep (n: Nat): {Partial} Pair Nat Nat := State.run 0 (() => down n)

def played (n: Nat): {Partial} Pair (List Nat) Nat := State.run [] (() => ping n)

def eachOf (n: Nat): {Partial} Nat := State.exec 0 (() => each 0 n)

def own (n: Nat): {Partial} Pair Nat Nat := Counter.over 3 (() => counted 0 n)

def main(): {IO, Partial} () :=
  IO.print "${spun 50} ${got 7} ${deep 4}"
  IO.print "${played 5} ${eachOf 6} ${own 6}"
"#;

/// Loops that may not finish under std's `State` and under a state-like
/// ability of the program's own run as plain code that ticks (SW-7582):
/// through `modify`, through `get` and `put` in a helper that isn't
/// partial, in a recursion that isn't a tail call, in two functions that
/// call each other, and with `forEach` in each step.
#[test]
fn loops_that_may_not_finish_under_a_state_agree() {
    let source = format!("{OWN}{PARTIAL_LOOPS}");
    agrees(
        &source,
        "65 (68, 136) (4004, 8)\n([0, 10, 2, 30, 4], 103) 36 (18, 18)\n",
        None,
    );
    ticking(
        &source,
        &["spin", "viaGet", "down", "ping", "each", "counted"],
        &[],
    );
    // No optimiser runs over these twins, and each level of `down` holds a
    // frame: its slots are shared by scope, not one for each name inlined.
    with_stack(STACK, move || {
        use stitchwort_rt::ir::GlobalKind;
        let (program, _) = lowered(&mut session(&source), true, true);
        let down = (program.globals.iter())
            .find(|g| g.name.contains(".down.") && stitchwort_rt::direct::is_twin(&g.name))
            .expect("down's twin");
        let GlobalKind::Function { body, .. } = &down.kind else {
            panic!("not a function");
        };
        assert!(body.frame <= 16, "{} slots", body.frame);
    });
}

const PARTIAL_CATCHES: &str = r#"
def saidN (r: Result Nat Nat): Text := match r with
  | Ok n => "ok ${n}"
  | Err e => "quit ${e}"

-- 1. A catch each step of a loop that may not finish.
def one (i: Nat): {State Nat, Fail} Nat :=
  State.modify (n => n + 1)
  Fail.ensure (i % 3 ≠ 0) "no ${i}"
  State.modify (n => n + 10)
  i * 2

def steps (i n: Nat) (seen: List (Result Nat Text)): {State Nat, Partial} (List (Result Nat Text)) :=
  if i == n then seen
  else
    let r := Fail.toResult (() => one i)
    steps (i + 1) n [r, ..seen]

def stepped (n: Nat): {Partial} Text :=
  let (s, rs) := State.run 0 (() => steps 0 n [])
  "${s} ${rs.map said}"

def ownOne (i: Nat): {Counter, Quit} Nat :=
  let _ := Counter.bump 1
  if i % 3 = 0 then Empty.absurd (Quit.quit i) else ()
  let _ := Counter.bump 10
  i * 2

def ownSteps (i n: Nat) (seen: List (Result Nat Nat)): {Counter, Partial} (List (Result Nat Nat)) :=
  if i == n then seen
  else
    let r := Quit.caught (() => ownOne i)
    ownSteps (i + 1) n [r, ..seen]

def ownStepped (n: Nat): {Partial} Text :=
  let (s, rs) := Counter.over 0 (() => ownSteps 0 n [])
  "${s} ${rs.map saidN}"

-- 2. The whole recursion under one catch.
def under: Nat → {State Nat, Fail, Partial} Nat
  | Zero => Fail.fail "bottom ${State.get ()}"
  | Succ m =>
    State.modify (n => n + 1)
    if m == 100 then 7 else under m

def caughtUnder (n: Nat): {Partial} Text :=
  let (s, r) := State.run 0 (() => Fail.toResult (() => under n))
  "${s} ${said r}"

-- 3. The recursive call inside the catch, a catch a level.
def within: Nat → {State Nat, Partial} Nat
  | Zero => State.get ()
  | Succ m =>
    let r := Fail.toResult (() =>
      State.modify (n => n + 1)
      Fail.ensure (m % 4 ≠ 2) "at ${m}"
      within m)
    match r with
      | Ok v => v + 1
      | Err _ => State.get () * 1000

def caughtWithin (n: Nat): {Partial} Pair Nat Nat := State.run 0 (() => within n)

def main(): {IO, Partial} () :=
  IO.print (stepped 7)
  IO.print (ownStepped 7)
  IO.print "${caughtUnder 4}; ${caughtUnder 101}"
  IO.print "${caughtWithin 2}; ${caughtWithin 9}"
"#;

/// The same with a catch each step, std's and the program's own, and with
/// the whole recursion under one catch: the catch is a match on the direct
/// code's result, as in code that finishes (SW-7581). A recursive call
/// inside the catch is left to the runner.
#[test]
fn a_loop_that_may_not_finish_and_catches_each_step_agrees() {
    let source = format!("{OWN}{PARTIAL_CATCHES}");
    agrees(
        &source,
        "47 [\"err no 6\", \"ok 10\", \"ok 8\", \"err no 3\", \"ok 4\", \"ok 2\", \"err no 0\"]\n\
         47 [\"quit 6\", \"ok 10\", \"ok 8\", \"quit 3\", \"ok 4\", \"ok 2\", \"quit 0\"]\n\
         4 err bottom 4; 1 ok 7\n\
         (2, 4); (3, 3002)\n",
        None,
    );
    ticking(&source, &["steps", "ownSteps", "under"], &["within"]);
}

const PARTIAL_LEFT: &str = r#"
-- 1. A function value applied under the handler.
def twice (f: Nat → {State Nat, Partial} Nat) (n: Nat): {State Nat, Partial} Nat := f (f n)

def grow (n: Nat): {State Nat, Partial} Nat :=
  if n > 1000 then n else (State.modify (s => s + n); grow (n * 2 + 1))

def viaValue (n: Nat): {Partial} Pair Nat Nat := State.run 0 (() => twice grow n)

-- 2. Another ability's operations under the handler.
def noisy (i n: Nat): {State Nat, IO, Partial} () :=
  if i == n then ()
  else
    IO.print "step ${i} ${State.get ()}"
    State.modify (s => s + i)
    noisy (i + 1) n

-- 3. A failure that leaves the handler.
def failing (i: Nat): {State Nat, Fail, Partial} Nat :=
  State.modify (s => s + 1)
  if i == 0 then Fail.fail "zero at ${State.get ()}" else if i > 50 then i else failing (i - 1)

def outside (n: Nat): {Partial} Text := said (Fail.toResult (() => State.exec 0 (() => failing n)))

-- 4. A loop that changes nothing, and a state run in a loop that may not finish.
def idle (i n: Nat): {State Nat, Partial} Nat := if i == n then i else idle (i + 1) n

def runs (i n acc: Nat): {Partial} Nat :=
  if i == n then acc else runs (i + 1) n (acc + State.exec i (() => State.modify (s => s * 2)))

def main(): {IO, Partial} () :=
  IO.print "${viaValue 3}"
  IO.print "${State.exec 1 (() => noisy 0 3)}"
  IO.print "${outside 3}; ${outside 60}"
  IO.print "${State.run 4 (() => idle 0 5)} ${runs 0 5 0}"
"#;

/// A handler around partial code is rewritten only when everything under
/// it is plain code, since nothing can run the rest from inside a twin.
/// Left as they were, and agreeing: another ability's operations under the
/// handler, and a failure that leaves it. A function value under it that is
/// known where it is applied is plain code all the same.
#[test]
fn partial_code_that_is_not_all_direct_keeps_todays_path() {
    let source = format!("{OWN}{PARTIAL_LEFT}");
    agrees(
        &source,
        "(1012, 1023)\nstep 0 1\nstep 1 1\nstep 2 2\n4\n\
         err zero at 4; ok 1\n(4, 5) 20\n",
        None,
    );
    ticking(&source, &["grow", "idle"], &["noisy", "failing"]);
}
