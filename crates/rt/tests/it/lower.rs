//! Lowering to the erased IR (docs/proposals/fast-runtime.md, stage 1):
//! every `main` and every definition of the examples, the example projects
//! and the AoC project lowers without error, and a few small programs lower
//! to the IR in the snapshots.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use stitchwort_core::{DataId, DefId, Term};
use stitchwort_driver::driver::{
    Cache, Outcome, Session, daily_seed, par_map, par_map_labelled_caught, par_map_sessions_caught,
    raise_all, with_stack,
};
use stitchwort_driver::project::{DiskFiles, Target};
use stitchwort_rt::direct::handlers::with_switch;
use stitchwort_rt::{Program, lower_definitions, lower_main};

use crate::interp;

const STACK: usize = 256 * 1024 * 1024;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn well_formed(program: &Program, what: &str) {
    if let Err(e) = program.validate() {
        panic!("{what}: the IR isn't well formed: {e}\n{program}");
    }
    let _ = program.to_string();
}

/// Every definition with a body (or a primitive), lowered together, and
/// the program's tests run on the IR.
fn lower_everything(session: &Session, what: &str) -> Compared {
    lower_everything_where(session, what, |_| true)
}

/// [`lower_everything`], running only the tests `keep` keeps.
fn lower_everything_where(
    session: &Session,
    what: &str,
    keep: impl Fn(&stitchwort_elab::TestDecl) -> bool + Copy,
) -> Compared {
    let g = &session.elab.ev();
    // Not what relies on an open goal: it may reach the goal's assumption,
    // which has nothing to run.
    let ids: Vec<DefId> = (0..g.env.defs().len())
        .map(DefId)
        .filter(|id| !session.elab.is_unfinished(*id))
        .filter(|id| g.def(*id).body().is_some() || g.env.builtins().primitive(*id).is_some())
        .collect();
    let program = lower_definitions(g, session.elab.options.limits, &ids)
        .unwrap_or_else(|e| panic!("{what}: lowering every definition: {e:?}"));
    // Well formed, and printable.
    well_formed(&program, what);
    run_tests(session, &program, what, false, keep)
}

/// How many tests were compared with the reference evaluator, and how many
/// the interpreter or the evaluator gave up on.
#[derive(Clone, Copy, Debug)]
struct Compared {
    ran: usize,
    skipped: usize,
}

impl Compared {
    /// Nearly every library test was compared (there were 2,207 on 30 Dec
    /// 2026): any skipped nest deeper than the interpreter goes.
    fn most_of_the_library(self) {
        assert!(
            self.ran >= 2_000 && self.skipped * 50 <= self.ran,
            "{self:?}"
        );
    }
}

/// Runs the program's own tests on the IR, with the reference interpreter
/// in `interp/`, and compares each outcome with the reference evaluator's
/// (`stitchwort test`). A test the interpreter gives up on is skipped,
/// with its reason printed.
fn run_tests(
    session: &Session,
    program: &Program,
    what: &str,
    library: bool,
    keep: impl Fn(&stitchwort_elab::TestDecl) -> bool + Copy,
) -> Compared {
    // The real-input tests are left out, as in `machine.rs`'s `aoc_agrees`:
    // on the reference evaluator they take minutes (SW-412), and the
    // machine checks the answers (`aoc_answers`).
    let keep = |t: &stitchwort_elab::TestDecl| !t.name.starts_with("real input") && keep(t);
    let results = if library {
        session.run_library_tests_where(&Cache::disabled(), keep)
    } else {
        session.run_tests_where(&Cache::disabled(), keep)
    };
    let decls = session
        .elab
        .tests()
        .iter()
        .filter(|t| t.library == library && keep(t));
    let interp = interp::Interp::new(program);
    let mut ran = 0;
    // How many tests were skipped, by reason.
    let mut skips: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped = |name: &str, why: &str| {
        eprintln!("{what}: not compared: {name:?}: {why}");
        *skips.entry(why.to_string()).or_default() += 1;
    };
    // Every test that disagrees, so that one doesn't hide the next.
    let mut failures = Vec::new();
    for (decl, result) in decls.zip(results) {
        assert_eq!(decl.name, result.name);
        let expected = match result.outcome {
            Outcome::Passed => true,
            Outcome::Failed => false,
            Outcome::OutOfResources(_) => {
                skipped(&decl.name, "out of resources with `stitchwort test`");
                continue;
            }
        };
        let Some(g) = program.globals.iter().position(|g| g.def == decl.def) else {
            failures.push(format!("test {:?} wasn't lowered", decl.name));
            continue;
        };
        let g = stitchwort_rt::ir::GlobalId(u32::try_from(g).unwrap());
        match interp.test(g) {
            Ok(interp::V::Ctor(c, fields)) => {
                let passed = test_passed(c, &fields);
                if passed != expected {
                    failures.push(format!(
                        "test {:?}: passed is {passed} on the IR, {expected} with \
                         `stitchwort test`",
                        decl.name
                    ));
                }
            }
            Ok(other) => failures.push(format!("test {:?} gave {other:?}", decl.name)),
            Err(e) if e.starts_with("unsupported") => {
                skipped(&decl.name, &e);
                continue;
            }
            Err(e) => failures.push(format!("test {:?} failed on the IR: {e}", decl.name)),
        }
        ran += 1;
    }
    for (why, tests) in &skips {
        eprintln!("{what}: {tests} not compared: {why}");
    }
    assert!(
        failures.is_empty(),
        "{what}: {} tests disagree:\n{}",
        failures.len(),
        failures.join("\n")
    );
    if library {
        eprintln!("ran {ran} library tests on the IR");
    }
    Compared {
        ran,
        skipped: skips.values().sum(),
    }
}

/// Whether a test global's value passes. A plain test is a `Bool` (`True`
/// is constructor 1, no fields); one that may fail or give up (D4044) is
/// a `Result Bool Text`, `Ok b` (constructor 0) holding the `Bool`, `Err`
/// (constructor 1) a message, which fails.
fn test_passed(c: u32, fields: &[interp::V]) -> bool {
    match fields {
        [] => c == 1,
        [interp::V::Ctor(b, _)] if c == 0 => *b == 1,
        _ => false,
    }
}

fn sw_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("read examples")
        .map(|e| e.expect("read entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "sw"))
        .collect();
    files.sort();
    files
}

fn is_main(name: &str) -> bool {
    name == "main" || name.ends_with(".main")
}

/// Whether an example has a runnable `main`, as `run_js.rs` finds them (some
/// examples have a `main` that's a value).
fn has_main(text: &str) -> bool {
    text.contains("def main()") || text.contains("def main ()")
}

/// One example file: lowers its `main` and every definition, and runs its
/// tests on the IR. How many `main`s it has (0 or 1), and its tests.
/// `session` is new, or as new (`Session::rewind_fresh`).
fn lower_example(session: &mut Session, path: &Path) -> (usize, Compared) {
    let what = path.display().to_string();
    let text = std::fs::read_to_string(path).expect("read example");
    let name = path.file_name().unwrap().to_string_lossy().to_string();
    session.include_in_folder(
        Rc::new(DiskFiles {
            root: path.parent().unwrap().to_path_buf(),
        }),
        &name,
    );
    session
        .load(&name, &text)
        .unwrap_or_else(|e| panic!("{what} doesn't check: {e:?}"));
    let tests = lower_everything(session, &what);
    if has_main(&text) {
        let main = session
            .main()
            .unwrap_or_else(|e| panic!("{what}: main: {e:?}"));
        let g = &session.elab.ev();
        let program = lower_main(g, session.elab.options.limits, main.term(), main.row)
            .unwrap_or_else(|e| panic!("{what}: lowering main: {e:?}"));
        well_formed(&program, &what);
        return (1, tests);
    }
    (0, tests)
}

/// Every example file of the sweep, in order of folder and name.
fn all_examples() -> Vec<PathBuf> {
    let mut paths = sw_files(&root().join("examples/accept"));
    paths.extend(sw_files(&root().join("examples/extract")));
    paths
}

/// How many tests the sweep over the examples is split into. One test for
/// all of them ran past nextest's ten minutes on a loaded machine, and so did
/// an eighth of them (165 files, two threads; SW-8158).
const PARTS: usize = 32;

/// The most tests of a part that may go uncompared: a few examples nest
/// deeper than the interpreter goes. More means that it lacks something that
/// compiled code uses.
const MAX_SKIPPED: usize = 3;

/// The files of part `part` (from 0) of `all`: every [`PARTS`]th, so the
/// parts stay the same size as examples are added.
fn part_of(all: &[PathBuf], part: usize) -> Vec<PathBuf> {
    assert!(part < PARTS);
    all.iter().skip(part).step_by(PARTS).cloned().collect()
}

/// Each example file of the part on its own: its `main`, if it has one, and
/// every definition. Every file that fails is reported.
///
/// A thread checks its files in one session, rewound before each, and the
/// library files they use come from the test std cache, in the all tier too:
/// checking those files again for every example was most of the sweep's time
/// (SW-8188), and what this tests is the lowering. One part a day, the day's
/// number modulo [`PARTS`], instead checks each file in a new session with
/// the library from source, in case a rewound session or a replayed library
/// hides something. `EXAMPLES_SEED` pins the day, and is printed:
/// `EXAMPLES_SEED=N-1` puts part N on new sessions.
fn examples_lower(part: usize) {
    let paths = part_of(&all_examples(), part);
    let from_source = daily_seed("EXAMPLES_SEED") % PARTS as u64 == part as u64;
    let label = |path: &PathBuf| path.display().to_string();
    // Each file on the thread pool: (whether it has a `main`, its tests).
    let per_file = if from_source {
        eprintln!("each file in a new session, the library from source");
        par_map_labelled_caught(STACK, &paths, label, |path| {
            lower_example(&mut Session::for_stack(STACK), path)
        })
    } else {
        eprintln!("one session a thread, the library from the test std cache");
        let session = |stack| {
            let mut session = Session::for_stack(stack);
            session.use_test_std_cache_in_every_tier();
            session
        };
        par_map_sessions_caught(STACK, &paths, label, session, |session, path| {
            lower_example(session, path)
        })
    };
    let per_file = raise_all("examples", per_file);
    let files = per_file.len();
    let mains: usize = per_file.iter().map(|(m, _)| m).sum();
    let tests: usize = per_file.iter().map(|(_, t)| t.ran).sum();
    let skipped: usize = per_file.iter().map(|(_, t)| t.skipped).sum();
    eprintln!(
        "lowered {mains} mains and everything in {files} files; ran {tests} tests on the IR, \
         {skipped} not compared"
    );
    assert!(skipped <= MAX_SKIPPED, "{skipped} tests not compared");
}

/// One test for each part: `$name` is [`examples_lower`] on part `$part`.
macro_rules! examples_in_parts {
    ($($part:literal: $name:ident;)*) => {
        $(
            #[test]
            fn $name() {
                examples_lower($part);
            }
        )*

        /// The parts that have a test.
        const WRITTEN_PARTS: &[usize] = &[$($part),*];
    };
}

examples_in_parts! {
    0: every_example_lowers_part_1_of_32;
    1: every_example_lowers_part_2_of_32;
    2: every_example_lowers_part_3_of_32;
    3: every_example_lowers_part_4_of_32;
    4: every_example_lowers_part_5_of_32;
    5: every_example_lowers_part_6_of_32;
    6: every_example_lowers_part_7_of_32;
    7: every_example_lowers_part_8_of_32;
    8: every_example_lowers_part_9_of_32;
    9: every_example_lowers_part_10_of_32;
    10: every_example_lowers_part_11_of_32;
    11: every_example_lowers_part_12_of_32;
    12: every_example_lowers_part_13_of_32;
    13: every_example_lowers_part_14_of_32;
    14: every_example_lowers_part_15_of_32;
    15: every_example_lowers_part_16_of_32;
    16: every_example_lowers_part_17_of_32;
    17: every_example_lowers_part_18_of_32;
    18: every_example_lowers_part_19_of_32;
    19: every_example_lowers_part_20_of_32;
    20: every_example_lowers_part_21_of_32;
    21: every_example_lowers_part_22_of_32;
    22: every_example_lowers_part_23_of_32;
    23: every_example_lowers_part_24_of_32;
    24: every_example_lowers_part_25_of_32;
    25: every_example_lowers_part_26_of_32;
    26: every_example_lowers_part_27_of_32;
    27: every_example_lowers_part_28_of_32;
    28: every_example_lowers_part_29_of_32;
    29: every_example_lowers_part_30_of_32;
    30: every_example_lowers_part_31_of_32;
    31: every_example_lowers_part_32_of_32;
}

/// Each part has its test, and the parts together are every example, each
/// in exactly one.
#[test]
fn the_parts_cover_every_example_exactly_once() {
    assert_eq!(WRITTEN_PARTS, (0..PARTS).collect::<Vec<_>>());
    let mut all = all_examples();
    let mut covered: Vec<PathBuf> = (0..PARTS).flat_map(|part| part_of(&all, part)).collect();
    all.sort();
    covered.sort();
    assert_eq!(covered, all);
    eprintln!("{} examples in {PARTS} parts", all.len());
    assert!(all.len() > 100, "{}", all.len());
    let mains = all
        .iter()
        .filter(|path| has_main(&std::fs::read_to_string(path).expect("read example")))
        .count();
    assert!(mains >= 9, "{mains}");
}

/// The example whose tests may fail or give up (SW-6611): the IR's outcome
/// for a test whose value is a `Result` agrees with `stitchwort test`.
#[test]
fn tests_that_may_fail_lower_and_agree() {
    let path = root().join("examples/accept/tests-that-may-fail.sw");
    let (_, tests) = par_map(STACK, &[path], |p| {
        lower_example(&mut Session::for_stack(STACK), p)
    })
    .remove(0);
    assert!(tests.ran >= 2 && tests.skipped == 0, "{tests:?}");
}

/// A body checked more than once leaves one copy of each of its local
/// definitions, so everything in it lowers, not only what `main` reaches
/// (SW-9279).
#[test]
fn a_local_definition_beside_a_hole_is_lowered_once() {
    let paths = ["local-def-beside-hole", "local-def-once-late-match"]
        .map(|name| root().join(format!("examples/accept/{name}.sw")));
    let ran: usize = par_map(STACK, &paths, |p| {
        lower_example(&mut Session::for_stack(STACK), p).1.ran
    })
    .iter()
    .sum();
    assert_eq!(ran, 4);
}

/// Examples whose tests handle abilities, keep state, fail, and run partial
/// code, also through function values and the library's own (`Map`, `Parse`).
const THROUGH_DELAY: &[&str] = &[
    "abilities",
    "abilities-edge",
    "adder",
    "effect-polymorphic-chains",
    "effect-rows",
    "fail",
    "io",
    "let-spec-facts-lifted",
    "map-set-effectful-callbacks",
    "parse-basics",
    "partial-handlers",
    "partial-tests",
    "sql-service",
    "terminal-walk",
];

/// The sweeps lower with direct code for handlers and `{Partial}`; without
/// it (`STITCHWORT_DIRECT=0`), when both go through `Delay` and the runner,
/// the tests of [`THROUGH_DELAY`] agree with the reference evaluator too
/// (SW-9210).
#[test]
fn a_sample_of_examples_agrees_without_direct_code() {
    let paths: Vec<PathBuf> = (THROUGH_DELAY.iter())
        .map(|name| root().join(format!("examples/accept/{name}.sw")))
        .collect();
    let session = |_| {
        let mut session = Session::for_stack(STACK);
        session.use_test_std_cache_in_every_tier();
        session
    };
    let label = |path: &PathBuf| path.display().to_string();
    let per_file = par_map_sessions_caught(STACK, &paths, label, session, |session, path| {
        with_switch(false, || lower_example(session, path)).1
    });
    let mut ran = 0;
    for (path, tests) in paths.iter().zip(raise_all("examples", per_file)) {
        assert!(
            tests.ran > 0 && tests.skipped == 0,
            "{}: {tests:?}",
            path.display()
        );
        ran += tests.ran;
    }
    eprintln!("ran {ran} tests without direct code");
}

/// Partial code of each shape on the reference interpreter: a loop, a
/// recursion with work left after each call, one that fails part of the way,
/// members that call each other, a handler round partial code that performs
/// its operation, one that resumes twice, and a function that takes partial
/// code. All agree with `stitchwort test`, and none is skipped: as direct
/// twins, which recurse as ordinary functions, and as `Delay`s
/// (`stitchwort_rt::direct`).
const PARTIAL_TESTS: &str = r#"import Std (Fail, List, State)

def loop: Nat → Nat → {Partial} Nat
  | 0, total => total
  | n, total => loop (n - 1) (total + n)

def sum: Nat → {Partial} Nat
  | 0 => 0
  | n => n + sum (n - 1)

def until: Nat → {Fail, Partial} Nat
  | 0 => Fail.fail "reached 0"
  | 7 => 70
  | n => until (n - 1)

def isEven: Nat → {Partial} Bool
  | 0 => True
  | n => isOdd (n - 1)

def isOdd: Nat → {Partial} Bool
  | 0 => False
  | n => isEven (n - 1)

def count: Nat → {State Nat, Partial} ()
  | 0 => ()
  | n =>
    State.modify (total => total + n)
    count (n - 1)

def draw: Nat → {State Nat, Fail, Partial} Nat
  | 0 => Fail.fail "at ${State.get ()}"
  | n =>
    State.modify (total => total + 1)
    if State.get () == 5 then 50 else draw (n - 1)

def twice (f: Nat → {e} Nat) (n: Nat): {e} Nat := f (f n)

test "a loop that ends" := loop 100 0 == 5050
test "work left after each call" := sum 100 == 5050
test "a loop that finds its answer before it fails" := Fail.toResult (() => until 9) == Ok 70
test "a failure inside a loop" := Fail.toResult (() => until 5) == Err "reached 0"
test "a failure that the test lets through" := until 5 == 70
test "members that call each other" := isEven 10 ∧ isOdd 7
test "state in a loop" := (State.run 1 (() => count 10)).fst == 56
test "state and failure, an answer" := Fail.toResult (() => State.run 0 (() => draw 9)) == Ok (5, 50)
test "state and failure, a failure" := Fail.toResult (() => State.run 0 (() => draw 3)) == Err "at 3"
test "state round failure" := State.run 0 (() => Fail.toResult (() => draw 3)) == (3, Err "at 3")
test "a function given partial code" := twice sum 4 == 55
test "a wrong answer" := sum 4 == 11
"#;

#[test]
fn partial_code_agrees_on_the_interpreter() {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", PARTIAL_TESTS)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        for direct in [true, false] {
            let what = format!("test.sw, direct {direct}");
            let tests = with_switch(direct, || lower_everything(&session, &what));
            assert_eq!(tests.ran, PARTIAL_TESTS.matches("\ntest ").count());
        }
    });
}

/// Function values applied under a handler run as their direct twins
/// (`PrimOp::DirectEntry`), captures and all: the interpreter reads the
/// index of twins itself, and one that found none would still agree.
#[test]
fn function_values_run_as_their_direct_twins_on_the_interpreter() {
    let source = r#"import Std (List, State)

def add (by n: Nat): {State Nat} Nat :=
  State.modify (total => total + by)
  n + by

def double (n: Nat): {State Nat} Nat :=
  State.modify (total => total * 2)
  n * 2

def steps (by: Nat): List (Nat → {State Nat} Nat) := [add by, double, n => add (n + by) n]

def through: List (Nat → {State Nat} Nat) → Nat → {State Nat} Nat
  | [], n => n
  | [f, ..rest], n => through rest (f n)

def throughEach: List Nat → Nat → {State Nat} Nat
  | [], n => n
  | [by, ..rest], n => throughEach rest (through (steps by) n)

test "each step in turn" := State.run 1 (() => throughEach [3, 1] 2) == (93, 97)
"#;
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        assert_eq!(lower_everything(&session, "test.sw").ran, 1);
        let test = session.elab.tests()[0].def;
        let g = &session.elab.ev();
        let program = lower_definitions(g, session.elab.options.limits, &[test]).expect("lowers");
        let interp = interp::Interp::new(&program);
        let at = program.globals.iter().position(|g| g.def == test);
        let at = u32::try_from(at.expect("lowered")).unwrap();
        let value = interp.test(stitchwort_rt::ir::GlobalId(at));
        assert!(matches!(value, Ok(interp::V::Ctor(1, _))), "{value:?}");
        // `double` and the lambda, twice; `add by` is a partial application,
        // which has no direct entry.
        assert_eq!(interp.entries(), 4, "{program}");
    });
}

/// The interpreter's value of each test of `source`, printed, without running it on
/// the reference evaluator: for tests that never end.
fn on_the_interpreter(source: &str, direct: bool) -> Vec<Result<String, String>> {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let tests: Vec<DefId> = session.elab.tests().iter().map(|t| t.def).collect();
        let g = &session.elab.ev();
        let limits = session.elab.options.limits;
        let program = with_switch(direct, || lower_definitions(g, limits, &tests)).expect("lowers");
        let interp = interp::Interp::new(&program);
        (tests.iter())
            .map(|def| {
                let g = program.globals.iter().position(|g| g.def == *def);
                let g = u32::try_from(g.expect("lowered")).unwrap();
                (interp.test(stitchwort_rt::ir::GlobalId(g))).map(|value| format!("{value:?}"))
            })
            .collect()
    })
}

/// A partial computation that never ends is given up with a reason that
/// says so, in bounded time and stack: as a loop that keeps nothing pending,
/// as one that keeps something at each call, and under a handler.
#[test]
fn partial_code_that_never_ends_is_given_up() {
    let source = r#"import Std (State)

def forever (n: Nat): {Partial} Nat := forever (n + 1)

def deeper (n: Nat): {Partial} Nat := 1 + deeper n

def counting (): {State Nat, Partial} Nat :=
  State.modify (total => total + 1)
  counting ()

test "a loop" := forever 0 == 0
test "a deep recursion" := deeper 0 == 0
test "a loop under a handler" := (State.run 0 counting).fst == 0
"#;
    let given_up = |direct: bool| -> Vec<String> {
        (on_the_interpreter(source, direct).into_iter())
            .map(|value| value.expect_err("never ends"))
            .collect()
    };
    let too_deep = |why: &String| {
        why.starts_with("unsupported: nested over") && why.contains("recursive calls of partial")
    };
    let still_running =
        |why: &String| why.starts_with("unsupported: a partial computation still running after");
    // The loops keep nothing pending, handler or not, as direct twins and as
    // `Delay`s.
    for direct in [true, false] {
        let why = given_up(direct);
        assert!(still_running(&why[0]), "{direct}: {why:?}");
        assert!(too_deep(&why[1]), "{direct}: {why:?}");
        assert!(still_running(&why[2]), "{direct}: {why:?}");
    }
}

/// Loops of 40,000 rounds, which would nest far past `interp::MAX_DEPTH`
/// if each round stood on the one before: through a tail call of a function,
/// of a function value, of two functions in turn, under a handler, and with
/// a continuation that a handler runs. All are compared (SW-9209).
#[test]
fn long_loops_agree_on_the_interpreter() {
    let source = r#"import Std (Fail, List, State)

def loop: Nat → Nat → Nat
  | 0, total => total
  | Succ n, total => loop n (total + n)

def through (next: Nat → Nat): Nat → Nat → Nat
  | 0, total => total
  | Succ n, total => if n % 2 == 0 then through next n (next total) else through next n total

def ping: Nat → {Partial} Bool
  | 0 => True
  | n => pong (n - 1)

def pong: Nat → {Partial} Bool
  | 0 => False
  | n => ping (n - 1)

def count: Nat → {State Nat} ()
  | 0 => ()
  | Succ n =>
    State.modify (total => total + 1)
    count n

def countOrFail: Nat → {State Nat, Fail} ()
  | 0 => Fail.fail "at ${State.get ()}"
  | Succ n =>
    State.modify (total => total + 1)
    countOrFail n

test "a tail call" := loop 40000 0 == 799980000
test "a tail call past a function value" := through (total => total + 1) 40000 0 == 20000
test "two functions in turn" := ping 40000
test "under a handler" := (State.run 0 (() => count 40000)).fst == 40000
test "under two handlers" := Fail.toResult (() => State.run 0 (() => countOrFail 40000)) == Err "at 40000"
"#;
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        for direct in [true, false] {
            let what = format!("test.sw, direct {direct}");
            let tests = with_switch(direct, || lower_everything(&session, &what));
            assert_eq!(tests.ran, source.matches("\ntest ").count(), "{what}");
        }
    });
}

/// Loads the project in `dir`, then lowers every `main` it has (each as
/// `stitchwort run` would run it) and every definition. How many mains.
fn lower_project(dir: &Path) -> usize {
    let name = dir.file_name().unwrap().to_string_lossy().to_string();
    let mut session = Session::for_stack(STACK);
    let files = DiskFiles {
        root: dir.to_path_buf(),
    };
    session
        .load_project(&files, &name, &Target::Everything)
        .unwrap_or_else(|e| panic!("{name} doesn't check: {e:?}"));
    let tests = lower_everything(&session, &name).ran;
    eprintln!("{name}: ran {tests} tests on the IR");
    let g = &session.elab.ev();
    let mains: Vec<String> = g
        .env
        .defs()
        .iter()
        .filter(|d| is_main(d.name()) && !d.path().starts_with("Std."))
        .map(|d| d.name().to_string())
        .collect();
    for main_name in &mains {
        let main = session
            .main_named(main_name, &name)
            .unwrap_or_else(|e| panic!("{name}: {main_name}: {e:?}"));
        let g = &session.elab.ev();
        let program = lower_main(g, session.elab.options.limits, main.term(), main.row)
            .unwrap_or_else(|e| panic!("{name}: lowering {main_name}: {e:?}"));
        well_formed(&program, main_name);
    }
    mains.len()
}

#[test]
fn every_example_project_lowers() {
    with_stack(STACK, || {
        let dir = root().join("examples/projects/accept");
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.is_dir())
            .collect();
        dirs.sort();
        let mains: usize = dirs.iter().map(|d| lower_project(d)).sum();
        eprintln!("lowered {mains} mains in {} projects", dirs.len());
        assert!(!dirs.is_empty());
    });
}

#[test]
fn every_aoc_main_lowers() {
    // All tier only: it took 36 minutes in the broad tier (31 Oct 2026,
    // docs/testing.md); SW-839's fast lowering check is to take its place.
    if !stitchwort_driver::driver::all_tier("every_aoc_main_lowers") {
        return;
    }
    // Each part of the project in a session of its own, side by side
    // (`differential::aoc_parts`).
    let parts = crate::differential::aoc_parts();
    let lowered = par_map(STACK, &parts, |part| {
        let mut session = crate::differential::aoc_part(part);
        let tests =
            lower_everything_where(&session, part, |t| crate::differential::in_part(t, part));
        let within = format!("{part}.");
        let mains: Vec<String> = session
            .elab
            .ev()
            .env
            .defs()
            .iter()
            .filter(|d| is_main(d.name()) && d.path().starts_with(&within))
            .map(|d| d.name().to_string())
            .collect();
        for main_name in &mains {
            let main = session
                .main_named(main_name, "aoc")
                .unwrap_or_else(|e| panic!("{main_name}: {e:?}"));
            let g = &session.elab.ev();
            let program = lower_main(g, session.elab.options.limits, main.term(), main.row)
                .unwrap_or_else(|e| panic!("lowering {main_name}: {e:?}"));
            well_formed(&program, main_name);
        }
        (tests.ran, mains.len())
    });
    let tests: usize = lowered.iter().map(|(t, _)| t).sum();
    let mains: usize = lowered.iter().map(|(_, m)| m).sum();
    eprintln!("lowered {mains} AoC mains; ran {tests} AoC tests on the IR");
    if std::env::var_os("AOC_PARTS").is_none() {
        assert!(mains >= 7, "{mains}");
    }
}

/// The whole library lowers, and its own tests (many of them of the text
/// and integer natives) give the same outcomes on the IR.
///
/// `LIBRARY_TESTS=<file>,<file>` runs only the tests of those library files,
/// named as for `check --std`, and lowers only them and what they need:
/// `LIBRARY_TESTS=Net/Net.sw,Http/Serve.sw task test:one -- …`.
#[test]
fn the_library_lowers_and_its_tests_agree() {
    let only = std::env::var("LIBRARY_TESTS").ok();
    with_stack(STACK, || {
        let mut files = Vec::new();
        let session = match &only {
            None => Session::with_library_tests(),
            Some(only) => {
                let targets: Vec<String> = only.split(',').map(str::to_string).collect();
                let mut session = Session::for_stack(STACK);
                session.elab.options.library_tests = true;
                files = (session.elab.check_library_targets(&targets))
                    .unwrap_or_else(|e| panic!("{only}: {e:?}"));
                session
            }
        };
        let g = &session.elab.ev();
        let ids: Vec<DefId> = (0..g.env.defs().len())
            .map(DefId)
            .filter(|id| g.def(*id).body().is_some() || g.env.builtins().primitive(*id).is_some())
            .collect();
        stitchwort_rt::erasure::census_rebuilds();
        let program = lower_definitions(g, session.elab.options.limits, &ids).expect("lowers");
        // As `the_library_s_determined_fields` says of the library without
        // its tests.
        let census = stitchwort_rt::erasure::take_census();
        assert!(census.is_empty(), "rebuilds that call: {census:#?}");
        well_formed(&program, "the library");
        let ran = run_tests(&session, &program, "the library", true, |t| {
            let file = &session.sources.get(t.span.file).name;
            only.is_none() || files.iter().any(|f| *file == format!("std/{f}"))
        });
        match only {
            None => ran.most_of_the_library(),
            Some(_) => assert!(ran.ran > 0, "no tests in those files"),
        }
    });
}

/// The same, with every determined field stored as well and each match
/// checking its rebuild of every one against the stored field
/// (`checking_rebuilds`): every branch of the library's matches on such a
/// type has its rebuilds found, and those its tests reach are compared.
#[test]
fn the_library_rebuilds_its_determined_fields() {
    with_stack(STACK, || {
        let _check = stitchwort_rt::erasure::checking_rebuilds();
        let session = Session::with_library_tests();
        let g = &session.elab.ev();
        let ids: Vec<DefId> = (0..g.env.defs().len())
            .map(DefId)
            .filter(|id| g.def(*id).body().is_some() || g.env.builtins().primitive(*id).is_some())
            .collect();
        let program = lower_definitions(g, session.elab.options.limits, &ids).expect("lowers");
        well_formed(&program, "the library");
        let ran = run_tests(&session, &program, "the library", true, |_| true);
        ran.most_of_the_library();
    });
}

/// Which fields of the library's data types the fast runtime doesn't
/// store, since the constructor's indices determine them
/// (docs/proposals/erase-determined-fields.md), and the census of their
/// rebuilds that cost a call where reading a stored field didn't (none):
/// a change to either shows up in review. The library comes from the test std
/// cache, so without its tests, which have no data types;
/// [`the_library_lowers_and_its_tests_agree`] takes the census with them.
#[test]
fn the_library_s_determined_fields() {
    with_stack(STACK, || {
        let session = Session::eager();
        let g = &session.elab.ev();
        let ids: Vec<DefId> = (0..g.env.defs().len())
            .map(DefId)
            .filter(|id| g.def(*id).body().is_some() || g.env.builtins().primitive(*id).is_some())
            .collect();
        stitchwort_rt::erasure::census_rebuilds();
        lower_definitions(g, session.elab.options.limits, &ids).expect("lowers");
        let census = stitchwort_rt::erasure::take_census();
        let mut out = String::new();
        for d in (0..g.env.datas().len()).map(DataId) {
            for (c, ctor) in g.data(d).ctors().iter().enumerate() {
                let determined = stitchwort_core::determined::ctor_determined(g, d, c);
                for (i, (name, _)) in ctor.fields.iter().enumerate() {
                    if determined[i] {
                        out.push_str(&format!("{}.{} {name}\n", g.data(d).name(), ctor.name));
                    }
                }
            }
        }
        out.push_str(&format!("rebuilds that call: {census:#?}\n"));
        insta::assert_snapshot!(out);
    });
}

/// The IR of a small program's `main`, with the functions nothing reaches
/// still in it: the tests that read the optimiser's copies off it look at
/// what it made, whether or not a caller then inlined it.
fn ir(source: &str) -> String {
    ir_with(source, false)
}

/// [`ir`], as the program is lowered for running: without the functions
/// nothing reaches.
fn ir_pruned(source: &str) -> String {
    ir_with(source, true)
}

fn ir_with(source: &str, pruned: bool) -> String {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let g = &session.elab.ev();
        let program = stitchwort_rt::prune::with_switch(pruned, || {
            lower_main(g, session.elab.options.limits, main.term(), main.row)
        })
        .unwrap_or_else(|e| panic!("lowering: {e:?}"));
        well_formed(&program, "main");
        program.to_string()
    })
}

#[test]
fn recursion_on_lists() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Int)
def total: List Nat -> Nat
  | [] => 0
  | [x, ..rest] => x + total rest

def double: List Nat -> List Nat
  | [] => []
  | [x, ..rest] => Cons (x * 2) (double rest)

def main(): {IO} () := IO.print (Nat.toText (total (double [1, 2, 3])))
"#));
}

#[test]
fn a_record() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Int)
type Point = { x: Nat, y: Nat }

def swap (p: Point): Point := { x = p.y, y = p.x }

def main(): {IO} () :=
  let p := swap { x = 1, y = 2 }
  IO.print (Nat.toText p.x)
"#));
}

#[test]
fn an_effectful_main_with_io() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Int)
def greet (name: Text): {IO} () := IO.print ("hello " ++ name)

def main(): {IO} () :=
  match IO.readLine() with
    | Some name => greet name
    | None => IO.print "nobody"
"#));
}

#[test]
fn text_and_int_natives() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Int)
def signed (t: Text): Int :=
  match Text.toInt t with
    | Some n => n * -3 + 7
    | None => 0

def main(): {IO} () :=
  let parts := Text.splitList "12,-5,x" ','
  IO.print (Text.join (parts.map (t => Int.toText (signed t))) ' ')
  IO.print (if Text.length "abc" == 3 && "a" < "b" then "yes" else "no")
"#));
}

/// `==` and `<` on each type with native values.
#[test]
fn comparisons() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Int)
def nats (a: Nat) (b: Nat): Bool := a == b || a < b
def ints (a: Int) (b: Int): Bool := a == b || a < b
def chars (a: Char) (b: Char): Bool := a == b
def texts (a: Text) (b: Text): Bool := a == b

def main(): {IO} () :=
  if nats 1 2 && ints 3 (-4) && chars 'a' 'b' && texts "x" "y" then IO.print "yes" else ()
"#));
}

#[test]
fn a_local_def() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Int)
def sumTo (n: Nat): Nat :=
  def go: Nat -> Nat -> Nat
    | 0, acc => acc
    | Succ k, acc => go k (acc + k + 1)
  go n 0

def main(): {IO} () := IO.print (Nat.toText (sumTo 10))
"#));
}

#[test]
fn a_lambda_capturing_variables() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Int)
def scale (a: Nat) (b: Nat) (xs: List Nat): List Nat := xs.map (x => a * x + b)

-- The fold is in a pure function: an unannotated lambda inside `main`'s
-- `{IO}` takes the ambient row, so `foldLeft` there would be called at `{IO}`.
def total (k: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc + x + k)

def main(): {IO} () :=
  let k := 3
  IO.print (Nat.toText (total k (scale k 1 [1, 2])))
"#));
}

/// The text of function `name` in `ir`, up to the next definition.
fn function<'a>(ir: &'a str, name: &str) -> &'a str {
    ir.split("\nfn ")
        .find(|f| f.starts_with(name) && f[name.len()..].starts_with('('))
        .unwrap_or_else(|| panic!("no function {name}:\n{ir}"))
}

/// The name of the first function called in `text` whose name starts with
/// `prefix`.
fn callee<'a>(text: &'a str, prefix: &str) -> &'a str {
    let at = text
        .find(prefix)
        .unwrap_or_else(|| panic!("no call of {prefix}:\n{text}"));
    let name = &text[at..];
    &name[..name.find('(').expect("a call")]
}

/// A `main` reading a number `k` from the input, so that nothing is
/// specialised on it as a constant, then printing `body`.
fn with_k(defs: &str, body: &str) -> String {
    format!(
        r#"
import Std (Nat, Text, List)
{defs}

def main(): {{IO}} () :=
  let k := match IO.readLine() with
    | Some line => line.length
    | None => 0
  IO.print (Nat.toText ({body}))
"#
    )
}

/// A recursive function given a lambda that captures a variable gets a copy
/// with the lambda's body in place of each apply, and the captured variable
/// as a parameter: no closure is built and none applied (SW-2135, Lean's
/// `specialize`).
#[test]
fn a_capturing_lambda_is_specialised_with_its_captures_as_parameters() {
    let ir = ir(&with_k(
        "def total (k: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc + x * k)",
        "total k [1, 2, 3]",
    ));
    let total = function(&ir, "Main.total");
    assert!(
        total.contains("Std.List.foldLeft[empty][") && !total.contains('λ'),
        "{total}"
    );
    let name = callee(total, "Std.List.foldLeft[empty][");
    let copy = function(&ir, name);
    assert!(copy[name.len()..].starts_with("(v0, v1, v2)"), "{copy}");
    assert!(
        !copy.contains("apply") && copy.contains("%Nat.mul"),
        "{copy}"
    );
}

/// What the optimiser inlined or replaced by a copy is not left in the
/// program: `Main.total` is inlined into `main`, and every function still
/// listed is named somewhere else in the IR, by a call or the entry
/// (SW-7383).
#[test]
fn a_function_nothing_reaches_is_dropped() {
    let source = with_k(
        "def total (k: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc + x * k)",
        "total k [1, 2, 3]",
    );
    let kept = ir(&source);
    assert!(kept.contains("fn Main.total("), "{kept}");
    let ir = ir_pruned(&source);
    assert!(!ir.contains("fn Main.total("), "{ir}");
    let text = format!("\n{ir}");
    let chunks: Vec<&str> = text.split("\nfn ").skip(1).collect();
    let named = |text: &str, name: &str| {
        text.match_indices(name).any(|(at, _)| {
            !text[at + name.len()..].starts_with(|c: char| c.is_alphanumeric() || "_.[".contains(c))
        })
    };
    for (i, chunk) in chunks.iter().enumerate() {
        let name = &chunk[..chunk.find('(').expect("a parameter list")];
        let elsewhere = (chunks.iter().enumerate())
            .filter(|(j, _)| *j != i)
            .any(|(_, other)| named(other, name))
            || named(text.split("\nentry ").nth(1).unwrap_or(""), name);
        assert!(elsewhere, "nothing names {name}:\n{ir}");
    }
    // The same program with the pass off has functions nothing names.
    let unreached = |ir: &str| {
        let text = format!("\n{ir}");
        let chunks: Vec<&str> = text.split("\nfn ").skip(1).collect();
        chunks.iter().enumerate().any(|(i, chunk)| {
            let name = &chunk[..chunk.find('(').expect("a parameter list")];
            !(chunks.iter().enumerate())
                .filter(|(j, _)| *j != i)
                .any(|(_, other)| named(other, name))
        })
    };
    assert!(unreached(&kept), "{kept}");
}

/// `Parse.nat` reads its digits in one pass, `Parse.digitRun`: no list of
/// digits is spanned off the input, and the only length taken is the
/// input's, for the start state, not the digits' (SW-7404). The failure
/// path's own list work (`State.failure`) is still in `number`.
#[test]
fn nat_reads_its_digits_without_a_list() {
    let ir = ir_pruned(&with_k(
        "import Std (Parse)\n\
         def number (input: List Char): Nat := match Parse.run input Parse.nat with\n\
         \x20 | Ok n => n\n\
         \x20 | Err _ => 0",
        "number (Nat.toText k).toList",
    ));
    assert!(!ir.contains("Std.List.spanOnto"), "{ir}");
    let number = function(&ir, "Main.number");
    assert!(number.contains("Std.Parse.digitRun("), "{number}");
    assert_eq!(
        number.matches("Std.List.lengthOnto(").count(),
        1,
        "{number}"
    );
}

/// `Parse.natDigits` reads its digits as `Parse.nat` does, in one pass of
/// `Parse.digitRun`, and checks their count from it: no list of digits is
/// spanned off the input or counted (SW-7409).
#[test]
fn nat_digits_reads_its_digits_without_a_list() {
    let ir = ir_pruned(&with_k(
        "import Std (Parse)\n\
         def number (input: List Char): Nat := match Parse.run input (() => Parse.natDigits 1 3) with\n\
         \x20 | Ok n => n\n\
         \x20 | Err _ => 0",
        "number (Nat.toText k).toList",
    ));
    assert!(!ir.contains("Std.List.spanOnto"), "{ir}");
    let number = function(&ir, "Main.number");
    assert!(number.contains("Std.Parse.digitRun("), "{number}");
    assert_eq!(
        number.matches("Std.List.lengthOnto(").count(),
        1,
        "{number}"
    );
}

/// A text literal's characters are a constant, not built on every call,
/// and a record holding characters and a known comparison, as
/// `Parse.Literal` does, gives up the comparison: both `stripPrefixBy`
/// calls go to a copy that compares directly, whether the characters are
/// the literal's or computed at run time (SW-7388).
#[test]
fn a_literal_and_its_comparison_are_known() {
    let ir = ir_pruned(&with_k(
        "type Lit = { items: List Char, same: Char → Char → Bool }\n\
         def strip (input: List Char) (lit: Lit): Nat := match List.stripPrefixBy input lit.items lit.same with\n\
         \x20 | Some rest => rest.length\n\
         \x20 | None => 0\n\
         def total (k: Nat) (input: List Char): Nat :=\n\
         \x20 strip input { items = \"ab\".toList, same = Text.sameChar }\n\
         \x20   + strip input { items = (Nat.toText k).toList, same = Text.sameChar }",
        "total k ['a', 'b', 'c']",
    ));
    // The literal's characters are compared in place
    // (`a_short_literal_list_is_unrolled`), never made from the text.
    assert!(
        ir.contains("%Nat.equal(98") && !ir.contains("%TextToList(\"ab\")"),
        "{ir}"
    );
    assert!(!ir.contains("Std.List.stripPrefixBy("), "{ir}");
    let copy = function(&ir, callee(&ir, "Std.List.stripPrefixBy["));
    assert!(!copy.contains("apply"), "{copy}");
    // And the text of those characters is the literal again.
    let ir = ir_pruned(&with_k(
        "def twice (k: Nat): Nat := \"${k}${Text.fromList \"hé\".toList}\".length",
        "twice k",
    ));
    assert!(!ir.contains("%TextFromList"), "{ir}");
}

/// `Int` arithmetic and comparisons on literals are folded the way the
/// runtime computes them: `4 - 5` is `-1`, `2 * 3` is `6`, and comparisons
/// whose operands are literals become constants (SW-7410).
#[test]
fn int_literals_are_folded() {
    let ir = ir_pruned(
        r#"
import Std (Nat, Text, Int)

def compute (k: Int): Int := k + (4 - 5) + (2 * 3)

def leq (a: Int) (b: Int): Bool := a <= b
def less (a: Int) (b: Int): Bool := a < b
def same (a: Int) (b: Int): Bool := a == b

def checks (k: Int): Int :=
  if leq 4 5 && less 2 5 && same 7 7 then k else -k

def main(): {IO} () :=
  let k := match IO.readLine() with
    | Some line => match Text.toInt line with
      | Some n => n
      | None => 0
    | None => 0
  IO.print (Int.toText (checks (compute k)))
"#,
    );
    assert!(!ir.contains("%IntSub(int("), "{ir}");
    assert!(!ir.contains("%IntMul(int("), "{ir}");
    assert!(!ir.contains("%IntLeq(int("), "{ir}");
    assert!(!ir.contains("%IntLess(int("), "{ir}");
    assert!(!ir.contains("%IntEqual(int("), "{ir}");
    assert!(ir.contains("int(-1)") && ir.contains("int(6)"), "{ir}");
}

/// A text literal's length is its number of characters (Unicode scalar
/// values), folded to a `Nat` literal (SW-7406).
#[test]
fn text_length_of_a_literal_is_folded() {
    let ir = ir_pruned(&with_k(
        "def lengthOfHello (k: Nat): Nat := \"héllo\".length + k",
        "lengthOfHello k",
    ));
    assert!(!ir.contains("%TextLength(\""), "{ir}");
    assert!(ir.contains("%Nat.add(5, v"), "{ir}");
}

/// A short character list literal is a known constructor (its first
/// character and a literal of the rest), so a recursive function over it
/// is unrolled: `lengthOnto` of `"mul("` is the number 4, and
/// `stripPrefixBy` compares the characters in straight-line code with no
/// call taking the literal. A literal past the cap stays a loop.
#[test]
fn a_short_literal_list_is_unrolled() {
    let ir = ir_pruned(&with_k(
        "def strip (input: List Char) (word: List Char): Nat := match input.stripPrefixBy word Text.sameChar with\n\
         \x20 | Some rest => rest.length + word.length\n\
         \x20 | None => 0\n\
         def total (k: Nat) (input: List Char): Nat :=\n\
         \x20 strip input \"mul(\".toList + strip input \"abcdefgh\".toList",
        "total k ['m', 'u', 'l', '(']",
    ));
    assert!(!ir.contains("chars\"mul(\")"), "{ir}");
    assert!(!ir.contains("(chars\"ul(\")"), "{ir}");
    assert!(ir.contains("chars\"abcdefgh\""), "{ir}");
}

/// `pick`'s words past the first (`("don't()", Off)`) are records of
/// constants in the chain `List.find`'s twin is unrolled over: the copy
/// knows each, so the word's characters are a literal it matches in
/// straight-line code, not a list made from the text on every try
/// (SW-7399).
#[test]
fn a_records_text_in_an_unrolled_chain_is_known() {
    let ir = ir_pruned(
        r#"
import Std (Nat, Text, List, Parse, Fail)
import Std.Parse (findAll, pick)

type Switch = | On | Off

def switch(): {Parse Char} Switch := pick [("do()", On), ("don't()", Off)]

def count (switches: List Switch): Nat := switches.foldLeft 0 (n s => match s with
  | On => n + 1
  | Off => n + 10)

def main(): {IO, Fail} () :=
  let switches := Parse.all IO.readAll() (() => findAll switch)
  IO.print "${count switches}"
"#,
    );
    let copy = ir
        .split("\nfn ")
        .find(|f| f.starts_with("Std.List.find[") && f.contains("Std.Parse.pick."))
        .unwrap_or_else(|| panic!("no copy of find calling pick's lambda:\n{ir}"));
    let pick = function(&ir, callee(copy, "Std.Parse.pick."));
    assert!(!pick.contains("%TextToList"), "{pick}");
    assert!(pick.contains("%Nat.equal(100"), "{pick}");
}

/// A call whose every argument is known data, as `map .fst` of a literal
/// list of pairs is in `pick`'s failure note, is a constant made at
/// compile time: the loop neither builds the pairs nor maps them
/// (SW-7421).
#[test]
fn a_call_on_a_literal_list_is_a_constant() {
    let ir = ir_pruned(&with_k(
        "type Kind = | On | Off\n\
         def firsts (xs: List (Text, Kind)): List Text := xs.map .fst\n\
         def loop (k: Nat) (acc: Nat): Nat := match k with\n\
         \x20 | 0 => acc\n\
         \x20 | Succ j => loop j (acc + (firsts [(\"do()\", On), (\"don't()\", Off)]).length)",
        "loop k 0",
    ));
    let body = function(&ir, "Main.loop");
    assert!(!body.contains("Std.List.map"), "{ir}");
    assert!(!body.contains("MkPair("), "{ir}");
}

/// A constructor a loop builds from constants alone, directly or through a
/// `let`, is a constant loaded on each turn, not built (SW-7433); one with
/// a variable field is still built.
#[test]
fn closed_data_built_in_a_body_is_a_constant() {
    let ir = ir_pruned(&with_k(
        "type Kind = | On | Off\n\
         def loop (k: Nat) (acc: List (Option (Text, Kind))): List (Option (Text, Kind)) := match k with\n\
         \x20 | 0 => acc\n\
         \x20 | Succ j =>\n\
         \x20   let p := (\"do()\", On)\n\
         \x20   loop j [Some p, Some (\"don't()\", Off), Some (Nat.toText j, On), ..acc]",
        "(loop k []).length",
    ));
    let body = function(&ir, "Main.loop")
        .split("\nconst ")
        .next()
        .expect("a body");
    assert!(!body.contains("MkPair(\""), "{ir}");
    assert!(
        !body.contains("Some(v"),
        "a shared pair's `Some` is shared too: {ir}"
    );
    assert!(body.contains("MkPair(%NatToText"), "{ir}");
    assert!(ir.contains("= Some(Main.loop.%"), "{ir}");
}

/// A call whose value would be larger than `FOLD_SIZE` stays a call:
/// `octupled` of seven numbers is a list of 56, kept for the whole run if
/// it were a constant. `doubled`'s 14 is folded (SW-7421).
#[test]
fn a_large_value_is_not_folded() {
    let program = |name: &str, copies: usize| {
        let x = vec!["x"; copies].join(", ");
        with_k(
            &format!(
                "def {name}: List Nat -> List Nat\n\
                 \x20 | [] => []\n\
                 \x20 | [x, ..rest] => [{x}, ..{name} rest]\n\
                 def loop (k: Nat) (acc: Nat): Nat := match k with\n\
                 \x20 | 0 => acc\n\
                 \x20 | Succ j => loop j (acc + ({name} [1, 2, 3, 4, 5, 6, 7]).length)"
            ),
            "loop k 0",
        )
    };
    // A folded call reads a constant named after the function
    // (`Main.doubled.%57`), not a call of it or of a copy.
    let calls = |body: &str, name: &str| {
        body.contains(&format!("{name}(")) || body.contains(&format!("{name}["))
    };
    let small = ir_pruned(&program("doubled", 2));
    assert!(
        !calls(function(&small, "Main.loop"), "Main.doubled"),
        "{small}"
    );
    let large = ir_pruned(&program("octupled", 8));
    assert!(
        calls(function(&large, "Main.loop"), "Main.octupled"),
        "{large}"
    );
}

/// A literal's characters are a constant list only up to
/// `CHARS_LITERAL_CAP`: one character over, the conversion stays at run
/// time (SW-7395). Both give the same output.
#[test]
fn a_long_literal_is_converted_at_run_time() {
    let at = "a".repeat(stitchwort_rt::opt::CHARS_LITERAL_CAP);
    let over = "a".repeat(stitchwort_rt::opt::CHARS_LITERAL_CAP + 1);
    let program = |lit: &str| {
        with_k(
            &format!("def total (k: Nat): Nat := \"{lit}\".toList.length + k"),
            "total k",
        )
    };
    let ir_at = ir_pruned(&program(&at));
    assert!(ir_at.contains("chars\""), "at the cap: not a constant list");
    assert!(!ir_at.contains("%TextToList"), "at the cap");
    let ir_over = ir_pruned(&program(&over));
    assert!(
        ir_over.contains("%TextToList("),
        "over the cap: a conversion"
    );
    assert!(!ir_over.contains("chars\""), "over the cap: not a constant");
    // The tests, run on the IR, agree with the evaluator either way.
    for (what, lit) in [("at", &at), ("over", &over)] {
        let source = format!(
            "import Std (Nat, Text, List)\n\
             test \"{what} the cap\" := \"{lit}\".toList.length == {} && Text.fromList \"{lit}\".toList == \"{lit}\"\n",
            lit.len()
        );
        with_stack(STACK, || {
            let mut session = Session::for_stack(STACK);
            session
                .load("test.sw", &source)
                .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
            assert_eq!(lower_everything(&session, what).ran, 1);
        });
    }
}

/// A partial application of a function to a variable is specialised the
/// same way: the copy calls the function, with the variable passed on.
#[test]
fn a_partial_application_is_specialised() {
    let ir = ir(&with_k(
        "def step (k: Nat) (acc: Nat) (x: Nat): Nat := if x < k then acc + x else acc * 2 + x * k + 1\n\
         def total (k: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (step k)",
        "total k [1, 2, 3]",
    ));
    let total = function(&ir, "Main.total");
    assert!(
        total.contains("Std.List.foldLeft[empty][") && !total.contains("Main.step"),
        "{total}"
    );
    let copy = function(&ir, callee(total, "Std.List.foldLeft[empty]["));
    assert!(!copy.contains("apply"), "{copy}");
}

/// A record of functions built from a variable, as an instance dictionary
/// is, is specialised on: the copy takes the record apart where it's known
/// and calls its methods directly.
#[test]
fn a_dictionary_built_from_a_variable_is_specialised() {
    let ir = ir(&with_k(
        "type Ops = { keep: Nat → Bool, weigh: Nat → Nat }\n\
         def weighed (ops: Ops): List Nat → Nat\n\
         \x20 | [] => 0\n\
         \x20 | [x, ..rest] => (if ops.keep x then ops.weigh x else 0) + weighed ops rest\n\
         def total (k: Nat) (xs: List Nat): Nat := weighed { keep = (x => x < k), weigh = (x => x * k + 1) } xs",
        "total k [1, 2, 3]",
    ));
    let total = function(&ir, "Main.total");
    assert!(
        total.contains("Main.weighed[") && !total.contains('λ'),
        "{total}"
    );
    let copy = function(&ir, callee(total, "Main.weighed["));
    assert!(!copy.contains("apply"), "{copy}");
}

/// A function too big to copy (over `COPY_SIZE`), taking a function
/// argument: given a closure, it gets the closure built, so a copy that
/// passes its function argument on to it rebuilds the closure on every
/// call. (Smaller, as [`SMALL_BIG`], it is copied for the closure itself.)
const BIG: &str = "def big (h: Nat → Nat) (x: Nat): Nat :=
  let a := h x
  let b := h (x + 1)
  let c := h (x + 2)
  if a < 10 then a * b + c * 3 - 1 else if b < 20 then b * c + a else if c < 30 then c * 7 + a * b - 2 else if a + b < 50 then (a + b) * (b + c) * (c + a) else if a * b > 1000 then a * b * c + h (a + b + c) else h (a * 3) + h (b * 5) + h (c * 7) + h (a * 11) + h (b * 13) + h (c * 17) + h (a + 19) + h (b + 23) + h (c + 29) + h (a * b + 31) + h (b * c + 37) + h (c * a + 41) + h (a * b * c + 43) + h (a + b + c + 47) + h (a * 53 + b) + h (a * 59 + b) + h (a * 61 + b) + h (a * 67 + b) + h (a * 71 + b) + h (a * 73 + b) + h (a * 79 + b) + h (a * 83 + b) + h (a * 89 + b) + h (a * 97 + b) + h (b * 101 + c) + h (b * 103 + c) + h (b * 105 + c) + h (b * 107 + c) + h (b * 109 + c) + h (b * 111 + c) + h (b * 113 + c) + h (b * 115 + c) + h (b * 117 + c) + h (b * 119 + c) + h (b * 121 + c) + h (b * 123 + c) + h (b * 125 + c) + h (b * 127 + c) + h (b * 129 + c) + h (b * 131 + c) + h (b * 133 + c) + h (b * 135 + c) + h (b * 137 + c) + h (b * 139 + c) + a * b * c * 11 + 1";

/// [`BIG`] as it was before SW-6662: small enough to copy. Its `a * b >
/// 1000` branch passes two closures capturing `h` to `Decidable.elim`;
/// these are nested function values now, applied where they're made, so
/// its copy for a closure builds nothing.
const SMALL_BIG: &str = "def big (h: Nat → Nat) (x: Nat): Nat :=
  let a := h x
  let b := h (x + 1)
  let c := h (x + 2)
  if a < 10 then a * b + c * 3 - 1 else if b < 20 then b * c + a else if c < 30 then c * 7 + a * b - 2 else if a + b < 50 then (a + b) * (b + c) * (c + a) else if a * b > 1000 then a * b * c + h (a + b + c) else h (a * 3) + h (b * 5) + h (c * 7) + a * b * c * 11 + 1";

/// With a helper that can be copied for the closure, the loop's copy for
/// the closure and the known function together is accepted: neither copy
/// builds a closure or applies one (SW-6662 review, M2).
#[test]
fn a_closure_passed_to_a_copyable_helper_is_copied_for_throughout() {
    let ir = ir(&with_k(
        &format!(
            "def less (a: Nat) (b: Nat): Bool := a < b\n{SMALL_BIG}\n\
             def g (f: Nat → Nat → Bool) (h: Nat → Nat) (acc: Nat): List Nat → Nat\n\
             \x20 | [] => acc\n\
             \x20 | [x, ..r] => if f x acc then g f h (acc + big h x) r else g f h (acc * 2 + 1) r\n\
             def run (k: Nat) (xs: List Nat): Nat := g less (x => x + k) 0 xs"
        ),
        "run k [1, 2, 3, 50, 4]",
    ));
    let run = function(&ir, "Main.run");
    assert!(run.contains("Main.g[") && !run.contains('λ'), "{run}");
    let copy = function(&ir, callee(run, "Main.g["));
    assert!(!copy.contains("apply") && !copy.contains('λ'), "{copy}");
    let big = function(&ir, callee(copy, "Main.big["));
    // (The last function printed runs on into the entry.)
    let big = big.split("\nentry").next().expect("a function");
    assert!(!big.contains("apply") && !big.contains('λ'), "{big}");
}

/// The functions of `ir` whose name starts with one of `names`, each
/// checked to apply no function value and build none, and to read no
/// method from a dictionary.
fn assert_direct(ir: &str, names: &[&str]) {
    let mut found = 0;
    for f in ir.split("\nfn ") {
        let f = f.split("\nconst ").next().expect("a function");
        let f = f.split("\nentry").next().expect("a function");
        if names.iter().any(|n| f.starts_with(n)) {
            found += 1;
            for no in ["apply", "λ", "pap ", "(record)"] {
                assert!(!f.contains(no), "`{no}` in {f}");
            }
        }
    }
    assert!(found > 0, "none of {names:?} in {ir}");
}

/// The definitions of a fold that keeps the entry whose key `f` gives is
/// smallest, with that key, so that `f` is called once an entry; `step` is
/// the body of its step, which reads `f`, `best`, `key` and `value`.
fn smallest(step: &str) -> String {
    format!(
        "def step [auto bOrd: Ord b] (f: k → v → b) (best: ((k, v), b)) (key: k) (value: v): ((k, v), b) :=\n\
         {step}\n\
         def smallest [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): Option (k, v) := match m.min with\n\
         \x20 | None => None\n\
         \x20 | Some (key, value) => Some (m.foldLeft ((key, value), f key value) (step f)).fst\n\
         def keyOf (found: Option (Nat, Nat)): Nat := match found with\n\
         \x20 | None => 0\n\
         \x20 | Some (key, _) => key\n\
         def table (k: Nat): Map Nat Nat := [(k, 3), (k + 1, 2), (k + 2, 9)].toMap"
    )
}

/// [`with_k`] with `Map` imported too.
fn with_map(defs: &str, body: &str) -> String {
    with_k(defs, body).replacen("Text, List)", "Text, List, Map)", 1)
}

/// The two natural ways to write that step: a `let` before a `match` on the
/// comparison, and one before a `match` on the accumulator. The second
/// `match` is a function of its own.
const STEPS: [&str; 2] = [
    "\x20 let score := f key value\n\
     \x20 match Ord.compare best.snd score with\n\
     \x20   | Greater => ((key, value), score)\n\
     \x20   | _ => best",
    "\x20 let score := f key value\n\
     \x20 match best with\n\
     \x20   | (_, old) => match Ord.compare old score with\n\
     \x20     | Greater => ((key, value), score)\n\
     \x20     | _ => best",
];

/// A fold step with a `let` before its `match` is copied for the function
/// and the order it is given, though the function using them binds the
/// partial application by a `let`, its `match` is a function of its own
/// given variables it doesn't read, and its order is a record built from
/// others (SW-7513).
#[test]
fn a_fold_step_with_a_let_before_its_match_is_copied_for_its_function_and_order() {
    for step in STEPS {
        for key in ["value * k + key", "(value * k, key + k)"] {
            let ir = ir_pruned(&with_map(
                &smallest(step),
                &format!("keyOf (smallest (table k) (key value => {key}))"),
            ));
            assert_direct(
                &ir,
                &["Std.Map.Tree.foldLeft", "Main.step", "Main.smallest"],
            );
        }
    }
}

/// So too where the accumulator is a triple: the step's `match` is given
/// the function and the order, and reads neither. A copy that built them
/// each round to pass would be refused (SW-7513).
#[test]
fn a_fold_step_whose_match_does_not_read_its_function_is_copied() {
    let defs = "def step [auto bOrd: Ord b] (f: k → v → b) (best: (k, v, b)) (key: k) (value: v): (k, v, b) :=\n\
         \x20 let score := f key value\n\
         \x20 match best with\n\
         \x20   | (_, _, old) => match Ord.compare score old with\n\
         \x20     | Less => (key, value, score)\n\
         \x20     | _ => best\n\
         def smallest [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): Option k := match m.min with\n\
         \x20 | None => None\n\
         \x20 | Some (key, value) => Some (m.foldLeft (key, value, f key value) (step f)).fst\n\
         def keyOf (found: Option Nat): Nat := match found with\n\
         \x20 | None => 0\n\
         \x20 | Some key => key\n\
         def table (k: Nat): Map Nat Nat := [(k, 3), (k + 1, 2), (k + 2, 9)].toMap";
    for key in ["value * k + key", "(value * k, key + k)"] {
        let ir = ir_pruned(&with_map(
            defs,
            &format!("keyOf (smallest (table k) (key value => {key}))"),
        ));
        assert_direct(
            &ir,
            &["Std.Map.Tree.foldLeft", "Main.step", "Main.smallest"],
        );
    }
}

/// An order built where a loop is called, that the loop's step never
/// reads, isn't built: it is bound before the call, and the loop copied
/// without it (SW-7513).
#[test]
fn a_built_order_a_step_does_not_read_is_not_built() {
    let ir = ir_pruned(&with_k(
        "def step [auto bOrd: Ord b] (f: Nat → Nat) (g: Nat → Nat → Nat) (key: Nat → b) (acc: (Nat, Nat)) (x: Nat): (Nat, Nat) :=\n\
         \x20 match acc with\n\
         \x20   | (a, c) => match c % 4 with\n\
         \x20     | 0 =>\n\
         \x20       let y := a * 6 % 1009\n\
         \x20       (x % 1013, (x + y) % 1019)\n\
         \x20     | 1 => ((c + x) * 4 % 1009 % 1013, (a + x) % 1019)\n\
         \x20     | _ => (a % 1013, c * 6 % 1009 % 1019)\n\
         def run (k: Nat): Nat :=\n\
         \x20 ((List.range 0 60).foldLeft (1, 2) (step (i => i * k + 1) (i j => i + j * 4) (i => (i % k, i % 3)))).fst",
        "run k + run (k + 1)",
    ));
    assert_direct(&ir, &["Std.List.foldLeft", "Main.step", "Main.run"]);
}

/// 70 folds ordered by a pair, each copied for its function and then for the
/// order, leave `List.foldLeft` a copy for a loop after them, though a
/// function may have 64: the first copy of each, replaced by the second,
/// doesn't count, and those for an order built there are counted apart
/// (SW-7513).
#[test]
fn a_copy_replaced_by_a_copy_of_it_leaves_its_place() {
    let folds: String = (0..70)
        .map(|i| {
            format!(
                "def once{i} (k: Nat) (xs: List Nat): Nat := (xs.foldLeft (0, (k, k)) (step (p => (p * k % {}, p)))).fst\n",
                i + 2
            )
        })
        .collect();
    let calls: Vec<String> = (0..70).map(|i| format!("once{i} k xs")).collect();
    let ir = ir_pruned(&with_k(
        &format!(
            "def step [auto bOrd: Ord b] (f: a → b) (best: (a, b)) (x: a): (a, b) :=\n\
             \x20 let score := f x\n\
             \x20 match best with\n\
             \x20   | (_, old) => match Ord.compare score old with\n\
             \x20     | Less => (x, score)\n\
             \x20     | _ => best\n\
             {folds}\
             def late (k: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (acc x => (acc * k + x) % 1000003)\n\
             def all (k: Nat) (xs: List Nat): Nat := late k xs + {}",
            calls.join(" + ")
        ),
        "all k (List.range 0 k)",
    ));
    assert_direct(
        &ir,
        &["Main.once", "Main.late", "Main.all", "Std.List.foldLeft"],
    );
}

/// An argument the function called never reads is left out only where
/// making it does no more than read and build: a call is still made, so
/// that a program stops at a step or frame limit where it did, and so is a
/// constant that takes work to compute (SW-7513).
#[test]
fn an_unread_argument_that_computes_is_kept() {
    let ir = ir_pruned(&with_k(
        "def slow (n: Nat): Nat := match n with\n\
         \x20 | Zero => 1\n\
         \x20 | Succ m => slow m + 1\n\
         def ignore (unused: Nat) (n: Nat): Nat := match n with\n\
         \x20 | Zero => 7\n\
         \x20 | Succ m => ignore m m\n\
         def table: Nat := slow 300\n\
         def data: (Nat, Nat) := (3, 4)\n\
         def skip (unused: a) (n: Nat): Nat := match n with\n\
         \x20 | Zero => 7\n\
         \x20 | Succ m => skip (m, n) m\n\
         def total (n: Nat): Nat := match n with\n\
         \x20 | Zero => 0\n\
         \x20 | Succ m => ignore (slow m) m + skip (table, m) m + skip (data, m) m + total m",
        "total k",
    ));
    let total = ir.split("\nfn ").filter(|f| f.starts_with("Main.total"));
    assert!(total.clone().count() > 0, "{ir}");
    assert!(ir.contains("Main.ignore(erased, "), "{ir}");
    assert!(total.clone().any(|f| f.contains("Main.slow(")), "{ir}");
    assert!(total.clone().any(|f| f.contains("Main.table")), "{ir}");
    assert!(!total.clone().any(|f| f.contains("Main.data")), "{ir}");
}

/// So too where the step is partly applied where the order of its keys, a
/// record built from others, is known only there: the record is bound
/// first, and the loop copied for it (SW-7513).
#[test]
fn a_step_partly_applied_to_a_built_order_is_copied_for_it() {
    for step in STEPS {
        let ir = ir_pruned(&with_map(
            &smallest(step),
            "((table k).foldLeft ((0, 0), (k * 9, 0)) (step (key value => (value * k, key + k)))).fst.fst",
        ));
        assert_direct(&ir, &["Std.Map.Tree.foldLeft", "Main.step"]);
    }
}

/// A step whose accumulator is the best entry so far, in an `Option`,
/// applies `f` itself, twice, rather than passing it on; the loop copied for
/// `f` still copies the step for it (SW-7512).
#[test]
fn a_step_applying_its_function_itself_is_copied_with_its_loop() {
    for key in ["value * k + key", "(value * k, key + k)"] {
        let ir = ir_pruned(&with_map(
            "def step [auto bOrd: Ord b] (f: k → v → b) (best: Option (k, v)) (key: k) (value: v): Option (k, v) :=\n\
             \x20 match best with\n\
             \x20   | None => Some (key, value)\n\
             \x20   | Some (bestKey, bestValue) => match Ord.compare (f bestKey bestValue) (f key value) with\n\
             \x20     | Greater => Some (key, value)\n\
             \x20     | _ => best\n\
             def smallest [auto bOrd: Ord b] (m: Map k v [ord := o]) (f: k → v → b): Option (k, v) :=\n\
             \x20 m.foldLeft None (step f)",
            &format!(
                "match smallest ([(k, 3), (k + 1, 2)].toMap) (key value => {key}) with | None => 0 | Some (key, _) => key"
            ),
        ));
        assert_direct(&ir, &["Std.Map.Tree.foldLeft", "Main.step"]);
    }
}

/// A `decreasing` definition whose `match` before a recursive call is a
/// function of its own is a loop of direct calls: its step and that function
/// are copied for the closure that calls it again. The step's copy applies
/// more than the step does as written, having inlined what reads a function
/// out of a record; it is used all the same (SW-7500).
#[test]
fn a_match_before_a_decreasing_call_calls_back_directly() {
    let ir = ir_pruned(&with_k(
        "type Cave = { after: Nat → List (Nat, Nat) }\n\
         def Cave.near (cave: Cave) (i: Nat): List (Nat, Nat) := cave.after i\n\
         def relax: (edges: List (Nat, Nat)) → (cost total: Nat) → (Nat, Nat)\n\
         \x20 | [], cost, total => (cost, total)\n\
         \x20 | [(i, weight), ..rest], cost, total => relax rest (cost + i) (total + weight * cost)\n\
         def walk (cave: Cave) (cost total n: Nat): Nat\n\
         \x20   decreasing n\n\
         :=\n\
         \x20 match n with\n\
         \x20   | Zero => total\n\
         \x20   | Succ k =>\n\
         \x20     if total % 7 == 3 then walk cave (cost + total * 5) (total + k) k [decreasing := arithmetic]\n\
         \x20     else\n\
         \x20       match relax (cave.near k) cost total with\n\
         \x20         | (nearer, more) => walk cave (nearer % 1000) (more % 1000) k [decreasing := arithmetic]",
        "walk { after = i => [(i, k), (i + 1, 2)] } 1 2 (k + 300)",
    ));
    let walks: Vec<&str> = (ir.split("\nfn ").filter(|f| f.starts_with("Main.walk"))).collect();
    assert!(walks.len() >= 2, "{ir}");
    for walk in walks {
        let walk = walk.split("\nentry").next().expect("a function");
        assert!(!walk.contains("apply") && !walk.contains('λ'), "{walk}");
    }
}

/// A copy for a closure that would build it on every round is refused, and
/// the copy for the known function beside it is still made, as it was
/// before closures were copied for: its comparisons are direct.
#[test]
fn a_refused_closure_copy_keeps_the_copy_for_a_known_function() {
    let ir = ir(&with_k(
        &format!(
            "def less (a: Nat) (b: Nat): Bool := a < b\n{BIG}\n\
             def g (f: Nat → Nat → Bool) (h: Nat → Nat) (acc: Nat): List Nat → Nat\n\
             \x20 | [] => acc\n\
             \x20 | [x, ..r] => if f x acc then g f h (acc + big h x) r else g f h (acc * 2 + 1) r\n\
             def run (k: Nat) (xs: List Nat): Nat := g less (x => x + k) 0 xs"
        ),
        "run k [1, 2, 3, 50, 4]",
    ));
    let run = function(&ir, "Main.run");
    assert!(run.contains("Main.g[") && run.contains('λ'), "{run}");
    let name = callee(run, "Main.g[");
    let copy = function(&ir, name);
    assert!(
        !copy.contains("apply") && !copy.contains('λ') && copy.contains("%Nat.leq"),
        "{copy}"
    );
}

/// A record of known functions built where it's passed, to a loop that
/// hands it on to a function too big to copy, isn't copied for: the copy
/// would build the record on every round, where the original is given one.
#[test]
fn a_record_passed_on_is_not_rebuilt_in_a_loop() {
    let ir = ir(&with_k(
        &format!(
            "type Ops = {{ keep: Nat → Bool, weigh: Nat → Nat }}\n\
             def odd (x: Nat): Bool := x % 2 == 1\n\
             def triple (x: Nat): Nat := x * 3 + 1\n\
             def big (d: Ops) (x: Nat): Nat :=\n{}\n\
             def go (d: Ops) (xs: List Nat): Nat := match xs with\n\
             \x20 | [] => 0\n\
             \x20 | [x, ..r] => big d x + go d r\n\
             def run (xs: List Nat): Nat := go {{ keep = odd, weigh = triple }} xs",
            BIG.split_once(":=\n")
                .expect("a body")
                .1
                .replace("h (", "d.weigh (")
                .replace(":= h x", ":= d.weigh x")
        ),
        "run [1, 2, k, 50, 4]",
    ));
    // (A copy refused stays in the program, uncalled. A constant named
    // after a copy, `Main.go[2].%40`, isn't a use of it.)
    for f in ir.split("\nfn ").filter(|f| !f.starts_with("Main.go")) {
        let copied = f.match_indices("Main.go[").any(|(at, _)| {
            let rest = &f[at + 8..];
            let digits = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(0);
            digits > 0 && !rest[digits..].starts_with("].%")
        });
        assert!(!copied, "{f}");
    }
}

/// A function that doesn't recurse, given constant dictionaries it takes
/// apart and passes on, is copied for them (SW-6662): `Map.insertIn`'s
/// copy compares keys directly, as do the copies of the tree's loops it
/// calls.
#[test]
fn a_non_recursive_function_is_copied_for_constant_dictionaries() {
    let ir = ir(&with_k(
        "import Std (Map, Set)\n\
         def add (m: Map Nat (Set Nat)) (key: Nat) (x: Nat): Map Nat (Set Nat) := m.insertIn key x",
        "(add Map.empty k 3).size",
    ));
    let add = function(&ir, "Main.add");
    assert!(add.contains("Std.Map.insertIn["), "{add}");
    let copy = function(&ir, callee(add, "Std.Map.insertIn["));
    assert!(!copy.contains("apply"), "{copy}");
}

/// An instance built where it's used, as `Pair.instOrd` given `Nat`'s is
/// in a map insert: its methods are known, so the map's loop is copied
/// for them and compares through a copy of `Pair.compareWith` (or
/// inlined), and the instance isn't built at all (SW-6662).
#[test]
fn an_instance_built_where_it_is_used_is_seen_through() {
    let ir = ir(&with_k(
        "import Std (Map)\n\
         def push (m: Map (Nat, Nat) Nat) (x: Nat): Map (Nat, Nat) Nat := m.insert (x % 3, x) x",
        "(push Map.empty k).size",
    ));
    let push = function(&ir, "Main.push");
    assert!(
        !push.contains("apply") && !push.contains('λ') && !push.contains("pap "),
        "{push}"
    );
}

/// Derived equality of a record holding lists of lists of `Bool`: the
/// instance for the inner lists is built from `Bool`'s inside the outer
/// one's, under a `let`, and `Bool.instDecEq` is a constant naming
/// `Bool.decEq`. Both are seen through, so the loops compare elements
/// directly, with no closure built or applied (SW-6662).
#[test]
fn derived_equality_of_nested_lists_is_specialised() {
    let ir = ir(&with_k(
        "import Std (Bool)\n\
         type Board (a: Type) = { rows: List (List a), size: Nat }\n\
         type Lights = { board: Board Bool }\n\
         def same (x: Lights) (y: Lights): Bool := x == y",
        "if same { board = { rows = [[k == 0]], size = k } } { board = { rows = [[True]], size = 1 } } then 1 else 0",
    ));
    let same = function(&ir, "Main.Lights.%same");
    assert!(!same.contains('λ') && !same.contains("apply"), "{same}");
    let name = callee(same, "Std.List.decEq[");
    let outer = function(&ir, name);
    assert!(!outer.contains('λ') && !outer.contains("apply"), "{outer}");
    let body = &outer[name.len()..];
    let inner = body
        .match_indices("Std.List.decEq[")
        .map(|(at, _)| callee(&body[at..], "Std.List.decEq["))
        .find(|n| *n != name)
        .unwrap_or_else(|| panic!("no inner copy:\n{outer}"));
    let inner = function(&ir, inner);
    assert!(!inner.contains("apply"), "{inner}");
}

/// Applying a variable bound to a nested function value (here `keep`
/// partly applied to a closure) is tried and given up when it would build
/// the inner closure again. A try given up spends no fuel: the 90 calls
/// of `inc` after 60 such tries are all inlined, as they are without the
/// tries (SW-6662 review, M1).
#[test]
fn a_nested_apply_given_up_spends_no_fuel() {
    let tries = (1..=60)
        .map(|i| format!("(g (k + {i})).length"))
        .collect::<Vec<_>>()
        .join(" + ");
    let calls = (1..=90)
        .map(|i| format!("inc (k + {i})"))
        .collect::<Vec<_>>()
        .join(" + ");
    let ir = ir(&with_k(
        &format!(
            "def keep (f: Nat → Nat) (x: Nat): List (Nat → Nat) := if x == 0 then [f] else []\n\
             def inc (x: Nat): Nat := x * 3 + 1\n\
             def busy (k: Nat): Nat :=\n\
             \x20 let g := keep (y => y + k)\n\
             \x20 let a := {tries}\n\
             \x20 a + {calls}"
        ),
        "busy k",
    ));
    let busy = function(&ir, "Main.busy");
    assert!(busy.contains("apply"), "{busy}");
    assert!(!busy.contains("Main.inc("), "{busy}");
}

/// `Map.insertIn` called with `Nat` keys and with `Text` keys gets two
/// copies, one per pair of dictionaries (SW-6662 review).
#[test]
fn copies_for_different_dictionaries_are_different() {
    let ir = ir(&with_k(
        "import Std (Map, Set)\n\
         def addNat (m: Map Nat (Set Nat)) (key: Nat) (x: Nat): Map Nat (Set Nat) := m.insertIn key x\n\
         def addText (m: Map Text (Set Nat)) (key: Text) (x: Nat): Map Text (Set Nat) := m.insertIn key x",
        "(addNat Map.empty k 3).size + (addText Map.empty \"a\" k).size",
    ));
    let nat = callee(function(&ir, "Main.addNat"), "Std.Map.insertIn[");
    let text = callee(function(&ir, "Main.addText"), "Std.Map.insertIn[");
    assert_ne!(nat, text, "{ir}");
}

/// A constant that is a partial application is still read as the
/// constant, not built where it's used (SW-6662 review).
#[test]
fn a_constant_partial_application_is_read_as_the_constant() {
    let ir = ir(&with_k(
        "def add2: Nat → Nat := Nat.add 2\n\
         def total (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc + add2 x)",
        "total [k, 1, 2]",
    ));
    let built: Vec<&str> = ir
        .lines()
        .filter(|l| l.contains("pap Std.Nat.add") && !l.starts_with("const Main.add2 "))
        .collect();
    assert!(built.is_empty(), "{ir}");
    assert!(ir.matches("Main.add2").count() >= 2, "{ir}");
}

/// A record of closures built in one branch of an `if` has its closures
/// named where the record was, inside that branch: nothing is built on the
/// other path (SW-6662 review).
#[test]
fn a_record_of_closures_built_in_a_branch_stays_in_it() {
    let ir = ir(&with_k(
        "type Ops = { f: Nat → Nat, g: Nat → Nat }\n\
         def stash (o: Ops): List Ops := [o, o]\n\
         def pick (k: Nat): Nat := if k > 3 then (stash { f = (x => x + k), g = (x => x * k) }).length else 0",
        "pick k",
    ));
    let pick = function(&ir, "Main.pick");
    let at = pick.find("if ").unwrap_or_else(|| panic!("no if:\n{pick}"));
    assert!(
        !pick[..at].contains('λ') && pick[at..].contains('λ'),
        "{pick}"
    );
}

/// One function is copied at most 64 times; the calls past that call the
/// original with the closure, as before.
#[test]
fn copies_of_one_function_stop_at_the_budget() {
    let n = 70;
    let defs: String = (0..n)
        .map(|i| {
            format!(
                "def f{i} (k: Nat) (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc + x * k + {i})\n"
            )
        })
        .collect();
    let body = (0..n)
        .map(|i| format!("f{i} k [1, 2]"))
        .collect::<Vec<_>>()
        .join(" + ");
    let ir = ir(&with_k(&defs, &body));
    // Copies that lend have a limit of their own (`lend.rs`).
    let copies = ir
        .lines()
        .filter(|l| l.starts_with("fn Std.List.foldLeft[empty][") && !l.contains("[lend]"))
        .count();
    assert_eq!(copies, 64, "{ir}");
    let generic = (0..n)
        .filter(|i| function(&ir, &format!("Main.f{i}")).contains("Std.List.foldLeft[empty]("))
        .count();
    assert_eq!(generic, n - 64, "{ir}");
}

/// A definition with `decreasing` runs the recursion as written: its fuel,
/// the fuelled `%go` and the measure aren't part of the program
/// (docs/proposals/well-founded-recursion.md §6.5).
#[test]
fn decreasing_drops_the_fuel() {
    let ir = ir(r#"
import Std (Nat)
def gcd (a: Nat) (b: Nat): Nat
  decreasing b
:=
  if h: b = 0 then a else gcd b (a % b) [decreasing := Nat.modLess a b h]

def main(): {IO} () := IO.print (Nat.toText (gcd 12 18))
"#);
    assert!(ir.contains("gcd.%step"), "{ir}");
    assert!(!ir.contains("%go"), "the fuelled helper is lowered:\n{ir}");
}

/// The proof of a measure's decrease can be a parameter (`shrinks`): the
/// `[decreasing := shrinks x h]` at the recursive call applies an erased
/// variable, which is erased, not applied.
#[test]
fn decreasing_proof_parameter_is_not_applied() {
    let ir = ir(r#"
import Std (IO, Nat, Void)
def until (x: Nat) (step: Nat -> Nat) (measure: Nat -> Nat)
    (shrinks: (y: Nat) -> Not (step y = y) -> measure (step y) < measure y): Nat
  decreasing measure x
:=
  if h: step x = x then x else until (step x) step measure shrinks [decreasing := shrinks x h]

def main(): {IO} () := IO.print (Nat.toText (until 3 (n => n) (n => n) (y h => Void.impossible (h byComputing))))
"#);
    assert!(!ir.contains("apply erased"), "{ir}");
}

/// A function that recurses only inside a closure (accessibility as data,
/// `AccIntro (m => accFuel k m ..)`) isn't inlined at a call with a literal:
/// that unrolled it once per unit of the literal, so a 13-digit number took
/// minutes to lower and run (SW-253). Here an 8-digit one would take 12 s.
#[test]
fn recursion_inside_a_closure_is_not_unrolled() {
    let ir = ir(r#"
import Std (Void, Bool, List, Nat)

type AccLt: Nat -> Type =
  | AccIntro [n: Nat] (below: (m: Nat) -> m < n -> AccLt m): AccLt n

def accFuel: (k: Nat) -> (n: Nat) -> n < k -> AccLt n
  | Zero,   n, h => Void.absurd (Bool.falseNotTrue h)
  | Succ k, n, h => AccIntro (m hm => accFuel k m (Nat.leTrans (Succ m) n k hm h))

def digitsGo (n: Nat) (acc: List Nat) (a: AccLt n): List Nat :=
  match a with
    | AccIntro below =>
      if e: Nat.leq n 9 = False
      then digitsGo (n / 10) (Cons (n % 10) acc) (below (n / 10) (Nat.divTenLess n e.read))
      else Cons n acc

def digits (n: Nat): List Nat := digitsGo n Nil (accFuel (Succ n) n (Nat.leRefl n))

def main(): {IO} () := IO.print "${(digits 12345678).length}"
"#);
    let unrolled = ir.matches("AccIntro").count();
    assert!(unrolled < 10, "{unrolled} AccIntro in the IR of main");
}

/// Two functions that build a list around calls of each other are twinned
/// together, each twin's turn going to the other's (SW-7400); a pair where
/// one uses the other's result some other way (`.reverse`) is left as it
/// is, neither twinned with the other nor alone.
#[test]
fn builders_calling_each_other_are_twinned_together() {
    let ir = ir(r#"
import Std (List, Nat, Text)

def evens (n: Nat) (k: Nat): List Nat := match n with
  | 0 => []
  | Succ m => [k * 3 + m / 7 + (m % 5) * (k % 11), ..odds m (k + 1)]

def odds (n: Nat) (k: Nat): List Nat := match n with
  | 0 => []
  | Succ m => [k * 5 + m / 3 + (m % 7) * (k % 13), ..evens m (k + 2)]

def ping (n: Nat): List Nat := match n with
  | 0 => []
  | Succ m => [n * 3 + m / 7 + (m % 5) * (n % 11), ..pong m]

def pong (n: Nat): List Nat := match n with
  | 0 => []
  | Succ m => (ping m).reverse

def main(): {IO} () := IO.print "${(evens 10 0).length} ${(ping 10).length}"
"#);
    let evens = function(&ir, "Main.evens[cells]");
    let odds = function(&ir, "Main.odds[cells]");
    assert!(evens.contains("Main.odds[cells]("), "{evens}");
    assert!(odds.contains("Main.evens[cells]("), "{odds}");
    assert!(!ir.contains("Main.ping[cells]"), "{ir}");
    assert!(!ir.contains("Main.pong[cells]"), "{ir}");
    let ping = function(&ir, "Main.ping");
    assert!(ping.contains("Main.pong("), "{ping}");
}

/// An effectful loop passes its function argument on from inside the
/// continuation of a bind (`f m` then `loop m f`), so the recursive call
/// is in a lambda that captures `f`. The copy for a known `f` is made and
/// kept, its continuation calls the copy and captures nothing of `f`:
/// before, the copy was built with `f` captured again and dropped as
/// worse, and `main` called the generic loop with the closure.
#[test]
fn a_closure_passed_on_inside_a_continuation_is_copied_for() {
    let ir = ir(r#"
import Std (Nat, Text)

ability Counter where
  bump: Nat → {Counter} Nat

def loop (n: Nat) (f: Nat → {Counter} ()): {Counter} () := match n with
  | 0 => ()
  | Succ m =>
    f m
    loop m f

def runCounter (program: () → {Counter} ()): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => state
      | Counter.bump by, k => state => k state (state + by)
  go 0

def main(): {IO} () :=
  let total := runCounter (() =>
    loop 20 (x =>
      let _ := Counter.bump x
      ()))
  IO.print "${total}"
"#);
    let main = function(&ir, "Main.main");
    assert!(!main.contains("Main.loop("), "{main}");
    let name = callee(main, "Main.loop[");
    let copy = function(&ir, name);
    let copy = copy
        .split("\nentry")
        .next()
        .expect("a split has a first part");
    assert!(
        !copy.contains("apply") && !copy.contains("Main.loop("),
        "{copy}"
    );
    assert!(
        copy.matches(name).count() >= 2,
        "the continuation calls the copy:\n{copy}"
    );
}

/// A pure use of an effect-polymorphic function calls its empty-row variant
/// (docs/proposals/effect-polymorphism.md, design E): `List.map` at the
/// empty row is a plain map's code, with no row passed and no test of one.
#[test]
fn a_pure_use_of_map_has_no_row_dispatch() {
    let ir = ir(r#"
import Std (List, Nat)

def step (n: Nat): Nat := n + 1

-- The list depends on the input, so the constant fold can't fold the map
-- away and main still calls it.
def main(): {IO} () :=
  let n := match IO.readLine() with
    | Some line => line.length
    | None => 0
  IO.print (Nat.toText (List.sum (List.map (List.range 0 n) step)))
"#);
    assert!(!ir.contains("Empty"), "a row in the IR:\n{ir}");
    assert!(
        !ir.contains("bindIn") && !ir.contains("doneIn"),
        "a row eliminator in the IR:\n{ir}"
    );
    insta::assert_snapshot!(ir);
}

const COUNTER: &str = r#"
import Std (Nat, Text)

ability Counter where
  bump: Nat → {Counter} Nat

def runCounter (program: () → {Counter} Nat): Nat :=
  let go: Nat → Nat :=
    handle program() with
      | return value => state => value + state
      | Counter.bump by, k => state => k state (state + by)
  go 0
"#;

/// A bind of a bind is reassociated, and a bind of `Done` is its
/// continuation applied (`opt::Simp::bind`): `loop`'s round, `step`
/// inlined, is one bind of the operation whose continuation is the
/// recursive call, as if written that way (SW-7257).
#[test]
fn a_bind_of_a_bind_of_done_is_one_bind() {
    let ir = ir(&format!(
        r#"{COUNTER}
def step (x: Nat): {{Counter}} () :=
  let _ := Counter.bump x
  ()

def loop (n: Nat): {{Counter}} Nat := match n with
  | 0 => 0
  | Succ m =>
    step m
    loop m

def main(): {{IO}} () := IO.print "${{runCounter (() => loop 10)}}"
"#
    ));
    let lp = function(&ir, "Main.loop");
    assert_eq!(lp.matches("%EffectBind(").count(), 1, "{lp}");
    assert!(lp.contains("Main.loop(c0)"), "{lp}");
}

/// Reassociating `bind (bind c (x => e)) k` makes a continuation that
/// captures the inner one's captures, then the outer one's: here `y` (for
/// `step`'s second bump) and `m` (for `walk`'s call), both read where they
/// were (SW-7257).
#[test]
fn a_reassociated_continuation_captures_both_continuations_captures() {
    let ir = ir(&format!(
        r#"{COUNTER}
def step (x: Nat) (y: Nat): {{Counter}} Nat :=
  let a := Counter.bump x
  let b := Counter.bump y
  a * 10 + b

def walk (n: Nat) (acc: Nat): {{Counter}} Nat := match n with
  | 0 => acc
  | Succ m =>
    let r := step m acc
    walk m (r + m)

def main(): {{IO}} () := IO.print "${{runCounter (() => walk 10 1)}}"
"#
    ));
    let walk = function(&ir, "Main.walk");
    assert!(!walk.contains("%EffectBind(%EffectBind("), "{walk}");
    assert_eq!(walk.matches("%EffectBind(").count(), 2, "{walk}");
    // The first continuation captures `acc` then `m`; the second reads
    // `acc`'s bump through its own capture and passes `m` (`c1`) on.
    assert!(walk.contains("[c0 = v1, c1 = v2]"), "{walk}");
    assert!(walk.contains("Main.walk(c1,"), "{walk}");
}

/// A bind of a computation that is `Done` in some branches goes into the
/// branches, where those are the continuation applied (SW-7257).
#[test]
fn a_bind_of_a_branch_goes_into_its_branches() {
    let ir = ir(&format!(
        r#"{COUNTER}
def picks: Nat → {{Counter}} Nat
  | 0 => 0
  | Succ m =>
    let x := if m % 3 == 0 then Counter.bump m else m + 7
    let rest := picks m
    x * 100 + rest

def main(): {{IO}} () := IO.print "${{runCounter (() => picks 4)}}"
"#
    ));
    let pick = function(&ir, "Main.picks");
    assert!(!pick.contains("%EffectBind({"), "{pick}");
    assert!(pick.contains("Done("), "{pick}");
}

/// Loops built around a call whose arguments bind variables of their own
/// (`examples/accept/trmc-argument-binders.sw`) are well formed, and no two
/// globals share a name.
#[test]
fn loops_over_arguments_that_bind_are_well_formed() {
    with_stack(STACK, || {
        let path = root().join("examples/accept/trmc-argument-binders.sw");
        let text = std::fs::read_to_string(&path).expect("read example");
        let mut session = Session::for_stack(STACK);
        session
            .load("trmc-argument-binders.sw", &text)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let g = &session.elab.ev();
        let program = crate::lower_unpruned(g, session.elab.options.limits, main.term(), main.row)
            .unwrap_or_else(|e| panic!("lowering main: {e:?}"));
        well_formed(&program, "trmc-argument-binders.sw");
        let mut names: Vec<&str> = program.globals.iter().map(|g| &*g.name).collect();
        assert!(names.iter().any(|n| n.contains("[cells]")), "{names:?}");
        let count = names.len();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), count, "two globals share a name");
    });
}

/// A one-field record is stored as its field (D866), so the match a
/// projection lowers to binds the field to the record's own variable. Read
/// inside a closure that captures the record, the field must be captured as
/// the record is: it was captured at its own level, which the frame making
/// the closure doesn't have (SW-1997). The projection, `Term::Proj`, comes
/// from record eta, which nothing in a program's source makes, so it's put
/// in place of the accessor's calls.
/// An instance made by `Ord.byKey` with a pair as the key is a known
/// constructor whose methods compare the fields directly: no pair is built
/// and no closure called per comparison (SW-5164).
#[test]
fn an_ord_by_key_instance_compares_its_fields_directly() {
    let ir = ir(r#"
import Std (Eq, Nat, Ord, Pair)
type P = { x: Nat, y: Nat }
instance P.instOrd: Ord P :=
  Ord.byKey (p => (p.x, p.y)) (a b same => P.ext a b (Eq.cong Pair.fst same) (Eq.cong Pair.snd same))

def main(): {IO} () :=
  let n := match IO.readLine() with
    | Some line => line.length
    | None => 0
  if { x = n, y = 1 } < { x = 2, y = n } then IO.print "yes" else ()
"#);
    let instance = ir
        .split("\nconst ")
        .find(|g| g.starts_with("Main.P.instOrd "))
        .and_then(|g| g.split("\nfn ").next())
        .unwrap_or_else(|| panic!("no constant Main.P.instOrd:\n{ir}"));
    assert!(
        instance.starts_with("Main.P.instOrd {0 slots} =\n  %mk("),
        "{instance}"
    );
    assert!(
        !instance.contains("MkPair") && !instance.contains("apply"),
        "{instance}"
    );
}

#[test]
fn a_closure_reads_a_projection_of_a_captured_one_field_record() {
    let source = r#"
import Std (Nat, Text, Int)
type Cave = { rows: Nat }

-- The record comes from the input, so that specialisation doesn't fold it
-- into the closure.
def main(): {IO} () :=
  let rows := match IO.readLine() with
    | Some line => line.length
    | None => 0
  IO.print (Nat.toText ((cave => ([1, 2].map (x => x + cave.rows)).sum) { rows = rows }))
"#;
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let g = &session.elab.ev();
        let rows = (0..g.env.defs().len())
            .map(DefId)
            .rfind(|id| &**g.def(*id).name() == "Cave.rows")
            .expect("the accessor");
        let cave = (0..g.env.datas().len())
            .map(DataId)
            .rfind(|d| &**g.data(*d).name() == "Cave")
            .expect("the record");
        assert!(g.data(cave).unboxed_field().is_some());
        // `main`'s body, with the projection, in place of `main` in the
        // term that runs it.
        let main_def = (0..g.env.defs().len())
            .map(DefId)
            .rfind(|id| &**g.def(*id).name() == "main")
            .expect("main");
        let mut projections = 0;
        let body = g
            .def(main_def)
            .body()
            .expect("main has a body")
            .rewrite_up(g, &mut |t| {
                let (head, args) = t.spine();
                Ok(match (head, &args[..]) {
                    (Term::Def(id), [record]) if *id == rows => {
                        projections += 1;
                        Some(Term::Proj(cave, 0, Rc::new((*record).clone())))
                    }
                    _ => None,
                })
            })
            .expect("within limits");
        let term = main
            .term()
            .rewrite_up(g, &mut |t| {
                Ok(matches!(t, Term::Def(id) if *id == main_def).then(|| body.clone()))
            })
            .expect("within limits");
        assert_eq!(projections, 1, "{body:?}");
        let program = crate::lower_unpruned(g, session.elab.options.limits, &term, main.row)
            .unwrap_or_else(|e| panic!("lowering: {e:?}"));
        well_formed(&program, "main");
    });
}

/// Fields the result indices determine aren't stored
/// (docs/proposals/erase-determined-fields.md): `Fin`'s successor stores
/// only the predecessor, which makes `Fin` a number
/// (docs/proposals/nat-shaped-types.md), `Vec`'s cells store no length, and
/// a match that reads one rebuilds it from the matched value's index:
/// `height` computes `Succ (n - 1)`. (`Fin.toNat` is the identity, bound by
/// hash in `stitchwort_rt::natives`, so its call is the number itself.)
#[test]
fn determined_fields_are_rebuilt() {
    insta::assert_snapshot!(ir(r#"
import Std (Fin, Nat, Text, Vec)

type Tower: Nat → Type =
  | Ground: Tower 0
  | Floor (label: Nat) (below: Tower n): Tower (Succ n)

def height: Tower n → Nat
  | Ground => 0
  | Floor [n := k] _ _ => Succ k

def main(): {IO} () :=
  let v: Vec Nat 2 := Vec.map (VCons 1 (VCons 2 VNil)) (x => x + 1)
  IO.print "${Fin.toNat (FSucc FZero: Fin 3)} ${height (Floor 1 Ground)} ${Vec.toList v}"
"#));
}

/// Types shaped like `Nat` (docs/proposals/nat-shaped-types.md) are
/// numbers: successors around the zero are a literal, around anything else
/// an addition, and a match is a `Nat` match with the zero's arm first,
/// whichever order the type declares them in. `Fin.toNat` is the identity
/// on them, inlined at its calls.
#[test]
fn nat_shaped_types_are_numbers() {
    insta::assert_snapshot!(ir(r#"
import Std (Nat, Text, Fin)
type Count =
  | More (rest: Count) (ok: 1 = 1)
  | Stop

def Count.size: Count → Nat
  | Stop => 0
  | More rest _ => Succ (Count.size rest)

def Count.grow (c: Count): Count := More (More c byComputing) byComputing

def last: Fin 5 → Nat
  | FSucc (FSucc i) => Fin.toNat i
  | _ => 7

def main(): {IO} () :=
  IO.print (Nat.toText (Count.size (Count.grow (More Stop byComputing)) + last (FSucc (FSucc FZero))))
"#));
}

/// Which types the runtime stores as numbers
/// ([`stitchwort_rt::erasure::nat_shape`]), in the library and in a
/// program: two constructors, one storing no fields and one storing a
/// single field of the type itself, alone in its group and not a
/// proposition. `Fin` is one, since its index fields are determined by its
/// result index and not stored.
#[test]
fn which_types_are_nat_shaped() {
    let source = r#"
import Std (Fin, Nat)
-- Loads `Fin`, which is shaped like `Nat` (its index is determined).
def first: Fin 3 := FZero
-- Shaped like `Nat`: a parameter, an index, either order.
type Count (a: Type) =
  | More (rest: Count a)
  | Stop
type Depth: Type → Type 1 =
  | Flat: Depth Nat
  | Deeper (inner: Depth b): Depth (List b)
-- Not: two run-time fields, a field of another type, a proposition, a
-- mutual pair, an implicit field (D141) the result index doesn't
-- determine, since it isn't a `Nat`.
type Two =
  | Leaf
  | Node (left: Two) (right: Two)
type Wrap =
  | Nothing
  | Just (n: Nat)
type Small: Nat → Prop =
  | SmallZero: Small 0
  | SmallSucc (s: Small n): Small (Succ n)
type Even =
  | EvenZero
  | EvenSucc (odd: Odd)
type Odd =
  | OddZero
  | OddSucc (even: Even)
type Rank: Bool → Type =
  | Low: Rank False
  | Up (below: Rank b): Rank True
"#;
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let g = &session.elab.ev();
        let shaped: Vec<String> = (0..g.env.datas().len())
            .map(DataId)
            .filter(|d| stitchwort_rt::erasure::nat_shape(g, *d).is_some())
            .map(|d| g.data(d).name().to_string())
            .collect();
        assert_eq!(shaped, ["Nat", "Fin", "Count", "Depth"]);
        let count = (0..g.env.datas().len())
            .map(DataId)
            .find(|d| &**g.data(*d).name() == "Count")
            .expect("Count");
        let shape = stitchwort_rt::erasure::nat_shape(g, count).expect("shaped");
        assert_eq!((shape.zero, shape.succ, shape.field), (1, 0, 0));
    });
}

/// `Fin.toNat` and `Fin.ofNatLt` run as the identity only while `Fin` is
/// stored as a number: not while rebuilds are checked, when its cells keep
/// their index and an identity would hand back a cell.
#[test]
fn fin_natives_need_fin_as_a_number() {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load(
                "test.sw",
                "import Std (Fin, Nat)\ndef two: Nat := Fin.toNat (Fin.ofNatLt 3 2 byComputing)\n",
            )
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let g = &session.elab.ev();
        let names = |g: &stitchwort_core::Ev| {
            let mut names: Vec<String> = stitchwort_rt::natives::fin_natives(g)
                .expect("hashes")
                .keys()
                .map(|id| g.def(*id).name().to_string())
                .collect();
            names.sort();
            names
        };
        assert_eq!(names(g), ["Fin.ofNatLt", "Fin.toNat"]);
        let _checking = stitchwort_rt::erasure::checking_rebuilds();
        assert!(names(g).is_empty());
    });
}

/// Matches on `Array.get` and `Array.copy`, whose operations no definition
/// is bound to (`stitchwort_rt::array_matches`), mean on the reference
/// interpreter what the definitions mean to the evaluator.
#[test]
fn array_matches_mean_what_the_definitions_do() {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", &crate::array_matches::as_test())
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        assert_eq!(lower_everything(&session, "array matches").ran, 1);
    });
}

/// A search whose matcher passes the next lookup to itself is a loop, which
/// inlining the matcher where it is called would unfold (union-find ran six
/// times slower for it, SW-7569).
#[test]
fn a_search_by_lookups_is_not_unfolded() {
    let source = r#"
import Std (Array, IO, List, Nat, Result)

def root (parents: Array Nat): Nat → Nat → Result Nat Text
  | Zero, _ => Err "out of fuel"
  | Succ fuel, n => match parents.get n with
    | None => Err "no such node"
    | Some parent => if parent == n then Ok n else root parents fuel parent

def joined (parents: Array Nat) (a b: Nat): Bool := match root parents 9 a, root parents 9 b with
  | Ok x, Ok y => x == y
  | _, _ => False

def main(): {IO} () := IO.print "${joined (Array.fromList [0, 0, 1, 3]) 2 3}"
"#;
    let ir = ir_of(source);
    let lookups = ir.matches("%ArrayGet").count();
    assert!(lookups <= 6, "{lookups} lookups:\n{ir}");
}

/// Searches that call each other are a loop too: inlining each matcher into
/// the next makes trees of copies, for five of them 1.6 times slower.
#[test]
fn searches_that_call_each_other_are_not_unfolded() {
    let states = 5;
    let mut source = "import Std (Array, IO, List, Nat)\n\n".to_string();
    for k in 0..states {
        let [a, b, c] = [k + 1, k + 2, 2 * k + 1].map(|next| next % states);
        source += &format!(
            "def s{k} (a: Array Nat): Nat → Nat → Nat\n  | Zero, _ => 0\n  \
             | Succ fuel, i => match a.get i with\n    | None => i\n    \
             | Some c =>\n      if c == 0 then s{a} a fuel (i + 1) + c\n      \
             else if c == 1 then s{b} a fuel (i + 1) + 1\n      \
             else s{c} a fuel (i + 1) + i\n\n"
        );
    }
    source += "def main(): {IO} () := IO.print \"${s0 (Array.tabulate 9 (i => i % 3)) 9 0}\"\n";
    let ir = ir_of(&source);
    let lookups = ir.matches("%ArrayGet").count();
    // Three calls a state, and the first.
    assert!(lookups <= 3 * states + 1, "{lookups} lookups:\n{ir}");
}

/// The IR of `main` in `source`, as text.
fn ir_of(source: &str) -> String {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .load("test.sw", source)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let program = lower_main(
            &session.elab.ev(),
            session.elab.options.limits,
            main.term(),
            main.row,
        )
        .expect("lowers");
        program.to_string()
    })
}

/// The code of a loop on `if h: cond`, with `j` the turn and `n` unknown.
fn loop_on(cond: &str) -> String {
    let defs = format!(
        r#"
def loop (i n acc: Nat): Nat := match i with
  | 0 => acc
  | Succ j => loop j n (if h: {cond} then acc + 1 else acc)
"#
    );
    let ir = format!("\n{}", ir_pruned(&with_k(&defs, "loop 1000 k 0")));
    let code = function(&ir, "Main.loop");
    code.split("\nentry").next().expect("a part").to_string()
}

/// The right side of `∨` and `∧` in a named condition is a lambda that
/// `Decidable.orElse` and `andThen` apply once. However many parts there
/// are, no closure is made for one and no call of the two is left: each
/// used up some of the depth inlining may go to, which ran out at the
/// eighth (SW-7627).
#[test]
fn a_named_condition_of_many_parts_makes_no_closure() {
    let parts = |n: usize, sep: &str, part: &dyn Fn(usize) -> String| {
        (0..n).map(part).collect::<Vec<_>>().join(sep)
    };
    let or = |n| parts(n, " ∨ ", &|i| format!("j = {} + n", 7 * i));
    let ands = |n| {
        parts(n, " ∨ ", &|i| {
            format!("(j % 5 = {} ∧ n = {} ∧ j ≠ {})", i % 5, i % 3, 7 * i + 3)
        })
    };
    let pairs = |n| parts(n, " ∨ ", &|i| format!("(j = {} ∧ n = {})", 7 * i, i % 3));
    let ors = |n| {
        parts(n, " ∧ ", &|i| {
            format!("(j ≠ {} ∨ n = {})", 7 * i + 3, i + 1)
        })
    };
    for cond in [or(8), or(40), ands(12), pairs(24), ors(10)] {
        let code = loop_on(&cond);
        assert!(!code.contains('λ'), "a closure is left:\n{code}");
        assert!(!code.contains("Std.Decidable."), "a call is left:\n{code}");
    }
    // The part after an `∧` that fails is there once, not once for each way
    // the `∧` can fail.
    let lines = |n| loop_on(&ands(n)).lines().count();
    let (twelve, sixteen) = (lines(12), lines(16));
    assert!(
        sixteen * 12 <= twelve * 17,
        "{twelve} lines, then {sixteen}"
    );
}
