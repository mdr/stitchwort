//! Differential tests for JS extraction (DESIGN.md §12): the generated JS must
//! agree with the reference evaluator, through the boundary encoding.
//!
//! - Every `-- run: f arg1 arg2` line in `examples/extract/*.sw` is checked.
//! - Every `-- rejects: f arg1 arg2` line must be refused by the generated
//!   precondition checks, with a `StitchwortInputError`.
//! - Every export is also called on random inputs generated from its boundary
//!   types, from a fixed seed so failures are reproducible. Where the reference
//!   evaluator's precondition check says no, JS must refuse the input.
//! - Both are run against the generated JS with native text operations, and
//!   with every text operation compiled from its list definition instead.
//!
//! Requires `node` on the PATH (the Nix dev shell provides it).

use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use stitchwort_core::ProofMark;

use crate::temp_folder::TempFolder;

use stitchwort_cli::driver::{Session, par_map, par_map_with, tier_sample_by};
use stitchwort_cli::render::render;
use stitchwort_core::backend::View;
use stitchwort_core::hash::data_hash;
use stitchwort_core::machine::TransparencyGuard;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::QuotForm;
use stitchwort_core::value::{apply, eval, force, quot_mk_rep, quot_value};
use stitchwort_core::{BigUint, DataId, DefId, Limits, Term, Value};
use stitchwort_js::{
    Boundary, Options, boundary_literal, exportable, field_boundaries, js_string_literal,
};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::parse_expression;

const RUN: &str = "-- run:";
const REJECTS: &str = "-- rejects:";
/// What a case expects when the input must be refused.
const REJECTED: &str = "\"rejected\"";
const RANDOM_CASES_PER_EXPORT: usize = 100;

#[test]
fn run_lines_agree_with_the_reference_evaluator() {
    for (name, text, session) in examples().sampled(2) {
        check_run_lines(&name, &text, session);
    }
}

/// A `let` of the function an `if` gives, put where the function is called:
/// the module calls nothing it doesn't define (SW-8225). A test of its own,
/// as the one above takes a sample of the examples.
#[test]
fn a_function_an_if_gives_is_called() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/extract/chosen-functions.sw");
    let (name, text, session) = check_example(&path);
    check_run_lines(&name, &text, session);
}

/// The `-- run:` and `-- rejects:` lines of the example `text`, in Node
/// against the reference evaluator.
fn check_run_lines(name: &str, text: &str, mut session: Session) {
    let mut cases = Vec::new();
    for line in text.lines().filter_map(|l| l.strip_prefix(RUN)) {
        let source = line.trim();
        let (call, expected) = run_line(&mut session, source);
        cases.push(Case {
            description: source.to_string(),
            call,
            expected,
        });
    }
    assert!(!cases.is_empty(), "{name} has no `{RUN}` lines");
    for line in text.lines().filter_map(|l| l.strip_prefix(REJECTS)) {
        let source = line.trim();
        cases.push(Case {
            description: source.to_string(),
            call: rejected_call(&mut session, source),
            expected: REJECTED.into(),
        });
    }
    check_in_node(name, &session.elab.backend(), &cases);
}

#[test]
fn random_inputs_agree_with_the_reference_evaluator() {
    let mut rng = Rng(0x0dd5_eed5_ca1e_d0c5);
    for (name, _, session) in examples().sampled(2) {
        let g = &session.elab.backend();
        let mut cases = Vec::new();
        for id in (0..g.env.defs().len())
            .map(DefId)
            .filter(|id| g.def(*id).export())
        {
            let sig = exportable(g, id).expect("exports check");
            let arity = sig.params.len() + sig.checks.len();
            for _ in 0..RANDOM_CASES_PER_EXPORT {
                let data: Vec<Value> = sig
                    .params
                    .iter()
                    .map(|(_, b)| random_value(g, b, &mut rng, 3))
                    .collect();
                // All the arguments in order, with proofs as placeholders (they're
                // erased, so their value doesn't matter), and whether each
                // precondition holds according to the reference evaluator.
                let mut args = Vec::new();
                // Records' proof fields must hold, as their decision
                // procedures say (examples/extract/records.sw).
                let mut accepted = data
                    .iter()
                    .zip(&sig.params)
                    .all(|(v, (_, b))| proofs_hold(g, b, v));
                for position in 0..arity {
                    if let Some(i) = sig.param_positions.iter().position(|p| *p == position) {
                        args.push(data[i].clone());
                    } else {
                        let check = sig.checks.iter().find(|c| c.position == position).unwrap();
                        let decision = eval(g, &args, &check.decision).unwrap();
                        accepted &= decision_holds(g, decision);
                        args.push(Value::Refl);
                    }
                }
                let literals: Vec<String> = data
                    .iter()
                    .zip(&sig.params)
                    .map(|(a, (_, b))| boundary_literal(g, b, a).expect("argument encodes"))
                    .collect();
                let call = format!("{}({})", sig.name, literals.join(", "));
                let expected = if accepted {
                    let _running = as_running(g);
                    let result = args
                        .into_iter()
                        .fold(eval(g, &[], &Term::Def(id)).unwrap(), |f, a| {
                            apply(g, f, a).unwrap()
                        });
                    boundary_literal(g, &sig.result, &result).expect("result evaluates")
                } else {
                    REJECTED.into()
                };
                cases.push(Case {
                    description: call.clone(),
                    call,
                    expected,
                });
            }
        }
        check_in_node(&name, g, &cases);
    }
}

/// `perPerson 2 0` fails its precondition `people ≠ 0`: the reference
/// evaluator must say so, so the random test expects `rejected` and the
/// generated JS must refuse it (SW-2810).
#[test]
fn per_person_two_by_zero_fails_the_reference_precondition() {
    let examples = examples();
    let (name, text, session) = examples.get("discount.sw");
    assert!(
        text.lines()
            .any(|l| l.trim() == "-- rejects: perPerson 2 0"),
        "{name} no longer pins `perPerson 2 0` as rejected"
    );
    let g = &session.elab.backend();
    let id = (session.elab.lookup_def("perPerson")).expect("discount.sw exports perPerson");
    let sig = exportable(g, id).expect("perPerson exports");
    let nat = g.find_data("Nat").expect("the prelude has Nat");
    let zero = Value::Ctor(nat, 0, vec![].into());
    let nat_of = |n: usize| (0..n).fold(zero.clone(), |n, _| Value::Ctor(nat, 1, vec![n].into()));
    let check = sig.checks.first().expect("perPerson has a precondition");
    let decision = eval(g, &[nat_of(2), zero], &check.decision).expect("decision evaluates");
    assert!(
        !decision_holds(g, decision),
        "{name}: `perPerson 2 0` holds its precondition in the reference evaluator"
    );
}

/// A precondition that only shows through an opaque nickname the export
/// unfolds gets its runtime check, at the position the extracted code is
/// passed it (SW-3936: the validators read the hidden view, so it had none
/// and the export was refused).
#[test]
fn a_precondition_behind_an_opaque_nickname_is_checked() {
    let examples = examples();
    let (name, _, session) = examples.get("opaque-nickname-precondition.sw");
    let g = &session.elab.backend();
    let id = (session.elab.lookup_def("share")).expect("the example exports share");
    let sig = exportable(g, id).unwrap_or_else(|e| panic!("{name}: {}", e.message));
    let positions: Vec<usize> = sig.checks.iter().map(|c| c.position).collect();
    assert_eq!(positions, [2], "{name}: one check, of `ok`");
}

/// An export whose result is `Partial` only through an opaque nickname it
/// unfolds is refused as partial, not as the vaguer "can't cross" (SW-3960:
/// the check read the definition's type without the telescope's own view).
#[test]
fn a_partial_result_behind_an_opaque_nickname_is_refused_as_partial() {
    let source = "\
opaque def Runs: Type := Nat → {Partial} Nat

export opaque def spend: Runs unfolding Runs := n => n + 1
";
    let mut session = new_session();
    let diagnostics = match session.load("partial-nickname.sw", source) {
        Ok(_) => panic!("a partial result can't be exported"),
        Err(diagnostics) => diagnostics,
    };
    assert_eq!(
        diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(),
        ["E-JS-PARTIAL"]
    );
}

/// A map's key type written through a nickname is the type it names: an
/// argument of a type read glued is a call until forced (SW-3947).
#[test]
fn a_map_key_through_a_nickname_crosses() {
    let source = "\
import Std (Map, Text)

def Name: Type := Text

export def count (m: Map Name Nat): Nat := m.size
";
    let mut session = new_session();
    session
        .load("map-key.sw", source)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let g = &session.elab.backend();
    let id = (0..g.env.defs().len())
        .map(DefId)
        .find(|id| &**g.def(*id).name() == "count")
        .expect("`count` is declared");
    let sig = exportable(g, id).unwrap_or_else(|e| panic!("{}", e.message));
    assert!(
        matches!(&sig.params[..], [(_, Boundary::Map(_, key, _))] if **key == Boundary::Text),
        "{:?}",
        sig.params
    );
}

/// A session whose library files replay from the test std cache outside the
/// all tier (docs/testing.md, "The test std cache"): these tests are of the
/// extracted code, and the all tier still checks the library from source in
/// each.
fn new_session() -> Session {
    let mut session = Session::new();
    session.use_test_std_cache();
    session
}

/// Examples are checked on threads with this much stack.
const STACK: usize = 16 * 1024 * 1024;

/// The generated module and declarations are snapshot-tested, so any change to
/// the output shows up in review. Checking the examples is nearly all of the
/// time, so they are checked in parallel, each worker loading the core once
/// and rewinding to it for each example (most of an example's time is the core
/// load; a rewound session gives what a fresh one does, so the snapshots are
/// the same); generating and comparing take a fraction of a second.
#[test]
fn generated_code_is_stable() {
    let outputs = par_map_with(
        STACK,
        &examples().paths(),
        || {
            let mut session = new_session();
            let mark = session.mark();
            (session, mark)
        },
        |(session, mark), path| {
            session.rewind(mark);
            let name = read_and_load(session, path).0;
            let output =
                stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
                    .expect("extraction succeeds");
            (name, output)
        },
    );
    // Every snapshot is compared before failing, so one run writes a
    // `.snap.new` for each changed program and the failure lists them all,
    // rather than stopping at the first.
    let mut changed = Vec::new();
    for (name, output) in outputs {
        let stem = name.trim_end_matches(".sw");
        // The asserted expressions stay `output.js` and `output.dts`: insta
        // records them in each snapshot's header.
        let mut compare = |snapshot: String, assert: &dyn Fn(&str)| {
            let compared =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| assert(&snapshot)));
            if compared.is_err() {
                changed.push(snapshot);
            }
        };
        compare(format!("{stem}.js"), &|snapshot| {
            insta::assert_snapshot!(snapshot, output.js);
        });
        compare(format!("{stem}.d.ts"), &|snapshot| {
            insta::assert_snapshot!(snapshot, output.dts);
        });
    }
    assert!(
        changed.is_empty(),
        "{} generated files differ from their snapshots (each diff is above): {}",
        changed.len(),
        changed.join(", ")
    );
}

/// A helper that an `if h:` or a decision combinator unfolds to is not
/// emitted when every call of it was unfolded away (SW-2835).
#[test]
fn unfolded_helpers_are_not_emitted() {
    let examples = examples();
    let (_, _, session) = examples.get("chained-comparisons.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    for helper in [
        // `Decidable.elim` and the helper its lifted `match` became.
        "const $Std$dDecidable$delim",
        "const $Std$dDecidable$delim$d$gmatch1",
        // `Bool.not` and `Bool.ifThenElse`, the tests' own helpers.
        "const $Std$dBool$dnot",
        "const $Std$dBool$difThenElse",
    ] {
        assert!(
            !output.js.contains(helper),
            "`{helper}` is emitted though every call of it is unfolded away"
        );
    }
}

/// A function mentioned only in a proof (a proof field's statement and the
/// proof built for it) is erased at run time, so it isn't emitted (SW-5632).
#[test]
fn proof_only_helpers_are_not_emitted() {
    let examples = examples();
    let (_, _, session) = examples.get("proof-only-helpers.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    assert!(
        !output.js.contains("onlyInProof"),
        "`onlyInProof` is emitted though only a proof mentions it:\n{}",
        output.js
    );
}

/// A run of single-use `let`s is substituted in one pass: four times as many
/// `let`s take about four times the work, not sixteen (SW-7083; it was a pass
/// over the rest of the term for each `let`: 5.5 s at 4,000).
#[test]
fn a_long_run_of_lets_is_substituted_in_linear_work() {
    let work = |lets: usize| {
        let mut source =
            String::from("namespace LongLets\n\nexport def f (a: Text): Text :=\n  let x0 := a\n");
        for i in 1..=lets {
            writeln!(source, "  let x{i} := x{} ++ \"a\"", i - 1).unwrap();
        }
        writeln!(source, "  x{lets}").unwrap();
        let mut session = new_session();
        if let Err(diagnostics) = session.load("long-lets.sw", &source) {
            let rendered: String = diagnostics
                .iter()
                .map(|d| render(&session.sources, d, false))
                .collect();
            panic!("the long run of lets doesn't check:\n{rendered}");
        }
        let before = stitchwort_js::SUBSTITUTED.load(std::sync::atomic::Ordering::Relaxed);
        let limits = Limits {
            stack: STACK / 2,
            ..session.elab.options.limits
        };
        stitchwort_js::generate(&session.elab.backend(), limits).expect("extraction succeeds");
        stitchwort_js::SUBSTITUTED.load(std::sync::atomic::Ordering::Relaxed) - before
    };
    // Checking and generating recurse as deeply as the run is long.
    let on_big_stack = |lets: usize| {
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(scope, || work(lets))
                .expect("a thread")
                .join()
                .expect("generation succeeds")
        })
    };
    // What the rest of the module takes is the same each time.
    let base = on_big_stack(0);
    let small = on_big_stack(100) - base;
    let large = on_big_stack(400) - base;
    assert!(
        large < small * 6,
        "{small} terms visited for 100 lets, {large} for 400 (beside {base} for the rest)"
    );
}

/// The generated declarations type-check. The `tsc` runs, one per example,
/// take about 10 s, so this is in the broad tier and `generated_code_is_stable`
/// in the quick tier.
#[test]
fn the_declarations_type_check() {
    // Checking an example and its `tsc` run are both slow and independent of
    // the other examples': one per worker thread.
    par_map(STACK, &examples().paths(), |path| {
        let (name, _, session) = check_example(path);
        let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
            .expect("extraction succeeds");
        let stem = name.trim_end_matches(".sw");
        let dir = TempFolder::new(&format!("stitchwort-dts-{stem}"));
        std::fs::write(dir.join("module.d.ts"), &output.dts).expect("write declarations");
        let result = Command::new("tsc")
            .args([
                "--noEmit",
                "--strict",
                "--exactOptionalPropertyTypes",
                "module.d.ts",
            ])
            .current_dir(&dir)
            .output()
            .expect("run `tsc` (is it on the PATH? `nix develop` provides it)");
        assert!(
            result.status.success(),
            "{name}: the generated declarations don't type-check:\n{}{}\n--- module.d.ts ---\n{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr),
            output.dts
        );
    });
}

struct Case {
    description: String,
    /// A JS call to an export, with arguments in the boundary encoding.
    call: String,
    /// The reference evaluator's result, as a JS literal.
    expected: String,
}

/// The extraction examples, by file name.
fn examples() -> Examples {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/extract");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("examples/extract exists")
        .map(|e| e.expect("readable entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "sw"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no extraction examples found");
    Examples(
        files
            .into_iter()
            .map(|path| (path, std::cell::OnceCell::new()))
            .collect(),
    )
}

/// The extraction examples, each checked the first time it is asked for: a
/// test that uses one example doesn't pay for checking all of them.
#[allow(clippy::type_complexity)]
struct Examples(Vec<(PathBuf, std::cell::OnceCell<(String, String, Session)>)>);

/// Checks the example at `path`, panicking with its diagnostics if it
/// doesn't check.
fn check_example(path: &Path) -> (String, String, Session) {
    let mut session = new_session();
    let (name, text) = read_and_load(&mut session, path);
    (name, text, session)
}

/// Loads the example at `path` into `session`, panicking with its diagnostics
/// if it doesn't check; its file name and text.
fn read_and_load(session: &mut Session, path: &Path) -> (String, String) {
    let name = path.file_name().unwrap().to_string_lossy().to_string();
    let text = std::fs::read_to_string(path).expect("readable example");
    if let Err(diagnostics) = session.load(&name, &text) {
        let rendered: String = diagnostics
            .iter()
            .map(|d| render(&session.sources, d, false))
            .collect();
        panic!("{name} doesn't check:\n{rendered}");
    }
    (name, text)
}

impl Examples {
    /// A corpus sweep's share of the examples in this tier
    /// (`tier_sample_by`), chosen by file name.
    fn sampled(self, broad_stride: usize) -> Examples {
        Examples(tier_sample_by(self.0, broad_stride, |(path, _)| {
            path.file_name().unwrap().to_str().unwrap()
        }))
    }

    /// The examples' paths, none of them checked.
    fn paths(self) -> Vec<PathBuf> {
        self.0.into_iter().map(|(path, _)| path).collect()
    }

    /// The example called `name` (its file name), checked.
    fn get(&self, name: &str) -> &(String, String, Session) {
        let (path, cell) = self
            .0
            .iter()
            .find(|(path, _)| path.file_name().is_some_and(|n| n == name))
            .unwrap_or_else(|| panic!("{name}"));
        cell.get_or_init(|| check_example(path))
    }
}

/// Every example, each checked as the iteration reaches it.
impl IntoIterator for Examples {
    type Item = (String, String, Session);
    type IntoIter = Box<dyn Iterator<Item = Self::Item>>;
    fn into_iter(self) -> Self::IntoIter {
        Box::new(
            self.0
                .into_iter()
                .map(|(path, cell)| cell.into_inner().unwrap_or_else(|| check_example(&path))),
        )
    }
}

/// Text as a list, every text operation compiled from its definition.
const LIST_TEXT: Options = Options {
    native_text: false,
    native_int: true,
    effect_counters: false,
};

/// `Int` as its constructors inside generated code, every integer operation
/// compiled from its definition.
const DATA_INT: Options = Options {
    native_text: true,
    native_int: false,
    effect_counters: false,
};

/// Runs every case against the generated JS under Node, and compares, with
/// native text operations and without.
fn check_in_node(name: &str, g: &View<'_>, cases: &[Case]) {
    for options in [Options::default(), LIST_TEXT, DATA_INT] {
        check_in_node_with(name, g, cases, options);
    }
}

fn check_in_node_with(name: &str, g: &View<'_>, cases: &[Case], options: Options) {
    let output =
        stitchwort_js::generate_with(g, Limits::default(), options).expect("extraction succeeds");
    let mut script = String::from(
        "import * as m from \"./module.mjs\";\n\
         // A `number` that JSON would lose (`-0`, `NaN`, an infinity) as text,\n\
         // so a `Float` compares as the same double (`Object.is`).\n\
         const lossless = (x) => Object.is(x, -0) ? \"number -0\" : Number.isFinite(x) ? x : `number ${x}`;\n\
         const canon = (v) => JSON.stringify(v, (_, x) => typeof x === \"bigint\" ? `${x}n` : typeof x === \"number\" ? lossless(x) : x) ?? \"undefined\";\n\
         const results = [];\n\
         const attempt = (f) => {\n\
           try { return canon(f()); }\n\
           catch (e) { if (e instanceof m.StitchwortInputError) return canon(\"rejected\"); throw e; }\n\
         };\n",
    );
    for case in cases {
        script.push_str(&format!(
            "results.push([attempt(() => m.{}), canon({})]);\n",
            case.call, case.expected
        ));
    }
    script.push_str("console.log(JSON.stringify(results));\n");

    let dir = TempFolder::new(&format!(
        "stitchwort-extract-{}",
        name.trim_end_matches(".sw")
    ));
    std::fs::write(dir.join("module.mjs"), &output.js).expect("write module");
    std::fs::write(dir.join("test.mjs"), &script).expect("write script");
    let result = Command::new("node")
        .arg("test.mjs")
        .current_dir(&dir)
        .output()
        .expect("run `node` (is it on the PATH? `nix develop` provides it)");
    assert!(
        result.status.success(),
        "node failed for {name} ({options:?}):\n{}\n--- module.mjs ---\n{}",
        String::from_utf8_lossy(&result.stderr),
        output.js
    );
    let stdout = String::from_utf8_lossy(&result.stdout);
    let results = parse_pairs(stdout.trim());
    assert_eq!(results.len(), cases.len());
    for (case, (js, reference)) in cases.iter().zip(results) {
        assert_eq!(
            js, reference,
            "{name}: `{}` gives {js} in JS ({options:?}) but {reference} in the reference evaluator",
            case.description
        );
    }
}

/// For `f a b`: the JS call `f(<a>, <b>)`, and the reference result as a JS
/// literal, both in the boundary encoding.
fn run_line(session: &mut Session, source: &str) -> (String, String) {
    let file = session.sources.add("<run>", source);
    let expr = parse_expression(file, source).expect("run line parses");
    let _running = as_running(&session.elab.backend());
    let (term, _) = session
        .elab
        .infer_expr(&expr)
        .unwrap_or_else(|d| panic!("`{source}` doesn't check: {}", d.message));
    let g = &session.elab.backend();
    let (head, args) = term.spine();
    let Term::Def(id) = head else {
        panic!("`{source}` must be a call to an exported function");
    };
    let sig = exportable(g, *id).unwrap_or_else(|d| panic!("{}", d.message));
    // Proof arguments aren't passed to JS.
    let js_args: Vec<String> = sig
        .params
        .iter()
        .zip(&sig.param_positions)
        .map(|((_, b), position)| {
            boundary_literal(g, b, &eval(g, &[], args[*position]).unwrap())
                .expect("argument evaluates")
        })
        .collect();
    let expected =
        boundary_literal(g, &sig.result, &eval(g, &[], &term).unwrap()).expect("result evaluates");
    (format!("{}({})", sig.name, js_args.join(", ")), expected)
}

/// Every opaque definition's body visible until the guard is dropped, as
/// while a program runs: the reference evaluator gives what a call computes,
/// and a call written on a `-- run:` line is checked as the JS caller makes
/// it, so an export typed through an opaque nickname (`share: Split` in
/// `opaque-nickname-precondition.sw`) takes its arguments.
fn as_running(g: &View<'_>) -> TransparencyGuard {
    g.machine
        .transparent
        .set((0..g.env.defs().len()).map(DefId).collect())
}

/// For `f a b`, a JS call `f(<a>, <b>)` that's expected to be refused. The
/// call itself wouldn't type-check (its precondition fails), so each argument
/// is evaluated separately.
fn rejected_call(session: &mut Session, source: &str) -> String {
    let file = session.sources.add("<rejects>", source);
    let expr = parse_expression(file, source).expect("rejects line parses");
    let mut args = Vec::new();
    let mut head = &expr;
    while let Expr::App(f, a) = head {
        args.push(a.as_ref());
        head = f;
    }
    args.reverse();
    let Expr::Var(name) = head else {
        panic!("`{source}` must be a call to an exported function");
    };
    let g = &session.elab.backend();
    let id = (0..g.env.defs().len())
        .map(DefId)
        .find(|id| **g.def(*id).name() == *name.text)
        .unwrap_or_else(|| panic!("no export called `{}`", name.text));
    let sig = exportable(g, id).unwrap_or_else(|d| panic!("{}", d.message));
    assert_eq!(
        args.len(),
        sig.params.len(),
        "`{source}`: wrong number of arguments"
    );
    let literals: Vec<String> = args
        .iter()
        .zip(&sig.params)
        .map(|(arg, (_, b))| {
            let (term, _) = session
                .elab
                .infer_expr(arg)
                .unwrap_or_else(|d| panic!("`{source}`: {}", d.message));
            let g = &session.elab.backend();
            boundary_literal(g, b, &eval(g, &[], &term).unwrap()).expect("argument evaluates")
        })
        .collect();
    format!("{}({})", sig.name, literals.join(", "))
}

/// xorshift64*: tiny and deterministic.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % n as u64) as usize
    }
}

/// A random value of a boundary type. `depth` bounds recursive data types.
fn random_value(g: &View<'_>, b: &Boundary, rng: &mut Rng, depth: usize) -> Value {
    let named = |name: &str| -> DataId { g.find_data(name).expect("prelude type") };
    match b {
        Boundary::Bool => Value::Ctor(named("Bool"), rng.below(2), vec![].into()),
        // Doubles from the edges: zeros, the NaN, the infinities, subnormals,
        // halves, and an ordinary time.
        Boundary::Float => {
            const EDGES: [u64; 10] = [
                0,
                1 << 63,
                0x7FF8_0000_0000_0000,
                0x7FF0_0000_0000_0000,
                0xFFF0_0000_0000_0000,
                1,
                0x3FE0_0000_0000_0000,
                0xC004_0000_0000_0000,
                4680253341308362424,
                0x7FEF_FFFF_FFFF_FFFF,
            ];
            let bits = EDGES[rng.below(EDGES.len())];
            Value::Ctor(
                g.env
                    .builtins()
                    .float
                    .data
                    .expect("a `Float` crosses only when bound"),
                0,
                vec![
                    Value::Nat(std::rc::Rc::new(BigUint::from(bits))),
                    Value::Refl,
                ]
                .into(),
            )
        }
        Boundary::Nat => (0..rng.below(8))
            .fold(Value::Ctor(named("Nat"), 0, vec![].into()), |n, _| {
                Value::Ctor(named("Nat"), 1, vec![n].into())
            }),
        Boundary::List(elem) => {
            let len = if depth == 0 { 0 } else { rng.below(5) };
            (0..len).fold(Value::Ctor(named("List"), 0, vec![].into()), |tail, _| {
                let head = random_value(g, elem, rng, depth.saturating_sub(1));
                Value::Ctor(named("List"), 1, vec![head, tail].into())
            })
        }
        // The library's record around a random list.
        Boundary::Array(elem) => Value::Ctor(
            named("Array"),
            0,
            vec![random_value(g, &Boundary::List(elem.clone()), rng, depth)].into(),
        ),
        // Mostly small, sometimes around ±2^64 and ±2^128.
        Boundary::Int => {
            let magnitude = match rng.below(4) {
                0 => {
                    (BigUint::from(1u32) << (64 * (1 + rng.below(2)))) - BigUint::from(rng.below(3))
                }
                _ => BigUint::from(rng.below(13)),
            };
            Value::Ctor(
                named("Int"),
                rng.below(2),
                vec![Value::Nat(std::rc::Rc::new(magnitude))].into(),
            )
        }
        // Mostly small, sometimes at or just beyond the bounds, where the
        // generated decoder must refuse what the proof field says doesn't hold.
        Boundary::SafeNat | Boundary::SafeInt => {
            let magnitude = match rng.below(4) {
                0 => BigUint::from(MAX_SAFE) + BigUint::from(rng.below(3)) - BigUint::from(1u32),
                _ => BigUint::from(rng.below(13)),
            };
            let nat = Value::Nat(std::rc::Rc::new(magnitude));
            let (record, value) = if matches!(b, Boundary::SafeNat) {
                ("SafeNat", nat)
            } else {
                (
                    "SafeInt",
                    Value::Ctor(named("Int"), rng.below(2), vec![nat].into()),
                )
            };
            Value::Ctor(named(record), 0, vec![value, Value::Refl].into())
        }
        Boundary::Char => random_char(g, rng),
        Boundary::Text => {
            let len = rng.below(7);
            let chars = (0..len).fold(Value::Ctor(named("List"), 0, vec![].into()), |tail, _| {
                Value::Ctor(named("List"), 1, vec![random_char(g, rng), tail].into())
            });
            Value::Ctor(named("Text"), 0, vec![chars].into())
        }
        Boundary::Data(d, args) => {
            let ctors = field_boundaries(g, *d, args).expect("the fields cross the boundary");
            // Near the depth limit, prefer constructors without recursive fields.
            let recursive = |f: &Boundary| matches!(f, Boundary::Data(e, _) if e == d);
            let candidates: Vec<usize> = (0..ctors.len())
                .filter(|&c| depth > 0 || !ctors[c].iter().any(|(_, f)| recursive(f)))
                .collect();
            let candidates = if candidates.is_empty() {
                (0..ctors.len()).collect()
            } else {
                candidates
            };
            let c = candidates[rng.below(candidates.len())];
            // Erased fields (a record's proofs) are placeholders: they're
            // checked by the record's decision procedures, not read.
            let mut runtime = ctors[c].iter();
            let fields = g.data(*d).ctors()[c]
                .field_erased
                .iter()
                .map(|erased| match erased {
                    true => Value::Refl,
                    false => {
                        let (_, f) = runtime.next().expect("a runtime field");
                        random_value(g, f, rng, depth.saturating_sub(1))
                    }
                })
                .collect();
            Value::Ctor(*d, c, fields)
        }
        Boundary::Option(d, inner) => match rng.below(2) {
            0 => Value::Ctor(*d, 0, vec![].into()),
            _ => Value::Ctor(
                *d,
                1,
                vec![random_value(g, inner, rng, depth.saturating_sub(1))].into(),
            ),
        },
        // A few entries with distinct keys, in a balanced tree sorted by
        // code point (`Text`'s order), as the library's maps are.
        Boundary::Map(d, key_type, value) => {
            let mut entries: Vec<(String, Value)> = Vec::new();
            for _ in 0..if depth == 0 { 0 } else { rng.below(5) } {
                let key: String = (0..rng.below(4))
                    .map(|_| AWKWARD_CHARS[rng.below(AWKWARD_CHARS.len())])
                    .collect();
                let v = random_value(g, value, rng, depth.saturating_sub(1));
                entries.push((key, v));
            }
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            entries.dedup_by(|a, b| a.0 == b.0);
            // The raw map: the tree, then the record's proof fields
            // (`ordered`, `sized`), which hold for a balanced tree with true
            // sizes; erased, so a placeholder each. The map is `Quot.mk` of
            // it, whose type and relation nothing looks at.
            let raw = g.find_data("Map.Raw").expect("library type");
            let mut fields = vec![balanced_tree(g, key_type, &entries)];
            fields.resize(g.data(raw).ctors()[0].fields.len(), Value::Refl);
            let class = quot_value(
                QuotForm::Mk,
                vec![Value::Refl, Value::Refl, Value::Ctor(raw, 0, fields.into())],
                ProofMark::NotProof,
            );
            Value::Ctor(*d, 0, vec![class].into())
        }
        Boundary::Param(_) => panic!("a boundary type of an export has no parameters"),
    }
}

/// A balanced `Map.Tree` of entries sorted by key.
fn balanced_tree(g: &View<'_>, key_type: &Boundary, entries: &[(String, Value)]) -> Value {
    let tree = g.find_data("Map.Tree").expect("library type");
    if entries.is_empty() {
        return Value::Ctor(tree, 0, vec![].into());
    }
    let mid = entries.len() / 2;
    let (key, value) = &entries[mid];
    let named = |name: &str| -> DataId { g.find_data(name).expect("prelude type") };
    let chars = key
        .chars()
        .rev()
        .fold(Value::Ctor(named("List"), 0, vec![].into()), |tail, c| {
            let code = Value::Nat(std::rc::Rc::new(BigUint::from(u32::from(c))));
            let ch = Value::Ctor(named("Char"), 0, vec![code, Value::Refl].into());
            Value::Ctor(named("List"), 1, vec![ch, tail].into())
        });
    Value::Ctor(
        tree,
        1,
        vec![
            Value::Nat(std::rc::Rc::new(BigUint::from(entries.len()))),
            balanced_tree(g, key_type, &entries[..mid]),
            as_key(
                g,
                key_type,
                Value::Ctor(named("Text"), 0, vec![chars].into()),
            ),
            value.clone(),
            balanced_tree(g, key_type, &entries[mid + 1..]),
        ]
        .into(),
    )
}

/// A map's key from its `Text`: itself, or a `js.unboxed` record of it, its
/// proof fields placeholders (`proofs_hold` checks them).
fn as_key(g: &View<'_>, key_type: &Boundary, text: Value) -> Value {
    match key_type {
        Boundary::Text => text,
        Boundary::Data(k, _) => {
            let mut text = Some(text);
            let fields = g.data(*k).ctors()[0]
                .field_erased
                .iter()
                .map(|erased| match erased {
                    true => Value::Refl,
                    false => text.take().expect("one field with a property"),
                })
                .collect();
            Value::Ctor(*k, 0, fields)
        }
        other => panic!("a map's key is no {other:?}"),
    }
}

/// Whether a `Decidable P` value holds: its test, the record's first field,
/// is `True`.
fn decision_holds(g: &View<'_>, decision: Value) -> bool {
    let Value::Ctor(_, 0, decision) = force(g, decision).unwrap() else {
        return false;
    };
    let test = force(g, decision[0].clone()).unwrap();
    matches!(test, Value::Ctor(d, c, _)
        if g.env.registry().ctor(Builtin::True) == Some((d, c)))
}

/// Whether the proof fields of every record in `value`, of boundary type
/// `b`, hold according to their decision procedures, run by the reference
/// evaluator: what the generated decoder checks.
fn proofs_hold(g: &View<'_>, b: &Boundary, value: &Value) -> bool {
    match (b, value) {
        (Boundary::List(elem), Value::Ctor(_, 1, fields)) => {
            proofs_hold(g, elem, &fields[0]) && proofs_hold(g, b, &fields[1])
        }
        (Boundary::Option(_, inner), Value::Ctor(_, c, fields)) => {
            *c == 0 || proofs_hold(g, inner, &fields[0])
        }
        // Every value in the tree: `Bin size left key value right`.
        (Boundary::Map(_, key, inner), Value::Ctor(_, 0, fields)) => {
            fn tree_holds(g: &View<'_>, key: &Boundary, inner: &Boundary, tree: &Value) -> bool {
                match tree {
                    Value::Ctor(_, 1, p) => {
                        tree_holds(g, key, inner, &p[1])
                            && proofs_hold(g, key, &p[2])
                            && proofs_hold(g, inner, &p[3])
                            && tree_holds(g, key, inner, &p[4])
                    }
                    _ => true,
                }
            }
            match quot_mk_rep(&fields[0]) {
                Some(Value::Ctor(_, 0, raw)) => tree_holds(g, key, inner, &raw[0]),
                _ => false,
            }
        }
        (Boundary::Data(d, args), Value::Ctor(_, c, fields)) => {
            let data = g.data(*d);
            // Parameters are types, which nothing at runtime looks at.
            let params: Vec<Value> = data.params().iter().map(|_| Value::Refl).collect();
            let checked = data.validators().iter().filter(|v| v.ctor == *c).all(|v| {
                let mut env = params.clone();
                env.extend(fields[..v.field].iter().cloned());
                decision_holds(g, eval(g, &env, &v.decision).unwrap())
            });
            let runtime = fields
                .iter()
                .zip(&data.ctors()[*c].field_erased)
                .filter(|(_, erased)| !**erased);
            let all = field_boundaries(g, *d, args).expect("the fields cross the boundary");
            checked
                && all[*c]
                    .iter()
                    .zip(runtime)
                    .all(|((_, fb), (v, _))| proofs_hold(g, fb, v))
        }
        // The bound the type's proof field states.
        (Boundary::SafeNat, Value::Ctor(_, _, fields)) => {
            nat_of(g, &fields[0]) <= BigUint::from(MAX_SAFE)
        }
        (Boundary::SafeInt, Value::Ctor(_, _, fields)) => match &fields[0] {
            // `OfNat n` is `n`, and `NegSucc n` is `-n - 1`, so both are in
            // bounds up to 2^53 - 1 in magnitude.
            Value::Ctor(_, 0, inner) => nat_of(g, &inner[0]) <= BigUint::from(MAX_SAFE),
            Value::Ctor(_, _, inner) => nat_of(g, &inner[0]) < BigUint::from(MAX_SAFE),
            _ => panic!("an evaluated `Int`"),
        },
        _ => true,
    }
}

/// 2^53 - 1: the largest whole number a JS `number` holds exactly.
const MAX_SAFE: u64 = 9_007_199_254_740_991;

fn nat_of(g: &View<'_>, v: &Value) -> BigUint {
    stitchwort_core::native::as_nat(g, v)
        .expect("evaluates")
        .expect("an evaluated `Nat`")
}

/// Characters where JavaScript's strings and Stitchwort's text disagree
/// about length, order or iteration, and ordinary ones for contrast.
const AWKWARD_CHARS: &[char] = &[
    'a',
    'Z',
    '0',
    '7',
    ' ',
    ',',
    '\t',
    '\n',
    '\r',
    '\0',
    'é',
    '\u{301}',
    '\u{d7ff}',
    '\u{e000}',
    '\u{fdd0}',
    '\u{fffe}',
    '\u{ffff}',
    '\u{10000}',
    '\u{1f600}',
    '\u{10ffff}',
    '\u{2028}',
    '\u{a0}',
];

/// A random `Char`, built as the evaluator builds one (its proof is erased
/// at runtime, so a placeholder will do).
fn random_char(g: &View<'_>, rng: &mut Rng) -> Value {
    let c = AWKWARD_CHARS[rng.below(AWKWARD_CHARS.len())];
    let code = Value::Nat(std::rc::Rc::new(BigUint::from(u32::from(c))));
    Value::Ctor(
        g.find_data("Char").expect("prelude type"),
        0,
        vec![code, Value::Refl].into(),
    )
}

/// Parses `[["a","b"],["c","d"]]` as printed by the script. The strings are
/// themselves JSON, compared as opaque text.
fn parse_pairs(json: &str) -> Vec<(String, String)> {
    let mut strings = Vec::new();
    let mut chars = json.chars();
    while let Some(c) = chars.next() {
        if c == '"' {
            let mut s = String::new();
            while let Some(c) = chars.next() {
                match c {
                    '\\' => s.push(chars.next().expect("escaped character")),
                    '"' => break,
                    c => s.push(c),
                }
            }
            strings.push(s);
        }
    }
    strings
        .chunks(2)
        .map(|pair| (pair[0].clone(), pair[1].clone()))
        .collect()
}

/// DESIGN.md §12: decoders copy their input, reading each property once, and
/// refuse inputs that contain themselves rather than recursing forever.
#[test]
fn decoders_refuse_cycles_and_read_each_property_once() {
    let examples = examples();
    let trees = example(&examples, "trees.sw");
    let shapes = example(&examples, "shapes.sw");
    let script = r#"
import * as trees from "./trees.mjs";
import * as shapes from "./shapes.mjs";
import assert from "node:assert/strict";

// A tree that contains itself is refused cleanly.
const loop = { $tag: "Node", left: null, right: { $tag: "Leaf" } };
loop.left = loop;
assert.throws(() => trees.leaves(loop), (e) => e instanceof trees.StitchwortInputError && /contains itself/.test(e.message));

// Sharing without a cycle is fine: both children are the same object.
const leaf = { $tag: "Leaf" };
assert.equal(trees.leaves({ $tag: "Node", left: leaf, right: leaf }), 2n);

// Each property is read exactly once, so a getter can't change its answer
// between validation and use.
let reads = 0;
const sneaky = { $tag: "Square", get side() { reads += 1; return reads === 1 ? 3n : 1000n; } };
assert.equal(shapes.area(sneaky), 9n);
assert.equal(reads, 1);

// Mutating the input after the call can't affect a result already computed,
// and a list is copied before use.
const list = [{ $tag: "Square", side: 2n }];
const result = shapes.areas(list);
list[0].side = 100n;
assert.deepEqual(result, [4n]);

// Wrong shapes are refused with a path to the problem.
assert.throws(() => shapes.area({ $tag: "Circle" }), / arg0: unknown \$tag "Circle"; expected "Square" or "Rect"$/);
assert.throws(() => shapes.area({}), / arg0: no \$tag; expected "Square" or "Rect"$/);
assert.throws(() => shapes.area({ $tag: "x".repeat(1000) }), (e) => e.message.length < 120);
// An inherited property isn't a tag.
assert.throws(() => shapes.area({ $tag: "toString" }), /unknown \$tag "toString"/);
assert.throws(() => shapes.areas([{ $tag: "Rect", width: 1n, height: -1n }]), /\[0\]\.height: expected a non-negative bigint/);
console.log("ok");
"#;
    run_script(
        "decoders",
        &[("trees.mjs", trees), ("shapes.mjs", shapes)],
        script,
    );
}

/// DESIGN.md §12: decoders read only an object's own properties, so nothing
/// comes from a prototype (including `Object.prototype`, which any code can
/// add to). Any prototype is fine otherwise, as are extra properties, frozen
/// objects and getters; a getter that throws is the input's fault.
#[test]
fn decoders_read_only_own_properties() {
    let examples = examples();
    let script = r#"
import * as trees from "./trees.mjs";
import * as shapes from "./shapes.mjs";
import assert from "node:assert/strict";

// Each module has its own error classes.
const inputError = (e) =>
  e instanceof shapes.StitchwortInputError || e instanceof trees.StitchwortInputError;
const refused = (f, pattern) => assert.throws(f, (e) => inputError(e) && pattern.test(e.message));

// An inherited tag, or field, isn't the object's own.
refused(() => trees.leaves(Object.create({ $tag: "Leaf" })),
  /^arg0: its \$tag is inherited, not its own property$/);
const inheritsSide = Object.create({ side: 3n });
inheritsSide.$tag = "Square";
refused(() => shapes.area(inheritsSide), /^arg0\.side: inherited, not the object's own property$/);
refused(() => shapes.area({ $tag: "Square" }), /^arg0\.side: missing$/);
// So adding to `Object.prototype` can't fill in a missing field.
Object.prototype.side = 3n;
try {
  refused(() => shapes.area({ $tag: "Square" }), /^arg0\.side: inherited, not the object's own property$/);
} finally {
  delete Object.prototype.side;
}
// Nor a class's getter.
class Square {
  get $tag() { return "Square"; }
  side = 2n;
}
refused(() => shapes.area(new Square()), /^arg0: its \$tag is inherited, not its own property$/);

// Own properties are fine, whatever the prototype: none, or a class's.
const bare = Object.create(null);
bare.$tag = "Square";
bare.side = 3n;
assert.equal(shapes.area(bare), 9n);
class Rect {
  constructor(width, height) {
    this.$tag = "Rect";
    this.width = width;
    this.height = height;
  }
  area() { return this.width * this.height; }
}
assert.equal(shapes.area(new Rect(2n, 5n)), 10n);
// Extra properties are ignored, as TypeScript allows them.
assert.equal(shapes.area({ $tag: "Square", side: 2n, colour: "red" }), 4n);
// Frozen objects and arrays are fine.
assert.deepEqual(shapes.areas(Object.freeze([Object.freeze({ $tag: "Square", side: 2n })])), [4n]);

// A getter that throws refuses the input, with the error as the cause, even
// an error that would otherwise mean running out of resources.
const boom = new Error("boom");
assert.throws(() => shapes.area({ $tag: "Square", get side() { throw boom; } }),
  (e) => e instanceof shapes.StitchwortInputError && e.message === "arg0.side: reading it threw Error: boom" && e.cause === boom);
assert.throws(() => shapes.area({ $tag: "Square", get side() { throw new RangeError("deep"); } }),
  (e) => e instanceof shapes.StitchwortInputError && /^arg0\.side: reading it threw RangeError: deep$/.test(e.message));
refused(() => shapes.area({ get $tag() { throw "a string"; } }), /^arg0: reading it threw a string$/);
// A getter whose answer changes is read once, even if its object is reached
// twice.
let reads = 0;
const shared = { $tag: "Node", left: { $tag: "Leaf" }, get right() { reads += 1; return reads === 1 ? { $tag: "Leaf" } : 7; } };
assert.equal(trees.leaves({ $tag: "Node", left: shared, right: shared }), 4n);
assert.equal(reads, 1);

// Arrays and objects aren't interchangeable, and an array can't have holes
// (which would be read from `Array.prototype`).
refused(() => shapes.area(["Square", 2n]), /^arg0: expected a Shape object, not an array$/);
refused(() => shapes.areas({ 0: { $tag: "Square", side: 2n }, length: 1 }), /^arg0: expected an array$/);
refused(() => shapes.areas([{ $tag: "Square", side: 2n }, , { $tag: "Square", side: 2n }]), /^arg0\[1\]: a hole in the array$/);
Array.prototype[0] = { $tag: "Square", side: 2n };
try {
  refused(() => shapes.areas(new Array(1)), /^arg0\[0\]: a hole in the array$/);
} finally {
  delete Array.prototype[0];
}
console.log("ok");
"#;
    run_script(
        "own",
        &[
            ("trees.mjs", example(&examples, "trees.sw")),
            ("shapes.mjs", example(&examples, "shapes.sw")),
        ],
        script,
    );
}

/// `Option T` at the boundary (D582): `T | undefined`, and an optional
/// property in a record's field; `null` is refused; a nested `Option` keeps
/// the tagged object.
#[test]
fn options_cross_the_boundary_as_undefined() {
    let examples = examples();
    let session = example(&examples, "options.sw");
    let dts = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds")
        .dts;
    for declaration in [
        "export type Profile = { readonly name: string; readonly nick?: string; readonly age?: bigint };",
        "export type Cap = { readonly cap?: number };",
        "export type Peek = { readonly items: (bigint | undefined)[]; readonly extra?: (bigint | undefined)[] };",
        "export type Both =\n  | { readonly $tag: \"MkBoth\"; readonly left: bigint | undefined; readonly right: string };",
        "export declare function withNick(p: Profile, n: string | undefined): Profile;",
        "export declare function halve(arg0: bigint | undefined): bigint | undefined;",
        "export declare function wrap(x: bigint | undefined): Option<bigint> | undefined;",
        "export declare function unwrap(arg0: Option<bigint> | undefined): bigint | undefined;",
        "export declare function markAll(xs: readonly bigint[]): (bigint | undefined)[];",
        "export declare function capOf(c: Cap): number | undefined;",
    ] {
        assert!(dts.contains(declaration), "{declaration}\n{dts}");
    }
    let script = r#"
import * as m from "./options.mjs";
import assert from "node:assert/strict";

const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message));

// A record's field: a missing property and `undefined` are `None`.
assert.equal(m.nickname({ name: "Ada" }), "Ada");
assert.equal(m.nickname({ name: "Ada", nick: undefined }), "Ada");
assert.equal(m.nickname({ name: "Ada", nick: "Countess" }), "Countess");
// An empty string is a value, not `None`.
assert.equal(m.nickname({ name: "Ada", nick: "" }), "");
// `None` is no property (not one set to `undefined`); `Some` is the value.
const without = m.withNick({ name: "Ada", nick: "A", age: 36n }, undefined);
assert.deepEqual(Object.keys(without), ["name", "age"]);
assert.equal(Object.hasOwn(without, "nick"), false);
assert.deepEqual(without, { name: "Ada", age: 36n });
const withIt = m.withNick({ name: "Ada" }, "A");
assert.deepEqual(Object.keys(withIt), ["name", "nick"]);
assert.deepEqual(withIt, { name: "Ada", nick: "A" });
// `null` is refused, in a field and as an argument; so is an inherited field.
refused(() => m.nickname({ name: "Ada", nick: null }), /^p\.nick: expected a value or undefined, not null$/);
refused(() => m.withNick({ name: "Ada" }, null), /^n: expected a value or undefined, not null$/);
refused(() => m.nickname({ name: "Ada", nick: 5 }), /^p\.nick: expected a string$/);
refused(() => m.nickname({ name: "Ada", age: "x" }), /^p\.age: expected a non-negative bigint$/);
refused(() => m.nickname(Object.create({ name: "Ada" })), /^p\.name: inherited, not the object's own property$/);
refused(() => m.nickname({ name: "Ada", __proto__: { nick: "x" } }), /^p\.nick: inherited, not the object's own property$/);
// A required field is still required.
refused(() => m.nickname({ nick: "x" }), /^p\.name: missing$/);

// Argument and result.
assert.equal(m.halve(8n), 4n);
assert.equal(m.halve(undefined), undefined);
assert.equal(m.halve(0n), 0n);
refused(() => m.halve(null), /^arg0: expected a value or undefined, not null$/);
refused(() => m.halve(8), /^arg0: expected a non-negative bigint$/);
refused(() => m.halve({ $tag: "Some", value: 8n }), /^arg0: expected a non-negative bigint$/);

// Nested: only the outer `Option` is `T | undefined`.
assert.equal(m.wrap(undefined).$tag, "None");
assert.deepEqual(m.wrap(undefined), { $tag: "None" });
assert.deepEqual(m.wrap(1n), { $tag: "Some", value: 1n });
assert.deepEqual(m.wrap(undefined), { $tag: "None" });
assert.deepEqual(m.unwrap(undefined), undefined);
assert.deepEqual(m.unwrap({ $tag: "None" }), 0n);
assert.deepEqual(m.unwrap({ $tag: "Some", value: 5n }), 5n);
refused(() => m.unwrap(null), /^arg0: expected a value or undefined, not null$/);
refused(() => m.unwrap({ $tag: "Some" }), /^arg0\.value: missing$/);
refused(() => m.unwrap({ $tag: "Some", value: null }), /^arg0\.value: expected a non-negative bigint$/);
refused(() => m.unwrap(5n), /^arg0: expected a Option object$/);

// A list's elements: `(T | undefined)[]`, with a hole in the array refused.
assert.deepEqual(m.keepSome([1n, undefined, 3n]), [1n, 3n]);
assert.deepEqual(m.markAll([1n, 2n, 3n]), [undefined, 2n, 3n]);
assert.equal(m.markAll([1n]).length, 1);
assert.equal(0 in m.markAll([1n]), true);
refused(() => m.keepSome([1n, null]), /^arg0\[1\]: expected a value or undefined, not null$/);
refused(() => m.keepSome([1n, "2"]), /^arg0\[1\]: expected a non-negative bigint$/);
refused(() => m.keepSome([1n, , 3n]), /^arg0\[1\]: a hole in the array$/);

// In a record, around lists and other options; round trip.
const peek = { items: [1n, undefined], extra: [undefined] };
assert.deepEqual(m.peek(peek), peek);
assert.deepEqual(m.peek({ items: [] }), { items: [] });
assert.equal(Object.hasOwn(m.peek({ items: [] }), "extra"), false);
assert.deepEqual(m.peek({ items: [], extra: [] }), { items: [], extra: [] });
refused(() => m.peek({ items: [], extra: [null] }), /^p\.extra\[0\]: expected a value or undefined, not null$/);

// A constructor's field is not a record's: present, as `T | undefined`.
assert.deepEqual(m.swapSides({ $tag: "MkBoth", left: undefined, right: "xy" }), { $tag: "MkBoth", left: 2n, right: "none" });
assert.deepEqual(m.swapSides({ $tag: "MkBoth", left: 7n, right: "xy" }), { $tag: "MkBoth", left: 2n, right: "7" });
refused(() => m.swapSides({ $tag: "MkBoth", right: "x" }), /^arg0\.left: missing$/);
refused(() => m.swapSides({ $tag: "MkBoth", left: null, right: "x" }), /^arg0\.left: expected a value or undefined, not null$/);

// A proof field about an optional one is checked after it's decoded.
assert.equal(m.required({ value: 3n }), 3n);
refused(() => m.required({}), /^r: proof field `ok` \(`Present value`\) doesn't hold$/);
refused(() => m.required({ value: undefined }), /^r: proof field `ok`/);

// `SafeNat` inside an optional property: a `number`.
assert.equal(m.capOf({ cap: 7 }), 7);
assert.equal(m.capOf({}), undefined);
assert.equal(m.capOf({ cap: 0 }), 0);
refused(() => m.capOf({ cap: 7n }), /^c\.cap: expected a number$/);
refused(() => m.capOf({ cap: 2 ** 53 }), /^c\.cap: expected a whole number from 0 to 9007199254740991$/);
refused(() => m.capOf({ cap: null }), /^c\.cap: expected a value or undefined, not null$/);
console.log("ok");
"#;
    run_script("options", &[("options.mjs", session)], script);
}

/// Records at the boundary (docs/proposals/records.md §11): plain objects
/// without a tag, keys in declared order, decoded as strictly as other data,
/// and proof fields re-established by their decision procedures.
#[test]
fn records_cross_the_boundary_strictly() {
    let examples = examples();
    let script = r#"
import * as r from "./records.mjs";
import assert from "node:assert/strict";

const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof r.StitchwortInputError && pattern.test(e.message));

// Out: a plain object, keys in declared order, no tag, proofs left out.
const ada = r.birthday({ name: "Ada", age: 36n });
assert.deepEqual(ada, { name: "Ada", age: 37n });
assert.deepEqual(Object.keys(r.birthday({ age: 1n, name: "x" })), ["name", "age"]);
assert.equal(Object.getPrototypeOf(ada), Object.prototype);
assert.deepEqual(r.sorted([1n, 2n]), { items: [1n, 2n] });
// Awkward keys: `tag` is an ordinary key; `__proto__` is still escaped.
const w = r.weird({ tag: "t", $__proto__: 1n, constructor: 2n, x$: 3n });
assert.deepEqual(Object.keys(w), ["tag", "$__proto__", "constructor", "x$"]);
assert.equal(w.tag, "t!");
assert.equal(Object.getPrototypeOf(w), Object.prototype);

// In: own properties only, every field present, extra ones ignored.
assert.equal(r.greet({ name: "Ada", age: 36n, email: "ada@example.com" }), "Hello, Ada");
refused(() => r.greet({ name: "Ada" }), /^p\.age: missing$/);
refused(() => r.greet(Object.create({ name: "Ada", age: 36n })), /^p\.name: inherited, not the object's own property$/);
refused(() => r.greet(["Ada", 36n]), /^p: expected a Person object, not an array$/);
refused(() => r.greet({ tag: "Person.mk", name: "Ada", age: -1n }), /^p\.age: /);
let reads = 0;
assert.equal(r.greet({ get name() { reads += 1; return "Ada"; }, age: 1n }), "Hello, Ada");
assert.equal(reads, 1);
refused(() => r.team({ lead: { name: "Ada" }, size: 1n }), /^t\.lead\.age: missing$/);

// Proof fields: checked after the fields they're about are decoded.
assert.deepEqual(r.smallest({ items: [1n, 4n] }), 1n);
refused(() => r.smallest({ items: [4n, 1n] }), /^arg0: proof field `ok` \(`IsSorted items`\) doesn't hold$/);
assert.equal(r.total({ items: [5n, 6n], size: 2n }), 2n);
refused(() => r.total({ items: [5n, 6n], size: 3n }), /^s: proof field `ok` \(`List.length items = size`\) doesn't hold$/);
// A proof passed in anyway is ignored, not trusted.
refused(() => r.total({ items: [], size: 1n, ok: true }), /^s: proof field `ok`/);
console.log("ok");
"#;
    run_script(
        "records",
        &[("records.mjs", example(&examples, "records.sw"))],
        script,
    );
}

/// The library's `Rat` crosses as the record it is, `{ num, den }`, so its
/// proof fields are checked on the way in as any record's are: a zero
/// denominator, or a pair not in lowest terms, is refused naming the argument
/// and the field, wherever the `Rat` is. Code given a decoded `Rat` can rely
/// on its invariant, which `==` (field by field) and every theorem about
/// `Rat` need (SW-6230).
#[test]
fn rats_are_checked_at_the_boundary() {
    let source = "\
import Std (Rat)

type Point = { x: Rat, y: Rat }

export def same (a: Rat) (b: Rat): Bool := a == b
export def half: Rat := 1 / 2
export def sum (a: Rat) (b: Rat): Rat := a + b
export def xOf (p: Point): Rat := p.x
export def count (xs: List Rat): Nat := xs.length
";
    let mut session = new_session();
    session
        .load("rats.sw", source)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let script = r#"
import * as m from "./rats.mjs";
import assert from "node:assert/strict";

const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message), pattern.source);

// Out: lowest terms, sign on the numerator, no proofs.
assert.deepEqual(m.half(), { num: 1n, den: 2n });
assert.deepEqual(Object.keys(m.half()), ["num", "den"]);
assert.deepEqual(m.sum({ num: 1n, den: 3n }, { num: 1n, den: 6n }), { num: 1n, den: 2n });
assert.deepEqual(m.sum({ num: -1n, den: 2n }, { num: 1n, den: 2n }), { num: 0n, den: 1n });
assert.equal(m.same({ num: -3n, den: 4n }, { num: -3n, den: 4n }), true);

// In: a zero denominator and an unreduced pair are refused, not normalised.
const denPos = /proof field `denPos` \(`0 < den`\) doesn't hold$/;
const reduced = /proof field `reduced` \(`Nat\.gcd \(Int\.natAbs num\) den = 1`\) doesn't hold$/;
refused(() => m.same({ num: 1n, den: 0n }, { num: 1n, den: 2n }), new RegExp("^a: " + denPos.source));
refused(() => m.same({ num: 0n, den: 0n }, { num: 0n, den: 1n }), new RegExp("^a: " + denPos.source));
refused(() => m.same({ num: 1n, den: 2n }, { num: 2n, den: 4n }), new RegExp("^b: " + reduced.source));
refused(() => m.same({ num: 0n, den: 5n }, { num: 0n, den: 1n }), new RegExp("^a: " + reduced.source));
refused(() => m.same({ num: -2n, den: 2n }, { num: -1n, den: 1n }), new RegExp("^a: " + reduced.source));
refused(() => m.same({ num: 1n, den: -2n }, { num: 1n, den: 2n }), /^a\.den: expected a non-negative bigint$/);
refused(() => m.same({ num: 1n }, { num: 1n, den: 2n }), /^a\.den: missing$/);
// Inside records and lists too, with the path.
refused(() => m.xOf({ x: { num: 2n, den: 2n }, y: { num: 0n, den: 1n } }), new RegExp("^p\\.x: " + reduced.source));
refused(() => m.count([{ num: 1n, den: 1n }, { num: 1n, den: 0n }]), new RegExp("^xs\\[1\\]: " + denPos.source));
// Proofs passed in anyway are ignored, not trusted.
refused(() => m.same({ num: 2n, den: 4n, denPos: true, reduced: true }, { num: 1n, den: 2n }), new RegExp("^a: " + reduced.source));
console.log("ok");
"#;
    run_script("rats", &[("rats.mjs", &session)], script);
}

/// Attributes at the boundary (docs/proposals/attributes.md §9.2,
/// `examples/extract/attributes.sw`): the codec reads and writes the names
/// they give, each property once, and messages name the JS keys; a tag value
/// that is a property of `Object.prototype` dispatches correctly, and one
/// that isn't a constructor's is refused.
#[test]
fn attributes_cross_the_boundary_as_declared() {
    let examples = examples();
    let attributes = example(&examples, "attributes.sw");
    let script = r#"
import * as m from "./attributes.mjs";
import assert from "node:assert/strict";
const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message), pattern.source);

// Tag key, tag values and field keys all differ from the Stitchwort names.
const circle = { type: "CIRCLE", radius: 2n, center_x: 1n };
assert.equal(m.area(circle), 5n);
assert.deepEqual(m.grow(circle), { type: "CIRCLE", radius: 3n, center_x: 1n });
assert.deepEqual(Object.keys(m.grow(circle)), ["type", "radius", "center_x"]);
assert.deepEqual(m.grow({ type: "DOT" }), { type: "DOT" });
assert.equal(m.describe(circle), "Circle 2 1");

// The tag and each field are read once.
let reads = 0;
const counted = { get type() { reads++; return "CIRCLE"; }, get radius() { reads++; return 1n; }, center_x: 0n };
assert.equal(m.area(counted), 1n);
assert.equal(reads, 2);

// Messages say the JS names.
refused(() => m.area({ radius: 1n }), /^arg0: no type; expected "DOT", "CIRCLE" or "POLYGON"$/);
refused(() => m.area({ type: "Circle" }), /^arg0: unknown type "Circle"; expected "DOT", "CIRCLE" or "POLYGON"$/);
refused(() => m.area({ $tag: "CIRCLE", radius: 1n, center_x: 1n }), /^arg0: no type;/);
refused(() => m.area({ type: "CIRCLE", radius: 1n, centerX: 1n }), /^arg0\.center_x: missing$/);
refused(() => m.area({ type: "CIRCLE", radius: 1n, center_x: -1n }), /^arg0\.center_x: expected a non-negative bigint$/);
refused(() => m.render({ type: "svg", items: [{ type: "CIRCLE", radius: 1n }] }), /^d\.items\[0\]\.center_x: missing$/);
refused(() => m.render({ kind: "svg", items: [] }), /^d\.type: missing$/);

// Records: keys as declared.
assert.deepEqual(m.rename({ type: "a", items: [] }), { type: "a2", items: [] });
assert.equal(m.render({ type: "svg", items: [{ type: "DOT" }] }), 4n);

// Each constructor's keys are its own.
assert.deepEqual(m.flip({ kind: "Note", note_id: 3n, body: "b" }), { kind: "Picture", picture_id: 3n, url: "b" });

// Tag values that are properties of every object.
assert.deepEqual(m.odd({ $tag: "__proto__", "a-b": "x" }), { $tag: "__proto__", "a-b": "x" });
assert.equal(Object.getPrototypeOf(m.odd({ $tag: "__proto__", "a-b": "x" })), Object.prototype);
assert.deepEqual(m.odd({ $tag: "constructor", tag: 1n }), { $tag: "constructor", tag: 1n });
assert.deepEqual(m.odd({ $tag: "toString" }), { $tag: "toString" });
refused(() => m.odd({ $tag: "hasOwnProperty" }), /unknown \$tag "hasOwnProperty"/);
refused(() => m.odd({ $tag: "valueOf" }), /unknown \$tag "valueOf"/);
refused(() => m.odd({ $tag: "Constructor", tag: 1n }), /unknown \$tag "Constructor"/);
console.log("ok");
"#;
    run_script("attributes", &[("attributes.mjs", attributes)], script);
}

/// `@[js.optional]` on a constructor's `Option` field
/// (docs/proposals/attributes.md, "As built (stage 2)"): a missing key or
/// `undefined` is `None`, `None` is no key, `null` is refused.
#[test]
fn optional_variant_fields_cross_as_missing_keys() {
    let examples = examples();
    let app = example(&examples, "app-types.sw");
    let script = r#"
import * as m from "./app.mjs";
import assert from "node:assert/strict";
const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message), pattern.source);

// A missing key, an explicit `undefined` and a value.
assert.equal(m.area({ kind: "circle", radius: 2n }), 4n);
assert.equal(m.area({ kind: "circle", radius: 2n, fill: undefined }), 4n);
assert.equal(m.area({ kind: "circle", radius: 2n, fill: "red" }), 4n);
assert.equal(m.tag({ kind: "circle", radius: 2n }), undefined);
assert.equal(m.tag({ kind: "circle", radius: 2n, fill: "red" }), "red");

// `None` is no key, not a key holding `undefined`.
const none = m.recolour({ kind: "circle", radius: 2n, fill: "red" });
assert.deepEqual(none, { kind: "circle", radius: 2n });
assert.deepEqual(Object.keys(none), ["kind", "radius"]);
assert.equal("fill" in none, false);
assert.deepEqual(m.recolour({ kind: "circle", radius: 2n }), { kind: "circle", radius: 2n, fill: "black" });
assert.deepEqual(m.recolour({ kind: "dot" }), { kind: "dot" });

// The key is the field's own (`js.name`), per constructor.
assert.deepEqual(m.recolour({ kind: "polygon", points: [], fillColour: "x" }), { kind: "polygon", points: [], fillColour: "grey" });
assert.deepEqual(m.recolour({ kind: "polygon", points: [], fill: "x" }), { kind: "polygon", points: [], fillColour: "grey" });
assert.equal(m.tag({ kind: "polygon", points: [], fillColour: "x" }), "x");
assert.equal(m.tag({ kind: "polygon", points: [], fill: "x" }), undefined);

// `null` is not `undefined`, and the value is checked as an `Option`'s.
refused(() => m.area({ kind: "circle", radius: 2n, fill: null }), /^arg0\.fill: expected a value or undefined, not null$/);
refused(() => m.area({ kind: "circle", radius: 2n, fill: 3n }), /^arg0\.fill: expected a string$/);
refused(() => m.area({ kind: "polygon", points: [], fillColour: null }), /^arg0\.fillColour: expected a value or undefined, not null$/);
// Only an own property counts: an inherited one is refused, not read.
refused(() => m.area(Object.assign(Object.create({ fill: "x" }), { kind: "circle", radius: 1n })), /^arg0\.fill: inherited, not the object's own property$/);
// Required fields stay required.
refused(() => m.area({ kind: "circle" }), /^arg0\.radius: missing$/);
refused(() => m.area({ kind: "polygon", fillColour: "x" }), /^arg0\.points: missing$/);

// The property is read once.
let reads = 0;
const counted = { kind: "circle", radius: 1n, get fill() { reads++; return "x"; } };
assert.equal(m.area(counted), 1n);
assert.equal(reads, 1);

// A record's `Option` field was always an optional property.
assert.equal(m.total({ id: 1n, lines: [{ sku: "a", quantity: 1n }] }), 1n);
const coupon = m.withCoupon({ id: 1n, lines: [], coupon: undefined });
assert.deepEqual(coupon, { id: 1n, lines: [], coupon: "SAVE" });

// Arrays handed back are fresh and mutable, so `T[]` is safe to give.
const lines = [{ sku: "a", quantity: 1n }];
const out = m.withCoupon({ id: 1n, lines, coupon: "x" });
assert.notEqual(out.lines, lines);
assert.equal(Object.isFrozen(out.lines), false);
out.lines.push({ sku: "b", quantity: 2n });
assert.equal(lines.length, 1);
assert.equal(m.countItems(Object.freeze([{ sku: "a", quantity: 1n }])), 1n);
console.log("ok");
"#;
    run_script("optional-fields", &[("app.mjs", app)], script);
}

/// Fields with defaults at the boundary (docs/proposals/named-arguments.md
/// §5.3, D1114): a missing property is the default, run by the decoder from
/// the fields before it; a present one, `undefined` included, is decoded as
/// given, so for an `Option` field `undefined` is `None`. A result has every
/// field, a defaulted `Option` field holding `None` as `undefined`, so a
/// round trip keeps it (acceptance invariant 10). The general decoder, which
/// the fast one hands over to, agrees.
#[test]
fn defaulted_fields_may_be_left_out_going_in() {
    let examples = examples();
    let app = example(&examples, "field-defaults.sw");
    let script = r#"
import * as m from "./app.mjs";
import assert from "node:assert/strict";
const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message), pattern.source);

// Missing properties are their defaults; present ones are decoded as given.
assert.deepEqual(m.bounds({ stop: 10n }), [0n, 10n, 1n]);
assert.deepEqual(m.bounds({ start: 2n, stop: 10n, step: 3n }), [2n, 10n, 3n]);
// A field without a default is still required.
refused(() => m.bounds({ start: 2n }), /^options\.stop: missing$/);
// A present `undefined` asks for no default: for a field that isn't an
// `Option`, it's a wrong value.
refused(() => m.bounds({ stop: 10n, step: undefined }), /^options\.step: expected a non-negative bigint$/);
// Only an own property counts, as for every field.
refused(() => m.bounds(Object.assign(Object.create({ step: 2n }), { stop: 1n })), /^options\.step: inherited, not the object's own property$/);
// A result has every field.
assert.deepEqual(m.widen({ stop: 4n }), { start: 0n, stop: 14n, step: 1n });

// A defaulted `Option`: missing is the default, `undefined` is `None`, and
// `null` is neither.
assert.equal(m.colourOf({}), "blue");
assert.equal(m.colourOf({ colour: undefined }), undefined);
assert.equal(m.colourOf({ colour: "red" }), "red");
refused(() => m.colourOf({ colour: null }), /^config\.colour: expected a value or undefined, not null$/);
// On output it's always present, `None` as `undefined`, so a round trip
// keeps `None` rather than turning it into the default.
const none = m.echo({ colour: undefined });
assert.deepEqual(Object.keys(none), ["colour"]);
assert.equal(none.colour, undefined);
assert.equal(m.colourOf(none), undefined);
assert.deepEqual(m.echo(none), none);
assert.deepEqual(m.echo({}), { colour: "blue" });
// An `Option` field without a default keeps its encoding: missing and
// `undefined` are `None`, and `None` is no property.
assert.deepEqual(Object.keys(m.echo({ nick: undefined })), ["colour"]);
assert.deepEqual(m.echo({ nick: "Al" }), { colour: "blue", nick: "Al" });

// Defaults computed from the fields before them, given or defaulted.
assert.deepEqual(m.area({ width: 3n }), [3n, 3n, 9n]);
assert.deepEqual(m.area({ width: 3n, height: 2n }), [3n, 2n, 6n]);
assert.deepEqual(m.area({ width: 3n, area: 7n }), [3n, 3n, 7n]);

// A constructor's field.
assert.equal(m.label({ $tag: "Circle", radius: 1n }), "circle");
assert.equal(m.label({ $tag: "Circle", radius: 1n, label: "wheel" }), "wheel");
refused(() => m.label({ $tag: "Circle" }), /^arg0\.radius: missing$/);

// All the way down: in a list, in a record, and as a type's argument.
assert.deepEqual(m.steps([{ name: "a", options: { stop: 3n } }, { name: "b", options: { stop: 3n, step: 2n } }]), [1n, 2n]);
assert.equal(m.boxLabel({ item: 1n }), "box");
assert.deepEqual(m.nested({ item: { stop: 2n } }), { item: { start: 0n, stop: 2n, step: 1n }, label: "box", extra: [] });

// The general decoder does the same: a getter that throws once makes the
// fast one give up, and the general one reads the input again.
const flaky = (value) => {
  let calls = 0;
  return { get() { if (calls++ === 0) throw new Error("once"); return value; }, calls: () => calls };
};
let g = flaky(3n);
assert.deepEqual(m.area(Object.defineProperty({}, "width", { get: g.get, enumerable: true })), [3n, 3n, 9n]);
assert.equal(g.calls(), 2);
g = flaky(undefined);
const generalNone = m.echo(Object.defineProperty({ colour: undefined }, "nick", { get: g.get, enumerable: true }));
assert.deepEqual(Object.keys(generalNone), ["colour"]);
assert.equal(g.calls(), 2);
g = flaky(undefined);
assert.equal(m.colourOf(Object.defineProperty({}, "nick", { get: g.get, enumerable: true })), "blue");
g = flaky(1n);
assert.equal(m.label(Object.defineProperty({ $tag: "Circle" }, "radius", { get: g.get, enumerable: true })), "circle");
g = flaky(3n);
assert.deepEqual(m.steps([{ name: "a", options: Object.defineProperty({}, "stop", { get: g.get, enumerable: true }) }]), [1n]);
g = flaky(2n);
assert.deepEqual(
  m.nested({ item: Object.defineProperty({}, "stop", { get: g.get, enumerable: true }) }),
  { item: { start: 0n, stop: 2n, step: 1n }, label: "box", extra: [] },
);
console.log("ok");
"#;
    run_script("field-defaults", &[("app.mjs", app)], script);
}

/// The two TypeScript shapes of a record with defaults (D1101): a parameter's
/// input shape may leave out the defaulted fields, `undefined` included for
/// a defaulted `Option`; a result's complete shape has every field, so
/// neither leaves anything out where the other would allow it.
#[test]
fn input_shapes_leave_out_defaulted_fields() {
    let examples = examples();
    let session = example(&examples, "field-defaults.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    let app = r#"
import { RangeOptions, RangeOptionsInput, Config, Job, bounds, widen, colourOf, echo, steps, nested } from "./module";

// An input may leave out defaulted fields, and give `undefined` to a
// defaulted `Option` field.
export const small: RangeOptionsInput = { stop: 10n };
export const b: bigint[] = bounds({ stop: 10n });
export const c1 = colourOf({});
export const c2 = colourOf({ colour: undefined });
export const c3 = colourOf({ colour: "red" });
export const j: bigint[] = steps([{ name: "a", options: { stop: 3n } }]);
export const n = nested({ item: { stop: 2n } });

// A result has every field: a defaulted `Option` one too, holding
// `undefined` for `None`.
export const wide: RangeOptions = widen({ stop: 1n });
export const step: bigint = wide.step;
export const config: Config = echo({});
export const colour: string | undefined = config.colour;
export const inner: bigint = n.item.step;

// A complete value is an input too.
export const again: bigint[] = bounds(wide);
export const echoed: Config = echo(config);

// @ts-expect-error a field without a default is still required
bounds({ start: 1n });
// @ts-expect-error a complete shape has every field
export const partial: RangeOptions = { stop: 1n };
// @ts-expect-error so does one inside another
export const job: Job = { name: "a", options: { stop: 1n } };
// @ts-expect-error a defaulted `Option` field is always present on output
export const noColour: Config = {};
// @ts-expect-error `null` isn't `undefined`
colourOf({ colour: null });
"#;
    let (ok, message) = tsc_check("field-defaults", app, &output.dts);
    assert!(ok, "{message}\n--- module.d.ts ---\n{}", output.dts);
}

/// The key acceptance test for matching an app's own TypeScript types: types
/// written by hand with `T[]` and `f?: T` in a discriminated union (a custom
/// tag from `js.tag`/`js.name`) and the generated ones are assignable both
/// ways, under `--strict --exactOptionalPropertyTypes`, and the app's objects
/// can be passed to exported functions. A `readonly` array is still accepted as
/// a list parameter. Without `js.optional`, or with `readonly` lists in a
/// declaration, it fails (the last checks below).
#[test]
fn generated_types_and_an_apps_types_are_mutually_assignable() {
    let examples = examples();
    let session = example(&examples, "app-types.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    let app = r#"
import { Shape, Order, area, recolour, withCoupon, countItems } from "./module";

// The app's own types.
type AppPoint = { x: bigint; y: bigint };
type AppShape =
  | { kind: "circle"; radius: bigint; fill?: string }
  | { kind: "polygon"; points: AppPoint[]; fillColour?: string }
  | { kind: "dot" };
type AppItem = { sku: string; quantity: bigint };
type AppOrder = { id: bigint; lines: AppItem[]; coupon?: string };

declare const shape: Shape;
declare const appShape: AppShape;
declare const order: Order;
declare const appOrder: AppOrder;

// Generated to app, and app to generated.
export const s1: AppShape = shape;
export const s2: Shape = appShape;
export const o1: AppOrder = order;
export const o2: Order = appOrder;

// The app's objects go straight into the exported functions, and what comes
// back goes straight into the app's types.
export const a: bigint = area(appShape);
export const r: AppShape = recolour(appShape);
export const w: AppOrder = withCoupon(appOrder);
export const mutable: AppItem[] = w.lines;

// A list parameter takes `readonly` and mutable arrays alike.
declare const frozen: readonly AppItem[];
export const n1: bigint = countItems(frozen);
export const n2: bigint = countItems([{ sku: "a", quantity: 1n }]);
"#;
    let run = |name: &str, app: &str, dts: &str| {
        let dir = TempFolder::new(&format!("stitchwort-app-types-{name}"));
        std::fs::write(dir.join("module.d.ts"), dts).expect("write declarations");
        std::fs::write(dir.join("app.ts"), app).expect("write app");
        let result = Command::new("tsc")
            .args([
                "--noEmit",
                "--strict",
                "--exactOptionalPropertyTypes",
                "module.d.ts",
                "app.ts",
            ])
            .current_dir(&dir)
            .output()
            .expect("run `tsc` (is it on the PATH? `nix develop` provides it)");
        (
            result.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&result.stdout),
                String::from_utf8_lossy(&result.stderr)
            ),
        )
    };
    let (ok, report) = run("good", app, &output.dts);
    assert!(
        ok,
        "the app's types and the generated ones aren't assignable:\n{report}\n{}",
        output.dts
    );
    // The test can fail: `readonly` lists in a declaration, as before.
    let readonly = output
        .dts
        .replace("points: Point[]", "points: readonly Point[]")
        .replace("lines: Item[]", "lines: readonly Item[]");
    assert_ne!(readonly, output.dts);
    let (ok, report) = run("readonly", app, &readonly);
    assert!(!ok, "readonly lists should not be assignable to `T[]`");
    assert!(report.contains("readonly"), "{report}");
    // And `f: T | undefined`, a required property, isn't `f?: T`.
    let required = output.dts.replace(
        "readonly fill?: string",
        "readonly fill: string | undefined",
    );
    assert_ne!(required, output.dts);
    let (ok, report) = run("required", app, &required);
    assert!(!ok, "a required property should not accept an optional one");
    assert!(report.contains("fill"), "{report}");
}

/// `@[js.enum]` (docs/proposals/attributes.md, "As built (stage 2b: string
/// unions)"): a type whose constructors have no fields is a plain string, in
/// every position. Decoding accepts exactly the listed strings.
#[test]
fn string_enums_cross_as_plain_strings() {
    let examples = examples();
    let enums = example(&examples, "string-enums.sw");
    let script = r#"
import * as m from "./enums.mjs";
import assert from "node:assert/strict";
const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message), pattern.source);

// As an argument and a result: `js.name` strings, and default ones.
assert.equal(m.toggle("IMPORTANT"), "SLIDE_TEXT");
assert.equal(m.toggle("SLIDE_TEXT"), "IMPORTANT");
assert.equal(m.rank("low"), 1n);
assert.equal(m.rank("high"), 2n);
assert.equal(m.colourOf("Green"), "Green");
assert.equal(m.fixed("Two"), "Two");

// In a record's field, inside an `Option` (`f?: "low" | "high"`), in a list.
assert.deepEqual(m.tickets(), [{ label: "IMPORTANT", priority: "high", tags: ["SLIDE_TEXT"] }]);
assert.equal(m.describe({ label: "IMPORTANT", priority: "low", tags: [] }), "low");
assert.equal(m.describe({ label: "IMPORTANT", tags: [] }), "no priority");
assert.equal(m.describe({ label: "IMPORTANT", priority: undefined, tags: ["IMPORTANT", "SLIDE_TEXT"] }), "no priority");

// As a constructor's field, with `js.optional` (no key for `None`).
assert.deepEqual(m.shout({ kind: "ping", label: "IMPORTANT" }), { kind: "ping", label: "SLIDE_TEXT" });
assert.deepEqual(m.shout({ kind: "ping", label: "IMPORTANT", urgency: "low" }), { kind: "ping", label: "SLIDE_TEXT", urgency: "low" });
assert.deepEqual(Object.keys(m.shout({ kind: "ping", label: "SLIDE_TEXT" })), ["kind", "label"]);
assert.deepEqual(m.shout({ kind: "pong" }), { kind: "pong" });

// In a dictionary.
assert.deepEqual(m.byLabel({ a: "IMPORTANT", b: "SLIDE_TEXT" }), { a: "IMPORTANT", b: "SLIDE_TEXT" });

// What comes back is a string, not an object.
assert.equal(typeof m.toggle("IMPORTANT"), "string");
assert.equal(typeof m.tickets()[0].label, "string");

// Anything but exactly a listed string is refused, naming the allowed ones
// and the path.
refused(() => m.toggle("important"), /^arg0: expected "IMPORTANT" or "SLIDE_TEXT", not "important"$/);
refused(() => m.toggle("SlideText"), /^arg0: expected "IMPORTANT" or "SLIDE_TEXT", not "SlideText"$/);
refused(() => m.toggle(""), /^arg0: expected "IMPORTANT" or "SLIDE_TEXT", not ""$/);
refused(() => m.toggle("IMPORTANT "), /^arg0: expected /);
refused(() => m.toggle(1n), /^arg0: expected "IMPORTANT" or "SLIDE_TEXT", not bigint$/);
refused(() => m.toggle(undefined), /^arg0: expected "IMPORTANT" or "SLIDE_TEXT", not undefined$/);
refused(() => m.toggle(null), /^arg0: expected "IMPORTANT" or "SLIDE_TEXT", not null$/);
refused(() => m.toggle(["IMPORTANT"]), /^arg0: expected .*, not object$/);
refused(() => m.toggle(new String("IMPORTANT")), /^arg0: expected .*, not object$/);
// The old object form is gone, whether it names the constructor or the string.
refused(() => m.toggle({ $tag: "Important" }), /^arg0: expected "IMPORTANT" or "SLIDE_TEXT", not object$/);
refused(() => m.toggle({ $tag: "IMPORTANT" }), /^arg0: expected .*, not object$/);
// The constructor's name isn't its string once `js.name` renamed it.
refused(() => m.rank("Low"), /^arg0: expected "low" or "high", not "Low"$/);
refused(() => m.colourOf("red"), /^c: expected "Red" or "Green", not "red"$/);
// Object keys of `Object.prototype` aren't strings of the type.
refused(() => m.toggle("__proto__"), /^arg0: expected /);
refused(() => m.toggle("toString"), /^arg0: expected /);
refused(() => m.toggle("constructor"), /^arg0: expected /);

// Nested positions give the path.
refused(() => m.describe({ label: "nope", tags: [] }), /^t\.label: expected "IMPORTANT" or "SLIDE_TEXT", not "nope"$/);
refused(() => m.describe({ label: "IMPORTANT", priority: "High", tags: [] }), /^t\.priority: expected "low" or "high", not "High"$/);
refused(() => m.describe({ label: "IMPORTANT", priority: null, tags: [] }), /^t\.priority: expected a value or undefined, not null$/);
refused(() => m.describe({ label: "IMPORTANT", tags: ["IMPORTANT", 3n] }), /^t\.tags\[1\]: expected /);
refused(() => m.shout({ kind: "ping", label: { $tag: "Important" } }), /^arg0\.label: expected "IMPORTANT" or "SLIDE_TEXT", not object$/);
refused(() => m.shout({ kind: "ping", label: "IMPORTANT", urgency: "urgent" }), /^arg0\.urgency: expected "low" or "high", not "urgent"$/);
refused(() => m.byLabel({ a: "IMPORTANT", b: "x" }), /^xs\.b: expected /);
console.log("ok");
"#;
    run_script("string-enums", &[("enums.mjs", enums)], script);
}

/// A string-literal union and a TypeScript `enum` of the same strings
/// (docs/proposals/attributes.md, "As built (stage 2b: string unions)"),
/// measured with `tsc --strict --exactOptionalPropertyTypes`:
///
/// - an app's enum member is assignable to the generated literal union
///   (so the app's values go straight into exported functions, and an app's
///   record with enum fields is assignable to the generated record);
/// - a string literal, and so the generated union, is NOT assignable to the
///   enum (so a result can't be assigned to a variable of the enum's type,
///   and the generated record isn't assignable to the app's own);
/// - the enum's template-literal type, `` `${AppLabel}` ``, is the same
///   union as the generated one, in both directions: an app's type test
///   compares against that, or maps the enum with it.
#[test]
fn an_apps_string_enums_meet_the_generated_unions() {
    let examples = examples();
    let session = example(&examples, "string-enums.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    assert!(
        output
            .dts
            .contains("export type Label = \"IMPORTANT\" | \"SLIDE_TEXT\";"),
        "{}",
        output.dts
    );
    let header = r#"
import { Label, Priority, Ticket, toggle, tickets, describe } from "./module";

// The app's own types: a string enum, and plain literal unions.
enum AppLabel { IMPORTANT = "IMPORTANT", SLIDE_TEXT = "SLIDE_TEXT" }
type AppPriority = "low" | "high";
type AppTicket = { label: AppLabel; priority?: AppPriority; tags: AppLabel[] };
// The same type with the enum written as its strings.
type WideLabel = `${AppLabel}`;
type WideTicket = { label: WideLabel; priority?: AppPriority; tags: WideLabel[] };

declare const label: Label;
declare const appLabel: AppLabel;
declare const wide: WideLabel;
declare const priority: Priority;
declare const appPriority: AppPriority;
declare const ticket: Ticket;
declare const appTicket: AppTicket;
declare const wideTicket: WideTicket;
"#;
    let good = format!(
        r#"{header}
// App to generated: an enum member is assignable to its literal.
export const l1: Label = appLabel;
export const t1: Ticket = appTicket;
export const l2: Label = AppLabel.IMPORTANT;
// Plain literal unions are assignable both ways.
export const p1: Priority = appPriority;
export const p2: AppPriority = priority;
// The enum's template-literal type is the generated union, both ways, so a
// type test compares against it.
export const w1: Label = wide;
export const w2: WideLabel = label;
export const w3: Ticket = wideTicket;
export const w4: WideTicket = ticket;
// The app's values go straight into exported functions.
export const r1: Label = toggle(appLabel);
export const r2: Label = toggle(AppLabel.SLIDE_TEXT);
export const r3: string = describe(appTicket);
// Results go into the widened types, or into the enum with a cast.
export const r4: WideLabel = toggle(appLabel);
export const r5: AppLabel = toggle(appLabel) as AppLabel;
export const r6: WideTicket[] = tickets();
// Comparing a result with an enum member is allowed.
export const r7: boolean = toggle(appLabel) === AppLabel.IMPORTANT;
"#
    );
    let (ok, report) = tsc_check("enums-good", &good, &output.dts);
    assert!(
        ok,
        "the app's enums and the generated unions don't meet:\n{report}\n{}",
        output.dts
    );
    // The other directions fail: a string literal isn't an enum member.
    let bad = |name: &str, statement: &str, mentions: &str| {
        let app = format!("{header}\n{statement}\n");
        let (ok, report) = tsc_check(name, &app, &output.dts);
        assert!(!ok, "`{statement}` should not type-check");
        assert!(report.contains("error TS"), "{report}");
        assert!(report.contains(mentions), "{report}");
    };
    bad("enums-l", "export const e1: AppLabel = label;", "AppLabel");
    bad(
        "enums-r",
        "export const e2: AppLabel = toggle(appLabel);",
        "AppLabel",
    );
    bad(
        "enums-t",
        "export const e3: AppTicket = ticket;",
        "AppLabel",
    );
    bad(
        "enums-lit",
        "export const e4: AppLabel = \"IMPORTANT\";",
        "AppLabel",
    );
    bad(
        "enums-a",
        "export const e5 = toggle(\"important\");",
        "important",
    );
}

/// Runs `tsc --strict --exactOptionalPropertyTypes` on `app.ts` and a
/// `module.d.ts`, giving whether it passed and its report.
fn tsc_check(name: &str, app: &str, dts: &str) -> (bool, String) {
    let dir = TempFolder::new(&format!("stitchwort-tsc-{name}"));
    std::fs::write(dir.join("module.d.ts"), dts).expect("write declarations");
    std::fs::write(dir.join("app.ts"), app).expect("write app");
    let result = Command::new("tsc")
        .args([
            "--noEmit",
            "--strict",
            "--exactOptionalPropertyTypes",
            "module.d.ts",
            "app.ts",
        ])
        .current_dir(&dir)
        .output()
        .expect("run `tsc` (is it on the PATH? `nix develop` provides it)");
    (
        result.status.success(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        ),
    )
}

/// `@[js.unboxed]` (docs/proposals/microtypes.md, "As built"): a microtype
/// crosses as its field's own JS form, in every position, its proof fields
/// checked; a map from one is a plain object whose keys are checked too. The
/// general codec (reached when the fast one gives up) agrees.
#[test]
fn microtypes_cross_as_their_field() {
    let examples = examples();
    let session = example(&examples, "microtypes.sw");
    let script = r#"
import * as m from "./micro.mjs";
import assert from "node:assert/strict";

const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message));

// A string in and out, not `{ value }`.
assert.equal(m.wrap("u1"), "u1");
assert.equal(m.unwrap("u1"), "u1");
assert.equal(m.same("u1", "u1"), true);
assert.equal(m.named("Ada"), "user Ada");
refused(() => m.unwrap({ value: "u1" }), /^u: expected a string$/);
refused(() => m.unwrap(7), /^u: expected a string$/);
refused(() => m.unwrap(undefined), /^u: expected a string$/);

// In a record (an `Option` field is optional), a constructor and a list.
const orders = [{ id: "o1", owner: "u1" }, { id: "o2", owner: "u2", helper: "u3" }];
assert.deepEqual(m.owners(orders), ["u1", "u2"]);
assert.equal(m.helperOf(orders[0]), undefined);
assert.equal(m.helperOf(orders[1]), "u3");
assert.equal(m.creator({ $tag: "Created", by: "u9" }), "u9");
refused(() => m.owners([{ id: "o1", owner: { value: "u1" } }]), /^orders\[0\]\.owner: expected a string$/);
refused(() => m.helperOf({ id: "o1", owner: "u1", helper: null }), /^o\.helper: expected a value or undefined, not null$/);

// Other field types: a `bigint`, a list.
assert.equal(m.bump(41n), 42n);
assert.equal(m.tagged(["a", "b"]), 2n);
refused(() => m.bump(41), /^c: expected a non-negative bigint$/);

// A proof field is checked, wherever the microtype is.
assert.equal(m.domain("ada@example.com"), "ada@example.com");
refused(() => m.domain("nobody"), /^e: proof field `valid` \(`Email\.isValid value`\) doesn't hold$/);

// Maps from a microtype are plain objects, in `Text`'s order; their keys'
// proof fields are checked.
assert.equal(m.ownerOf({ o1: "u1", o2: "u2" }, "o2"), "u2");
assert.equal(m.ownerOf({}, "o2"), undefined);
const v = m.visits({ b: 1n, a: 2n }, "c");
assert.deepEqual(Object.entries(v), [["a", 2n], ["b", 1n], ["c", 1n]]);
const proto = {};
Object.defineProperty(proto, "__proto__", { value: 1n, writable: true, enumerable: true, configurable: true });
assert.equal(Object.getOwnPropertyDescriptor(m.visits(proto, "__proto__"), "__proto__").value, 2n);
assert.deepEqual(m.mailbox({ "c@d": 1n, "a@b": 2n }), ["a@b", "c@d"]);
refused(() => m.mailbox({ "a@b": 1n, nobody: 2n }), /^m\.nobody: the key's proof field `valid` .* doesn't hold$/);
refused(() => m.ownerOf({ o1: { value: "u1" } }, "o1"), /^orders\.o1: expected a string$/);

// The general decoder, after a getter that throws once, gives the same.
let once = true;
const tricky = {
  id: "o1",
  get owner() {
    if (once) {
      once = false;
      throw new Error("not yet");
    }
    return "u1";
  },
};
assert.deepEqual(m.owners([tricky, { id: "o2", owner: "u2" }]), ["u1", "u2"]);
console.log("ok");
"#;
    run_script("microtypes", &[("micro.mjs", session)], script);
}

/// Eta gave `Pair`, `Char` and `Text` a field read in the kernel (SW-1851), and
/// a proof field's check reads such a field of its value: a `Text` is a JS
/// string, so its `chars` is `charsOfText`, not a property (SW-5461,
/// SW-5463). A `Char` and a `Pair` are objects with the field as a property.
#[test]
fn proof_fields_read_the_fields_of_native_types() {
    let examples = examples();
    let session = example(&examples, "proj-eta.sw");
    let script = r#"
import * as m from "./proj.mjs";
import assert from "node:assert/strict";

assert.equal(m.short({ t: "ab" }), 2n);
assert.throws(() => m.short({ t: "abcdef" }), /proof field `ok` \(`isShort t`\) doesn't hold/);
assert.equal(m.ascii({ c: "a" }), 97n);
assert.throws(() => m.ascii({ c: "\u{1F600}" }), /proof field `ok` \(`isAscii c`\) doesn't hold/);
assert.equal(m.ordered({ p: { $tag: "MkPair", fst: 1n, snd: 2n } }), 2n);
assert.throws(
  () => m.ordered({ p: { $tag: "MkPair", fst: 2n, snd: 1n } }),
  /proof field `ok` \(`isOrdered p`\) doesn't hold/,
);
console.log("ok");
"#;
    run_script("proj-eta", &[("proj.mjs", session)], script);
}

/// A microtype's derived `==` and order compile to its field's own, called
/// directly (SW-590): `Text.decEq` (`===`) and `Text.compare` for an id over
/// `Text`, `Nat.decEq` and `Nat.compare` over `Nat`, not a `Decidable.elim`
/// around the field's decision, nor `Ord.compare` reading the field's
/// dictionary. The results are the field's.
///
/// Since those only pass their arguments on, they *are* the field's (SW-603):
/// `const CardId.decEq = Text.decEq;`, and the derived instances are the
/// field's instances, the same JS objects (the order, `Ord.byKey CardId.value`,
/// since `CardId.value` is nothing at run time, SW-5311), and code that takes the
/// dictionary (`Map`, `List.unique`) is passed `Text.instOrd` itself. Its
/// calls through the dictionary then see one instance for `Text` and every
/// microtype over it, and stay monomorphic for the engine.
#[test]
fn microtype_comparisons_are_their_fields() {
    let examples = examples();
    let session = example(&examples, "microtype-comparisons.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    for (name, field) in [
        ("CardId$d$gdecide", "Text$ddecEq"),
        ("CardId$d$ginstDecEq", "Text$dinstDecEq"),
        ("CardId$d$ginstOrd", "Text$dinstOrd"),
        // `Nat.decEq` is `Nat.equal` at run time (a decision is its test).
        ("Count$d$gdecide", "Nat$dequal"),
        ("Count$d$ginstDecEq", "Nat$dinstDecEq"),
        ("Email$d$gdecide", "Text$ddecEq"),
        ("Email$d$ginstDecEq", "Text$dinstDecEq"),
        ("Email$d$ginstOrd", "Text$dinstOrd"),
    ] {
        let line = format!("const $Main$d{name} = $Std$d{field};\n");
        assert!(output.js.contains(&line), "no `{line}` in:\n{}", output.js);
    }
    // Uses name the field's: a comparison through an instance named in the
    // code calls its `compare`, and the library is passed `Text.instOrd`.
    for line in [
        "const $Main$dorder = $Std$dText$dcompare;",
        "const $Main$dsame = $Std$dText$ddecEq;",
        "const $Main$ddistinctIds = (v0) => $Std$dList$dunique($Std$dText$dinstOrd(), v0);",
        "const $Main$dorderCount = $Std$dNat$dcompare;",
        "const $Main$dorderEmail = $Std$dText$dcompare;",
    ] {
        assert!(output.js.contains(line), "no `{line}` in:\n{}", output.js);
    }
    let script = r#"
import * as m from "./cmp.mjs";
import assert from "node:assert/strict";

assert.equal(m.same("c1", "c1"), true);
assert.equal(m.same("c1", "c2"), false);
assert.equal(m.order("a", "b").$tag, "Less");
assert.equal(m.order("b", "b").$tag, "Equal");
assert.equal(m.order("b", "a").$tag, "Greater");
// Code points, not UTF-16 units: U+FFFF sorts before U+10000.
assert.equal(m.order("\u{FFFF}", "\u{10000}").$tag, "Less");
const cards = [{ id: "c1", n: 1n }, { id: "c2", n: 2n }, { id: "c3", n: 3n }];
assert.deepEqual(m.unseen(cards, ["c2"]), [cards[0], cards[2]]);
assert.deepEqual(m.unseen(cards, []), cards);
const index = m.byId([{ id: "c2", n: 2n }, { id: "c1", n: 1n }, { id: "c2", n: 5n }]);
assert.deepEqual(Object.entries(index), [["c1", { id: "c1", n: 1n }], ["c2", { id: "c2", n: 2n }]]);
assert.deepEqual(m.distinctIds(["b", "a", "b", "c", "a"]), ["b", "a", "c"]);
assert.equal(m.sameCount(3n, 3n), true);
assert.equal(m.sameCount(3n, 4n), false);
assert.equal(m.orderCount(10n, 9n).$tag, "Greater");
assert.deepEqual(m.distinctCounts([2n, 1n, 2n]), [2n, 1n]);
assert.equal(m.sameEmail("a@b", "a@b"), true);
assert.equal(m.orderEmail("b@c", "a@b").$tag, "Greater");
console.log("ok");
"#;
    run_script("microtype-comparisons", &[("cmp.mjs", session)], script);
}

/// `<=` and `<` on `Float` are the natives `Float.leq` and `Float.less`,
/// called directly, also against a literal (whose order key isn't computed
/// at compile time into a `bigint` comparison), and `Ord.compare` is
/// `Float.compare`'s native; sorting and `Map` are passed `Float.instOrd`.
#[test]
fn float_order_is_native() {
    let examples = examples();
    let session = example(&examples, "float-order.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    for line in [
        "const $Main$datMost = $Std$dFloat$dleq;",
        "const $Main$dbelow = $Std$dFloat$dless;",
        "const $Main$dbelowTen = (v0) => $Std$dFloat$dless(v0, 10.0);",
        "const $Main$dorder = $Std$dFloat$dcompare;",
        "const $Main$dupTo = (v0, v1) => $Std$dList$dfilter$e(v1, ((v2) => $Std$dFloat$dleq(v2, v0)));",
        "const $Main$dbyStart = (v0) => $Std$dList$dsortOn($Std$dFloat$dinstOrd, v0, $Main$dEvent$dstartTime);",
    ] {
        assert!(output.js.contains(line), "no `{line}` in:\n{}", output.js);
    }
    for line in output.js.lines().filter(|l| l.starts_with("const $Main$d")) {
        assert!(
            !line.contains("$Std$dInt$d") && !line.contains("9223372036854775808n"),
            "an order key is computed: {line}"
        );
    }
}

/// The `.d.ts` of a microtype is a plain alias (D1066): an app passes its
/// plain strings in and gets strings out, and its `Record<string, V>` is a
/// map from one. A plain alias doesn't keep two microtypes apart in
/// TypeScript (an `OrderId` is accepted as a `UserId`); the checker does.
#[test]
fn microtypes_are_plain_aliases_in_typescript() {
    let examples = examples();
    let session = example(&examples, "microtypes.sw");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    for line in [
        "export type UserId = string;",
        "export type Count = bigint;",
        "export type Tags = string[];",
        "export declare function ownerOf(orders: { readonly [k: OrderId]: UserId }, o: OrderId): UserId | undefined;",
    ] {
        assert!(output.dts.contains(line), "no `{line}` in:\n{}", output.dts);
    }
    let app = r#"
import { UserId, OrderId, Order, wrap, unwrap, ownerOf, visits, owners } from "./module";

declare const order: OrderId;
export const s: string = wrap("u1");
export const u: UserId = "u1";
export const t: string = unwrap("u1");
export const o: UserId | undefined = ownerOf({ o1: "u1" }, "o1");
const scores: Record<string, bigint> = { a: 1n };
export const r: Record<string, bigint> = visits(scores, "a");
export const k: string[] = Object.keys(visits(scores, "a"));
export const x: string = unwrap(order);
export const p: Order = { id: "o1", owner: "u1" };
export const ids: string[] = owners([p]);
"#;
    let (ok, report) = tsc_check("microtypes", app, &output.dts);
    assert!(ok, "{report}\n{}", output.dts);
}

/// `@[js.tag "$tag"]` is exactly the default: the same module and
/// declarations as writing nothing (docs/proposals/attributes.md §4.6).
#[test]
fn the_default_tag_key_written_out_changes_nothing() {
    let source = |attr: &str| {
        format!(
            "{attr}type Shape =\n  | Dot\n  | Circle (tag: Nat) (radius: Nat)\n\n\
             export def grow: Shape -> Shape\n  | Dot => Dot\n  | Circle t r => Circle t (r + 1)\n"
        )
    };
    let generated: Vec<stitchwort_js::Output> = ["", "@[js.tag \"$tag\"]\n"]
        .iter()
        .map(|attr| {
            let mut session = new_session();
            session.load("shape.sw", &source(attr)).expect("checks");
            stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
                .expect("extraction succeeds")
        })
        .collect();
    assert_eq!(generated[0].js, generated[1].js);
    assert_eq!(generated[0].dts, generated[1].dts);
    assert!(
        generated[0].dts.contains(
            "{ readonly $tag: \"Circle\"; readonly tag: bigint; readonly radius: bigint }"
        ),
        "{}",
        generated[0].dts
    );
}

/// DESIGN.md §12: an object reached by many paths is decoded once (at each
/// type), so input with much sharing, such as a DAG with 2^60 paths, decodes
/// quickly, and the value is the same as if nothing were shared.
#[test]
fn shared_input_is_decoded_once() {
    let source = "\
type Tree : Type =
  | Leaf
  | Node (left : Tree) (right : Tree)

def leftDepthOnto (n : Nat) : Tree -> Nat
  | Leaf     => n
  | Node l r => leftDepthOnto (Succ n) l

export def leftDepth (t : Tree) : Nat := leftDepthOnto 0 t

export def leaves : Tree -> Nat
  | Leaf     => 1
  | Node l r => leaves l + leaves r

export def echoTree (t : Tree) : Tree := t

type Both (a : Type) (b : Type) : Type =
  | MkBoth (first : a) (second : b)

export def echoBoth (p : Both (List Nat) (List Text)) : Both (List Nat) (List Text) := p
";
    let mut session = new_session();
    session.load("shared.sw", source).expect("checks");
    let script = r#"
import * as m from "./shared.mjs";
import assert from "node:assert/strict";

// `d` levels, each node's children both the next level's one node: 2^d paths
// to the leaf, through d + 1 objects.
const dag = (d) => {
  let t = { $tag: "Leaf" };
  for (let i = 0; i < d; i++) t = { $tag: "Node", left: t, right: t };
  return t;
};
// Each node is read once: if not, this fails (quickly) rather than the
// next line taking forever.
let reads = 0;
let counted = { $tag: "Leaf" };
for (let i = 0; i < 20; i++) {
  const child = counted;
  counted = { $tag: "Node", get left() { reads++; return child; }, get right() { reads++; return child; } };
}
assert.equal(m.leftDepth(counted), 20n);
assert.equal(reads, 40);
const start = performance.now();
assert.equal(m.leftDepth(dag(60)), 60n);
assert.equal(m.leftDepth(dag(100000)), 100000n);
const elapsed = performance.now() - start;
assert.ok(elapsed < 5000, `took ${elapsed} ms`);

// The value is the full tree: Stitchwort code sees 2^16 leaves, and encoding
// it gives back a tree of fresh objects, none shared.
assert.equal(m.leaves(dag(16)), 65536n);
const out = m.echoTree(dag(12));
const objects = new Set();
let count = 0;
for (const stack = [out]; stack.length > 0; ) {
  const t = stack.pop();
  objects.add(t);
  count++;
  if (t.$tag === "Node") stack.push(t.left, t.right);
  else assert.equal(t.$tag, "Leaf");
}
assert.equal(count, 2 ** 13 - 1);
assert.equal(objects.size, count);

// What's remembered is per type: the same array is a `List Nat` in one place
// and a `List Text` in another, so it's refused in the second.
const shared = [1n];
assert.throws(() => m.echoBoth({ $tag: "MkBoth", first: shared, second: shared }),
  (e) => e instanceof m.StitchwortInputError && e.message === "p.second[0]: expected a string");
const empty = [];
assert.deepEqual(m.echoBoth({ $tag: "MkBoth", first: empty, second: empty }),
  { $tag: "MkBoth", first: [], second: [] });

// Cycles are still refused.
const loop = { $tag: "Node", left: { $tag: "Leaf" }, right: null };
loop.right = { $tag: "Node", left: loop, right: loop };
assert.throws(() => m.leftDepth(loop),
  (e) => e instanceof m.StitchwortInputError && e.message === "t.right.left: the input contains itself");
console.log("ok");
"#;
    run_script("shared", &[("shared.mjs", &session)], script);
}

/// The fast path (`fast.rs`) keeps the general decoder's books: a value nested
/// too deeply for its recursion is handed to the general decoder without
/// reading anything twice, and what it can't accept is explained by the general
/// decoder alone, so the messages are the same.
#[test]
fn the_fast_path_reads_each_property_once_and_defers_to_the_general_decoder() {
    let source = "\
type Tree : Type =
  | Leaf
  | Node (left : Tree) (right : Tree)

export def leftDepth (t : Tree) : Nat := leftDepthOnto 0 t

def leftDepthOnto (n : Nat) : Tree -> Nat
  | Leaf     => n
  | Node l r => leftDepthOnto (Succ n) l

type Point = { x: Nat, y: Nat }

export def sumX : List Point -> Nat
  | Nil       => 0
  | Cons p ps => p.x + sumX ps
";
    let mut session = new_session();
    session.load("fast.sw", source).expect("checks");
    let script = r#"
import * as m from "./fast.mjs";
import assert from "node:assert/strict";

// A chain far deeper than the fast path recurses: every property is read
// exactly once, going through the hand-over to the general decoder.
for (const depth of [50, 99, 100, 101, 5000, 100000]) {
  let reads = 0;
  let t = { $tag: "Leaf" };
  for (let i = 0; i < depth; i++) {
    const child = t;
    t = { $tag: "Node", get left() { reads++; return child; }, get right() { reads++; return { $tag: "Leaf" }; } };
  }
  assert.equal(m.leftDepth(t), BigInt(depth));
  assert.equal(reads, 2 * depth, `depth ${depth}`);
}

// An object reached twice is read once, though the fast path and the general
// decoder both have a part in it: the second path is under the hand-over.
{
  let reads = 0;
  let shared = { $tag: "Leaf" };
  for (let i = 0; i < 300; i++) {
    const child = shared;
    shared = { $tag: "Node", get left() { reads++; return child; }, get right() { reads++; return child; } };
  }
  assert.equal(m.leftDepth(shared), 300n);
  assert.equal(reads, 600);
}

// A record whose fields are all leaves is decoded again wherever it's reached.
{
  let reads = 0;
  const point = { get x() { reads++; return 2n; }, y: 0n };
  assert.equal(m.sumX([point, point, point]), 6n);
  assert.equal(reads, 3);
}

// A refusal inside a long list of records gives the general decoder's message,
// with its path, wherever it is.
const points = Array.from({ length: 1000 }, (_, i) => ({ x: BigInt(i), y: 0n }));
for (const [i, bad, message] of [
  [0, { x: 1, y: 0n }, "arg0[0].x: expected a non-negative bigint"],
  [999, { x: 1n }, "arg0[999].y: missing"],
  [500, null, "arg0[500]: expected a Point object"],
]) {
  const input = points.slice();
  input[i] = bad;
  assert.throws(() => m.sumX(input),
    (e) => e instanceof m.StitchwortInputError && e.message === message, message);
}
// A hole is refused, and the input is never changed.
const holey = points.slice();
delete holey[7];
assert.throws(() => m.sumX(holey), (e) => e instanceof m.StitchwortInputError && e.message === "arg0[7]: a hole in the array");
assert.equal(m.sumX(points), 499500n);
console.log("ok");
"#;
    run_script("fast", &[("fast.mjs", &session)], script);
}

/// A definition that failed to check has no body. The driver never extracts
/// a module with errors, but the generator refuses one rather than emitting
/// JS that calls a function that isn't there.
#[test]
fn the_generator_refuses_a_definition_without_a_body() {
    let source = "\
def helper (n : Nat) : Nat := True

export def f (n : Nat) : Nat := helper n
";
    let mut session = new_session();
    assert!(session.load("broken.sw", source).is_err());
    let g = &session.elab.backend();
    let helper = (0..g.env.defs().len())
        .map(DefId)
        .find(|id| &**g.def(*id).name() == "helper")
        .expect("`helper` is declared");
    assert!(g.def(helper).body().is_none());
    let e = stitchwort_js::generate(g, session.elab.options.limits)
        .err()
        .expect("generation is refused");
    assert_eq!(e.code, "E-EXPORT");
    let rendered = render(&session.sources, &e, false);
    assert!(
        rendered.contains("can't generate JavaScript for `"),
        "{rendered}"
    );
}

/// A constant that takes work to compute is computed when it is first read,
/// and once (SW-9237): loading the module computes none, and a branch that
/// isn't taken reads none. One whose work fails is refused at each read the
/// same, and computed by a later one that can. `long` is a join of texts, which
/// the script counts and makes fail; `short` is another name of it, and `both`
/// is made of it.
#[test]
fn a_constant_is_computed_once_when_it_is_first_read() {
    let mut session = new_session();
    let source = r#"
import Std (List, Nat, Text)

def long: Text := ["ab", "cd", "ef"].joinWith ""

def short: Text := long

def both: List Text := [long, short]

export def pick (read: Bool): Text := if read then long else "none"

export def sizes (n: Nat): Nat := (both.map (t => t.length)).foldLeft n (s t => s + t)
"#;
    session.load("once.sw", source).expect("it checks");
    let script = r#"
import assert from "node:assert/strict";
let joins = 0;
let fails = false;
const join = Array.prototype.join;
Array.prototype.join = function (between) {
  if (this[0] === "ab") {
    joins++;
    if (fails) throw new RangeError("Invalid string length");
  }
  return join.call(this, between);
};
const m = await import("./once.mjs");
assert.equal(joins, 0, "loading the module computes nothing");
assert.equal(m.pick(false), "none");
assert.equal(joins, 0, "a branch not taken reads nothing");
fails = true;
const refused = () => {
  try {
    return m.pick(true);
  } catch (e) {
    return `${e.name}: ${e.message}`;
  }
};
const first = refused();
assert.match(first, /^StitchwortResourceError: /);
assert.equal(refused(), first, "a second read is refused the same");
fails = false;
joins = 0;
assert.equal(m.pick(true), "abcdef");
assert.equal(m.pick(true), "abcdef");
assert.equal(m.sizes(1n), 13n);
assert.equal(joins, 1, "computed once, however it is read");
console.log("ok");
"#;
    run_script("constants", &[("once.mjs", &session)], script);
}

/// Runs a Node script, next to the generated modules it imports, and
/// requires it to print `ok`.
fn run_script(name: &str, modules: &[(&str, &Session)], script: &str) {
    let modules: Vec<(&str, String)> = modules
        .iter()
        .map(|(file, session)| {
            let output =
                stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
                    .expect("extraction succeeds");
            (*file, output.js)
        })
        .collect();
    run_script_on(name, &modules, script);
}

/// [`run_script`], with the modules' code given.
fn run_script_on(name: &str, modules: &[(&str, String)], script: &str) {
    let dir = TempFolder::new(&format!("stitchwort-{name}"));
    for (file, js) in modules {
        std::fs::write(dir.join(file), js).expect("write module");
    }
    std::fs::write(dir.join("test.mjs"), script).expect("write script");
    let result = Command::new("node")
        .arg("test.mjs")
        .current_dir(&dir)
        .output()
        .expect("run `node`");
    assert!(
        result.status.success() && String::from_utf8_lossy(&result.stdout).trim() == "ok",
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn example<'a>(examples: &'a Examples, name: &str) -> &'a Session {
    &examples.get(name).2
}

/// The text-and-IO proposal's boundary cases: a `Text` decodes only from a
/// well-formed string, which it gives back unchanged; a `Char` from exactly
/// one scalar value. Nothing is repaired, truncated or normalised.
#[test]
fn text_and_chars_cross_the_boundary_strictly() {
    let examples = examples();
    let text = example(&examples, "text.sw");
    let script = r#"
import * as m from "./text.mjs";
import assert from "node:assert/strict";

const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message));

// A valid surrogate pair is one character, and comes back unchanged.
assert.equal(m.len("😀"), 1n);
assert.equal(m.echo("😀"), "\u{1F600}");
assert.deepEqual(m.chars("a\u{1F600}b"), ["a", "\u{1F600}", "b"]);

// Lone and malformed surrogates are refused, not repaired, wherever they are.
for (const [bad, index] of [
  ["\uD83D", 0],             // a lone high surrogate
  ["\uDE00", 0],             // a lone low surrogate
  ["ab\uD83D", 2],           // high, at the end
  ["a\uD83Db", 1],           // high, followed by something else
  ["\uDE00\uD83D", 0],       // a pair the wrong way round
  ["\uD83D😀", 0], // two highs, then a low
  ["\u{1F600}\uDE00", 2],    // a low after a valid pair
]) {
  const where = new RegExp(`lone surrogate \\(U\\+D[0-9A-F]{3}\\) at index ${index};`);
  refused(() => m.echo(bad), new RegExp(`^t: a ${where.source}`));
  refused(() => m.len(bad), where);
  refused(() => m.echoChar(bad), where);
}

// Nested inside a list, the prelude's `Option` and `Pair`, and a user's type,
// with the path to the problem.
refused(() => m.fromChars(["a", "\uD800"]), /^cs\[1\]: a lone surrogate/);
refused(() => m.joinOn(",", ["ok", "x\uDFFF"]), /^ts\[1\]: a lone surrogate \(U\+DFFF\) at index 1/);
refused(() => m.orEmpty("\uD800"), /^arg0: a lone surrogate/);
refused(() => m.firstOf({ $tag: "MkPair", fst: "a", snd: "\uDBFF" }), /^p\.snd: a lone surrogate/);
refused(() => m.greet({ $tag: "MkPerson", name: "\uDC00", initial: "x", tags: [] }), /^arg0\.name: a lone surrogate/);
refused(() => m.greet({ $tag: "MkPerson", name: "x", initial: "xy", tags: [] }), /^arg0\.initial: expected exactly one character, but the string has 2$/);
refused(() => m.greet({ $tag: "MkPerson", name: "x", initial: "x", tags: ["\uD800"] }), /^arg0\.tags\[0\]: a lone surrogate/);
assert.equal(m.greet({ $tag: "MkPerson", name: "Zoë", initial: "\u{1F600}", tags: [] }), "Hello, Zoë (\u{1F600})");
assert.deepEqual(m.uncons("\u{1F600}x"), { $tag: "MkPair", fst: "\u{1F600}", snd: "x" });

// A `Char` is exactly one scalar value: a supplementary one (`.length` 2) is
// accepted; a lone surrogate (one element of `[...s]`) isn't; nor is an
// empty string, or several scalars, even if they make one grapheme.
assert.equal(m.echoChar("\u{1F600}"), "\u{1F600}");
assert.equal(m.codeOf("\u{10FFFF}"), 0x10FFFFn);
assert.equal([..."\uD800"].length, 1);
refused(() => m.echoChar("\uD800"), /^c: a lone surrogate \(U\+D800\) at index 0;/);
refused(() => m.echoChar(""), /^c: expected exactly one character, but the string has 0$/);
refused(() => m.echoChar("ab"), /but the string has 2$/);
refused(() => m.echoChar("é"), /but the string has 2$/);
refused(() => m.echoChar("\u{1F600}\u{1F600}"), /but the string has 2$/);

// Only strings: not numbers, arrays, String objects or code points.
for (const notString of [97n, 97, ["a"], new String("a"), null, undefined, { $tag: "MkText" }]) {
  refused(() => m.echo(notString), /^t: expected a string$/);
  refused(() => m.echoChar(notString), /^c: expected a string$/);
}

// NUL and noncharacters are ordinary characters: accepted, not truncated.
assert.equal(m.len("a\0b"), 3n);
assert.equal(m.echo("a\0b"), "a\0b");
assert.equal(m.echoChar("\0"), "\0");
assert.equal(m.codeOf("\0"), 0n);
const nonchars = "﷐﷯￾￿\u{1FFFE}\u{10FFFF}";
assert.equal(m.len(nonchars), 6n);
assert.equal(m.echo(nonchars), nonchars);
assert.deepEqual(m.chars(nonchars), [...nonchars]);
assert.equal(m.echo(""), "");
assert.equal(m.len(""), 0n);

// Round trips. A deterministic generator (mulberry32), so failures repeat.
let seed = 0x5717c4;
const random = () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
const unit = () => {
  const r = random();
  if (r < 0.3) return 0xd800 + Math.floor(random() * 0x800); // any surrogate
  if (r < 0.5) return Math.floor(random() * 0x80);
  return Math.floor(random() * 0x10000);
};

// encode (decode s) = s, as the same JS string, whenever decoding succeeds;
// and decoding succeeds exactly when the string is well-formed, as
// JavaScript's own `isWellFormed` says. Lengths count code points.
let wellFormed = 0;
for (let i = 0; i < 5000; i++) {
  const n = Math.floor(random() * 8);
  const s = String.fromCharCode(...Array.from({ length: n }, unit));
  if (s.isWellFormed()) {
    wellFormed++;
    assert.equal(m.echo(s), s);
    assert.equal(m.fromChars(m.chars(s)), s);
    assert.equal(m.len(s), BigInt([...s].length));
  } else {
    refused(() => m.echo(s), /lone surrogate/);
  }
}
assert.ok(wellFormed > 1000 && wellFormed < 4000, `${wellFormed} well-formed`);

// decode (encode t) = t: `fromChars` encodes a text built from characters,
// and `chars` decodes it again. Every scalar value from the edges of each
// range, and a sweep through all of them.
const codes = [0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xfffd, 0xffff, 0x10000, 0x10ffff];
for (let c = 0; c <= 0x10ffff; c += 997) if (c < 0xd800 || c > 0xdfff) codes.push(c);
const all = codes.map((c) => String.fromCodePoint(c));
assert.deepEqual(m.chars(m.fromChars(all)), all);
for (const c of all) {
  assert.equal(m.echoChar(c), c);
  assert.equal(m.codeOf(c), BigInt(c.codePointAt(0)));
}
console.log("ok");
"#;
    run_script("text", &[("text.mjs", text)], script);
}

/// Long inputs in generated JS. The prelude's text operations are native, and
/// they and the bridges between a string and its `List Char` don't use JS
/// stack space proportional to a text's length, so they handle a million
/// characters through the whole export path: decoding, the operation, the
/// conversions, and encoding many short results, one long one, or a long
/// `List Char`. A function's tail calls to itself are loops, even under
/// `Succ` or addition, so they handle any length too. Other recursion uses a
/// JS stack frame per character (or element, or level of nesting); running
/// out of stack is a
/// `StitchwortResourceError`, after which the module still works.
#[test]
fn long_inputs_are_loops_or_resource_errors() {
    let examples = examples();
    let script = r#"
import * as loops from "./loops.mjs";
import * as text from "./text.mjs";
import * as trees from "./trees.mjs";
import assert from "node:assert/strict";

assert.equal(loops.sumTo(1000000n), 500000500000n);
assert.equal(loops.lastChar("ab".repeat(500000)), "b");
assert.equal(loops.countTail("a", "ab".repeat(500000)), 500000n);
assert.equal(text.reverse("ab".repeat(500000)), "ba".repeat(500000));

// Each native operation on a million characters.
const N = 1000000;
const long = "a".repeat(N);
const emoji = "\u{1F600}".repeat(N);
assert.equal(text.len(long), BigInt(N));
assert.equal(text.len(emoji), BigInt(N));
assert.equal(text.empty(long), false);
assert.equal(text.same(long, "a".repeat(N)), true);
assert.equal(text.same(long, "a".repeat(N - 1) + "b"), false);
assert.deepEqual(text.order(long, long + "a"), { $tag: "Less" });
assert.deepEqual(text.order(emoji + "\u{E000}", emoji + "\u{10000}"), { $tag: "Less" });
assert.equal(text.less(long, long), false);
assert.equal(text.join(long, long), long + long);
assert.equal(text.trim(" ".repeat(N) + "x" + " ".repeat(N)), "x");
assert.deepEqual(text.toNat("7".repeat(N)), BigInt("7".repeat(N)));
assert.equal(text.fromNat(10n ** 20000n).length, 20001);
assert.deepEqual(text.uncons(emoji), { $tag: "MkPair", fst: "\u{1F600}", snd: emoji.slice(2) });
assert.equal(text.take(BigInt(N / 2), emoji), "\u{1F600}".repeat(N / 2));
assert.equal(text.drop(BigInt(N / 2), emoji), "\u{1F600}".repeat(N / 2));
assert.equal(text.take(BigInt(N), long), long);
assert.equal(text.drop(BigInt(N - 1), long), "a");
assert.equal(text.contains(long.slice(1) + "b", long + "b"), true);
assert.equal(text.contains("b", long), false);
const codes = text.codes("a\u{1F600}".repeat(N / 2));
assert.equal(codes.length, N);
assert.equal(codes[1], 0x1f600n);
// One long result; many short ones, and joining them again.
assert.deepEqual(text.split(",", long), [long]);
const fields = text.split(",", "a,".repeat(N / 2));
assert.equal(fields.length, N / 2 + 1);
assert.ok(fields.every((f, i) => f === (i === N / 2 ? "" : "a")));
assert.equal(text.joinOn(",", fields), "a,".repeat(N / 2));
assert.equal(text.joinOn(",", Array(N).fill("")), ",".repeat(N - 1));
assert.equal(text.firstField(",", long + ","), long);
// Long `List Char`s, both ways, through user code's `MkText` too.
const cs = text.chars("a\u{1F600}".repeat(N / 2));
assert.equal(cs.length, N);
assert.ok(cs.every((c, i) => c === (i % 2 === 0 ? "a" : "\u{1F600}")));
assert.equal(text.fromChars(cs), "a\u{1F600}".repeat(N / 2));
assert.deepEqual(text.texts([cs]), ["a\u{1F600}".repeat(N / 2)]);
assert.deepEqual(text.trimmedHead(" ".repeat(N) + long), "a");
assert.equal(text.isText(long), true);

// A self-call under `Succ` is a loop with an accumulator, so `countIn`
// handles a million characters; a tree's two recursive calls still use a
// stack frame per level and run out of stack.
assert.equal(text.countChar("a", long), BigInt(N));
const exhausted = (f, name) =>
  assert.throws(f, (e) =>
    e instanceof text.StitchwortResourceError || e instanceof trees.StitchwortResourceError
      ? new RegExp(`^${name}: ran out of resources`).test(e.message) && e.cause instanceof RangeError
      : false);
let deep = { $tag: "Leaf" };
for (let i = 0; i < 1000000; i++) deep = { $tag: "Node", left: deep, right: { $tag: "Leaf" } };
exhausted(() => trees.leaves(deep), "leaves");
// Input errors are still input errors.
assert.throws(() => text.len("\uD800"), text.StitchwortInputError);
assert.throws(() => text.len(long + "\uD800"), /lone surrogate \(U\+D800\) at index 1000000;/);

// Afterwards, everything still works.
assert.equal(text.countChar("a", "abc"), 1n);
assert.equal(trees.leaves({ $tag: "Node", left: { $tag: "Leaf" }, right: { $tag: "Leaf" } }), 2n);
console.log("ok");
"#;
    run_script(
        "long",
        &[
            ("loops.mjs", example(&examples, "loops.sw")),
            ("text.mjs", example(&examples, "text.sw")),
            ("trees.mjs", example(&examples, "trees.sw")),
        ],
        script,
    );
}

/// What ran out is said as `stitchwort run` says it: with the length of a
/// text or an array too long to make, where the operation knows it, and
/// otherwise without; the engine's own error is the `cause` (SW-8997).
#[test]
fn a_resource_error_says_what_ran_out_and_how_long_it_would_be() {
    use stitchwort_core::ResourceError;
    let source = "\
import Std (Array, Text)

export def repeated (text: Text) (count: Nat): Text := Text.repeat text count
export def joined (a: Text) (b: Text): Text := a ++ b
export def filled (count: Nat): Nat := (Array.replicate count 0).size

export def countDown: Nat → Nat
  | Zero => 0
  | Succ n => (countDown n) * 2 + 1
";
    let mut session = new_session();
    session
        .load("too-long.sw", source)
        .unwrap_or_else(|e| panic!("{e:?}"));
    let script = r#"
import * as m from "./too-long.mjs";
import assert from "node:assert/strict";

const exhausted = (f, message) =>
  assert.throws(f, (e) => {
    assert.ok(e instanceof m.StitchwortResourceError && e.cause instanceof RangeError);
    assert.equal(e.message, message + "; the input may be too large");
    return true;
  });
exhausted(() => m.repeated("a\u{1F600}", 1000000000000n), "repeated: ran out of resources: @KNOWN@");
exhausted(() => m.repeated("ab", 10n ** 400n), "repeated: ran out of resources: @UNKNOWN@");
const half = "a".repeat(400000000);
exhausted(() => m.joined(half, half), "joined: ran out of resources: @UNKNOWN@");
exhausted(() => m.filled(5000000000n),
  "filled: ran out of resources: it needed an array of 5,000,000,000 elements, more than an array can hold");
exhausted(() => m.countDown(1000000n), "countDown: ran out of resources: @DEPTH@");
assert.equal(m.repeated("a\u{1F600}", 2n), "a\u{1F600}a\u{1F600}");
assert.equal(m.repeated("", 10n ** 400n), "");
assert.equal(m.filled(3n), 3n);
assert.equal(m.countDown(3n), 7n);
console.log("ok");
"#;
    let known = ResourceError::TextTooLong(Some(2_000_000_000_000)).to_string();
    let script = script
        .replace("@KNOWN@", &known)
        .replace("@UNKNOWN@", &ResourceError::TextTooLong(None).to_string())
        .replace("@DEPTH@", &ResourceError::Depth.to_string());
    run_script("too-long", &[("too-long.mjs", &session)], &script);
}

/// SW-346: `==` on lists, and the `==` derived for a record that holds a
/// list, is a loop in the generated JS (`List.decEq` recurses through
/// `List.decConsThen`, which is inlined, so the recursive call is a tail call),
/// not a stack frame per element. A difference stops it early.
#[test]
fn list_equality_is_a_loop() {
    let examples = examples();
    let script = r#"
import * as lists from "./long-lists.mjs";
import assert from "node:assert/strict";

assert.equal(lists.sameNats(100000n), true);
assert.equal(lists.sameItems(20000n), true);
assert.equal(lists.sameItems(100000n), true);
assert.equal(lists.lastDiffers(100000n), false);
assert.equal(lists.shorter(100000n), false);
assert.equal(lists.sameNats(0n), true);
assert.equal(lists.lastDiffers(0n), true);
assert.equal(lists.shorter(0n), false);
console.log("ok");
"#;
    run_script(
        "listeq",
        &[("long-lists.mjs", example(&examples, "long-lists.sw"))],
        script,
    );
}

/// Fails if a library definition loaded here has lost its native: the module
/// "with natives" would then be the definitions too.
fn assert_natives_on(session: &Session) {
    let off = stitchwort_rt::natives::unbound(&session.elab.ev()).expect("hashes");
    assert!(
        off.is_empty(),
        "nothing to compare, natives are off: {off:?}"
    );
}

/// Property-style differential tests of the text natives: every export of
/// `examples/extract/text.sw`, generated with native text operations and with
/// every operation compiled from its list definition, must give the same
/// result. On every short text over a small alphabet, every pair of shorter
/// ones, and thousands of random texts and pairs built from characters where
/// JavaScript's strings and Stitchwort's text disagree (including pairs that
/// share a long prefix, for comparison). The list-based code is itself
/// checked against the reference evaluator by the tests above.
#[test]
fn text_natives_agree_with_the_list_definitions() {
    let examples = examples();
    let session = example(&examples, "text.sw");
    assert_natives_on(session);
    let g = &session.elab.backend();
    let module = |options| {
        stitchwort_js::generate_with(g, Limits::default(), options)
            .expect("extraction succeeds")
            .js
    };
    let script = r#"
import * as native from "./native.mjs";
import * as list from "./list.mjs";
import assert from "node:assert/strict";

const canon = (f) => {
  try {
    return JSON.stringify(f(), (_, x) => (typeof x === "bigint" ? `${x}n` : x));
  } catch (e) {
    return `threw ${e.name}`;
  }
};
let checked = 0;
const agree = (name, ...args) => {
  const n = canon(() => native[name](...args));
  const l = canon(() => list[name](...args));
  if (n !== l) assert.fail(`${name}(${args.map((a) => JSON.stringify(a)).join(", ")}): ${n} natively, ${l} by definition`);
  checked++;
};

// Where JS strings and Stitchwort text disagree, and ordinary characters.
const awkward = ["a", "Z", "0", "7", "9", " ", ",", "\t", "\n", "\v", "\f", "\r", "\0", "\u{E9}", "\u{301}",
  "\u{85}", "\u{A0}", "\u{3000}", "\u{2028}", "\u{FEFF}", "\u{D7FF}", "\u{E000}", "\u{FDD0}", "\u{FFFE}", "\u{FFFF}", "\u{10000}",
  "\u{1F600}", "\u{1F601}", "\u{10FFFF}"];
// Every text up to four characters over these, and pairs up to two.
const small = ["a", ",", " ", "7", "\u{E000}", "\u{1F600}", "\u{1F601}"];
const upTo = (n) => {
  let all = [""], layer = [""];
  for (let k = 0; k < n; k++) {
    layer = layer.flatMap((t) => small.map((c) => t + c));
    all = all.concat(layer);
  }
  return all;
};
let seed = 0x7e47;
const random = () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
const pick = (xs) => xs[Math.floor(random() * xs.length)];
const randomText = (max) => Array.from({ length: Math.floor(random() * max) }, () => pick(awkward)).join("");
// A copy with one character changed, added or removed, at a random place.
const mutate = (t) => {
  const cs = [...t];
  const i = Math.floor(random() * (cs.length + 1));
  const r = random();
  if (r < 0.4 && i < cs.length) cs[i] = pick(awkward);
  else if (r < 0.7) cs.splice(i, 0, pick(awkward));
  else cs.splice(i, 1);
  return cs.join("");
};

const texts = upTo(4);
for (let i = 0; i < 3000; i++) texts.push(randomText(24));
const pairs = upTo(2).flatMap((a) => upTo(2).map((b) => [a, b]));
for (let i = 0; i < 3000; i++) {
  const a = randomText(24);
  pairs.push([a, random() < 0.8 ? mutate(a) : randomText(24)]);
}

for (const t of texts) {
  for (const name of ["len", "chars", "echo", "trim", "toNat", "uncons", "reverse", "codes", "empty", "isText", "trimmedHead"]) {
    agree(name, t);
  }
  agree("fromChars", [...t]);
  for (const c of [",", " ", "\u{1F600}", "7", [...t][0] ?? "a"]) {
    agree("split", c, t);
    agree("countChar", c, t);
    agree("firstField", c, t);
  }
  const length = BigInt([...t].length);
  for (const n of [0n, 1n, 2n, length - 1n, length, length + 1n, 2n ** 64n]) {
    if (n < 0n) continue;
    agree("take", n, t);
    agree("drop", n, t);
  }
}
for (const [a, b] of pairs) {
  for (const name of ["same", "order", "less", "join", "contains"]) agree(name, a, b);
  agree("joinOn", ",", [a, b]);
  agree("joinOn", "\u{1F600}", [a, "", b]);
  agree("joinWith", b, [a, "", b, a]);
  agree("joinWith", a, [b]);
  agree("lengths", [a, b]);
  agree("prefixAll", [a, b]);
  agree("texts", [[...a], [...b]]);
  agree("split", [...b][0] ?? ",", a);
  // A piece of one in the other, so that most needles occur.
  const cs = [...a];
  const from = Math.floor(random() * (cs.length + 1));
  agree("contains", cs.slice(from, from + Math.floor(random() * 4)).join(""), b);
  agree("contains", cs.slice(from, from + Math.floor(random() * 4)).join(""), a);
}
for (let i = 0; i < 300; i++) {
  agree("joinOn", pick(awkward), Array.from({ length: Math.floor(random() * 6) }, () => randomText(6)));
  agree("joinWith", randomText(4), Array.from({ length: Math.floor(random() * 6) }, () => randomText(6)));
  agree("toNat", Array.from({ length: Math.floor(random() * 30) }, () => pick(["0", "1", "7", "9"])).join("") + (random() < 0.2 ? pick(awkward) : ""));
}
for (const n of [0n, 1n, 9n, 10n, 99n, 100n, 2n ** 64n, 10n ** 40n - 1n, 10n ** 40n]) agree("fromNat", n);
for (const s of ["", "0", "007", " 12", "+5", "12abc", "0x10", "1e3", "\u{661}\u{662}", "12\n", "1_000", "18446744073709551616"]) {
  agree("toNat", s);
}
assert.ok(checked > 100000, `${checked} checked`);
console.log("ok");
"#;
    run_script_on(
        "natives",
        &[
            ("native.mjs", module(Options::default())),
            ("list.mjs", module(LIST_TEXT)),
        ],
        script,
    );
}

/// The two ways of generating code differ exactly where `Text` is involved.
/// With native text, a constructor-only match on `MkText` converts nothing,
/// and the list-based module has no string helpers, except for building a
/// text literal's list of characters (a compact list in the checked term).
#[test]
fn native_text_is_only_used_when_asked_for() {
    let examples = examples();
    let session = example(&examples, "text.sw");
    let g = &session.elab.backend();
    let native = stitchwort_js::generate(g, Limits::default()).expect("extraction succeeds");
    let list =
        stitchwort_js::generate_with(g, Limits::default(), LIST_TEXT).expect("extraction succeeds");
    assert!(
        native
            .js
            .contains("const $Main$disText = (v0) => {\n  return { tag: \"True\" };\n};")
    );
    assert!(native.js.contains("const $Std$dText$dlength = (t) => {"));
    assert!(!list.js.contains("textOfChars"));
    let uses: Vec<&str> = list.js.split("charsOfText(").skip(1).collect();
    assert!(!uses.is_empty());
    assert!(
        uses.iter().all(|rest| rest.starts_with('"')),
        "the list-based module converts only literals"
    );
    assert!(list.js.contains("tag: \"MkText\", chars: charsOfText(\""));
    // The declarations don't depend on the representation.
    assert_eq!(native.dts, list.dts);
}

/// Decoding and encoding keep their own stack, so deeply nested values cross
/// the boundary both ways: a user's list of a million elements, a tree a
/// million deep, and a list type with a
/// parameter. Errors deep inside still say where they are, briefly.
#[test]
fn deep_values_cross_the_boundary() {
    let examples = examples();
    let script = r#"
import * as m from "./deep.mjs";
import assert from "node:assert/strict";

const N = 1000000;
const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message));

// A user's list, a million long: decoded only, decoded and encoded, and
// built by Stitchwort code and encoded.
const chainOf = (n, head = (i) => BigInt(i)) => {
  let c = { $tag: "End" };
  for (let i = n - 1; i >= 0; i--) c = { $tag: "More", head: head(i), tail: c };
  return c;
};
const checkChain = (c, n, head = (i) => BigInt(i)) => {
  let i = 0;
  for (; c.$tag === "More"; c = c.tail, i++) {
    if (c.head !== head(i) || Object.keys(c).length !== 3) assert.fail(`element ${i}`);
  }
  assert.equal(c.$tag, "End");
  assert.equal(i, n);
};
const chain = chainOf(N);
assert.equal(m.count(chain), BigInt(N));
checkChain(m.echo(chain), N);
checkChain(m.flip(chain), N, (i) => BigInt(N - 1 - i));
checkChain(m.build(BigInt(N)), N);

// The path to a problem deep inside is summarised.
refused(() => m.count(chainOf(N, (i) => (i === N - 1 ? -1n : 0n))),
  /^c\(\.tail ×999999\)\.head: expected a non-negative bigint$/);
refused(() => m.count(chainOf(5, (i) => (i === 4 ? -1n : 0n))),
  /^c\.tail\.tail\.tail\.tail\.head: expected a non-negative bigint$/);
const loop = chainOf(N);
let last = loop;
while (last.tail.$tag === "More") last = last.tail;
last.tail = loop;
refused(() => m.count(loop), /^c\(\.tail ×1000000\): the input contains itself$/);

// A tree a million deep down its left side, both ways.
let tree = { $tag: "Leaf" };
for (let i = 0; i < N; i++) tree = { $tag: "Node", left: tree, right: { $tag: "Leaf" } };
const checkSpine = (t, n) => {
  let depth = 0;
  for (; t.$tag === "Node"; t = t.left, depth++) {
    if (t.right.$tag !== "Leaf") assert.fail(`depth ${depth}`);
  }
  assert.equal(depth, n);
};
checkSpine(m.echoTree(tree), N);
checkSpine(m.spine(BigInt(N)), N);

// A zigzag path repeats a two-step cycle, which is folded.
let zigzag = { $tag: "Node", left: { $tag: "Leaf" }, right: 7 };
for (let i = 0; i < N; i++) {
  zigzag = i % 2 === 0
    ? { $tag: "Node", left: zigzag, right: { $tag: "Leaf" } }
    : { $tag: "Node", left: { $tag: "Leaf" }, right: zigzag };
}
refused(() => m.echoTree(zigzag),
  /^t\(\.right\.left ×500000\)\.right: expected a Tree object$/);

// A list type with a parameter.
let seq = { $tag: "Stop" };
for (let i = 0; i < N; i++) seq = { $tag: "Step", item: "x", rest: seq };
const checkSeq = (s, n) => {
  let i = 0;
  for (; s.$tag === "Step"; s = s.rest, i++) if (s.item !== "x") assert.fail(`item ${i}`);
  assert.equal(i, n);
};
checkSeq(m.echoSeq(seq), N);
checkSeq(m.steps(BigInt(N)), N);
refused(() => m.echoSeq({ $tag: "Step", item: "x", rest: { $tag: "Step", item: "\uD800", rest: { $tag: "Stop" } } }),
  /^s\.rest\.item: a lone surrogate \(U\+D800\) at index 0;/);
console.log("ok");
"#;
    run_script(
        "deep",
        &[("deep.mjs", example(&examples, "deep.sw"))],
        script,
    );
}

/// Data types defined together cross the boundary as deep as plain ones:
/// a tree a million deep, through its forest, decoded and encoded, and built
/// by Stitchwort code. Recursion over it is a resource error, not a crash.
/// Traversing the types (which refer to each other) terminating, and
/// traversing a deep value without overflowing, are separate properties
/// (docs/proposals/mutual-recursion.md §8.6).
#[test]
fn deep_mutual_values_cross_the_boundary() {
    let examples = examples();
    let script = r#"
import * as m from "./mutual-data.mjs";
import assert from "node:assert/strict";

const N = 1000000;
const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message));

// A tree a million deep: each node's only child is the next one down.
let tree = { $tag: "Node", label: 0n, kids: { $tag: "FNil" } };
for (let i = 1; i <= N; i++) {
  tree = { $tag: "Node", label: BigInt(i), kids: { $tag: "FCons", first: tree, rest: { $tag: "FNil" } } };
}
// Labels count down to 0 at the bottom (`deep`'s count up, so aren't
// checked).
const checkDeep = (t, n, labelled = true) => {
  let depth = 0;
  while (t.kids.$tag === "FCons") {
    if (t.kids.rest.$tag !== "FNil" || (labelled && t.label !== BigInt(n - depth))) {
      assert.fail(`depth ${depth}`);
    }
    t = t.kids.first;
    depth++;
  }
  assert.equal(depth, n);
};
checkDeep(m.echoTree(tree), N);
checkDeep(m.deep(BigInt(N)), N, false);
// The forest it's in, too.
const forest = { $tag: "FCons", first: tree, rest: { $tag: "FNil" } };
const back = m.echoForest(forest);
checkDeep(back.first, N);

// A mistake at the bottom is found, and where it is is summarised.
let bad = { $tag: "Node", label: -1n, kids: { $tag: "FNil" } };
for (let i = 0; i < N; i++) bad = { $tag: "Node", label: 0n, kids: { $tag: "FCons", first: bad, rest: { $tag: "FNil" } } };
refused(() => m.echoTree(bad),
  /^t\(\.kids\.first ×1000000\)\.label: expected a non-negative bigint$/);
// An alternating path folds its two-step cycle.
let alternating = { $tag: "Node", label: -1n, kids: { $tag: "FNil" } };
for (let i = 0; i < 6; i++) alternating = { $tag: "Node", label: 0n, kids: { $tag: "FCons", first: alternating, rest: { $tag: "FNil" } } };
refused(() => m.echoTree(alternating),
  /^t\(\.kids\.first ×6\)\.label: expected a non-negative bigint$/);
// A tree that contains itself, through its forest.
const loop = { $tag: "Node", label: 0n, kids: { $tag: "FNil" } };
loop.kids = { $tag: "FCons", first: loop, rest: { $tag: "FNil" } };
refused(() => m.size(loop), /contains itself/);

// `size` and `sizeForest` call each other, so a deep tree runs out of
// stack: a resource error, after which the module still works.
assert.throws(() => m.size(tree), (e) => e instanceof m.StitchwortResourceError);
assert.equal(m.size({ $tag: "Node", label: 0n, kids: { $tag: "FNil" } }), 1n);

// With a parameter: a rose tree of texts, a million deep.
let rose = { $tag: "Bloom", value: "x", kids: { $tag: "NoRoses" } };
for (let i = 0; i < N; i++) {
  rose = { $tag: "Bloom", value: "x", kids: { $tag: "MoreRoses", first: rose, rest: { $tag: "NoRoses" } } };
}
let r = m.echoRose(rose);
let depth = 0;
for (; r.kids.$tag === "MoreRoses"; r = r.kids.first) depth++;
assert.equal(depth, N);
refused(() => m.echoRose({ $tag: "Bloom", value: 1n, kids: { $tag: "NoRoses" } }), /^r\.value: /);
console.log("ok");
"#;
    run_script(
        "mutual-data",
        &[("mutual-data.mjs", example(&examples, "mutual-data.sw"))],
        script,
    );
}

/// A type without constructors has no values: its declaration is `never`,
/// and the decoder says so.
#[test]
fn a_type_without_values_refuses_everything() {
    let source = "type Never : Type\n\nexport def fromNever (n : Never) : Nat := 0\n";
    let mut session = new_session();
    session.load("never.sw", source).expect("checks");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    assert!(
        output.dts.contains("export type Never = never;\n"),
        "{}",
        output.dts
    );
    let script = r#"
import * as m from "./never.mjs";
import assert from "node:assert/strict";
assert.throws(() => m.fromNever({ $tag: "Never" }), /^StitchwortInputError: n: unknown \$tag "Never"; expected nothing: Never has no values$/);
console.log("ok");
"#;
    run_script("never", &[("never.mjs", &session)], script);
}

/// Property-style: data types whose fields, constructors and parameters are
/// named from a pool of awkward names (`tag`, `__proto__`, primes, the
/// runtime's own names, JS globals and reserved words), exported under such
/// names too. On random values, each export must give back exactly what it
/// was given; every object must have its own key for each of its fields (so
/// no two fields share one, and none sets the prototype); and the TypeScript
/// declarations must accept exactly those objects.
/// `text` as a Stitchwort string literal.
fn sw_string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '$' => out.push_str("\\$"),
            '\n' => out.push_str("\\n"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[test]
fn awkward_names_never_collide() {
    const FIELDS: &[&str] = &[
        "tag",
        "__proto__",
        "constructor",
        "toString",
        "valueOf",
        "hasOwnProperty",
        "prototype",
        "length",
        "x",
        "x'",
        "x''",
        "tag'",
        "tag''",
        "_tag",
        "tag_",
        "__proto__'",
        "path",
        "inside",
        "v0",
        "v1",
        "s0",
        "arg0",
        "arg1",
        "e",
        "m",
        "n",
        "undefined",
        "eval",
        "arguments",
        "class",
        "new",
        "delete",
        "default",
        "this",
        "enter",
        "decode",
        "encode",
        "data",
        "list",
        "close",
        "refuse",
        "value",
        "kind",
        "open",
        "info",
        "args",
        "fields",
        "out",
        "root",
        "head",
        "tail",
        "chars",
        "code",
    ];
    // Types and definitions share a namespace, so these are disjoint.
    const TYPES: &[&str] = &[
        "Tag", "Map", "Error", "Array", "Symbol", "Box'", "Box''", "Tag'", "LEAF", "DATA", "PARAM",
        "Promise", "Function",
    ];
    const EXPORTS: &[&str] = &[
        "enter",
        "decode",
        "encode",
        "data",
        "list",
        "close",
        "refuse",
        "describe",
        "pathText",
        "scalars",
        "outOfResources",
        "define",
        "datatype",
        "leaf",
        "param",
        "encodeChar",
        "wellFormed",
        "listOf",
        "scalarEndingAt",
        "charsOfText",
        "textOfChars",
        "Set",
        "BigInt",
        "String",
        "JSON",
        "Object",
        "Number",
        "RangeError",
        "Refusal",
        "NONE",
        "NAT",
        "TEXT",
        "LIST",
        "globalThis",
        "NaN",
        "Infinity",
    ];
    const CTORS: &[&str] = &["Tag", "Object", "X'", "X''", "Proto", "C"];
    // Names `js.name` gives tag values and keys, and `js.tag` tag keys
    // (docs/proposals/attributes.md §7.3): written exactly, never mangled,
    // and escaped correctly in the JS and the `.d.ts`. `__proto__` is a
    // tag value only: as a key it's refused, as is the empty name
    // (`examples/reject/attribute-proto-key.sw`, `attribute-empty-name.sw`).
    const NAMES: &[&str] = &[
        "tag",
        "$tag",
        "constructor",
        "toString",
        "hasOwnProperty",
        "__proto__",
        "0",
        "10",
        "a-b",
        "x y",
        "\"",
        "\\",
        "\n",
        "\u{1}",
        "\u{7f}",
        "$",
        "é",
        "\u{1F600}",
        "CIRCLE",
        "center_x",
    ];
    const TAG_KEYS: &[&str] = &[
        "type",
        "kind",
        "tag",
        "$type",
        "constructor",
        "0",
        "a-b",
        "é",
        "\u{1F600}",
        "\"",
        "\n",
    ];
    const ROUNDS: usize = 4;
    const TYPES_PER_ROUND: usize = 8;
    const CASES_PER_EXPORT: usize = 10;
    const RECORDS_PER_ROUND: usize = 3;

    let mut rng = Rng(0x5eed_0fa7_4a3e);
    let pick = |rng: &mut Rng, pool: &[&'static str], n: usize| -> Vec<&'static str> {
        let mut pool = pool.to_vec();
        (0..n.min(pool.len()))
            .map(|_| pool.swap_remove(rng.below(pool.len())))
            .collect()
    };
    for round in 0..ROUNDS {
        let types = pick(&mut rng, TYPES, TYPES_PER_ROUND);
        let exports = pick(&mut rng, EXPORTS, TYPES_PER_ROUND);
        let mut source = String::new();
        // Each constructor's tag key, tag value and number of fields, which
        // its objects' own keys must match (one more, for the tag).
        let mut counts = Vec::new();
        for (k, (ty, export)) in types.iter().zip(&exports).enumerate() {
            let mut field_types = vec!["Nat", "Text", "Bool", "Char", "List Nat", "Option Text"];
            field_types.extend(&types[..k]);
            let mut ctors = Vec::new();
            // Half the types choose their tag key (docs/proposals/attributes.md).
            let tag_key = if rng.below(2) == 0 {
                TAG_KEYS[rng.below(TAG_KEYS.len())]
            } else {
                "$tag"
            };
            let mut tags_used: Vec<String> = Vec::new();
            let n = 1 + rng.below(3);
            for (c, ctor) in pick(&mut rng, CTORS, n).into_iter().enumerate() {
                let ctor = format!("{ctor}{round}{k}");
                // Half the constructors choose their tag value.
                let mut tag = ctor.clone();
                let mut attrs = String::new();
                let value = NAMES[rng.below(NAMES.len())];
                if rng.below(2) == 0 && !tags_used.iter().any(|t| t == value) {
                    tag = value.to_string();
                    attrs = format!("@[js.name {}] ", sw_string(value));
                }
                tags_used.push(tag.clone());
                let n = rng.below(6);
                let fields = pick(&mut rng, FIELDS, n);
                // Keys must differ from each other and from the tag key: a
                // field called `__proto__` always needs another, and a third
                // of the rest choose one.
                let mut keys: Vec<String> = Vec::new();
                let fields: Vec<String> = fields
                    .iter()
                    .map(|f| {
                        // The first constructor isn't recursive, so values end.
                        let ty = if c > 0 && rng.below(3) == 0 {
                            ty
                        } else {
                            field_types[rng.below(field_types.len())]
                        };
                        // Another field's default key is never free: it may
                        // come later.
                        let default = f.replace('\'', "$");
                        let free = |key: &str, keys: &[String]| {
                            key != tag_key
                                && key != "__proto__"
                                && !keys.iter().any(|k| k == key)
                                && !fields.iter().any(|g| g.replace('\'', "$") == key)
                        };
                        let chosen = NAMES[rng.below(NAMES.len())];
                        let default_free = default != tag_key && default != "__proto__";
                        let renamed = if (!default_free || rng.below(3) == 0) && free(chosen, &keys)
                        {
                            Some(chosen.to_string())
                        } else if !default_free {
                            Some(format!("$other{}", keys.len()))
                        } else {
                            None
                        };
                        keys.push(renamed.clone().unwrap_or(default));
                        match renamed {
                            Some(key) => format!("(@[js.name {}] {f} : {ty})", sw_string(&key)),
                            None => format!("({f} : {ty})"),
                        }
                    })
                    .collect();
                counts.push(format!(
                    "[{}, {}, {}]",
                    js_string_literal(tag_key),
                    js_string_literal(&tag),
                    fields.len() + 1
                ));
                ctors.push((ctor, attrs, fields));
            }
            if tag_key != "$tag" {
                let _ = writeln!(source, "@[js.tag {}]", sw_string(tag_key));
            }
            let _ = writeln!(source, "type {ty} : Type =");
            for (ctor, attrs, fields) in &ctors {
                let _ = writeln!(source, "  | {attrs}{ctor} {}", fields.join(" "));
            }
            let ctors: Vec<(String, Vec<String>)> =
                ctors.into_iter().map(|(c, _, f)| (c, f)).collect();
            let param = FIELDS[rng.below(FIELDS.len())];
            let _ = writeln!(source, "\nexport def {export} : ({param} : {ty}) -> {ty}");
            for (ctor, fields) in &ctors {
                let vars: Vec<String> = (0..fields.len()).map(|i| format!("y{i}")).collect();
                let vars = vars.join(" ");
                let _ = writeln!(source, "  | {ctor} {vars} => {ctor} {vars}");
            }
            source.push('\n');
        }
        // Records (docs/proposals/records.md §11.2): no tag, so a field `tag`
        // is the key `tag`. Each is exported through an update that reads a
        // field with `.`.
        for k in 0..RECORDS_PER_ROUND {
            let mut field_types = vec!["Nat", "Text", "Bool", "Char", "List Nat", "Option Text"];
            field_types.extend(&types);
            let count = 1 + rng.below(6);
            let fields = pick(&mut rng, FIELDS, count);
            let mut declared: Vec<String> = Vec::new();
            let mut chosen_keys: Vec<&str> = Vec::new();
            for (i, f) in fields.iter().enumerate() {
                let ty = field_types[rng.below(field_types.len())];
                // `__proto__` needs another key; a third of the rest choose
                // one, never another field's.
                let chosen = NAMES[rng.below(NAMES.len())];
                let free = chosen != "__proto__"
                    && !chosen_keys.contains(&chosen)
                    && !fields.iter().any(|g| g.replace('\'', "$") == chosen);
                if *f == "__proto__" || (rng.below(3) == 0 && free) {
                    let key = if free {
                        chosen_keys.push(chosen);
                        chosen.to_string()
                    } else {
                        format!("$other{i}")
                    };
                    declared.push(format!("@[js.name {}] {f} : {ty}", sw_string(&key)));
                } else {
                    declared.push(format!("{f} : {ty}"));
                }
            }
            let _ = writeln!(source, "type Rec{round}{k} = {{ {} }}", declared.join(", "));
            let f = fields[rng.below(fields.len())];
            let _ = writeln!(
                source,
                "\nexport def record{round}{k} (r : Rec{round}{k}) : Rec{round}{k} := {{ r | {f} = r.{f} }}\n"
            );
        }

        let name = format!("awkward-{round}.sw");
        let mut session = new_session();
        if let Err(diagnostics) = session.load(&name, &source) {
            let rendered: String = diagnostics
                .iter()
                .map(|d| render(&session.sources, d, false))
                .collect();
            panic!("{name} doesn't check:\n{rendered}\n{source}");
        }
        let g = &session.elab.backend();
        let output = stitchwort_js::generate(g, Limits::default()).expect("extraction succeeds");
        let mut script = format!(
            "import * as m from \"./module.mjs\";\n\
             import assert from \"node:assert/strict\";\n\
             const counts = [{}];\n\
             const check = (v) => {{\n\
               if (typeof v !== \"object\" || v === null) return;\n\
               if (Array.isArray(v)) {{ v.forEach(check); return; }}\n\
               assert.equal(Object.getPrototypeOf(v), Object.prototype);\n\
               const matches = counts.filter(([k, t]) => Object.hasOwn(v, k) && v[k] === t);\n\
               if (matches.length === 1) assert.equal(Object.keys(v).length, matches[0][2], JSON.stringify(Object.keys(v)));\n\
               Object.values(v).forEach(check);\n\
             }};\n",
            counts.join(", ")
        );
        let mut typescript = String::from("import * as m from \"./module\";\n");
        for id in (0..g.env.defs().len())
            .map(DefId)
            .filter(|id| g.def(*id).export())
        {
            let sig = exportable(g, id).expect("exports check");
            let (_, b) = &sig.params[0];
            for _ in 0..CASES_PER_EXPORT {
                let value = random_value(g, b, &mut rng, 3);
                let literal = boundary_literal(g, b, &value).expect("argument encodes");
                let _ = writeln!(
                    script,
                    "{{ const input = {literal}; check(input); const r = m.{}({literal}); check(r); assert.deepEqual(r, input); assert.deepEqual(Object.keys(r), Object.keys(input)); }}",
                    sig.name
                );
                let _ = writeln!(typescript, "m.{}({literal});", sig.name);
            }
        }
        script.push_str("console.log(\"ok\");\n");

        let dir = TempFolder::new(&format!("stitchwort-awkward-{round}"));
        std::fs::write(dir.join("module.mjs"), &output.js).expect("write module");
        std::fs::write(dir.join("module.d.ts"), &output.dts).expect("write declarations");
        std::fs::write(dir.join("test.mjs"), &script).expect("write script");
        std::fs::write(dir.join("check.ts"), &typescript).expect("write TypeScript");
        let result = Command::new("node")
            .arg("test.mjs")
            .current_dir(&dir)
            .output()
            .expect("run `node`");
        assert!(
            result.status.success() && String::from_utf8_lossy(&result.stdout).trim() == "ok",
            "{name}:\n{}\n--- source ---\n{source}",
            String::from_utf8_lossy(&result.stderr)
        );
        let result = Command::new("tsc")
            .args(["--noEmit", "--strict", "--target", "es2020", "check.ts"])
            .current_dir(&dir)
            .output()
            .expect("run `tsc`");
        assert!(
            result.status.success(),
            "{name}: the declarations don't accept the module's values:\n{}{}\n--- module.d.ts ---\n{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr),
            output.dts
        );
    }
}

/// Each text native is used only for the exact definition it was written for
/// (by content hash), and every one of them applies to the prelude. If this
/// fails after a change to the prelude, check each native listed against the
/// changed definition, then update its hash in `TEXT_NATIVES`.
#[test]
fn text_natives_are_bound_to_the_prelude() {
    let session = Session::eager();
    let bindings = stitchwort_js::bind_text_natives(&session.elab.backend()).expect("hashes");
    let unbound: Vec<String> = bindings
        .iter()
        .filter(|b| !b.bound)
        .map(|b| format!("{}: {:?}", b.name, b.hash))
        .collect();
    assert!(
        unbound.is_empty(),
        "text natives not bound to the prelude's definitions:\n{}",
        unbound.join("\n")
    );
}

/// The `bigint` representation and every integer native apply to the
/// prelude's `Int` and its definitions. If the prelude changes, this prints
/// the new hashes: check the representation or the native against the
/// changed declaration before updating them in `crates/js`.
#[test]
fn int_is_bound_to_the_prelude() {
    let session = Session::eager();
    let binding = stitchwort_js::bind_int(&session.elab.backend()).expect("hashes");
    let mut unbound: Vec<String> = binding
        .natives
        .iter()
        .filter(|b| !b.bound)
        .map(|b| format!("{}: {:?}", b.name, b.hash))
        .collect();
    if !binding.bound {
        unbound.insert(0, format!("the data type `Int`: {:?}", binding.hash));
    }
    assert!(
        unbound.is_empty(),
        "integer representation or natives not bound to the prelude's declarations:\n{}",
        unbound.join("\n")
    );
}

/// The `bigint` representation of `Nat` and the string representation of
/// `Text` apply to the prelude's declarations. If the prelude changes, this
/// prints the new hashes: re-check the JS representation against the changed
/// declarations before updating `NAT_DATA_HASH` or `TEXT_DATA_HASH` in
/// `crates/js`.
#[test]
fn nat_and_text_are_bound_to_the_prelude() {
    let session = Session::new();
    let g = &session.elab.backend();
    let mut unbound = Vec::new();
    for (name, builtin, expected) in [
        ("Nat", Builtin::Nat, stitchwort_js::NAT_DATA_HASH),
        ("Text", Builtin::Text, stitchwort_js::TEXT_DATA_HASH),
    ] {
        let d = g
            .env
            .registry()
            .data(builtin)
            .unwrap_or_else(|| panic!("the prelude declares {name}"));
        let hash = data_hash(g, d).expect("hashes").expect("checked").hex();
        if hash != expected {
            unbound.push(format!("the data type `{name}`: {hash:?}"));
        }
    }
    assert!(
        unbound.is_empty(),
        "`Nat` or `Text` representation not bound to the prelude's declarations; \
         re-check the JS representation and update its hash in `crates/js`:\n{}",
        unbound.join("\n")
    );
}

/// The `number` codec of `SafeNat` and `SafeInt` is written for the library's
/// declarations (std/Int/Safe.sw), bounds included. If they change, this
/// prints the new hashes: re-check the codec in `crates/js` (`safe_codecs`)
/// against the changed declarations before updating `SAFE_NAT_HASH` or
/// `SAFE_INT_HASH` in `crates/rt`.
#[test]
fn safe_numbers_are_bound_to_the_library() {
    let examples = examples();
    let session = example(&examples, "safe-numbers.sw");
    let g = &session.elab.backend();
    let mut unbound = Vec::new();
    for (name, builtin, expected) in [
        ("SafeNat", Builtin::SafeNat, stitchwort_js::SAFE_NAT_HASH),
        ("SafeInt", Builtin::SafeInt, stitchwort_js::SAFE_INT_HASH),
    ] {
        let d = g
            .env
            .registry()
            .data(builtin)
            .unwrap_or_else(|| panic!("the library declares {name}"));
        let hash = data_hash(g, d).expect("hashes").expect("checked").hex();
        if hash != expected {
            unbound.push(format!("the data type `{name}`: {hash:?}"));
        }
    }
    assert!(
        unbound.is_empty(),
        "`SafeNat` or `SafeInt` codec not bound to the library's declarations; \
         re-check the JS codec and update its hash in `crates/rt`:\n{}",
        unbound.join("\n")
    );
}

/// Definitions that call each other (docs/proposals/mutual-recursion.md
/// §8.6). Tail calls between two members are loops (SW-40): each member's
/// loop inlines the other, so `isEven` on a large number runs in constant
/// stack. `inner`'s self-call under addition (`x + inner xs xss`) is a loop
/// with an accumulator too, so `total` of a million elements finishes.
#[test]
fn mutual_tail_calls_are_loops() {
    let examples = examples();
    let script = r#"
import * as mutual from "./mutual.mjs";
import assert from "node:assert/strict";

assert.equal(mutual.isEven(1000n), true);
assert.equal(mutual.isEven(10000000n), true);
assert.equal(mutual.isOdd(10000001n), true);
assert.equal(mutual.shifted(1000001n, 5n), 6n);
assert.equal(mutual.total([Array(1000000).fill(1n)]), 1000000n);
assert.equal(mutual.isOdd(7n), true);
assert.equal(mutual.total([[1n, 2n], [], [3n]]), 6n);
console.log("ok");
"#;
    run_script(
        "mutual",
        &[("mutual.mjs", example(&examples, "mutual.sw"))],
        script,
    );
}

/// Deep recursion through `match` (docs/proposals/syntax-conveniences.md
/// section 4). A `match` that is a whole right-hand side is part of the case
/// tree, so its tail call to the owner is a loop (`countTail`). A lifted
/// `match` (here because the equation is named, `countNamed`) in tail
/// position is inlined into the owner's loop (SW-40), so its tail call to
/// the owner is a loop too. A lifted `match` that isn't in tail position
/// (`count`'s, an argument of `+`) still uses a stack frame per step and
/// runs out of stack, cleanly, as a resource error.
#[test]
fn deep_recursion_through_match() {
    let examples = examples();
    let script = r#"
import * as m from "./match.mjs";
import assert from "node:assert/strict";

assert.equal(m.countTail(1000000n), 0n);
assert.equal(m.countNamed(1000000n), 0n);
assert.throws(
  () => m.count(1000000n),
  (e) =>
    e instanceof m.StitchwortResourceError &&
    /^count: ran out of resources/.test(e.message) &&
    e.cause instanceof RangeError,
);
// Afterwards, everything still works.
assert.equal(m.count(10n), 11n);
console.log("ok");
"#;
    run_script(
        "match",
        &[("match.mjs", example(&examples, "match.sw"))],
        script,
    );
}

/// SW-40: the tail calls of `examples/extract/tail-calls.sw` are loops, so
/// each runs a million (or ten million) turns deep in Node's default stack:
/// a call in a branch of `if h:`, a call in a lifted `match` (in an arm, or
/// after an `if`), and calls between two members of a group. Before, each
/// overflowed.
#[test]
fn more_tail_calls_are_loops() {
    let examples = examples();
    let script = r#"
import * as t from "./tail-calls.mjs";
import assert from "node:assert/strict";

const N = 1000000n;
assert.equal(t.countDown(10n * N), 10n * N);
const ones = Array(1000000).fill(1n);
assert.equal(t.firstOver(0n, ones), 1n);
assert.equal(t.firstOver(5n, ones), undefined);
assert.equal(t.lookupLast(N), "x");
assert.equal(t.steps(N), N);
const added = t.closures(N);
assert.equal(added.length, 1000000);
assert.equal(added[0], 100n);
assert.equal(added[999999], 100n + N - 1n);
assert.equal(t.isEven(10n * N), true);
assert.equal(t.isOdd(10n * N + 1n), true);
assert.equal(t.rounds(0n, N), 3n * N / 2n);
console.log("ok");
"#;
    run_script(
        "tailcalls",
        &[("tail-calls.mjs", example(&examples, "tail-calls.sw"))],
        script,
    );
}

/// SW-40: a definition by `decreasing` runs `f.%step x (y c p => f y c) c`
/// (crates/elab/src/decreasing.rs), so its recursive calls are calls of a
/// parameter of `f.%step`. Its loop inlines `f.%step`, and each call of
/// that parameter is a turn: in a branch of `if h:` (`pairsIn`), in a
/// constructor's field (`countdownFrom`, which builds the list a cell at a
/// time), or in a `match` lifted out of `f.%step`, which is passed the
/// parameter (`countdownNamed`, shaped like `List.unfold`). Not an example in `examples/extract`, since the reference
/// evaluator doesn't run such a definition: the answers are checked here.
#[test]
fn decreasing_recursion_is_a_loop() {
    let source = r#"
import Std (List, Nat)

def pairsIn (n: Nat) (count: Nat): Nat
    decreasing n
:=
  if h: n < 2 then count else pairsIn (n - 2) (count + 1) [decreasing := arithmetic]

export def pairs (n: Nat): Nat := pairsIn n 0

def countdownFrom (n: Nat): List Nat
    decreasing n
:=
  if h: n = 0 then Nil else Cons n (countdownFrom (n - 1) [decreasing := arithmetic])

export def countdown (n: Nat): List Nat := countdownFrom n

def countdownNamed (n: Nat): List Nat
    decreasing n
:=
  match e: n with
    | Zero => Nil
    | Succ k => Cons n (countdownNamed k [decreasing := arithmetic])

export def countdownLength (n: Nat): Nat := List.foldLeft (countdownNamed n) 0 (count d => count + 1)

export def digitCount (n: Nat): Nat := List.foldLeft (Nat.digits n).toList 0 (count d => count + 1)
"#;
    let mut session = new_session();
    if let Err(diagnostics) = session.load("decreasing.sw", source) {
        let rendered: String = diagnostics
            .iter()
            .map(|d| render(&session.sources, d, false))
            .collect();
        panic!("doesn't check:\n{rendered}");
    }
    let js = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds")
        .js;
    // Each loop, from its `const` to the end of its body.
    let loops: String = [
        "const $Main$dpairsIn = ",
        "const $Main$dcountdownFrom = ",
        "const $Main$dcountdownNamed = ",
    ]
    .iter()
    .map(|start| {
        let def = &js[js.find(start).expect("the definition is generated")..];
        &def[..def.find("\n};\n").expect("its body ends") + 4]
    })
    .collect();
    insta::assert_snapshot!("decreasing-loops.js", loops);
    let script = r#"
import * as d from "./decreasing.mjs";
import assert from "node:assert/strict";

const N = 1000000n;
assert.equal(d.pairs(0n), 0n);
assert.equal(d.pairs(5n), 2n);
assert.equal(d.pairs(2n * N + 1n), N);
assert.deepEqual(d.countdown(0n), []);
assert.deepEqual(d.countdown(3n), [3n, 2n, 1n]);
const list = d.countdown(N);
assert.equal(list.length, 1000000);
assert.equal(list[0], N);
assert.equal(list[999999], 1n);
assert.equal(d.countdownLength(0n), 0n);
assert.equal(d.countdownLength(N), N);
// `Nat.digits` is by `decreasing` too.
assert.equal(d.digitCount(0n), 1n);
assert.equal(d.digitCount(10n ** 20000n), 20001n);
console.log("ok");
"#;
    run_script_on("decreasing", &[("decreasing.mjs", js)], script);
}

/// A member of a group with no runtime parameters (only an erased type
/// parameter) is a thunk, never a value computed when the module loads:
/// `k` calls `f`, which is defined after it. No source program reaches this
/// (any cycle through such a member loses every argument's size, so it's
/// refused), so the group, with no cycle at all, is built in the kernel
/// directly: a group bigger than necessary is still admitted.
#[test]
fn a_group_member_with_only_erased_parameters_is_a_thunk() {
    use std::rc::Rc;
    use stitchwort_core::check::{declare_def, define_def, define_group};
    use stitchwort_core::{Icit, Sort};

    let mut session = new_session();
    session
        .load("empty.sw", "")
        .expect("an empty module checks");
    let g = &mut session.elab.kernel;
    let nat = g.find_data("Nat").expect("Nat");
    let add = DefId(
        g.env
            .defs()
            .iter()
            .position(|d| &**d.name() == "Nat.add")
            .expect("Nat.add"),
    );
    let nat_ty = || Rc::new(Term::Data(nat, Vec::new()));
    let span = g.def(add).span();
    let num = |n: u32| Term::Nat(Rc::new(BigUint::from(n)));
    let app = |f: Term, a: Term| Term::App(Rc::new(f), Rc::new(a), Icit::Explicit);
    // k : [a : Type] -> Nat;  k = f 3
    let k_ty = Term::Pi(
        "a".into(),
        Icit::Implicit,
        Rc::new(Term::Sort(Sort::Type(0))),
        nat_ty(),
        ProofMark::Unknown,
    );
    let k = declare_def(g, &"k".into(), &"Main.k".into(), &k_ty, false, false, span).unwrap();
    // f : Nat -> Nat;  f n = n + 1
    let f_ty = Term::Pi(
        "n".into(),
        Icit::Explicit,
        nat_ty(),
        nat_ty(),
        ProofMark::Unknown,
    );
    let f = declare_def(g, &"f".into(), &"Main.f".into(), &f_ty, false, false, span).unwrap();
    let k_body = Term::Lam(
        "a".into(),
        Icit::Implicit,
        Rc::new(app(Term::Def(f), num(3))),
        ProofMark::Unknown,
    );
    let f_body = Term::Lam(
        "n".into(),
        Icit::Explicit,
        Rc::new(app(app(Term::Def(add), Term::Var(0)), num(1))),
        ProofMark::Unknown,
    );
    define_group(g, &[(k, k_body), (f, f_body)]).unwrap();
    // export useK : Nat -> Nat;  useK n = n + k [Nat]
    let use_k = declare_def(
        g,
        &"useK".into(),
        &"Main.useK".into(),
        &f_ty,
        false,
        true,
        span,
    )
    .unwrap();
    let k_nat = Term::App(
        Rc::new(Term::Def(k)),
        Rc::new(Term::Data(nat, Vec::new())),
        Icit::Implicit,
    );
    let use_k_body = Term::Lam(
        "n".into(),
        Icit::Explicit,
        Rc::new(app(app(Term::Def(add), Term::Var(0)), k_nat)),
        ProofMark::Unknown,
    );
    define_def(g, use_k, &use_k_body).unwrap();

    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    assert!(
        output.js.contains("const $Main$dk = () => "),
        "{}",
        output.js
    );
    let script = r#"
import { useK } from "./erased.mjs";
import assert from "node:assert/strict";
assert.equal(useK(1n), 5n);
console.log("ok");
"#;
    run_script_on("erased", &[("erased.mjs", output.js)], script);
}

/// A text literal is one compact list in the checked term, however long, and
/// extracts to one JS string literal, or (with list-based text) to that
/// string turned into a cons list in a loop. Both give the same results, and
/// user code's match on `MkText` sees the characters (compact text, stage 2).
#[test]
fn long_literals_extract_as_strings() {
    let text: String = (0..300_000)
        .map(|i| match i % 6 {
            0 => '\u{1F600}',
            1 => '"',
            2 => '\\',
            3 => '\n',
            _ => 'a',
        })
        .collect();
    let mut literal = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => literal.push_str("\\\""),
            '\\' => literal.push_str("\\\\"),
            '\n' => literal.push_str("\\n"),
            '\u{1F600}' => literal.push_str("\\u{1F600}"),
            c => literal.push(c),
        }
    }
    literal.push('"');
    let source = format!(
        "import Std (Text)\n\n\
         export def longText (b : Bool) : Text := {literal}\n\n\
         export def firstTwo (b : Bool) : List Char := firstTwoOf {literal}\n\n\
         def firstTwoOf : Text -> List Char\n  \
         | MkText (Cons a (Cons b rest)) => [a, b]\n  \
         | t => []\n\n\
         export def longChars (b : Bool) : List Char := Text.toList {literal}\n"
    );
    let mut session = new_session();
    if let Err(errors) = session.load("long.sw", &source) {
        panic!("{:?}", errors.iter().map(|d| d.code).collect::<Vec<_>>());
    }
    let g = &session.elab.backend();
    let native = stitchwort_js::generate(g, Limits::default()).expect("extraction succeeds");
    let list =
        stitchwort_js::generate_with(g, Limits::default(), LIST_TEXT).expect("extraction succeeds");
    assert!(native.js.contains("\"\\u{1f600}\\\"\\\\\\u{a}a"));
    assert!(
        list.js
            .contains("chars: charsOfText(\"\\u{1f600}\\\"\\\\\\u{a}a")
    );
    let script = r#"
import * as native from "./native.mjs";
import * as list from "./list.mjs";
import assert from "node:assert/strict";

const expected = "\u{1F600}\"\\\naa".repeat(50000);
for (const m of [native, list]) {
  assert.equal(m.longText(true), expected);
  assert.deepEqual(m.firstTwo(true), ["\u{1F600}", "\""]);
  const cs = m.longChars(true);
  assert.equal(cs.length, 300000);
  assert.equal(cs.join(""), expected);
}
console.log("ok");
"#;
    run_script_on(
        "long-literals",
        &[("native.mjs", native.js), ("list.mjs", list.js)],
        script,
    );
}

/// SW-335: `==` on `Text` inside a lambda argument that is checked after the
/// later arguments (its parameter's type isn't known until `xs` is) used to
/// be written out as `Text.decEqFrom … (List.decEq … (Text.toList a) …)`,
/// comparing character lists, instead of the call of `Text.decEq`, which is
/// native in generated code.
#[test]
fn an_inlined_text_comparison_calls_the_native() {
    let source = "import Std (Eq, List, Option, Text)\n\n\
        type Item = { id: Text, n: Nat }\n\n\
        export def countWith (xs: List Item) (target: Text): Nat :=\n  \
        List.length (List.filter xs (r => r.id == target))\n\n\
        export def findWith (xs: List Item) (target: Text): Nat :=\n  \
        Option.getOrElse (Option.map (List.find xs (r => r.id == target)) (r => r.n)) 0\n";
    let mut session = new_session();
    if let Err(errors) = session.load("compare.sw", source) {
        panic!("{:?}", errors.iter().map(|d| d.code).collect::<Vec<_>>());
    }
    let g = &session.elab.backend();
    let js = stitchwort_js::generate(g, Limits::default())
        .expect("extraction succeeds")
        .js;
    for name in ["countWith", "findWith"] {
        let line = js
            .lines()
            .find(|l| l.starts_with(&format!("const $Main$d{name} =")))
            .unwrap_or_else(|| panic!("no definition of {name}"));
        assert!(line.contains("$Std$dText$ddecEq("), "{line}");
        assert!(
            !line.contains("decEqFrom")
                && !line.contains("List$ddecEq")
                && !line.contains("toList")
                && !line.contains("charsOfText"),
            "{name} compares characters: {line}"
        );
    }
    let script = r#"
import * as m from "./compare.mjs";
import assert from "node:assert/strict";
const xs = [{ id: "a", n: 1n }, { id: "b", n: 2n }, { id: "b", n: 3n }];
assert.equal(m.countWith(xs, "b"), 2n);
assert.equal(m.countWith(xs, "c"), 0n);
assert.equal(m.findWith(xs, "a"), 1n);
assert.equal(m.findWith(xs, "z"), 0n);
console.log("ok");
"#;
    run_script_on("compare", &[("compare.mjs", js)], script);
}

/// SW-343: the same comparison as the scrutinee of a `match` (a lifted
/// helper's call, whose argument was read back from its value, unfolding
/// `Text.decEq` and everything else the lambda calls), with the key taken by
/// a function defined by pattern matching, alone and inside another function.
#[test]
fn a_text_comparison_in_a_match_scrutinee_calls_the_native() {
    let source = "import Std (Eq, List, Option, Text, Nat, Int)\n\n\
        type Thing =\n  \
        | A (ref: Nat) (id: Text) (start: Int)\n  \
        | B (ref: Nat) (id: Text) (start: Int) (label: Text)\n\n\
        def thingId: Thing -> Text\n  \
        | A _ id _ => id\n  \
        | B _ id _ _ => id\n\n\
        def findThing (id: Text) (xs: List Thing): Option Thing :=\n  \
        xs.find (t => thingId t == id)\n\n\
        export def viaHelper (id: Text) (xs: List Thing): Nat :=\n  \
        match findThing id xs with\n    \
        | None => 0\n    \
        | Some (A r _ _) => r\n    \
        | Some (B r _ _ _) => r + 100\n\n\
        export def direct (id: Text) (xs: List Thing): Nat :=\n  \
        match List.find xs (t => thingId t == id) with\n    \
        | None => 0\n    \
        | Some _ => 1\n";
    let mut session = new_session();
    if let Err(errors) = session.load("scrutinee.sw", source) {
        panic!("{:?}", errors.iter().map(|d| d.code).collect::<Vec<_>>());
    }
    let g = &session.elab.backend();
    let js = stitchwort_js::generate(g, Limits::default())
        .expect("extraction succeeds")
        .js;
    for name in ["viaHelper", "direct"] {
        let line = js
            .lines()
            .find(|l| l.starts_with(&format!("const $Main$d{name} =")))
            .unwrap_or_else(|| panic!("no definition of {name}"));
        assert!(
            !line.contains("decEqFrom")
                && !line.contains("List$ddecEq")
                && !line.contains("toList")
                && !line.contains("charsOfText"),
            "{name} compares characters: {line}"
        );
    }
    let script = r#"
import * as m from "./scrutinee.mjs";
import assert from "node:assert/strict";
assert.equal(m.viaHelper("a", []), 0n);
assert.equal(m.direct("a", []), 0n);
console.log("ok");
"#;
    run_script_on("scrutinee", &[("scrutinee.mjs", js)], script);
}

/// SW-345: a `let`-bound value used more than once is computed once. The
/// decision procedure of `decode e == m` was built from the *value* of `m`,
/// which wrote out what `work n` unfolds to (`List.map … (rangeFrom n 0)`)
/// at that use, so the work ran again.
#[test]
fn a_let_bound_value_is_not_written_out_at_its_uses() {
    let source = "import Std (List, Option)\n\n\
        def work (n: Nat): List Nat := (List.range 0 n).map (i => i + 1)\n\n\
        def decode (xs: List Nat): List Nat := xs.map (i => i + 0)\n\n\
        def encode (xs: List Nat): Option (List Nat) :=\n  \
        let e := xs.map (i => i + 1)\n  \
        if decode e == xs then Some e else None\n\n\
        export def viaHelper (n: Nat): Option (List Nat) := encode (work n)\n\n\
        export def viaLet (n: Nat): Option (List Nat) :=\n  \
        let m := work n\n  \
        let e := m.map (i => i + 1)\n  \
        if decode e == m then Some e else None\n";
    let mut session = new_session();
    if let Err(errors) = session.load("share.sw", source) {
        panic!("{:?}", errors.iter().map(|d| d.code).collect::<Vec<_>>());
    }
    let js = stitchwort_js::generate(&session.elab.backend(), Limits::default())
        .expect("extraction succeeds")
        .js;
    let line = js
        .lines()
        .find(|l| l.starts_with("const $Main$dviaLet ="))
        .expect("no definition of viaLet");
    assert_eq!(line.matches("$Main$dwork(").count(), 1, "{line}");
    assert!(
        !line.contains("rangeFrom"),
        "`work n` is written out again: {line}"
    );
    let script = r#"
import * as m from "./share.mjs";
import assert from "node:assert/strict";
for (const n of [0n, 1n, 5n]) {
  assert.deepEqual(m.viaLet(n), m.viaHelper(n));
}
assert.deepEqual(m.viaLet(0n), []);
assert.equal(m.viaLet(3n), undefined);
console.log("ok");
"#;
    run_script_on("share", &[("share.mjs", js)], script);
}

/// SW-594: a comparison in a callback (`c.id ∉ ids2`, `c.id == key`),
/// which the elaborator writes as a function applied to the operands, and a
/// `let` a callback uses, are generated with no function applied where it's
/// made: `((v4) => ((v5) => …))(x)(y)` made a closure for each element.
/// `let-callbacks.sw`'s run lines, checked here whatever the tier's sample,
/// check the results against the reference evaluator, an effectful block's
/// order included.
#[test]
fn callbacks_apply_no_function_where_it_is_made() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/extract/let-callbacks.sw");
    let (name, text, mut session) = check_example(&path);
    let cases: Vec<Case> = text
        .lines()
        .filter_map(|l| l.strip_prefix(RUN))
        .map(|line| {
            let (call, expected) = run_line(&mut session, line.trim());
            Case {
                description: line.trim().to_string(),
                call,
                expected,
            }
        })
        .collect();
    assert!(!cases.is_empty(), "{name} has no `{RUN}` lines");
    let g = &session.elab.backend();
    check_in_node(&name, g, &cases);
    let js = stitchwort_js::generate(g, Limits::default())
        .expect("extraction succeeds")
        .js;
    let line = |name: &str| {
        js.lines()
            .find(|l| l.starts_with(&format!("const $Main$d{name} =")))
            .unwrap_or_else(|| panic!("no definition of {name}"))
    };
    for name in [
        "notIn",
        "countEq",
        "shifted",
        "anyAll",
        "weighted",
        "usedTwice",
        "direct",
        "steps",
    ] {
        let line = line(name);
        assert!(
            !line.contains(")("),
            "a function applied where it's made: {line}"
        );
    }
    // The membership test is `List.contains`, and the `let`
    // is a `const`, computed once, before the `filter`.
    assert!(
        line("notIn")
            .starts_with("const $Main$dnotIn = (v0, v1) => { const v2 = $Std$dList$dmap$e(v1, "),
        "{}",
        line("notIn")
    );
    assert!(
        line("notIn")
            .contains("$Std$dList$dcontains($Std$dText$dinstDecEq, v2, $Main$dCard$did(v3))"),
        "{}",
        line("notIn")
    );
    // Used twice inside the callback: a `const` in its body, once per element.
    assert!(
        line("usedTwice").contains("((v2) => { const v3 = $Std$dNat$dmul(v2, v1); return "),
        "{}",
        line("usedTwice")
    );
}

/// Every native integer operation, and the same operations compiled from
/// their definitions (`DATA_INT`), must agree with each other and with
/// `BigInt` arithmetic written out here, on all small pairs, values around
/// the 64- and 128-bit boundaries, and seeded pseudo-random big values. Each
/// division convention must satisfy `a == d*q + r` and its range law, and
/// give `a / 0 = 0` and `a % 0 = a` (`Int.modNat a 0` is `a.toNat`), as
/// `Nat` division does.
#[test]
fn int_natives_agree_with_the_definitions() {
    let examples = examples();
    let session = example(&examples, "integers.sw");
    assert_natives_on(session);
    let g = &session.elab.backend();
    let module = |options| {
        stitchwort_js::generate_with(g, Limits::default(), options)
            .expect("extraction succeeds")
            .js
    };
    let script = r#"
import * as native from "./native.mjs";
import * as data from "./data.mjs";
import assert from "node:assert/strict";

let checked = 0;
const same = (actual, expected, what) => {
  checked += 1;
  assert.deepEqual(actual, expected, what);
};
const abs = (x) => (x < 0n ? -x : x);
const sgn = (x) => (x > 0n ? 1n : x < 0n ? -1n : 0n);

// Seeded generator (xorshift), so failures reproduce.
let state = 0x2545f4914f6cdd1dn;
const next = () => {
  state ^= (state << 13n) & 0xffffffffffffffffn;
  state ^= state >> 7n;
  state ^= (state << 17n) & 0xffffffffffffffffn;
  return state;
};
const randomBig = () => {
  const bits = Number(next() % 200n) + 1;
  let v = 0n;
  for (let i = 0; i < bits; i += 32) v = (v << 32n) | (next() & 0xffffffffn);
  v &= (1n << BigInt(bits)) - 1n;
  return next() % 2n === 0n ? v : -v;
};

const small = [];
for (let i = -12n; i <= 12n; i++) small.push(i);
const big = [];
for (const k of [64n, 128n]) {
  for (const d of [-1n, 0n, 1n]) {
    big.push((1n << k) + d, -((1n << k) + d));
  }
}
for (let i = 0; i < 20; i++) big.push(randomBig());
const all = [...small, ...big];
// Small by small, then big by small and big, and small by big.
const pairs = [
  ...small.flatMap((a) => small.map((b) => [a, b])),
  ...big.flatMap((a) => all.map((b) => [a, b])),
  ...small.flatMap((a) => big.map((b) => [a, b])),
];

// Independent definitions, from the laws rather than from `/` and `%`.
const euclid = (a, d) => {
  const r = ((a % abs(d)) + abs(d)) % abs(d);
  return [(a - r) / d, r];
};
const floored = (a, d) => {
  const r = ((a % d) + d) % d;
  return [(a - r) / d, r];
};
const truncated = (a, d) => [a / d, a % d];

for (const m of [native, data]) {
  for (const a of all) {
    for (const name of ["eucDiv", "tdiv", "fdiv"]) same(m[name](a, 0n), 0n, `${name} ${a} 0`);
    for (const name of ["eucMod", "tmod", "fmod"]) same(m[name](a, 0n), a, `${name} ${a} 0`);
    same(m.modNat(a, 0n), a < 0n ? 0n : a, `modNat ${a} 0`);
  }
  for (let n = 0n; n <= 12n; n++) {
    for (let d = 0n; d <= 5n; d++) {
      same(m.natDivMod(n, d), d === 0n ? [0n, n] : [n / d, n % d], `natDivMod ${n} ${d}`);
    }
  }
}

for (const [a, b] of pairs) {
  const tag = (op) => `${op} ${a} ${b}`;
  for (const f of ["add", "sub", "mul", "decEq", "leq", "less", "compare"]) {
    same(data[f](a, b), native[f](a, b), tag(f) + " (data)");
  }
  same(native.add(a, b), a + b, tag("add"));
  same(native.sub(a, b), a - b, tag("sub"));
  same(native.mul(a, b), a * b, tag("mul"));
  same(native.decEq(a, b), a === b, tag("decEq"));
  same(native.leq(a, b), a <= b, tag("leq"));
  same(native.less(a, b), a < b, tag("less"));
  same(native.compare(a, b), { $tag: a < b ? "Less" : a === b ? "Equal" : "Greater" }, tag("compare"));
  if (b === 0n) continue;
  const d = b;
  for (const [div, mod, convention, range] of [
    ["eucDiv", "eucMod", euclid, (r) => r >= 0n && r < abs(d)],
    ["tdiv", "tmod", truncated, (r) => abs(r) < abs(d) && (r === 0n || sgn(r) === sgn(a))],
    ["fdiv", "fmod", floored, (r) => abs(r) < abs(d) && (r === 0n || sgn(r) === sgn(d))],
  ]) {
    const [q, r] = convention(a, d);
    same(native[div](a, d), q, tag(div));
    same(native[mod](a, d), r, tag(mod));
    same(data[div](a, d), q, tag(div) + " (data)");
    same(data[mod](a, d), r, tag(mod) + " (data)");
    same(a, d * q + r, `${a} = ${d}*${q} + ${r}`);
    same(range(r), true, `${mod} ${a} ${d} = ${r} is in range`);
  }
  if (d > 0n) {
    const [, r] = euclid(a, d);
    same(native.modNat(a, d), r, tag("modNat"));
    same(data.modNat(a, d), r, tag("modNat") + " (data)");
  }
}

for (const a of all) {
  const tag = (op) => `${op} ${a}`;
  for (const [f, expected] of [
    ["neg", -a],
    ["natAbs", abs(a)],
    ["abs", abs(a)],
    ["toNat", a < 0n ? 0n : a],
    ["toNatChecked", a < 0n ? undefined : a],
    ["sign", sgn(a)],
    ["toText", a.toString()],
  ]) {
    same(native[f](a), expected, tag(f));
    same(data[f](a), expected, tag(f) + " (data)");
  }
  if (a >= 0n) {
    same(native.ofNat(a), a, tag("ofNat"));
    same(data.ofNat(a), a, tag("ofNat") + " (data)");
  }
  // The round trip.
  same(native.parse(native.toText(a)), a, tag("parse . toText"));
  same(data.parse(data.toText(a)), a, tag("parse . toText") + " (data)");
}

// The grammar: an optional `-`, then one or more ASCII digits, nothing else.
const cases = ["", "-", "0", "-0", "007", "-007", "+5", " 5", "5 ", "--5", "0x10", "1e3", "12abc",
  "-12", "18446744073709551616", "-18446744073709551617", "٥", "5\n", "-+5", "1_000"];
for (const t of cases) {
  const expected = /^-?[0-9]+$/.test(t) ? BigInt(t) : undefined;
  same(native.parse(t), expected, `parse ${JSON.stringify(t)}`);
  same(data.parse(t), expected, `parse ${JSON.stringify(t)} (data)`);
}
same(native.parse("-0"), 0n, "-0 is 0");

assert.ok(checked > 20000, `only ${checked} checks ran`);
console.log("ok");
"#;
    run_script_on(
        "int-natives",
        &[
            ("native.mjs", module(Options::default())),
            ("data.mjs", module(DATA_INT)),
        ],
        script,
    );
}

/// An `Int` decodes only from a `bigint` of either sign, and a `Nat`
/// position still refuses a negative one, wherever each appears.
#[test]
fn int_crosses_the_boundary_strictly() {
    let examples = examples();
    let session = example(&examples, "integers.sw");
    let dts = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds")
        .dts;
    assert!(dts.contains("export declare function add(a: bigint, b: bigint): bigint;"));
    assert!(dts.contains("export declare function optionInt(arg0: bigint | undefined): bigint;"));
    assert!(
        dts.contains("export type Entry = { readonly count: bigint; readonly delta: bigint };")
    );
    assert!(!dts.contains("OfNat") && !dts.contains("NegSucc"), "{dts}");
    let script = r#"
import * as m from "./integers.mjs";
import assert from "node:assert/strict";

const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message));

// Either sign round-trips.
for (const x of [0n, 1n, -1n, 5n, -5n, 2n ** 200n, -(2n ** 200n) - 1n]) {
  assert.equal(m.add(x, 0n), x);
  assert.equal(m.neg(m.neg(x)), x);
  assert.deepEqual(m.optionInt(x), x * 2n);
  assert.deepEqual(m.negateAll([x]), [-x]);
}
assert.equal(m.add(-3n, 10n), 7n);
assert.deepEqual(m.negatives([0n, 4n]), [-1n, -5n]);
assert.deepEqual(m.ofNats([1n, 2n]), [1n, 2n]);

// Anything but a bigint is refused, a number and a numeric string included.
for (const bad of [5, "5", 5.0, null, undefined, {}, [], true, Object(5n)]) {
  refused(() => m.neg(bad), /^x: expected a bigint$/);
}
refused(() => m.add(1n, "1"), /^b: expected a bigint$/);

// Nat and Int share a representation but not a validator.
assert.deepEqual(m.apply({ count: 3n, delta: -1n }), { count: 3n, delta: 2n });
assert.deepEqual(m.apply({ count: 0n, delta: -(2n ** 100n) }), { count: 0n, delta: -(2n ** 100n) });
refused(() => m.apply({ count: -1n, delta: 1n }), /^e\.count: expected a non-negative bigint$/);
refused(() => m.apply({ count: 1n, delta: 1 }), /^e\.delta: expected a bigint$/);
refused(() => m.ofNat(-1n), /^n: expected a non-negative bigint$/);
refused(() => m.ofNats([1n, -1n]), /^ns\[1\]: expected a non-negative bigint$/);

// Inside Option and List (Option Int), in both directions.
assert.equal(m.optionInt(undefined), 0n);
assert.deepEqual(m.toNatChecked(-1n), undefined);
assert.deepEqual(m.parse("-5"), -5n);
refused(() => m.optionInt(4), /^arg0: expected a bigint$/);
refused(() => m.optionInt("4"), /^arg0: expected a bigint$/);
assert.deepEqual(
  m.negateAll([undefined, 3n, -3n]),
  [undefined, -3n, 3n],
);
refused(() => m.negateAll([undefined, 1.5]), /^xs\[1\]: expected a bigint$/);
refused(() => m.negateAll([null]), /^xs\[0\]: expected a value or undefined, not null$/);
assert.deepEqual(m.firstNeg([3n, -4n, -5n]), -4n);
console.log("ok");
"#;
    run_script("int-boundary", &[("integers.mjs", session)], script);
}

/// `SafeNat` and `SafeInt` cross as `number`s (SW-337): whole numbers within
/// 2^53 - 1, in both directions, in the declarations too. Decoding refuses a
/// `bigint`, a string, a fraction, `NaN`, an infinity and anything out of
/// range (even a whole number: beyond 2^53 - 1 it may be rounded already),
/// and accepts `-0` as 0. Encoding is exact.
#[test]
fn safe_numbers_cross_the_boundary_as_numbers() {
    let examples = examples();
    let session = example(&examples, "safe-numbers.sw");
    let dts = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds")
        .dts;
    for declaration in [
        "export declare function addSafe(a: number, b: number): number | undefined;",
        "export declare function negateSafe(a: number): number | undefined;",
        "export declare function toSafe(n: bigint): number | undefined;",
        "export type Counter = { readonly count: number; readonly delta: number };",
        "export declare function sumAll(xs: readonly number[]): number | undefined;",
        "export declare function sameCounter(a: Counter, b: Counter): boolean;",
    ] {
        assert!(dts.contains(declaration), "{declaration}\n{dts}");
    }
    let script = r#"
import * as m from "./safe-numbers.mjs";
import assert from "node:assert/strict";

const MAX = 9007199254740991;
const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message));
const some = (value) => value;

// Numbers in, numbers out, exactly.
assert.deepEqual(m.addSafe(2, 3), some(5));
assert.deepEqual(m.addSafe(MAX, 0), some(MAX));
assert.deepEqual(m.addSafe(0, MAX), some(MAX));
assert.deepEqual(m.addSafe(MAX - 1, 1), some(MAX));
assert.deepEqual(m.addSafe(MAX, 1), undefined);
assert.deepEqual(m.addSafe(MAX, MAX), undefined);
assert.deepEqual(m.negateSafe(-5), some(5));
assert.deepEqual(m.negateSafe(-MAX), some(MAX));
assert.deepEqual(m.negateSafe(MAX), some(-MAX));
for (const x of [0, 1, 255, 65536, 2 ** 31, 2 ** 32 + 1, 2 ** 52 + 1, MAX]) {
  assert.deepEqual(m.sumAll([x]), some(x));
  assert.equal(typeof m.sumAll([x]), "number");
  assert.deepEqual(m.negateSafe(-x), some(x));
}
assert.deepEqual(m.sumAll([]), some(0));
assert.deepEqual(m.sumAll([1, 2, 3]), some(6));
assert.deepEqual(m.lengths(["ab", "", "cde"]), [some(2), some(0), some(3)]);

// A result is never -0, whichever way it's produced.
assert.ok(Object.is(m.negateSafe(0), 0));
assert.ok(Object.is(m.addSafe(0, 0), 0));

// `bigint` in, `number` out, and the other way: the bounds decide.
assert.deepEqual(m.toSafe(5n), some(5));
assert.deepEqual(m.toSafe(2n ** 53n - 1n), some(MAX));
assert.deepEqual(m.toSafe(2n ** 53n), undefined);
assert.deepEqual(m.toSafe(2n ** 100n), undefined);
assert.deepEqual(m.toSafeInt(-(2n ** 53n) + 1n), some(-MAX));
assert.deepEqual(m.toSafeInt(-(2n ** 53n)), undefined);
assert.deepEqual(m.toSafeInt(2n ** 53n), undefined);
assert.deepEqual(m.toSafeInt(-7n), some(-7));

// A `-0` is the whole number 0.
assert.deepEqual(m.addSafe(-0, -0), some(0));
assert.deepEqual(m.negateSafe(-0), some(0));

// Anything but a `number` is refused, a `bigint` and a numeric string too.
for (const bad of [5n, "5", null, undefined, {}, [], true, Object(5), { valueOf: () => 5 }]) {
  refused(() => m.addSafe(bad, 1), /^a: expected a number$/);
  refused(() => m.negateSafe(bad), /^a: expected a number$/);
}
refused(() => m.addSafe(1, 2n), /^b: expected a number$/);

// A number that isn't a whole number is refused.
for (const bad of [1.5, -1.5, 0.1, 2 ** 51 + 0.5, NaN, Infinity, -Infinity, Number.MIN_VALUE]) {
  refused(() => m.addSafe(bad, 1), /^a: expected a whole number$/);
  refused(() => m.negateSafe(bad), /^a: expected a whole number$/);
}

// Out of range, at the very edge and far beyond. 2^53 is a whole number a
// `number` holds, and so is 2^53 + 2, but not 2^53 + 1.
const natRange = /^a: expected a whole number from 0 to 9007199254740991$/;
const intRange = /^a: expected a whole number from -9007199254740991 to 9007199254740991$/;
for (const bad of [MAX + 1, MAX + 2, 2 ** 64, 1e21, Number.MAX_VALUE, -1, -MAX, -Number.MAX_VALUE]) {
  refused(() => m.addSafe(bad, 1), natRange);
}
for (const bad of [MAX + 1, MAX + 2, -MAX - 1, -MAX - 2, 2 ** 64, -(2 ** 64), 1e21, -1e21, Number.MAX_VALUE]) {
  refused(() => m.negateSafe(bad), intRange);
}

// Inside lists and records, with the path to the problem.
refused(() => m.sumAll([1, 2.5]), /^xs\[1\]: expected a whole number$/);
refused(() => m.sumAll([1, 2n]), /^xs\[1\]: expected a number$/);
refused(() => m.sumAll([1, -1]), /^xs\[1\]: expected a whole number from 0 to 9007199254740991$/);
assert.deepEqual(m.bump({ count: 41, delta: 1 }), some(42));
assert.deepEqual(m.bump({ count: 41, delta: -1 }), some(41));
refused(() => m.bump({ count: 1, delta: 1.5 }), /^c\.delta: expected a whole number$/);
refused(() => m.bump({ count: 1n, delta: 1 }), /^c\.count: expected a number$/);
refused(() => m.bump({ count: -1, delta: 1 }), /^c\.count: expected a whole number from 0 to 9007199254740991$/);
refused(() => m.bump({ count: 1, delta: 2 ** 53 }), /^c\.delta: expected a whole number from -/);
refused(() => m.bump({ count: 1 }), /^c\.delta: missing$/);

// A record with `SafeNat` and `SafeInt` fields has `==` (SW-344): by value.
assert.equal(m.sameCounter({ count: 1, delta: -1 }, { count: 1, delta: -1 }), true);
assert.equal(m.sameCounter({ count: 1, delta: -1 }, { count: 2, delta: -1 }), false);
assert.equal(m.sameCounter({ count: 1, delta: -1 }, { count: 1, delta: 1 }), false);
refused(() => m.sameCounter({ count: 1, delta: 1.5 }, { count: 1, delta: 1 }), /^a\.delta: expected a whole number$/);

// `Nat` and `Int` are still `bigint`s.
refused(() => m.toSafe(5), /^n: expected a non-negative bigint$/);
refused(() => m.toSafeInt(5), /^n: expected a bigint$/);
console.log("ok");
"#;
    run_script("safe-numbers", &[("safe-numbers.mjs", session)], script);

    // A program's own `SafeNat` is an ordinary record, not the library's.
    let mut own = new_session();
    own.load(
        "own.sw",
        "type SafeNat = { value: Nat, fits: value <= 9007199254740991 }\n\
         export def same (n: SafeNat): SafeNat := n\n",
    )
    .unwrap_or_else(|_| panic!("a program's own `SafeNat` checks"));
    let dts = stitchwort_js::generate(&own.elab.backend(), own.elab.options.limits)
        .expect("extraction succeeds")
        .dts;
    assert!(
        dts.contains("export type SafeNat = { readonly value: bigint };"),
        "{dts}"
    );
}

/// `Map Text V` is a dictionary at the boundary: a plain object. Decoding
/// reads own enumerable string keys and builds the map with the library's
/// `Map.fromList`; encoding makes a fresh plain object whose keys are all
/// ordinary data, in key order.
#[test]
fn text_maps_cross_the_boundary_as_objects() {
    let examples = examples();
    let session = example(&examples, "dictionary.sw");
    let dts = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds")
        .dts;
    for declaration in [
        "export type Roster = { readonly title: string; readonly people: { [k: string]: Person } };",
        "export declare function total(scores: { readonly [k: string]: bigint }): bigint;",
        "export declare function bump(scores: { readonly [k: string]: bigint }, who: string): { [k: string]: bigint };",
        "export declare function ages(people: { readonly [k: string]: Person }): { [k: string]: bigint };",
        "export declare function nested(groups: { readonly [k: string]: { readonly [k: string]: bigint } }): { [k: string]: bigint };",
        "export declare function sparse(m: { readonly [k: string]: bigint | undefined }): { [k: string]: bigint | undefined };",
        "export declare function lists(m: { readonly [k: string]: readonly bigint[] }): { [k: string]: bigint[] };",
        "export declare function noScores(): { [k: string]: bigint };",
    ] {
        assert!(dts.contains(declaration), "{declaration}\n{dts}");
    }

    // An application's own types for dictionaries (a flavoured or a branded
    // string as the key, a `Record`, an index signature, a record type) are
    // accepted as arguments, and results go back into them. (An interface
    // has no implicit index signature, so TypeScript refuses it for any
    // dictionary parameter.)
    let consumer = r#"
import * as m from "./module";
type Flavor<T, F extends string> = T & { readonly _flavor?: F };
type Brand<T, B extends string> = T & { readonly __brand: B };
type SpeakerId = Flavor<string, "SpeakerId">;
type BrandedId = Brand<string, "BrandedId">;
declare const flavoured: Record<SpeakerId, bigint>;
declare const branded: Record<BrandedId, bigint>;
declare const plain: Record<string, bigint>;
declare const indexed: { [k: string]: bigint };
declare const readonlyRecord: Readonly<Record<string, bigint>>;
declare const written: { a: bigint; b: bigint };
declare const people: Record<SpeakerId, { name: string; age: bigint }>;
m.total(flavoured);
m.total(branded);
m.total(plain);
m.total(indexed);
m.total(readonlyRecord);
m.total(written);
m.ages(people);
m.nested({ x: flavoured, y: plain });
const a: Record<SpeakerId, bigint> = m.noScores();
const b: Record<BrandedId, bigint> = m.bump(flavoured, "k");
const c: Record<string, bigint> = m.ages(people);
m.total(a);
m.total(b);
m.total(c);
// A declaration's dictionary is mutable, like its lists: an app's own record
// holding a `Record<Id, V>` is assignable both ways.
type AppRoster = { title: string; people: Record<SpeakerId, { name: string; age: bigint }> };
declare const roster: m.Roster;
declare const appRoster: AppRoster;
export const r1: AppRoster = roster;
export const r2: m.Roster = appRoster;
"#;
    let dir = TempFolder::new("stitchwort-dictionary-ts");
    std::fs::write(dir.join("module.d.ts"), &dts).expect("write declarations");
    std::fs::write(dir.join("consumer.ts"), consumer).expect("write TypeScript");
    let result = Command::new("tsc")
        .args([
            "--noEmit",
            "--strict",
            "--exactOptionalPropertyTypes",
            "consumer.ts",
        ])
        .current_dir(&dir)
        .output()
        .expect("run `tsc`");
    assert!(
        result.status.success(),
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );

    let script = r#"
import * as m from "./dictionary.mjs";
import assert from "node:assert/strict";
import vm from "node:vm";

const refused = (f, pattern) =>
  assert.throws(f, (e) => e instanceof m.StitchwortInputError && pattern.test(e.message), String(pattern));
// What a dictionary result is: a plain object, with the entries as own
// enumerable data properties.
const plain = (o) => {
  assert.equal(Object.getPrototypeOf(o), Object.prototype);
  for (const key of Reflect.ownKeys(o)) {
    const d = Object.getOwnPropertyDescriptor(o, key);
    assert.ok(d.enumerable && d.writable && d.configurable && "value" in d, String(key));
  }
};
const entries = (o) => Object.entries(o);

// A round trip, and values computed from them.
assert.equal(m.total({ a: 1n, b: 2n, c: 39n }), 42n);
assert.equal(m.total({}), 0n);
assert.deepEqual(m.bump({ a: 1n }, "a"), { a: 2n });
assert.deepEqual(m.bump({ a: 1n }, "b"), { a: 1n, b: 1n });
plain(m.bump({ a: 1n }, "b"));
assert.deepEqual(m.noScores(), {});
plain(m.noScores());
assert.deepEqual(m.lookup({ a: 1n }, "a"), 1n);
assert.equal(m.lookup({ a: 1n }, "z"), undefined);
assert.deepEqual(m.ages({ ada: { name: "Ada", age: 36n }, alan: { name: "Alan", age: 41n } }), { ada: 36n, alan: 41n });
assert.deepEqual(m.nested({ x: { a: 1n, b: 2n }, y: {}, z: { c: 5n } }), { x: 3n, y: 0n, z: 5n });
assert.deepEqual(m.merge({ a: 1n, b: 2n }, { b: 20n, c: 30n }), { a: 1n, b: 2n, c: 30n });
assert.deepEqual(m.grouped(["apple", "avocado", "banana", "", "blueberry"]), {
  a: ["avocado", "apple"], b: ["blueberry", "banana"],
});
assert.deepEqual(m.roster({ title: "T", people: { x: { name: "X", age: 1n } } }), { title: "T", people: { x: { name: "X", age: 1n } } });
plain(m.roster({ title: "T", people: { x: { name: "X", age: 1n } } }).people);
assert.deepEqual(m.lists({ x: [1n, 2n], y: [] }), { x: [1n, 2n], y: [] });

// Entries come out in key order: Text's, which is by code point (JS's own
// sort is by UTF-16 code unit, which puts U+1F600 before U+FFFF). The only
// exception is the engine's: keys that are array indices come first, in
// numeric order.
const unordered = { b: 1n, a: 1n, B: 1n, "é": 1n, "\u{1f600}": 1n, "\uffff": 1n, "": 1n, "\u{10000}": 1n };
assert.deepEqual(m.keysOf(unordered), ["", "B", "a", "b", "é", "\uffff", "\u{10000}", "\u{1f600}"]);
assert.deepEqual(Object.keys(m.bump(unordered, "zz")), ["", "B", "a", "b", "zz", "é", "\uffff", "\u{10000}", "\u{1f600}"]);
assert.deepEqual(Object.keys(m.orders({ "10": 1n, "9": 2n, b: 3n, a: 4n })), ["9", "10", "a", "b"]);

// A key is data. `__proto__`, `constructor` and `toString` are entries like
// any other, on input and on output, and nothing is inherited.
for (const key of ["__proto__", "constructor", "toString", "hasOwnProperty", "valueOf", "", "prototype", "__defineGetter__"]) {
  const out = m.bump({ [key]: 5n }, key);
  assert.deepEqual(Object.keys(out), [key]);
  assert.equal(Object.getOwnPropertyDescriptor(out, key).value, 6n);
  assert.equal(Object.getPrototypeOf(out), Object.prototype);
  plain(out);
  assert.equal(m.lookup({ [key]: 5n }, key), 5n);
  assert.equal(m.total({ [key]: 5n }), 5n);
}
// `JSON.parse` makes an own `__proto__` property, which is accepted: the
// data came from JSON, and nothing here assigns to an object by key.
const parsed = JSON.parse('{"__proto__": "x", "a": "y"}');
assert.deepEqual(m.keysOf(Object.fromEntries(Object.keys(parsed).map((k) => [k, 1n]))), ["__proto__", "a"]);
const fromJson = Object.create(null);
Object.defineProperty(fromJson, "__proto__", { value: 3n, enumerable: true, writable: true, configurable: true });
assert.equal(m.total(fromJson), 3n);
// A lookup of a name an ordinary object inherits is a miss.
assert.equal(m.lookup({ a: 1n }, "toString"), undefined);
assert.equal(m.lookup({ a: 1n }, "__proto__"), undefined);
// Setting `Object.prototype` properties changes nothing.
Object.prototype.polluted = 1n;
Object.defineProperty(Object.prototype, "setter", { set() { throw new Error("setter called"); }, configurable: true });
assert.deepEqual(m.bump({ a: 1n }, "setter"), { a: 1n, setter: 1n });
assert.equal(m.total({ a: 1n }), 1n);
delete Object.prototype.polluted;
delete Object.prototype.setter;
// The output as the world sees it.
const wire = m.bump({}, "__proto__");
assert.equal(JSON.stringify(wire, (k, v) => (typeof v === "bigint" ? Number(v) : v)), '{"__proto__":1}');
assert.deepEqual(Object.keys({ ...wire }), ["__proto__"]);
assert.equal(Object.getPrototypeOf({ ...wire }), Object.prototype);
assert.deepEqual(entries(structuredClone(wire)), [["__proto__", 1n]]);

// Unicode keys cross unchanged, as long as they're well-formed.
const keys = ["é", "e\u0301", "日本語", "\u{1f600}", "a b", "\n", "\0", "\u2028", "x".repeat(10000)];
assert.deepEqual(Object.keys(m.merge(Object.fromEntries(keys.map((k) => [k, 1n])), {})).sort(), [...keys].sort());
refused(() => m.total({ "\ud800": 1n }), /^scores\["\\ud800"\]: the key isn't well-formed text: a lone surrogate \(U\+D800\) at index 0; /);
refused(() => m.total({ "ok": 1n, "a\udc00b": 1n }), /^scores\["a\\udc00b"\]: the key isn't well-formed text: a lone surrogate \(U\+DC00\) at index 1; /);

// Values are checked with the path to them, quoted when the key isn't a name.
refused(() => m.total({ a: 1n, b: 2 }), /^scores\.b: expected a non-negative bigint$/);
refused(() => m.total({ a: -1n }), /^scores\.a: expected a non-negative bigint$/);
refused(() => m.total({ "two words": "x" }), /^scores\["two words"\]: expected a non-negative bigint$/);
refused(() => m.total({ "9": 2 }), /^scores\["9"\]: expected a non-negative bigint$/);
refused(() => m.total({ ["k".repeat(100)]: 2 }), /^scores\["k{40}…"\]: expected a non-negative bigint$/);
refused(() => m.ages({ ada: { name: "Ada", age: "x" } }), /^people\.ada\.age: expected a non-negative bigint$/);
refused(() => m.ages({ ada: { name: "Ada" } }), /^people\.ada\.age: missing$/);
refused(() => m.nested({ x: { a: 1n }, y: { b: "s" } }), /^groups\.y\.b: expected a non-negative bigint$/);
refused(() => m.nested({ x: 1n }), /^groups\.x: expected an object$/);
refused(() => m.lists({ x: [1n, "s"] }), /^m\.x\[1\]: expected a non-negative bigint$/);
refused(() => m.roster({ title: "T", people: { x: { name: 1, age: 1n } } }), /^r\.people\.x\.name: expected a string$/);
refused(() => m.roster({ title: "T", people: [] }), /^r\.people: expected an object, not an array$/);
// An optional value: `undefined` is `None`, and a missing key is no entry.
assert.deepEqual(m.sparse({ a: undefined, b: 3n }), { a: undefined, b: 3n });
refused(() => m.sparse({ a: null }), /^m\.a: expected a value or undefined, not null$/);

// What isn't a plain object is refused: not an array, `null`, a primitive, a
// `Map`, a class instance, a `Date`, an object with a prototype.
refused(() => m.total([]), /^scores: expected an object, not an array$/);
refused(() => m.total([1n]), /^scores: expected an object, not an array$/);
for (const bad of [null, undefined, 1n, 1, "a", true, Symbol("s"), () => 1n]) {
  refused(() => m.total(bad), /^scores: expected an object$/);
}
class Scores { constructor() { this.a = 1n; } }
for (const bad of [new Map([["a", 1n]]), new Scores(), new Date(), /x/, new Set(), Object.create({ a: 1n }), Object.create(Object.create(null)), new Number(1), Buffer.from("a"), new (class extends Object {})()]) {
  refused(() => m.total(bad), /^scores: expected a plain object, not a Map, a class instance or another kind of object$/);
}
// A plain object from another realm is plain, and so is one with no prototype.
assert.equal(m.total(vm.runInNewContext("({ a: 1n, b: 2n })")), 3n);
assert.equal(m.total(vm.runInNewContext("Object.assign(Object.create(null), { a: 1n })")), 1n);
refused(() => m.total(vm.runInNewContext("[]")), /^scores: expected an object, not an array$/);
refused(() => m.total(vm.runInNewContext("new Map()")), /^scores: expected a plain object/);
assert.equal(m.total(Object.create(null, { a: { value: 4n, enumerable: true } })), 4n);

// Only own enumerable string keys are entries.
const hidden = { a: 1n };
Object.defineProperty(hidden, "hidden", { value: "not a bigint", enumerable: false });
hidden[Symbol("s")] = "not a bigint";
assert.equal(m.total(hidden), 1n);
assert.deepEqual(m.bump(hidden, "z"), { a: 1n, z: 1n });
// An accessor is read once, and a throwing one is refused with the cause.
let reads = 0;
const getter = { get a() { reads++; return 1n; } };
assert.equal(m.total(getter), 1n);
assert.equal(reads, 1);
const boom = new Error("boom");
const thrower = { get a() { throw boom; } };
assert.throws(() => m.total(thrower), (e) => e instanceof m.StitchwortInputError && /^scores\.a: reading it threw Error: boom$/.test(e.message) && e.cause === boom);
const proxy = new Proxy({}, { getPrototypeOf() { throw boom; } });
assert.throws(() => m.total(proxy), (e) => e instanceof m.StitchwortInputError && /^scores: reading it threw Error: boom$/.test(e.message) && e.cause === boom);
const keysProxy = new Proxy({ a: 1n }, { ownKeys() { throw boom; } });
assert.throws(() => m.total(keysProxy), (e) => e instanceof m.StitchwortInputError && e.cause === boom);
assert.equal(m.total(new Proxy({ a: 1n, b: 1n }, {})), 2n);
// Frozen and sealed objects are fine, and the input is never changed.
const frozen = Object.freeze({ a: 1n, b: 2n });
assert.equal(m.total(frozen), 3n);
assert.deepEqual(m.bump(frozen, "a"), { a: 2n, b: 2n });
assert.deepEqual(frozen, { a: 1n, b: 2n });

// An object reached twice is decoded once (it's shared, not copied).
let sharedReads = 0;
const shared = { get a() { sharedReads++; return 1n; } };
assert.deepEqual(m.nested({ x: shared, y: shared, z: shared }), { x: 1n, y: 1n, z: 1n });
assert.equal(sharedReads, 1);

// Long: ten thousand keys, and a hundred thousand, decode and encode without
// recursion on the JS stack, in key order.
for (const n of [10_000, 100_000]) {
  const big = {};
  for (let i = 0; i < n; i++) big["k" + String(i).padStart(6, "0")] = BigInt(i);
  assert.equal(m.total(big), BigInt(n) * BigInt(n - 1) / 2n);
  const back = m.merge(big, {});
  assert.equal(Object.keys(back).length, n);
  assert.deepEqual(Object.keys(back), Object.keys(big));
  assert.equal(back.k000007, 7n);
  assert.equal(m.lookup(big, "k" + String(n - 1).padStart(6, "0")), BigInt(n - 1));
  assert.equal(m.keysOf(big).length, n);
}
// Numeric-looking keys, ten thousand of them, come out in numeric order.
const numbers = {};
for (let i = 0; i < 10_000; i++) numbers[String(i)] = 1n;
assert.deepEqual(Object.keys(m.orders(numbers)), Object.keys(numbers));
console.log("ok");
"#;
    run_script("dictionary", &[("dictionary.mjs", session)], script);
}

/// Only a map from `Text`, in `Text`'s own order, crosses: others are refused
/// at extraction, saying so.
#[test]
fn only_text_keyed_maps_cross_as_objects() {
    let refuse = |name: &str, source: &str| -> String {
        let mut session = new_session();
        if let Err(diagnostics) = session.load(name, source) {
            let rendered: String = diagnostics
                .iter()
                .map(|d| render(&session.sources, d, false))
                .collect();
            return rendered;
        }
        let diagnostic =
            stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
                .err()
                .unwrap_or_else(|| panic!("{name}: extraction should be refused"));
        render(&session.sources, &diagnostic, false)
    };
    let nat = refuse(
        "nat-keys.sw",
        "import Std (Map, Nat)\nexport def f (m: Map Nat Nat): Map Nat Nat := m\n",
    );
    assert!(nat.contains("E-EXPORT"), "{nat}");
    assert!(
        nat.contains(
            "can't cross the JS boundary: only maps from `Text`, or from a `js.unboxed` record \
             over `Text`, cross, as plain objects"
        ),
        "{nat}"
    );
    let result = refuse(
        "nat-result.sw",
        "import Std (Map, Nat, Text)\nexport def f (m: Map Text Nat): Map Nat Text := Map.empty\n",
    );
    assert!(
        result.contains("only maps from `Text`, or from"),
        "{result}"
    );
    let reversed = refuse(
        "reversed.sw",
        "import Std (Map, Nat, Ord, Text)\n\
         def reversed: Ord Text :=\n  \
           Ord.fromCompare (x y => Text.compare y x)\n    \
             (x y h => Std.Eq.flipped (Text.compareEqual y x h))\n    \
             (x y => Text.compareFlip y x)\n    \
             (x y z h1 h2 => Text.compareTrans z y x h2 h1)\n\
         export def f (m: Map Text Nat [ord := reversed]): Nat := Map.size m\n",
    );
    assert!(reversed.contains("E-EXPORT"), "{reversed}");
    assert!(
        reversed.contains("only in `Text`'s own order"),
        "{reversed}"
    );
    let tuple = refuse(
        "tuple-keys.sw",
        "import Std (Map, Nat, Text)\nexport def f (m: Map (Text, Text) Nat): Nat := Map.size m\n",
    );
    assert!(tuple.contains("only maps from `Text`, or from"), "{tuple}");
}

/// The prelude with `from` replaced by `to`, which must occur.
fn changed_prelude(from: &str, to: &str) -> String {
    assert!(
        stitchwort_elab::prelude().contains(from),
        "the prelude doesn't contain `{from}`"
    );
    stitchwort_elab::prelude().replacen(from, to, 1)
}

/// A type with a built-in boundary form (`Bool` is `boolean`, `Option T` is
/// `T | undefined`) takes no attributes, on itself, its constructors or
/// their fields: the built-in codec would ignore them
/// (docs/proposals/attributes.md §4.2, D613).
#[test]
fn built_in_boundary_types_take_no_attributes() {
    for (from, to) in [
        ("type Bool: Type =", "@[js.tag \"kind\"]\ntype Bool: Type ="),
        ("type Bool: Type =", "@[js.enum]\ntype Bool: Type ="),
        ("| True\n", "| @[js.name \"yes\"] True\n"),
        (
            "| Some (value: a)\n",
            "| Some (@[js.name \"it\"] value: a)\n",
        ),
    ] {
        let prelude = changed_prelude(from, to);
        let Err(report) = Session::try_with_prelude(&prelude) else {
            panic!("a prelude with `{to}` checks");
        };
        assert!(
            report.contains("E-ATTRIBUTE") && report.contains("form of its own"),
            "{report}"
        );
    }
}

fn load_example(session: &mut Session, name: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/extract")
        .join(name);
    let text = std::fs::read_to_string(&path).expect("readable example");
    if let Err(diagnostics) = session.load(name, &text) {
        let rendered: String = diagnostics
            .iter()
            .map(|d| render(&session.sources, d, false))
            .collect();
        panic!("{name} doesn't check:\n{rendered}");
    }
}

/// A changed `Int.add` (same meaning and reduction, different definition, so the prelude laws still check) turns off that
/// native only: it is compiled as written, and everything else, including
/// the representation and the other natives, is as before.
#[test]
fn a_changed_int_operation_loses_only_its_native() {
    let prelude = changed_prelude(
        "| NegSucc m, NegSucc n => NegSucc (Succ (m + n))",
        "| NegSucc m, NegSucc n => NegSucc (Succ (0 + (m + n)))",
    );
    let mut session = Session::with_prelude(&prelude);
    load_example(&mut session, "integers.sw");
    let g = &session.elab.backend();
    let binding = stitchwort_js::bind_int(g).expect("hashes");
    assert!(
        binding.data.is_some() && binding.bound,
        "the data type is still bound"
    );
    let unbound: Vec<&str> = binding
        .natives
        .iter()
        .filter(|b| !b.bound)
        .map(|b| b.name)
        .collect();
    // `Int.sub` is defined with `Int.add`, so its content hash changes too: a
    // native is bound to the definition and everything it depends on.
    assert_eq!(
        unbound,
        ["Int.add", "Int.sub"],
        "only Int.add and its dependent Int.sub lose their natives"
    );

    let js = stitchwort_js::generate(g, session.elab.options.limits)
        .expect("extraction succeeds")
        .js;
    assert!(
        !js.contains("const $Std$dInt$dadd = (a, b) => a + b;"),
        "Int.add is still native"
    );
    assert!(js.contains("const $Std$dInt$dadd = "), "Int.add is defined");
    assert!(!js.contains("const $Std$dInt$dsub = (a, b) => a - b;"));
    assert!(js.contains("const $Std$dInt$dmul = (a, b) => a * b;"));
    assert!(js.contains("const INT = leaf("), "the representation is on");

    let script = r#"
import * as m from "./integers.mjs";
import assert from "node:assert/strict";
for (const [a, b] of [[0n, 0n], [3n, 4n], [-3n, 4n], [3n, -4n], [-3n, -4n], [2n ** 70n, -(2n ** 70n) - 1n], [-(2n ** 64n), -1n]]) {
  assert.equal(m.add(a, b), a + b, `add ${a} ${b}`);
  assert.equal(m.sub(a, b), a - b, `sub ${a} ${b}`);
  assert.equal(m.mul(a, b), a * b);
}
assert.equal(m.dial(-18n), 82n);
console.log("ok");
"#;
    run_script("int-changed-add", &[("integers.mjs", &session)], script);
}

/// A changed `Int` data type (here, one field renamed) turns the whole
/// representation off: `Int` is an ordinary tagged data type, with the
/// ordinary codec and `.d.ts` type and no integer natives, all consistent.
#[test]
fn a_changed_int_type_turns_the_representation_off() {
    let prelude = changed_prelude("| OfNat (n: Nat)", "| OfNat (k: Nat)");
    let mut session = Session::with_prelude(&prelude);
    load_example(&mut session, "integers.sw");
    let g = &session.elab.backend();
    let binding = stitchwort_js::bind_int(g).expect("hashes");
    assert!(!binding.bound, "the data type's hash should differ");
    let output =
        stitchwort_js::generate(g, session.elab.options.limits).expect("extraction succeeds");
    assert!(output.dts.contains("export type Int ="), "{}", output.dts);
    assert!(
        output
            .dts
            .contains("export declare function neg(x: Int): Int;"),
        "{}",
        output.dts
    );
    assert!(
        output
            .dts
            .contains(r#"{ readonly $tag: "OfNat"; readonly k: bigint }"#)
    );
    for native in ["(a) => (b) => a * b", "(a) => -a", "a.toString()"] {
        assert!(
            !output.js.contains(native),
            "native `{native}` in the generated code"
        );
    }
    assert!(
        !output.js.contains("const INT = "),
        "the Int codec is still generated"
    );

    let script = r#"
import * as m from "./integers.mjs";
import assert from "node:assert/strict";

const of = (n) => (n >= 0n ? { $tag: "OfNat", k: n } : { $tag: "NegSucc", n: -n - 1n });
const refused = (f) => assert.throws(f, (e) => e instanceof m.StitchwortInputError);

assert.deepEqual(m.add(of(5n), of(-8n)), of(-3n));
assert.deepEqual(m.add(of(-5n), of(-8n)), of(-13n));
assert.deepEqual(m.neg(of(0n)), of(0n));
assert.deepEqual(m.mul(of(-4n), of(5n)), of(-20n));
assert.deepEqual(m.eucMod(of(-7n), of(2n)), of(1n));
assert.deepEqual(m.eucDiv(of(-7n), of(2n)), of(-4n));
assert.deepEqual(m.dial(of(-18n)), of(82n));
assert.equal(m.classify(of(0n)), "zero");
assert.equal(m.classify(of(-1n)), "minus one");
assert.equal(m.classify(of(2n)), "two");
assert.equal(m.classify(of(77n)), "positive or zero, k = 77");
assert.equal(m.classify(of(-77n)), "negative, k = 76");
assert.equal(m.toText(of(-12n)), "-12");
assert.deepEqual(m.parse("-12"), of(-12n));
assert.deepEqual(m.negatives([0n, 4n]), [of(-1n), of(-5n)]);
assert.deepEqual(m.apply({ count: 3n, delta: of(-10n) }), { count: 3n, delta: of(-7n) });
// The divisor's precondition is still checked.
refused(() => m.divide(of(5n), of(0n)));
// A bare bigint is no longer an Int.
refused(() => m.neg(5n));
refused(() => m.add(of(1n), 2n));
refused(() => m.neg({ $tag: "OfNat", n: 5n }));
console.log("ok");
"#;
    run_script("int-changed-type", &[("integers.mjs", &session)], script);
}

/// A changed `Nat` data type (here, one field renamed) turns the number
/// representation off: `Nat` is an ordinary tagged data type, at the
/// boundary and inside generated code, and its operations are compiled from
/// their definitions rather than the natives that assume bigints.
#[test]
fn a_changed_nat_type_turns_the_representation_off() {
    let prelude = changed_prelude("| Succ (n: Nat)", "| Succ (k: Nat)");
    let mut session = Session::with_prelude_falling_back(&prelude);
    session
        .load(
            "changed-nat.sw",
            "export def twice (n : Nat) : Nat := n + n\n\n\
             export def plusThree (n : Nat) : Nat := n + 3\n",
        )
        .expect("checks");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    assert!(output.dts.contains("export type Nat ="), "{}", output.dts);
    assert!(
        output
            .dts
            .contains(r#"readonly $tag: "Succ"; readonly k: Nat"#),
        "{}",
        output.dts
    );
    assert!(
        output
            .dts
            .contains("export declare function twice(n: Nat): Nat;"),
        "{}",
        output.dts
    );
    let script = r#"
import * as m from "./changed-nat.mjs";
import assert from "node:assert/strict";

const zero = { $tag: "Zero" };
const succ = (n) => ({ $tag: "Succ", k: n });

assert.deepEqual(m.twice(zero), zero);
assert.deepEqual(m.twice(succ(zero)), succ(succ(zero)));
assert.deepEqual(m.plusThree(zero), succ(succ(succ(zero))));
console.log("ok");
"#;
    run_script("changed-nat", &[("changed-nat.mjs", &session)], script);
}

/// A changed `Text` data type (here, its field renamed) turns the string
/// representation off: `Text` is an ordinary tagged data type, at the
/// boundary and inside generated code, and its operations are compiled from
/// their definitions rather than the text natives.
#[test]
fn a_changed_text_type_turns_the_representation_off() {
    let prelude = changed_prelude("| MkText (chars: List Char)", "| MkText (cs: List Char)");
    let mut session = Session::with_prelude(&prelude);
    session
        .load(
            "changed-text.sw",
            "export def echo (t : Text) : Text := t\n\n\
             export def greet (t : Text) : Text := \"hi\" ++ t\n",
        )
        .expect("checks");
    let output = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds");
    assert!(output.dts.contains("export type Text ="), "{}", output.dts);
    assert!(
        output.dts.contains(r#"readonly $tag: "MkText""#),
        "{}",
        output.dts
    );
    assert!(
        output
            .dts
            .contains("export declare function echo(t: Text): Text;"),
        "{}",
        output.dts
    );
    let script = r#"
import * as m from "./changed-text.mjs";
import assert from "node:assert/strict";

const text = (s) => ({ $tag: "MkText", cs: [...s] });

assert.deepEqual(m.echo(text("a😀")), text("a😀"));
assert.deepEqual(m.greet(text("!")), text("hi!"));
console.log("ok");
"#;
    run_script("changed-text", &[("changed-text.mjs", &session)], script);
}

/// docs/proposals/js-source-maps.md: a generated definition maps to the
/// line of its `def`, so a stack trace from the generated module, read under
/// `node --enable-source-maps`, points at the `.sw` source. The module has
/// no map unless one is asked for.
#[test]
fn source_maps_point_generated_definitions_at_their_source() {
    use stitchwort_js::sourcemap::{decode_mappings, to_json};

    let examples = examples();
    let (_, text, session) = examples.get("trees.sw");
    let generate = || {
        stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
            .expect("extraction succeeds")
    };
    let map_of = |output: &stitchwort_js::Output| {
        to_json("trees.mjs", &output.mappings, &session.sources, &|f| {
            (f.name.clone(), false)
        })
    };
    let output = generate();
    assert!(!output.js.contains("sourceMappingURL"));
    let map = map_of(&output);
    assert_eq!(
        map,
        map_of(&generate()),
        "the same source gives the same map"
    );

    // The map says the generated `leaves` is the `def` on its line.
    assert!(map.contains("\"version\":3"), "{map}");
    assert!(map.contains("\"leaves\""), "{map}");
    let sources = map.split("\"sources\":[").nth(1).expect("sources");
    let sources: Vec<&str> = sources.split(']').next().unwrap().split(',').collect();
    let trees = sources
        .iter()
        .position(|s| *s == "\"trees.sw\"")
        .expect("the example is a source") as i64;
    let mappings = map.split("\"mappings\":\"").nth(1).expect("mappings");
    let segments = decode_mappings(mappings.trim_end_matches("\"}"));
    let line_of = |prefix: &str| {
        output
            .js
            .lines()
            .position(|l| l.starts_with(prefix))
            .unwrap_or_else(|| panic!("no line starts with {prefix}")) as u32
    };
    let sw_line = text
        .lines()
        .position(|l| l.starts_with("export def leaves"))
        .unwrap() as i64;
    let at = |line: u32| {
        segments
            .iter()
            .filter(|s| s.0 == line)
            .filter_map(|s| s.2)
            .collect::<Vec<_>>()
    };
    // Where `leaves` is written: after `export def `.
    let here = (trees, sw_line, 11);
    let defined = at(line_of("const $Main$dleaves = "));
    assert!(
        !defined.is_empty() && defined.iter().all(|s| *s == here),
        "{defined:?}"
    );
    // Every line of the definition is mapped, and the export's wrapper maps to
    // the export too.
    let wrapper = line_of("function $$leaves(");
    assert!(at(wrapper).iter().all(|s| *s == here) && !at(wrapper).is_empty());
    // The runtime has no source: nothing before the first definition maps.
    let first = line_of("const $");
    assert!(segments.iter().all(|s| s.0 >= first), "{first}");

    // And Node reads a stack trace through it.
    let dir = TempFolder::new("stitchwort-source-map");
    std::fs::write(
        dir.join("trees.mjs"),
        format!("{}//# sourceMappingURL=trees.mjs.map\n", output.js),
    )
    .expect("write module");
    std::fs::write(dir.join("trees.mjs.map"), &map).expect("write map");
    let script = r#"
import * as trees from "./trees.mjs";
let deep = { $tag: "Leaf" };
for (let i = 0; i < 1000000; i++) deep = { $tag: "Node", left: deep, right: { $tag: "Leaf" } };
try {
  trees.leaves(deep);
} catch (e) {
  console.log(e.cause.stack.split("\n").slice(0, 3).join("\n"));
}
"#;
    std::fs::write(dir.join("test.mjs"), script).expect("write script");
    let result = Command::new("node")
        .args(["--enable-source-maps", "test.mjs"])
        .current_dir(&dir)
        .output()
        .expect("run `node`");
    let stdout = String::from_utf8_lossy(&result.stdout).to_string();
    assert!(
        result.status.success() && stdout.contains("at leaves ("),
        "{stdout}{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(
        stdout.contains(&format!("trees.sw:{}:12)", sw_line + 1)),
        "the stack points at the source line:\n{stdout}"
    );
}

/// The JS of the top-level function `name` in `js`, from after its name to
/// its closing brace.
fn js_function(js: &str, name: &str) -> String {
    let start = js
        .find(&format!("const {name} = "))
        .unwrap_or_else(|| panic!("no {name} in:\n{js}"));
    let end = start + js[start..].find("\n};\n").expect("the end of the function");
    js[start + "const ".len() + name.len()..end].to_string()
}

/// `code` with each variable (`v3`, `s3`, and the `3` of a loop's copy of a
/// parameter, `p1_3$`) renumbered by order of first appearance, so two
/// functions that differ only in their numbering compare equal.
fn renumbered(code: &str) -> String {
    let mut names: Vec<String> = Vec::new();
    let mut out = String::new();
    let mut chars = code.chars().peekable();
    let mut number = |chars: &mut std::iter::Peekable<std::str::Chars>| -> usize {
        let mut digits = String::new();
        while let Some(d) = chars.peek().filter(|d| d.is_ascii_digit()) {
            digits.push(*d);
            chars.next();
        }
        names.iter().position(|n| *n == digits).unwrap_or_else(|| {
            names.push(digits);
            names.len() - 1
        })
    };
    while let Some(c) = chars.next() {
        let starts_name =
            !out.ends_with(|p: char| p.is_ascii_alphanumeric() || p == '$' || p == '_');
        let digit_next = chars.peek().is_some_and(|d| d.is_ascii_digit());
        if starts_name && (c == 'v' || c == 's') && digit_next {
            let position = number(&mut chars);
            let _ = write!(out, "{c}#{position}");
        } else if starts_name && c == 'p' && digit_next {
            // `p1_3$`: the parameter's position stays, the variable's number
            // is renumbered.
            out.push(c);
            while let Some(d) = chars.next_if(|d| d.is_ascii_digit()) {
                out.push(d);
            }
            if chars.next_if_eq(&'_').is_some() {
                let position = number(&mut chars);
                let _ = write!(out, "_#{position}");
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Design E's test case (docs/proposals/effect-polymorphism.md, §6 stages 2
/// and 3): the JS of the effect-polymorphic `List.map` used at the empty row
/// is the loop of a map whose callback type is pure (`pureMap` in the
/// example, `List.map`'s old definition), the same but for the numbers of
/// its variables, and a pure caller passes no row.
#[test]
fn map_at_the_empty_row_is_a_pure_maps_loop() {
    let examples = examples();
    let (_, _, session) = examples.get("effect-rows.sw");
    let js = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds")
        .js;
    let pure_map = renumbered(&js_function(&js, "$Main$dpureMap"));
    let map = renumbered(&js_function(&js, "$Std$dList$dmap$e"));
    assert_eq!(
        pure_map, map,
        "`map` at the empty row isn't a pure map's loop"
    );
    let caller = js
        .lines()
        .find(|l| l.starts_with("const $Main$ddoubled = "))
        .expect("the pure caller");
    assert_eq!(
        caller,
        "const $Main$ddoubled = (v0) => $Std$dList$dmap$e(v0, $Main$ddouble);"
    );
}

/// The other effect-polymorphic list functions, as `List.map` above
/// (docs/proposals/effect-polymorphic-list.md, D1239): each one's empty-row
/// variant is the loop of a pure copy of its definition from before its
/// callback took effects (`pureFilter`, … in the example), but for the
/// numbers of its variables, and a pure caller passes no row. `findMap`'s
/// body became a step function so that an effectful callback stops at the
/// first `Some`; its loop is the same but for two copies of the arguments
/// it no longer makes, so it is checked to be a loop that doesn't call
/// itself or its step.
#[test]
fn list_functions_at_the_empty_row_are_their_pure_loops() {
    let examples = examples();
    let (_, _, session) = examples.get("effect-lists.sw");
    let js = stitchwort_js::generate(&session.elab.backend(), session.elab.options.limits)
        .expect("extraction succeeds")
        .js;
    for (name, pure) in [
        ("filter", "pureFilter"),
        ("foldLeft", "pureFoldLeft"),
        ("any", "pureAny"),
        ("all", "pureAll"),
        ("find", "pureFind"),
        ("filterMap", "pureFilterMap"),
        ("takeWhile", "pureTakeWhile"),
    ] {
        assert_eq!(
            renumbered(&js_function(&js, &format!("$Main$d{pure}"))),
            renumbered(&js_function(&js, &format!("$Std$dList$d{name}$e"))),
            "`List.{name}` at the empty row isn't `{pure}`'s loop"
        );
    }
    let find_map = js_function(&js, "$Std$dList$dfindMap$e");
    assert!(
        find_map.contains("for (;;)")
            && !find_map.contains("findMap$e(")
            && !find_map.contains("findMapStep"),
        "`List.findMap` at the empty row isn't a loop:\n{find_map}"
    );
    let caller = js
        .lines()
        .find(|l| l.starts_with("const $Main$dfiltered = "))
        .expect("the pure caller");
    assert!(
        caller.contains("$Std$dList$dfilter$e(v0, $Main$disBig)"),
        "{caller}"
    );
}

/// `@[tailrec]` promises a loop (docs/proposals/tailrec.md §3): a marked
/// definition the generator can't make a loop of is an internal error naming
/// it, not a frame per call. The elaborator would refuse a marked definition
/// that isn't a tail call, so the flag is set on a definition built in the
/// kernel directly: `f n = n + 1`, which has nothing to loop.
#[test]
fn a_tailrec_definition_that_is_not_a_loop_is_an_internal_error() {
    use std::rc::Rc;
    use stitchwort_core::Icit;
    use stitchwort_core::check::{declare_def, define_def, mark_tailrec};

    let mut session = new_session();
    session
        .load("empty.sw", "")
        .expect("an empty module checks");
    let g = &mut session.elab.kernel;
    let nat = g.find_data("Nat").expect("Nat");
    let add = DefId(
        g.env
            .defs()
            .iter()
            .position(|d| &**d.name() == "Nat.add")
            .expect("Nat.add"),
    );
    let span = g.def(add).span();
    let nat_ty = || Rc::new(Term::Data(nat, Vec::new()));
    let ty = Term::Pi(
        "n".into(),
        Icit::Explicit,
        nat_ty(),
        nat_ty(),
        ProofMark::Unknown,
    );
    let f = declare_def(g, &"f".into(), &"Main.f".into(), &ty, false, true, span).unwrap();
    mark_tailrec(g, f);
    let app = |f: Term, a: Term| Term::App(Rc::new(f), Rc::new(a), Icit::Explicit);
    let one = Term::Nat(Rc::new(BigUint::from(1u32)));
    let body = Term::Lam(
        "n".into(),
        Icit::Explicit,
        Rc::new(app(app(Term::Def(add), Term::Var(0)), one)),
        ProofMark::Unknown,
    );
    define_def(g, f, &body).unwrap();

    let backend = session.elab.backend();
    let limits = session.elab.options.limits;
    let error = stitchwort_js::generate(&backend, limits)
        .err()
        .expect("the generator refuses a marked definition that isn't a loop");
    assert_eq!(error.code, "E-INTERNAL");
    assert!(
        error.message.contains("`Main.f` is marked @[tailrec]"),
        "{}",
        error.message
    );
}
