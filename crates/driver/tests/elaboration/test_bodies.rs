//! A call in a `test` runs where it does in a function of type `{Fail} Bool`
//! (`crates/elab/src/test_body.rs`, SW-9309). Whether these calls perform shows
//! only once they are elaborated, so nothing refuses them where a `Bool` is all
//! that is expected. Every place a call can stand in is in
//! `crates/cli/tests/running/calls`.

use stitchwort_driver::driver::{Cache, Outcome, Session};
use stitchwort_driver::render::render;

/// Each test's name says whether it passes; the calls that fail do so whenever
/// they run.
#[test]
fn a_call_in_a_test_runs_as_in_a_function_that_may_fail() {
    let mut session = Session::new();
    if let Err(errors) = session.load("test.sw", include_str!("test_bodies.sw")) {
        let shown: Vec<String> = (errors.iter())
            .map(|d| render(&session.sources, d, false))
            .collect();
        panic!("{}", shown.join("\n"));
    }
    let results = session.run_tests_fast(&Cache::disabled());
    assert!(!results.is_empty());
    let wrong: Vec<_> = (results.iter())
        .filter(|result| (result.outcome == Outcome::Passed) != result.name.starts_with("passes"))
        .map(|result| (&result.name, &result.outcome))
        .collect();
    assert!(wrong.is_empty(), "{wrong:?}");
}

/// The rows of a test's two ways: `Bool`, unless it performs.
#[test]
fn a_test_that_performs_nothing_is_a_bool() {
    let mut session = Session::new();
    let source = "import Std (Fail, Nat, Option, Result)\n\n\
        def whole (by n: Nat): {Fail} Nat := Option.orFail (Some (by * n)) \"none\"\n\n\
        test \"bool: handled\" := Fail.toResult (() => whole 3 4) == Ok 12\n\n\
        test \"bool: left unrun\" :=\n  let _ := (if True then whole else whole) 3 4\n  True\n\n\
        test \"performs: line\" :=\n  (if True then whole else whole) 3 4\n  True\n";
    assert!(session.load("test.sw", source).is_ok());
    let tests = session.elab.tests().iter().filter(|test| !test.library);
    let found: Vec<_> = tests
        .map(|test| {
            (
                test.name.starts_with("performs"),
                session.elab.test_may_fail(test.def),
            )
        })
        .collect();
    assert_eq!(
        found,
        [(false, Ok(false)), (false, Ok(false)), (true, Ok(true))]
    );
}

/// An expression typed in (`eval`, the REPL, the Playground) may perform
/// nothing, and a call in it that a function would run is refused where whether
/// it performs shows only once it is elaborated too (SW-9317).
#[test]
fn an_expression_typed_in_leaves_no_call_unrun() {
    let mut session = Session::new();
    let source = "import Std (Fail, IO, Nat, Text)\n\n\
        def whole (n: Nat): {Fail} Nat := Fail.fail \"no\"\n\n\
        def say (n: Nat): {IO} Nat :=\n  IO.print \"said\"\n  n\n\n\
        def loop (n: Nat): {Partial} Nat := loop (n + 1)\n";
    assert!(session.load("typed.sw", source).is_ok());
    let mut typed = |text: &str, type_only: bool| {
        let expr = session.parse_expression("<input>", text).expect("parses");
        let result = match type_only {
            true => (session.elab.infer_expr_type_only(&expr)).map(|_| String::new()),
            false => session.elab.eval_expr(&expr).map(|(value, _)| value),
        };
        result.map_err(|error| error.code)
    };
    for (function, code) in [
        ("whole", "E-ABILITY"),
        ("say", "E-ABILITY"),
        ("loop", "E-PARTIAL"),
    ] {
        let call = format!("(if True then {function} else {function}) 4");
        for text in [
            format!("(let n := {call}; True)"),
            format!("({call}; True)"),
        ] {
            assert_eq!(typed(&text, false), Err(code), "{text}");
            assert_eq!(typed(&text, true), Err(code), ":t {text}");
        }
        // Nothing runs these in a function either.
        for text in [
            format!("(let _ := {call}; True)"),
            format!("(let later := (() => {function} 4); True)"),
        ] {
            assert_eq!(typed(&text, false), Ok("True".to_string()), "{text}");
        }
    }
    let handled = "(let r := Fail.toResult (() => (if True then whole else whole) 4); r)";
    assert_eq!(typed(handled, false), Ok("Err \"no\"".to_string()));
}
