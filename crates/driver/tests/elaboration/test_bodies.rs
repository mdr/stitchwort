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
