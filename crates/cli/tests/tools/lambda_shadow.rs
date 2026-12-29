//! `W-LAMBDA-SHADOW` (docs/proposals/lambda-syntax.md §7.2, D97): a lambda
//! with two or more parameters whose first hides a function in scope, unless
//! it can only be the parameter (SW-3536), and the note on errors inside such
//! a lambda.

use stitchwort_cli::driver::Session;
use stitchwort_syntax::{Diagnostic, Severity};

fn load(text: &str) -> (Session, Result<(), Vec<Diagnostic>>) {
    let mut session = Session::new();
    let result = session.load("test.sw", text).map(|_| ());
    (session, result)
}

fn shadow_warnings(session: &Session) -> Vec<&Diagnostic> {
    session
        .warnings
        .iter()
        .filter(|w| w.code == "W-LAMBDA-SHADOW")
        .collect()
}

#[test]
fn a_first_parameter_that_hides_an_imported_function_warns() {
    let (session, result) = load(
        "import Std (List)\nimport List (map)\n\n\
         def f : (Nat -> Nat) -> List Nat -> List Nat := map xs => List.map xs map\n",
    );
    result.unwrap();
    let [w] = &shadow_warnings(&session)[..] else {
        panic!("{:#?}", session.warnings);
    };
    assert_eq!(w.severity, Severity::Warning);
    assert!(
        w.message.contains("`map` hides the function `List.map`"),
        "{w:?}"
    );
    assert!(w.notes[0].contains("map (xs => …)"), "{w:?}");
}

#[test]
fn an_ability_operation_in_scope_is_named_in_full() {
    let (session, result) = load(
        "import Std (List, Parse)\n\n\
         def f (xs: List Nat): Nat := xs.foldRight 0 (span total => total)\n",
    );
    result.unwrap();
    let [w] = &shadow_warnings(&session)[..] else {
        panic!("{:#?}", session.warnings);
    };
    assert!(
        w.message.contains("`span` hides the function `Parse.span`"),
        "{w:?}"
    );
}

#[test]
fn a_name_brought_in_by_an_imported_type_is_not_a_shadow() {
    // `Files.read` takes a `Path`, so `read (value => …)` can't be meant:
    // `read value => …` is a lambda whose first parameter is `read`, the
    // spelling std's `Parse.Reads` specs use (SW-3453).
    let (session, result) = load(
        "import Std (Char, Files, List)\n\n\
         def spec (f: List Char -> Nat -> Prop): Prop := f [] 0\n\n\
         def readSpec: Prop := spec (read value => read = [])\n",
    );
    result.unwrap();
    assert!(
        shadow_warnings(&session).is_empty(),
        "{:#?}",
        session.warnings
    );
}

#[test]
fn a_function_of_the_same_file_is_named_as_written() {
    let (session, _) = load(
        "def r (i: Nat): Nat := i\n\n\
         def f : Nat -> Nat -> Nat := r acc => acc\n",
    );
    let [w] = &shadow_warnings(&session)[..] else {
        panic!("{:#?}", session.warnings);
    };
    assert!(w.message.contains("`r` hides the function `r`"), "{w:?}");
}

#[test]
fn a_function_parameter_warns_though_the_body_uses_it() {
    // `map x => map x`: the author meant the outer `map`.
    let (session, _) =
        load("import List (map)\n\ndef f : (Nat -> Nat) -> Nat -> Nat := map x => map x\n");
    assert_eq!(
        shadow_warnings(&session).len(),
        1,
        "{:#?}",
        session.warnings
    );
}

#[test]
fn a_top_level_function_of_the_same_file_counts() {
    let (session, result) = load(
        "def r (i: Nat): Nat := i\n\n\
         def f : Nat -> Nat -> Nat := r acc => acc\n",
    );
    result.unwrap();
    assert_eq!(
        shadow_warnings(&session).len(),
        1,
        "{:#?}",
        session.warnings
    );
}

#[test]
fn a_local_variable_of_function_type_counts() {
    let (session, result) = load("def g (apply: Nat -> Nat) : Nat -> Nat -> Nat := apply y => y\n");
    result.unwrap();
    assert_eq!(
        shadow_warnings(&session).len(),
        1,
        "{:#?}",
        session.warnings
    );
}

#[test]
fn no_warning_otherwise() {
    for source in [
        // A fresh name.
        "import List (map)\n\ndef f : Nat -> Nat -> Nat := acc x => acc + x\n",
        // One parameter only.
        "import List (map)\n\ndef f : Nat -> Nat := map => map\n",
        // `_` hides nothing.
        "def f : Nat -> Nat -> Nat := _ x => x\n",
        // A top-level value that isn't a function.
        "def r : Nat := 3\n\ndef f : Nat -> Nat -> Nat := r x => r + x\n",
        // A function with no explicit arguments: `entry x => …` can't mean
        // `entry (x => …)`.
        "def entry (): Nat := 1\n\ndef f : Nat -> Nat -> Nat := entry x => x\n",
        // A local variable that isn't a function.
        "def g (n: Nat) : Nat -> Nat -> Nat := n y => n + y\n",
        // The body uses the parameter, which isn't a function: `next (acc =>
        // …)` can't be meant, though `Parse.next` takes a function.
        "import Std (List, Parse)\n\n\
         def f (xs: List Nat): Nat := xs.foldLeft 0 (next acc => next + acc)\n",
        "def r (i: Nat): Nat := i\n\ndef f : Nat -> Nat -> Nat := r acc => r + acc\n",
        // The type gives the parameter that name.
        "import Std (Parse)\n\n\
         theorem t (p: Nat): ∀ (next: Nat) (acc: Nat) => p = p := next acc => byComputing\n",
        // A bracketed argument lambda, as the note advises.
        "import List (map)\n\ndef f : List Nat -> List Nat := xs => map xs (x => x + 1)\n",
    ] {
        let (session, result) = load(source);
        result.unwrap_or_else(|e| panic!("{source}: {e:#?}"));
        assert!(
            shadow_warnings(&session).is_empty(),
            "{source}: {:#?}",
            session.warnings
        );
    }
}

#[test]
fn an_error_inside_such_a_lambda_gets_the_note() {
    let (_, result) = load("import List (map)\n\ndef f : Nat := map x => x + 1\n");
    let errors = result.unwrap_err();
    let error = errors
        .iter()
        .find(|d| d.severity == Severity::Error)
        .expect("an error");
    assert!(
        error
            .notes
            .iter()
            .any(|n| n.contains("put it in brackets: `map (x => …)`")),
        "{error:#?}"
    );
}
