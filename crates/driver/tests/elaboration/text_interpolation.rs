//! Errors in a text with interpolations point at the whole literal.

use stitchwort_driver::driver::Session;

/// The source text each error label of loading `source` points at.
fn labelled(source: &str) -> Vec<String> {
    let mut session = Session::new();
    let errors = session.load("test.sw", source).unwrap_err();
    errors
        .iter()
        .flat_map(|d| &d.labels)
        .map(|label| source[label.span.start as usize..label.span.end as usize].to_string())
        .collect()
}

#[test]
fn a_mismatch_points_at_the_whole_literal() {
    for literal in [
        "\"${n}\"",
        "\"${n} and ${n}\"",
        "\"n is ${n}\"",
        "\"${n} is n\"",
    ] {
        let source = format!("def f (n: Nat): Nat := {literal}\n");
        assert_eq!(labelled(&source), [literal], "{source}");
    }
}

/// A proposition shown as text: how to write it as a `Bool`, where it can be
/// decided, and nothing where it can't (SW-9389).
#[test]
fn a_proposition_to_be_shown_is_told_of_its_bool() {
    let told = |body: &str| {
        let source = format!(
            "import Std (Bool, IO, List, Nat, Show, Text)\n\n\
             def f (a b: Nat) (xs: List Nat) (g: Nat → Nat): {body}\n"
        );
        let mut session = Session::new();
        match session.load("test.sw", &source) {
            Ok(_) => None,
            Err(errors) => Some(errors[0].notes.iter().any(|n| n.contains("(a < b: Bool)"))),
        }
    };
    for (wrong, right) in [
        ("Text := \"${a < b}\"", "Text := \"${(a < b: Bool)}\""),
        (
            "Text := \"${a} ${3 ∈ xs}\"",
            "Text := \"${a} ${(3 ∈ xs: Bool)}\"",
        ),
        (
            "Text := Show.toText (a = b)",
            "Text := Show.toText (a = b: Bool)",
        ),
        ("Text := (a < b).toText", "Text := (a < b: Bool).toText"),
        (
            "{IO} () := IO.print (a < b)",
            "{IO} () := IO.print \"${(a < b: Bool)}\"",
        ),
    ] {
        assert_eq!(told(wrong), Some(true), "{wrong}");
        assert_eq!(told(right), None, "{right}");
    }
    for undecided in [
        "Text := \"${g = g}\"",
        "Text := (g = g).toText",
        "{IO} () := IO.print (g = g)",
        "Text := (a < b).length",
        "{IO} () := IO.print a",
    ] {
        assert_eq!(told(undecided), Some(false), "{undecided}");
    }
}
