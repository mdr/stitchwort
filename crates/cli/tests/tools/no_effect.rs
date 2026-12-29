//! `W-NO-EFFECT` (D1702, SW-889): a statement line, of a block or of a
//! sequence `a; b`, that performs no effects, so it does nothing; and the
//! lines that perform something, which don't warn.

use stitchwort_cli::driver::Session;
use stitchwort_syntax::{Diagnostic, Severity};

const PARSERS: &str = "import Std (Bool, Char, Nat, List, Option, Parse)\n\
                       import Std.Parse (char, natDigits)\n\n\
                       def shortNumber(): {Parse Char} Nat := natDigits (atLeast := 1) (atMost := 3)\n\n";

/// The `W-NO-EFFECT` warnings of `text` (after [`PARSERS`]), which must check.
fn warnings(text: &str) -> Vec<Diagnostic> {
    let mut session = Session::new();
    let source = format!("{PARSERS}{text}");
    if let Err(errors) = session.load("test.sw", &source) {
        panic!("{errors:#?}");
    }
    session
        .warnings
        .into_iter()
        .filter(|w| w.code == "W-NO-EFFECT")
        .collect()
}

fn one(text: &str) -> Diagnostic {
    let mut found = warnings(text);
    assert_eq!(found.len(), 1, "{found:#?}");
    let w = found.remove(0);
    assert_eq!(w.severity, Severity::Warning);
    assert!(w.message.contains("this line does nothing"), "{w:?}");
    w
}

#[test]
fn a_parser_named_and_not_called_warns_with_its_call() {
    let w =
        one("def forgotten(): {Parse Char} Nat :=\n  char ','\n  shortNumber\n  shortNumber()\n");
    assert_eq!(w.notes, ["call it: `shortNumber()`"], "{w:?}");
}

#[test]
fn a_function_missing_its_argument_warns() {
    let w = one("def f(): {Parse Char} Nat :=\n  char\n  shortNumber()\n");
    assert!(
        w.notes[0].contains("`char` is a function missing its arguments"),
        "{w:?}"
    );
}

#[test]
fn the_first_part_of_a_sequence_warns_too() {
    let w = one("def f(): {Parse Char} Nat := (char; shortNumber())\n");
    assert!(w.notes[0].contains("`char`"), "{w:?}");
}

#[test]
fn arithmetic_on_its_own_line_warns() {
    let w = one("def f (x: Nat): {Parse Char} Nat :=\n  x + 1\n  shortNumber()\n");
    assert!(w.notes[0].contains("bind its value with `let`"), "{w:?}");
}

#[test]
fn a_map_with_a_pure_callback_warns_in_an_effectful_function() {
    one("def f (list: List Nat): {Parse Char} List Nat :=\n  list.map (x => x + 1)\n  list\n");
}

#[test]
fn a_map_with_a_pure_callback_warns_in_a_pure_function() {
    one("def f (list: List Nat): List Nat :=\n  list.map (x => x + 1)\n  list\n");
}

#[test]
fn an_effectful_call_whose_result_is_dropped_does_not_warn() {
    // Reading a number only to skip it is fine (D1713 is another question).
    assert!(
        warnings("def f(): {Parse Char} Nat :=\n  shortNumber()\n  char ','\n  shortNumber()\n")
            .is_empty()
    );
}

#[test]
fn a_map_with_an_effectful_callback_does_not_warn() {
    assert!(
        warnings(
            "def f (list: List Nat): {Parse Char} List Nat :=\n  list.map (x => shortNumber())\n  list\n"
        )
        .is_empty()
    );
}

#[test]
fn a_unit_line_does_not_warn() {
    assert!(warnings("def f(): {Parse Char} Nat :=\n  ()\n  shortNumber()\n").is_empty());
}

#[test]
fn a_call_of_a_parameter_whose_type_is_not_known_yet_does_not_warn() {
    // The line's type is `run`'s result, and `run`'s type is the unknown the
    // argument `(u => 2)` fills, so the line may still become a computation:
    // a line inside the lambda, and the lambda's call as a line.
    assert!(warnings("def f(): Nat := (run => (run (); 1)) (u => 2)\n").is_empty());
    assert!(warnings("def f(): Nat := ((run => run ()) (u => 2); 1)\n").is_empty());
    // With the argument a function of a known type, the line's type is known
    // and is no computation, so it warns.
    one("def g (u: ()): Nat := 2\ndef f(): Nat := ((run => run ()) g; 1)\n");
}

#[test]
fn handler_code_does_not_warn() {
    // A handled body, and a clause that resumes and then gives a value.
    let text = "ability Tick where\n  tick: () -> {Tick} ()\n\n\
                def count (body: () -> {Tick} ()): Nat :=\n  \
                handle body() with\n    | return r => 0\n    | tick(), k =>\n      k ()\n      1\n\n\
                def twice(): {Tick} () :=\n  tick()\n  tick()\n\n\
                def pureAround(): Nat :=\n  handle twice() with\n    | return r => ()\n    | tick(), k => k ()\n  count twice\n";
    assert!(warnings(text).is_empty(), "{:#?}", warnings(text));
}

#[test]
fn proofs_do_not_warn() {
    let text = "theorem zeroAdd (n: Nat): 0 + n = n :=\n  let m := n\n  byComputing\n\n\
                theorem viaRewrite (a b: Nat) (h: a = b): b = a :=\n  let k := h\n  rewrite k then byComputing\n";
    assert!(warnings(text).is_empty(), "{:#?}", warnings(text));
}

#[test]
fn a_map_whose_callback_has_statement_lines_is_not_tried() {
    // Trying it would elaborate the callback's lines twice, each trying its
    // own lines, doubling the work with each level of nesting: the warning
    // is missed instead.
    assert!(
        warnings(
            "def f (list: List Nat): {Parse Char} List Nat :=\n  \
             list.map (x => (let y := x; y + 1))\n  list\n"
        )
        .is_empty()
    );
}

#[test]
fn deeply_nested_callbacks_with_statement_lines_check_quickly() {
    // Each level is a statement line whose callback has statement lines of
    // its own. With every line tried as plain calls, callbacks included, the
    // work doubled with each level: 14 levels took 4 s, 20 would take minutes.
    let mut inner = "(IO.print \"x\"; IO.print \"y\")".to_string();
    for d in 1..20 {
        inner = format!("([1, 2].forEach (x{d} => {inner}); IO.print \"y\")");
    }
    let text = format!(
        "import Std (IO, List)\n\n\
         def main(): {{IO}} () :=\n  [1, 2].forEach (x20 => {inner})\n  IO.print \"done\"\n"
    );
    let start = std::time::Instant::now();
    let mut session = Session::new();
    if let Err(errors) = session.load("test.sw", &text) {
        panic!("{errors:#?}");
    }
    let took = start.elapsed();
    assert!(
        took < std::time::Duration::from_secs(10),
        "20 levels took {took:?}"
    );
}

/// Each call here is left as written, being worked out by an `if`, and nothing
/// reads the list, `Option` or tuple it is in (SW-9073).
#[test]
fn a_computation_in_a_discarded_value_warns_that_it_is_never_run() {
    let call = "(if short then shortNumber else shortNumber) ()";
    for line in [
        format!("ignore [{call}]"),
        format!("ignore (Some ({call}))"),
        format!("let _ := [{call}]"),
        format!("let _ := Some ({call})"),
        format!("let _ := (1, {call})"),
    ] {
        let w = one(&format!(
            "def ignore (value: a): () := ()\n\ndef f (short: Bool): {{Parse Char}} Nat :=\n  \
             {line}\n  shortNumber()\n"
        ));
        let [whole, part] = &w.labels[..] else {
            panic!("{line}: {w:?}")
        };
        assert_eq!(part.message, "this computation is never run", "{line}");
        let before = (part.span.start - whole.span.start) as usize;
        let value = line.strip_prefix("let _ := ").unwrap_or(&line);
        assert_eq!(Some(before), value.find("if short"), "{line}: {w:?}");
    }
}

/// A call runs where its place needs its value, or where its function's name
/// tells what it performs, and a value kept under a name may be read.
#[test]
fn a_computation_that_runs_or_is_kept_does_not_warn() {
    let call = "(if short then shortNumber else shortNumber) ()";
    for line in [
        "let _ := [shortNumber()]".to_string(),
        "let _ := [1, 2]".to_string(),
        format!("let _ := [1, {call}]"),
        format!("let kept := [{call}]"),
    ] {
        let found = warnings(&format!(
            "def f (short: Bool): {{Parse Char}} Nat :=\n  {line}\n  shortNumber()\n"
        ));
        assert!(found.is_empty(), "{line}: {found:#?}");
    }
}
