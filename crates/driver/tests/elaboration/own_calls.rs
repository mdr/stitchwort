//! Inside a partial recursive definition, anything with its type written may
//! call the definition, in whatever form the type is written and wherever it
//! stands (`effects::allowing_own_calls`; SW-9303, SW-9315, SW-9331: each
//! found one form or place that was left out). In a total definition nothing
//! may, and neither may a value whose type doesn't say `Partial`.

use stitchwort_driver::driver::Session;
use stitchwort_syntax::Severity;

const HEADER: &str = "\
import Std (Fail, List, Nat, Option)

def Step: Type := Nat → {Partial} Nat

def To (a: Type): Type := Nat → {Partial} a

def Again: Type := Option Step

def Halving: Type := Nat → Nat

def same (x: a): a := x

def through (g: Nat → {Partial | e} Nat) (n: Nat): {Partial | e} Nat := g n

";

/// A type, a value of it that calls `f`, and a use of that value, `it`.
const FORMS: [(&str, &str, &str); 14] = [
    ("Nat → {Partial} Nat", "k => f k", "it (n / 2)"),
    ("(Nat → {Partial} Nat)", "k => f k", "it (n / 2)"),
    ("(k: Nat) → {Partial} Nat", "k => f k", "it (n / 2)"),
    ("Nat → Nat → {Partial} Nat", "_ k => f k", "it 0 (n / 2)"),
    ("Step", "k => f k", "it (n / 2)"),
    ("To Nat", "k => f k", "it (n / 2)"),
    ("Nat → Step", "_ k => f k", "it 0 (n / 2)"),
    ("Option (Nat → {Partial} Nat)", "Some (k => f k)", OPTION),
    ("Option Step", "Some (k => f k)", OPTION),
    ("Again", "Some (k => f k)", OPTION),
    ("(Nat, Nat → {Partial} Nat)", "(1, k => f k)", PAIR),
    ("(Nat → {Partial} Nat, Step)", "(k => f k, k => f k)", PAIR),
    (
        "List (Nat → {Partial} Nat)",
        "[k => f k, k => f (k / 2)]",
        "match it with | [] => 1 | [g, .._] => g (n / 2)",
    ),
    (
        "Nat → {Partial} Option Step",
        "j => if f j == 0 then Some (k => f k) else None",
        "match it (n / 2) with | None => 1 | Some g => g (n / 2)",
    ),
];

const OPTION: &str = "match it with | None => 1 | Some g => g (n / 2)";

const PAIR: &str = "match it with | (_, g) => g (n / 2)";

/// The places where a value `VALUE` has its type `TYPE` written, in `f`'s body,
/// with the body's `USE` of it.
const PLACES: [(&str, &str); 6] = [
    (
        "a `let`",
        "  let it: TYPE := VALUE\n  if n == 0 then 0 else USE\n",
    ),
    (
        "a local `def`",
        "  def it: TYPE := VALUE\n  if n == 0 then 0 else USE\n",
    ),
    (
        "brackets",
        "  let it := (VALUE: TYPE)\n  if n == 0 then 0 else USE\n",
    ),
    (
        "an argument",
        "  let it := same (VALUE: TYPE)\n  if n == 0 then 0 else USE\n",
    ),
    (
        "a typed helper's body",
        "  let helper: Nat → {Partial} Nat := n =>\n    let it: TYPE := VALUE\n    USE\n  \
         if n == 0 then 0 else helper n\n",
    ),
    (
        "a callback's body",
        "  let helper := (n: Nat) =>\n    let it: TYPE := VALUE\n    USE\n  \
         if n == 0 then 0 else through helper n\n",
    ),
];

fn errors(text: &str) -> Vec<String> {
    match Session::new().load("test.sw", &format!("{HEADER}{text}")) {
        Ok(_) => Vec::new(),
        Err(errors) => (errors.iter())
            .filter(|e| e.severity == Severity::Error)
            .map(|e| format!("{}: {}", e.code, e.message))
            .collect(),
    }
}

/// `f`, whose result is `result`, with each form in each place.
fn programs(result: &str) -> impl Iterator<Item = (String, String)> + '_ {
    FORMS.iter().flat_map(move |(ty, value, used)| {
        PLACES.iter().map(move |(place, body)| {
            let body = (body.replace("TYPE", ty))
                .replace("VALUE", value)
                .replace("USE", used);
            (
                format!("`{ty}` in {place}"),
                format!("def f (n: Nat): {result} :=\n{body}"),
            )
        })
    })
}

#[test]
fn a_typed_value_in_a_partial_definition_may_call_it() {
    let refused: Vec<String> = programs("{Partial} Nat")
        .filter_map(|(what, text)| {
            let found = errors(&text);
            (!found.is_empty()).then(|| format!("{what}: {found:?}"))
        })
        .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n"));
}

/// Each of `programs` is refused, and for what it calls: not for a mistake in
/// writing it here.
fn assert_refused(programs: impl Iterator<Item = (String, String)>) {
    let others: Vec<String> = programs
        .filter_map(|(what, text)| {
            let found = errors(&text);
            let for_the_call = (found.iter())
                .any(|e| e.starts_with("E-PARTIAL") || e.starts_with("E-TERMINATION"));
            (!for_the_call).then(|| format!("{what}: {found:?}"))
        })
        .collect();
    assert!(others.is_empty(), "{}", others.join("\n"));
}

#[test]
fn a_typed_value_in_a_total_definition_may_not() {
    assert_refused(programs("Nat"));
}

/// The types without their `{Partial}`, in a definition that has it.
#[test]
fn a_value_of_a_total_type_may_not_call_a_partial_definition() {
    assert_refused(programs("{Partial} Nat").map(|(what, text)| {
        let (head, body) = text.split_once(":=\n").expect("a body");
        let body = (body.replace("helper: Nat → {Partial} Nat", "helper: PARTIAL"))
            .replace("{Partial} ", "")
            .replace("PARTIAL", "Nat → {Partial} Nat")
            .replace("Step", "Halving")
            .replace("To Nat", "Halving")
            .replace("Again", "Option Halving");
        (what, format!("{head}:=\n{body}"))
    }));
}

/// A call of the definition isn't what is wrong with a helper whose result is
/// of another type than it says (SW-9332).
#[test]
fn a_helper_that_calls_its_definition_is_told_of_its_own_mistake() {
    let wrong: Vec<String> = [
        "  def it (k: Nat): {Partial} Bool := f k",
        "  def it: Nat → {Partial} Bool := k => f k",
        "  let it: Nat → {Partial} Bool := k => f k",
        "  let it := (k => f k: Nat → {Partial} Bool)",
        "  let it: To Bool := k => f k",
        "  let it: Option (To Bool) := Some (k => f k)",
        "  let it: Nat → {Partial} Nat := k =>\n    let found := f k\n    not found",
    ]
    .into_iter()
    .filter_map(|helper| {
        let text =
            format!("def f (n: Nat): {{Partial}} Nat :=\n{helper}\n  if n == 0 then 0 else 1\n");
        let found = errors(&text);
        let right = matches!(&found[..], [e] if e.starts_with("E-TYPE-MISMATCH"));
        (!right).then(|| format!("{helper}: {found:?}"))
    })
    .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
