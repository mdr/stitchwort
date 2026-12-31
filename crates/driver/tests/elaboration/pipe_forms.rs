//! A call written with dot notation or `|>` elaborates to the same term as
//! the prefix call it stands for, so the two have one content hash: with an
//! effectful function, and with a constructor (a list literal) as the
//! receiver or the value piped in.

use std::collections::BTreeMap;

use stitchwort_core::DefId;
use stitchwort_core::hash::def_hash;
use stitchwort_driver::driver::Session;

/// The hash of each definition `text` adds, by name.
fn hashes_by_name(text: &str) -> BTreeMap<String, String> {
    let mut session = Session::new();
    let first = session.elab.kernel.env.defs().len();
    if let Err(errors) = session.load("pipe-forms.sw", text) {
        panic!("{errors:#?}");
    }
    let g = &session.elab.ev();
    (first..g.env.defs().len())
        .map(|i| {
            let hash = def_hash(g, DefId(i)).unwrap().map(|h| h.hex());
            (g.env.defs()[i].name().to_string(), format!("{hash:?}"))
        })
        .collect()
}

/// Each `…Prefix` definition must have the hash of every `…Dot`, `…Pipe`
/// and `…DotPipe` definition with the same stem.
#[test]
fn pipe_and_dot_forms_have_the_prefix_hash() {
    let text = r#"
import Std (Fail, List, Text)

def literalPrefix(): {Fail} Nat := List.sum (List.map ["1", " 2 ", "3"] Text.toNatOrFail)
def literalDotPipe(): {Fail} Nat := ["1", " 2 ", "3"].map Text.toNatOrFail |> .sum
def literalPipe(): {Fail} Nat := ["1", " 2 ", "3"] |> List.map Text.toNatOrFail |> List.sum

def variablePrefix (texts: List Text): {Fail} Nat := List.sum (List.map texts Text.toNatOrFail)
def variableDotPipe (texts: List Text): {Fail} Nat := texts.map Text.toNatOrFail |> .sum

def purePrefix: Nat := List.sum (List.map [1, 2, 3] (n => n + 1))
def pureDot: Nat := [1, 2, 3].map (n => n + 1) |> .sum
"#;
    let by_name = hashes_by_name(text);
    let mut checked = 0;
    for (name, hash) in &by_name {
        let Some(stem) = name.strip_suffix("Prefix") else {
            continue;
        };
        for form in ["Dot", "Pipe", "DotPipe"] {
            let other = format!("{stem}{form}");
            if let Some(other_hash) = by_name.get(&other) {
                assert_eq!(hash, other_hash, "{name} and {other} differ");
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 4);
}

/// A receiver with a written annotation, in an effectful definition: the
/// dot call before `|>` runs first, so `.sum` is looked up on its value's
/// type, and the pipe has the prefix call's hash.
#[test]
fn annotated_receiver_pipe_has_the_prefix_hash() {
    let text = r#"
import Std (Fail, List, Text)

def annotatedPrefix(): {Fail} Nat := List.sum (List.map (["1", " 2 ", "3"]: List Text) Text.toNatOrFail)
def annotatedDotPipe(): {Fail} Nat := (["1", " 2 ", "3"]: List Text).map Text.toNatOrFail |> .sum
"#;
    let by_name = hashes_by_name(text);
    assert_eq!(by_name["annotatedPrefix"], by_name["annotatedDotPipe"]);
}

/// The annotated pipe computes what the prefix call does.
#[test]
fn annotated_receiver_pipe_runs_as_the_prefix_call() {
    let text = r#"
import Std (IO, Fail, List, Text)

def main(): {IO, Fail} () :=
  let piped := (["1", " 2 ", "3"]: List Text).map Text.toNatOrFail |> .sum
  let prefix := List.sum (List.map (["1", " 2 ", "3"]: List Text) Text.toNatOrFail)
  IO.print "${piped} ${prefix}"
"#;
    let mut session = Session::new();
    if let Err(errors) = session.load("pipe-forms-run.sw", text) {
        panic!("{errors:#?}");
    }
    let main = session.main().unwrap();
    let mut output = Vec::new();
    session.run_main(&main, &mut &b""[..], &mut output).unwrap();
    assert_eq!(String::from_utf8(output).unwrap(), "6 6\n");
}

/// `x |> f y` is accepted wherever `f x y` is, with its term, also where only
/// the whole call says what type `x` or `y` is to have (SW-9300).
#[test]
fn a_pipe_is_accepted_where_its_call_is() {
    let text = r#"
import Std (Clock, Fail, List, NonEmptyList, Text)
import Std.Effect (Effects)

def larger (f: Nat → {Fail, Clock} Nat) (n: Nat): {Fail, Clock} Nat := f n
def through (f: Nat → {Fail | e} Nat) (n: Nat): {Fail | e} Nat := f n
def halved (n: Nat): {Fail} Nat := if n == 0 then Fail.fail "zero" else n / 2
def count (ns: NonEmptyList Nat): Nat := ns.toList.length
def flag (small: Bool): Nat := if small then 1 else 0

def rowPrefix (n: Nat): {Fail, Clock} Nat := larger halved n
def rowPipe (n: Nat): {Fail, Clock} Nat := halved |> larger n

def rowVariablePrefix (n: Nat): {Fail} Nat := through halved n
def rowVariablePipe (n: Nat): {Fail} Nat := halved |> through n

def literalPrefix (n: Nat): Nat := count [n, 2] + 1
def literalPipe (n: Nat): Nat := ([n, 2] |> count) + 1

def conditionPrefix (n: Nat): Nat := flag (n < 3)
def conditionPipe (n: Nat): Nat := (n < 3) |> flag

type Route (h: Type) = { name: Text, answer: h }

def serving [e: Effects] (name: Text) (answer: Nat → {e} Nat): Route (Nat → {e} Nat) :=
  { name, answer }

def givenPrefix (name: Text): Route (Nat → {Fail, Clock} Nat) := serving name (n => halved n)
def givenPipe (name: Text): Route (Nat → {Fail, Clock} Nat) := name |> serving (n => halved n)

def Joined: Type := Quot Bool (x y => True = True)

def classPrefix (b: Bool): Joined := Quot.mk b
def classPipe (b: Bool): Joined := b |> Quot.mk

theorem relatedPrefix (h: True = True): (Quot.mk False: Joined) = Quot.mk True := Quot.sound h
theorem relatedPipe (h: True = True): (Quot.mk False: Joined) = Quot.mk True := h |> Quot.sound

def listedPrefix (name: Text): List (Route (Nat → {Fail, Clock} Nat)) := [serving name halved]
def listedPipe (name: Text): List (Route (Nat → {Fail, Clock} Nat)) := [name |> serving halved]
"#;
    let by_name = hashes_by_name(text);
    for stem in [
        "row",
        "rowVariable",
        "literal",
        "condition",
        "given",
        "class",
        "related",
        "listed",
    ] {
        assert_eq!(
            by_name[&format!("{stem}Prefix")],
            by_name[&format!("{stem}Pipe")],
            "{stem}"
        );
    }
}
