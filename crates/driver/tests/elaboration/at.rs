//! Answers at a position (`stitchwort_driver::at`): the goal, the hover, the
//! call being typed, and the context anywhere in an expression.

use stitchwort_driver::at;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::live::{FileAnswers, LiveFile, Place};
use stitchwort_driver::marks::{TOKEN_TYPES, semantic_marks};
use stitchwort_syntax::Severity;

const STACK: usize = 64 * 1024 * 1024;

const SOURCE: &str = "namespace Demo

def clampTo (low: Nat) (high: Nat := 10) (x: Nat): Nat := if x < low then low else x

def sum (xs: List Nat) (start: Nat): Nat :=
  match xs with
    | [] => start
    | Cons y rest =>
      let next := start + y
      sum rest next

def double (n: Nat): Nat := n + n

theorem twice (n: Nat): double n = n + n := ?
";

/// The answers for a source that must elaborate without errors: a broken
/// test source (a missing import, a typo) fails here, naming the errors,
/// instead of looking like a missing hover (SW-5604). Open goals (`?`) and
/// warnings are fine.
fn answers(text: &str) -> FileAnswers {
    let file = answers_allowing_errors(text);
    let errors: Vec<String> = file
        .diagnostics
        .iter()
        .filter(|d| matches!(d.severity, Severity::Error))
        .map(|d| format!("{} at {:?}: {}", d.code, d.range, d.message))
        .collect();
    assert!(
        errors.is_empty(),
        "the source doesn't elaborate:\n{}",
        errors.join("\n")
    );
    file
}

/// The answers for a source that is meant to have errors.
fn answers_allowing_errors(text: &str) -> FileAnswers {
    with_stack(STACK, || answers_here(text))
}

fn answers_here(text: &str) -> FileAnswers {
    let mut session = Session::navigable_for_stack(STACK);
    session.elab.enable_expression_types();
    let mut live = LiveFile::new(session, "demo.sw", text.to_string(), None);
    live.step().expect("not cancelled");
    live.answers()
        .remove(&Place::Program("demo.sw".into()))
        .expect("the file")
}

/// `(line, column)` of the first `needle` in the source, plus `shift`.
fn at_text(text: &str, needle: &str, shift: usize) -> (u32, u32) {
    let offset = text.find(needle).expect("in the source") + shift;
    at::position_at(text, offset)
}

/// A source with an error fails the helper, naming the error (SW-5604).
#[test]
#[should_panic(expected = "the source doesn't elaborate")]
fn a_source_that_does_not_elaborate_fails_the_helper() {
    answers("namespace Demo\n\ndef missing: Nat := notDefined 1\n");
}

#[test]
fn the_goal_at_a_question_mark_and_near_it() {
    let file = answers(SOURCE);
    let goals = at::goals_of(&file);
    assert_eq!(goals.len(), 1);
    let goal = &goals[0];
    assert_eq!(goal.owner, "`twice`");
    assert_eq!(goal.goal, "double n = n + n");
    assert_eq!(goal.context.len(), 1);
    assert_eq!(
        (goal.context[0].name.as_str(), goal.context[0].ty.as_str()),
        ("n", "Nat")
    );
    assert!(goal.text.contains('\u{22a2}'), "{}", goal.text);

    let (line, col) = at_text(SOURCE, "?", 0);
    assert_eq!(at::goal_at(&goals, Some(&file), line, col), Some(goal));
    // Elsewhere in the declaration: the nearest goal of it.
    let (line, col) = at_text(SOURCE, "theorem", 2);
    assert_eq!(at::goal_at(&goals, Some(&file), line, col), Some(goal));
    // Outside every declaration: none.
    assert_eq!(at::goal_at(&goals, Some(&file), 0, 3), None);
}

#[test]
fn hover_shows_the_type_and_what_a_name_is() {
    let file = answers(SOURCE);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(SOURCE, "sum rest", 1);
    let hover = at::hover_at(&file, &place, Some(SOURCE), line, col, None).expect("a hover");
    assert!(
        hover
            .markdown
            .contains("def sum (xs: List Nat) (start: Nat): Nat"),
        "{}",
        hover.markdown
    );
    assert!(hover.markdown.contains("List Nat"), "{}", hover.markdown);
    // A selection: the type of the expression around it.
    let (l, c) = at_text(SOURCE, "start + y", 0);
    let selection = [l, c, l, c + "start + y".len() as u32];
    let hover = at::hover_at(&file, &place, Some(SOURCE), l, c, Some(selection)).expect("a hover");
    assert_eq!(hover.range, selection);
    assert!(hover.markdown.contains("Nat"), "{}", hover.markdown);
}

/// A proof a test fact was built from (D3549a) says so on hover.
#[test]
fn hover_on_a_term_a_test_fact_was_built_from() {
    let source = "import Std (List, Nat)

theorem fromMember (x: Nat) (xs: List Nat) (m: x ∈ xs): xs.contains x := m

theorem notZero (n: Nat) (big: n > 3): Nat.equal n 0 = False := isZero => arithmetic
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, ":= m", 3);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover.markdown.contains(
            "builds the test fact `xs.contains x` from a proof of `x ∈ xs` (by `List.memContains`)"
        ),
        "{}",
        hover.markdown
    );
    // A lambda built into a fact says so on its first binder.
    let (line, col) = at_text(source, "isZero =>", 0);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover.markdown.contains("from a proof of `n ≠ 0`"),
        "{}",
        hover.markdown
    );
}

#[test]
fn the_parameters_of_a_call_being_typed() {
    let file = answers(SOURCE);
    let typed = format!("{SOURCE}\ndef use: Nat := clampTo (");
    let signature = at::signature_at(&file, &typed, typed.len()).expect("a call");
    assert_eq!(signature.function, "clampTo");
    let wanted: Vec<_> = signature.wanted().map(|p| p.name.as_str()).collect();
    assert_eq!(wanted, ["low", "high", "x"]);
    let typed = format!("{SOURCE}\ndef use: Nat := clampTo (low := 1) (");
    let signature = at::signature_at(&file, &typed, typed.len()).expect("a call");
    let wanted: Vec<_> = signature.wanted().map(|p| p.name.as_str()).collect();
    assert_eq!(wanted, ["high", "x"]);
}

fn context(text: &str, needle: &str, shift: usize) -> Option<at::Context> {
    let (line, col) = at_text(text, needle, shift);
    with_stack(STACK, || {
        Session::for_stack(STACK).context_at_text("demo.sw", text, line, col)
    })
}

#[test]
fn context_at_a_cursor_that_is_not_a_hole() {
    // On `y` in `start + y`: the type of that expression, and everything in
    // scope there, as a goal lists them (`xs` is gone: the `match` took it apart).
    let found = context(SOURCE, "start + y", 8).expect("a context");
    assert_eq!(found.ty, "Nat");
    let names: Vec<_> = found
        .locals
        .iter()
        .map(|l| (l.name.as_str(), l.ty.as_str()))
        .collect();
    assert_eq!(
        names,
        [("start", "Nat"), ("y", "Nat"), ("rest", "List Nat")]
    );
    let text_range = found.range;
    assert_eq!(text_range[0], text_range[2]);
}

#[test]
fn context_includes_lets_and_values() {
    // After `let next := start + y`, in the call that uses it.
    let found = context(SOURCE, "sum rest next", 9).expect("a context");
    let next = found
        .locals
        .iter()
        .find(|l| l.name == "next")
        .expect("next is in scope");
    assert_eq!(next.ty, "Nat");
    assert_eq!(next.value.as_deref(), Some("start + y"));
}

#[test]
fn context_at_a_goal_matches_the_goal() {
    let file = answers(SOURCE);
    let goal = at::goals_of(&file).remove(0);
    let found = context(SOURCE, "?", 0).expect("a context");
    assert_eq!(found.ty, goal.goal);
    assert!(found.checked, "a hole is checked against its type");
    assert_eq!(found.locals, goal.context);
}

#[test]
fn no_context_outside_expressions() {
    assert_eq!(context(SOURCE, "namespace", 2), None);
}

/// A declaration with an unclosed string loses only itself: hover still
/// answers elsewhere in the file, with the doc of what it names.
#[test]
fn hover_works_outside_a_declaration_with_a_lexical_error() {
    let source = "namespace Demo

--| Doubles a number.
def twice (n: Nat): Nat := n + n

def broken: Text := \"never closed

def useTwice: Nat := twice 2
";
    let file = answers_allowing_errors(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "twice 2", 1);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover.markdown.contains("def twice (n: Nat): Nat"),
        "{}",
        hover.markdown
    );
    assert!(
        hover.markdown.contains("Doubles a number."),
        "{}",
        hover.markdown
    );
}

/// A hover writes a type's names as the file's scope does (SW-5132):
/// `Template`, not `Demo.Template`, including the owner of a derived
/// instance (`Ord instance of Template`); a name the file can't shorten stays qualified.
#[test]
fn hover_writes_names_as_the_file_s_scope_does() {
    let source = "namespace Demo

import Std (Map)

type Template = { size: Nat }

def keep (t: Template): List Template :=
  let again := [t]
  again

def table (t: Template): Map Template Nat :=
  let m: Map Template Nat := Map.empty
  m

def unimported (size: Std.Terminal.Size): Nat :=
  let other := [size]
  other.length
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "again\n", 0);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover.markdown.contains("List Template"),
        "{}",
        hover.markdown
    );
    assert!(!hover.markdown.contains("Demo."), "{}", hover.markdown);
    let (line, col) = at_text(source, "  m\n", 2);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover.markdown.contains("Map Template Nat"),
        "{}",
        hover.markdown
    );
    assert!(!hover.markdown.contains("Demo."), "{}", hover.markdown);
    let (line, col) = at_text(source, "[size]", 1);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover.markdown.contains("Std.Terminal.Size"),
        "{}",
        hover.markdown
    );
}

const OWN_TYPES: &str = "namespace Demo

type Template = { size: Nat }

def keep (t: Template): List Template := [t]

def table (t: Template) (xs: List Template): Nat := xs.length

def user (t: Template): Nat := table t (keep t)
";

#[test]
fn hover_on_a_declaration_or_reference_writes_the_file_s_own_types_short() {
    let file = answers(OWN_TYPES);
    let place = Place::Program("demo.sw".into());
    for (needle, shift) in [("keep (t", 1), ("(keep t", 2), ("table t", 1)] {
        let (line, col) = at_text(OWN_TYPES, needle, shift);
        let hover = at::hover_at(&file, &place, Some(OWN_TYPES), line, col, None).expect("a hover");
        assert!(hover.markdown.contains("Template"), "{}", hover.markdown);
        assert!(
            !hover.markdown.contains("Demo.Template"),
            "{}",
            hover.markdown
        );
    }
}

#[test]
fn signature_help_writes_the_file_s_own_types_short() {
    let file = answers(OWN_TYPES);
    let offset = OWN_TYPES.find("table t").unwrap() + "table ".len();
    let help = at::signature_help_at(&file, OWN_TYPES, offset).expect("a signature");
    assert!(help.label.contains("(t: Template)"), "{}", help.label);
    assert!(!help.label.contains("Demo."), "{}", help.label);
}

#[test]
fn hover_on_a_library_function_does_not_write_names_longer() {
    let source = "namespace Demo\n\ndef f (xs: List Nat): List Nat := xs.map (x => x + 1)\n";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "map", 1);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(!hover.markdown.contains("Std.Effect"), "{}", hover.markdown);
}

const OPERATORS: &str = "namespace Demo

def backFromRed (count: Nat) (index: Nat): Nat := (count - index) % count

def sameAs (a: Nat) (b: Nat): Bool := a == b

def isIn (x: Nat) (xs: List Nat): Prop := x ∈ xs

def piped (xs: List Nat): Nat := xs |> Std.List.length

def total (a: Nat) (b: Nat): Nat := a + b

def smaller (a: Nat) (b: Nat): Prop := a < b

def both (p: Bool) (q: Bool): Bool := p && q

def joined (xs: List Nat) (ys: List Nat): List Nat := xs ++ ys

def atMost (a: Nat) (b: Nat): Prop := a <= b

def greater (a: Nat) (b: Nat): Prop := a > b

def atLeast (a: Nat) (b: Nat): Prop := a >= b

def textLess (a: Text) (b: Text): Prop := a < b

def words (a: Text) (b: Text): Text := a ++ b

def applied (xs: List Nat): Nat := xs |> Std.List.length

def intLess (a: Int) (b: Int): Prop := a < b

def unioned (a: Std.Set Nat) (b: Std.Set Nat): Std.Set Nat := a ∪ b

def common (a: Std.Set Nat) (b: Std.Set Nat): Std.Set Nat := a ∩ b

def within (a: Std.Set Nat) (b: Std.Set Nat): Prop := a ⊆ b

def covers (a: Std.Set Nat) (b: Std.Set Nat): Prop := a ⊇ b

def testSub (a: Std.Set Nat) (b: Std.Set Nat): Bool := a ⊆ b

def testSuper (a: Std.Set Nat) (b: Std.Set Nat): Bool := a ⊇ b

def lateSum (xs: List Nat): Nat := Std.List.foldLeft xs 0 (acc x => acc + x)

def literalSum: Nat := let n := 7 * 6; n
";

/// The hover on the first `needle` of the operators' source, shifted by
/// `shift` columns.
fn operator_hover(needle: &str, shift: usize) -> String {
    let file = answers(OPERATORS);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(OPERATORS, needle, shift);
    at::hover_at(&file, &place, Some(OPERATORS), line, col, None)
        .map(|h| h.markdown)
        .unwrap_or_default()
}

/// An operator's token shows the function it stands for, as the function's
/// own name does: its header and its doc (SW-5527).
#[test]
fn hover_on_an_operator_shows_the_function_it_calls() {
    let hover = operator_hover("% count", 0);
    assert!(
        hover.contains("def Std.Nat.mod (n: Nat) (divisor: Nat): Nat"),
        "{hover}"
    );
    assert!(hover.contains("the remainder of"), "{hover}");
    let hover = operator_hover("+ b", 0);
    assert!(
        hover.contains("def Std.Nat.add (m: Nat) (n: Nat): Nat"),
        "{hover}"
    );
    let hover = operator_hover("- index", 0);
    assert!(hover.contains("def Std.Nat.sub"), "{hover}");
    // `==` is decided: the `Bool` of a decision procedure.
    let hover = operator_hover("== b", 0);
    assert!(hover.contains("Std.Decidable.holds"), "{hover}");
    assert!(hover.contains("Bool"), "{hover}");
    // `∈` is `List.Mem`, found as a name.
    let hover = operator_hover("∈ xs", 0);
    assert!(hover.contains("def Std.List.Mem"), "{hover}");
}

/// An operator that is no function shows its type and what it means.
#[test]
fn hover_on_a_built_in_operator_says_what_it_is() {
    let hover = operator_hover("&& q", 0);
    assert!(hover.contains("Bool"), "{hover}");
    assert!(hover.contains("both"), "{hover}");
}

/// Off the operator, a hover is what it was: the operand's.
#[test]
fn hover_beside_an_operator_is_the_operand_s() {
    let hover = operator_hover("count - index", 1);
    assert!(hover.contains("Nat"), "{hover}");
    assert!(!hover.contains("Std.Nat.mod"), "{hover}");
    assert!(!hover.contains("Std.Nat.sub"), "{hover}");
}

const TACTICS_SOURCE: &str = "namespace Demo

import Std (List, Nat)

theorem swapped ∀ (a b: Nat): (a + b) * 1 = b + a := rewrite Nat.mulOne (a + b), Nat.addComm a b

theorem back ∀ (a b: Nat): a + b = b + a := rewrite <- Nat.addComm b a

theorem fromFact ∀ (xs ys: List Nat) (h: (xs ++ []) ++ ys = [1]): xs ++ ys = [1] :=
  rewrite repeatedly [List.appendNil] at h then h

theorem atOnly ∀ (a b c: Nat) (h: a + b = c): b + a = c := rewrite Nat.addComm a b at h then h

theorem several ∀ (xs: List Nat): (xs ++ []) ++ [] = xs := rewrite repeatedly [List.appendNil]

theorem plain ∀ (a b: Nat): a + b = b + a := rewrite Nat.addComm a b

theorem small ∀ (x: Nat) (before: x < 5): x + 1 ≤ 5 := arithmetic

def pick (at: Nat): Nat := at + 1
";

fn tactic_hover(needle: &str, shift: usize) -> String {
    let file = answers(TACTICS_SOURCE);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(TACTICS_SOURCE, needle, shift);
    at::hover_at(&file, &place, Some(TACTICS_SOURCE), line, col, None)
        .map(|h| h.markdown)
        .unwrap_or_default()
}

/// A proof tactic's keyword shows what it does, from the one table (SW-5548).
#[test]
fn hover_on_a_tactic_keyword_says_what_it_does() {
    let hover = tactic_hover("rewrite Nat.mulOne", 2);
    assert!(
        hover.contains("Rewrites the goal with an equation"),
        "{hover}"
    );
    assert!(hover.contains("Guide: chapter 10"), "{hover}");
    let hover = tactic_hover("arithmetic", 3);
    assert!(hover.contains("linear arithmetic"), "{hover}");
    let hover = tactic_hover("rewrite repeatedly", 0);
    assert!(
        hover.contains("Rewrites the goal with an equation"),
        "{hover}"
    );
    // A name inside the tactic keeps its own hover (the hypothesis `h`).
    let hover = tactic_hover("then h", 5);
    assert!(hover.contains("local `h`"), "{hover}");
    assert!(!hover.contains("Rewrites the goal"), "{hover}");
}

/// A lemma named in a rewrite, in each form the rule list takes, is a
/// reference: it hovers with its statement and go-to-definition finds it,
/// and so does the hypothesis after `at` (SW-5557).
#[test]
fn a_lemma_in_a_rewrite_is_a_reference() {
    let file = answers(TACTICS_SOURCE);
    let place = Place::Program("demo.sw".into());
    assert!(file.diagnostics.is_empty(), "{:?}", file.diagnostics);
    for (needle, shift, name) in [
        ("rewrite Nat.mulOne", 10, "Nat.mulOne"),
        ("Nat.addComm a b", 3, "Nat.addComm"),
        ("<- Nat.addComm", 6, "Nat.addComm"),
        ("[List.appendNil]", 3, "List.appendNil"),
        ("Nat.addComm a b at h", 3, "Nat.addComm"),
        ("repeatedly [List.appendNil]", 14, "List.appendNil"),
        ("rewrite Nat.addComm a b\n", 10, "Nat.addComm"),
    ] {
        let (line, col) = at_text(TACTICS_SOURCE, needle, shift);
        let r = at::reference_at(&file, &place, line, col)
            .unwrap_or_else(|| panic!("no reference at `{needle}`"));
        assert!(r.name.ends_with(name), "{name}: {}", r.name);
        assert!(r.ty.is_some() || r.header.is_some(), "{name}: no type");
        let hover = at::hover_at(&file, &place, Some(TACTICS_SOURCE), line, col, None)
            .map(|h| h.markdown)
            .unwrap_or_default();
        assert!(hover.contains(name.rsplit('.').next().unwrap()), "{hover}");
    }
    let (line, col) = at_text(TACTICS_SOURCE, "at h then", 3);
    let r = at::reference_at(&file, &place, line, col).expect("a reference to h");
    assert_eq!(r.kind, "local");
}

/// `repeatedly`, `<-` and `at` have a line each inside a `rewrite`; a
/// variable named `at` is just that variable (SW-5548).
#[test]
fn hover_on_the_words_of_a_rewrite() {
    let hover = tactic_hover("at h then", 0);
    assert!(
        hover.contains("rewrites the hypothesis named after it instead of the goal"),
        "{hover}"
    );
    let hover = tactic_hover("repeatedly", 2);
    assert!(hover.contains("until none fits"), "{hover}");
    let hover = tactic_hover("<- Nat", 0);
    assert!(hover.contains("from right to left"), "{hover}");
    let hover = tactic_hover("at + 1", 0);
    assert!(!hover.contains("hypothesis named after it"), "{hover}");
    assert!(hover.contains("Nat"), "{hover}");
    let hover = tactic_hover("(at: Nat)", 1);
    assert!(!hover.contains("hypothesis named after it"), "{hover}");
}

/// Every keyword the lexer knows is a tactic with a hint, or is listed as
/// none, so a new tactic can't be missed (SW-5548).
#[test]
fn every_tactic_keyword_has_a_hint() {
    use stitchwort_driver::tactic_hover::{NOT_TACTICS, TACTICS};
    for word in stitchwort_syntax::keywords() {
        let hinted = TACTICS.iter().any(|t| t.word == *word);
        let excluded = NOT_TACTICS.contains(word);
        assert!(
            hinted != excluded,
            "`{word}` must be in exactly one of TACTICS and NOT_TACTICS (hinted: {hinted})"
        );
    }
    for tactic in TACTICS {
        assert!(
            stitchwort_syntax::keywords().contains(&tactic.word),
            "{}",
            tactic.word
        );
    }
}

/// A hover at a declaration's own name, in a namespace, writes a type
/// synonym and the declaration's own name as the file does (SW-5559):
/// `Program → Nat` and `def solvePart2`, not `Demo.Day.Program`.
#[test]
fn hover_at_a_declaration_writes_synonyms_and_its_own_name_short() {
    let source = "namespace Demo.Day

type Color = | Red | Blue

type Program = List Color

--| The distance.
def solvePart2 (program: Program): Nat := program.length
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "solvePart2", 1);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover
            .markdown
            .contains("def solvePart2 (program: Program): Nat"),
        "{}",
        hover.markdown
    );
    assert!(!hover.markdown.contains("Demo.Day."), "{}", hover.markdown);
}

/// The same for a function whose parameter has no name (SW-5559).
#[test]
fn hover_at_an_unnamed_parameter_function_writes_short_names() {
    let source = "namespace Demo.Day

import Std (List)

type Color = | Red | Blue

type Program = List Color

--| The distance.
def solvePart3: Program → Nat := List.length
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "solvePart3", 1);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover.markdown.contains("Program → Nat"),
        "{}",
        hover.markdown
    );
    assert!(
        hover.markdown.contains("def `solvePart3`"),
        "{}",
        hover.markdown
    );
    assert!(!hover.markdown.contains("Demo.Day."), "{}", hover.markdown);
}

/// A library function's hover shows its name as the file writes it
/// (`List.length` under `import Std (List)`, not `Std.List.length`), its
/// type and its documentation (SW-5577: the playground's test expected the
/// qualified name, which SW-5559 stopped printing).
#[test]
fn hover_on_a_library_function_shows_its_declaration() {
    let source = "import Std (List)

def lengths (xs: List Nat) : Nat := List.length xs
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "List.length xs", 6);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None).expect("a hover");
    assert!(
        hover
            .markdown
            .contains("def List.length [a: Type] (xs: List a): Nat"),
        "{}",
        hover.markdown
    );
    assert!(
        hover.markdown.contains("The number of elements"),
        "{}",
        hover.markdown
    );
}

/// The comparisons show what they call: the built-in order on `Nat` and
/// `Int`, `Ord`'s method on any other type; `>` and `>=` say they are `<`
/// and `<=` turned round (SW-5531).
#[test]
fn hover_on_a_comparison_shows_the_order_it_calls() {
    let hover = operator_hover("< b\n\ndef both", 0);
    assert!(hover.contains("Std.Nat.LessThan"), "{hover}");
    let hover = operator_hover("<= b", 0);
    assert!(hover.contains("Std.Nat.LessEq"), "{hover}");
    let hover = operator_hover("> b", 0);
    assert!(hover.contains("Std.Nat.LessThan"), "{hover}");
    assert!(hover.contains("written for `b < a`"), "{hover}");
    let hover = operator_hover(">= b", 0);
    assert!(hover.contains("Std.Nat.LessEq"), "{hover}");
    assert!(hover.contains("written for `b <= a`"), "{hover}");
    // `Text` has no built-in order: `Ord`'s method.
    let hover = operator_hover("< b\n\ndef words", 0);
    assert!(hover.contains("Std.Ord.lessThan"), "{hover}");
    let hover = operator_hover("Int): Prop := a <", 16);
    assert!(hover.contains("Std.Int.LessThan"), "{hover}");
}

/// `++` shows the append of the operands' type.
#[test]
fn hover_on_an_append_shows_the_append_of_its_type() {
    let hover = operator_hover("++ ys", 0);
    assert!(hover.contains("Std.List.append"), "{hover}");
    let hover = operator_hover("++ b", 0);
    assert!(hover.contains("Std.Text.append"), "{hover}");
}

/// `∪` and `∩` show the instance's function, as `++` shows its append
/// (SW-6077).
#[test]
fn hover_on_a_set_operator_shows_the_function_it_calls() {
    let hover = operator_hover("∪ b", 0);
    assert!(hover.contains("Std.Set.union"), "{hover}");
    let hover = operator_hover("∩ b", 0);
    assert!(hover.contains("Std.Set.intersect"), "{hover}");
}

/// An operator whose instance is found only after it is elaborated (a
/// literal's default type, here) shows the instance's function, not the
/// interface's method (SW-6097); `⊆` and `⊇` have no function, and say what
/// they mean.
#[test]
fn hover_on_late_operators_shows_what_they_call() {
    let hover = operator_hover("* 6", 0);
    assert!(hover.contains("def Std.Nat.mul"), "{hover}");
    let hover = operator_hover("+ x)", 0);
    assert!(hover.contains("def Std.Nat.add"), "{hover}");
    for needle in ["⊆ b", "⊆ b\n\ndef testSuper"] {
        let hover = operator_hover(needle, 0);
        assert!(hover.contains("every member of `a`"), "{hover}");
    }
    for needle in ["⊇ b", "⊇ b\n\ndef lateSum"] {
        let hover = operator_hover(needle, 0);
        assert!(hover.contains("`b ⊆ a`"), "{hover}");
    }
}

/// `|>` shows the function it applies, with its type.
#[test]
fn hover_on_a_pipe_shows_the_function_it_applies() {
    let hover = operator_hover("|> Std", 0);
    assert!(hover.contains("def Std.List.length"), "{hover}");
    assert!(hover.contains("first explicit argument"), "{hover}");
}

/// `|>` into a function that performs still shows the function it applies
/// (SW-5587): the effects path records the operator too.
#[test]
fn hover_on_a_pipe_into_a_performing_function_shows_the_function() {
    let source = "namespace Demo

import Std (Fail)

def parsed (t: Text): {Fail} Nat := t |> Std.Text.toNatOrFail
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "|> Std", 0);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None)
        .map(|h| h.markdown)
        .unwrap_or_default();
    assert!(hover.contains("def Std.Text.toNatOrFail"), "{hover}");
}

/// `|>` into a lambda on the effects path records its hover too: the
/// operator shows the function the pipe applies (SW-5604).
#[test]
fn hover_on_a_pipe_into_a_lambda_that_performs_shows_the_function() {
    let source = "namespace Demo

import Std (Fail)

def parsed (t: Text): {Fail} Nat := t |> (s => Std.Text.toNatOrFail s)
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let (line, col) = at_text(source, "|> (", 0);
    let hover = at::hover_at(&file, &place, Some(source), line, col, None)
        .map(|h| h.markdown)
        .unwrap_or_default();
    assert!(!hover.is_empty(), "no hover on the pipe");
}

const RATS: &str = "namespace Demo

import Std (Rat)

def half: Rat := 1 / 2
";

/// A numeral at `Rat` says its type is `Rat`, which is what tells `1 / 2`
/// A numeral at `Rat` says its type is `Rat`, which is what tells `1 / 2`
/// there from the `Nat` division, and `/` there is `Rat.div` (SW-6227).
#[test]
fn hover_on_a_rat_numeral_gives_its_type() {
    let file = answers(RATS);
    let place = Place::Program("demo.sw".into());
    let hover_over = |needle: &str, shift: usize, length: usize| {
        let (line, col) = at_text(RATS, needle, shift);
        let selection = [line, col, line, col + length as u32];
        at::hover_at(&file, &place, Some(RATS), line, col, Some(selection))
            .map(|h| h.markdown)
            .unwrap_or_default()
    };
    let numeral = hover_over("1 / 2", 0, 1);
    assert!(numeral.contains("Rat"), "{numeral}");
    let quotient = hover_over("1 / 2", 0, 5);
    assert!(quotient.contains("Rat"), "{quotient}");
}

/// A point hover, with no selection, on a numeral gives its type too
/// (SW-6275); one on a decimal numeral covers all of it.
#[test]
fn point_hover_on_a_numeral_gives_its_type() {
    let source = "namespace Demo

import Std (Rat)

def half: Rat := 1 / 2

def quarter: Rat := 0.25
";
    let file = answers(source);
    let place = Place::Program("demo.sw".into());
    let point = |needle: &str, shift: usize| {
        let (line, col) = at_text(source, needle, shift);
        at::hover_at(&file, &place, Some(source), line, col, None)
    };
    let numeral = point("1 / 2", 0).map(|h| h.markdown).unwrap_or_default();
    assert!(numeral.contains("Rat"), "{numeral}");
    let decimal = point("0.25", 2).expect("a hover on the decimal's fraction digits");
    assert!(decimal.markdown.contains("Rat"), "{}", decimal.markdown);
    assert_eq!(
        decimal.range[1] + 4,
        decimal.range[3],
        "{:?}",
        decimal.range
    );
}

/// A name written again in an arm's patterns is a use of the first, and
/// coloured as one; hover on it says that the two are compared (SW-5889).
#[test]
fn a_repeated_pattern_name_says_it_is_compared() {
    const REPEATS: &str = "\
def same: (Nat, Nat) → Bool
  | (a, a) => True
  | _ => False

def agree (left right: List Nat): Nat :=
  match left, right with
    | [x, ..rest],
      [x, .._] => x + rest.length
    | _, _ => 0
";
    let file = answers(REPEATS);
    let place = Place::Program("demo.sw".into());
    let hover = |needle: &str, shift: usize| {
        let (line, col) = at_text(REPEATS, needle, shift);
        at::hover_at(&file, &place, Some(REPEATS), line, col, None)
            .expect("a hover")
            .markdown
    };
    let again = hover("(a, a)", 4);
    assert!(again.starts_with("```stitchwort\nNat\n```"), "{again}");
    assert!(
        again.ends_with("compared with `a` (column 6): this arm matches only when they are equal"),
        "{again}"
    );
    assert!(
        hover("[x, .._] =>", 1).ends_with(
            "compared with `x` (line 7, column 8): this arm matches only when they are equal"
        ),
        "{}",
        hover("[x, .._] =>", 1)
    );
    // Neither the first, nor a use in the body.
    for (needle, shift) in [("(a, a)", 1), ("[x, ..rest]", 1), ("x + rest", 0)] {
        let shown = hover(needle, shift);
        assert!(!shown.contains("compared with"), "{needle}: {shown}");
    }
    let declared = |needle: &str, shift: usize| {
        let (line, start) = at_text(REPEATS, needle, shift);
        semantic_marks(&file, &file.outline, &place, REPEATS)
            .into_iter()
            .find(|m| (m.line, m.start) == (line, start))
            .map(|m| (TOKEN_TYPES[m.token_type as usize], m.modifiers != 0))
    };
    assert_eq!(declared("(a, a)", 1), Some(("variable", true)));
    assert_eq!(declared("(a, a)", 4), Some(("variable", false)));
}

/// The check of one theorem leaves out the others, whose errors an edit of its
/// proof can't change, and has the context asked for; a definition may be
/// computed with, so what is found in one alone isn't enough (SW-9245).
#[test]
fn the_check_of_a_theorem_leaves_out_the_others() {
    let text = "namespace Demo

def flip (b: Bool): Bool := not b

theorem wrong ∀ (b: Bool): flip b = b := byComputing

theorem twice ∀ (b: Bool): flip (flip b) = b := byComputing
";
    let line = |needle: &str| at_text(text, needle, 0).0;
    for (needle, proof) in [("theorem wrong", true), ("def flip", false)] {
        assert_eq!(at::in_theorem(text, line(needle)), proof, "{needle}");
    }
    let (line, at) = (
        line("theorem twice"),
        at_text(text, "flip (flip b) = b := ", 21),
    );
    with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        let lines = |found: &at::FileCheck| -> Vec<_> {
            (found.found.iter())
                .filter(|f| f.severity == Severity::Error)
                .map(|f| f.line)
                .collect()
        };
        let whole = session.check_file_at_text("demo.sw", text, Some(at));
        assert_eq!(lines(&whole), [Some(4), Some(6)]);
        let mut session = Session::navigable_for_stack(STACK);
        let one = session.check_declaration_at_text("demo.sw", text, line, Some(at));
        assert_eq!(lines(&one), [Some(6)]);
        let names = |found: &at::FileCheck| -> Vec<String> {
            (found.context.iter().flat_map(|c| &c.locals))
                .map(|l| l.name.clone())
                .collect()
        };
        assert_eq!(names(&one), ["b"]);
        assert_eq!(names(&one), names(&whole));
    });
}
