//! The parser on its own.

use super::*;
use crate::SourceMap;
use crate::lexer::lex;

/// A parser over `text`'s tokens, recording marks.
fn with_parser<T>(text: &str, run: impl FnOnce(&mut Parser<'_>) -> T) -> T {
    let file = SourceMap::new().next_id();
    let tokens = lex(file, text).unwrap();
    let mut parser = Parser::new(&tokens, text, file, StackLimit::from_here(DEFAULT_STACK));
    run(&mut parser)
}

/// `recover_to` puts back every mode, and leaves the position and the
/// finished marks.
#[test]
fn recover_to_restores_the_modes() {
    with_parser("a + b * c", |parser| {
        parser.modes.limit = Some(2);
        let snapshot = parser.snapshot();
        parser.modes = Modes {
            in_list: true,
            limit: Some(4),
            allow: Some(1),
            calc_steps: Some(CalcSteps::At {
                column: 4,
                depth: 1,
            }),
            rewrite_rule: Some(1),
            guard_start: Some(2),
            rewrite_at: true,
            let_value: Some(0),
            item_start: Some(1),
            guard_item_start: None,
            recover: true,
            section_head: Some(1),
            section_closed: Some(1),
            block_line: Some(2),
        };
        parser.pos = 3;
        parser.record(2, NodeKind::App);
        parser.recover_to(snapshot);
        assert_eq!(
            format!("{:?}", parser.modes),
            format!("{:?}", snapshot.modes)
        );
        assert_eq!(parser.modes.limit, Some(2));
        assert_eq!(parser.pos, 3);
        assert_eq!(parser.marks.len(), 1);
    });
}

/// An error recovered from fails the entry points that give one error
/// as if it had unwound, ahead of one that did.
#[test]
fn strict_fails_on_an_error_recovered_from() {
    with_parser("a b", |parser| {
        assert!(parser.strict(Ok(())).is_ok());
        parser.report(RecoveryPoint::Body, error(parser.here(), "first"));
        parser.report(RecoveryPoint::Body, error(parser.here(), "second"));
        let unwound: Result<()> = Err(Box::new(error(parser.here(), "unwound")));
        let failed = parser.strict(unwound).unwrap_err();
        assert_eq!(failed.message, "first");
        let failed = parser.strict(Ok(())).unwrap_err();
        assert_eq!(failed.message, "second");
        assert!(parser.strict(Ok(())).is_ok());
    });
}

/// The tree of the first declaration in `text`, in brackets: each node as
/// its kind and its children, each token as its source text, so
/// `(Binary a + (Binary b * c))` is `a + b * c`. Grammar tests compare these:
/// they pin how the parser groups tokens, which the lowering's tests don't.
fn sexp(text: &str) -> String {
    use crate::tree::Element;
    fn go(node: crate::tree::Node<'_>, text: &str, out: &mut String) {
        out.push('(');
        out.push_str(&format!("{:?}", node.kind()));
        for child in node.children() {
            out.push(' ');
            match child {
                Element::Node(n) => go(n, text, out),
                Element::Leaf(leaf) => out.push_str(&text[leaf.text_range()]),
            }
        }
        out.push(')');
    }
    let file = SourceMap::new().next_id();
    let tree = parse_tree(file, text, DEFAULT_STACK);
    let mut out = String::new();
    go(tree.decls().next().expect("a declaration"), text, &mut out);
    out
}

/// `*` binds tighter than `+`, which binds tighter than `=`.
#[test]
fn binary_operators_group_by_precedence() {
    assert_eq!(
        sexp("def f: Nat := a + b * c = d"),
        "(Def def f (ResultType : Nat) (Body := (Binary (Binary a + (Binary b * c)) = d)))"
    );
}

#[test]
fn or_is_looser_than_and_and_both_associate_right() {
    assert_eq!(
        sexp("def f: Bool := a || b && c"),
        "(Def def f (ResultType : Bool) (Body := (Binary a || (Binary b && c))))"
    );
    assert_eq!(
        sexp("def f: Bool := a && b && c"),
        "(Def def f (ResultType : Bool) (Body := (Binary a && (Binary b && c))))"
    );
}

#[test]
fn arrows_associate_right_and_iff_sits_between_arrow_and_or() {
    assert_eq!(
        sexp("def f: Prop := a && b -> c -> d"),
        "(Def def f (ResultType : Prop) (Body := (Arrow (Binary a && b) -> (Arrow c -> d))))"
    );
    assert_eq!(
        sexp("def f: Prop := p <-> q && r"),
        "(Def def f (ResultType : Prop) (Body := (Iff p <-> (Binary q && r))))"
    );
    assert_eq!(
        sexp("def f: Nat := a ≤ b ∧ b ≤ c → d"),
        "(Def def f (ResultType : Nat) (Body := (Arrow (Binary (Binary a ≤ b) ∧ (Binary b ≤ c)) → d)))"
    );
}

#[test]
fn a_comparison_chain_is_one_node() {
    assert_eq!(
        sexp("def f: Bool := a <= b < c"),
        "(Def def f (ResultType : Bool) (Body := (Chain a <= b < c)))"
    );
}

#[test]
fn subset_is_a_comparison_that_does_not_chain() {
    // D3930: looser than `++`, tighter than `∧`.
    assert_eq!(
        sexp("def f: Prop := a ++ b ⊆ c ∧ c ⊇ d"),
        "(Def def f (ResultType : Prop) (Body := (Binary (Binary (Binary a ++ b) ⊆ c) ∧ (Binary c ⊇ d))))"
    );
    for chained in ["a ⊆ b ⊆ c", "a ⊆ b = c", "a < b ⊆ c", "a ≤ b < c ⊇ d"] {
        let file = SourceMap::new().next_id();
        let errors = parse_module(file, &format!("def f: Prop := {chained}\n"))
            .expect_err("a chain with `⊆` is refused");
        assert_eq!(errors[0].code, "E-COMPARISON-CHAIN", "{chained}");
    }
}

/// The code and message of the error for `def f: Nat := body`.
fn body_error(body: &str) -> (&'static str, String) {
    let file = SourceMap::new().next_id();
    let errors =
        parse_module(file, &format!("def f: Nat := {body}\n")).expect_err("the body is refused");
    (errors[0].code, errors[0].message.clone())
}

#[test]
fn membership_and_negation_beside_subset_say_what_is_wrong() {
    for chained in ["x ∈ a ⊆ b", "x !in a ⊇ b", "x ∈ a < b", "x in a in b"] {
        assert_eq!(body_error(chained).0, "E-COMPARISON-CHAIN", "{chained}");
    }
    for negated in ["¬ a ⊆ b", "!a ⊇ b"] {
        let (code, message) = body_error(negated);
        assert_eq!(code, "E-PARSE", "{negated}");
        assert!(message.contains("applies to the left side"), "{message}");
    }
}

/// The advice of the error for `def f: Nat := body`, by its last notes.
fn body_notes(body: &str) -> Vec<String> {
    let file = SourceMap::new().next_id();
    let errors =
        parse_module(file, &format!("def f: Nat := {body}\n")).expect_err("the body is refused");
    errors[0].notes.clone()
}

/// A `rewrite` in a record's field reads the comma after it as one between
/// its rules, and the advice brackets what was meant as the field.
#[test]
fn a_field_read_as_a_rewrites_rule_says_so() {
    for (body, brackets) in [
        ("{ a = rewrite p, b = 1 }", "`(rewrite p)`"),
        ("{ a = rewrite p, <- q x, b = 1 }", "`(rewrite p, <- q x)`"),
        ("{ r | a = x => rewrite p, b = 1 }", "`(rewrite p)`"),
        ("{ a = rewrite p then rewrite q, b = 1 }", "`(rewrite q)`"),
        ("{ a = rewrite p,\n    b = 1 }", "`(rewrite p)`"),
    ] {
        let message = body_error(body).1;
        assert!(message.starts_with("`b` is read as another rule"), "{body}");
        assert!(body_notes(body)[0].ends_with(brackets), "{body}");
    }
    // Not where no field was meant.
    for body in ["rewrite p, b = 1", "{ a = (rewrite p, b = 1) }"] {
        assert!(body_error(body).1.starts_with("expected "), "{body}");
    }
}

/// A rule after a `rewrite`'s target gets one message, inside brackets as
/// outside them, where the comma is first read as the bracket's.
#[test]
fn a_rule_after_a_rewrites_target_says_so_in_brackets_too() {
    for body in [
        "rewrite p at a, b then t",
        "{ x = rewrite p at a, b then t }",
        "{ x = rewrite p at a, b.c then t }",
        "{ x = rewrite p at a, q b then t, y = 1 }",
        "{ x = rewrite p, q at a, b then t }",
        "[rewrite p at a, b then t]",
        "[rewrite p at a, q (f b), c then t]",
        "[rewrite p at a, <- q then t]",
        "(rewrite p at a, b then t)",
        "(1, x => rewrite p at a, b then t)",
        "f (rewrite repeatedly [p, q] at a, b then t)",
        "(rewrite p at a,\n    b then t)",
    ] {
        let message = body_error(body).1;
        assert!(
            message.starts_with("a `rewrite`'s rules all come before `at`"),
            "{body}: {message}"
        );
    }
    // Not where the comma may be the bracket's, or the `then` another's.
    for body in [
        "{ x = rewrite p at a, y = b then t }",
        "{ x = rewrite p at a, b, y = c then t }",
        "[rewrite p at a, if b then t]",
        "[rewrite p at a, rewrite q at b then t then u]",
        "[(rewrite p at a), b then t]",
        "(rewrite p at a, b] then t)",
        "(rewrite p at a, b c: d)",
        "[(rewrite p at a, b), c then t]",
        "if (rewrite p at a, b then t else u",
        "if [(rewrite p at a, b then t] else u",
    ] {
        let message = body_error(body).1;
        assert!(!message.contains("before `at`"), "{body}: {message}");
    }
    // A `rewrite` with a target and no `then` is an item like another.
    for body in ["(rewrite p at a, b)", "[rewrite p at a, b]"] {
        let file = SourceMap::new().next_id();
        assert!(
            parse_module(file, &format!("def f: Nat := {body}\n")).is_ok(),
            "{body}"
        );
    }
}

/// A parameter isn't written as a bounded `∀` is, though `search` shows it so.
#[test]
fn a_parameter_that_is_a_member_says_how_it_is_written() {
    for text in [
        "theorem t (xs: List Nat) (x ∈ xs): x = x := p\n",
        "theorem t ∀ (xs: List Nat) (x in xs): x = x := p\n",
    ] {
        let file = SourceMap::new().next_id();
        let error = parse_module(file, text).expect_err(text).remove(0);
        assert_eq!(error.message, "a parameter needs a type", "{text}");
        assert!(error.notes[0].contains("`(isIn: x ∈ …)`"), "{error:?}");
    }
}

/// `cases` takes names, and what is written after it when that is an
/// expression is put in the advice.
#[test]
fn a_cases_of_an_expression_says_what_splits_one() {
    for (body, written, named) in [
        ("{ a = cases r.x == y then t }", "r.x == y", true),
        ("cases r.x == y then t", "r.x == y", true),
        ("cases x == y then t", "x == y", true),
        ("cases f x then t", "f x", true),
        ("cases (x == y) then t", "(x == y)", true),
        ("cases z, r.x then t", "r.x", true),
        // One value in brackets, as a list of names is written elsewhere.
        ("cases [f x] then t", "f x", true),
        ("cases [f [x, y]] then t", "f [x, y]", true),
        ("cases [f x, y] then t", "[f x, y]", true),
        ("cases [..xs] then t", "[..xs]", true),
        ("cases r.x", "r.x", false),
        ("cases r.x, y then t", "r.x", false),
    ] {
        assert!(body_error(body).1.starts_with("`cases` splits"), "{body}");
        let notes = body_notes(body);
        let arms = format!("`match same: {written} with`");
        assert!(notes[0].starts_with(&arms), "{body}: {notes:?}");
        let name = format!("`let value := {written}`");
        assert_eq!(notes.len(), 1 + usize::from(named), "{body}: {notes:?}");
        assert!(!named || notes[1].contains(&name), "{body}: {notes:?}");
    }
    // An error after a `cases` that has only names is as before.
    for body in ["{ a = cases x ] }", "f (cases x, y z)", "(cases x"] {
        assert!(body_error(body).1.starts_with("expected "), "{body}");
    }
}

#[test]
fn a_row_outside_a_result_type_says_it_is_read_as_a_record() {
    for row in [
        "a => {Partial} a",
        "a => ({Fail, Partial} a)",
        "{Parse Char} Nat",
    ] {
        assert_eq!(body_error(row).1, ROW_AS_RECORD, "{row}");
    }
    // As a type's argument it is called a row.
    for row in [
        "f (x: Routes {State Nat}) := x",
        "f (x: Routes {Fail, Partial}) := x",
    ] {
        assert_eq!(
            body_error(row).1,
            "a row of abilities can't be a type's argument",
            "{row}"
        );
    }
    // A record update left without its `|` keeps its own message.
    assert_eq!(
        body_error("{ P }").1,
        "expected `|` and the fields to update, but found `}`"
    );
}

#[test]
fn union_and_intersect_sit_between_append_and_plus() {
    // D3931: `∩` tighter than `∪`, both left-associative, tighter than
    // `++` and `∈`, looser than `+`.
    assert_eq!(
        sexp("def f: Prop := x ∈ a ∪ b ∩ c ∪ d ++ e ∩ f + g"),
        "(Def def f (ResultType : Prop) (Body := (Membership x ∈ (Binary (Binary (Binary a ∪ (Binary b ∩ c)) ∪ d) ++ (Binary e ∩ (Binary f + g))))))"
    );
    assert_eq!(
        sexp("def f: Prop := a ∪ b ⊆ c ∩ d ∧ (∪ e) = (f ∩)"),
        "(Def def f (ResultType : Prop) (Body := (Binary (Binary (Binary a ∪ b) ⊆ (Binary c ∩ d)) ∧ (Binary (OperatorSection ( ∪ e )) = (OperatorSection ( f ∩ ))))))"
    );
}

#[test]
fn pipes_associate_left() {
    assert_eq!(
        sexp("def f: Nat := xs |> f |> g"),
        "(Def def f (ResultType : Nat) (Body := (Pipe (Pipe xs |> f) |> g)))"
    );
}

#[test]
fn an_application_takes_dotted_and_bracketed_arguments() {
    assert_eq!(
        sexp("def f: Nat := f x.y (g z) w"),
        "(Def def f (ResultType : Nat) (Body := (App f (FieldAccess x . y) (Paren ( (App g z) )) w)))"
    );
}

#[test]
fn prefix_minus_and_bang_apply_to_one_operand_or_argument() {
    assert_eq!(
        sexp("def f: Int := -x.abs + 1"),
        "(Def def f (ResultType : Int) (Body := (Binary (Prefix - (FieldAccess x . abs)) + 1)))"
    );
    assert_eq!(
        sexp("def f: Int := f -x"),
        "(Def def f (ResultType : Int) (Body := (App f (Prefix - x))))"
    );
    assert_eq!(
        sexp("def f: Bool := !xs.isEmpty"),
        "(Def def f (ResultType : Bool) (Body := (Prefix ! (FieldAccess xs . isEmpty))))"
    );
    assert_eq!(
        sexp("def f: Nat := f !x"),
        "(Def def f (ResultType : Nat) (Body := (App f (Prefix ! x))))"
    );
}

/// `¬∀ x => P x ∧ Q x` is `¬(∀ x => P x ∧ Q x)`, as in Lean: the
/// quantifier after `¬` takes the rest of the expression (SW-6252).
#[test]
fn not_takes_a_quantifier_that_extends_to_the_right() {
    assert_eq!(
        sexp("def f: Prop := ¬∀ x => p x ∧ q x"),
        "(Def def f (ResultType : Prop) (Body := (Prefix ¬ (Forall ∀ x => (Binary (App p x) ∧ (App q x))))))"
    );
    assert_eq!(
        sexp("def f: Prop := a ∧ ¬∃ (n: Nat) => n = 0"),
        "(Def def f (ResultType : Prop) (Body := (Binary a ∧ (Prefix ¬ (Exists ∃ (LambdaParam ( n : Nat )) => (Binary n = 0))))))"
    );
    assert_eq!(
        sexp("def f: Prop := (¬∀ x => p x) ∧ q"),
        "(Def def f (ResultType : Prop) (Body := (Binary (Paren ( (Prefix ¬ (Forall ∀ x => (App p x))) )) ∧ q)))"
    );
    assert_eq!(
        sexp("def f: Prop := ¬¬∀ x => p x"),
        "(Def def f (ResultType : Prop) (Body := (Prefix ¬ (Prefix ¬ (Forall ∀ x => (App p x))))))"
    );
}

#[test]
fn an_else_takes_the_closest_if() {
    assert_eq!(
        sexp("def f: Nat := if c then 1 else if d then 2 else 3"),
        "(Def def f (ResultType : Nat) (Body := (If if c then 1 else (If if d then 2 else 3))))"
    );
}

#[test]
fn lambdas_and_sections() {
    assert_eq!(
        sexp("def f: Nat := x y => x + y"),
        "(Def def f (ResultType : Nat) (Body := (Lambda x y => (Binary x + y))))"
    );
    assert_eq!(
        sexp("def f: Nat := (a, b) => a"),
        "(Def def f (ResultType : Nat) (Body := (Lambda (PatternTuple ( a , b )) => a)))"
    );
    assert_eq!(
        sexp("def f: Nat := xs.map (.double)"),
        "(Def def f (ResultType : Nat) (Body := (App (FieldAccess xs . map) (Paren ( (Section (FieldAccess . double)) )))))"
    );
    assert_eq!(
        sexp("def f: Nat := xs |> .map f"),
        "(Def def f (ResultType : Nat) (Body := (Pipe xs |> (Section (App (FieldAccess . map) f)))))"
    );
}

#[test]
fn tuples_lists_and_spreads() {
    assert_eq!(
        sexp("def f: Nat := (1, 2)"),
        "(Def def f (ResultType : Nat) (Body := (Tuple ( 1 , 2 ))))"
    );
    assert_eq!(
        sexp("def f: Nat := [1, ..xs]"),
        "(Def def f (ResultType : Nat) (Body := (List [ 1 , (Spread .. xs) ])))"
    );
}

#[test]
fn blocks_and_lets() {
    assert_eq!(
        sexp("def f: Nat :=\n  let y := 1\n  y + 2"),
        "(Def def f (ResultType : Nat) (Body := (Block (Let let y := 1) (Binary y + 2))))"
    );
    assert_eq!(
        sexp("def f: Nat := let (a, b) := e; a"),
        "(Def def f (ResultType : Nat) (Body := (LetExpr (Let let (PatternTuple ( a , b )) := e) ; a)))"
    );
}

#[test]
fn match_has_a_scrutinee_and_arms() {
    assert_eq!(
        sexp("def f: Nat := match n with\n  | 0 => a\n  | Succ m => b"),
        "(Def def f (ResultType : Nat) (Body := (Match match (Scrutinee n) with (Arm | 0 => a) (Arm | (PatternCtor Succ m) => b))))"
    );
    assert_eq!(
        sexp("def f: Nat := match o with | Some x | None => 0"),
        "(Def def f (ResultType : Nat) (Body := (Match match (Scrutinee o) with (Arm | (PatternOr (PatternCtor Some x) | None) => 0))))"
    );
}

#[test]
fn a_definition_with_arms_has_no_body() {
    assert_eq!(
        sexp("def f : Nat -> Nat\n  | 0 => 1\n  | Succ m => m"),
        "(Def def f (ResultType : (Arrow Nat -> Nat)) (Arms (Arm | 0 => 1) (Arm | (PatternCtor Succ m) => m)))"
    );
}

#[test]
fn a_header_has_its_parameters_result_type_and_body() {
    assert_eq!(
        sexp("def f (x: Nat) [n: Nat]: Nat := x"),
        "(Def def f (Param ( x : Nat )) (Param [ n : Nat ]) (ResultType : Nat) (Body := x))"
    );
    assert_eq!(
        sexp("theorem t (a: Nat): a = a := byComputing"),
        "(Theorem theorem t (Param ( a : Nat )) (ResultType : (Binary a = a)) (Body := byComputing))"
    );
}

#[test]
fn new_types() {
    assert_eq!(
        sexp("type GuardId = new Nat"),
        "(NewType type GuardId = new (Body Nat))"
    );
    assert_eq!(
        sexp("type Tagged (a: Type) = new (List a) with literals"),
        "(NewType type Tagged (Binder ( a : Type )) = new (Body (Paren ( (App List a) ))) with literals)"
    );
    assert_eq!(
        sexp("type Metres = new Int with literals, arithmetic"),
        "(NewType type Metres = new (Body Int) with literals , arithmetic)"
    );
    assert_eq!(
        sexp("type Km = new Float with arithmetic, literals"),
        "(NewType type Km = new (Body Float) with arithmetic , literals)"
    );
    // `new` is a name anywhere else.
    assert_eq!(sexp("type T = new"), "(TypeSynonym type T (Body = new))");
}

#[test]
fn data_types_records_and_abilities() {
    assert_eq!(
        sexp("type T = | A | B (x: Nat)"),
        "(DataType type T = (Constructor | A) (Constructor | B (Binder ( x : Nat ))))"
    );
    assert_eq!(
        sexp("type R = { kind: Text, size: Nat }"),
        "(RecordType type R = (Fields { (Field kind : Text) , (Field size : Nat) }))"
    );
    assert_eq!(
        sexp("ability State (s : Type) where\n  get : () -> {State s} s"),
        "(Ability ability State (Binder ( s : Type )) where (AbilityOp get : (Arrow (Unit ( )) -> (Effect (Row { (App State s) }) s))))"
    );
}

#[test]
fn function_types_and_forall() {
    assert_eq!(
        sexp("def f: Nat := (x: Nat) -> Nat"),
        "(Def def f (ResultType : Nat) (Body := (FunctionType (Binder ( x : Nat )) -> Nat)))"
    );
    assert_eq!(
        sexp("def f: Prop := forall (a b: Nat) [c: Nat] => a + b = c -> p"),
        "(Def def f (ResultType : Prop) (Body := (Forall forall (LambdaParam ( a b : Nat )) (LambdaParam [ c : Nat ]) => (Arrow (Binary (Binary a + b) = c) -> p))))"
    );
}

#[test]
fn membership_and_constructor_fields() {
    assert_eq!(
        sexp("def f: Nat := a in xs"),
        "(Def def f (ResultType : Nat) (Body := (Membership a in xs)))"
    );
    assert_eq!(
        sexp("def f: Nat := C { x = 1, y }"),
        "(Def def f (ResultType : Nat) (Body := (CtorFields C (Record { (RecordField x = 1) , y }))))"
    );
}

#[test]
fn calc_and_rewrite() {
    assert_eq!(
        sexp("def f: Nat := calc\n  a\n  _ = b := h\n  _ = c := h2"),
        "(Def def f (ResultType : Nat) (Body := (Calc calc a (CalcStep _ = b := h) (CalcStep _ = c := h2))))"
    );
    assert_eq!(
        sexp("def f: Nat := rewrite h then x"),
        "(Def def f (ResultType : Nat) (Body := (Rewrite rewrite (RewriteRule h) then x)))"
    );
}

#[test]
fn namespace_and_import_lines() {
    assert_eq!(sexp("namespace A.B"), "(Namespace namespace A.B)");
    assert_eq!(
        sexp("import List (map, filter as f)"),
        "(Import import List ( (ImportItem map) , (ImportItem filter as f) ))"
    );
}

#[test]
fn attributes_belong_to_their_declaration() {
    assert_eq!(
        sexp("@[simp] theorem t: a = a := byComputing"),
        "(Theorem (Attributes @ [ (Attribute simp) ]) theorem t (ResultType : (Binary a = a)) (Body := byComputing))"
    );
}

#[test]
fn a_missing_operand_leaves_a_short_node() {
    assert_eq!(
        sexp("def f (x: Nat): Nat := x +"),
        "(Def def f (Param ( x : Nat )) (ResultType : Nat) (Body := (Binary x +)))"
    );
}

#[test]
fn an_error_keeps_what_finished_before_it() {
    assert_eq!(
        sexp("def f: Nat := xs.map (. + 1)"),
        "(Def def f (ResultType : Nat) (Body := (Error (FieldAccess xs . map) ( . + 1 ))))"
    );
}

/// A declaration in a file stops at the end of the declaration, since more
/// may follow; a lone expression stops at the end of its input.
#[test]
fn a_declaration_and_an_expression_name_their_end_differently() {
    let file = SourceMap::new().next_id();
    let expression = parse_expression(file, "1 +").unwrap_err();
    assert!(
        expression.message.contains("the end of the input"),
        "{}",
        expression.message
    );
    let (_, errors) = parse_module_recovering(file, "def f: Nat := 1 +\n", DEFAULT_STACK);
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert!(
        errors[0].message.contains("the end of the declaration"),
        "{}",
        errors[0].message
    );
}

/// The labels of the one syntax error in `text`: the source at each, and what
/// it says.
fn labels_of(text: &str) -> Vec<(&str, String)> {
    let file = SourceMap::new().next_id();
    let (_, errors) = parse_module_recovering(file, text, DEFAULT_STACK);
    assert_eq!(errors.len(), 1, "{errors:#?}");
    (errors[0].labels.iter())
        .map(|label| {
            let at = label.span.start as usize..label.span.end as usize;
            (&text[at], label.message.clone())
        })
        .collect()
}

/// The innermost bracket that nothing closes has a label, and one that is
/// closed further on has none (SW-3543).
#[test]
fn an_unclosed_bracket_has_a_label() {
    let open = |bracket: &'static str| (bracket, format!("this `{bracket}` is still open"));
    let here = |at: &'static str| (at, "here".to_string());
    assert_eq!(labels_of("def f: Nat := g (n + 1\n"), [here(""), open("(")]);
    assert_eq!(
        labels_of("def f: Nat := g (h [(1), 2\n"),
        [here(""), open("[")]
    );
    assert_eq!(
        labels_of("def f: Nat :=\n  let y := g { a = 1\n  y\n"),
        [here("y"), open("{")]
    );
    assert_eq!(labels_of("def f: Nat := g (a) +\n"), [here("")]);
}

/// `::` is one thing to its reader (SW-3544).
#[test]
fn two_colons_are_reported_together() {
    assert_eq!(
        labels_of("def f: List Nat := x :: xs\n"),
        [("::", "here".to_string())]
    );
}

/// A file whose first token is a column-0 `:=` is an error, and the
/// declarations after it still parse (SW-1918, review F11).
#[test]
fn a_file_starting_with_colon_eq_is_an_error() {
    let file = SourceMap::new().next_id();
    let (module, errors) = parse_module_recovering(file, ":= 1\ndef f: Nat := 0\n", DEFAULT_STACK);
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert_eq!(errors[0].code, "E-PARSE");
    assert_eq!(errors[0].message, "a declaration can't start with `:=`");
    assert!(!module.decls.is_empty(), "{:#?}", module.decls);
}

/// The expression table is loosest-binding first, so the prefix operators
/// come before application, and a pattern row isn't in it (SW-1918, review
/// F17). The layout section says how a numeral before `'` reads.
#[test]
fn the_syntax_doc_expression_table_is_loosest_first() {
    let docs = include_str!("../../../../docs/syntax.md");
    let expressions = docs
        .split("## Expressions")
        .nth(1)
        .expect("the expressions section")
        .split("\n## ")
        .next()
        .unwrap();
    let application = expressions
        .find("| `f a b` |")
        .expect("the application row");
    let prefix = expressions.find("| `!a` |").expect("the prefix not row");
    assert!(
        prefix < application,
        "`!a` binds looser than application, so its row comes first"
    );
    assert!(
        !expressions.contains("| `(-k)` |"),
        "`(-k)` is a pattern, so it isn't an expression-table row"
    );
    let layout = docs
        .split("## Layout")
        .nth(1)
        .expect("the layout section")
        .split("\n## ")
        .next()
        .unwrap();
    assert!(
        layout.contains("A numeral ends before a `'`"),
        "the layout section says how a numeral before `'` reads"
    );
}

/// A row starting the line after an arrow is a row wherever the line
/// starts, also at the block's own column, where the line continues the
/// arrow's (SW-3582); it used to read as a record applied to the type.
#[test]
fn a_row_on_the_line_after_its_arrow_is_a_row() {
    let row = "(Arrow (Unit ( )) → (Effect (Row { e }) a))";
    for text in [
        "def f: () → {e} a := x",
        "def f:\n  () →\n  {e} a := x",
        "def f:\n  () →\n    {e} a := x",
    ] {
        assert_eq!(
            sexp(text),
            format!("(Def def f (ResultType : {row}) (Body := x))"),
            "{text:?}"
        );
    }
    assert_eq!(
        sexp("def f (t:\n () →\n {e} a): Unit := ()"),
        format!("(Def def f (Param ( t : {row} )) (ResultType : Unit) (Body := (Unit ( ))))")
    );
}

/// An operator's spelling is what the source wrote, not its token's byte
/// length: `∉` and `!in` are both three bytes, and so are `↔` and `<->`
/// (SW-5400). Each pair here is the ASCII spelling and its Unicode alias
/// (D1200), which lex to the same token.
#[test]
fn spelled_tells_operator_spellings_apart_by_source_text() {
    let cases = [
        ("a !in xs", 1, "`!in`"),
        ("a ∉ xs", 1, "`∉`"),
        ("a in xs", 1, "`in`"),
        ("a ∈ xs", 1, "`∈`"),
        ("a -> b", 1, "`->`"),
        ("a → b", 1, "`→`"),
        ("a <-> b", 1, "`<->`"),
        ("a ↔ b", 1, "`↔`"),
        ("a && b", 1, "`&&`"),
        ("a ∧ b", 1, "`∧`"),
        ("a || b", 1, "`||`"),
        ("a ∨ b", 1, "`∨`"),
        ("a <= b", 1, "`<=`"),
        ("a ≤ b", 1, "`≤`"),
        ("a >= b", 1, "`>=`"),
        ("a ≥ b", 1, "`≥`"),
        ("a != b", 1, "`!=`"),
        ("a ≠ b", 1, "`≠`"),
        ("!a", 0, "`!`"),
        ("¬a", 0, "`¬`"),
        ("exists (x: Nat) => p", 0, "`exists`"),
        ("∃ (x: Nat) => p", 0, "`∃`"),
        ("forall (x: Nat) => p", 0, "`forall`"),
        ("∀ (x: Nat) => p", 0, "`∀`"),
        ("rewrite h ← t", 2, "`←`"),
    ];
    for (text, index, expected) in cases {
        with_parser(text, |parser| {
            assert_eq!(parser.spelled(&parser.tokens[index]), expected, "{text:?}");
        });
    }
}

/// A span the source doesn't cover, as a parser over a fragment whose tokens
/// came from a larger file could have, falls back to the token's description
/// instead of panicking (SW-5400).
#[test]
fn spelled_falls_back_to_describe_for_a_span_it_cannot_read() {
    with_parser("a ∉ xs", |parser| {
        // Past the end of the source.
        let mut token = parser.tokens[1].clone();
        token.span = Span::new(parser.file, 100, 103);
        assert_eq!(parser.spelled(&token), "`!in`");
        assert_eq!(parser.spelled(&token), describe(&token.tok));

        // Off a character boundary: the second byte of `∉`.
        let mut token = parser.tokens[1].clone();
        token.span = Span::new(parser.file, 2, 3);
        assert_eq!(parser.spelled(&token), "`!in`");
    });
}

/// `byWalking` at the end of the file used to bump past the last token
/// looking for its list of facts (the formatter fuzzer's seed 0x9e3779b97f4a7c15).
#[test]
fn a_by_walking_without_its_list_is_an_error() {
    for text in ["theorem e:(()):=byWalking", "theorem e:(()):=byWalking x"] {
        let file = SourceMap::new().add("input.sw", text);
        let error = crate::parse_module(file, text).expect_err(text);
        assert!(
            error.iter().any(|d| d.message.contains("expected `[`")),
            "{text:?}: {error:?}"
        );
    }
}

/// The chaining error names the spelling the source used (SW-1606).
#[test]
fn an_iff_that_chains_is_named_as_written() {
    for (text, spelling) in [("a <-> b <-> c", "`<->`"), ("a ↔ b ↔ c", "`↔`")] {
        let source = format!("def t: Prop := {text}\n");
        let file = SourceMap::new().add("input.sw", &source);
        let error = crate::parse_module(file, &source).expect_err(text);
        assert!(
            error
                .iter()
                .any(|d| d.message == format!("{spelling} doesn't chain")),
            "{text:?}: {error:?}"
        );
    }
}
