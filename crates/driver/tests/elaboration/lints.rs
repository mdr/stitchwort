//! The clause-lambda lints (docs/proposals/lint.md, stage L0): where they
//! fire, that their fixes keep every hash (they write the same term), and
//! what a project's `lint:` levels make of them.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use stitchwort_core::DefId;
use stitchwort_core::hash::def_hash;
use stitchwort_driver::at::offset_at;
use stitchwort_driver::driver::Session;
use stitchwort_driver::fixes::{FixKind, fixes_of};
use stitchwort_driver::project::{DiskFiles, Target};
use stitchwort_syntax::{Diagnostic, Severity};

fn example(name: &str) -> (String, String) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../examples/accept/{name}"));
    let text = std::fs::read_to_string(&path).unwrap();
    (path.display().to_string(), text)
}

/// The session for `text`, which must check.
fn checked(name: &str, text: &str) -> Session {
    let mut session = Session::with_test_library();
    if let Err(errors) = session.load(name, text) {
        panic!("{name}: {errors:#?}");
    }
    session
}

fn lints(session: &Session) -> Vec<&Diagnostic> {
    (session.warnings.iter())
        .filter(|d| d.code.starts_with("L-"))
        .collect()
}

/// The hash of each definition `text` declares (`def name …` at the start
/// of a line), by its path. Only the program's own: which library definitions
/// are loaded depends on what else it uses.
fn hashes(session: &Session, text: &str) -> BTreeMap<String, String> {
    let names: Vec<&str> = (text.lines())
        .filter_map(|l| l.strip_prefix("def "))
        .filter_map(|l| l.split([' ', ':', '(']).next())
        .collect();
    let g = &session.elab.ev();
    let _op = g
        .machine
        .budget
        .operation(stitchwort_core::Limits::default());
    let found: BTreeMap<String, String> = (0..g.env.defs().len())
        .filter(|&i| {
            let path = g.env.defs()[i].path();
            names
                .iter()
                .any(|n| &**path == *n || path.strip_prefix("Main.") == Some(*n))
        })
        .map(|i| {
            let hash = def_hash(g, DefId(i)).unwrap().unwrap().hex();
            (g.env.defs()[i].path().to_string(), hash)
        })
        .collect();
    assert!(found.len() >= names.len(), "{names:?} {found:?}");
    found
}

#[test]
fn clause_lambda_fixes_keep_every_hash() {
    for name in [
        "lint-match-some.sw",
        "lint-match-lambda.sw",
        "lint-matches.sw",
        "lint-match-some-definition.sw",
        "lint-matches-definition.sw",
        "lint-own-constructors.sw",
        "lint-named-arguments.sw",
        "lint-range.sw",
        "lint-membership.sw",
        "lint-bounded-forall.sw",
        "lint-set-operators.sw",
        "lint-nonempty-record.sw",
        "lint-conditional-item.sw",
        "lint-vec-brackets.sw",
    ] {
        let (path, text) = example(name);
        let before = checked(&path, &text);
        let mut edits = Vec::new();
        for d in lints(&before) {
            let fixes: Vec<_> = (fixes_of(&before.sources, d).into_iter())
                .filter(|f| f.kind == FixKind::Lint)
                .collect();
            assert_eq!(fixes.len(), 1, "{name}: one fix for {d:?}");
            for e in &fixes[0].edits {
                let from = offset_at(&text, e.range[0], e.range[1]);
                let to = offset_at(&text, e.range[2], e.range[3]);
                edits.push((from, to, e.new_text.clone()));
            }
        }
        assert!(!edits.is_empty(), "{name} gives no fixes");
        edits.sort_by_key(|e| std::cmp::Reverse(e.0));
        let mut fixed = text.clone();
        for (from, to, new_text) in edits {
            fixed.replace_range(from..to, &new_text);
        }
        let after = checked(&path, &fixed);
        assert!(
            lints(&after).is_empty(),
            "{name}, fixed, still has lints:\n{fixed}\n{:#?}",
            lints(&after)
        );
        assert_eq!(
            hashes(&before, &text),
            hashes(&after, &fixed),
            "{name}, fixed:\n{fixed}"
        );
    }
}

/// `let-else`'s fix, applied one `match` at a time (a ladder's fixes
/// overlap), writes what `fixed…` in the example does and keeps every hash:
/// `let p := e else x` is the `match` with `_ => x` second, the same term.
/// The `quiet…` definitions, which the lint leaves alone, stay as written.
#[test]
fn let_else_fixes_keep_every_hash() {
    let (path, text) = example("lint-let-else.sw");
    let before = checked(&path, &text);
    assert_eq!(lints(&before).len(), 5, "{:#?}", lints(&before));
    let mut fixed = text.clone();
    for _ in 0..8 {
        let session = checked(&path, &fixed);
        let Some(d) = lints(&session).first().copied() else {
            break;
        };
        let fixes: Vec<_> = (fixes_of(&session.sources, d).into_iter())
            .filter(|f| f.kind == FixKind::Lint)
            .collect();
        assert_eq!(fixes.len(), 1, "one fix for {d:?}");
        let mut edits: Vec<_> = (fixes[0].edits.iter())
            .map(|e| {
                let from = offset_at(&fixed, e.range[0], e.range[1]);
                let to = offset_at(&fixed, e.range[2], e.range[3]);
                (from, to, e.new_text.clone())
            })
            .collect();
        edits.sort_by_key(|e| std::cmp::Reverse(e.0));
        for (from, to, new_text) in edits {
            fixed.replace_range(from..to, &new_text);
        }
    }
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
    assert_eq!(hashes(&before, &text), hashes(&after, &fixed), "{fixed}");
    let by_name = hashes(&before, &text);
    let hash = |name: &str| by_name.iter().find(|(k, _)| k.ends_with(name)).unwrap().1;
    for name in ["Body", "AfterLet"] {
        assert_eq!(hash(&format!("fires{name}")), hash(&format!("fixed{name}")));
    }
    assert!(
        fixed.contains("    let Some a := o else n\n    let b := a + n\n    b * b\n"),
        "{fixed}"
    );
    assert!(fixed.contains(
        "  let [x, ..rest] := xs else base\n  let b := x + base\n  let Ok c := r else b\n"
    ));
    let quiet = &text[text.find("def quietShort").unwrap()..];
    assert!(
        fixed.ends_with(quiet),
        "the quiet definitions are as written"
    );
}

/// A `match` inside another definition's arm whose arms are `Some`s and
/// `None`s is reported, with a `None` arm first or in the middle, and its
/// fix writes `x |> match some`; a `None` arm above a `Some` arm it overlaps
/// keeps the `match`.
#[test]
fn match_some_finds_nested_matches_and_keeps_overlapping_none_arms() {
    let (path, text) = example("lint-match-some-nested.sw");
    let before = checked(&path, &text);
    assert_eq!(lints(&before).len(), 1, "{:#?}", lints(&before));
    let fixed = with_fixes(&path, &text, &before);
    assert!(fixed.contains("position.row |> match some"), "{fixed}");
    assert!(fixed.contains("| Succ above => { position | row = above }"));
    assert!(lints(&checked(&path, &fixed)).is_empty(), "{fixed}");
    let (path, text) = example("lint-match-some-kept.sw");
    assert!(lints(&checked(&path, &text)).is_empty());
}

/// A definition's whole body, or its own arms with a `None` arm that isn't
/// the last, is not reported: the clause form would change its equations
/// (`pick.eq1`, …), which the proof below rewrites with. A match nested in
/// the body, and the trailing `_ => None` form of the own arms, still are.
#[test]
fn match_some_leaves_a_definitions_equations_alone() {
    let text = "namespace X\n\n\
def pick (n: Nat): Option Nat := match n with\n  | 1 => Some 10\n  | _ => None\n\n\
theorem pickOne: pick 1 = Some 10 := pick.eq1\n\n\
def first: (n: Nat) → Option Nat\n  | Zero => None\n  | Succ m => Some m\n  | _ => None\n\n\
def nested (n: Nat) (flag: Bool): Option Nat := match flag with\n  | True =>\n    match n with\n      | 1 => Some 10\n      | _ => None\n  | False => Some 0\n\n\
def trailing: (n: Nat) → Option Nat\n  | 1 => Some 10\n  | _ => None\n\n\
theorem trailingOne: trailing 1 = Some 10 := trailing.eq1\n\n\
theorem trailingOther ∀ (n: Nat) (h: n ≠ 1): trailing n = None := trailing.eq2 n h\n\n\
def isZ: Nat → Bool\n  | 0 => True\n  | _ => False\n\n\
theorem isZZero: isZ 0 = True := isZ.eq1\n\n\
theorem isZOther ∀ (n: Nat) (h: n ≠ 0): isZ n = False := isZ.eq2 n h\n";
    let before = checked("x.sw", text);
    let found = lints(&before);
    assert_eq!(found.len(), 3, "{found:#?}");
    let fixed = with_fixes("x.sw", text, &before);
    assert!(fixed.contains("n |> match some"), "{fixed}");
    assert!(fixed.contains("def pick (n: Nat): Option Nat := match n with"));
    assert!(fixed.contains("| Zero => None"));
    let after = checked("x.sw", &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
}

/// An arm whose body is a bracketed application over several lines (the
/// last argument's bracket ends the arm) keeps its brackets, so the fixed
/// text still parses and checks.
#[test]
fn match_lambda_fix_keeps_a_multiline_bracketed_arm() {
    let text = "namespace X\n\ndef thenEq (a: Nat) (k: Bool → Nat): Nat := k (a == 0)\n\n\
def go (n: Nat): Nat :=\n  thenEq n (conflict =>\n    match conflict with\n      | True => 1\n      | False =>\n        (Nat.Succ\n          n))\n";
    let before = checked("x.sw", text);
    assert_eq!(lints(&before).len(), 1);
    let fixed = with_fixes("x.sw", text, &before);
    let after = checked("x.sw", &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
}

/// `text` with each lint's one fix applied.
fn with_fixes(name: &str, text: &str, session: &Session) -> String {
    let mut edits = Vec::new();
    for d in lints(session) {
        let fixes: Vec<_> = (fixes_of(&session.sources, d).into_iter())
            .filter(|f| f.kind == FixKind::Lint)
            .collect();
        assert_eq!(fixes.len(), 1, "{name}: one fix for {d:?}");
        for e in &fixes[0].edits {
            let from = offset_at(text, e.range[0], e.range[1]);
            let to = offset_at(text, e.range[2], e.range[3]);
            edits.push((from, to, e.new_text.clone()));
        }
    }
    edits.sort_by_key(|e| std::cmp::Reverse(e.0));
    let mut fixed = text.to_string();
    for (from, to, new_text) in edits {
        fixed.replace_range(from..to, &new_text);
    }
    fixed
}

#[test]
fn the_value_lints_fix_to_what_they_say_and_check_again() {
    for (name, written) in [
        (
            "lint-to-set.sw",
            [
                "Set Nat := numbers.toSet",
                "Map Nat Nat := (numbers.map (n => (n, n * n))).toMap",
                "numbers.map (n => n + 1) |> .toSet",
            ]
            .as_slice(),
        ),
        (
            "lint-option-map.sw",
            [
                "found.map (n => n + amount)",
                "found.flatMap (n => if n % 2 == 0 && n < top then Some (n / 2) else None)",
            ]
            .as_slice(),
        ),
        (
            "lint-bool-compare.sw",
            [
                "Bool := done\n",
                "Bool := !done\n",
                "Bool := !(a && b)\n",
                "Bool := n == 3\n",
                "Bool := !(n == 3)\n",
            ]
            .as_slice(),
        ),
        (
            "lint-is-empty.sw",
            [
                "Bool := xs.isEmpty",
                "Bool := List.isEmpty xs",
                "Bool := (xs ++ xs).isEmpty",
            ]
            .as_slice(),
        ),
        (
            "lint-method-section.sw",
            [
                "List Text := people.map .name\n",
                "List Nat := people.map .name.length",
                "lines.map (.startsWith \"a\")",
                "people.filter (.age < 18)",
                "people.filter (.name == wanted)",
                "people.map (.age + 1)",
                "xs.map .fst",
            ]
            .as_slice(),
        ),
        (
            "lint-compose.sw",
            [
                "xs.map (double ∘ inc)",
                "xs.map (double ∘ double ∘ inc)",
                "xs.map (Text.length ∘ Text.trim)",
                ":= f ∘ g",
            ]
            .as_slice(),
        ),
        (
            "lint-range.sw",
            [
                "List Nat := 0 ..< n\n",
                "List Nat := 1 ..= n\n",
                "List Nat := 0 ..< xs.length\n",
                "List Nat := a + 1 ..< b * 2\n",
                "List Nat := (if c then 1 else 2) ..< n\n",
                "List Nat := (0 ..< n) ++ (n ..< n + 3)\n",
                "List Nat := 0 ..< n |> .map (i => i + 1)\n",
                "Nat := (0 ..< n).length\n",
                "List Nat := [0, ..1 ..< n]\n",
            ]
            .as_slice(),
        ),
        (
            "lint-range-from-count.sw",
            ["List Nat := a ..< b\n", "List Nat := lo ..< xs.length\n"].as_slice(),
        ),
        (
            "lint-membership.sw",
            [
                "(h: x ∈ xs): x ∈ xs := h",
                "(h: x ∉ xs): x ∉ xs := h",
                "(h: (i, x) ∈ xs): (i, x) ∈ xs := h",
                "(h: x ∈ s): x ∈ s := h",
                "(h: x ∉ s): x ∉ s := h",
                "(h: k ∈ m): k ∈ m := h",
                "(h: x ∈ b): x ∈ b := h",
                "(h: x ∉ b): x ∉ b := h",
                "(h: x ∈ xs ++ ys): x ∈ xs ++ ys := h",
                "Bool := x ∈ s\n",
                "Bool := x ∉ s\n",
                "Bool := x ∈ s || y ∉ s\n",
                "if x ∈ s then 1 else 0",
                "xs.filter (x => x ∈ s)",
                "xs.filter (x => x ∉ m)",
                "Bool := x ∈ s\n",
                "Bool := x ∈ b\n",
                "Bool := x ∉ b\n",
                "Bool := x + 1 ∈ s\n",
                "((t: Set Nat) => y == 0 || y ∈ t)",
            ]
            .as_slice(),
        ),
        (
            "lint-membership-list.sw",
            [
                "Bool := x ∈ xs\n",
                "Bool := x ∉ xs\n",
                "if x ∈ xs then 1 else 0",
                "xs.filter (x => x ∈ allowed)",
            ]
            .as_slice(),
        ),
        (
            "lint-bounded-forall.sw",
            [
                "Prop := ∀ (x ∈ xs) => x = x\n",
                "Prop := ∀ (x ∈ s) => x = x\n",
                "∀ (n: Nat) (x ∈ xs) => n = n",
                "Prop := ∀ ((x: Nat) ∈ xs) => x = x\n",
                "Prop := ∃ (x ∈ xs) => x = x\n",
                "Prop := ∃ (x ∈ xs) => x > 10\n",
                "∀ (x ∈ xs) => ∀ (y ∈ ys) => x = y",
                "let all := ∀ (x ∈ xs) => x = x",
            ]
            .as_slice(),
        ),
        (
            "lint-or-fail.sw",
            [
                "xs |> .find (n => n > limit) |> .orFail \"no big number\"",
                "o.orFail label",
                "xs.head.orFail what",
                "rr.orFail\n",
            ]
            .as_slice(),
        ),
        (
            "lint-nonempty-brackets.sw",
            [
                "NonEmptyList Nat := [n]\n",
                "NonEmptyList Nat := [n + 1]\n",
                "NonEmptyList (Nat, Nat) := [(n, n)]\n",
                "Map.insertWith m key [x] NonEmptyList.append",
            ]
            .as_slice(),
        ),
        (
            "lint-nonempty-record.sw",
            [
                "NonEmptyList Nat := [n]\n",
                "NonEmptyList Nat := [n, n + 1, n + 2]\n",
                "NonEmptyList Nat := [n + 1, n]\n",
                "NonEmptyList Nat := [n, ..rest, n]\n",
            ]
            .as_slice(),
        ),
        (
            "lint-conditional-item.sw",
            [
                "[a, if c => b + 1, b]",
                "[a, if c && a < b => a + b]",
                "[..xs, if c => n]",
                "xs ++ [..ys, if c => n]",
                "[..xs, if c => xs.length]",
            ]
            .as_slice(),
        ),
        (
            "lint-vec-brackets.sw",
            [
                "Vec a 1 := [x]\n",
                "Vec a 2 := [x, y]\n",
                "Vec a (Succ n) := [x, ..v]\n",
                "Vec Nat 0 := []\n",
                "Vec a (n + m) := [..u, ..v]\n",
                "  | [] => 0\n",
                "  | [x, ..rest] => x + sum rest\n",
                "  | [x, y] => [y, x]\n",
                "match v with | [x, y] => x + y",
            ]
            .as_slice(),
        ),
        (
            "lint-set-operators.sw",
            [
                "Set Nat := a ∪ b\n",
                "Set Nat := a ∩ b\n",
                "Set.size (a ∪ b)",
            ]
            .as_slice(),
        ),
        (
            "lint-sum-by.sw",
            [
                "Nat := xs.sumBy (x => x * x)\n",
                "Nat := xs.sumBy (x => x + 1)\n",
                "Nat := xs.sumBy (x => x + 2)\n",
                "Nat := xs.sumBy Nat.Succ\n",
                "Nat := xs.sumBy (x => x * 3)\n",
                "Nat := v.sumBy (x => x * 2)\n",
                "Nat := xs.sumBy (x => x * 4)\n",
                "Nat := xs.sumBy (x => x + 5)\n",
                "Int := xs.sumBy Nat.toInt\n",
                "Nat := s.sumBy (x => x + 1)\n",
                "Nat := m.sumBy (key value => key + value)\n",
                "Nat := s.sumBy (x => x * 7)\n",
                "Nat := m.sumBy (key value => key * value)\n",
                "Int := s.toList.sumBy Nat.toInt\n",
                "Nat := m.toList.sumBy weight\n",
                "Nat := xs.sumBy (x => x * 6)\n",
            ]
            .as_slice(),
        ),
        (
            "lint-get-or.sw",
            [
                "Nat := m.getOr key 0\n",
                "Nat := m.getOr key 7\n",
                "Nat := m.getOr key 1\n",
                "Nat := m.getOr (key + 1) (key * 2)\n",
                "Nat := m.getOr key 3\n",
            ]
            .as_slice(),
        ),
    ] {
        let (path, text) = example(name);
        let before = checked(&path, &text);
        assert!(!lints(&before).is_empty(), "{name} fires nothing");
        let fixed = with_fixes(name, &text, &before);
        let after = checked(&path, &fixed);
        assert!(
            lints(&after).is_empty(),
            "{name}, fixed, still has lints:\n{fixed}\n{:#?}",
            lints(&after)
        );
        for piece in written {
            assert!(fixed.contains(piece), "{name}: no `{piece}` in\n{fixed}");
        }
    }
}

#[test]
fn or_fail_stays_quiet_where_the_match_is_not_orfail() {
    let (path, text) = example("lint-or-fail-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

#[test]
fn the_value_lints_stay_quiet_where_the_names_are_not_theirs() {
    let (path, text) = example("lint-values-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// `Function.compose` takes functions between types in `Type`, so a lambda
/// that takes, passes along or builds a proof has no composition to suggest:
/// writing one is `E-UNIVERSE`. The data composition beside them still has.
#[test]
fn compose_stays_quiet_where_a_proof_is_involved() {
    let text = "\
import Std (List, Nat)

def double (n: Nat): Nat := n * 2

def inc (n: Nat): Nat := n + 1

def bumped (xs: List Nat): List Nat := xs.map (n => double (inc n))

theorem chained ∀ (p q r: Prop) (first: p ↔ q) (second: q ↔ r): r → p :=
  holds => first.backward (second.backward holds)

theorem trivially ∀ (n: Nat): 0 = 0 := byComputing

def one (h: 0 = 0): Nat := 1

def fromProof: 0 = 0 → Nat := h => double (one h)

def throughProof (xs: List Nat): List Nat := xs.map (n => one (trivially n))

theorem restated ∀ (p q: Prop) (f: Nat → p) (g: p → q): Nat → q := n => g (f n)
";
    let session = checked("compose-proofs.sw", text);
    let found = lints(&session);
    let composed: Vec<&Diagnostic> = (found.iter().copied())
        .filter(|d| d.code == "L-COMPOSE")
        .collect();
    assert_eq!(composed.len(), 1, "{composed:#?}");
    assert!(
        composed[0].message.contains("double ∘ inc"),
        "{composed:#?}"
    );
}

/// `Function.compose` takes non-dependent functions, so `mk ∘ idep` for
/// `mk: (n: Nat) → Box n` is `E-TYPE-MISMATCH`: a function whose result type
/// mentions its argument is no side of a composition. A proof over a variable
/// predicate (`p x`) is quiet too; the plain composition beside them fires.
#[test]
fn compose_stays_quiet_where_a_function_is_dependent() {
    let text = "\
import Std (Nat)

type Box (n: Nat) = | MkBox (v: Nat)

def idep (n: Nat): Nat := n

def mk (n: Nat): Box n := MkBox n

def sq (n: Nat): Nat := n * n

def dependentOuter: (n: Nat) → Box n := n => mk (idep n)

def dependentThrough (h: Nat → Nat) (c: (m: Nat) → Box m): (n: Nat) → Box (h n) :=
  n => c (h n)

def plain: Nat → Nat := n => sq (idep n)

theorem overPredicate ∀ [s: Type] (p: s → Prop) (size: Nat → s) (h: ∀ (x: s) => p x):
    ∀ (n: Nat) => p (size n) :=
  n => h (size n)
";
    let session = checked("compose-dependent.sw", text);
    let found = lints(&session);
    let composed: Vec<&Diagnostic> = (found.iter().copied())
        .filter(|d| d.code == "L-COMPOSE")
        .collect();
    assert_eq!(composed.len(), 1, "{composed:#?}");
    assert!(composed[0].message.contains("sq ∘ idep"), "{composed:#?}");
}

#[test]
fn method_section_stays_quiet_where_the_lambda_is_not_one() {
    let (path, text) = example("lint-method-section-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// Where a function performs less than the code around, a loop given it by
/// name is another term than one given a lambda, so neither hint offers it
/// (SW-8873). In a row with no more in it, and for a function that performs
/// nothing, both do.
#[test]
fn a_lambda_in_a_larger_row_than_its_function_s_gets_no_section_or_composition() {
    let hints = |name: &str| -> Vec<&'static str> {
        let (path, text) = example(name);
        let session = checked(&path, &text);
        (lints(&session).iter())
            .map(|d| d.code)
            .filter(|code| ["L-METHOD-SECTION", "L-COMPOSE"].contains(code))
            .collect()
    };
    assert_eq!(hints("lint-section-larger-row.sw"), [""; 0]);
    assert_eq!(
        hints("lint-section-same-row.sw"),
        ["L-METHOD-SECTION", "L-COMPOSE", "L-METHOD-SECTION"]
    );
}

/// `compose` fires on the four lambdas of its example that are compositions,
/// and on nothing else there: not on eta, a written parameter type, a
/// parameter used again after the calls, or a method call on it.
#[test]
fn compose_fires_on_compositions_and_nowhere_else() {
    let (path, text) = example("lint-compose.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    assert_eq!(found.len(), 4, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-COMPOSE"), "{found:#?}");
}

/// A comprehension's lowered lambda is no composition (SW-6510).
#[test]
fn compose_stays_quiet_on_comprehension_lambdas() {
    let (path, text) = example("lint-compose-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// Code the compiler wrote draws no lint: the example holds every sugar that
/// lowers to lambdas (comprehensions, clause lambdas, quantifiers, method
/// sections and pipes, `let p <- e`, `Abort` thunks), each written naturally,
/// and nothing there is reported (SW-6514; SW-6510 fixed comprehensions).
#[test]
fn lowered_code_draws_no_lint() {
    let (path, text) = example("lint-lowered-code-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
    assert!(session.warnings.is_empty(), "{:#?}", session.warnings);
}

/// `fold` fires on the twelve definitions of its example, four left folds,
/// two right ones (one with a `_` in the `[]` arm for a parameter the step passes on), and six a simpler function says (`map` twice, `flatMap`,
/// `sumBy` and `length` twice), and on none of its not-firing example's: a parameter
/// other than the accumulator changing, two recursive calls, a `Prop`, a
/// step seeing the rest, a call under an `if`, a third arm, a mutual group
/// and an `@[allow]`.
#[test]
fn fold_fires_on_folds_and_nowhere_else() {
    let (path, text) = example("lint-fold.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    assert_eq!(found.len(), 12, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-FOLD"), "{found:#?}");
    let said = |word: &str| {
        let message = format!("this definition is `List.{word}`: write it with that");
        found.iter().filter(|d| d.message == message).count()
    };
    assert_eq!(
        [said("map"), said("flatMap"), said("sumBy"), said("length")],
        [2, 1, 1, 2],
        "{found:#?}"
    );
    let (path, text) = example("lint-fold-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// A program's own `List` is not the library's, even as a synonym for it: a
/// fold over it mustn't suggest `List.sumBy`, which would name the program's
/// own namespace (SW-7029).
#[test]
fn fold_stays_quiet_on_a_program_own_list() {
    let text = "\
import Std (Nat)

type List (a: Type) = Std.List a

def total: List Nat → Nat
  | [] => 0
  | [x, ..rest] => x + total rest
";
    let session = checked("lint-fold-own-list.sw", text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// `range` stays quiet on `List.rangeFrom count start`: the range
/// `start ..< start + count` is the same term only for literal numbers, so no
/// fix could write it (SW-6833).
#[test]
fn range_stays_quiet_on_range_from() {
    let (path, text) = example("lint-range-from.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    assert!(found.is_empty(), "{found:#?}");
}

/// `range` on `List.rangeFrom (b - a) a` writes `a ..< b`, which is
/// convertible with it but a different term: the edited declaration's hash
/// moves, and the fix's class says so (SW-6840).
#[test]
fn the_range_from_fix_moves_the_hash_and_is_convertible() {
    let (path, text) = example("lint-range-from-count.sw");
    let before = checked(&path, &text);
    let found = lints(&before);
    assert_eq!(found.len(), 2, "{found:#?}");
    for d in &found {
        let fixes = fixes_of(&before.sources, d);
        assert_eq!(
            stitchwort_driver::fixes::fix_class(d.code, &text, fixes[0].edits[0].range),
            Some(stitchwort_elab::lint::FixClass::Convertible)
        );
    }
    let fixed = with_fixes("lint-range-from-count.sw", &text, &before);
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
    let hash = |session: &Session, text: &str| hashes(session, text)["Main.below"].clone();
    assert_ne!(hash(&before, &text), hash(&after, &fixed));
}

/// `compose`'s fix writes a different term, not another spelling: the edited
/// declaration's hash moves. That is why its class is one a plain `--fix`
/// never applies.
#[test]
fn the_compose_fix_moves_the_hash() {
    let (path, text) = example("lint-compose.sw");
    let before = checked(&path, &text);
    let fixed = with_fixes("lint-compose.sw", &text, &before);
    let after = checked(&path, &fixed);
    let hash = |session: &Session, text: &str, name: &str| {
        hashes(session, text)
            .into_iter()
            .find(|(path, _)| *path == format!("Main.{name}"))
            .unwrap_or_else(|| panic!("no hash for {name}"))
            .1
    };
    assert_ne!(
        hash(&before, &text, "bumped"),
        hash(&after, &fixed, "bumped")
    );
    // The functions it calls are untouched.
    assert_eq!(
        hash(&before, &text, "double"),
        hash(&after, &fixed, "double")
    );
}

#[test]
fn range_and_nonempty_brackets_stay_quiet_where_the_call_is_not_theirs() {
    for name in [
        "lint-range-not-firing.sw",
        "lint-nonempty-brackets-not-firing.sw",
        "lint-vec-brackets-not-firing.sw",
        "lint-set-operators-not-firing.sw",
        "lint-sum-by-not-firing.sw",
        "lint-get-or-not-firing.sw",
        "lint-memo-applied-not-firing.sw",
        "lint-length-in-loop-not-firing.sw",
        "lint-conditional-item-not-firing.sw",
        "lint-shadow-not-firing.sw",
        "lint-membership-not-firing.sw",
        "lint-bounded-forall-not-firing.sw",
    ] {
        let (path, text) = example(name);
        let session = checked(&path, &text);
        assert!(lints(&session).is_empty(), "{name}: {:#?}", lints(&session));
    }
}

/// Where one hint's rewrite makes another's moot, only the rewrite's hint
/// fires on the span (SW-5168).
#[test]
fn a_hint_whose_rewrite_removes_the_other_leaves_it_quiet() {
    for (name, quiet) in [
        ("lint-range.sw", "L-NAMED-ARGUMENTS"),
        ("lint-method-section.sw", "L-SHADOW"),
    ] {
        let (path, text) = example(name);
        let session = checked(&path, &text);
        let found = lints(&session);
        assert!(found.iter().all(|d| d.code != quiet), "{name}: {found:#?}");
    }
}

/// `unused-pattern`'s fix writes `_` where the name is (`name = _` for a
/// record field written by its name alone), and what it writes checks and
/// has nothing left to report. The fix is convertible, not the same term, so
/// hashes are not compared here (`stitchwort lint --fix` runs the trial).
#[test]
fn unused_pattern_fixes_write_underscore_and_check_again() {
    let (path, text) = example("lint-unused-pattern.sw");
    let before = checked(&path, &text);
    let found = lints(&before);
    assert_eq!(found.len(), 10, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-UNUSED-PATTERN"));
    let fixed = with_fixes("lint-unused-pattern.sw", &text, &before);
    for written in [
        "pairs.map ((a, _) => a)",
        "| Some _ => 0",
        "let (a, _) := p\n",
        "| { name = _, age } => age",
        "(match some | Some _ => 1)",
        "[for (_, b) in pairs => b]",
        "| Some _, (_, _) => 1",
    ] {
        assert!(fixed.contains(written), "{written}\n{fixed}");
    }
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "{fixed}\n{:#?}", lints(&after));
}

/// `if-name-unused`'s fix drops `h: ` and each `h` listed in an `arithmetic
/// [...]` (an emptied list goes), and what it writes checks and has nothing
/// left to report. It is proved equal, not the same term, so hashes are not
/// compared here (`stitchwort lint --fix=if-name-unused` runs the trial).
#[test]
fn if_name_unused_fixes_drop_the_name_and_the_listed_uses_and_check_again() {
    for (name, count, written) in [
        (
            "lint-if-name-unused.sw",
            4,
            [
                "Nat := if a < b then b else a\n",
                "Nat := if limit < n then limit else n\n",
                "  if n = 0 then Inl arithmetic\n  Inr arithmetic\n",
                "p := if n = 0 then byFacts else byFacts\n",
            ]
            .as_slice(),
        ),
        (
            "lint-if-name-arithmetic.sw",
            7,
            [
                "  if n = 0 then Inl arithmetic\n  Inr arithmetic\n",
                "  if a < b then\n    let ordered: a ≤ b := arithmetic\n",
                "  if x < a then\n    let ordered: x ≤ a := arithmetic\n",
                "  if a < b ∨ b < a then\n    let apart: a ≠ b := arithmetic\n    1\n",
                "  if a ≤ b ∧ b < 100 then\n    let small: a < 100 := arithmetic\n",
                "if a < b then Inl arithmetic else Inr arithmetic\n",
                "if a * b < c then Inl arithmetic [Nat.mulComm a b] else Inr arithmetic [Nat.mulComm a b]\n",
            ]
            .as_slice(),
        ),
    ] {
        let (path, text) = example(name);
        let before = checked(&path, &text);
        let found = lints(&before);
        assert_eq!(found.len(), count, "{name}: {found:#?}");
        assert!(found.iter().all(|d| d.code == "L-IF-NAME-UNUSED"));
        // The hint underlines the name and its colon, not what follows it.
        for d in &found {
            let at = d.primary_span().expect("a label");
            let marked = &text[at.start as usize..at.end as usize];
            assert!(
                marked.ends_with(':') && !marked.contains(' '),
                "{name}: {marked:?}"
            );
        }
        let fixed = with_fixes(name, &text, &before);
        for written in written {
            assert!(fixed.contains(written), "{name}: {written}\n{fixed}");
        }
        let after = checked(&path, &fixed);
        assert!(lints(&after).is_empty(), "{fixed}\n{:#?}", lints(&after));
    }
}

#[test]
fn if_name_unused_stays_quiet_where_the_name_is_needed() {
    let (path, text) = example("lint-if-name-not-firing.sw");
    let session = checked(&path, &text);
    // (`arithmetic-redundant` may say its own thing about a list item.)
    let found: Vec<_> = (lints(&session).into_iter())
        .filter(|d| d.code == "L-IF-NAME-UNUSED")
        .collect();
    assert!(found.is_empty(), "{found:#?}");
}

/// `arithmetic-redundant`'s fix drops the flagged items from a list (an
/// emptied list becomes plain `arithmetic`), keeps the others, and leaves
/// the `if h:` whose name `if-name-unused` flags to that lint, but not one in
/// a `decreasing` definition whose recursive call needs `h`, where that lint
/// is quiet; a record's proof field listed (`weight.ok`) is dropped as a
/// name is, and so are a lemma's call the proof doesn't use and an empty list; what it writes checks with nothing left to report.
#[test]
fn arithmetic_redundant_fixes_drop_the_items_and_check_again() {
    let name = "lint-arithmetic-redundant.sw";
    let (path, text) = example(name);
    let before = checked(&path, &text);
    let found = lints(&before);
    let redundant = |found: &[&stitchwort_syntax::Diagnostic]| {
        found
            .iter()
            .filter(|d| d.code == "L-ARITHMETIC-REDUNDANT")
            .count()
    };
    assert_eq!(redundant(&found), 10, "{found:#?}");
    let fixed = with_fixes(name, &text, &before);
    for written in [
        "(ordered: a < b): a ≤ b := arithmetic\n",
        "  arithmetic\n",
        ": a ≤ a * c := arithmetic [Nat.mulComm a c]\n",
        "theorem unusedLemma ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic\n",
        "a * b ≤ b * a := arithmetic [Nat.mulComm a b]\n",
        "(both: a ≤ b ∧ b ≤ c): a ≤ c := arithmetic\n",
        "let below: a < b + 1 := arithmetic\n",
        "  if h: 0 < n then\n    let below: n - 1 < n := arithmetic\n",
        "  if a < b then\n    let below: a < b + 1 := arithmetic\n",
        "(weight: Weight): weight.grams ≤ 30000 := arithmetic\n",
        "theorem emptyList ∀ (a b: Nat) (ordered: a < b): a ≤ b := arithmetic\n",
    ] {
        assert!(fixed.contains(written), "{written}\n{fixed}");
    }
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "{fixed}\n{:#?}", lints(&after));
}

#[test]
fn arithmetic_redundant_stays_quiet_where_the_item_is_needed() {
    let (path, text) = example("lint-arithmetic-redundant-not-firing.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    assert!(
        found.iter().all(|d| d.code == "L-IF-NAME-UNUSED"),
        "{found:#?}"
    );
}

#[test]
fn unused_pattern_stays_quiet_where_the_name_is_used_or_meant_unused() {
    let (path, text) = example("lint-unused-pattern-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// A handler clause's argument taken apart is linted as a `let` pattern is:
/// a name nothing uses, whose fix writes `_`, and one that hides another.
/// A plain name for the argument is a parameter, as before.
#[test]
fn a_handler_clause_s_pattern_is_linted_as_a_let_s() {
    let (path, _) = example("handler-clause-patterns.sw");
    let text = "ability Ask where
  ask: (Text, Nat) → {Ask} Nat
  tell: Nat → {Ask} ()

def run (n: Nat) (prog: () → {Ask} Nat): Nat := handle prog() with
  | return x => x + n
  | ask (from, n), resume => resume n
  | tell told, resume => resume ()
";
    let before = checked(&path, text);
    let found: Vec<(&str, &str)> = lints(&before)
        .iter()
        .map(|d| {
            let span = d.labels[0].span;
            (d.code, &text[span.start as usize..span.end as usize])
        })
        .collect();
    assert_eq!(found, [("L-UNUSED-PATTERN", "from"), ("L-SHADOW", "n")]);
    // `L-SHADOW` has no fix, so without it.
    let text = text
        .replace("(n: Nat) (prog", "(start: Nat) (prog")
        .replace("x + n", "x + start");
    let before = checked(&path, &text);
    let fixed = with_fixes("handler-clause-patterns.sw", &text, &before);
    assert!(
        fixed.contains("| ask (_, n), resume => resume n"),
        "{fixed}"
    );
    checked(&path, &fixed);
}

#[test]
fn shadow_names_the_binder_it_hides_and_has_no_fix() {
    let (path, text) = example("lint-shadow.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    let lines: Vec<usize> = found
        .iter()
        .map(|d| {
            assert_eq!(d.code, "L-SHADOW");
            assert!(
                (fixes_of(&session.sources, d).iter()).all(|f| f.kind != FixKind::Lint),
                "{d:?}"
            );
            let at = d.labels[0].span.start as usize;
            text[..at].matches('\n').count() + 1
        })
        .collect();
    let first = |needle: &str| text.lines().position(|l| l.contains(needle)).unwrap() + 1;
    let mut want = vec![
        first("key m =>"),
        first("[1, 2].map (n =>"),
        first("| Some p => p"),
        first("| Some rest => rest"),
        first("| Some b, Some a"),
        first("| Some b, Some a"),
        first("let n := n + 1"),
        first("| [x, .._] => x"),
        first("match rest.head with") + 1,
        first("rows.map (n =>"),
        first("(initial := n)"),
        first("let x <- o"),
        first("[for x in rows.take x"),
    ];
    want.sort_unstable();
    let mut lines = lines;
    lines.sort_unstable();
    assert_eq!(lines, want, "{found:#?}");
    assert!(
        found.iter().any(|d| d
            .message
            .contains("`m` hides the `m` bound by the enclosing lambda")),
        "{found:#?}"
    );
}

/// A lambda parameter in a theorem's proof restates a program's function or
/// a statement's variables, named as those are, so it is exempt (D3815); a
/// `let` in a proof and a lambda in a `def` still fire, and so does a name
/// in a `match induct` case that the call isn't passed.
#[test]
fn a_lambda_in_a_theorem_proof_is_left_alone() {
    let (path, text) = example("lint-shadow-proof.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    let lines: Vec<usize> = found
        .iter()
        .map(|d| {
            assert_eq!(d.code, "L-SHADOW", "{d:?}");
            let at = d.labels[0].span.start as usize;
            text[..at].matches('\n').count() + 1
        })
        .collect();
    let first = |needle: &str| text.lines().position(|l| l.contains(needle)).unwrap() + 1;
    let mut want = vec![
        first("let n := n"),
        first("def lambdaInDef"),
        first("| eq2 d n xs _"),
    ];
    want.sort_unstable();
    let mut lines = lines;
    lines.sort_unstable();
    assert_eq!(lines, want, "{found:#?}");
}

#[test]
fn a_users_own_some_and_false_are_not_options_and_bools() {
    let (path, text) = example("lint-own-constructors.sw");
    let session = checked(&path, &text);
    let codes: Vec<&str> = lints(&session).iter().map(|d| d.code).collect();
    assert_eq!(codes, ["L-MATCH-LAMBDA", "L-MATCH-LAMBDA"]);
}

#[test]
fn no_clause_lambda_lint_fires_where_no_clause_lambda_fits() {
    let (path, text) = example("lint-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

#[test]
fn an_allow_that_allows_nothing_is_a_hint() {
    let (path, text) = example("lint-allow-unused.sw");
    let session = checked(&path, &text);
    let found: Vec<(&str, Severity)> = (lints(&session).iter())
        .map(|d| (d.code, d.severity))
        .collect();
    assert_eq!(found, [("L-ALLOW-UNUSED", Severity::Hint)]);
}

#[test]
fn the_hint_lints_fire_where_they_should() {
    for (name, codes) in [
        ("lint-insert-new.sw", vec!["L-INSERT-NEW"; 2]),
        (
            "lint-conjunction-record.sw",
            vec!["L-CONJUNCTION-RECORD"; 2],
        ),
        ("lint-named-arguments.sw", vec!["L-NAMED-ARGUMENTS"; 2]),
        ("lint-to-set-to-list.sw", vec!["L-TO-SET-TO-LIST"; 3]),
        ("lint-sum-by.sw", vec!["L-SUM-BY"; 17]),
        ("lint-get-or.sw", vec!["L-GET-OR"; 5]),
        ("lint-let-else.sw", vec!["L-LET-ELSE"; 5]),
        ("lint-memo-applied.sw", vec!["L-MEMO-APPLIED"; 5]),
        ("lint-length-in-loop.sw", vec!["L-LENGTH-IN-LOOP"; 3]),
    ] {
        let (path, text) = example(name);
        let session = checked(&path, &text);
        let found: Vec<(&str, Severity)> = (lints(&session).iter())
            .map(|d| (d.code, d.severity))
            .collect();
        let want: Vec<(&str, Severity)> = codes.into_iter().map(|c| (c, Severity::Hint)).collect();
        assert_eq!(found, want, "{name}");
    }
}

#[test]
fn the_hint_lints_leave_a_users_own_names_and_other_shapes_alone() {
    for name in [
        "lint-insert-new-not-firing.sw",
        "lint-insert-new-other-uses.sw",
        "lint-named-arguments-not-firing.sw",
        "lint-to-set-to-list-not-firing.sw",
    ] {
        let (path, text) = example(name);
        let session = checked(&path, &text);
        assert!(lints(&session).is_empty(), "{name}: {:#?}", lints(&session));
    }
}

#[test]
fn the_literal_division_lints_fire_where_they_should() {
    for (name, codes) in [
        ("lint-literal-division.sw", vec!["L-LITERAL-DIVISION"; 2]),
        (
            "lint-literal-zero-divisor.sw",
            vec!["L-LITERAL-ZERO-DIVISOR"; 6],
        ),
    ] {
        let (path, text) = example(name);
        let session = checked(&path, &text);
        let found: Vec<(&str, Severity)> = (lints(&session).iter())
            .map(|d| (d.code, d.severity))
            .collect();
        let want: Vec<(&str, Severity)> =
            codes.into_iter().map(|c| (c, Severity::Warning)).collect();
        assert_eq!(found, want, "{name}");
    }
}

#[test]
fn the_literal_division_lints_leave_other_shapes_alone() {
    for name in [
        "lint-literal-division-not-firing.sw",
        "lint-literal-zero-divisor-not-firing.sw",
    ] {
        let (path, text) = example(name);
        let session = checked(&path, &text);
        assert!(lints(&session).is_empty(), "{name}: {:#?}", lints(&session));
    }
}

#[test]
fn the_numeral_wraps_hint_fires_only_at_or_past_a_known_modulus() {
    let (path, text) = example("lint-numeral-wraps.sw");
    let session = checked(&path, &text);
    let found: Vec<(&str, Severity)> = (lints(&session).iter())
        .map(|d| (d.code, d.severity))
        .collect();
    assert_eq!(found, vec![("L-NUMERAL-WRAPS", Severity::Hint); 3]);
    let (path, text) = example("lint-numeral-wraps-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

#[test]
fn a_style_warning_that_became_a_lint_has_its_level_and_its_allow() {
    let text = "import Std (Eq)\n\
        theorem a ∀ (p q r s: Nat) (pq: p = q) (qr: q = r) (rs: r = s): p = s := Eq.trans pq (Eq.trans qr rs)\n\
        @[allow \"proof-chain\"]\n\
        theorem b ∀ (p q r s: Nat) (pq: p = q) (qr: q = r) (rs: r = s): p = s := Eq.trans pq (Eq.trans qr rs)\n";
    let session = checked("chain.sw", text);
    let found: Vec<(&str, Severity)> = (lints(&session).iter())
        .map(|d| (d.code, d.severity))
        .collect();
    assert_eq!(found, [("L-PROOF-CHAIN", Severity::Hint)]);
}

#[test]
fn an_instance_takes_an_allow() {
    let text = "import Std (Show, Text)\n\
        type Size = | MkSize (n: Nat)\n\
        type Big = | MkBig (n: Nat)\n\
        def Size.label (s: Size): Text := \"size\"\n\
        def Big.label (b: Big): Text := \"big\"\n\
        @[allow \"method-section\"]\n\
        instance Size.instShow: Show Size := Show.fromText (s => s.label)\n\
        instance Big.instShow: Show Big := Show.fromText (b => b.label)\n";
    let session = checked("instances.sw", text);
    let found: Vec<(&str, u32)> = (lints(&session).iter())
        .map(|d| (d.code, d.labels[0].span.start))
        .collect();
    let big = text.find("(b => b.label)").expect("the second lambda") as u32 + 1;
    assert_eq!(found, [("L-METHOD-SECTION", big)]);
}

fn project(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../examples/projects/{name}"))
}

#[test]
fn a_projects_levels_and_excluded_files_apply() {
    let root = project("accept/lint-levels");
    let mut session = Session::with_test_library();
    let files = DiskFiles { root };
    if let Err(errors) = session.load_project(&files, "lint-levels", &Target::Everything) {
        panic!("{errors:#?}");
    }
    let found: Vec<(&str, Severity, String)> = (lints(&session).iter())
        .map(|d| {
            let file = d.labels[0].span.file;
            (d.code, d.severity, session.sources.get(file).name.clone())
        })
        .collect();
    assert_eq!(
        found,
        [
            (
                "L-MATCH-LAMBDA",
                Severity::Hint,
                "lint-levels/src/main.sw".to_string()
            ),
            (
                "L-MATCH-SOME",
                Severity::Warning,
                "lint-levels/src/main.sw".to_string()
            ),
        ]
    );
}

#[test]
fn comprehension_fixes_write_a_spread_result_and_keep_every_hash() {
    let (path, text) = example("lint-comprehension-spread.sw");
    let before = checked(&path, &text);
    let found = lints(&before);
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-COMPREHENSION"));
    let fixed = with_fixes("lint-comprehension-spread.sw", &text, &before);
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "fixed, still has lints:\n{fixed}");
    for piece in [
        "[for a in xs, b in ys => ..[a, b]]",
        "[for a in xs, b in ys, if a < b => ..0 ..< b]",
        // One `flatMap`, and a one-element list, stay as they are.
        "xs.flatMap (a => [a, a])",
        "xs.flatMap (a => ys.flatMap (b => [a + b]))",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    assert_eq!(hashes(&before, &text), hashes(&after, &fixed), "{fixed}");
}

#[test]
fn comprehension_fixes_write_the_comprehension_and_keep_every_hash() {
    let (path, text) = example("lint-comprehension.sw");
    let before = checked(&path, &text);
    let found = lints(&before);
    assert_eq!(found.len(), 4, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-COMPREHENSION"));
    let fixed = with_fixes("lint-comprehension.sw", &text, &before);
    let after = checked(&path, &fixed);
    // `some p in xs` doesn't write the `Some` that used `Option`'s import.
    let left: Vec<String> = (lints(&after).iter()).map(|d| d.message.clone()).collect();
    assert_eq!(
        left,
        ["`Option` is imported but not used"],
        "fixed, still has lints:\n{fixed}"
    );
    for piece in [
        "[for row in (0 ..< height), column in (0 ..< width) => (row, column)]",
        "[for x in range, y in range, z in range => [x, y, z]]",
        "[for a in numbers, b in numbers, if a < b => (a, b)]",
        "[for (i, x) in numbers, some (j, y) in numbers, if i != j => (x, y)]",
        // A single `map` stays as it is.
        "numbers.map (n => n * 2)",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    assert_eq!(hashes(&before, &text), hashes(&after, &fixed), "{fixed}");
}

#[test]
fn no_clause_lambda_lint_fires_on_a_definition_that_is_not_one() {
    let (path, text) = example("lint-clause-definition-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// A definition's arms fire the lint; where the doc comment above says the
/// parameter's name, the fix keeps the binder (a clause lambda names nothing),
/// as `(event: Event) → Option Nat := match some | …`.
#[test]
fn a_definition_whose_parameter_is_named_in_its_doc_keeps_the_binder() {
    let text = "import Std (Nat, Option)

type Event = | BeginsShift (guard: Nat) | FallsAsleep

--| The guard `event` begins a shift for.
def Event.documented: (event: Event) → Option Nat
  | BeginsShift guard => Some guard
  | _ => None

def Event.plain: (event: Event) → Option Nat
  | BeginsShift guard => Some guard
  | _ => None
";
    let session = checked("named.sw", text);
    let found = lints(&session);
    assert_eq!(found.len(), 2, "{found:#?}");
    let fixable: Vec<usize> = found
        .iter()
        .filter(|d| {
            fixes_of(&session.sources, d)
                .iter()
                .any(|f| f.kind == FixKind::Lint)
        })
        .map(|d| {
            text[..d.labels[0].span.start as usize]
                .matches('\n')
                .count()
                + 1
        })
        .collect();
    assert_eq!(fixable, [6, 10], "{found:#?}");
    let fixed = with_fixes("named.sw", text, &session);
    assert!(
        fixed.contains("def Event.documented: (event: Event) → Option Nat := match some\n"),
        "{fixed}"
    );
}

/// SW-5852: `unused-import` names each listed name nothing looks up, and
/// its fixes take them out (the whole `import` with its last name) and keep
/// every hash. Two fixes in one list share the comma between them, so they
/// are applied a round at a time, as `stitchwort lint --fix` does.
#[test]
fn unused_import_fixes_take_the_names_out_and_keep_every_hash() {
    let (path, text) = example("lint-unused-import.sw");
    let before = checked(&path, &text);
    let found: Vec<&str> = (lints(&before).iter())
        .map(|d| &text[d.labels[0].span.start as usize..d.labels[0].span.end as usize])
        .collect();
    assert_eq!(found, ["Bool", "Set", "Text", "Map", "sum as total"]);
    assert!(lints(&before).iter().all(|d| d.code == "L-UNUSED-IMPORT"));
    let mut fixed = text.clone();
    for _ in 0..4 {
        let session = checked(&path, &fixed);
        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        for d in lints(&session) {
            let fix = (fixes_of(&session.sources, d).into_iter())
                .find(|f| f.kind == FixKind::Lint)
                .unwrap_or_else(|| panic!("no fix for {d:?}"));
            for e in &fix.edits {
                let from = offset_at(&fixed, e.range[0], e.range[1]);
                let to = offset_at(&fixed, e.range[2], e.range[3]);
                if edits.iter().all(|&(f, t, _)| to <= f || t <= from) {
                    edits.push((from, to, e.new_text.clone()));
                }
            }
        }
        if edits.is_empty() {
            break;
        }
        edits.sort_by_key(|e| std::cmp::Reverse(e.0));
        for (from, to, new_text) in edits {
            fixed.replace_range(from..to, &new_text);
        }
    }
    assert!(
        fixed.contains("\nimport Std (List, Nat)\nimport Std.List (length)\n\n-- Fires on"),
        "{fixed}"
    );
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "{fixed}\n{:#?}", lints(&after));
    assert_eq!(hashes(&before, &text), hashes(&after, &fixed), "{fixed}");
}

#[test]
fn unused_import_stays_quiet_where_each_name_is_used() {
    let (path, text) = example("lint-unused-import-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

/// The members of a mutual group are checked together, then linted one by
/// one: each member's lints read the facts the checker noted for it, the
/// second's as well as the first's (SW-6516).
#[test]
fn every_member_of_a_mutual_group_gets_its_fact_based_lints() {
    let text = "def even: Nat → Bool\n  | Zero => 1 / 2 == 0\n  | Succ n => odd n\n\n\
                def odd: Nat → Bool\n  | Zero => 7 / 2 == 3\n  | Succ n => even n\n";
    let session = checked("mutual.sw", text);
    let messages: Vec<&str> = (lints(&session).into_iter())
        .filter(|d| d.code == "L-LITERAL-DIVISION")
        .map(|d| d.message.as_str())
        .collect();
    assert_eq!(
        messages,
        [
            "`1 / 2` is `Nat` division, which rounds down to `0`",
            "`7 / 2` is `Nat` division, which rounds down to `3`",
        ],
        "{:#?}",
        lints(&session)
    );
}

/// `bool-false-prop` fires on a `False` or `True` read as a proposition,
/// and its fix (`Void`, `Unit`) checks and has nothing left to report. The
/// statement's term changes, so hashes are not compared.
#[test]
fn bool_false_prop_fixes_write_void_and_unit_and_check_again() {
    let name = "lint-bool-false-prop.sw";
    let (path, text) = example(name);
    let before = checked(&path, &text);
    let found = lints(&before);
    assert_eq!(found.len(), 4, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-BOOL-FALSE-PROP"));
    let fixed = with_fixes(name, &text, &before);
    for written in [
        "(h: n < 0): Void :=",
        "p → Void → p",
        "(both: n ≥ 0 ∧ Unit)",
        "(h: Void): n = n",
    ] {
        assert!(fixed.contains(written), "{written}\n{fixed}");
    }
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "{fixed}\n{:#?}", lints(&after));
}

#[test]
fn bool_false_prop_stays_quiet_where_the_bool_is_meant() {
    let (path, text) = example("lint-bool-false-prop-not-firing.sw");
    let session = checked(&path, &text);
    let found: Vec<_> = (lints(&session).into_iter())
        .filter(|d| d.code == "L-BOOL-FALSE-PROP")
        .collect();
    assert!(found.is_empty(), "{found:#?}");
}

/// `matches` gives a pure `Bool`, so a definition with an effectful result
/// isn't offered it (SW-6539).
#[test]
fn matches_stays_quiet_where_its_form_cannot_express_the_definition() {
    let (path, text) = example("lint-matches-not-firing.sw");
    let session = checked(&path, &text);
    let found: Vec<_> = (lints(&session).into_iter())
        .filter(|d| d.code == "L-MATCHES")
        .collect();
    assert!(found.is_empty(), "{found:#?}");
}

fn redundant(text: &str) -> usize {
    let session = checked("redundant.sw", text);
    (lints(&session).iter())
        .filter(|d| d.code == "L-REDUNDANT-BRACKETS")
        .count()
}

#[test]
fn redundant_brackets_fire_on_each_atom_and_the_fix_keeps_every_hash() {
    let (path, text) = example("lint-redundant-brackets.sw");
    let before = checked(&path, &text);
    let found = lints(&before);
    assert_eq!(found.len(), 18, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-REDUNDANT-BRACKETS"));
    let mut fixed = with_fixes("lint-redundant-brackets.sw", &text, &before);
    let mut after = checked(&path, &fixed);
    // Brackets round brackets: the outer pair goes first, then the inner.
    let left = lints(&after);
    assert_eq!(left.len(), 1, "{left:#?}");
    assert!(fixed.contains("add3 (n) n n"), "{fixed}");
    fixed = with_fixes("lint-redundant-brackets.sw", &fixed, &after);
    after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "fixed, still has lints:\n{fixed}");
    for piece in [
        "add3 n xs.length n",
        "add3 1 n n",
        "n + xs.length * 2",
        "\"hello \" ++ name ++ \" there\"",
        "add3 n n n",
        "List.append [1, 2] xs",
        "Point.x { x = n, y = 0 }",
        "Pair.fst (n, 2)",
        "add3 (n: Nat) n n",
        "xs.map Option.Some",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    assert_eq!(hashes(&before, &text), hashes(&after, &fixed), "{fixed}");
}

#[test]
fn redundant_brackets_stay_quiet_where_dropping_them_would_matter() {
    let (path, text) = example("lint-redundant-brackets-not-firing.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    assert!(found.is_empty(), "{found:#?}");
}

/// The cases of the hint's description one by one, each fixed and compared by
/// hash: a function with a default, a method, and a bracket that shares a
/// line with other text.
#[test]
fn redundant_brackets_keep_the_term_where_they_fire() {
    let base = "import Std (List, Nat)\n\n\
                def withDefault (a: Nat := 1): Nat := a + 1\n\n\
                def twice (f: Nat -> Nat) (x: Nat): Nat := f (f x)\n\n";
    for body in [
        "def usesDefault: Nat := twice (n => n) (withDefault)",
        "def usesName (xs: List Nat): Nat := xs.foldLeft 0 (Nat.add)",
        "def usesField (xs: List Nat): Nat := twice (n => n + 1) (xs.length)",
        "def usesNumber: Nat := twice (n => n + 1) (3)",
        "def usesOperand (xs: List Nat): Bool := (xs.length) == (3)",
        "def below (n k: Nat) (h: n < k): Nat := n\n\n\
         def usesArithmetic (n: Nat): Nat := below n (n + 1) (arithmetic)",
        "def square (n: Nat) (h: n * n = n * n): Nat := n\n\n\
         def usesAlgebra (n: Nat): Nat := square n (algebra)",
        "def square (n: Nat) (h: n = n): Nat := n\n\n\
         def usesCases (n: Nat): Nat := square n (cases)",
    ] {
        let text = format!("{base}{body}\n");
        let before = checked("redundant.sw", &text);
        assert!(!lints(&before).is_empty(), "no lint in {body}");
        let fixed = with_fixes("redundant.sw", &text, &before);
        let after = checked("redundant.sw", &fixed);
        assert!(lints(&after).is_empty(), "fixed, still has lints:\n{fixed}");
        assert_eq!(hashes(&before, &text), hashes(&after, &fixed), "{fixed}");
    }
}

#[test]
fn redundant_brackets_are_not_found_in_the_unsafe_cases() {
    let base = "import Std (Int, List, Nat)\n\ndef add2 (a: Nat) (b: Nat): Nat := a + b\n\n";
    for (body, count) in [
        // Not one piece.
        ("def a (n: Nat): Nat := add2 (n + 1) n", 0),
        ("def a (n: Nat): Nat := add2 (add2 n n) n", 0),
        ("def a (n: Nat): List Nat := [1, 2].map (x => x + n)", 0),
        // A negative numeral is a prefix operator's, not a literal.
        ("def a (i: Int): Int := (-1) + i", 0),
        // No blank or bracket on one side, so dropping them would join tokens.
        ("def a (n: Nat): Nat := add2(n) n", 0),
        ("def a (n: Nat): Nat := (n)+1", 0),
        // Written over a comment or several lines.
        ("def a (n: Nat): Nat := add2 (n -- why\n  ) n", 0),
        ("def a (n: Nat): Nat :=\n  add2 (\n    n) n", 0),
        // Round the head, or a receiver.
        ("def a (n: Nat): Nat := (add2) n n", 0),
        ("def a (xs: List Nat): Nat := (xs).length", 0),
        // These are found, with a blank inside dropped too.
        ("def a (n: Nat): Nat := add2 ( n ) n", 1),
        ("def a (n: Nat): Nat := add2 (n)\n  n", 1),
        // A keyword that is a whole proof is one piece, but not where it
        // would take what comes next as its own.
        (
            "def a: 1 < 2 → List Nat → Nat := _ _ => 1\n\ndef b: Nat := a (arithmetic) [1]",
            0,
        ),
        (
            "def a: 1 = 1 → List Nat → Nat := _ _ => 1\n\ndef b: Nat := a (algebra)\n  -- why\n  [1]",
            0,
        ),
        (
            "def a: 1 = 1 → Bool := _ => True\n\ndef b: Nat := if a (cases) then 1 else 2",
            0,
        ),
        (
            "def a: 1 < 2 → Bool := _ => True\n\ndef b: Nat := if a (arithmetic) then 1 else 2",
            1,
        ),
        (
            "def a: 1 < 2 → Nat → Nat := _ n => n\n\ndef b: Nat := a (arithmetic) 1",
            1,
        ),
        (
            "def a (n: Nat): 1 < 2 → Nat := _ => n\n\ndef b: Nat := a 1 (arithmetic [Nat.zeroLe 1])",
            0,
        ),
    ] {
        assert_eq!(redundant(&format!("{base}{body}\n")), count, "{body}");
    }
}

/// A declaration beside an `import N (..)` of a project namespace that
/// brings the same name warns, at the declaration; the same beside a
/// library `(..)` import (`size` and `Std.Map`) doesn't (SW-6714).
#[test]
fn import_shadow_warns_for_a_project_import_and_not_a_library_one() {
    let root = project("accept/lint-import-shadow");
    let mut session = Session::with_test_library();
    let files = DiskFiles { root };
    if let Err(errors) = session.load_project(&files, "lint-import-shadow", &Target::Everything) {
        panic!("{errors:#?}");
    }
    let found: Vec<(&str, String, u32)> = (lints(&session).iter())
        .map(|d| {
            let label = &d.labels[0];
            let name = session.sources.get(label.span.file).name.clone();
            (d.code, name, label.span.start)
        })
        .collect();
    let text = std::fs::read_to_string(project("accept/lint-import-shadow/src/use.sw")).unwrap();
    let helper = text.find("def helper").unwrap() as u32 + 4;
    assert_eq!(
        found,
        [(
            "L-IMPORT-SHADOW",
            "lint-import-shadow/src/use.sw".to_string(),
            helper
        )],
        "{:#?}",
        lints(&session)
    );
    assert!(
        lints(&session)[0]
            .message
            .starts_with("`helper` here means this declaration, not `Lib.helper`"),
        "{:#?}",
        lints(&session)
    );
}

/// A handler that reads and then writes, in a namespace that doesn't run it,
/// is reported where another namespace runs it with no transaction round it,
/// by its own name, and nowhere if each that runs it has one (SW-8559). One
/// that hands a server what it read before is reported itself: no caller could
/// put that right (SW-8829).
#[test]
fn a_split_transaction_in_a_handler_is_its_callers_to_answer_for() {
    let root = project("accept/lint-split-callers");
    let mut session = Session::with_test_library();
    let files = DiskFiles { root };
    if let Err(errors) = session.load_project(&files, "lint-split-callers", &Target::Everything) {
        panic!("{errors:#?}");
    }
    let mut found: Vec<&str> = (lints(&session).iter())
        .filter(|d| d.code == "L-SPLIT-TRANSACTION")
        .map(|d| d.message.split_once(", which").map_or(&*d.message, |m| m.0))
        .collect();
    found.sort();
    assert_eq!(
        found,
        [
            "`Desk.wrongHelper` runs `Rooms.helper`",
            "`Desk.wrongTwice` runs `Rooms.booked`",
            "`Desk.wrong` runs `Rooms.booked`",
            "`Front.counting` changes the database because of what it read there, and somebody \
             else may change it in between",
        ],
        "{:#?}",
        lints(&session)
    );
}

/// A file whose only syntax error is an `import` that didn't parse gets no
/// import lints, as a file with a failed declaration gets none (SW-7190).
#[test]
fn a_failed_import_turns_the_import_lints_off() {
    let lint_codes = |errors: &[Diagnostic]| -> Vec<String> {
        (errors.iter())
            .filter(|d| d.code.starts_with("L-"))
            .map(|d| d.code.to_string())
            .collect()
    };
    let mut session = Session::with_test_library();
    let text = "import Std (Bool)\nimport Std (\n\ndef good: Nat := 1\n";
    let Err(errors) = session.load("failed-import.sw", text) else {
        panic!("the failed import is a syntax error");
    };
    assert!(lint_codes(&errors).is_empty(), "{errors:#?}");

    let mut session = Session::with_test_library();
    let files = vec![
        (
            "src/lib.sw".to_string(),
            "namespace Lib\n\ndef helper (n: Nat): Nat := n + 1\n".to_string(),
        ),
        (
            "src/use.sw".to_string(),
            "namespace Use\n\nimport Lib (..)\nimport Std (\n\n\
             def helper (n: Nat): Nat := n + 2\n\n\
             def total: Nat := helper 1\n"
                .to_string(),
        ),
    ];
    let Err(errors) =
        session.load_project_sources("failed-import-shadow", files, &Target::Everything)
    else {
        panic!("the failed import is a syntax error");
    };
    assert!(lint_codes(&errors).is_empty(), "{errors:#?}");
}

/// `option-map` on an arm that is a block (`let`s, then `Some e` or an
/// `Option`): the lambda keeps the block's lines, `Some` comes off the last
/// one and the hint says `.map`; the fixed text parses and checks (SW-6846).
#[test]
fn option_map_fix_keeps_a_block_arm() {
    let text = r#"import Std (Nat, Option)

def pairUp (equals: Option Nat) (k: Nat): Option (Nat, Nat) :=
  let r :=
    match equals with
      | Some word =>
        let value := word + k
        Some (word, value)
      | None => None
  r

def chain (o: Option Nat) (k: Nat): Option Nat :=
  let r :=
    match o with
      | Some x =>
        let y := x + k
        if y > 3 then Some y else None
      | None => None
  r
"#;
    let before = checked("block-arm.sw", text);
    let found = lints(&before);
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(found[0].message.contains(".map"), "{found:#?}");
    assert!(found[1].message.contains(".flatMap"), "{found:#?}");
    let fixed = with_fixes("block-arm.sw", text, &before);
    let expected = r#"def pairUp (equals: Option Nat) (k: Nat): Option (Nat, Nat) :=
  let r :=
    equals.map (word =>
        let value := word + k
        (word, value))
  r"#;
    assert!(fixed.contains(expected), "{fixed}");
    assert!(
        fixed.contains(
            "o.flatMap (x =>\n        let y := x + k\n        if y > 3 then Some y else None)"
        ),
        "{fixed}"
    );
    let after = checked("block-arm.sw", &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
}

/// `option-map` where the `Some` arm's value is `Some { … }` (braces after
/// the constructor, one line or several): `.map`, not `.flatMap (x => Some
/// { … })` (SW-6863).
#[test]
fn option_map_takes_some_with_a_record_as_map() {
    let text = r#"import Std (Nat, Option)

type Pair = { first: Nat, second: Nat }

def either (x y: Option Nat): Option Pair :=
  let one :=
    match x with
      | Some n => Some { first = n, second = 0 }
      | None => None
  let two :=
    match y with
      | Some m =>
        Some {
          first = 0,
          second = m
        }
      | None => None
  one.orElse two
"#;
    let before = checked("some-record.sw", text);
    let found = lints(&before);
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(
        found.iter().all(|d| d.message.contains(".map")),
        "{found:#?}"
    );
    let fixed = with_fixes("some-record.sw", text, &before);
    assert!(!fixed.contains("flatMap"), "{fixed}");
    assert!(
        fixed.contains("x.map (n => { first = n, second = 0 })"),
        "{fixed}"
    );
    let after = checked("some-record.sw", &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
}

/// `method-section` on the pipe form, `x |> .f args` and `x.f |> .g`: the
/// section is the receiver's fields then the piped one's, `.f.g`, not the
/// section `.f` piped into `.g` (SW-6846).
#[test]
fn method_section_fix_takes_the_pipe_form() {
    let text = r#"import Std (List, Nat, Option)

def a (xs: List (Option Nat)): List Nat := xs.map (o => o |> .getOrElse 0)

def b (xs: List (List Nat)): List Nat := xs.map (o => o |> .sum)

def c (xs: List (Nat, List Nat)): List Nat := xs.map (o => o.snd |> .sum)

def d (xs: List (Nat, Option Nat)): List Nat := xs.map (o => o.snd |> .getOrElse 0)
"#;
    let before = checked("pipe.sw", text);
    assert_eq!(lints(&before).len(), 4, "{:#?}", lints(&before));
    let fixed = with_fixes("pipe.sw", text, &before);
    for piece in [
        "xs.map (.getOrElse 0)",
        "xs.map .sum",
        "xs.map .snd.sum",
        "xs.map (.snd.getOrElse 0)",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    let after = checked("pipe.sw", &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
}

/// `named-arguments` on a call whose last argument is in brackets (a span
/// stops before that bracket), in a `let` block, a `Prop` definition's `∃`
/// body and over several lines: each is named, as the call at the top of a
/// definition is (SW-6850).
#[test]
fn named_arguments_fix_takes_a_call_ending_in_a_bracket() {
    let text = r#"import Std (List, Nat)

def area (width: Nat) (height: Nat) (depth: Nat): Nat := width * height * depth

def inList: Nat := area 3 4 (List.length [1, 2])

def afterList: Nat :=
  let xs := [1, 2, 3]
  area 3 4 (xs.length + 1)

def isArea (n: Nat): Prop := ∃ (k: Nat) => area 3 4 (k + 1) = n

def spread: Nat :=
  area 3 4
    (List.length
      [1, 2])
"#;
    let before = checked("named.sw", text);
    assert_eq!(lints(&before).len(), 4, "{:#?}", lints(&before));
    let fixed = with_fixes("named.sw", text, &before);
    for piece in [
        "area (width := 3) (height := 4) (List.length [1, 2])",
        "area (width := 3) (height := 4) (xs.length + 1)",
        "area (width := 3) (height := 4) (k + 1) = n",
        "area (width := 3) (height := 4)\n    (List.length\n      [1, 2])",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    let after = checked("named.sw", &fixed);
    assert!(lints(&after).is_empty(), "{fixed}");
}

/// A fix reads pieces of the written text by the spans the parser gives, which
/// stop before the bracket closing a last argument. These are the cases where
/// the text a fix wrote used not to parse, so the fix wasn't applied
/// (SW-6829): a binder type that ends in a bracketed argument, a function
/// that is a lambda over a tuple with brackets in its body, and a record's
/// head and tail that are calls ending in a bracketed argument.
#[test]
fn fixes_keep_the_brackets_a_span_stops_inside() {
    let cases: [(&str, &str, &[&str]); 3] = [
        (
            "bounded-forall",
            "import Std (Fin, List, Nat)\n\n\
             type Cave = { width: Nat, rows: List (List (Fin 10)) }\n\n\
             def Rectangle (cave: Cave): Prop :=\n  \
             0 < cave.width ∧ (∀ (row: List (Fin 10)) => row ∈ cave.rows → row.length = cave.width)\n",
            &["(∀ (row ∈ cave.rows) => row.length = cave.width)"],
        ),
        (
            "sum-by",
            "import Std (List, Nat)\n\n\
             def weighted (xs: List Nat) (k: Nat): Nat :=\n  \
             xs.withIndex.map ((j, x) => x * (j + k)) |> .sum\n",
            &["xs.withIndex.sumBy ((j, x) => x * (j + k))"],
        ),
        (
            "nonempty-brackets",
            "import Std (Int, NonEmptyList)\n\n\
             type Coords = { x: Int, y: Int }\n\n\
             def down (x y: Int): Coords := { x = x, y = y }\n\n\
             def points: NonEmptyList Coords :=\n  \
             { head = down 3 (-2), tail = [down (-4) 5, down 0 0] }\n",
            &["[down 3 (-2), down (-4) 5, down 0 0]"],
        ),
    ];
    for (lint, text, pieces) in cases {
        let before = checked("brackets.sw", text);
        let found: Vec<_> = (lints(&before).into_iter())
            .filter(|d| d.code.to_lowercase() == format!("l-{lint}"))
            .collect();
        assert_eq!(found.len(), 1, "{lint}: {found:#?}");
        let fixed = with_fixes("brackets.sw", text, &before);
        for piece in pieces {
            assert!(fixed.contains(piece), "{lint}: no `{piece}` in\n{fixed}");
        }
        let after = checked("brackets.sw", &fixed);
        assert!(
            lints(&after)
                .iter()
                .all(|d| d.code.to_lowercase() != format!("l-{lint}")),
            "{lint}: fixed, still has it:\n{fixed}"
        );
    }
}

/// `at` is reserved after a rewrite rule, so `rewrite f (at) then …` needs its
/// brackets to pass the local `at` as an argument; any other name's brackets
/// there are still redundant (SW-6829).
#[test]
fn redundant_brackets_keep_at_after_a_rewrite_rule() {
    let base = "import Std (Nat)\n\n\
                def double (n: Nat): Nat := n + n\n\n\
                theorem doubleIsSum ∀ (n: Nat): double n = n + n := byComputing\n\n";
    for (body, count) in [
        (
            "theorem a ∀ (at: Nat): double at = at + at :=\n  rewrite doubleIsSum (at) then byComputing",
            0,
        ),
        (
            "theorem a ∀ (m: Nat): double m = m + m :=\n  rewrite doubleIsSum (m) then byComputing",
            1,
        ),
    ] {
        assert_eq!(redundant(&format!("{base}{body}\n")), count, "{body}");
    }
}

/// The codes of the lints `text` draws, in source order.
fn lint_codes(name: &str, text: &str) -> Vec<&'static str> {
    lints(&checked(name, text)).iter().map(|d| d.code).collect()
}

/// A theorem, a `Prop` definition and a proof term in a program state what
/// division by zero gives without computing it; a program's `/ 0` still warns
/// (SW-6839, T2).
#[test]
fn literal_zero_divisor_stays_quiet_in_statements() {
    let text = "import Std (Nat)\n\n\
def quotient (n: Nat): Nat := n / 0\n\n\
theorem quotientZero ∀ (n: Nat): n / 0 = 0 := Nat.divZero n\n\n\
def DividesToZero (n: Nat): Prop := n % 0 = n\n";
    assert_eq!(
        lint_codes("zero-divisor.sw", text),
        vec!["L-LITERAL-ZERO-DIVISOR"]
    );
}

/// `to-set` stays quiet in a theorem or `Prop` definition, which says
/// `Set.fromList` by name; a program's call still warns (SW-6839, T3).
#[test]
fn to_set_stays_quiet_in_statements() {
    let text = "import Std (List, Nat, Set)\n\n\
def distinct (xs: List Nat): Set Nat := Set.fromList xs\n\n\
theorem sameSet ∀ (xs: List Nat): Set.fromList xs = Set.fromList xs := byComputing\n\n\
def Built (xs: List Nat): Prop := Set.fromList xs = Set.fromList xs\n";
    assert_eq!(lint_codes("to-set.sw", text), vec!["L-TO-SET"]);
}

/// A lambda that builds a type is no composition (`ProofBox ∘ p` needs the
/// type former's argument), and one that builds a value still is (SW-6839, T4).
#[test]
fn compose_stays_quiet_where_the_lambda_builds_a_type() {
    let text = "import Std (List, Nat)\n\n\
type ProofBox (p: Prop) = { proof: p }\n\n\
def boxes (p: Nat → Prop): Nat → Type := x => ProofBox (p x)\n\n\
def double (n: Nat): Nat := n * 2\n\n\
def inc (n: Nat): Nat := n + 1\n\n\
def bumped (xs: List Nat): List Nat := xs.map (n => double (inc n))\n";
    let session = checked("compose-type.sw", text);
    let found = lints(&session);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert!(found[0].message.contains("double ∘ inc"), "{found:#?}");
}

/// `option-map` stays quiet where the `Some` arm calls the definition or its
/// mutual group (a tail call a `.flatMap` would take out of tail position),
/// and on a definition's whole body (its equations stay); a match elsewhere in
/// a body still fires (SW-6839, T5, T-O1, T-O2).
#[test]
fn option_map_stays_quiet_on_recursion_and_whole_bodies() {
    let text = r#"import Std (List, Nat, Option)

@[tailrec]
def sumAll (f: Nat → Option Nat) (total: Nat): List Nat → Option Nat
  | [] => Some total
  | [x, ..xs] =>
    match f x with
      | Some y => sumAll f (total + y) xs
      | None => None

def bump (o: Option Nat): Option Nat := match o with
  | Some x => Some (x + 1)
  | None => None

def bumpIf (flag: Bool) (o: Option Nat): Option Nat :=
  if flag then
    match o with
      | Some x => Some (x + 1)
      | None => None
  else o
"#;
    assert_eq!(lint_codes("option-map.sw", text), vec!["L-OPTION-MAP"]);
}

/// `matches` leaves a definition whose whole body is a match, or a lambda
/// that only matches, alone, like `match-some`; a lambda passed on still
/// fires (SW-6839, T6; SW-6813).
#[test]
fn matches_stays_quiet_on_a_definitions_whole_body() {
    let text = r#"import Std (List, Nat, Bool)

def isZero (n: Nat): Bool := match n with
  | 0 => True
  | _ => False

def isOne: Nat → Bool := n => match n with
  | 1 => True
  | _ => False

def zeros (xs: List Nat): List Nat := xs.filter (n =>
  match n with
    | 0 => True
    | _ => False)
"#;
    assert_eq!(lint_codes("matches.sw", text), vec!["L-MATCHES"]);
}

/// A bracket in a character or a text is no bracket of the code's: the fix is
/// there, whichever way they'd be out of balance (SW-9084).
#[test]
fn matches_has_its_fix_where_a_pattern_is_a_bracket() {
    for (pattern, body) in [("'('", "True"), ("')'", "True"), ("'a'", "c != ')'")] {
        let text = format!(
            "import Std (Bool, Char, List)\n\n\
             def kept (cs: List Char) (c: Char): List Char := cs.filter (x =>\n  \
             match x with\n    | {pattern} => {body}\n    | 'z' => True\n    | _ => False)\n"
        );
        let before = checked("matches.sw", &text);
        assert_eq!(lints(&before).len(), 1, "{text}");
        let fixed = with_fixes("matches.sw", &text, &before);
        assert!(fixed.contains("cs.filter (matches"), "{fixed}");
        let after = checked("matches.sw", &fixed);
        assert!(lints(&after).iter().all(|d| d.code != "L-MATCHES"));
        assert_eq!(hashes(&before, &text), hashes(&after, &fixed), "{fixed}");
    }
}

/// `sum-by` is about speed, so it stays quiet in a definition that only a
/// theorem, a `Prop` definition or a test uses; one a program uses still
/// fires (SW-6839, T9).
#[test]
fn sum_by_stays_quiet_in_a_definition_only_specs_use() {
    let text = "namespace X\n\nimport Std (List, Nat)\n\n\
def specTotal (xs: List Nat): Nat := xs.map (x => x * 2) |> .sum\n\n\
def Total (xs: List Nat) (n: Nat): Prop := specTotal xs = n\n\n\
def runTotal (xs: List Nat): Nat := xs.map (x => x * 3) |> .sum\n\n\
def report (xs: List Nat): Nat := runTotal xs\n";
    assert_eq!(lint_codes("sum-by.sw", text), vec!["L-SUM-BY"]);
}

/// A theorem's statement uses a definition as surely as its proof does, so
/// `sum-by` stays quiet in one that only a statement uses (SW-6901).
#[test]
fn sum_by_stays_quiet_in_a_theorem_statement() {
    let text = "namespace X\n\nimport Std (List, Nat)\n\n\
def specTotal (xs: List Nat): Nat := xs.map (x => x * 2) |> .sum\n\n\
theorem specTotalNil: specTotal [] = 0 := byComputing\n";
    assert_eq!(lint_codes("sum-by-statement.sw", text), Vec::<&str>::new());
}

/// A use in an ordinary definition's type is a program use, so `sum-by`
/// still fires on a definition a program's type and a theorem's statement
/// use (SW-6901).
#[test]
fn sum_by_fires_when_a_definitions_type_uses_it() {
    let text = "namespace X\n\nimport Std (List, Nat)\n\n\
def specTotal (xs: List Nat): Nat := xs.map (x => x * 2) |> .sum\n\n\
def check (pf: specTotal [] = 0): Nat := 0\n\n\
theorem specTotalNil: specTotal [] = 0 := byComputing\n";
    assert_eq!(lint_codes("sum-by-type.sw", text), vec!["L-SUM-BY"]);
}

/// A map element type noted by a declaration part that then fails must not
/// outlive the metavariable store it mentions when the next part of the same
/// group finishes and settles the map elements for `L-SUM-BY` (SW-7267,
/// SW-7252). The `map` is inside a lambda so the failing body is not first
/// tried and undone as a whole performing expression; `first` and `second`
/// are a mutual group, so `second`'s finish settles the note `first` left.
#[test]
fn a_failed_map_note_does_not_outlive_its_metavariables() {
    let text = r#"namespace X

import Std (List, Nat)

def first (n: Nat): Nat :=
  let f := (k: Nat) => [1, 2].map (x => x + k)
  let zs := second n
  True

def second (n: Nat): Nat := first n
"#;
    let mut session = Session::new();
    let errors = session.load("failed-map-note.sw", text).unwrap_err();
    let codes: Vec<&str> = errors.iter().map(|d| d.code).collect();
    assert!(codes.contains(&"E-TYPE-MISMATCH"), "{codes:?}");
}

/// An `@[allow "sum-by"]` on a definition only spec code uses silences
/// nothing, since the hint stays quiet there: it is reported unused
/// (SW-6851).
#[test]
fn an_allow_on_a_spec_only_definition_is_reported_unused() {
    let text = "namespace X\n\nimport Std (List, Nat)\n\n\
@[allow \"sum-by\"]\n\
def specTotal (xs: List Nat): Nat := xs.map (x => x * 2) |> .sum\n\n\
def Total (xs: List Nat) (n: Nat): Prop := specTotal xs = n\n";
    assert_eq!(
        lint_codes("spec-only-allow.sw", text),
        vec!["L-ALLOW-UNUSED"]
    );
}

/// The same allow on a spec-only definition that draws no hint is reported
/// once, by the allow audit, and not a second time here (SW-6851).
#[test]
fn an_allow_on_a_spec_only_definition_that_draws_no_hint_is_reported_once() {
    let text = "namespace X\n\nimport Std (Nat)\n\n\
@[allow \"sum-by\"]\n\
def helper (n: Nat): Nat := n + 1\n\n\
def Total (n: Nat): Prop := helper n = n\n";
    assert_eq!(
        lint_codes("spec-only-allow-none.sw", text),
        vec!["L-ALLOW-UNUSED"]
    );
}

/// `product-by` fires on each spelling of a `map` straight into a `product`,
/// on a list and a `NonEmptyList`, and its fix writes `productBy` (SW-6855).
#[test]
fn product_by_fires_and_fixes_each_spelling() {
    let text = r#"import Std (List, Nat, NonEmptyList)

def dotted (xs: List Nat): Nat := (xs.map (x => x + 1)).product

def piped (xs: List Nat): Nat := xs.map (x => x + 2) |> .product

def allPiped (xs: List Nat): Nat := xs |> .map (x => x + 3) |> .product

def applied (xs: List Nat): Nat := List.product (xs.map (x => x + 4))

def pipedIntoProduct (xs: List Nat): Nat := xs.map (x => x + 5) |> List.product

def nonEmpty (xs: NonEmptyList Nat): Nat := (xs.map (x => x + 6)).product
"#;
    let before = checked("product-by.sw", text);
    let found: Vec<_> = (lints(&before).into_iter())
        .filter(|d| d.code == "L-PRODUCT-BY")
        .collect();
    assert_eq!(found.len(), 6, "{found:#?}");
    let fixed = with_fixes("product-by.sw", text, &before);
    for piece in [
        "Nat := xs.productBy (x => x + 1)\n",
        "Nat := xs.productBy (x => x + 2)\n",
        "Nat := xs.productBy (x => x + 3)\n",
        "Nat := xs.productBy (x => x + 4)\n",
        "Nat := xs.productBy (x => x + 5)\n",
        "Nat := xs.productBy (x => x + 6)\n",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    let after = checked("product-by.sw", &fixed);
    assert!(
        lints(&after).iter().all(|d| d.code != "L-PRODUCT-BY"),
        "fixed, still has it:\n{fixed}"
    );
}

/// `product-by` stays quiet for a user's own `map` or `product`, a named
/// mapped list, `productBy` already written, an allowed
/// definition, and statements (a theorem, a `Prop` definition); and in a
/// definition only specs use, while one a program uses fires (SW-6855).
#[test]
fn product_by_stays_quiet_where_it_is_not_its_case() {
    let text = r#"import Std (List, Nat)

type Bag = { items: List Nat }

def Bag.map (bag: Bag) (f: Nat → Nat): List Nat := bag.items.map f

def Bag.product (xs: List Nat): Nat := xs.length

def ownMap (bag: Bag): Nat := (bag.map (x => x + 1)).product

def ownProduct (xs: List Nat): Nat := Bag.product (xs.map (x => x + 1))

def named (xs: List Nat): Nat :=
  let ys := xs.map (x => x + 1)
  ys.product + ys.length

def written (xs: List Nat): Nat := xs.productBy (x => x + 1)

def plain (xs: List Nat): Nat := xs.product

@[allow "product-by"]
def allowed (xs: List Nat): Nat := (xs.map (x => x + 1)).product

def Total (xs: List Nat) (total: Nat): Prop := total = List.product (xs.map (x => x + 1))

theorem totalIsProductBy ∀ (xs: List Nat): List.product (xs.map (x => x + 1)) = xs.productBy (x => x + 1) :=
  List.productMap xs (x => x + 1)
"#;
    assert_eq!(lint_codes("product-by-quiet.sw", text), Vec::<&str>::new());
    let spec = "namespace X\n\nimport Std (List, Nat)\n\n\
def specTotal (xs: List Nat): Nat := xs.map (x => x * 2) |> .product\n\n\
def Total (xs: List Nat) (n: Nat): Prop := specTotal xs = n\n\n\
def runTotal (xs: List Nat): Nat := xs.map (x => x * 3) |> .product\n\n\
def report (xs: List Nat): Nat := runTotal xs\n";
    assert_eq!(lint_codes("product-by.sw", spec), vec!["L-PRODUCT-BY"]);
}

/// `flat-map` fires on each spelling of a `map` straight into a `concat`, on
/// a list and a `NonEmptyList`, with a pure or a failing function, and its
/// fix writes `flatMap` (SW-7504).
#[test]
fn flat_map_fires_and_fixes_each_spelling() {
    let text = r#"import Std (Fail, List, Nat, NonEmptyList)

def twice (x: Nat): {Fail} List Nat := if x < 9 then [x, x] else Fail.fail "big"

def dotted (xs: List Nat): List Nat := (xs.map (x => [x + 1])).concat

def piped (xs: List Nat): List Nat := xs.map (x => [x + 2]) |> .concat

def allPiped (xs: List Nat): List Nat := xs |> .map (x => [x + 3]) |> .concat

def applied (xs: List Nat): List Nat := List.concat (xs.map (x => [x + 4]))

def pipedIntoConcat (xs: List Nat): List Nat := xs.map (x => [x + 5]) |> List.concat

def nonEmpty (xs: NonEmptyList Nat): List Nat := (xs.map (x => [x + 6])).concat

def failing (xs: List Nat): {Fail} List Nat := (xs.map twice).concat
"#;
    let before = checked("flat-map.sw", text);
    let found: Vec<_> = (lints(&before).into_iter())
        .filter(|d| d.code == "L-FLAT-MAP")
        .collect();
    assert_eq!(found.len(), 7, "{found:#?}");
    let fixed = with_fixes("flat-map.sw", text, &before);
    for piece in [
        "List Nat := xs.flatMap (x => [x + 1])\n",
        "List Nat := xs.flatMap (x => [x + 2])\n",
        "List Nat := xs.flatMap (x => [x + 3])\n",
        "List Nat := xs.flatMap (x => [x + 4])\n",
        "List Nat := xs.flatMap (x => [x + 5])\n",
        "List Nat := xs.flatMap (x => [x + 6])\n",
        "List Nat := xs.flatMap twice\n",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    let after = checked("flat-map.sw", &fixed);
    assert!(
        lints(&after).iter().all(|d| d.code != "L-FLAT-MAP"),
        "fixed, still has it:\n{fixed}"
    );
}

/// `flat-map` stays quiet for a user's own `map` or `concat`, a named mapped
/// list, a `concat` of no `map`, an allowed definition, statements, and in a
/// definition only specs use, while one a program uses fires (SW-7504).
#[test]
fn flat_map_stays_quiet_where_it_is_not_its_case() {
    let text = r#"import Std (List, Nat)

type Bag = { items: List Nat }

def Bag.map (bag: Bag) (f: Nat → List Nat): List (List Nat) := bag.items.map f

def Bag.concat (xss: List (List Nat)): List Nat := []

def ownMap (bag: Bag): List Nat := (bag.map (x => [x])).concat

def ownConcat (xs: List Nat): List Nat := Bag.concat (xs.map (x => [x]))

def named (xs: List Nat): Nat :=
  let ys := xs.map (x => [x])
  ys.concat.length + ys.length

def plain (xss: List (List Nat)): List Nat := xss.concat

@[allow "flat-map"]
def allowed (xs: List Nat): List Nat := (xs.map (x => [x])).concat

def Joined (xs: List Nat) (all: List Nat): Prop := all = List.concat (xs.map (x => [x]))

theorem joinedIsFlatMap ∀ (xs: List Nat): List.concat (xs.map (x => [x])) = xs.flatMap (x => [x]) :=
  (List.flatMapEqConcatMap (x => [x]) xs).flipped
"#;
    assert_eq!(lint_codes("flat-map-quiet.sw", text), Vec::<&str>::new());
    let spec = "namespace X\n\nimport Std (List, Nat)\n\n\
def specAll (xs: List Nat): List Nat := xs.map (x => [x, x]) |> .concat\n\n\
def Joined (xs: List Nat) (all: List Nat): Prop := specAll xs = all\n\n\n\
def runAll (xs: List Nat): List Nat := xs.map (x => [x]) |> .concat\n\n\
def report (xs: List Nat): List Nat := runAll xs\n";
    assert_eq!(lint_codes("flat-map.sw", spec), vec!["L-FLAT-MAP"]);
}

/// `non-empty-method` fires on `xs.toList.f …`, `xs.toList |> .f …` and
/// `List.f xs.toList …` for a `NonEmptyList` and a method it has, and its fix drops the `.toList`; a `List`'s own call, a
/// method with no twin of the same meaning (`maximum`) and an allowed
/// definition stay quiet (SW-6870).
#[test]
fn non_empty_method_fires_fixes_and_stays_quiet() {
    let text = r#"import Std (List, Nat, NonEmptyList, Option)

def found (xs: NonEmptyList Nat): Option Nat := xs.toList.find (x => x > 3)

def bracketed (xs: NonEmptyList Nat): Nat := (xs.toList).count (x => x > 3)

def chained (xs: NonEmptyList Nat): List Nat := xs.toList.takeWhile (x => x < 3)

def piped (xs: NonEmptyList Nat): List Nat := xs.toList |> .filter (x => x > 1) |> .map (x => x + 1)

def prefixed (xs: NonEmptyList Nat): List Nat := List.take xs.toList 2

def longest (xs ys: NonEmptyList Nat): Nat := List.length (xs.append ys).toList

def joined (xss: NonEmptyList (List Nat)): List Nat := xss.toList.concat

def ofList (xs: List Nat): Option Nat := xs.find (x => x > 3)

def listPrefix (xs: List Nat): List Nat := List.take xs 2

def biggest (xs: NonEmptyList Nat): Option Nat := xs.toList.maximum

def written (xs: NonEmptyList Nat): Option Nat := xs.find (x => x > 3)

@[allow "non-empty-method"]
def allowed (xs: NonEmptyList Nat): Option Nat := xs.toList.find (x => x > 3)
"#;
    let before = checked("non-empty-method.sw", text);
    let found: Vec<_> = (lints(&before).into_iter())
        .filter(|d| d.code == "L-NON-EMPTY-METHOD")
        .collect();
    assert_eq!(found.len(), 7, "{found:#?}");
    let fixed = with_fixes("non-empty-method.sw", text, &before);
    for piece in [
        "Option Nat := xs.find (x => x > 3)\n\ndef bracketed",
        "Nat := xs.count (x => x > 3)\n",
        "List Nat := xs.takeWhile (x => x < 3)\n",
        "List Nat := xs.filter (x => x > 1) |> .map (x => x + 1)\n",
        "List Nat := xs.take 2\n",
        "Nat := (xs.append ys).length\n",
        "List Nat := xss.concat\n",
        "List Nat := List.take xs 2\n",
        "Option Nat := xs.toList.maximum\n",
        "Option Nat := xs.toList.find (x => x > 3)\n",
    ] {
        assert!(fixed.contains(piece), "no `{piece}` in\n{fixed}");
    }
    let after = checked("non-empty-method.sw", &fixed);
    assert!(
        lints(&after).iter().all(|d| d.code != "L-NON-EMPTY-METHOD"),
        "fixed, still has it:\n{fixed}"
    );
}

/// `named-arguments` stays quiet on the rows of a table, three or more calls
/// of one function as a `match`'s arms or a list's items; a lone call and two
/// rows still fire (SW-6839, T-N1).
#[test]
fn named_arguments_stays_quiet_on_table_rows() {
    let text = r#"import Std (List, Nat)

def span (low: Nat) (high: Nat): Nat := high - low

def row (index: Nat): Nat := match index with
  | 0 => span 1 2
  | 1 => span 3 4
  | 2 => span 5 6
  | _ => 0

def rows: List Nat := [span 1 2, span 3 4, span 5 6]

def pairRows (index: Nat): Nat := match index with
  | 0 => span 1 2
  | _ => span 3 4

def lone: Nat := span 7 8
"#;
    let codes = lint_codes("table.sw", text);
    assert_eq!(
        codes.iter().filter(|c| **c == "L-NAMED-ARGUMENTS").count(),
        3,
        "{codes:?}"
    );
}

/// `named-arguments` leaves alone literals passed to parameters that are all
/// single-letter names of one type (`Nat.xor 29 7`); long names, a mix of
/// short and long, and single letters of different types still fire
/// (SW-5229, D4098).
#[test]
fn named_arguments_stays_quiet_on_interchangeable_parameters() {
    let quiet = r#"import Std (Nat)

def three (a b c: Nat): Nat := a + b + c

def xor: Nat := Nat.xor 29 7

def biggest: Nat := Nat.max 29 7

def divisor: Nat := Nat.gcd 12 18

def triple: Nat := three 1 2 3
"#;
    let codes = lint_codes("interchangeable.sw", quiet);
    assert!(!codes.contains(&"L-NAMED-ARGUMENTS"), "{codes:?}");
    let loud = r#"import Std (Int, Nat)

def span (low high: Nat): Nat := high - low

def mixed (a: Nat) (high: Nat): Nat := high - a

def shifted (a: Nat) (b: Int): Int := b

def lengths: Nat := span 1 2

def halves: Nat := mixed 1 2

def offset: Int := shifted 1 2
"#;
    let codes = lint_codes("distinct.sw", loud);
    assert_eq!(
        codes.iter().filter(|c| **c == "L-NAMED-ARGUMENTS").count(),
        3,
        "{codes:?}"
    );
}

/// `named-arguments` leaves alone the parts of a date or a time in the order
/// they are written, whatever the function is called; another order, a gap or
/// lengths of time still fire (SW-8160).
#[test]
fn named_arguments_stays_quiet_on_the_parts_of_a_date_or_a_time() {
    let quiet = r#"import Std (Date, Instant, Nat)

def christmas: Date := Date.of 2026 12 24

def placed: Instant := Instant.at christmas 14 8 1

def sinceMidnight (hour minute: Nat): Nat := hour * 60 + minute

def lunch: Nat := sinceMidnight 12 30
"#;
    let codes = lint_codes("dates.sw", quiet);
    assert!(!codes.contains(&"L-NAMED-ARGUMENTS"), "{codes:?}");
    let loud = r#"import Std (Nat)

def backwards (day month: Nat): Nat := month * 31 + day

def apart (hour second: Nat): Nat := hour * 3600 + second

def lasting (hours minutes: Nat): Nat := hours * 60 + minutes

def among (month day limit: Nat): Nat := (month * 31 + day) % (limit + 1)

def one: Nat := backwards 3 4

def two: Nat := apart 3 4

def three: Nat := lasting 3 4

def four: Nat := among 3 4 5
"#;
    let codes = lint_codes("not-dates.sw", loud);
    assert_eq!(
        codes.iter().filter(|c| **c == "L-NAMED-ARGUMENTS").count(),
        4,
        "{codes:?}"
    );
}

/// The conjunction-record note names the definition the facts come from: a
/// parameter's type, or the theorem the chain is taken from (SW-6839, T-C1).
#[test]
fn conjunction_record_names_the_definition_to_make_a_record() {
    let text = "import Std (Nat)\n\n\
def Facts (n: Nat): Prop := n = 0 ∧ n = 0 ∧ n = 0 ∧ n = 0\n\n\
theorem usesParameter ∀ (n: Nat) (h: Facts n): n = 0 := h.right.right.left\n";
    let session = checked("record.sw", text);
    let found = lints(&session);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert!(
        found[0]
            .notes
            .iter()
            .any(|n| n.contains("`h` has the type `Facts`")),
        "{found:#?}"
    );
}

/// A `match` that follows a statement run for its effects is not lifted into
/// `x |> match some |`, which isn't convertible there (the fix's trial
/// refuses it); one after only a `let` still is (SW-6839, T7).
#[test]
fn match_some_stays_quiet_after_an_effect() {
    let text = r#"import Std (Char, Nat, Option, Parse, Result, Text)

def skipIt (count: Nat): {Parse Char} () := match count with
  | Zero => ()
  | Succ more =>
    let read := Parse.next (char => True)
    skipIt more

def afterEffect (r: Result Nat Text): {Parse Char} Option Text :=
  skipIt 2
  match r with
    | Ok _ => None
    | Err message => Some message

def afterLet (r: Result Nat Text): {Parse Char} Option Text :=
  let again := r
  match again with
    | Ok _ => None
    | Err message => Some message
"#;
    let found = lint_codes("effect.sw", text);
    assert_eq!(
        found.iter().filter(|c| **c == "L-MATCH-SOME").count(),
        1,
        "{found:?}"
    );
}

/// The names of the definitions whose body (a `match` or `let`) the lint
/// `code` reports, found by the line the report's span starts on.
fn definitions_reported(session: &Session, text: &str, code: &str) -> Vec<String> {
    (session.warnings.iter())
        .filter(|d| d.code == code)
        .map(|d| {
            let start = d.labels[0].span.start as usize;
            let line = text[..start].lines().count();
            let above: Vec<&str> = text.lines().take(line).collect();
            let def = above.iter().rev().find(|l| l.starts_with("def "));
            let def = def.expect("a definition above the report");
            def.split([' ', '(']).nth(1).unwrap().to_string()
        })
        .collect()
}

/// `L-MATCH-OR-FAIL` fires on a named `match` in either arm order whose `h`
/// the rest never writes, and stays quiet where `h` is given as an `[auto]`
/// argument or a field's value, with an unnamed scrutinee, or without
/// `Fail.fail`.
#[test]
fn match_or_fail_fires_in_either_order_and_not_where_h_is_written() {
    let (path, text) = example("lint-match-or-fail.sw");
    let session = checked(&path, &text);
    let mut reported = definitions_reported(&session, &text, "L-MATCH-OR-FAIL");
    reported.sort();
    assert_eq!(reported, ["viaNone", "viaSome"], "{:#?}", lints(&session));
}

/// `L-REQUIRE-ENSURE` fires on a `Fail.require` whose proof the rest never
/// writes, and stays quiet where it is given by name.
#[test]
fn require_ensure_fires_where_the_proof_is_never_written() {
    let (path, text) = example("lint-require-ensure.sw");
    let session = checked(&path, &text);
    let reported = definitions_reported(&session, &text, "L-REQUIRE-ENSURE");
    assert_eq!(reported, ["divided"], "{:#?}", lints(&session));
}

/// `match-some` and `match-lambda` leave a definition whose whole body is a
/// lambda that only matches alone: their fixes restate its equations; a
/// lambda passed on still fires (SW-7042).
#[test]
fn clause_lambdas_stay_quiet_on_a_definitions_whole_body() {
    let text = r#"import Std (List, Nat, Option)

type Event = | BeginsShift (guard: Nat) | FallsAsleep

def shift: Event → Option Nat := event =>
  match event with
    | BeginsShift guard => Some guard
    | _ => None

def size: Event → Nat := event =>
  match event with
    | BeginsShift guard => guard
    | _ => 0

def shifts (events: List Event): List Nat := events.filterMap (event =>
  match event with
    | BeginsShift guard => Some guard
    | _ => None)

def sizes (events: List Event): List Nat := events.map (event =>
  match event with
    | BeginsShift guard => guard
    | _ => 0)
"#;
    assert_eq!(
        lint_codes("clause-lambda.sw", text),
        vec!["L-MATCH-SOME", "L-MATCH-LAMBDA"]
    );
}

/// The definitions of `text` (`def name` at the start of a line) that
/// `L-UNUSED-ABILITY` names, in order.
fn unused_ability_names(name: &str, text: &str) -> Vec<String> {
    let session = checked(name, text);
    (lints(&session).iter())
        .filter(|d| d.code == "L-UNUSED-ABILITY")
        .map(|d| {
            let start = d.labels[0].span.start as usize;
            let line = text[..start].rfind("\ndef ").expect("inside a def") + 5;
            let rest = &text[line..];
            rest[..rest.find([' ', ':', '(']).unwrap()].to_string()
        })
        .collect()
}

/// A lambda the definition returns has a row of its own: what it performs
/// there runs where it is called, so a row with the same abilities around it
/// is still the definition's to narrow (SW-6517). Where the definition's own
/// level performs the ability, or calls the lambda, the hint stays quiet.
#[test]
fn unused_ability_tells_a_returned_lambdas_row_from_its_own() {
    let text = r#"import Std (Fail, Nat, List)

ability Log where
  say: Nat → {Log} ()

def nested (n: Nat): {Fail} (Nat → {Fail} Nat) := x => Fail.fail "no"

def curried (n: Nat): {Fail} (Nat → Nat → {Fail} Nat) := x y => Fail.fail "no"

def outerToo (n: Nat): {Fail} (Nat → {Fail} Nat) :=
  if n == 0 then Fail.fail "zero" else x => Fail.fail "no"

def add2 (a: Nat) (b: Nat): {Fail} Nat := if a == 0 then Fail.fail "zero" else a + b

def partly (n: Nat): {Fail} (Nat → {Fail} Nat) := add2 n

def called (n: Nat): {Fail} Nat := add2 n n

def viaLet (n: Nat): {Fail} (Nat → {Fail} Nat) :=
  let g := (x: Nat) => Fail.fail "no"
  g

def viaLetCalled (n: Nat): {Fail} Nat :=
  let g := (x: Nat) => Fail.fail "no"
  g n

def calledAtOnce (n: Nat): {Fail} Nat := ((x: Nat) => Fail.fail "no") n

def mapsFailing (xs: List Nat): {Fail} List Nat := xs.map (x => if x == 0 then Fail.fail "z" else x)

def handledInside (n: Nat): {Fail} (Nat → {Fail} Nat) :=
  x =>
    handle Fail.fail "a" with
      | return y => y
      | Fail.stop _, _ => 0

def handledOutside (n: Nat): {Log} (Nat → {Log} Nat) :=
  handle (Log.say n; Fail.fail "x") with
    | return y => y
    | Fail.stop _, _ => x => x
"#;
    assert_eq!(
        unused_ability_names("unused-ability-nested.sw", text),
        ["nested", "curried", "partly", "viaLet", "handledInside"]
    );
}

/// SW-8579: a caller or a proof may read the type an ability has in a row,
/// so for such an ability the note says that they may need changing too.
#[test]
fn unused_ability_says_that_callers_may_read_its_type() {
    let text = r#"import Std (Fail, Nat, Throw, Text)

def plain (n: Nat): {Fail} Nat := n

def typed (n: Nat): {Throw Text} Nat := n
"#;
    let session = checked("unused-ability-typed.sw", text);
    let told: Vec<bool> = (lints(&session).iter())
        .filter(|d| d.code == "L-UNUSED-ABILITY")
        .map(|d| d.notes[0].contains("callers and proofs may need the row changed too"))
        .collect();
    assert_eq!(told, [false, true]);
}

/// `then-unused`'s fix takes the `then` away and leaves the same terms.
#[test]
fn then_unused_fires_where_no_case_tried_it_and_its_fix_keeps_every_hash() {
    let (path, text) = example("lint-then-unused.sw");
    let before = checked(&path, &text);
    let found = lints(&before);
    assert_eq!(found.len(), 3, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-THEN-UNUSED"));
    let fixed = with_fixes("lint-then-unused.sw", &text, &before);
    let code: Vec<&str> = (fixed.lines()).filter(|l| !l.starts_with("--")).collect();
    assert!(!code.join("\n").contains("then"), "{fixed}");
    let after = checked(&path, &fixed);
    assert!(lints(&after).is_empty(), "{fixed}\n{:#?}", lints(&after));
    let as_defs = |t: &str| t.replace("theorem ", "def ");
    assert_eq!(
        hashes(&before, &as_defs(&text)),
        hashes(&after, &as_defs(&fixed))
    );
    let (path, text) = example("lint-then-unused-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}

#[test]
fn constant_pattern_fires_on_a_constant_s_name_and_nowhere_else() {
    let (path, text) = example("lint-constant-pattern.sw");
    let session = checked(&path, &text);
    let found = lints(&session);
    assert_eq!(found.len(), 5, "{found:#?}");
    assert!(found.iter().all(|d| d.code == "L-CONSTANT-PATTERN"));
    let notes = |said: &str| {
        (found.iter())
            .filter(|d| d.notes.iter().any(|n| n.contains(said)))
            .count()
    };
    assert_eq!(notes("`| Some m if m == limit => …`"), 4, "{found:#?}");
    assert_eq!(
        notes("`| … value … if value == limit => …`"),
        1,
        "{found:#?}"
    );
    let (path, text) = example("lint-constant-pattern-not-firing.sw");
    let session = checked(&path, &text);
    assert!(lints(&session).is_empty(), "{:#?}", lints(&session));
}
