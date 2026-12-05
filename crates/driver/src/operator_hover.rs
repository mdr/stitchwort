//! The hover on an operator's own token (`%`, `==`, `∈`, `|>`, …): the
//! function it stands for, as hovering that function's name would show it,
//! or, for an operator that is no function, its type and a line saying what
//! it means (SW-5527).
//!
//! The syntax tree does not keep the operator's token, so this reads the
//! editor's tokens, as `comprehension_hover` does, and finds the operation
//! it belongs to among the elaborator's answers: the smallest operation
//! around the token. That is the operation the token is the operator of,
//! because no operand contains it.

use stitchwort_syntax::{SourceMap, Tok, lex_recovering};

use crate::at::{Hover, hover_of, offset_at, position_at};
use crate::live::{FileAnswers, LiveRef};

/// What an operator token is: the symbol as written, the last components
/// of the names the functions it can call have (an answer of the
/// elaborator for another operator is not this one's), and, for the tokens
/// that are no function call (or when the elaborator recorded none), a
/// description.
struct Operator {
    calls: &'static [&'static str],
    describe: &'static str,
}

/// In `Operator::calls`: whatever function the elaborator noted, other
/// than one that another operator calls (`|>` calls what its right side
/// names, so no list of names says which).
const ANY_FUNCTION: &str = "*";

/// The functions the operators other than `|>` call, by last component.
const OTHER_OPERATORS_CALLS: &[&str] = &[
    "add", "sub", "neg", "intSub", "intNeg", "mul", "div", "intDiv", "mod", "intMod", "lessThan",
    "LessThan", "lessEq", "LessEq", "holds", "Mem", "contains", "append",
];

/// The operator `tok` is, if it is one.
fn operator_of(tok: &Tok) -> Option<Operator> {
    let (calls, describe): (&'static [&'static str], &'static str) = match tok {
        Tok::Plus => (
            &["add"],
            "Addition: `Add.add`, on `Nat` and `Int` the built-in.",
        ),
        Tok::Minus => (
            &["sub", "neg", "intSub", "intNeg"],
            "Subtraction: `Sub.sub`, on `Nat` (cut off at 0) and `Int` the built-in. Written before a value, negation: `Neg.neg`, on `Int` and `Float` the built-in.",
        ),
        Tok::Star => (
            &["mul"],
            "Multiplication: `Mul.mul`, on `Nat` and `Int` the built-in.",
        ),
        Tok::Slash => (
            &["div", "intDiv"],
            "Division, rounding down; it needs a proof that the divisor is not zero.",
        ),
        Tok::Percent => (
            &["mod", "intMod"],
            "Remainder; it needs a proof that the divisor is not zero.",
        ),
        Tok::Lt | Tok::Gt => (
            &["lessThan", "LessThan"],
            "Is less than: `Ord.lessThan`, a proposition.",
        ),
        Tok::Le | Tok::Ge => (
            &["lessEq", "LessEq"],
            "Is at most: `Ord.lessEq`, a proposition.",
        ),
        Tok::EqEq => (
            &["holds"],
            "`a == b`: whether `a = b`, as a `Bool`, decided by a decision procedure found for `a = b`.",
        ),
        Tok::Equals => (&[], "`a = b`: the proposition that `a` and `b` are equal."),
        Tok::NotEq => (&[], "`a ≠ b` (`a != b`): the proposition `¬(a = b)`."),
        Tok::AndAnd => (
            &[],
            "`a && b` (`a ∧ b`): both, on `Bool`s (short-circuiting) or on propositions (`And`).",
        ),
        Tok::OrOr => (
            &[],
            "`a || b` (`a ∨ b`): either, on `Bool`s (short-circuiting) or on propositions (`Or`).",
        ),
        Tok::Bang => (&[], "`!a` (`¬a`): not, on a `Bool` or a proposition."),
        Tok::PlusPlus => (
            &["append"],
            "Joins two texts (`Text.append`) or two lists (`List.append`).",
        ),
        Tok::DotDotLt => (
            &[],
            "`a ..< b`: `List.range a b`, the numbers from `a` up to, not including, `b`.",
        ),
        Tok::DotDotEq => (
            &[],
            "`a ..= b`: `List.range a (b + 1)`, the numbers from `a` through `b`.",
        ),
        Tok::KwIn => (
            &["Mem", "contains"],
            "`x in c` (`x ∈ c`): membership, a proposition.",
        ),
        Tok::NotIn => (&[], "`x !in c` (`x ∉ c`): `¬(x in c)`."),
        Tok::Subset => (
            &["isSubset"],
            "`a ⊆ b`: every member of `a` is a member of `b`, the proposition `∀ (x ∈ a) => x ∈ \
             b`; where a `Bool` is expected, the test `a.isSubset b` or `a.all (x => x ∈ b)`.",
        ),
        Tok::Superset => (&[], "`a ⊇ b` is written for `b ⊆ a`."),
        Tok::Union => (
            &["union"],
            "`a ∪ b`: `Union.union a b`, the union (`Set.union` on sets).",
        ),
        Tok::Intersect => (
            &["intersect"],
            "`a ∩ b`: `Intersect.intersect a b`, the intersection (`Set.intersect` on sets).",
        ),
        Tok::Iff => (
            &[],
            "`p <-> q` (`p ↔ q`): `Iff p q`, each implies the other.",
        ),
        Tok::Compose | Tok::ComposeForward => (
            &[],
            "`g << f` (`g ∘ f`): `Function.compose g f`, `g` after `f`; `f >> g` is the same.",
        ),
        Tok::PipeGt => (
            &[ANY_FUNCTION],
            "`x |> f a`: `f x a`, the value on the left is the first explicit argument; it is not a function.",
        ),
        _ => return None,
    };
    Some(Operator { calls, describe })
}

/// The hover for a cursor on an operator's token, if it is on one.
pub fn hover_for(file: &FileAnswers, text: &str, line: u32, character: u32) -> Option<Hover> {
    let at = offset_at(text, line, character);
    let mut sources = SourceMap::new();
    let id = sources.add("hover", "");
    let tokens = lex_recovering(id, text).tokens;
    let token = tokens
        .iter()
        .find(|t| t.span.start as usize <= at && at < t.span.end as usize)?;
    let operator = operator_of(&token.tok)?;
    let (start_line, start_col) = position_at(text, token.span.start as usize);
    let (end_line, end_col) = position_at(text, token.span.end as usize);
    let range = [start_line, start_col, end_line, end_col];
    let within = |outer: [u32; 4]| {
        (outer[0], outer[1]) <= (range[0], range[1]) && (range[2], range[3]) <= (outer[2], outer[3])
    };
    let own = file
        .operators
        .iter()
        .filter(|r| within(r.range))
        .min_by_key(|r| {
            (
                std::cmp::Reverse((r.range[0], r.range[1])),
                (r.range[2], r.range[3]),
            )
        })
        .cloned();
    if let Some(call) = own
        && operator.calls.iter().any(|c| {
            let last = call.name.rsplit('.').next().unwrap_or("");
            if *c == ANY_FUNCTION {
                !OTHER_OPERATORS_CALLS.contains(&last)
            } else {
                last == *c
            }
        })
    {
        let mut shown = hover_of(&LiveRef { range, ..call });
        // The function's own doc says what it does; only how the operator
        // reads it is added.
        let note = match token.tok {
            Tok::Gt => Some("`a > b` is written for `b < a`."),
            Tok::Ge => Some("`a >= b` (`a ≥ b`) is written for `b <= a`."),
            Tok::EqEq | Tok::PipeGt => Some(operator.describe),
            _ => None,
        };
        if let Some(note) = note {
            shown.markdown.push_str(&format!("\n\n{note}"));
        }
        return Some(shown);
    }
    // No function: the type of the operation, and what the operator means.
    let covering = file.expr_covering(range);
    let mut markdown = String::new();
    if let Some((_, ty, _)) = covering {
        markdown.push_str(&format!("```stitchwort\n{ty}\n```\n"));
    }
    markdown.push_str(operator.describe);
    Some(Hover { range, markdown })
}
