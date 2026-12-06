//! `a ⊆ b`: every member of `a` is a member of `b` (D3930,
//! docs/proposals/set-operators.md).
//!
//! It's the proposition `∀ (x ∈ a) => x ∈ b`, built as that expression and
//! elaborated, so the term (and hash) is the long form's and each `∈`
//! follows `membership`'s rules: either side is a list, a non-empty list,
//! a set, a map (its keys), a bag or a bimap (its keys), and the two needn't
//! be the same kind.
//!
//! Where a `Bool` is expected it's the test: `a.isSubset b` on two sets,
//! and otherwise `a.all (x => x ∈ b)` with a list or a set on the left.
//!
//! `if h: a ⊆ b` is decided by the instances `Set.decSubset` (two sets) and
//! `List.decSubset` (two lists), named here rather than searched for: the
//! search matches an instance against what the proposition computes to,
//! and with a side that is a constant (`asked ⊆ allowed`, `allowed` a
//! definition) each membership computes past the shape the instance has.
//! Inside a larger condition (`a ⊆ b ∧ p`) the search still finds them
//! when neither side computes.
//!
//! `a ⊇ b` is parsed as `b ⊆ a`.

use stitchwort_core::{Term, Value};
use stitchwort_syntax::ast::{BinOp, Expr, Name, NodeId};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Ctx;
use crate::check::{Result, check, infer};
use crate::membership::{Container, Keyed, container_kind, is_bool};

/// `a ⊆ b` with nothing expected: the proposition.
pub(crate) fn infer_subset(cx: &mut Ctx, op: Span, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    sides(cx, a, b)?;
    infer(cx, &proposition(op, a, b)).map_err(reads_note)
}

/// `a ⊆ b` against `expected`: the test where a `Bool` is expected,
/// otherwise the proposition.
pub(crate) fn check_subset(
    cx: &mut Ctx,
    op: Span,
    a: &Expr,
    b: &Expr,
    expected: &Value,
) -> Result<Term> {
    let (left, right) = sides(cx, a, b)?;
    let expr = if is_bool(cx, expected)? {
        match (left, right) {
            (Container::Keys(Keyed::Set), Container::Keys(Keyed::Set)) => {
                app(field(a, "isSubset", op), b.clone())
            }
            (Container::Keys(kind @ (Keyed::Map | Keyed::Bag | Keyed::BiMap)), _) => {
                return Err(no_test(a, kind));
            }
            _ => {
                let x = member_name(op, a, b);
                let test = member(&x, op, b);
                let each = Expr::Lam(vec![x], Box::new(test), op);
                app(field(a, "all", op), each)
            }
        }
    } else {
        proposition(op, a, b)
    };
    check(cx, &expr, expected).map_err(reads_note)
}

/// The decision of `if h: cond` when `cond` is `a ⊆ b` on two sets or two
/// lists: the instance for them applied to the sides, with its type
/// written, `Decidable (a ⊆ b)`. `None` for anything else, which the
/// search decides if it can.
pub(crate) fn decision(cx: &mut Ctx, cond: &Expr) -> Result<Option<Expr>> {
    let mut inner = cond;
    while let Expr::Bracketed(e, _) = inner {
        inner = e;
    }
    let Expr::Binary(BinOp::Subset, a, b, op) = inner else {
        return Ok(None);
    };
    let instance = match sides(cx, a, b)? {
        (Container::Keys(Keyed::Set), Container::Keys(Keyed::Set)) => "Std.Set.decSubset",
        (
            Container::List | Container::IntList | Container::NewList,
            Container::List | Container::IntList | Container::NewList,
        ) => "Std.List.decSubset",
        _ => return Ok(None),
    };
    let var = |text: &str| {
        Expr::Var(Name {
            text: text.to_string(),
            span: *op,
        })
    };
    let call = app(app(var(instance), (**a).clone()), (**b).clone());
    let ty = app(var("Std.Decidable"), inner.clone());
    Ok(Some(Expr::Ann(Box::new(call), Box::new(ty), *op)))
}

/// What each side of `a ⊆ b` is; an error if either is no collection.
fn sides(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<(Container, Container)> {
    let side = |cx: &mut Ctx, e: &Expr| {
        container_kind(cx, e).map_err(|mut error| {
            if error.code == "E-TYPE-MISMATCH" {
                error.message =
                    "`⊆` needs a list, a non-empty list, a set, a map, a bag or a bimap on each side"
                        .to_string();
                error.notes = vec![
                    "`a ⊆ b` says that every member of `a` is a member of `b`: it is `∀ (x ∈ a) \
                     => x ∈ b`"
                        .to_string(),
                ];
            }
            error
        })
    };
    Ok((side(cx, a)?, side(cx, b)?))
}

/// `∀ (x: _) => x ∈ a → x ∈ b`, as the bounded binder `∀ (x ∈ a) => x ∈ b`
/// lowers (D3841), every part at the operator.
fn proposition(op: Span, a: &Expr, b: &Expr) -> Expr {
    let x = member_name(op, a, b);
    let body = Expr::Arrow(Box::new(member(&x, op, a)), Box::new(member(&x, op, b)));
    Expr::Pi {
        name: x,
        implicit: false,
        auto: false,
        dom: Box::new(Expr::Hole(op)),
        cod: Box::new(body),
        span: op,
    }
}

/// The bound variable: `x`, or the first of `x1`, `x2`, … when a side
/// mentions an `x` of its own, which the binder would otherwise capture.
fn member_name(op: Span, a: &Expr, b: &Expr) -> Name {
    let free = |name: &str| {
        !crate::lint::mentions_variable(a, name) && !crate::lint::mentions_variable(b, name)
    };
    let text = std::iter::once("x".to_string())
        .chain((1..).map(|i| format!("x{i}")))
        .find(|name| free(name))
        .expect("the names don't run out");
    Name { text, span: op }
}

/// `x ∈ container`.
fn member(x: &Name, op: Span, container: &Expr) -> Expr {
    Expr::Binary(
        BinOp::In,
        Box::new(Expr::Var(x.clone())),
        Box::new(container.clone()),
        op,
    )
}

fn field(receiver: &Expr, name: &str, op: Span) -> Expr {
    Expr::Field(
        Box::new(receiver.clone()),
        Name {
            text: name.to_string(),
            span: op,
        },
        NodeId::fresh(),
    )
}

fn app(f: Expr, a: Expr) -> Expr {
    Expr::App(Box::new(f), Box::new(a))
}

/// `error`, from elaborating what `a ⊆ b` stands for, saying what that is.
fn reads_note(error: Diagnostic) -> Diagnostic {
    const NOTE: &str = "`a ⊆ b` is `∀ (x ∈ a) => x ∈ b`, and where a `Bool` is expected the \
                        test `a.isSubset b` (two sets) or `a.all (x => x ∈ b)`";
    if error.notes.iter().any(|note| note == NOTE) {
        error
    } else {
        error.with_note(NOTE)
    }
}

/// The error for `m ⊆ b` where a `Bool` is expected and `m` is a map, a
/// bag or a bimap, which have no test of all their keys.
fn no_test(a: &Expr, kind: Keyed) -> Diagnostic {
    let (what, instead) = match kind {
        Keyed::Map => ("map", "test its keys as a set: `m.keySet ⊆ b`"),
        Keyed::BiMap => ("bimap", "test its keys as a set: `m.toMap.keySet ⊆ b`"),
        _ => (
            "bag",
            "test its members as a list or a set, or state the proposition, `∀ (x ∈ a) => x ∈ \
             b`, and prove it",
        ),
    };
    Diagnostic::error(
        "E-TYPE-MISMATCH",
        "as a `Bool`, `⊆` needs a list or a set on its left",
    )
    .with_label(a.span(), format!("this is a {what}"))
    .with_note(format!(
        "a `Bool` is expected here, so `a ⊆ b` is a test, and a {what} has none: {instead}"
    ))
}
