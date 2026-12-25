//! `x in c`: membership in a list, a set, a map's keys or a bimap's (D1201,
//! docs/proposals/logic-notation.md).
//!
//! It's a proposition, chosen by the type of `c`:
//! - on a list, `List.Mem x c` (element first, D1199);
//! - on a `NonEmptyList`, `NonEmptyList.Mem x c`, its own (SW-6018), so a
//!   bounded binder over one (`∀ (x ∈ c)`) needs no `toList`;
//! - on a `Set`, a `Map`, a `Bag` or a `BiMap` (its keys),
//!   `c.contains x = True`.
//!
//! Where a `Bool` is expected it's decided, as `a <= b` is: on a list by
//! `List.decMem` (an instance, so `if h: x in xs` works too; on a
//! `NonEmptyList`, `NonEmptyList.decMem`), and on a set,
//! a map, a bag or a bimap it's `c.contains x` itself. `x !in c` is parsed
//! as `!(x in c)`, so it follows `!`'s two readings.
//!
//! A `Bool` test on a written range (`x in a ..< b`) is
//! `List.inRange x a b`, two comparisons, whatever the range's length;
//! `List.inRangeIff` ties it to the proposition.
//!
//! Each form is elaborated as the expression it stands for, written with
//! names in full, so the terms (and hashes) are those of the long forms.

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::ast::{BinOp, Expr, Name, NodeId};
use stitchwort_syntax::{Diagnostic, Span};

use crate::bind::Decision;
use crate::check::{
    Depth, Result, builtin_data, builtin_def, check, check_type, decision_blocker, infer,
};
use crate::logic::{Condition, Logic};
use crate::{Ctx, Global};

/// What `c` in `x in c` is.
#[derive(Clone, Copy)]
pub(crate) enum Container {
    /// A list, or a type not known yet (taken to be a list).
    List,
    /// A list of `Int`s, as a range with `Int` ends is (tested by
    /// `Int.inRange` where it is written as one).
    IntList,
    /// A list of a `new` type, as a range over one is (`List.inRange` is
    /// `Nat`'s, so a written range of these is tested by walking it).
    NewList,
    /// A `NonEmptyList`.
    NonEmpty,
    /// A `Set`, a `Map` (its keys), a `Bag` or a `BiMap` (its keys).
    Keys(Keyed),
}

/// Which of the types tested by `contains` a container is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Keyed {
    Set,
    Map,
    Bag,
    BiMap,
}

/// Records a bounded binder (`∀ (x ∈ c)`, `∃ (x ∈ c)`, D3841) for the
/// notes on its errors, when `body`, under a binder `name`, is one's
/// lowering: `x ∈ c → P` (a function type's codomain) or `x ∈ c ∧ P` (an
/// `∃`'s lambda body), whose `x` has the binder's own span, which a
/// written `x` can't share.
pub(crate) fn note_bounded(cx: &Ctx, name: &Name, body: &Expr) {
    let premise = match body {
        Expr::Arrow(premise, _) | Expr::Binary(BinOp::And, premise, _, _) => premise,
        _ => return,
    };
    if let Expr::Binary(BinOp::In, elem, range, _) = &**premise
        && let Expr::Var(var) = &**elem
        && var.span == name.span
        && var.text == name.text
    {
        let mut seen = cx.e.attempt.bounded_binders.borrow_mut();
        if !seen.iter().any(|(at, _, _)| *at == name.span) {
            seen.push((name.span, range.span(), name.text.clone()));
        }
    }
}

/// Records a bounded binder written the long way, `∀ (x: T) => x ∈ c → P`
/// or `∃ (x: T) => x ∈ c ∧ P`, whose written type `ty` is exactly the
/// element type of `c`: the short form `(x ∈ c)` then elaborates to the
/// same term (`L-BOUNDED-FORALL`). `body` is under the binder `name`;
/// `ty` is checked in the context outside it, where `c` is too.
pub(crate) fn note_foldable(cx: &mut Ctx, name: &Name, ty: &Value, body: &Expr) {
    if !cx.e.lints_record_facts() {
        return;
    }
    let premise = match body {
        Expr::Arrow(premise, _) | Expr::Binary(BinOp::And, premise, _, _) => premise,
        _ => return,
    };
    if let Expr::Binary(BinOp::In, elem, range, _) = &**premise
        && let Expr::Var(var) = &**elem
        && var.text == name.text
        && var.span != name.span
        && matches!(element_type(cx, range, ty), Some(true))
    {
        cx.e.note_lint_foldable(name.span);
    }
}

/// Whether `ty` is, as a term, the element type of the list, set or map
/// `container`; `None` if that can't be told. A container whose type still
/// takes implicit parameters (a bare `Set.empty`) has an unsolved element
/// type, which is never the written one.
fn element_type(cx: &mut Ctx, container: &Expr, ty: &Value) -> Option<bool> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let same = (|| {
        let (_, found) = infer(cx, container).ok()?;
        let Value::Data(d, params) = without_implicits(cx, found).ok()? else {
            return None;
        };
        let g = cx.g();
        let reg = g.env.registry();
        let named =
            |name: &str| matches!(cx.e.named(name), Some((Global::Data(found), _)) if *found == d);
        if !(reg.is_data(Builtin::List, d)
            || reg.loaded_data(Builtin::NonEmptyList) == Some(d)
            || reg.loaded_data(Builtin::Map) == Some(d)
            || named("Std.Set")
            || named("Std.Bag")
            || named("Std.BiMap"))
        {
            return None;
        }
        let elem = cx.quote_folded(params.first()?).ok()?;
        let written = cx.quote_folded(ty).ok()?;
        Some(stitchwort_core::value::same_term(&elem, &written))
    })();
    snapshot.restore(cx);
    same
}

/// `error`, from `x in c`, with a note saying what `c` is when the `in` is
/// a bounded binder's and the error is about `c`'s type.
fn range_note(cx: &Ctx, container: &Expr, error: Diagnostic) -> Diagnostic {
    let range = container.span();
    let bounded = error.code == "E-TYPE-MISMATCH"
        && error
            .labels
            .first()
            .is_some_and(|label| label.span == range)
        && cx
            .e
            .attempt
            .bounded_binders
            .borrow()
            .iter()
            .any(|(_, r, _)| *r == range);
    if bounded {
        error.with_note(
            "in a bounded binder `(x ∈ c)`, `c` is what `x` ranges over: a list, a non-empty list, a set, a map, a bag or a bimap",
        )
    } else {
        error
    }
}

/// `x in c` with nothing expected: the proposition.
pub(crate) fn infer_member(
    cx: &mut Ctx,
    op: Span,
    elem: &Expr,
    container: &Expr,
) -> Result<(Term, Value)> {
    if let Some((o, g)) = crate::cost::big_o(cx, container) {
        return crate::cost::infer_big_o(cx, op, o, elem, g);
    }
    let int_range = int_range_of(cx, elem, container)?;
    let as_list = int_range.as_ref().unwrap_or(container);
    let kind = container_kind(cx, as_list).map_err(|e| range_note(cx, container, e))?;
    cx.e.note_lint_collection(container.span());
    let container = as_list;
    let prop = match kind {
        Container::List | Container::IntList | Container::NewList => list_mem(op, elem, container),
        Container::NonEmpty => non_empty_mem(op, elem, container),
        Container::Keys(_) => keys_prop(op, elem, container),
    };
    infer(cx, &prop).map_err(|e| range_note(cx, container, e))
}

/// `x in c` against `expected`: on a set or a map where a `Bool` is
/// expected, `c.contains x`; otherwise the proposition (which a `Bool`
/// expected decides).
pub(crate) fn check_member(
    cx: &mut Ctx,
    op: Span,
    elem: &Expr,
    container: &Expr,
    expected: &Value,
) -> Result<Term> {
    if let Some((o, g)) = crate::cost::big_o(cx, container) {
        let (term, ty) = crate::cost::infer_big_o(cx, op, o, elem, g)?;
        if !cx.unify(&ty, expected)? {
            return Err(cx.error(
                "E-TYPE-MISMATCH",
                format!(
                    "expected `{}`, but a cost bound is a proposition",
                    cx.show(expected)
                ),
                "a cost bound",
            ));
        }
        return Ok(term);
    }
    let int_range = int_range_of(cx, elem, container)?;
    let as_list = int_range.as_ref().unwrap_or(container);
    let kind = container_kind(cx, as_list).map_err(|e| range_note(cx, container, e))?;
    cx.e.note_lint_collection(container.span());
    let expr = match kind {
        // A written range, tested by two comparisons, not a walk of the
        // list (docs/proposals/ranges.md §9.2).
        Container::List | Container::IntList if is_bool(cx, expected)? => {
            match written_range(container) {
                Some(range) => in_range(op, elem, range, matches!(kind, Container::IntList)),
                None => list_mem(op, elem, as_list),
            }
        }
        Container::List | Container::IntList | Container::NewList => list_mem(op, elem, as_list),
        // A `Bool` expected decides it by `NonEmptyList.decMem`, as a list's.
        Container::NonEmpty => non_empty_mem(op, elem, container),
        Container::Keys(_) if is_bool(cx, expected)? => contains(op, elem, container),
        Container::Keys(_) => keys_prop(op, elem, container),
    };
    check(cx, &expr, expected).map_err(|e| range_note(cx, container, e))
}

/// `expr` as a membership: its element, its container and the operator, and
/// whether it is negated (`x ∉ c`, which is parsed as `!(x ∈ c)`).
fn parts<'a>(cx: &Ctx, expr: &'a Expr) -> Option<(bool, &'a Expr)> {
    let expr = unbracketed(expr);
    let (negated, member) = match crate::logic::classify(cx, expr) {
        Some(Logic::Not(inner, _)) => (true, unbracketed(inner)),
        _ => (false, expr),
    };
    matches!(member, Expr::Binary(BinOp::In, ..)).then_some((negated, member))
}

/// Whether `expr` is `x ∈ c` or `x ∉ c`, brackets aside.
pub(crate) fn is_membership(cx: &Ctx, expr: &Expr) -> bool {
    parts(cx, expr).is_some()
}

fn unbracketed(mut expr: &Expr) -> &Expr {
    while let Expr::Bracketed(inner, _) = expr {
        expr = inner;
    }
    expr
}

/// `x ∈ c` or `x ∉ c` as a condition (`if`, a guard, a side of `&&` or
/// `||`): the proposition, so what follows knows it, decided by the test it
/// is as a `Bool`. `None` for anything else, and for one that doesn't check
/// or that nothing decides, whose error the caller's own reading gives.
pub(crate) fn condition(cx: &mut Ctx, cond: &Expr) -> Result<Option<Condition>> {
    let Some((negated, member)) = parts(cx, cond) else {
        return Ok(None);
    };
    let Expr::Binary(_, elem, container, _) = member else {
        return Ok(None);
    };
    if crate::cost::big_o(cx, container).is_some() {
        return Ok(None);
    }
    let read = crate::undo::attempt(cx, |cx| {
        let found = member_condition(cx, member, elem, container)?;
        if negated {
            negation(cx, member, found)
        } else {
            Ok(found)
        }
    })?;
    if let Some(found) = &read {
        let how = match found {
            Condition::Bool(_) => "bool",
            Condition::Waiting { .. } => "waiting",
            _ => "decided",
        };
        crate::metrics::trace(
            "STITCHWORT_TRACE_MEMBER",
            &format!(
                "member: {} {how} {} `{}`",
                if negated { "∉" } else { "∈" },
                match container_kind(cx, container) {
                    Ok(Container::NonEmpty) => "NonEmptyList",
                    Ok(Container::Keys(Keyed::Set)) => "Set",
                    Ok(Container::Keys(Keyed::Map)) => "Map",
                    Ok(Container::Keys(Keyed::Bag)) => "Bag",
                    Ok(Container::Keys(Keyed::BiMap)) => "BiMap",
                    _ if written_range(container).is_some() => "range",
                    _ => "List",
                },
                crate::queue::syntax(cond),
            ),
            cond.span().start,
        );
    }
    Ok(read)
}

/// The membership `x ∈ c` a condition `x ∉ c` denies, and its decision: what
/// is known where the condition fails, rather than `¬(x ∉ c)`.
#[derive(Clone)]
pub(crate) struct Denied {
    pub(crate) prop: Term,
    decision: Term,
}

/// The membership `cond` denies, when it is `x ∉ c` decided by `decision`.
pub(crate) fn denied(cx: &Ctx, cond: &Expr, decision: &Term) -> Option<Denied> {
    let (true, _) = parts(cx, cond)? else {
        return None;
    };
    // As `negation` makes it: `Decidable.not [p] d`.
    match decision.spine().1[..] {
        [prop, decision] => Some(Denied {
            prop: prop.clone(),
            decision: decision.clone(),
        }),
        _ => None,
    }
}

impl Denied {
    /// The proof of `x ∈ c` from `refuted`, one of `¬(x ∉ c)`; all of them
    /// under `binders` more variables than the condition.
    pub(crate) fn proof(&self, cx: &Ctx, refuted: Term, binders: usize) -> Result<Term> {
        let Some((Global::Def(not_not_of), _)) = cx.e.named("Std.Decidable.notNotOf") else {
            return Err(Diagnostic::unknown_name(
                "this needs the library's `Decidable.notNotOf`",
            ));
        };
        let g = cx.g();
        let head = Term::app_icit(
            Term::Def(*not_not_of),
            self.prop.shift(&g, binders, 0)?,
            Icit::Implicit,
        );
        Ok(Term::app(
            Term::app(head, self.decision.shift(&g, binders, 0)?),
            refuted,
        ))
    }

    /// `body`, checked under a proof of `x ∈ c`, as it is under a proof of
    /// `¬(x ∉ c)`, which is what a decision's failing branch is given.
    pub(crate) fn under_refuted(&self, cx: &Ctx, body: &Term) -> Result<Term> {
        let g = cx.g();
        let proof = self.proof(cx, Term::Var(0), 1)?;
        Ok(body.shift(&g, 1, 1)?.instantiate(&g, &proof)?)
    }
}

/// [`condition`] of `member`, `elem ∈ container`.
fn member_condition(
    cx: &mut Ctx,
    member: &Expr,
    elem: &Expr,
    container: &Expr,
) -> Result<Condition> {
    let bool_ty = Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into());
    let int_range = int_range_of(cx, elem, container)?;
    let kind = container_kind(cx, int_range.as_ref().unwrap_or(container))?;
    match kind {
        Container::Keys(_) => {
            let holds = check(cx, member, &bool_ty)?;
            let prop = crate::logic::true_prop(cx, holds.clone())?;
            let decision = Term::app(Term::Def(builtin_def(cx, Builtin::DecTrue)?), holds.clone());
            Ok(Condition::Decided {
                prop,
                decision: Decision::Tested { holds, decision },
            })
        }
        Container::List | Container::IntList if written_range(container).is_some() => {
            let holds = check(cx, member, &bool_ty)?;
            let decider = match kind {
                Container::IntList => "Std.Int.decInRange",
                _ => "Std.List.decInRange",
            };
            Ok(match range_decision(cx, decider, &holds)? {
                Some((prop, decision)) => Condition::Decided {
                    prop,
                    decision: Decision::Tested { holds, decision },
                },
                None => Condition::Bool(holds),
            })
        }
        _ => {
            let (prop, _) = check_type(cx, member)?;
            let depth = Depth::Value;
            if decision_blocker(cx, &prop, depth)?.is_some() {
                return Ok(Condition::Waiting { prop, depth });
            }
            let decision = crate::bind::decide(cx, &prop)?;
            Ok(Condition::Decided { prop, decision })
        }
    }
}

/// The proposition `x ∈ a ..< b` and its decision by `decider`, from the
/// test `holds`, `List.inRange x a b` or `Int.inRange x a b`.
fn range_decision(cx: &Ctx, decider: &str, holds: &Term) -> Result<Option<(Term, Term)>> {
    let Some((Global::Def(decider), _)) = cx.e.named(decider) else {
        return Ok(None);
    };
    let decider = *decider;
    let (_, args) = holds.strip_loc().spine();
    let g = cx.g();
    let mut ty = g.env.def(decider).ty().clone();
    let mut decision = Term::Def(decider);
    for arg in args {
        let Term::Pi(_, _, _, result, _) = ty.strip_loc() else {
            return Ok(None);
        };
        ty = result.instantiate(&g, arg)?;
        decision = Term::app(decision, arg.clone());
    }
    let Term::Data(_, params) = ty.strip_loc() else {
        return Ok(None);
    };
    Ok(params.first().map(|prop| (prop.as_ref().clone(), decision)))
}

/// `¬p`, for the condition `found` that `member` is read as: its test is
/// `!` of `found`'s.
fn negation(cx: &mut Ctx, member: &Expr, found: Condition) -> Result<Condition> {
    let not = builtin_def(cx, Builtin::BoolNot)?;
    let holds = crate::logic::condition_bool(cx, member, found.clone())?;
    let holds = Term::app(Term::Def(not), holds);
    let Condition::Decided { prop, decision } = found.decided_now(cx, member.span())? else {
        return Ok(Condition::Bool(holds));
    };
    let Some((Global::Def(dec_not), _)) = cx.e.named("Std.Decidable.not") else {
        return Ok(Condition::Bool(holds));
    };
    let dec_not = Term::app_icit(Term::Def(*dec_not), prop.clone(), Icit::Implicit);
    let decision = Term::app(dec_not, decision.term(cx)?);
    Ok(Condition::Decided {
        prop: Term::app(Term::Def(builtin_def(cx, Builtin::Not)?), prop),
        decision: Decision::Tested { holds, decision },
    })
}

pub(crate) fn is_bool(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(matches!(force(&cx.g(), ty.clone())?,
        Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d)))
}

/// What the membership lint needs to know of `expr`, a membership written
/// the long way (`c.contains x`, `c.contains x = True`) checked against
/// `expected`, to promise that `x ∈ c` in its place is the same term: that a
/// `Bool` is expected, and that `∈` would choose as the call did. `∈` reads
/// the container's type and what is expected as they stand when it is
/// checked, where a call can wait for them (a dot call on a receiver whose
/// type a later argument gives; a result type a later argument gives), so a
/// membership checked while either is unknown is noted as open.
pub(crate) fn note_for_lint(cx: &mut Ctx, expr: &Expr, expected: &Value) {
    let Some(m) = crate::lint::membership_parts(expr) else {
        return;
    };
    let expected = force(&cx.g(), expected.clone());
    if matches!(&expected, Ok(Value::Data(d, _)) if cx.g().env.registry().is_data(Builtin::Bool, *d))
    {
        cx.e.note_lint_bool_membership(expr.span());
    }
    if m.form == crate::lint::MemberForm::Mem || !cx.e.lints_record_facts() {
        // `List.Mem x xs` is what `x ∈ xs` is on a list of a type not known.
        return;
    }
    let open_result = m.form == crate::lint::MemberForm::Contains
        && matches!(&expected, Ok(Value::Neutral(Head::Meta(_), _)));
    if open_result || !type_known(cx, m.container) {
        cx.e.note_lint_open_membership(expr.span());
    }
}

/// Whether `container`'s type is known here, as far as its head: worked out
/// and then forgotten, as [`container_kind`] does.
fn type_known(cx: &mut Ctx, container: &Expr) -> bool {
    let snapshot = crate::undo::Snapshot::take(cx);
    let known = match infer(cx, container) {
        Ok((_, ty)) => !matches!(
            without_implicits(cx, ty),
            Ok(Value::Neutral(Head::Meta(_), _)) | Err(_)
        ),
        Err(_) => false,
    };
    snapshot.restore(cx);
    known
}

/// The kind of `container`, from its type, worked out and then forgotten:
/// the expression it becomes elaborates it again.
pub(crate) fn container_kind(cx: &mut Ctx, container: &Expr) -> Result<Container> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let found = infer(cx, container);
    // The error names `found`, the type as inferred.
    let (found, ty) = match found {
        Ok((_, ty)) => {
            // Only an unknown type as inferred makes a list a guess; one
            // that appears from filling implicit parameters (`byDecision`'s
            // `p`) is no collection.
            let unknown = matches!(
                force(&cx.g(), ty.clone())?,
                Value::Neutral(Head::Meta(_), _)
            );
            (
                ty.clone(),
                without_implicits(cx, ty).map(|ty| (ty, unknown)),
            )
        }
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        // Its own error is reported when it's elaborated as part of the
        // proposition.
        Err(_) => {
            snapshot.restore(cx);
            return Ok(Container::List);
        }
    };
    let (ty, unknown) = match ty {
        Ok((ty, unknown)) => (Ok(ty), unknown),
        Err(e) => (Err(e), false),
    };
    let kind = match &ty {
        Ok(Value::Data(d, _)) => {
            let g = cx.g();
            if g.env.registry().is_data(Builtin::List, *d) {
                let elem = match &ty {
                    Ok(Value::Data(_, params)) => params.first().cloned(),
                    _ => None,
                };
                let int = g.env.registry().loaded_data(Builtin::Int);
                match elem {
                    Some(elem) if crate::new_types::is_new_type(cx, &elem)? => {
                        Some(Container::NewList)
                    }
                    Some(elem)
                        if int.is_some_and(|int| {
                            matches!(force(&g, elem.clone()), Ok(Value::Data(d, _)) if d == int)
                        }) =>
                    {
                        Some(Container::IntList)
                    }
                    _ => Some(Container::List),
                }
            } else if g.env.registry().loaded_data(Builtin::NonEmptyList) == Some(*d) {
                Some(Container::NonEmpty)
            } else if g.env.registry().loaded_data(Builtin::Map) == Some(*d) {
                Some(Container::Keys(Keyed::Map))
            } else if matches!(cx.e.named("Std.Set"), Some((Global::Data(set), _)) if set == d) {
                Some(Container::Keys(Keyed::Set))
            } else if matches!(cx.e.named("Std.Bag"), Some((Global::Data(bag), _)) if bag == d) {
                Some(Container::Keys(Keyed::Bag))
            } else if matches!(cx.e.named("Std.BiMap"), Some((Global::Data(bimap), _)) if bimap == d)
            {
                Some(Container::Keys(Keyed::BiMap))
            } else {
                None
            }
        }
        Ok(Value::Neutral(Head::Meta(_), _)) if unknown => Some(Container::List),
        _ => None,
    };
    let shown = match kind {
        None => Some(cx.show(&found)),
        Some(_) => None,
    };
    snapshot.restore(cx);
    match kind {
        Some(kind) => Ok(kind),
        None => Err(Diagnostic::error(
            "E-TYPE-MISMATCH",
            "`in` needs a list, a non-empty list, a set, a map, a bag or a bimap on its right",
        )
        .with_label(
            container.span(),
            match shown {
                Some(ty) => format!("this is a `{ty}`"),
                None => "this isn't a list, a non-empty list, a set, a map, a bag or a bimap"
                    .to_string(),
            },
        )
        .with_note(
            "`x in xs` is `List.Mem x xs` on a list (`NonEmptyList.Mem x xs` on a non-empty one), \
             and `s.contains x = True` on a set, a map (its keys), a bag or a bimap (its keys)",
        )),
    }
}

/// `ty` forced, past the implicit and auto parameters it takes first: a
/// bare `Set.empty` is a `Set k` for `k` not yet known, and the elaboration
/// of the proposition solves them. Each is filled with a fresh unknown, so
/// the result is safe to quote; the unknowns belong to the caller's
/// snapshot, which forgets them.
fn without_implicits(cx: &Ctx, ty: Value) -> Result<Value> {
    let g = cx.g();
    let mut ty = force(&g, ty)?;
    while let Value::Pi(_, Icit::Implicit | Icit::Auto, dom, cod, _) = ty {
        let meta = cx.eval(&cx.fresh_meta_of(&dom))?;
        ty = force(&g, cod.apply(&g, meta)?)?;
    }
    Ok(ty)
}

fn var(text: &str, span: Span) -> Expr {
    Expr::Var(Name {
        text: text.to_string(),
        span,
    })
}

fn app(f: Expr, a: &Expr) -> Expr {
    Expr::App(Box::new(f), Box::new(a.clone()))
}

/// `Std.List.Mem elem container`, its head at the operator.
fn list_mem(op: Span, elem: &Expr, container: &Expr) -> Expr {
    app(app(var(LIST_MEM, op), elem), container)
}

/// `Std.NonEmptyList.Mem elem container`, its head at the operator.
fn non_empty_mem(op: Span, elem: &Expr, container: &Expr) -> Expr {
    app(app(var(NON_EMPTY_MEM, op), elem), container)
}

/// The bounds and kind of `container` when it is written as a range
/// (`a ..< b`, `a ..= b`), brackets aside.
fn written_range(container: &Expr) -> Option<(BinOp, &Expr, &Expr)> {
    match container {
        Expr::Bracketed(inner, _) => written_range(inner),
        Expr::Binary(op @ (BinOp::Range | BinOp::RangeThrough), a, b, _) => Some((*op, a, b)),
        _ => None,
    }
}

/// A written range `container` as the `Int` range call, when `elem` is an
/// `Int`: `x in 0 ..< 3` for `x: Int` takes its element type from `x`, not
/// from the numerals (SW-5407). Anything else is `None`.
fn int_range_of(cx: &mut Ctx, elem: &Expr, container: &Expr) -> Result<Option<Expr>> {
    let Some((kind, a, b)) = written_range(container) else {
        return Ok(None);
    };
    let Some(int) = cx.g().env.registry().loaded_data(Builtin::Int) else {
        return Ok(None);
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let ty = infer(cx, elem);
    let is_int = match ty {
        Ok((_, ty)) => matches!(force(&cx.g(), ty)?, Value::Data(d, _) if d == int),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => false,
    };
    snapshot.restore(cx);
    if !is_int {
        return Ok(None);
    }
    let span = container.span();
    let end = range_end(kind, b);
    Ok(Some(app(app(var("Std.Int.range", span), a), &end)))
}

/// The end of `List.range` for `a ..< b` (`b`) or `a ..= b` (`b + 1`).
fn range_end(kind: BinOp, b: &Expr) -> Expr {
    match kind {
        BinOp::RangeThrough => Expr::Binary(
            BinOp::Add,
            Box::new(b.clone()),
            Box::new(Expr::Num(1u32.into(), b.span())),
            b.span(),
        ),
        _ => b.clone(),
    }
}

/// `Std.List.inRange elem a b`, with `b + 1` for `a ..= b` as `List.range` has it;
/// `Std.Int.inRange` on `Int` ends.
fn in_range(op: Span, elem: &Expr, (kind, a, b): (BinOp, &Expr, &Expr), int: bool) -> Expr {
    let end = range_end(kind, b);
    let test = if int {
        "Std.Int.inRange"
    } else {
        "Std.List.inRange"
    };
    app(app(app(var(test, op), elem), a), &end)
}

/// `container.contains elem`, the name at the operator.
fn contains(op: Span, elem: &Expr, container: &Expr) -> Expr {
    let field = Expr::Field(
        Box::new(container.clone()),
        Name {
            text: "contains".to_string(),
            span: op,
        },
        NodeId::fresh(),
    );
    app(field, elem)
}

/// `container.contains elem = True`.
fn keys_prop(op: Span, elem: &Expr, container: &Expr) -> Expr {
    Expr::Binary(
        BinOp::Eq,
        Box::new(contains(op, elem, container)),
        Box::new(var("Std.Bool.True", op)),
        op,
    )
}

/// The proposition `x in xs` is on a list.
pub(crate) const LIST_MEM: &str = "Std.List.Mem";

/// The instance that decides it.
pub(crate) const LIST_DEC_MEM: &str = "Std.List.decMem";

/// The proposition `x in xs` is on a `NonEmptyList`, decided by
/// `NonEmptyList.decMem` in the same file.
pub(crate) const NON_EMPTY_MEM: &str = "Std.NonEmptyList.Mem";
