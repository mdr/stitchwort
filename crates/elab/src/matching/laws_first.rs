//! A proof's `match` on what a record's laws are about, where the goal has
//! the whole record and a law's own proof tests the same thing (SW-8752):
//!
//! ```text
//! match (add n).refused with
//! | None => …
//! | Some _ => Inl byComputing
//! ```
//!
//! where `add n` has `refused = if n < 5 then …` and a law proved by `cases`.
//! Replacing `refused` in the record leaves its laws ill-typed. Two ways out
//! remain: to keep the propositions that such proofs are about, which
//! replaces next to nothing, so that the arms can't compute the goal; or to
//! take the laws out of the record as variables (`with_fields_taken`,
//! SW-8720). The first goes first, as it did before there was a second, so
//! what it proves keeps its term. A `match` whose arms then fail is made again
//! with the second first ([`again_or`]), only where the declaration doesn't
//! check without ([`crate::further`]). The `match`es in its arms then have the
//! laws out first at once, and aren't made again: else each would be made
//! twice in each of the two around it.

use stitchwort_core::Term;
use stitchwort_core::value::Value;
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Span};

use super::{as_written, parts, proofs_to_take};
use crate::check::{Ctx, Result};

/// Notes that the `match` at `span` was made with propositions kept, if laws
/// could be taken out of the goal's records instead.
pub(super) fn note(cx: &Ctx, today: &as_written::Today, base: usize, span: Span) -> Result<()> {
    if !now(cx) && !proofs_to_take(&cx.g(), today, base, true, true)?.is_empty() {
        cx.e.decl.laws_kept.borrow_mut().push(span);
    }
    Ok(())
}

/// Whether a `match` is being made again, laws first: it or one in its arms.
pub(super) fn now(cx: &Ctx) -> bool {
    cx.e.decl.laws_first.get()
}

/// Whether the `match` at `span`, which failed, was noted ([`note`]), and
/// won't be made as nested ones instead (`one_by_one.rs`).
pub(super) fn noted(cx: &Ctx, span: Span) -> bool {
    let mut kept = cx.e.decl.laws_kept.borrow_mut();
    let before = kept.len();
    kept.retain(|&at| at != span);
    let unfound = cx.e.decl.unfound.get();
    kept.len() < before && unfound.is_none_or(|(at, _)| at != span)
}

/// `first`, the failure of `expr`, a `match` that was [`noted`], checked
/// against `goal` from where `before` was taken, with `warned` warnings and
/// `errors` errors of other arms noted; or its term, if it checks with the
/// laws taken out first.
#[inline(never)]
pub(super) fn again_or(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    before: crate::undo::Snapshot,
    (warned, errors): (usize, usize),
    first: Diagnostic,
) -> Result<Term> {
    let (_, _, span, _) = parts(expr);
    if crate::undo::fatal(&first) || !crate::cases::is_proposition(cx, goal)? {
        return Err(first);
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(mut allowed) = cx.e.decl.further.allowed(span, total, u64::MAX) else {
        return Err(first);
    };
    let split = |kept: &std::cell::RefCell<Vec<Diagnostic>>, from: usize| {
        let mut kept = kept.borrow_mut();
        let from = from.min(kept.len());
        kept.split_off(from)
    };
    // The first try's, which stand only if this one fails.
    let warnings = split(&cx.e.attempt.lambda_warnings, warned);
    let others = split(&cx.e.attempt.branch_errors, errors);
    before.restore(cx);
    let _noted = crate::progress::retrying(cx.e, &first);
    let fired = crate::retries::fire(crate::retries::Site::MatchLawsFirst, Some(span), &first);
    let g = cx.g();
    let budget = &g.machine.budget;
    let start = budget.total_work();
    let outer = cx.e.decl.laws_first.replace(true);
    let result = budget.limited(&mut allowed, || super::check_match(cx, expr, goal));
    cx.e.decl.laws_first.set(outer);
    let took = budget.total_work() - start;
    let result = match result {
        Ok(Some(term)) => Ok(term),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        failed => {
            if let Ok(None) = failed {
                crate::undo::recovered(cx);
                cx.e.decl.further.ran_out();
            }
            split(&cx.e.attempt.lambda_warnings, warned);
            split(&cx.e.attempt.branch_errors, errors);
            (cx.e.attempt.lambda_warnings.borrow_mut()).extend(warnings);
            (cx.e.attempt.branch_errors.borrow_mut()).extend(others);
            Err(first)
        }
    };
    let result = fired.finish(result);
    (cx.e.decl.further).tried(span, result.is_ok(), took);
    result
}
