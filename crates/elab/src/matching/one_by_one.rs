//! A proof's `match` on several things, one of which is only there to be
//! found once an earlier one is known (SW-8587):
//!
//! ```text
//! match alphabet, pad: d == 61, one: c == 61 with
//! | Standard, True, True => …
//! | Standard, True, False => …
//! ```
//!
//! where a hypothesis is `last alphabet c d = Some out`, and `last` tests `d ==
//! 61` only for `Standard`. All three are looked for before any is split, so
//! the tests aren't found, and the hypothesis keeps them in the arms. The same
//! matches nested find them, as each is looked for in what the ones around it
//! leave:
//!
//! ```text
//! match alphabet with
//! | Standard =>
//!   match pad: d == 61, one: c == 61 with
//!   | True, True => …
//!   | True, False => …
//! ```
//!
//! So a `match` that fails with an expression not found is made again as that
//! ([`nested`]): what comes before the first such expression, and the rest in
//! its arms, where it may be parted again. Only in a proof, where it makes no
//! difference which term it is, and only where the declaration doesn't check
//! without ([`crate::further`]).

use stitchwort_core::Term;
use stitchwort_core::collections::HashSet;
use stitchwort_core::value::Value;
use stitchwort_syntax::ast::{Alt, Expr, MatchKind, Pattern};
use stitchwort_syntax::{Diagnostic, Span};

use super::parts;
use crate::check::{Ctx, Result};

/// `first`, the failure of `expr`, a `match` checked against `goal` from where
/// `before` was taken, with `warned` warnings noted; or, if one of its
/// expressions wasn't found and the nested form can be made and checks, its
/// term.
#[inline(never)]
pub(super) fn nested_or(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    before: crate::undo::Snapshot,
    warned: usize,
    first: Diagnostic,
) -> Result<Term> {
    let (_, _, span, _) = parts(expr);
    let column = match cx.e.decl.unfound.take() {
        Some((at, column)) if at == span => column,
        _ => return Err(first),
    };
    if crate::undo::fatal(&first) || !crate::cases::is_proposition(cx, goal)? {
        return Err(first);
    }
    let Some((nested, shared)) = nested(expr, column) else {
        return Err(first);
    };
    let total = crate::known_arms::steps(cx.e);
    let Some(mut allowed) = cx.e.decl.further.allowed(span, total, u64::MAX) else {
        return Err(first);
    };
    // What the first try warned of is of its arms, which had the hypotheses
    // unchanged; it stands only if this one fails.
    let mut warnings = {
        let mut noted = cx.e.attempt.lambda_warnings.borrow_mut();
        let from = warned.min(noted.len());
        noted.split_off(from)
    };
    before.restore(cx);
    let _noted = crate::progress::retrying(cx.e, &first);
    let fired = crate::retries::fire(crate::retries::Site::MatchNested, Some(span), &first);
    let g = cx.g();
    let budget = &g.machine.budget;
    let start = budget.total_work();
    let result = budget.limited(&mut allowed, || super::check_match(cx, &nested, goal));
    let took = budget.total_work() - start;
    let result = match result {
        Ok(Some(term)) => Ok(term),
        Ok(None) => {
            crate::undo::recovered(cx);
            cx.e.decl.further.ran_out();
            Err(first)
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Err(first),
    };
    fired.outcome(&result);
    {
        let mut noted = cx.e.attempt.lambda_warnings.borrow_mut();
        if result.is_ok() {
            // An arm in several arms of the outer `match` may never be
            // reached in one of them.
            let from = warned.min(noted.len());
            let kept = noted.split_off(from);
            warnings = kept
                .into_iter()
                .filter(|w| !w.primary_span().is_some_and(|at| in_patterns(&shared, at)))
                .collect();
        }
        noted.truncate(warned);
        noted.append(&mut warnings);
    }
    (cx.e.decl.further).tried(span, result.is_ok(), took);
    result
}

/// How the values one pattern matches are related to those of another.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Relation {
    /// The same pattern, down to the names it binds.
    Same,
    /// The first matches all that the second does.
    Covers,
    /// The second matches all that the first does.
    Covered,
    Disjoint,
    /// None of these, or it isn't clear.
    Unclear,
}

impl Relation {
    /// The relation of two rows of patterns, from their columns'.
    fn of_all(columns: impl Iterator<Item = Relation>) -> Relation {
        use Relation::{Covered, Covers, Disjoint, Same, Unclear};
        let mut all = Same;
        for column in columns {
            all = match (all, column) {
                (_, Disjoint) => return Disjoint,
                (all, Same) => all,
                (Same, column) => column,
                (Covers, Covers) => Covers,
                (Covered, Covered) => Covered,
                _ => Unclear,
            };
        }
        all
    }

    /// Two constructors that are written differently count as disjoint. If
    /// they are one, written in two ways, an arm is left out of the nested
    /// form, which then has a case missing or fails.
    ///
    /// Depth: the patterns as written.
    fn of(a: &Pattern, b: &Pattern) -> Relation {
        use Relation::{Covered, Covers, Disjoint, Same, Unclear};
        let same_if = |same: bool| if same { Same } else { Disjoint };
        match (a, b) {
            (Pattern::Wildcard(_), Pattern::Wildcard(_)) => Same,
            (Pattern::Var(x), Pattern::Var(y)) if x.text == y.text => Same,
            // Only `_`: a name would have to stand for the other pattern in
            // the arm's body.
            (Pattern::Wildcard(_), _) => Covers,
            (_, Pattern::Wildcard(_)) => Covered,
            (Pattern::Num(m, _), Pattern::Num(n, _))
            | (Pattern::NegNum(m, _), Pattern::NegNum(n, _)) => same_if(m == n),
            (Pattern::Char(m, _), Pattern::Char(n, _)) => same_if(m == n),
            (Pattern::Text(m, _), Pattern::Text(n, _)) => same_if(m == n),
            (Pattern::Ctor(c, ps, _), Pattern::Ctor(d, qs, _)) => {
                if c.text != d.text {
                    return Disjoint;
                }
                if ps.len() != qs.len() {
                    return Unclear;
                }
                Relation::of_all(ps.iter().zip(qs).map(|(p, q)| Relation::of(p, q)))
            }
            (Pattern::Nil(_), Pattern::Nil(_)) => Same,
            (Pattern::Nil(_), Pattern::Cons(..)) | (Pattern::Cons(..), Pattern::Nil(_)) => Disjoint,
            (Pattern::Cons(p, ps, _), Pattern::Cons(q, qs, _))
            | (Pattern::Tuple(p, ps, _), Pattern::Tuple(q, qs, _)) => {
                Relation::of_all([Relation::of(p, q), Relation::of(ps, qs)].into_iter())
            }
            _ => Unclear,
        }
    }

    fn of_rows(a: &[Pattern], b: &[Pattern]) -> Relation {
        Relation::of_all(a.iter().zip(b).map(|(p, q)| Relation::of(p, q)))
    }
}

/// The names `pattern` binds, into `names`; `false` for a kind of pattern
/// [`Relation::of`] never compares.
///
/// Depth: the patterns as written.
fn names(pattern: &Pattern, found: &mut HashSet<String>) -> bool {
    match pattern {
        Pattern::Var(x) => {
            found.insert(x.text.clone());
            true
        }
        Pattern::Wildcard(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::Nil(_) => true,
        Pattern::Ctor(_, ps, _) => ps.iter().all(|p| names(p, found)),
        Pattern::Cons(p, q, _) | Pattern::Tuple(p, q, _) => names(p, found) && names(q, found),
        _ => false,
    }
}

/// `expr`, a `match`, as one on what comes before its scrutinee `column` with
/// one on the rest in each arm, or `None` if there is nothing before it or
/// the arms don't part so:
///
/// - each arm of the outer is what some arms begin with, and in it are, in
///   their order, the arms that begin with that or with something that covers
///   it. Two beginnings that overlap in another way have no such arms;
/// - what the rest is on mustn't mention a name an arm of the outer binds,
///   which would be another variable there.
///
/// With it, the arms that are in several arms of the outer.
fn nested(expr: &Expr, column: usize) -> Option<(Expr, Vec<Alt>)> {
    let (scrutinees, alts, span, kind) = parts(expr);
    if column == 0 || column >= scrutinees.len() || !matches!(kind, MatchKind::Match) {
        return None;
    }
    if alts
        .iter()
        .any(|alt| alt.body.is_none() || alt.patterns.len() != scrutinees.len())
    {
        return None;
    }
    let (before, rest) = scrutinees.split_at(column);
    let mut bound: HashSet<String> = (before.iter())
        .filter_map(|s| s.name.as_ref().map(|name| name.text.clone()))
        .collect();
    let mut beginnings: Vec<&[Pattern]> = Vec::new();
    for alt in alts {
        let beginning = &alt.patterns[..column];
        if !beginning.iter().all(|p| names(p, &mut bound)) {
            return None;
        }
        let mut known = false;
        for other in &beginnings {
            match Relation::of_rows(beginning, other) {
                Relation::Same => known = true,
                Relation::Unclear => return None,
                Relation::Covers | Relation::Covered | Relation::Disjoint => {}
            }
        }
        if !known {
            beginnings.push(beginning);
        }
    }
    if rest
        .iter()
        .any(|s| (bound.iter()).any(|name| crate::lint::mentions_variable(&s.expr, name)))
    {
        return None;
    }
    // One that covers another comes after it: it covers all that one covers.
    let covered = |a: &&[Pattern]| {
        (beginnings.iter())
            .filter(|b| Relation::of_rows(a, b) == Relation::Covers)
            .count()
    };
    let mut ordered = beginnings.clone();
    ordered.sort_by_key(covered);
    let inner_span = rest[0].expr.span().to(span);
    let arms = ordered
        .into_iter()
        .map(|beginning| {
            let alts = inside(alts, beginning);
            Alt {
                patterns: beginning.to_vec(),
                guard: None,
                span: alts[0].span,
                body: Some(Expr::Match {
                    scrutinees: rest.to_vec(),
                    alts,
                    span: inner_span,
                    kind,
                }),
            }
        })
        .collect();
    let shared = (alts.iter())
        .filter(|alt| {
            (beginnings.iter())
                .any(|b| Relation::of_rows(&alt.patterns[..column], b) == Relation::Covers)
        })
        .cloned()
        .collect();
    let nested = Expr::Match {
        scrutinees: before.to_vec(),
        alts: arms,
        span,
        kind,
    };
    Some((nested, shared))
}

/// Whether `at` is in one of `alts`, and not in its body.
fn in_patterns(alts: &[Alt], at: Span) -> bool {
    let within = |outer: Span| crate::lift::within(outer, at);
    alts.iter()
        .any(|alt| within(alt.span) && !alt.body.as_ref().is_some_and(|b| within(b.span())))
}

/// The arms of `alts` that a value matching `beginning` can reach, without
/// their beginnings.
fn inside(alts: &[Alt], beginning: &[Pattern]) -> Vec<Alt> {
    alts.iter()
        .filter(|alt| {
            matches!(
                Relation::of_rows(&alt.patterns[..beginning.len()], beginning),
                Relation::Same | Relation::Covers
            )
        })
        .map(|alt| Alt {
            patterns: alt.patterns[beginning.len()..].to_vec(),
            ..alt.clone()
        })
        .collect()
}

/// The place among `columns` of the expression `unfound`.
pub(super) fn column_of(columns: &[super::Column], unfound: usize) -> Option<usize> {
    (columns.iter()).position(|c| matches!(c, super::Column::Expr(i) if *i == unfound))
}
