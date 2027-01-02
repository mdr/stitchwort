//! The near try of a `cases` (SW-9357, docs/proposals/cases-order.md): one
//! that splits what the goal is stuck on, and then only what the facts about
//! the goal's own variables wait for, those that mention most of them first.
//!
//! The usual tries follow every fact in scope, the latest first. A proof with
//! much in scope then makes the cases of facts that have nothing to do with the
//! goal, each in every case of the others, and runs out before it comes to the
//! one fact that the goal needs.
//!
//! This try is made where the first one has taken [`CUT`] steps, or has run
//! out. It has few steps ([`STEPS`]), and where it fails every try is made that
//! would have been without it, the first again and in full. So whatever
//! `cases` proves without it, it proves with it. What closes in fewer steps
//! than [`CUT`] never gets here and keeps its proof.

use std::cell::Cell;

use stitchwort_core::collections::HashSet;
use stitchwort_core::value::{Head, conv, force, is_folded};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::Expr;

use super::{
    Atom, Decided, Early, Finder, Last, Manner, Near, Reads, Run, Seals, Wants, Way, attempt,
    bool_facts, holds_unknown, is_proposition, most_steps, stuck_sides, visible,
};
use crate::auto::Marks;
use crate::cases_says::Failures;
use crate::check::{Ctx, Result};
use crate::spared_facts::Spares;

/// The evaluation steps after which the first try stops for the near one.
pub(super) const CUT: u64 = 2_000_000;

/// The evaluation steps of the near try.
pub(super) const STEPS: u64 = 1_000_000;

/// Whether the first try of a `cases` in this `manner` stops for a near one: it
/// is the outermost, and its usual tries are to be made.
///
/// A near try can prove a `cases` before the try that would have, so it is made
/// only where the declaration can be checked again without one if it fails, as
/// the early look inside calls is ([`crate::cases_followed`]).
pub(super) fn worth_trying(cx: &Ctx, manner: Manner) -> bool {
    let usual = manner.reads == Reads::Inside
        && manner.seals != Seals::Past
        && manner.spares == Spares::None
        && manner.near == Near::No
        && !manner.large
        && !manner.binders
        && !manner.ranges;
    usual && cx.cases.is_none() && CUT < most_steps() && cx.e.decl.cases_followed.may_look()
}

/// What came of a first try of a few steps.
pub(super) enum First {
    /// It was cut short, and the near try closed the goal.
    Near(Term),
    /// It was cut short, and the near try failed: it is to be made again.
    Again,
    /// It ended of itself.
    Made(Made),
}

/// A first try that ended of itself.
pub(super) struct Made {
    pub(super) result: Result<Term>,
    pub(super) out_of_cases: bool,
    pub(super) split_or: bool,
}

/// The first try, in at most [`CUT`] steps, and the near one where it takes
/// them all. Where both fail, all is as it was before, and their steps are
/// apart.
#[inline(never)]
pub(super) fn cut_first(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    (manner, early): (Manner, Early),
    (wants, said): (&Wants, &Failures),
) -> Result<First> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    let g = cx.g();
    let budget = &g.machine.budget;
    let began = budget.total_work();
    let taken = crate::known_arms::taken(cx.e);
    let marks = Marks::of(cx.e);
    let noted = cx.e.decl.further.noted_so_far();
    let (out_of_cases, split_or) = (Cell::new(false), Cell::new(false));
    let way = Way {
        thrifty: false,
        or_first: true,
        last: Last::No,
        manner: Manner {
            near: Near::Cut,
            ..manner
        },
        early,
    };
    let told = (&out_of_cases, &split_or, wants, said);
    let result = attempt(cx, targets, body, *span, expected, way, told);
    if !wants.cut.get() || !matches!(&result, Err(e) if !crate::undo::fatal(e)) {
        return Ok(First::Made(Made {
            result,
            out_of_cases: out_of_cases.get(),
            split_or: split_or.get(),
        }));
    }
    budget.set_apart(budget.total_work() - began);
    let _ = marks.put_back(cx.e);
    cx.e.decl.further.put_back(noted);
    crate::known_arms::leave_out_since(cx.e, taken);
    Ok(match near_try(cx, expr, expected, manner, said)? {
        Some(term) => First::Near(term),
        None => First::Again,
    })
}

/// The near try of a `cases` whose first try was cut short or ran out. `None`
/// where it fails: the other tries go on as if it had not been made, with its
/// steps apart in a pool of their own. What it left open is told to `said`.
///
/// Only for a proposition, as `inside_early` is and for its reason, and not for
/// a goal with an unknown.
#[inline(never)]
pub(super) fn near_try(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    manner: Manner,
    said: &Failures,
) -> Result<Option<Term>> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    let g = cx.g();
    let budget = &g.machine.budget;
    let pool = crate::known_arms::Pool::Near;
    cx.e.decl.known_arms.change_pools(pool);
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let marks = Marks::of(cx.e);
    let noted = cx.e.decl.further.noted_so_far();
    let taken = crate::known_arms::taken(cx.e);
    let (result, steps) = budget.apart(|| {
        if cx.e.decl.known_arms.whole_left() == 0
            || !is_proposition(cx, expected)?
            || holds_unknown(cx, expected)?
        {
            return Ok(None);
        }
        if let Some(term) = crate::moved_pure::for_cases(cx, *span, expected)? {
            return Ok(Some(term));
        }
        let unused = Cell::new(false);
        let way = Way {
            thrifty: false,
            or_first: true,
            last: Last::No,
            manner: Manner {
                reads: Reads::Whole,
                binders: true,
                near: Near::Only,
                ..manner
            },
            early: Early::No,
        };
        let own = Failures::default();
        let told = (&unused, &unused, &Wants::default(), &own);
        let result = attempt(cx, targets, body, *span, expected, way, told);
        said.take_refuted(&own);
        result.map(Some)
    });
    cx.e.decl.known_arms.change_pools(pool);
    match result {
        Ok(Some(term)) => {
            budget.take_in(steps)?;
            cx.e.decl.cases_followed.note_look();
            return Ok(Some(term));
        }
        Err(e) if !crate::undo::fatal(&e) => said.note_near(e),
        _ => {}
    }
    (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
    marks.put_back(cx.e);
    cx.e.decl.further.put_back(noted);
    crate::known_arms::leave_out_since(cx.e, taken);
    Ok(None)
}

/// The goal by its decision procedure before anything more is split, which the
/// other tries ask only where nothing is left to split: a test that the goal
/// itself makes is often what the first split was of ([`known_test`]).
#[inline(never)]
pub(super) fn by_decision(cx: &mut Ctx, run: &Run, goal: &Value) -> Result<Option<Term>> {
    if matches!(force(&cx.g(), goal.clone())?, Value::Pi(..)) {
        return Ok(None);
    }
    Ok(match super::decide_case(cx, run, goal)? {
        Decided::Yes(term) => Some(term),
        Decided::No | Decided::Unknown => None,
    })
}

/// The steps in which [`known_test`] looks for the fact.
const KNOWN_TEST: u64 = 20_000;

/// A fact, or the equation of a case, that says that the test of the goal's
/// `decision` is `True`, where computing doesn't: after `if name ∈ names` is
/// split, the goal `name ∈ names` in its first case.
///
/// The steps of a search that finds none aren't counted, so no `cases` runs out
/// for it.
#[inline(never)]
pub(super) fn known_test(cx: &Ctx, decision: &Term) -> Result<Option<Term>> {
    let g = cx.g();
    let budget = &g.machine.budget;
    let (found, steps) = budget.apart(|| {
        budget.limited(&mut { KNOWN_TEST }, || -> Result<Option<Term>> {
            let Some(test) = crate::auto::test_of(cx, decision)? else {
                return Ok(None);
            };
            for (level, known, holds, flipped) in bool_facts(cx, &visible(cx))? {
                if holds && !flipped && conv(&g, cx.level(), &known, &test)? {
                    return Ok(Some(Term::Var(cx.level() - 1 - level)));
                }
            }
            Ok(None)
        })
    });
    let found = found?.flatten();
    if found.is_some() {
        budget.take_in(steps)?;
    }
    Ok(found)
}

/// The variables that `value` mentions as written, but for those that are
/// types: every fact about lists of `a` mentions `a`.
fn variables(cx: &Ctx, value: &Value) -> Result<HashSet<usize>> {
    let g = cx.g();
    let term = cx.quote_folded(value)?;
    let mut levels = HashSet::default();
    for (part, under) in term.subterms() {
        if let &Term::Var(ix) = part
            && let Some(level) = ix
                .checked_sub(under)
                .and_then(|ix| (cx.level() - 1).checked_sub(ix))
            && !levels.contains(&level)
            && !matches!(force(&g, cx.types[level].clone())?, Value::Sort(_))
        {
            levels.insert(level);
        }
    }
    Ok(levels)
}

/// What a fact has to be about for the near try to follow it: the goal's
/// variables. None, as in the goal `Void`, if the goal says nothing of what the
/// proof is about: every fact is then as near as another.
pub(super) struct About(HashSet<usize>);

impl About {
    pub(super) fn of(cx: &Ctx, goal: &Value) -> Result<About> {
        Ok(About(variables(cx, goal)?))
    }

    /// Whether `fact` mentions one of the variables.
    pub(super) fn near(&self, cx: &Ctx, fact: &Value) -> Result<bool> {
        Ok(self.0.is_empty() || !self.0.is_disjoint(&variables(cx, fact)?))
    }

    /// The `facts` that mention one of the variables, those that mention most
    /// of them first and otherwise in the order given.
    pub(super) fn nearest_first<T>(
        &self,
        cx: &Ctx,
        facts: Vec<T>,
        said: impl Fn(&T) -> &Value,
    ) -> Result<Vec<T>> {
        if self.0.is_empty() {
            return Ok(facts);
        }
        let mut near = Vec::new();
        for fact in facts {
            let of = variables(cx, said(&fact))?;
            let shared = self.0.iter().filter(|level| of.contains(level)).count();
            if shared > 0 {
                near.push((shared, fact));
            }
        }
        near.sort_by_key(|&(shared, _)| std::cmp::Reverse(shared));
        Ok(near.into_iter().map(|(_, fact)| fact).collect())
    }
}

impl Finder<'_, '_> {
    /// [`Finder::find`] in the near try.
    pub(super) fn nearest(&mut self, goal: &Value) -> Result<Option<Atom>> {
        let (cx, run) = (self.cx, self.run);
        if let Some(atom) = whole(cx, run, goal, true)? {
            return Ok(Some(atom));
        }
        self.in_goal = true;
        let mut side = None;
        match self.walk(goal)? {
            Some(atom) if atom.side => side = Some(atom),
            Some(atom) => return Ok(Some(atom)),
            None => {}
        }
        // A comparison of numbers, `0 < (note late).length`, is one value to
        // the search: what its numbers wait for is the goal's own test, and is
        // split before what any fact waits for.
        if side.is_some()
            && let Some(atom) = self.under_side(goal)?
        {
            return Ok(Some(atom));
        }
        self.in_goal = false;
        let about = About::of(cx, goal)?;
        let facts = about.nearest_first(cx, stuck_sides(cx, Some(false))?, |(fact, _)| fact)?;
        for (_, stuck) in &facts {
            if let Some(atom) = whole(cx, run, stuck, false)? {
                return Ok(Some(atom));
            }
            if let Some(atom) = self.walk(stuck)? {
                return Ok(Some(atom));
            }
        }
        if let Some(atom) = side.or_else(|| self.single.take()) {
            return Ok(Some(atom));
        }
        let mut finder = Finder::new(cx, run);
        finder.about = Some(about);
        finder.waited_for()
    }

    /// What is stuck inside the calls that are the sides of the goal's
    /// equation.
    fn under_side(&mut self, goal: &Value) -> Result<Option<Atom>> {
        let g = self.cx.g();
        let Value::Eq(_, l, r) = force(&g, goal.clone())? else {
            return Ok(None);
        };
        for side in [l, r] {
            let side = force(&g, (*side).clone())?;
            if let Value::Neutral(Head::Def(_), spine) = &side
                && !is_folded(&g, &side)
                && let Some(atom) = self.walk_stuck_spine(spine)?
            {
                return Ok(Some(atom));
            }
        }
        Ok(None)
    }
}

/// What a running program in `value` tests, itself ([`Reads::Whole`]).
fn whole(cx: &Ctx, run: &Run, value: &Value, in_goal: bool) -> Result<Option<Atom>> {
    let mut finder = Finder::new(cx, run);
    finder.whole_only = true;
    finder.in_goal = in_goal;
    finder.walk(value)
}

/// What the near try says of a case it left open, with nothing near the goal
/// left to split, as a note on the error that is reported.
pub(super) fn left_open(cx: &Ctx, run: &Run) -> Option<Diagnostic> {
    let left = run.open_part.borrow();
    let left = left.as_ref()?;
    let goal = left.goal.said(
        cx.e,
        "what is left once only what the goal waits for is split, and what the facts about the \
         same variables wait for: ",
        "",
    );
    let note = match left.path.is_empty() {
        true => goal,
        false => left.path.said(cx.e, &format!("{goal}, in the case "), ""),
    };
    Some(
        Diagnostic::error("E-CASES", note)
            .with_cases_failure(stitchwort_syntax::CasesFailure::Open),
    )
}
