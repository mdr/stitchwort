//! The rules of `rewrite`s that found nothing after a long search, kept while
//! a body is elaborated, so that a retry around one doesn't search for the same
//! again (SW-9306).
//!
//! A `match` in a proof that fails is checked again other ways, as
//! [`crate::known_arms`] tells. An arm isn't kept if its failure is reported or
//! left something behind, and then a rule that isn't in a goal which computes
//! to a hundred thousand nodes was looked for in all of them each time, and what
//! the message says worked out as often.
//!
//! Failing at once gives the error of before, in every way, the last too. So
//! all that the search and the message read has to be the same:
//! - the rule's sides and their type, by their terms;
//! - the goal, and each variable's type and value ([`Question`]);
//! - the rest of the context and the rules in force ([`Around`]), by which the
//!   term after `then` may prove the goal without the `rewrite`;
//! - the goal as written, which the message shows.
//!
//! None of them may mention an unknown, which may be solved by the next time, or
//! a definition made since the declaration's check began; and nothing may wait
//! to be settled. So no later try could find what this one didn't.
//!
//! Not kept: a rule with a `_` for the goal to fill; one whose failure tells the
//! code around it something (in another rule's proof, in a `cases`, or of
//! `rewrite repeatedly`); and one that left more than its error.

use stitchwort_core::value::same_term;
use stitchwort_core::{Term, Value};
use stitchwort_syntax::ast::RewriteRule;
use stitchwort_syntax::{Diagnostic, Span};

use super::{Equation, KeptPlace, Place};
use crate::auto::Marks;
use crate::cases_failed::{Question, WORTH_KEEPING, lasts, question_of};
use crate::check::{Ctx, Result};
use crate::known_arms::{Around, around_tactic};
use crate::undo::Snapshot;

/// The most nodes a goal and its context have that a rule is kept with.
const LARGEST: u64 = 1_000_000;

/// The most rules kept at a time, the latest.
const MOST_KEPT: usize = 4;

/// A rule that found nothing.
pub(crate) struct NotFound {
    asked: Asked,
    /// Its left side, its right and their type, and the goal as written.
    terms: Vec<Term>,
    question: Question,
    around: Around,
    error: Diagnostic,
    /// What the error's words marked the declaration with.
    marks: Marks,
    /// The steps that took, and what was left of the `rewrite`'s.
    steps: u64,
    left: u64,
    read: crate::pass_rules::Read,
}

/// What can be compared of a rule without reading a term.
#[derive(PartialEq, Eq)]
struct Asked {
    rule: Span,
    /// How many rules of the `rewrite` came before it.
    index: usize,
    place: KeptPlace,
    /// The steps the `rewrite` had left.
    budget: u64,
    unfold_path: (bool, bool),
}

/// The search for a rule as it begins.
pub(super) struct Start {
    asked: Asked,
    written: Option<Term>,
    steps: u64,
    snapshot: Snapshot,
    began: crate::pass_rules::Mark,
}

impl Start {
    /// `None` where the rule isn't one that is kept.
    pub(super) fn take(
        cx: &Ctx,
        rule: &RewriteRule,
        index: usize,
        place: Place,
        written: &Option<Term>,
        budget: u64,
    ) -> Option<Start> {
        let told = cx.failure_skips_rule || cx.in_rule_proof || cx.cases.is_some();
        // What is noted before it can't be told from what it notes.
        if told || left_a_note(cx) || !Marks::of(cx.e).none() {
            return None;
        }
        Some(Start {
            asked: Asked {
                rule: rule.span,
                index,
                place: KeptPlace::of(place),
                budget,
                unfold_path: crate::unfold_path::searches(),
            },
            written: written.clone(),
            steps: crate::known_arms::taken(cx.e),
            snapshot: Snapshot::take(cx),
            began: crate::pass_rules::mark(),
        })
    }

    /// The error that the same search gave before, with what it left of the
    /// `rewrite`'s steps, all counted as if it had been made again.
    pub(super) fn known(
        &self,
        cx: &Ctx,
        equation: &Equation,
        goal: &Value,
        remaining: &mut u64,
    ) -> Result<Option<Diagnostic>> {
        let kept = cx.e.decl.known_arms.not_found.borrow();
        let here = |known: &&NotFound| known.asked == self.asked;
        let Some(largest) = kept.iter().filter(here).map(|k| k.question.nodes()).max() else {
            return Ok(None);
        };
        let terms = self.terms(cx, equation)?;
        let Some(around) = around_tactic(cx, goal) else {
            return Ok(None);
        };
        let Some(question) = question_of(cx, goal, largest) else {
            return Ok(None);
        };
        let Some(known) = kept.iter().filter(here).find(|known| {
            known.terms.len() == terms.len()
                && known.terms.iter().zip(&terms).all(|(a, b)| same_term(a, b))
                && known.around.same(&around)
                && known.question.same(&question)
        }) else {
            return Ok(None);
        };
        crate::metrics::collect("rewrite: known to find nothing");
        crate::pass_rules::note_all(known.read);
        known.marks.clone().set(cx.e);
        crate::known_arms::count_saved(cx.e, known.steps);
        *remaining = known.left;
        Ok(Some(known.error.clone()))
    }

    /// Keeps `error`, what the search ended with, if it took long enough and
    /// left nothing else.
    pub(super) fn keep(
        self,
        cx: &Ctx,
        equation: &Equation,
        goal: &Value,
        error: &Diagnostic,
        remaining: u64,
    ) -> Result<()> {
        let steps = crate::known_arms::taken(cx.e).saturating_sub(self.steps);
        if steps < WORTH_KEEPING
            || left_a_note(cx)
            || !self.snapshot.left_only_warnings(cx)
            || !self.snapshot.warned_nothing(cx)
        {
            return Ok(());
        }
        let terms = self.terms(cx, equation)?;
        let defs = cx.e.decl.failed_cases.borrow().defs;
        if !terms.iter().all(|term| lasts(term, defs).0) {
            return Ok(());
        }
        let Some(around) = around_tactic(cx, goal) else {
            return Ok(());
        };
        let Some(question) = question_of(cx, goal, LARGEST.min(steps / 2)) else {
            return Ok(());
        };
        let mut kept = cx.e.decl.known_arms.not_found.borrow_mut();
        if kept.len() >= MOST_KEPT {
            kept.remove(0);
        }
        kept.push(NotFound {
            asked: self.asked,
            terms,
            question,
            around,
            error: error.clone(),
            marks: Marks::of(cx.e),
            steps,
            left: remaining,
            read: crate::pass_rules::since(self.began),
        });
        Ok(())
    }

    /// [`NotFound::terms`].
    fn terms(&self, cx: &Ctx, equation: &Equation) -> Result<Vec<Term>> {
        let mut terms = vec![
            cx.quote_folded(&equation.lhs)?,
            cx.quote_folded(&equation.rhs)?,
            cx.quote_folded(&equation.carrier)?,
        ];
        terms.extend(self.written.clone());
        Ok(terms)
    }
}

/// Whether something is noted for the code around a failure, other than
/// [`Marks`], which are given again.
fn left_a_note(cx: &Ctx) -> bool {
    cx.e.decl.further.leaves()
        || !cx.e.decl.equation_wanted.borrow().is_empty()
        || cx.e.attempt.held_if_step.get()
}
