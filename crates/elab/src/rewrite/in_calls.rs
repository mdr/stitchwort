//! A rule's `_` that only a call of the goal says, once that call is opened
//! (SW-9298).
//!
//! `rewrite List.sumByFilter _ (+ 1) (> 3)` looks for `(?xs.filter (> 3)).sumBy
//! (+ 1)` in a goal about `weigh [x, ..rest]`, where `weigh xs` is `(xs.filter (>
//! 3)).sumBy (+ 1)`. The goal as written has no `sumBy`. As it computes it has a
//! fold that has taken `x` already, and no `?xs.filter (> 3)` computes to that:
//! `[x, ..rest].filter (> 3)` does, but the unknown isn't a list to compute with.
//! With the list written out the search finds the place by computing. So where
//! all else found nothing, the goal's calls are opened one step at a time, what
//! is in them kept as written, and a call there of the function the rule is about
//! says what the unknowns are, by its arguments. The rule is then looked for as
//! if they had been written.
//!
//! Which call is taken is a choice, as another could solve the unknowns
//! otherwise: the first that leads to a rewrite, nearest the goal first. So this
//! is only for a definition that doesn't check without
//! ([`crate::further::Checks::allowed_alone`]).

use std::collections::VecDeque;

use stitchwort_core::value::{is_call_field, quote_as_written, unfold_once};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::RewriteRule;

use super::{
    Key, Place, Shape, Stats, Step, UNCONFIRMED_BUDGET, discharge, elaborate_rule, key,
    replace_occurrences,
};
use crate::check::{Ctx, Result};
use crate::hidden_copies::tried;
use crate::undo::{Snapshot, fatal, recoverable, recovered, unify_solving_arguments};

/// The most calls of a goal that [`shown`] opens.
const OPENED: usize = 64;

/// The calls of the function that heads `lhs`, a rule's left side, that the
/// calls of `goal` show once opened: those outside any function written there,
/// nearest the goal first. None if looking takes more than
/// [`UNCONFIRMED_BUDGET`].
pub(super) fn shown(cx: &mut Ctx, lhs: &Value, goal: &Value) -> Result<Vec<Value>> {
    let found = tried(cx, &mut { UNCONFIRMED_BUDGET }, |cx| {
        let Some(sought @ Key::Def(function, _)) = key(&cx.quote_folded(lhs)?, 0) else {
            return Ok(Vec::new());
        };
        let mut found = Vec::new();
        let mut opened = 0;
        // As written, a call that computes a step at once (`[x, ..rest].filter (>
        // 3)`) is still the call, whose arguments the rule's are compared with.
        let written = |cx: &Ctx, value: &Value| quote_as_written(&cx.g(), cx.level(), value);
        let mut waiting = VecDeque::from([(written(cx, goal)?, false)]);
        while let Some((term, in_call)) = waiting.pop_front() {
            for (part, under) in term.subterms() {
                if under > 0 || !matches!(part, Term::App(..)) {
                    continue;
                }
                if in_call && key(part, 0).as_ref() == Some(&sought) {
                    found.push(cx.eval(part)?);
                    continue;
                }
                if opened == OPENED {
                    continue;
                }
                if let Value::Call(id, spine, _) = cx.eval(part)?
                    && id != function
                    && !is_call_field(&spine)
                {
                    opened += 1;
                    let body = unfold_once(&cx.g(), id, spine)?;
                    waiting.push_back((written(cx, &body)?, true));
                }
            }
        }
        Ok(found)
    })?;
    Ok(found.unwrap_or_default())
}

/// The rewrite of the goal `goal`, whose term read back unfolded is beside it,
/// with the unknowns of `rule` solved by the first of the calls `shown` that
/// leads to one. Nothing is changed if none does.
pub(super) fn solved_by(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    shown: &[Value],
    (goal, unfolded): (&Value, &Term),
    remaining: &mut u64,
    stats: &mut Stats,
) -> Result<Option<Step>> {
    for call in shown {
        let snapshot = Snapshot::take(cx);
        let rewritten = (|| {
            let equation = elaborate_rule(cx, rule, place)?;
            if !unify_solving_arguments(cx, &equation.lhs, call)? {
                return Ok(None);
            }
            let solved = equation.refreshed(cx)?;
            let shape = Shape::Whole(unfolded);
            let replaced =
                replace_occurrences(cx, rule, place, &solved, goal, shape, 0, false, remaining)?;
            if replaced.step.is_some() {
                discharge(cx, rule, &solved, 0, remaining)?;
            }
            Ok::<_, Diagnostic>(replaced.step.map(|step| (step, replaced.stats)))
        })();
        match rewritten {
            Ok(Some((step, found))) => {
                stats.add(&found);
                return Ok(Some(step));
            }
            Err(e) if fatal(&e) && !recoverable(cx, &e) => return Err(e),
            Err(_) => {
                snapshot.restore(cx);
                recovered(cx);
            }
            Ok(None) => snapshot.restore(cx),
        }
    }
    Ok(None)
}
