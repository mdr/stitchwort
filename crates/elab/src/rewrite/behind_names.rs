//! A rule's left side that the goal, or the rule, writes under another name
//! (SW-9414).
//!
//! `pieces (joined texts)` is `(Text.join texts '\n').splitList '\n'` once the
//! program's two names are opened. The searches before this one look at the
//! goal as written, where that isn't shown; with the calls on the path to it
//! opened, arguments first ([`crate::unfold_path::opened`]), which an argument
//! that computes part of the way can use up (`table (pieces old) new` opens into
//! a page of calls); and at all the goal computes to, where nothing is left of
//! it if something round it has taken it apart (`.length` of a list whose first
//! item is known). Each of them can miss a place that one name opened would
//! show.
//!
//! So where they all found nothing, the goal's calls are opened one inside
//! another as few deep as will do, and the rule's own arguments stay as they
//! are written. And the rule may be the one that uses the name, where the goal
//! has what it stands for: its left side is opened too, a step at a time.
//!
//! [`super::in_calls`] is the same for a rule whose unknowns only such a call
//! says, and [`super::opened_a_step`] for a goal too large to compute.
//!
//! What is found may leave copies of the left side hidden in other calls, so
//! this is only for a definition that doesn't check without
//! ([`crate::further::Checks::allowed_alone`]), and only where a call of the
//! goal can come to one of the function that the rule is about.

use stitchwort_core::Value;
use stitchwort_syntax::ast::RewriteRule;

use super::{Equation, Key, Place, Stats, Step, UNCONFIRMED_BUDGET, as_written, key};
use crate::check::{Ctx, Result};
use crate::hidden_copies::tried;
use crate::unfold_path::Reach;

/// How many names one inside another the rule's left side is opened through.
const NAMES: usize = 4;

/// The rewrite of `goal` by `equation`, `rule`'s, at a place that only opening
/// names shows; `None`, with nothing changed, if there is none.
pub(super) fn found(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    remaining: &mut u64,
    stats: &mut Stats,
) -> Result<Option<Step>> {
    if !crate::unfold_path::enabled() {
        return Ok(None);
    }
    let mut sides = vec![equation.clone()];
    while sides.len() <= NAMES
        && let Some(opened) = sides[sides.len() - 1].opened(cx)?
    {
        sides.push(opened);
    }
    let sides = shown_in(cx, sides, goal)?;
    if sides.is_empty() {
        return Ok(None);
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(most) = (cx.e.decl.further).allowed_alone(rule.span, total, *remaining) else {
        return Ok(None);
    };
    let mut left = most;
    let found = (|| -> Result<_> {
        for (equation, opened) in &sides {
            let found = as_written::by_name(cx, rule, place, equation, goal, *opened, &mut left)?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    })();
    *remaining = remaining.saturating_sub(most - left);
    let took = crate::known_arms::steps(cx.e).saturating_sub(total);
    (cx.e.decl.further).tried(rule.span, matches!(found, Ok(Some(_))), took);
    Ok(found?.and_then(|replaced| {
        stats.add(&replaced.stats);
        replaced.step
    }))
}

/// Those of `sides`, the rule as it is and then opened, whose left side is a
/// call of a function that some call of `goal` can come to, and whether each is
/// opened. None if finding out takes more than [`UNCONFIRMED_BUDGET`].
fn shown_in(cx: &mut Ctx, sides: Vec<Equation>, goal: &Value) -> Result<Vec<(Equation, bool)>> {
    let shown = tried(cx, &mut { UNCONFIRMED_BUDGET }, |cx| {
        let goal = cx.quote_folded(goal)?;
        let mut shown = Vec::new();
        for side in &sides {
            shown.push(match key(&cx.quote_folded(&side.lhs)?, 0) {
                Some(Key::Def(function, _)) => {
                    Reach::default().may_hold(&cx.g(), &goal, &[function])
                }
                _ => false,
            });
        }
        Ok(shown)
    })?;
    let shown = shown.unwrap_or_default();
    Ok((sides.into_iter().zip(shown).enumerate())
        .filter(|(_, (_, shown))| *shown)
        .map(|(names, (side, _))| (side, names > 0))
        .collect())
}
