//! A `match`'s scrutinees looked for with the fields of written-out records
//! taken (SW-8915, docs/proposals/reading-back-a-field.md).
//!
//! A goal or a hypothesis read back can hold `f { from = p, to = p }.from.x`
//! where the scrutinee computes to `f p.x`: one term by computing, and two to
//! the occurrence test. Where a scrutinee isn't found in the goal or in a
//! hypothesis, it is looked for there with such fields taken in both. A place
//! where that finds no more is left as it was read.
//!
//! This is part of the late search ([`crate::unfold_path::late_retried`]): a
//! `match` that used it and fails is made again without. What comes after the
//! `match` can fail for it too, so it is used only in a declaration that is
//! then checked again without it ([`crate::cases_followed`]). One scrutinee
//! that is only in the goal is also found elsewhere, in any declaration
//! ([`super::normal_in_computed`], SW-8789).

use stitchwort_core::{Term, Value};

use super::{Scrut, as_written, fields_taken, free_levels, has_field_to_take, occurs, to_copy};
use crate::check::{Ctx, Result, quote_internal};
use crate::hidden_copies;

/// What the searches before this one read and found.
pub(super) struct Before<'a> {
    pub(super) normals: &'a [Option<Term>],
    pub(super) type_terms: &'a [Term],
    pub(super) goal_term: &'a Term,
    /// Whether calls were kept folded in `goal_term`.
    pub(super) kept: bool,
    pub(super) written: Option<&'a as_written::Written>,
    pub(super) untouched: &'a [bool],
}

/// The same with fields taken where that finds more, the goal with no call
/// kept folded.
pub(super) struct Found {
    pub(super) normals: Vec<Option<Term>>,
    pub(super) type_terms: Vec<Term>,
    pub(super) goal_term: Term,
    pub(super) copied: Vec<usize>,
    pub(super) goal_folded: Option<Term>,
}

/// `None` where nothing more is found, or this search is off.
pub(super) fn found(
    cx: &mut Ctx,
    exprs: &[Scrut],
    before: Before,
    goal: &Value,
    base: usize,
) -> Result<Option<Found>> {
    if !crate::unfold_path::late_enabled() || !cx.e.decl.cases_followed.may_take_fields() {
        return Ok(None);
    }
    let mut terms = (before.type_terms.iter())
        .chain([before.goal_term])
        .chain(before.normals.iter().flatten());
    if !(before.kept && keeps_field(before.goal_term) || terms.any(has_field_to_take)) {
        return Ok(None);
    }
    let mut left = as_written::opened_budget(cx);
    let tried = hidden_copies::tried(cx, &mut left, |cx| search(cx, exprs, &before, goal, base));
    let found = match tried {
        Ok(found) => found.flatten(),
        // The declaration may not run out without this search.
        Err(e) => {
            cx.e.decl.cases_followed.note_fields();
            return Err(e);
        }
    };
    if found.is_some() {
        crate::unfold_path::note_late(cx);
        cx.e.decl.cases_followed.note_fields();
    }
    Ok(found)
}

/// Whether `t` holds a field of a field of a call kept folded, which may be
/// a field to take once the call is computed.
fn keeps_field(t: &Term) -> bool {
    t.subterms().any(|(t, _)| {
        let Term::Proj(_, _, inner) = t.strip_loc() else {
            return false;
        };
        let Term::Proj(_, _, call) = inner.strip_loc() else {
            return false;
        };
        matches!(call.spine().0, Term::Def(_))
    })
}

fn search(
    cx: &Ctx,
    exprs: &[Scrut],
    before: &Before,
    goal: &Value,
    base: usize,
) -> Result<Option<Found>> {
    let unfolded = match before.kept {
        true => Some(quote_internal(&cx.g(), base, goal)?),
        false => None,
    };
    let goal_term = unfolded.as_ref().unwrap_or(before.goal_term);
    let normals = (before.normals.iter())
        .map(|n| n.as_ref().map(|n| fields_taken(cx, n)).transpose())
        .collect::<Result<Vec<_>>>()?;
    // As for the scrutinees as they were read: neither may be part of another
    // or of its type.
    for (i, a) in normals.iter().enumerate() {
        let Some(a) = a else { continue };
        for (j, b) in normals.iter().enumerate() {
            if i != j && (occurs(a, &exprs[j].ty_term) || b.as_ref().is_some_and(|b| occurs(a, b)))
            {
                return Ok(None);
            }
        }
    }
    let place = |t: &Term| -> Result<Term> {
        if has_field_to_take(t) {
            let taken = fields_taken(cx, t)?;
            let as_read = held(&normals, t, base);
            if held(&normals, &taken, base)
                .iter()
                .zip(&as_read)
                .any(|(now, was)| *now && !was)
            {
                return Ok(taken);
            }
        }
        Ok(t.clone())
    };
    let new_goal = place(goal_term)?;
    let type_terms = (before.type_terms.iter())
        .map(place)
        .collect::<Result<Vec<_>>>()?;
    let occurrences: Vec<Option<&Term>> = normals.iter().map(Option::as_ref).collect();
    let copied = to_copy(cx, &occurrences, &type_terms, None, before.untouched, base);
    // A scrutinee's type can't mention a copied variable.
    if (exprs.iter()).any(|s| {
        free_levels(&s.ty_term, base)
            .iter()
            .any(|l| copied.contains(l))
    }) {
        return Ok(None);
    }
    let more = |now: &Term, was: &Term, written: Option<&Term>| {
        let written = written.map(|t| free_levels(t, base + exprs.len()));
        held(&normals, now, base)
            .iter()
            .zip(held(before.normals, was, base))
            .enumerate()
            .any(|(i, (now, was))| {
                *now && !was && !written.as_ref().is_some_and(|w| w.contains(&(base + i)))
            })
    };
    let in_goal = more(&new_goal, goal_term, before.written.map(|w| &w.goal));
    if !in_goal
        && !copied.iter().any(|&l| {
            let written = (before.written)
                .and_then(|w| w.copied.iter().find(|(copy, _)| *copy == l))
                .map(|(_, ty)| ty);
            more(&type_terms[l], &before.type_terms[l], written)
        })
    {
        return Ok(None);
    }
    let goal_folded = super::unrefined_goal(cx, &occurrences, &copied, goal, &new_goal, base)?;
    Ok(Some(Found {
        type_terms,
        goal_term: new_goal,
        copied,
        goal_folded,
        normals,
    }))
}

/// Which of `needles` are in `t`. One that mentions nothing (`True`) says
/// nothing of where it came from, so doesn't count.
fn held(needles: &[Option<Term>], t: &Term, base: usize) -> Vec<bool> {
    (needles.iter())
        .map(|n| {
            n.as_ref()
                .is_some_and(|n| !free_levels(n, base).is_empty() && occurs(n, t))
        })
        .collect()
}
