//! Which call in a lambda performs an ability that is refused outside it
//! (SW-8992).
//!
//! In `Fail.toResult (() => (IO.print "a"; x))` the lambda's row is worked
//! out from what its body performs, and `IO` in it is no mistake: it becomes
//! part of what the call of `Fail.toResult` performs. Only where that call is
//! run in a row without `IO` is it refused, and the error is about the whole
//! call, or the outermost of several inside each other.
//!
//! So each computation moved into a row that is still open is noted here,
//! with where it is and what it performs. When a call is refused, the note
//! says which computation inside it is the one to show: innermost, performing
//! the ability in a row that ended up in the call's, with no handler of that
//! ability between them. It is only where the label goes: nothing is decided
//! by it.

use stitchwort_core::Value;
use stitchwort_core::value::{Elim, Head, force};
use stitchwort_syntax::Span;

use crate::check::{Ctx, Result};
use crate::effects::Row;
use crate::lift::within;

/// A computation moved into a row ending in an unknown.
pub(crate) struct RowMove {
    at: Span,
    does: Does,
    /// The end of the row it was moved into, an unknown then, and which.
    end: Value,
    unknown: usize,
    /// How long the trail of solutions was.
    solutions: usize,
}

enum Does {
    /// Performs the abilities `own`. Its row has those in `all`: also the ones
    /// of the row it was moved into, which its unknown rest was given then.
    Performs { own: Vec<usize>, all: Vec<usize> },
    /// Is a `handle` of this one, which passes on every other.
    Handles(usize),
}

impl RowMove {
    /// Whether it was noted before there were `metas` unknowns and
    /// `solutions` solutions, so that undoing back to there keeps it.
    pub(crate) fn before(&self, metas: usize, solutions: usize) -> bool {
        self.unknown < metas && self.solutions <= solutions
    }
}

/// Notes that the computation at the current position, which performs `own`
/// and whose row then has `all`, was moved into `into`.
pub(crate) fn note(cx: &Ctx, own: Vec<usize>, all: Vec<usize>, into: &Row) {
    note_move(cx, Does::Performs { own, all }, into);
}

/// Notes that a `handle` of `ability` at the current position runs in `into`.
pub(crate) fn note_handler(cx: &Ctx, ability: usize, into: &Row) {
    note_move(cx, Does::Handles(ability), into);
}

fn note_move(cx: &Ctx, does: Does, into: &Row) {
    let Some(end @ Value::Neutral(Head::Meta(unknown), _)) = &into.tail else {
        return;
    };
    cx.e.attempt.row_moves.borrow_mut().push(RowMove {
        at: cx.span,
        does,
        end: end.clone(),
        unknown: *unknown,
        solutions: cx.e.attempt.store.meta_trail.borrow().len(),
    });
}

/// Where, inside the computation at the current position, whose row ends in
/// `tail`, the ability `ability` is performed. `None` if that isn't known.
#[cold]
pub(crate) fn performed_at(cx: &Ctx, tail: &Value, ability: usize) -> Option<Span> {
    let whole = cx.span;
    let inside = |outer: Span, inner: Span| outer != inner && within(outer, inner);
    let g = cx.g();
    g.machine.budget.uncounted(|| {
        let end = unknown_end(cx, tail).ok()??;
        let moves = cx.e.attempt.row_moves.borrow();
        let moves: Vec<&RowMove> = (moves.iter())
            .filter(|m| inside(whole, m.at))
            .filter(|m| matches!(unknown_end(cx, &m.end), Ok(Some(e)) if e == end))
            .collect();
        let performing: Vec<Span> = (moves.iter())
            .filter(|m| matches!(&m.does, Does::Performs { own, .. } if own.contains(&ability)))
            .map(|m| m.at)
            .collect();
        // One inside a computation that doesn't perform it is mostly handled
        // there.
        let lets_out = |around: &RowMove| match &around.does {
            Does::Handles(handled) => *handled != ability,
            Does::Performs { own, all } => {
                own.contains(&ability)
                    || all.contains(&ability)
                        && !crate::effects::handled_where(cx, ability, |at| at == around.at)
            }
        };
        let reaches = |at: Span| (moves.iter()).all(|m| !inside(m.at, at) || lets_out(m));
        let mut found: Vec<Span> = (performing.iter().copied())
            .filter(|&at| reaches(at))
            .collect();
        // It isn't where it is in an argument that is run before the call
        // (`Fail.ensure ok "${ask()}"`): with nothing in there that handles
        // the ability, any will do.
        let handled = crate::effects::handled_where(cx, ability, |at| inside(whole, at))
            || (moves.iter()).any(|m| matches!(m.does, Does::Handles(a) if a == ability));
        if found.is_empty() && !handled {
            found = performing;
        }
        (found.iter().copied())
            .filter(|&at| !found.iter().any(|&within_it| inside(at, within_it)))
            .min_by_key(|at| at.start)
    })
}

/// The unknown that the row ending in `tail` ends in now, if any. Not read
/// with `effects::decode`, which takes notes of what it reads.
fn unknown_end(cx: &Ctx, tail: &Value) -> Result<Option<usize>> {
    let g = cx.g();
    let mut value = force(&g, tail.clone())?;
    loop {
        let next = match &value {
            Value::Neutral(Head::Meta(unknown), _) => return Ok(Some(*unknown)),
            // `Ops op res`, whose `op` is `Plus A (Plus B … (RowOp e))`.
            Value::Ctor(_, _, fields) if fields.len() == 2 => fields[0].clone(),
            Value::Data(_, args) if args.len() == 2 => args[1].clone(),
            Value::Neutral(Head::Def(_), spine) if spine.len() == 1 => match &spine[0] {
                Elim::App(end, _) => end.clone(),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        value = force(&g, next)?;
    }
}
