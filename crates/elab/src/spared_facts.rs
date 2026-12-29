//! Facts that a `cases` which ran out goes without in the last check of its
//! body ([`crate::cases_followed`], SW-7939).
//!
//! In every case `cases` reads the facts in scope, to close it or to find what
//! to split. One that takes millions of steps to compute (`h: slow 22 = x`)
//! takes them all, though the goal may have nothing to do with it. What a fact
//! is worth can't be told without reading it, so none is left out where a
//! `cases` could be proved with it: only once the body has failed for good.
//!
//! In that check `byFacts` and `arithmetic` go without them too (SW-9130), in
//! the `t` of a `cases then t` or beside it: what is left of the steps isn't
//! enough to read one. A fact they are given by name is read, as is any that
//! `t` names.

use std::cell::RefCell;

use stitchwort_core::Term;
use stitchwort_core::collections::HashMap;
use stitchwort_core::value::{quote_at_most, quote_folded_at_most};

use crate::cases_failed::aside_within;
use crate::check::Ctx;

/// The steps a fact may take to compute in full. A try of a `cases` has 20
/// million, and reads each fact several times in each case.
const READING: u64 = 200_000;

/// The most nodes of a fact as written that is known again in another case,
/// and of one computed in full that is looked at.
const NODES: u64 = 2_000;

/// What one try found of the facts it met, by level.
#[derive(Default)]
pub(crate) struct SparedFacts {
    judged: RefCell<HashMap<usize, Judged>>,
}

/// Whether a fact is costly, with its type as written and the level it was
/// read at: a split makes every type anew, and most stay what they were.
struct Judged {
    written: Term,
    level: usize,
    costly: bool,
}

/// Whether the type of the variable at `l` takes more than [`READING`] steps
/// to compute. One that is only large isn't costly. Found on the side, so that
/// a look costs the proof nothing.
fn costly(cx: &Ctx, l: usize) -> bool {
    aside_within(cx, READING, || {
        let read = quote_at_most(&cx.g(), cx.level(), &cx.types[l], NODES)?;
        Ok(Some(read))
    })
    .is_none()
}

/// Whether `byFacts` and `arithmetic` are to go without the variable at `l`.
pub(crate) fn left_out(cx: &Ctx, l: usize) -> bool {
    cx.e.decl.cases_followed.spares()
        && match crate::cases::spared(cx) {
            Some(spared) => spared.leaves_out(cx, l),
            None => costly(cx, l),
        }
}

/// Whether one of the variables at `levels` is a costly fact.
pub(crate) fn any_costly(cx: &Ctx, levels: &[usize]) -> bool {
    levels.iter().any(|&l| costly(cx, l))
}

impl SparedFacts {
    /// Whether the variable at `l` is a fact to leave out.
    pub(crate) fn leaves_out(&self, cx: &Ctx, l: usize) -> bool {
        let level = cx.level();
        let Some(now) = aside_within(cx, READING, || {
            let written = quote_folded_at_most(&cx.g(), level, &cx.types[l], NODES)?;
            Ok(written)
        }) else {
            return costly(cx, l);
        };
        if let Some(known) = self.judged.borrow().get(&l)
            && match level.checked_sub(known.level) {
                Some(more) => crate::matching::same_shifted(&known.written, &now, more, 0),
                None => crate::matching::same_shifted(&now, &known.written, known.level - level, 0),
            }
        {
            return known.costly;
        }
        let costly = costly(cx, l);
        let judged = Judged {
            written: now,
            level,
            costly,
        };
        self.judged.borrow_mut().insert(l, judged);
        costly
    }
}
