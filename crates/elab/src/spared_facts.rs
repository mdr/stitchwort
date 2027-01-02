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
//!
//! **A fact that is only large** (SW-9150), such as `f: x ≠ full 22` for a tree
//! of four million nodes, takes few steps to compute, but no case that has it
//! can be written out, and so split as usual ([`Spares::Large`]). It is left out
//! in one more check, after the one that reads it.

use std::cell::RefCell;

use stitchwort_core::collections::HashMap;
use stitchwort_core::value::{quote_at_most, quote_folded_at_most};
use stitchwort_core::{Term, Value};

use crate::cases_failed::aside_within;
use crate::check::Ctx;

/// The steps a fact may take to compute in full. A try of a `cases` has 20
/// million, and reads each fact several times in each case.
const READING: u64 = 200_000;

/// The most nodes of a fact as written that is known again in another case,
/// and of one computed in full that is looked at.
const NODES: u64 = 2_000;

/// The most nodes of a fact, written out in full, that isn't large: a case's
/// goal and facts may have a million between them.
const LARGE: u64 = 20_000;

/// Which facts a check of a body leaves out.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Spares {
    #[default]
    None,
    /// Those that take a great many steps to compute.
    Costly,
    /// Those too that are large written out.
    Large,
}

/// What one try found of the facts it met, by level.
#[derive(Default)]
pub(crate) struct SparedFacts {
    /// Whether facts that are only large are left out too.
    large: bool,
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
    too_costly(cx, &cx.types[l])
}

/// [`costly`] of the fact `ty`.
pub(crate) fn too_costly(cx: &Ctx, ty: &Value) -> bool {
    aside_within(cx, READING, || {
        let read = quote_at_most(&cx.g(), cx.level(), ty, NODES)?;
        Ok(Some(read))
    })
    .is_none()
}

/// Whether the type of the variable at `l` has more than [`LARGE`] nodes, or
/// is costly.
fn large(cx: &Ctx, l: usize) -> bool {
    aside_within(cx, READING, || {
        Ok(quote_at_most(&cx.g(), cx.level(), &cx.types[l], LARGE)?)
    })
    .is_none()
}

/// What a check would have to leave out for none of the variables at `levels`
/// to be a costly or a large fact.
pub(crate) fn to_spare(cx: &Ctx, levels: &[usize]) -> Spares {
    if levels.iter().any(|&l| costly(cx, l)) {
        Spares::Costly
    } else if levels.iter().any(|&l| large(cx, l)) {
        Spares::Large
    } else {
        Spares::None
    }
}

/// Whether `byFacts` and `arithmetic` are to go without the variable at `l`.
pub(crate) fn left_out(cx: &Ctx, l: usize) -> bool {
    let spares = cx.e.decl.cases_followed.spares();
    spares != Spares::None
        && match crate::cases::spared(cx) {
            Some(spared) => spared.leaves_out(cx, l),
            None if spares == Spares::Large => large(cx, l),
            None => costly(cx, l),
        }
}

impl SparedFacts {
    pub(crate) fn of(spares: Spares) -> SparedFacts {
        SparedFacts {
            large: spares == Spares::Large,
            judged: RefCell::default(),
        }
    }

    fn judge(&self, cx: &Ctx, l: usize) -> bool {
        match self.large {
            true => large(cx, l),
            false => costly(cx, l),
        }
    }

    /// Whether the variable at `l` is a fact to leave out.
    pub(crate) fn leaves_out(&self, cx: &Ctx, l: usize) -> bool {
        let level = cx.level();
        let Some(now) = aside_within(cx, READING, || {
            let written = quote_folded_at_most(&cx.g(), level, &cx.types[l], NODES)?;
            Ok(written)
        }) else {
            return self.judge(cx, l);
        };
        if let Some(known) = self.judged.borrow().get(&l)
            && match level.checked_sub(known.level) {
                Some(more) => crate::matching::same_shifted(&known.written, &now, more, 0),
                None => crate::matching::same_shifted(&now, &known.written, known.level - level, 0),
            }
        {
            return known.costly;
        }
        let costly = self.judge(cx, l);
        let judged = Judged {
            written: now,
            level,
            costly,
        };
        self.judged.borrow_mut().insert(l, judged);
        costly
    }
}
