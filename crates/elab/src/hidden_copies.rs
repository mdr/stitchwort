//! Whether a goal too large to compute in full hides a copy of a term inside
//! its calls (SW-8468).
//!
//! A `match` and a `rewrite` look for a term in the goal, and the usual
//! search reads the goal back with every call unfolded, so that it sees the
//! copies calls hide. A goal about a program that hashes a token it doesn't
//! know is too large for that, though the hash has nothing to do with the
//! term. Here the goal is read back unfolded except for the calls that
//! can't hold a copy, which stay as written ([`Sought::read`]).
//!
//! **Why a call left folded holds no copy.** What a call unfolds to, at any
//! depth, is made of its definition's body, which is closed, of what the
//! bodies reached from there mention, and of its arguments: the values they
//! hold, with functions passed in, their environments and instances among
//! them. Computing brings in no variable and no definition from elsewhere.
//! So a call is left folded in two cases, and in no other:
//!
//! - *By variable.* The term's normal form certainly mentions a variable
//!   ([`crate::matching::certainly`]) that no argument mentions, however
//!   deep. A part of the unfolding equal to the term by computation would
//!   have the same normal form, so would mention it, whatever names it is
//!   written with.
//! - *By definition.* The term's normal form is a call of a definition that
//!   doesn't unfold here (a theorem's, or an abstract type's function), and
//!   neither the call nor its arguments reach that definition
//!   ([`crate::unfold_path::Reach`], which reads the bodies of opaque and
//!   abstract definitions too). A copy, once computed, would be headed by
//!   it.
//!
//! An unknown might be filled in with anything, so a call that may hold one
//! is never left folded, and an unknown in what is read is no answer. A copy
//! that has a folded call as one of its parts lies around it, where the
//! caller looks. Terms equal by eta or as proofs only, with nothing of the
//! term in them, aren't copies: the usual search doesn't replace them.

use std::cell::RefCell;

use stitchwort_core::collections::HashSet;
use stitchwort_core::value::{Head, force, quote_as_written, quote_unfolded_keeping, sealed};
use stitchwort_core::{DefId, Term, Value};

use crate::check::{Ctx, Result};
use crate::matching::{certainly, mentions};
use crate::undo::{Snapshot, fatal, recoverable, recovered};
use crate::unfold_path::Reach;

/// What is known of a term's normal form without reading it back.
pub(crate) struct Sought {
    /// Variables it certainly mentions; may be empty.
    certain: HashSet<usize>,
    /// The definition that heads it, if that doesn't unfold here.
    head: Option<DefId>,
}

impl Sought {
    /// What is known of `value`, in a context of `level` variables, or
    /// `None` where that leaves no call folded.
    pub(crate) fn of(cx: &Ctx, value: &Value, level: usize) -> Result<Option<Sought>> {
        let g = cx.g();
        let certain = certainly(cx, value.clone(), level)?.unwrap_or_default();
        let head = match force(&g, value.clone())? {
            Value::Neutral(Head::Def(id), _) if sealed(&g, id) => Some(id),
            _ => None,
        };
        let some = head.is_some() || !certain.is_empty();
        Ok(some.then_some(Sought { certain, head }))
    }

    pub(crate) fn head(&self) -> Option<DefId> {
        self.head
    }

    /// `value`, under `level` variables, read back with every call unfolded
    /// but those that hold no copy of the term.
    pub(crate) fn read(&self, cx: &Ctx, level: usize, value: &Value) -> Result<Term> {
        let g = cx.g();
        let reach = RefCell::new(Reach::default());
        let mut keep = |level: usize, call: &Value| {
            let by_variable = match mentions(call) {
                Some((_, true)) => return Ok(None),
                Some((found, false)) => !self.certain.is_subset(&found),
                None => false,
            };
            if !by_variable && self.head.is_none() {
                return Ok(None);
            }
            let written = quote_as_written(&g, level, call)?;
            let kept = by_variable
                || self
                    .head
                    .is_some_and(|head| !reach.borrow_mut().may_hold(&g, &written, &[head]));
            Ok(kept.then_some(written))
        };
        Ok(quote_unfolded_keeping(&g, level, value, &mut keep)?)
    }
}

/// `f`, with at most `budget` steps and whatever it solved or bound undone:
/// `None` where it runs out or fails.
pub(crate) fn tried<'e, T>(
    cx: &mut Ctx<'e>,
    mut budget: u64,
    f: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
) -> Result<Option<T>> {
    let g = cx.g();
    let snapshot = Snapshot::take(cx);
    let result = g.machine.budget.limited(&mut budget, || f(cx));
    snapshot.restore(cx);
    match result {
        Ok(result) => Ok(result),
        Err(e) if fatal(&e) && !recoverable(cx, &e) => Err(e),
        Err(_) => {
            recovered(cx);
            Ok(None)
        }
    }
}
