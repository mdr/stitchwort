//! The elaborator's state, by lifetime (docs/proposals/elaborator-state.md).
//!
//! Each component holds the fields of one lifetime, and each mechanism that
//! walks the state (undoing an attempt, per-declaration cleanup, rewinding,
//! the check cache, the canonical dump) is a method that destructures its
//! component exhaustively: a new field doesn't compile until it says what
//! each mechanism does with it.
//!
//! The components (§4.1) are [`Options`], [`Session`], [`Unit`], [`Decl`],
//! [`Attempt`], [`Caches`], [`Tables`] and [`Presentation`], with the
//! kernel, the scope and the open goals held by the `Elaborator` itself:
//!
//! - [`Options`]: settings and test switches, and the cache key;
//! - `Kernel` (core's): the declarations, the machine and the derived
//!   caches, with no metavariables;
//! - [`Tables`]: what later units read (records, instances, tests, ...),
//!   each table of a kind that says how it is marked, rewound, encoded and
//!   dumped ([`table`]); the scope joins them in step 6;
//! - [`Session`]: project and cache bookkeeping, statistics, which unit
//!   made each declaration ([`owners`]) and the journal of the tables that
//!   log their changes ([`journal`], §4.8);
//! - [`Unit`]: the unit being elaborated, set aside whole while a library
//!   file is loaded inside one;
//! - [`Decl`]: per-declaration scratch, rebuilt by `Default`;
//! - [`Attempt`]: the inference state a failed attempt takes back;
//! - [`Caches`]: tables that can be emptied at any time;
//! - [`Presentation`]: navigation, goals shown, logs.

mod attempt;
mod caches;
mod decl;
mod journal;
mod metas;
mod options;
mod owners;
pub(crate) mod paths;
mod presentation;
pub(crate) mod project_names;
mod session;
mod table;
mod tables;
mod unit;

pub(crate) use attempt::Mark as AttemptMark;
pub(crate) use attempt::{Attempt, UntypedParameter};
pub(crate) use caches::Mark as CachesMark;
pub(crate) use caches::{Caches, TimeSkip};
pub(crate) use decl::{
    AppExpected, ComputedMatch, Conjunction, ContextMentions, Decl, HolesRetry, LambdaWaits,
    LoggedHole, RepeatArm, SettleOff, Settled, WatchedHole,
};
pub use journal::JournalStats;
pub(crate) use journal::{Checkpoint, Journal, Logged, LoggedSet, Logs, Transaction};
pub use metas::{Fallback, InstanceType, MetaStore};
pub(crate) use metas::{Meta, MetaSubject};
pub use options::Options;
pub(crate) use owners::UnitId;
pub(crate) use presentation::Mark as PresentationMark;
pub use presentation::Presentation;
pub(crate) use session::FreshMark as SessionFreshMark;
pub(crate) use session::Mark as SessionMark;
pub use session::Session;
pub(crate) use session::Stats;
pub(crate) use session::{Positions as SessionPositions, SessionLogs};
pub(crate) use table::{Codec, Dump, Ids};
pub(crate) use tables::Delta as TablesDelta;
pub(crate) use tables::Mark as TablesMark;
pub(crate) use tables::{Instances, Tables};
pub(crate) use tables::{Parts, Positions as TablesPositions, Writes as TablesWrites};
pub(crate) use unit::Mark as UnitMark;
pub(crate) use unit::{AutoArithmetic, Unit};

use std::cell::{Cell, RefCell};

/// A value put in a [`RefCell`] for the dynamic extent of a call: the
/// previous value is put back when this is dropped, or by
/// [`Scoped::finish`], which also gives the value the cell then held.
pub(crate) struct Scoped<'a, T> {
    cell: &'a RefCell<T>,
    old: Option<T>,
}

impl<'a, T> Scoped<'a, T> {
    pub(crate) fn set(cell: &'a RefCell<T>, value: T) -> Self {
        let old = cell.replace(value);
        Scoped {
            cell,
            old: Some(old),
        }
    }

    /// Puts the previous value back, and gives the one the cell held.
    pub(crate) fn finish(mut self) -> T {
        let old = self.old.take().expect("put back only once");
        self.cell.replace(old)
    }
}

impl<T> Drop for Scoped<'_, T> {
    fn drop(&mut self) {
        let Some(old) = self.old.take() else { return };
        match self.cell.try_borrow_mut() {
            Ok(mut cell) => *cell = old,
            // Only a borrow kept past the end of this scope, a bug, and the
            // value put in stays. A second panic would end the process.
            Err(_) => invariant!(
                std::thread::panicking(),
                "a scoped value is put back while its cell is borrowed"
            ),
        }
    }
}

/// [`Scoped`] for a [`Cell`].
pub(crate) struct ScopedCell<'a, T: Copy> {
    cell: &'a Cell<T>,
    old: T,
}

impl<'a, T: Copy> ScopedCell<'a, T> {
    pub(crate) fn set(cell: &'a Cell<T>, value: T) -> Self {
        let old = cell.replace(value);
        ScopedCell { cell, old }
    }
}

impl<T: Copy> Drop for ScopedCell<'_, T> {
    fn drop(&mut self) {
        self.cell.set(self.old);
    }
}
