//! Counts of the elaborator's work that grows with a block's length, for
//! tests that a long block isn't quadratic or worse (SW-2021): unlike time,
//! they are the same on every run. Per thread, as a session elaborates on
//! the thread that loads it.

use std::cell::Cell;

thread_local! {
    static SCANNED: Cell<usize> = const { Cell::new(0) };
    static MEMO_PEAK: Cell<usize> = const { Cell::new(0) };
    static WALKED: Cell<usize> = const { Cell::new(0) };
    static LET_VALUES: Cell<usize> = const { Cell::new(0) };
    static SEARCHED: Cell<usize> = const { Cell::new(0) };
    static REFOLD_COMPARED: Cell<usize> = const { Cell::new(0) };
    static REFOLD_PASSES: Cell<usize> = const { Cell::new(0) };
    static SOLUTIONS_READ: Cell<usize> = const { Cell::new(0) };
    static HANDED_ON_WALKS: Cell<usize> = const { Cell::new(0) };
    static ARGUMENTS_LEFT: Cell<usize> = const { Cell::new(0) };
}

/// What was counted since the last [`reset`].
#[derive(Clone, Copy, Debug)]
pub struct Counts {
    /// The names compared in scans of a context's names for one
    /// (`Ctx::scope_position`).
    pub scanned: usize,
    /// The most answers the effects pre-pass's memo held at once
    /// (`performs_memo`).
    pub memo_peak: usize,
    /// The steps of the effects pre-pass's loop (`effects::walk_from`),
    /// each a part of an expression asked about.
    pub walked: usize,
    /// The enclosing `let`s' values evaluated by the zonk of a `let`, to
    /// read its own value back as it is where the body was elaborated
    /// (`zonk_let`).
    pub let_values: usize,
    /// The `auto` searches started on a goal (`auto::prove` at depth 0),
    /// those tried and undone included.
    pub searched: usize,
    /// The `let` forms compared with a sub-term by the zonk's folding back
    /// (`unify::refold`).
    pub refold_compared: usize,
    /// The passes `unify::refold` made to fold a form back, each a walk
    /// over the term.
    pub refold_passes: usize,
    /// The occurrences of an unknown whose solution the zonk applied to
    /// their arguments and read back (`unify::zonk_solved`), each work in
    /// proportion to the variables in scope.
    pub solutions_read: usize,
    /// The walks over a definition's whole body for where it hands on a
    /// parameter (`consume.rs`, `handed_on_by`).
    pub handed_on_walks: usize,
    /// The arguments of the solved unknowns in the terms of the arms checked,
    /// once each arm is done: what is held of them until the declaration is
    /// (`leaf_types`).
    pub arguments_left: usize,
}

/// Starts counting from zero.
pub fn reset() {
    SCANNED.set(0);
    MEMO_PEAK.set(0);
    WALKED.set(0);
    LET_VALUES.set(0);
    SEARCHED.set(0);
    REFOLD_COMPARED.set(0);
    REFOLD_PASSES.set(0);
    SOLUTIONS_READ.set(0);
    HANDED_ON_WALKS.set(0);
    ARGUMENTS_LEFT.set(0);
}

/// The counts since the last [`reset`].
pub fn counts() -> Counts {
    Counts {
        scanned: SCANNED.get(),
        memo_peak: MEMO_PEAK.get(),
        walked: WALKED.get(),
        let_values: LET_VALUES.get(),
        searched: SEARCHED.get(),
        refold_compared: REFOLD_COMPARED.get(),
        refold_passes: REFOLD_PASSES.get(),
        solutions_read: SOLUTIONS_READ.get(),
        handed_on_walks: HANDED_ON_WALKS.get(),
        arguments_left: ARGUMENTS_LEFT.get(),
    }
}

pub(crate) fn arguments_left(arguments: usize) {
    ARGUMENTS_LEFT.set(ARGUMENTS_LEFT.get().saturating_add(arguments));
}

pub(crate) fn handed_on_walk() {
    HANDED_ON_WALKS.set(HANDED_ON_WALKS.get().saturating_add(1));
}

pub(crate) fn solution_read() {
    SOLUTIONS_READ.set(SOLUTIONS_READ.get().saturating_add(1));
}

pub(crate) fn refold_compared() {
    REFOLD_COMPARED.set(REFOLD_COMPARED.get().saturating_add(1));
}

pub(crate) fn refold_pass() {
    REFOLD_PASSES.set(REFOLD_PASSES.get().saturating_add(1));
}

pub(crate) fn searched() {
    SEARCHED.set(SEARCHED.get().saturating_add(1));
}

pub(crate) fn let_value() {
    LET_VALUES.set(LET_VALUES.get().saturating_add(1));
}

pub(crate) fn walked() {
    WALKED.set(WALKED.get().saturating_add(1));
}

pub(crate) fn scanned(names: usize) {
    SCANNED.set(SCANNED.get().saturating_add(names));
}

pub(crate) fn memo_entries(entries: usize) {
    MEMO_PEAK.set(MEMO_PEAK.get().max(entries));
}
