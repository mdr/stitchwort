//! [`Attempt`]: the inference state of the declaration being elaborated
//! that a failed attempt takes back (`undo.rs`), and that is emptied before
//! each declaration (`Elaborator::clear_metas`).
//!
//! The metavariables themselves are its [`MetaStore`] (`Attempt::store`,
//! globals-split.md step 8e): [`Attempt::mark`] and [`Attempt::restore`]
//! mark and put back the store first, and cut the tables keyed by
//! metavariable (or by place in the trail) at its mark.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::{DefId, Value};
use stitchwort_syntax::{Diagnostic, Span};

use super::metas::{MetaStore, MetasMark};
use crate::unify::{RowConstraint, Waiting};
use crate::{auto, defaults, lift, numbers, queue, rewrite, rows};

/// An unannotated lambda's parameter ([`Attempt::parameter_metas`]).
#[derive(Clone)]
pub(crate) struct UntypedParameter {
    pub(crate) name: String,
    /// The lambda, where it is a section that only reads fields, `.id`.
    pub(crate) section: Option<std::rc::Rc<stitchwort_syntax::ast::Expr>>,
}

impl UntypedParameter {
    pub(crate) fn named(name: &str) -> UntypedParameter {
        UntypedParameter {
            name: name.to_string(),
            section: None,
        }
    }
}

#[derive(Default)]
pub(crate) struct Attempt {
    /// The metavariables, their solutions and the tables beside them.
    pub(crate) store: MetaStore,
    /// Auto arguments still to be proved in the current declaration.
    pub(crate) obligations: RefCell<Vec<auto::Obligation>>,
    /// While `Elaborator::solve_obligations_until_stuck` resumes the queue:
    /// the obligations it has taken out of `obligations` to retry, so a
    /// message made then (`Ctx::former_note`) still sees what they ask.
    /// Only messages read it; a nested call adds its own after the outer
    /// call's and takes them back before returning, so not marked.
    pub(crate) set_aside: RefCell<Vec<auto::Obligation>>,
    /// Row unknowns made for row-polymorphic functions' implicit row
    /// parameters in the current declaration: defaulted to the empty row if
    /// nothing else decides them (docs/proposals/effect-polymorphism.md
    /// §5.C.1, D1123).
    pub(crate) row_metas: RefCell<Vec<rows::RowMeta>>,
    /// What each of those that was given abilities ends in, defaulted after
    /// everything else.
    pub(crate) row_rests: RefCell<Vec<rows::RowRest>>,
    /// The row unknowns that a computation performing nothing besides what
    /// their row names was run in (`rows::note_given`).
    pub(crate) rows_given: RefCell<Vec<stitchwort_core::value::Value>>,
    /// Row comparisons put aside until more is known (`unify_postponing`),
    /// retried with the obligations.
    pub(crate) row_constraints: RefCell<Vec<rows::Postponed>>,
    /// The rows made for code with no row written, a lambda's mostly
    /// (`effects::RowBirth`): read at the end of a body to see whether one
    /// came out in another order than a written row has
    /// (`Elaborator::rows_in_order`). Cut on undo with the unknowns.
    pub(crate) row_births: RefCell<Vec<crate::effects::RowBirth>>,
    /// The computations moved into rows still open (`row_moves.rs`), for
    /// where an error about an ability has its label. Cut on undo with the
    /// unknowns and their solutions.
    pub(crate) row_moves: RefCell<Vec<crate::row_moves::RowMove>>,
    /// Checks waiting for an unknown type to be known, resumed as it is
    /// (`queue.rs`; docs/proposals/postponement.md).
    pub(crate) queue: queue::Queue,
    /// Comparisons that met a helper not lifted yet, compared again once it
    /// is (`lift::await_helpers`).
    pub(crate) awaiting_helpers: RefCell<Vec<lift::AwaitingHelpers>>,
    /// `rewrite` motives that held an unknown when they were made, checked
    /// once it is solved (`rewrite::KeptMotive`).
    pub(crate) kept_motives: RefCell<Vec<rewrite::KeptMotive>>,
    /// Metavariables that literals made `Nat` in the current declaration.
    pub(crate) defaulted: RefCell<Vec<numbers::Defaulted>>,
    /// Record literals in the current declaration whose type the
    /// field-name rule chose at its end (`records.rs`), and that type's
    /// name: an implicit argument left unsolved after one is reported at it
    /// (SW-946).
    pub(crate) defaulted_records: RefCell<Vec<(Span, String)>>,
    /// Helpers elaborated in the current declaration and not yet lifted
    /// (`lift.rs`).
    pub(crate) drafts: RefCell<Vec<lift::Draft>>,
    /// How many failures were given as known that had drafted helpers
    /// (`known_arms.rs`), which are not in `drafts`: whoever asks whether a
    /// failure drafted any is to be told so all the same.
    pub(crate) known_drafted: Cell<u32>,
    /// The same of those that had noted open goals.
    pub(crate) known_open: Cell<u32>,
    /// The keys of the local definitions met in the current declaration,
    /// for `E-DUPLICATE`. Not emptied by [`Attempt::reset`]: the code that
    /// starts a declaration's local definitions empties it.
    pub(crate) local_keys: RefCell<Vec<(String, Span)>>,
    /// `W-LAMBDA-SHADOW` warnings, found while checking a lambda, where only
    /// a shared reference to the elaborator is at hand. One per lambda
    /// (checking can reach the same lambda twice); drained with `warnings`.
    /// Also others found while checking, such as `W-NO-EFFECT` (one per
    /// statement line, dropped when an attempt is undone, `undo.rs`).
    /// Swapped out while a library file is loaded (`library::Context`), and
    /// not emptied by [`Attempt::reset`].
    pub(crate) lambda_warnings: RefCell<Vec<Diagnostic>>,
    /// The rules of `rewrite repeatedly` calls (by the rule's span) that
    /// have applied in the declaration being checked: a call checked again
    /// (once per case of `cases then`) warns that a rule never applied
    /// (`L-REWRITE-UNUSED`) only if it applied in none.
    pub(crate) fired_rules: RefCell<Vec<Span>>,
    /// Errors from the other bad branches of a case whose first bad branch's
    /// error is the one returned. Where only a shared reference to the
    /// elaborator is at hand; a definition that fails reports them after its
    /// own error, and one that succeeds (the check was an attempt that was
    /// undone) drops them. Not emptied by [`Attempt::reset`]: the
    /// declaration's code drains it.
    pub(crate) branch_errors: RefCell<Vec<Diagnostic>>,
    /// The frozen metavariables standing for local definitions, with their
    /// names, for messages.
    pub(crate) local_metas: RefCell<HashMap<usize, String>>,
    /// Names for unknowns, newest last: an unknown type solved with what an
    /// alias unfolds to (`List Nat`) where the alias (`Counts`) was
    /// expected, with the alias. Only dot notation reads it, for a variable
    /// of that type (`counts.size`), so terms keep the unfolded type
    /// (SW-858, D2092). A list, so an attempt undone truncates it.
    pub(crate) meta_names: RefCell<Vec<(usize, Value)>>,
    /// The unknown types that a call which can't be judged as performing or
    /// not was checked against while they were unknown
    /// (`effects::note_unjudged_type`): one solved as a computation's type
    /// may be so only because nothing has run that call. A list, so an
    /// attempt undone truncates it.
    pub(crate) unjudged_types: RefCell<Vec<usize>>,
    /// The unknown types of variables that an automatic proof took for the
    /// proof, which solved them (`auto::prove`): a guess, that no error should
    /// be about. A list, so an attempt undone truncates it.
    pub(crate) guessed_types: RefCell<Vec<usize>>,
    /// The dictionaries of operators (`==`, `+`, `<`, …) that weren't found
    /// when the operator was elaborated, by metavariable: the method called,
    /// the field of its interface it projects, and how many type arguments
    /// come before the dictionary, and the span of the operation (where hover
    /// is told the instance's function once it is found). One found to be a global instance by the
    /// end is written as that instance's field, as it is when found at once
    /// (`interfaces::specialise_operators`).
    pub(crate) operator_dictionaries: RefCell<HashMap<usize, (DefId, usize, usize, Span)>>,
    /// The dictionaries found in scope (§5.5 step 4: a local variable, or
    /// a superclass path from one), by metavariable, each with the length
    /// of `MetaStore::meta_trail` before it was solved, so a snapshot's
    /// restore drops those it undoes. Such an operator dictionary stays
    /// generic at the end, even when its solution (a `let`'s value, written
    /// in place of the variable) has since become a global instance's
    /// record: [`crate::Elaborator::specialise_operators`].
    pub(crate) local_dictionaries: RefCell<HashMap<usize, usize>>,
    /// The parameter defaults of the local definitions in scope, by what
    /// their name stands for (`defaults::LocalHead`).
    pub(crate) local_defaults: RefCell<HashMap<defaults::LocalHead, Rc<defaults::LocalDefaults>>>,
    /// The metavariables standing for a `_` written where a proof goes:
    /// `E-UNSOLVED` suggests `?` for them (D641). Cleared with the
    /// metavariables.
    pub(crate) proof_holes: RefCell<stitchwort_core::collections::HashSet<usize>>,
    /// Those standing for a `_` written where any type is expected, whether
    /// or not that is evidently a proposition: only for `E-UNSOLVED`'s note
    /// about `?`. [`Self::proof_holes`] also decides when one is reported.
    pub(crate) written_holes: RefCell<stitchwort_core::collections::HashSet<usize>>,
    /// The metavariables standing for the types of an unannotated lambda's
    /// parameters, with the parameters, for messages. Cleared with the
    /// metavariables.
    pub(crate) parameter_metas: RefCell<HashMap<usize, UntypedParameter>>,
    /// The bounded binders met (`∀ (x ∈ c)`, D3841), as the variable's span,
    /// the range's and the variable's name, for the notes on their errors
    /// ([`crate::membership::note_bounded`]). Only spans, so an entry left
    /// by an undone attempt is still true; cleared with the metavariables.
    pub(crate) bounded_binders: RefCell<Vec<(Span, Span, String)>>,
    /// The instance steps each obligation tree has taken so far (§5.5 step
    /// 7), by its first metavariable. Not restored when an attempt is
    /// undone: steps spent aren't refunded. Emptied with the metavariables
    /// ([`Attempt::reset`]), whose numbers it is keyed by: so it lasts as
    /// long as they do, which is less than a declaration.
    pub(crate) instance_steps: RefCell<HashMap<usize, usize>>,

    // The unifier's own state (`unify.rs`, through `unify::Unifier`).
    /// While `unify::unify_postponing` runs: the row constraints it put
    /// aside. Set and put back by a guard (`state::Scoped`), so not marked.
    pub(crate) postponed: RefCell<Option<Vec<RowConstraint>>>,
    /// Set when a computation whose divergence is a signature's variable
    /// (`{e} a` for a bare `e`) met something it couldn't be compared with
    /// as it stands: a body that then fails may check with `e` total
    /// (docs/proposals/partial-stage-3.md §2.2, D1215). Taken before and
    /// after each body ([`Attempt::take_rigid_divergence`], in
    /// `Elaborator::group`).
    ///
    /// Deliberately not restored when an attempt is undone (SW-1147), nor
    /// emptied by [`Attempt::reset`] or a rewind: a meeting anywhere in the
    /// body counts, in an attempt that was undone too. It isn't a fact about
    /// the final elaboration but a trigger: a body that fails after one is
    /// checked once more with the divergence total, and that second check's
    /// result replaces the first's. An extra trigger from an undone attempt
    /// therefore costs a second check of a body that failed anyway; it can
    /// only turn a failure into a pass if the program really checks with
    /// `e` total. Restoring the flag on undo could skip the second check
    /// where it is needed (the undone attempt is often the one whose
    /// comparison failed, the body then failing on a fallback), rejecting
    /// programs that are accepted now, so it is kept as it behaved.
    /// Cleared at the start of each body (`Elaborator::group`), which is
    /// what keeps it from leaking between declarations.
    pub(crate) rigid_divergence: Cell<bool>,
    /// What the rows of lambdas whose types aren't written turned out to
    /// need. Like [`Attempt::rigid_divergence`], a trigger for checking such
    /// a lambda again (`check::infer::with_own_row`) and for messages, never
    /// a fact about the elaboration kept: so it isn't restored either. Each
    /// lambda clears it before its body.
    pub(crate) lambda_rows: RefCell<crate::effects::LambdaRows>,
    /// While `unify::unify_awaiting_helpers` runs: the frozen metavariables
    /// of the helpers not lifted yet, taken as equal to whatever they meet.
    /// Set by a guard.
    pub(crate) awaited_helpers: RefCell<Option<HashSet<usize>>>,
    /// While `unify::unify_solving_arguments` runs. Set by a guard.
    pub(crate) solving_arguments: Cell<bool>,
    /// Whether `unify::solve` writes a call that steps at once as the call,
    /// not its first step: `Nat.pow 2 (Succ k)`, not `Nat.pow 2 k * 2`, so
    /// a decision procedure can be matched against the part of a goal an
    /// unknown stands for as written (`auto.rs`). Set by a guard.
    pub(crate) calls_as_written: Cell<bool>,
    /// While `unify::unify_abstracting` runs. Set by a guard.
    pub(crate) abstracting: Cell<bool>,
    /// Whether a `rewrite` inside the proof of a rule of `rewrite
    /// repeatedly` was kept from taking an `if` to its branch
    /// ([`crate::check::Ctx::in_rule_proof`]): the list is then worth
    /// running again with that step, if it fails.
    pub(crate) held_if_step: Cell<bool>,
    /// While `unify::unify_reading_arguments` runs. Set by a guard.
    pub(crate) reading_arguments: Cell<bool>,
    /// Whether `unify::solve` has solved an unknown by
    /// `unify::arguments_over_scope`'s reading since
    /// `unify::unify_reading_arguments` began. Set by a guard there.
    pub(crate) read_an_argument: Cell<bool>,
    /// How many comparisons of two calls of one definition by their
    /// arguments (`unify::unify_step`'s first rule) are open around the
    /// current pair. Set by a guard.
    pub(crate) argument_checks: Cell<usize>,
    /// How many `unify::nested` runs are open around the current pair.
    /// Set by a guard.
    pub(crate) nested_runs: Cell<usize>,
    /// While the outermost `unify::run` of a comparison runs: the pairs of
    /// calls found different in it (`unify::CallMemo`). Set by a guard.
    pub(crate) call_memo: RefCell<Option<crate::unify::CallMemo>>,
    /// Two calls whose numbers differ, from the last comparison that ran out
    /// with such a pair in it: only for the note of the declaration's error,
    /// which takes it at the declaration's end. An undone attempt's stays,
    /// as the error may be passed on from there.
    pub(crate) numbers_apart: RefCell<Option<crate::unify::NumbersApart>>,
    /// The solutions made while comparing two calls of a definition stuck
    /// on an unknown by their arguments (`unify::unify_step`): each
    /// metavariable and its place in `MetaStore::meta_trail`. Equal arguments
    /// are enough for equal calls, not needed for them, so for a definition
    /// that isn't injective such a solution is one of several. Not all that
    /// are: a comparison that solves from arguments throughout
    /// (`unify::unify_solving_arguments` and what is built on it) and the
    /// fallbacks (`unify::fill_arguments`) note none. So this can't say that a
    /// solution is the only one. Only counted
    /// (`unify::solved_lossily`, for `queue.rs`), never acted on. Cut at the
    /// trail's length when solutions are taken back; not emptied by a
    /// rewind (the next declaration's [`Attempt::reset`] empties it).
    pub(crate) lossy: RefCell<Vec<(usize, usize)>>,
    /// While `unify::unify_waiting` runs: the unknowns the queue still has
    /// to settle (`queue::pending`), on which a pair may wait. Set by a
    /// guard.
    pub(crate) pending: RefCell<HashSet<usize>>,
    /// While `unify::unify_waiting` runs, outside any comparison nested in
    /// it: the pairs set aside. Set by a guard.
    pub(crate) waiting: RefCell<Option<Vec<Waiting>>>,
}

/// The warnings undoing an attempt drops ([`Mark`]): those that say
/// something about what the attempt did.
const UNDONE_WARNINGS: [&str; 7] = [
    crate::no_effect::CODE,
    crate::rewrite::UNUSED_RULE,
    crate::rewrite::NO_RULES,
    crate::walk::UNUSED_ITEM,
    crate::facts::UNUSED_ITEM,
    "W-REWRITE-UNCONFIRMED",
    "W-MATCH-UNCONFIRMED",
];

/// Where an [`Attempt`] was: lengths only, so taking one allocates nothing.
/// The tables keyed by metavariable need no entry: they are cut by the
/// metavariables' own mark, which `undo::Snapshot` keeps.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Mark {
    store: MetasMark,
    obligations: usize,
    row_metas: usize,
    rows_given: usize,
    row_constraints: usize,
    queue: queue::Mark,
    awaiting_helpers: usize,
    kept_motives: usize,
    defaulted: usize,
    defaulted_records: usize,
    drafts: usize,
    known_drafted: u32,
    known_open: u32,
    local_keys: usize,
    /// How many warnings were noted: one of [`UNDONE_WARNINGS`] found in an
    /// attempt undone is dropped, since it was judged with what the attempt
    /// assumed (or, for the `UNCONFIRMED` ones, describes a result undone).
    lambda_warnings: usize,
    branch_errors: usize,
    meta_names: usize,
    unjudged_types: usize,
    guessed_types: usize,
}

impl Mark {
    /// How many metavariables there were: those numbered below were made
    /// before the mark.
    pub(crate) fn metas(&self) -> usize {
        self.store.metas
    }

    /// How long the trail of solutions was.
    pub(crate) fn trail(&self) -> usize {
        self.store.trail
    }

    /// How many number literals had been made `Nat` at once
    /// (`numbers::Defaulted`).
    pub(crate) fn defaulted(&self) -> usize {
        self.defaulted
    }

    /// How many helpers had been drafted, as [`Attempt::drafted`] counts.
    pub(crate) fn drafts(&self) -> usize {
        self.drafts + self.known_drafted as usize
    }

    /// How many failures known had noted open goals ([`Attempt::known_open`]).
    pub(crate) fn known_open(&self) -> u32 {
        self.known_open
    }

    /// How many warnings had been noted.
    pub(crate) fn warnings(&self) -> usize {
        self.lambda_warnings
    }

    /// How many errors of arms beside the first there were.
    pub(crate) fn branch_errors(&self) -> usize {
        self.branch_errors
    }
}

impl Attempt {
    /// How many helpers have been drafted (`lift.rs`), and how many failures
    /// known that had drafted some: to compare with a mark's.
    pub(crate) fn drafted(&self) -> usize {
        self.drafts.borrow().len() + self.known_drafted.get() as usize
    }

    /// Where this is now, to [`Attempt::restore`] to.
    pub(crate) fn mark(&self) -> Mark {
        let Attempt {
            fired_rules: _,
            store,
            obligations,
            row_metas,
            rows_given,
            row_constraints,
            queue,
            awaiting_helpers,
            kept_motives,
            defaulted,
            defaulted_records,
            drafts,
            known_drafted,
            known_open,
            local_keys,
            lambda_warnings,
            branch_errors,
            meta_names,
            unjudged_types,
            guessed_types,
            // Keyed by metavariable (or by trail position): cut at the
            // metavariables' mark.
            local_metas: _,
            operator_dictionaries: _,
            local_dictionaries: _,
            local_defaults: _,
            proof_holes: _,
            written_holes: _,
            parameter_metas: _,
            bounded_binders: _,
            // Cut at the trail's mark.
            lossy: _,
            // Cut with the metavariables.
            row_births: _,
            row_moves: _,
            row_rests: _,
            // Not restored (see the fields).
            rigid_divergence: _,
            lambda_rows: _,
            instance_steps: _,
            // Each set and put back by a guard around one call, which an
            // attempt is either inside or outside of whole.
            postponed: _,
            awaited_helpers: _,
            solving_arguments: _,
            calls_as_written: _,
            abstracting: _,
            held_if_step: _,
            reading_arguments: _,
            read_an_argument: _,
            argument_checks: _,
            nested_runs: _,
            call_memo: _,
            numbers_apart: _,
            pending: _,
            set_aside: _,
            waiting: _,
        } = self;
        Mark {
            store: store.mark(),
            obligations: obligations.borrow().len(),
            row_metas: row_metas.borrow().len(),
            rows_given: rows_given.borrow().len(),
            row_constraints: row_constraints.borrow().len(),
            queue: queue.mark(),
            awaiting_helpers: awaiting_helpers.borrow().len(),
            kept_motives: kept_motives.borrow().len(),
            defaulted: defaulted.borrow().len(),
            defaulted_records: defaulted_records.borrow().len(),
            drafts: drafts.borrow().len(),
            known_drafted: known_drafted.get(),
            known_open: known_open.get(),
            local_keys: local_keys.borrow().len(),
            lambda_warnings: lambda_warnings.borrow().len(),
            branch_errors: branch_errors.borrow().len(),
            meta_names: meta_names.borrow().len(),
            unjudged_types: unjudged_types.borrow().len(),
            guessed_types: guessed_types.borrow().len(),
        }
    }

    /// Back to `mark`: the metavariables first, then the tables keyed by
    /// them, cut at the metavariables' mark.
    pub(crate) fn restore(&self, mark: Mark) {
        let Attempt {
            fired_rules: _,
            store,
            obligations,
            row_metas,
            row_rests,
            rows_given,
            row_constraints,
            queue,
            awaiting_helpers,
            kept_motives,
            defaulted,
            defaulted_records,
            drafts,
            known_drafted,
            known_open,
            local_keys,
            lambda_warnings,
            branch_errors,
            local_metas,
            meta_names,
            unjudged_types,
            guessed_types,
            operator_dictionaries,
            local_dictionaries,
            local_defaults,
            proof_holes,
            written_holes,
            parameter_metas,
            bounded_binders: _,
            lossy,
            row_births,
            row_moves,
            // As in `mark`.
            rigid_divergence: _,
            lambda_rows: _,
            instance_steps: _,
            postponed: _,
            awaited_helpers: _,
            solving_arguments: _,
            calls_as_written: _,
            abstracting: _,
            held_if_step: _,
            reading_arguments: _,
            read_an_argument: _,
            argument_checks: _,
            nested_runs: _,
            call_memo: _,
            numbers_apart: _,
            pending: _,
            set_aside: _,
            waiting: _,
        } = self;
        store.restore(mark.store);
        let (metas, trail) = (mark.store.metas, mark.store.trail);
        lossy.borrow_mut().retain(|(_, at)| *at < trail);
        row_births.borrow_mut().retain(|b| b.unknown < metas);
        (row_moves.borrow_mut()).retain(|m| m.before(metas, trail));
        row_rests.borrow_mut().retain(|r| r.unknown < metas);
        rows_given.borrow_mut().truncate(mark.rows_given);
        local_metas.borrow_mut().retain(|m, _| *m < metas);
        operator_dictionaries.borrow_mut().retain(|m, _| *m < metas);
        local_dictionaries.borrow_mut().retain(|_, at| *at < trail);
        local_defaults.borrow_mut().retain(|h, _| h.before(metas));
        proof_holes.borrow_mut().retain(|m| *m < metas);
        written_holes.borrow_mut().retain(|m| *m < metas);
        parameter_metas.borrow_mut().retain(|m, _| *m < metas);
        obligations.borrow_mut().truncate(mark.obligations);
        row_metas.borrow_mut().truncate(mark.row_metas);
        row_constraints.borrow_mut().truncate(mark.row_constraints);
        queue.restore(mark.queue, store, metas);
        awaiting_helpers
            .borrow_mut()
            .truncate(mark.awaiting_helpers);
        kept_motives.borrow_mut().truncate(mark.kept_motives);
        defaulted.borrow_mut().truncate(mark.defaulted);
        defaulted_records
            .borrow_mut()
            .truncate(mark.defaulted_records);
        drafts.borrow_mut().truncate(mark.drafts);
        known_drafted.set(mark.known_drafted);
        known_open.set(mark.known_open);
        local_keys.borrow_mut().truncate(mark.local_keys);
        meta_names.borrow_mut().truncate(mark.meta_names);
        (unjudged_types.borrow_mut()).truncate(mark.unjudged_types);
        (guessed_types.borrow_mut()).truncate(mark.guessed_types);
        // The errors of other bad branches of an attempt undone here.
        crate::trace::truncate(&mut branch_errors.borrow_mut(), mark.branch_errors);
        let mut i = 0;
        crate::trace::retain(&mut lambda_warnings.borrow_mut(), |w| {
            i += 1;
            i <= mark.lambda_warnings || !UNDONE_WARNINGS.contains(&w.code)
        });
    }

    /// `f` with no metavariables, nor anything noted of them: for values
    /// kept from an attempt that is over, in which one is unknown, and not
    /// what has its number now. What `f` elaborates is an attempt of its own,
    /// and undoing it (`undo.rs`) cuts every table below at the number of
    /// metavariables there are: so what is here is set aside whole and put
    /// back after, the queued checks and the terms they were filled with
    /// included, which the open goals are still to be printed with.
    ///
    /// What only messages read is there for `f` too, so that a value prints
    /// as it did when it was kept.
    pub(crate) fn without_unknowns<T>(&self, f: impl FnOnce() -> T) -> T {
        let aside = Attempt::default();
        (aside.store.print_labels.borrow_mut()).clone_from(&self.store.print_labels.borrow());
        (aside.local_metas.borrow_mut()).clone_from(&self.local_metas.borrow());
        aside.store.mirrors.show_as(&self.store.mirrors);
        self.exchange(&aside);
        let out = f();
        self.exchange(&aside);
        out
    }

    /// Exchanges what is kept of the metavariables with `other`'s: what
    /// [`Attempt::reset`] empties, but for the spans.
    fn exchange(&self, other: &Attempt) {
        let Attempt {
            store,
            obligations,
            row_metas,
            row_rests,
            rows_given,
            row_constraints,
            queue,
            awaiting_helpers,
            kept_motives,
            defaulted,
            defaulted_records,
            drafts,
            known_drafted,
            known_open,
            local_metas,
            meta_names,
            unjudged_types,
            guessed_types,
            operator_dictionaries,
            local_dictionaries,
            local_defaults,
            proof_holes,
            written_holes,
            parameter_metas,
            lossy,
            row_births,
            row_moves,
            instance_steps,
            // Only spans, names, warnings and errors.
            bounded_binders: _,
            fired_rules: _,
            local_keys: _,
            lambda_warnings: _,
            branch_errors: _,
            // Triggers (see the fields).
            rigid_divergence: _,
            lambda_rows: _,
            // Set only inside a call, by a guard.
            postponed: _,
            awaited_helpers: _,
            solving_arguments: _,
            calls_as_written: _,
            abstracting: _,
            held_if_step: _,
            reading_arguments: _,
            read_an_argument: _,
            argument_checks: _,
            nested_runs: _,
            call_memo: _,
            numbers_apart: _,
            pending: _,
            set_aside: _,
            waiting: _,
        } = self;
        store.exchange(&other.store);
        obligations.swap(&other.obligations);
        row_metas.swap(&other.row_metas);
        row_rests.swap(&other.row_rests);
        rows_given.swap(&other.rows_given);
        row_constraints.swap(&other.row_constraints);
        queue.exchange(&other.queue);
        awaiting_helpers.swap(&other.awaiting_helpers);
        kept_motives.swap(&other.kept_motives);
        defaulted.swap(&other.defaulted);
        defaulted_records.swap(&other.defaulted_records);
        drafts.swap(&other.drafts);
        known_drafted.swap(&other.known_drafted);
        known_open.swap(&other.known_open);
        local_metas.swap(&other.local_metas);
        meta_names.swap(&other.meta_names);
        unjudged_types.swap(&other.unjudged_types);
        guessed_types.swap(&other.guessed_types);
        operator_dictionaries.swap(&other.operator_dictionaries);
        local_dictionaries.swap(&other.local_dictionaries);
        local_defaults.swap(&other.local_defaults);
        proof_holes.swap(&other.proof_holes);
        written_holes.swap(&other.written_holes);
        parameter_metas.swap(&other.parameter_metas);
        lossy.swap(&other.lossy);
        row_births.swap(&other.row_births);
        row_moves.swap(&other.row_moves);
        instance_steps.swap(&other.instance_steps);
    }

    /// Empties what a declaration leaves, before the next one
    /// (`Elaborator::clear_metas`, with the metavariables).
    pub(crate) fn reset(&self) {
        let Attempt {
            store,
            obligations,
            row_metas,
            row_rests,
            rows_given,
            row_constraints,
            queue,
            awaiting_helpers,
            kept_motives,
            defaulted,
            defaulted_records,
            drafts,
            known_drafted,
            known_open,
            local_metas,
            meta_names,
            unjudged_types,
            guessed_types,
            operator_dictionaries,
            local_dictionaries,
            local_defaults,
            proof_holes,
            written_holes,
            parameter_metas,
            bounded_binders,
            lossy,
            row_births,
            row_moves,
            instance_steps,
            // Each emptied by the code that uses it, as the field says.
            local_keys: _,
            lambda_warnings: _,
            branch_errors: _,
            fired_rules,
            rigid_divergence: _,
            lambda_rows: _,
            // Set only inside a call, by a guard.
            postponed: _,
            awaited_helpers: _,
            solving_arguments: _,
            calls_as_written: _,
            abstracting: _,
            held_if_step: _,
            reading_arguments: _,
            read_an_argument: _,
            argument_checks: _,
            nested_runs: _,
            call_memo: _,
            numbers_apart: _,
            pending: _,
            set_aside: _,
            waiting: _,
        } = self;
        store.clear_metas();
        proof_holes.borrow_mut().clear();
        written_holes.borrow_mut().clear();
        parameter_metas.borrow_mut().clear();
        bounded_binders.borrow_mut().clear();
        drafts.borrow_mut().clear();
        known_drafted.set(0);
        known_open.set(0);
        local_metas.borrow_mut().clear();
        meta_names.borrow_mut().clear();
        unjudged_types.borrow_mut().clear();
        guessed_types.borrow_mut().clear();
        operator_dictionaries.borrow_mut().clear();
        local_dictionaries.borrow_mut().clear();
        local_defaults.borrow_mut().clear();
        obligations.borrow_mut().clear();
        row_metas.borrow_mut().clear();
        row_rests.borrow_mut().clear();
        rows_given.borrow_mut().clear();
        row_constraints.borrow_mut().clear();
        queue.clear();
        awaiting_helpers.borrow_mut().clear();
        kept_motives.borrow_mut().clear();
        defaulted.borrow_mut().clear();
        defaulted_records.borrow_mut().clear();
        lossy.borrow_mut().clear();
        row_births.borrow_mut().clear();
        row_moves.borrow_mut().clear();
        instance_steps.borrow_mut().clear();
        fired_rules.borrow_mut().clear();
    }

    /// Empties everything, for `Elaborator::rewind`.
    pub(crate) fn rewind(&mut self) {
        let Attempt {
            fired_rules,
            store,
            obligations,
            row_metas,
            row_rests,
            rows_given,
            row_constraints,
            queue,
            awaiting_helpers,
            kept_motives,
            defaulted,
            defaulted_records,
            drafts,
            known_drafted,
            known_open,
            local_keys,
            lambda_warnings,
            branch_errors,
            local_metas,
            meta_names,
            unjudged_types,
            guessed_types,
            operator_dictionaries,
            local_dictionaries,
            local_defaults,
            proof_holes,
            written_holes,
            parameter_metas,
            bounded_binders,
            instance_steps,
            row_births,
            row_moves,
            // Left as they are: see the fields.
            lossy: _,
            rigid_divergence: _,
            lambda_rows: _,
            // Set only inside a call, by a guard.
            postponed: _,
            awaited_helpers: _,
            solving_arguments: _,
            calls_as_written: _,
            abstracting: _,
            held_if_step: _,
            reading_arguments: _,
            read_an_argument: _,
            argument_checks: _,
            nested_runs: _,
            call_memo: _,
            numbers_apart: _,
            pending: _,
            set_aside: _,
            waiting: _,
        } = self;
        // Bumps the epoch, so no kept unfolding is trusted.
        store.clear_metas();
        obligations.get_mut().clear();
        row_metas.get_mut().clear();
        row_rests.get_mut().clear();
        rows_given.get_mut().clear();
        row_constraints.get_mut().clear();
        row_births.get_mut().clear();
        row_moves.get_mut().clear();
        queue.clear();
        awaiting_helpers.get_mut().clear();
        kept_motives.get_mut().clear();
        defaulted.get_mut().clear();
        defaulted_records.get_mut().clear();
        drafts.get_mut().clear();
        known_drafted.set(0);
        known_open.set(0);
        local_keys.get_mut().clear();
        lambda_warnings.get_mut().clear();
        fired_rules.get_mut().clear();
        branch_errors.get_mut().clear();
        local_metas.get_mut().clear();
        meta_names.get_mut().clear();
        unjudged_types.get_mut().clear();
        guessed_types.get_mut().clear();
        operator_dictionaries.get_mut().clear();
        local_dictionaries.get_mut().clear();
        local_defaults.get_mut().clear();
        proof_holes.get_mut().clear();
        written_holes.get_mut().clear();
        parameter_metas.get_mut().clear();
        bounded_binders.get_mut().clear();
        instance_steps.get_mut().clear();
    }

    /// Notes that a computation with a variable divergence couldn't be
    /// compared or moved as it stands ([`Attempt::rigid_divergence`]).
    pub(crate) fn note_rigid_divergence(&self) {
        self.rigid_divergence.set(true);
    }

    /// Whether [`Attempt::note_rigid_divergence`] was called since the last
    /// call of this, which clears it.
    pub(crate) fn take_rigid_divergence(&self) -> bool {
        self.rigid_divergence.replace(false)
    }

    /// Forgets what was noted in [`Attempt::lossy`] of the solutions from
    /// place `len` of the trail on, as they are taken back.
    pub(crate) fn forget_lossy_since(&self, len: usize) {
        self.lossy.borrow_mut().retain(|(_, at)| *at < len);
    }
}
