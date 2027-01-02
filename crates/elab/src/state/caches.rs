//! [`Caches`]: memo tables, each derivable from the rest of the state, so
//! the elaborator is correct if any of them is emptied at any time
//! ([`Caches::clear`]; `Options::clear_caches_per_declaration` empties them
//! before every declaration, and the rewind test runs a sample that way).
//! An entry may be wrong only in being missing.
//!
//! None is encoded for the check cache or dumped. A rewind keeps each as
//! far as its entries stay true: the tables by definition are cut to the
//! definitions that remain, and the rest are emptied, the two dot-call
//! tables included. Their keys are syntax nodes' identities, and a
//! namespace checked again after the rewind may check the same nodes in a
//! world that has changed, so a mark would have to copy them (2 MB a mark
//! on the AoC project, 15,000 rows: most of what a language server's mark
//! cost, elaborator-state.md §9 F11); the namespaces checked again fill
//! them again, at no measured cost (SW-1179). They are also emptied before
//! each declaration, which bounds their size.
//! The content hashes are a cache too, but live in `core`, in the kernel's
//! `EvalCaches`.

use std::cell::RefCell;
use std::rc::Rc;

use stitchwort_core::DataId;
use stitchwort_core::DefId;
use stitchwort_core::collections::HashMap;
use stitchwort_core::globals::HashKey;
use stitchwort_syntax::Diagnostic;

use crate::{auto, congruence, dot, effects};

#[derive(Default)]
pub(crate) struct Caches {
    /// What each receiver's dot call was found to call, by the receiver
    /// expression and the field written after it: so a chain `x.f.g.h` finds
    /// each head once instead of inferring the receiver again at every
    /// level (`dot::prefix_form`). `None` where the receiver's type has no
    /// such member, with no unknown in the way.
    pub(crate) dot_heads: RefCell<HashMap<dot::CallKey, Option<(dot::TyHead, DefId)>>>,
    /// Dot calls whose prefix form failed, with the metavariable state it
    /// failed in: not tried again until that changes (`dot::infer_call`). Each
    /// with the form's error, if it was elaborated.
    pub(crate) dot_failed: RefCell<HashMap<(dot::CallKey, usize, usize), Option<Diagnostic>>>,
    /// The receiver that failed last while a dot call's head was looked for,
    /// until something is undone (`dot::FailedReceiver`).
    pub(crate) failed_receiver: RefCell<Option<Box<dot::FailedReceiver>>>,
    /// Each definition's congruence lemmas for `rewrite`
    /// (`congruence::candidates`), with how many definitions there were
    /// when they were looked up: a later declaration may add one; and the
    /// read recording that looked them up (`reads::recording`).
    pub(crate) cong_candidates: RefCell<HashMap<DefId, CongMemo>>,
    /// For each definition, by `DefId`, once worked out: the data type its
    /// result type is (after all its parameters), if it is one. The decision
    /// search (`auto::decision_procedures`) reads it instead of evaluating
    /// every definition's type each time. Only worked out for a final
    /// definition, whose type, and everything it refers to, never changes;
    /// definitions are only ever added, so an entry never goes stale.
    pub(crate) result_heads: RefCell<Vec<Option<Option<DataId>>>>,
    /// The outer form of what each final decision procedure decides
    /// (`decided_form::Form`), once worked out: fixed once the definition
    /// is, like `result_heads`.
    pub(crate) decided_forms: RefCell<HashMap<DefId, Rc<crate::decided_form::Form>>>,
    /// The candidates `auto::decision_procedures` tries after the current
    /// module's own definitions, in order, once worked out, with what the
    /// order was worked out from (`auto::DecisionOrder`).
    pub(crate) decision_order: RefCell<Option<auto::DecisionOrder>>,
    /// Whether a call of final definition `id` with `n` explicit arguments
    /// reaches a computation type (`effects::def_performs_after`), once
    /// worked out: asked for every call in every expression checked, and
    /// fixed once the definition is, like `result_heads`.
    pub(crate) performs: RefCell<HashMap<effects::PerformsKey, effects::After>>,
    /// Why `f.time` (`crate::time`) couldn't be made, for each final
    /// definition `f` it was tried for: the error where it is named. Keyed
    /// by `f` and whether it is `f.failTime`, its time at a failing row. One
    /// that only says the declaration had run out goes before the next
    /// ([`Caches::forget_ran_out`]).
    pub(crate) time_skips: RefCell<HashMap<(DefId, bool), TimeSkip>>,
    /// The dictionary methods each final definition's `f.time` takes the
    /// cost of, once found (`crate::time`, found again the same way).
    pub(crate) time_methods: RefCell<HashMap<(DefId, bool), Vec<crate::time::Method>>>,
    /// The definitions whose time functions a `M.cost` in the declaration
    /// being checked needs and that aren't made yet (`crate::time`): made
    /// between two checks of the declaration, which empties this.
    pub(crate) cost_wanted: RefCell<Vec<DefId>>,
    /// Last-use summaries and verdicts of array changes (`crate::consume`),
    /// worked out from final definitions' bodies on demand.
    pub(crate) consume: RefCell<crate::consume::Table>,
    /// Whether a printed `auto` argument is the instance search's own
    /// choice (`NameScope::is_default_dictionary`), keyed by the closed terms
    /// asked about, with the world it was worked out in: the number of
    /// definitions and of registered instances, and where the current
    /// module's own begin. A different world (a later instance, another
    /// unit) empties it, as does `clear` and a rewind. A failed search is
    /// not kept.
    pub(crate) default_dictionaries: RefCell<DefaultDictionaries>,
    /// What the read recorder answers for a final declaration beyond its
    /// hashes (`cache::shadow`'s `unhashed`: names and marks), asked of
    /// every declaration on every read list each time one is checked.
    /// Fixed once the declaration is final, like `result_heads`.
    pub(crate) unhashed: RefCell<HashMap<HashKey, [u8; 32]>>,
    /// What each final opaque definition brings to one that lists it in an
    /// `unfolding` clause (`Elaborator::brought_by`), once worked out. Fixed
    /// once the definition is, like `result_heads`.
    pub(crate) brought: RefCell<HashMap<DefId, Rc<[DefId]>>>,
}

/// Why a time function couldn't be made ([`Caches::time_skips`]).
pub(crate) struct TimeSkip {
    pub(crate) why: String,
    /// The declaration being checked had run out (of steps or stack, or it
    /// was cancelled): true of that declaration, and not of the definition.
    pub(crate) ran_out: bool,
}

/// What a rewind mark keeps of [`Caches`]: nothing (see the module's
/// comment).
pub(crate) struct Mark;

impl Caches {
    /// Empties every cache. The elaborator gives the same results.
    pub(crate) fn clear(&mut self) {
        self.forget_dot_calls();
        let Caches {
            dot_heads: _,
            dot_failed: _,
            failed_receiver: _,
            cong_candidates,
            result_heads,
            decided_forms,
            decision_order,
            performs,
            time_skips,
            time_methods,
            cost_wanted,
            consume,
            default_dictionaries,
            unhashed,
            brought,
        } = self;
        brought.get_mut().clear();
        *default_dictionaries.get_mut() = Default::default();
        cost_wanted.get_mut().clear();
        *consume.get_mut() = Default::default();
        cong_candidates.get_mut().clear();
        result_heads.get_mut().clear();
        decided_forms.get_mut().clear();
        unhashed.get_mut().clear();
        *decision_order.get_mut() = None;
        performs.get_mut().clear();
        time_skips.get_mut().clear();
        time_methods.get_mut().clear();
    }

    /// Empties the dot-call tables. Done before each declaration
    /// ([`crate::Elaborator::glued`]), to keep them small, and so that
    /// syntax checked again later starts afresh. Their keys are syntax
    /// nodes' identities, which a node made later never shares, so they
    /// need no emptying for one declaration's entries to be kept from the
    /// next one's calls (SW-1800).
    pub(crate) fn forget_dot_calls(&mut self) {
        self.dot_heads.get_mut().clear();
        self.dot_failed.get_mut().clear();
        *self.failed_receiver.get_mut() = None;
    }

    /// Forgets what was only found because the declaration before had run
    /// out: the next has limits of its own (SW-8542). Kept until then, so
    /// that a body checked again for the time functions it lacks stops
    /// asking.
    pub(crate) fn forget_ran_out(&mut self) {
        self.time_skips.get_mut().retain(|_, skip| !skip.ran_out);
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark
    }

    /// Puts the caches back to a mark taken when there were `defs`
    /// definitions in the world that remains: what may no longer be true
    /// goes.
    pub(crate) fn rewind(&mut self, _: &Mark, defs: usize) {
        self.cost_wanted.get_mut().clear();
        // Also for the definitions that remain: a check that stopped part
        // way (cancelled) gives its stopping as the reason, and the next
        // check would report it (SW-8529).
        self.time_skips.get_mut().clear();
        self.forget_from(defs);
    }

    /// Forgets what was worked out about the definitions numbered `defs` and
    /// up, which are gone and whose numbers will be reused.
    pub(crate) fn forget_from(&mut self, defs: usize) {
        // What is checked next may be the same syntax in a changed world.
        self.forget_dot_calls();
        let Caches {
            dot_heads: _,
            dot_failed: _,
            failed_receiver: _,
            cong_candidates,
            result_heads,
            decided_forms,
            decision_order,
            performs,
            time_skips,
            time_methods,
            cost_wanted,
            consume,
            default_dictionaries,
            unhashed,
            brought,
        } = self;
        // One that remains brings only what was final before it.
        brought.get_mut().retain(|id, _| id.0 < defs);
        *default_dictionaries.get_mut() = Default::default();
        cost_wanted.get_mut().retain(|id| id.0 < defs);
        *consume.get_mut() = Default::default();
        cong_candidates.get_mut().clear();
        result_heads.get_mut().truncate(defs);
        decided_forms.get_mut().retain(|id, _| id.0 < defs);
        // Data types' numbers aren't known here: theirs go.
        (unhashed.get_mut()).retain(|key, _| matches!(key, HashKey::Def(id) if id.0 < defs));
        time_skips.get_mut().retain(|(id, _), _| id.0 < defs);
        time_methods.get_mut().clear();
        // It may list definitions declared since the mark, whose numbers the
        // next declarations reuse.
        *decision_order.get_mut() = None;
        performs.get_mut().retain(|(id, ..), _| id.0 < defs);
    }
}

/// A [`Caches::cong_candidates`] entry: how many definitions there were,
/// the read recording, and the lemmas.
pub(crate) type CongMemo = (usize, Option<u64>, congruence::Candidates);

/// [`Caches::default_dictionaries`]: the world the answers are for, and them.
#[derive(Default)]
pub(crate) struct DefaultDictionaries {
    pub(crate) world: (usize, usize, usize),
    /// Each answer, with the read recording that worked it out
    /// (`reads::recording`).
    pub(crate) answers: HashMap<String, (bool, Option<u64>)>,
}
