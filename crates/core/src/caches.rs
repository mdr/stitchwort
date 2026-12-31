//! What the evaluator derives from the environment and can work out again:
//! nothing here is a fact, so a rewind only cuts it by id
//! (docs/proposals/globals-split.md §2).

use std::cell::RefCell;
use std::rc::Rc;

use crate::assumption::Decl;
use crate::collections::HashMap;
use crate::erase::{DefErasure, ProofPositions};
use crate::globals::HashKey;
use crate::hash::ContentHash;
use crate::term::DefId;

#[derive(Default)]
pub struct EvalCaches {
    /// Content hashes computed so far. Declarations never change once
    /// checked, but for one that is failed after it was admitted
    /// (`check::fail_admitted`), which forgets those that may depend on it.
    pub hashes: RefCell<HashMap<HashKey, ContentHash>>,
    /// Theorems' interface hashes (`hash::interface_hash`), computed so far.
    pub(crate) interfaces: RefCell<HashMap<DefId, ContentHash>>,
    /// What each definition erases, worked out on first use from its type,
    /// which never changes once it's final (`erase.rs`).
    pub(crate) erasure_defs: RefCell<Vec<Option<Rc<DefErasure>>>>,
    /// Content hashes without proofs (`hash::proofless_hash`), computed so
    /// far.
    pub(crate) proofless: RefCell<HashMap<HashKey, ContentHash>>,
    /// Which parts of each definition are proofs (`erase::proof_positions`).
    pub(crate) proof_positions: RefCell<Vec<Option<Rc<ProofPositions>>>>,
    /// For final declarations: an open goal's assumption each relies on, or
    /// `None` if it relies on none (`assumption::relies_on`). A final
    /// declaration's terms never change, nor do those of what it mentions,
    /// which are final too.
    pub(crate) reliance: RefCell<HashMap<Decl, Option<DefId>>>,
}

impl EvalCaches {
    /// Forgets the hashes of the definitions from `first` on, and those of
    /// every data type, whose ids don't say which definitions are older. The
    /// full hash of a `stated` theorem stays: it was recorded where the
    /// theorem was proved, and can't be computed here.
    pub(crate) fn forget_hashes_from(&self, first: DefId, stated: impl Fn(DefId) -> bool) {
        let older = |k: &HashKey| matches!(k, HashKey::Def(id) if id.0 < first.0);
        let recorded = |k: &HashKey| matches!(k, HashKey::Def(id) if stated(*id));
        self.hashes
            .borrow_mut()
            .retain(|k, _| older(k) || recorded(k));
        self.proofless.borrow_mut().retain(|k, _| older(k));
        self.interfaces.borrow_mut().retain(|id, _| id.0 < first.0);
    }

    /// Forgets which parts of definition `id` are proofs, and which are erased:
    /// one that isn't final has no answer, whether or not it was asked before.
    pub(crate) fn forget_parts(&self, id: DefId) {
        if let Some(known) = self.proof_positions.borrow_mut().get_mut(id.0) {
            *known = None;
        }
        if let Some(known) = self.erasure_defs.borrow_mut().get_mut(id.0) {
            *known = None;
        }
    }

    /// Forgets what was derived for the definitions from `defs` on and the
    /// data types from `datas` on, when they are removed again.
    pub fn forget_from(&self, defs: usize, datas: usize) {
        self.hashes.borrow_mut().retain(|k, _| match k {
            HashKey::Def(id) => id.0 < defs,
            HashKey::Data(d) => d.0 < datas,
        });
        self.proofless.borrow_mut().retain(|k, _| match k {
            HashKey::Def(id) => id.0 < defs,
            HashKey::Data(d) => d.0 < datas,
        });
        self.interfaces.borrow_mut().retain(|id, _| id.0 < defs);
        self.erasure_defs.borrow_mut().truncate(defs);
        self.proof_positions.borrow_mut().truncate(defs);
        let kept = |d: &Decl| match d {
            Decl::Def(id) => id.0 < defs,
            Decl::Data(d) => d.0 < datas,
        };
        self.reliance
            .borrow_mut()
            .retain(|d, a| kept(d) && a.is_none_or(|a| a.0 < defs));
    }
}
