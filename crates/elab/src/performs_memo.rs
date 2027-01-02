//! What the effects pre-pass ([`crate::effects::may_perform_at`]) found for
//! each expression it walked in a declaration, so that asking again about a
//! part of an expression already walked is a lookup: checking `f (f (… 0))`
//! asks about every argument at every level, which made the pre-pass's work
//! the square of the depth (docs/proposals/effects-prepass-cost.md,
//! option B).
//!
//! An answer depends on the expression, the context ([`Ctx::identity`]),
//! the abilities declared so far, whether a description's recursion is in
//! scope, `bare_rows_pure`, `unjudged_pure`, `unjudged_counted`, and what the
//! metavariables are solved to; for a list, tuple or record literal, also on
//! the type expected, so a literal asked about against a type is neither
//! looked up nor recorded. The first seven are the key. (Which check of the declaration
//! it is, [`crate::further`], counts too, and changes only while no scope is
//! open.) The solutions are covered by a stamp: an answer is
//! reused only while nothing has been taken back (the store's
//! `meta_epoch`: the memo is emptied when it moves) and every solution made
//! since the answer's walk began is of a metavariable made since, which the
//! walk can't have read. Nothing else the walk reads changes within a
//! declaration: the names, the definitions' types, the dot-call tables.
//!
//! Expressions are named by their address, which another expression can
//! take once one is freed: the elaborator builds syntax, walks it and drops
//! it within a declaration. So an answer is recorded only for an expression
//! known to stay allocated as long as the entry: the expression of the
//! innermost open [`Scope`] (`check`, `infer` and computation mode open one
//! around the expression they're given, which they borrow throughout), the
//! parts a walk reaches from it, and the parts a later walk reaches from
//! one of those (`Memo::alive`). What a scope recorded is dropped when it
//! closes, while what it was reached from is still borrowed. Looking
//! up needs no such care: while an entry's expression is allocated, no
//! other expression can be at its address.
//!
//! An answer is also reused across the bindings of a block's `let`s
//! (docs/proposals/effects-memo-across-lets.md): checking `let x := v; r`
//! asks about the rest `r` once `x` is bound, which the walk of the whole
//! block already went through without `x`, and that again at every `let`
//! made a long block's pre-pass quadratic. The answer for `e` in a context
//! `Γ` holds in `Γ, x : T` when the binding is *inert* for the walk that
//! found it: every read of `x` from `e` on was a call head's
//! ([`head`]) that found nothing, and `T`, forced, is a type that can't
//! become a function or a computation type
//! ([`crate::effects::inert_binding_type`]). Then `x` as a head is a
//! variable whose type reaches no computation type and has no parameters,
//! which decides every question as the nothing found did. A read of a name
//! bound inside `e` whose type was worked out through `x` is a read of `x`
//! too ([`crate::bound_names`], "What a type was read through"). A binding whose
//! type is still an unsolved metavariable (`let n := 3`, until the numeral
//! defaults) is let through the same way on a condition, kept in `pending`:
//! each reuse checks that every such type is still unsolved or has been
//! solved to an inert one, else it walks again. So a walk logs
//! the reads of names that could matter (found, or not a head's) by
//! position, and each context bound by a single named binding
//! ([`Ctx::extends`]) keeps, from the one before it, the context whose
//! answers it can use and the last position any binding since was read at
//! there ([`Chain`]): O(1) per `let`. A walk that found an answer here
//! didn't read what that answer's walk read, so its answers are reused
//! across a binding only where the hit came before them. The entries a
//! walk records past a `let`, which only this reuse looks up, are kept
//! only for the latest such walk of a block, so a block whose bindings are
//! never inert holds no square of them.
//!
//! With `STITCHWORT_SHADOW_MEMO=1`, every answer found here is worked out
//! again without the memo, and a difference panics.

use stitchwort_core::Value;
use stitchwort_core::collections::{HashMap, HashSet};

use stitchwort_syntax::ast::Expr;

use crate::Elaborator;
use crate::check::Ctx;
use crate::pass_rules;

/// The expression's address, the context's identity, and the number of
/// abilities declared with `unjudged_counted`, whether a description's
/// recursion is in scope, `bare_rows_pure` and `unjudged_pure` in its low four
/// bits. (The memo holds an entry per expression walked, so the key and entry
/// are kept small.)
type Key = (usize, u64, u32);

/// The answers of one declaration (see the module doc).
#[derive(Default)]
pub(crate) struct Memo {
    entries: HashMap<Key, Entry>,
    /// The addresses of the expressions that stay allocated until the
    /// innermost scope that recorded them closes: those the walks reached
    /// from a scope's own expression, through their parts.
    alive: HashSet<usize>,
    /// The keys recorded, oldest first, so that a closing scope drops its
    /// own, entries and addresses: those from its length at the scope's
    /// opening on.
    log: Vec<Key>,
    /// The open scopes, innermost last: the address of each one's
    /// expression, the log's length and `walks`' when it opened.
    scopes: Vec<(usize, usize, usize)>,
    /// The next read's position, from 1; an entry's `at` is taken from it
    /// too, so a read during the entry's part of its walk is at or after it.
    clock: u64,
    /// How many walks are in progress (each nested in the one before).
    depth: u32,
    /// Set while [`head`] resolves a name as a call's head.
    head: bool,
    /// The reads of the outermost walk in progress.
    current: Option<Reads>,
    /// The outermost walks finished in the open scopes that recorded
    /// anything, ids ascending.
    walks: Vec<Reads>,
    /// The id the next outermost walk takes.
    next_walk: u32,
    /// For each context asked about that extends one other by a binding
    /// ([`Ctx::extends`]): the answers it can use.
    chains: HashMap<u64, Chains>,
    /// For each context, the walk that recorded entries past a `let` in it.
    bases: HashMap<u64, u32>,
    /// The store's `meta_epoch` that the entries and `minima` belong to.
    epoch: u64,
    /// How much of the store's solution trail `minima` has taken in.
    seen: usize,
    /// For the trail since the epoch began, the solutions whose
    /// metavariable's number is smaller than that of every solution after
    /// it: their positions and numbers, both ascending. The smallest number
    /// solved since position `t` is that of the first at or after `t`.
    minima: Vec<(usize, usize)>,
    /// Set while the shadow mode works an answer out again: nothing is
    /// looked up or recorded.
    bypass: bool,
    /// The types of the bindings a chain was continued across while they
    /// were still an unsolved metavariable (`let n := 3`): reusing an answer
    /// across such a binding needs each of them still unsolved or inert
    /// ([`crate::effects::pending_binding_holds`]).
    pending: Vec<Value>,
}

#[derive(Clone, Copy)]
struct Entry {
    performs: bool,
    /// How many metavariables there were, and how long the trail was, when
    /// the walk that found it began.
    metas: u32,
    trail: u32,
    /// The outermost walk it was found in ([`NO_WALK`] if none is kept),
    /// and the position its own walk began at: the reads from there to the
    /// end of that walk include all of its own.
    walk: u32,
    at: u64,
    /// Which of the rules that differ between attempts at a body it went by.
    rules: pass_rules::Read,
}

const NO_WALK: u32 = u32::MAX;

/// What an outermost walk read (see the module doc).
struct Reads {
    id: u32,
    /// For each name read in a way that could matter, by its hash (two
    /// names with one hash only make more reads count), the last position.
    sensitive: HashMap<u64, u64>,
    /// The last position at which a walk inside found an answer in the
    /// memo, whose own reads aren't in `sensitive`; 0 for none.
    last_hit: u64,
    /// The keys recorded past a `let`, kept here instead of the scope's log.
    spine: Vec<Key>,
    /// Whether anything was recorded with this walk's id.
    used: bool,
    /// How many scopes were open when it began: the innermost then is the
    /// one that drops it.
    scopes: usize,
}

impl Reads {
    fn new(id: u32, scopes: usize) -> Reads {
        Reads {
            id,
            sensitive: HashMap::default(),
            last_hit: 0,
            spine: Vec::new(),
            used: false,
            scopes,
        }
    }
}

/// For a context `Γ'` extending `base` by bindings each inert so far for
/// `walk`: an entry of `walk`'s for `base` holds in `Γ'` if its `at` is
/// after `after`, the last position any of them was read at in `walk` (or
/// a hit was).
#[derive(Clone, Copy)]
struct Chain {
    base: u64,
    walk: u32,
    after: u64,
}

/// The chains a context's answers can come from, at most two
/// ([`Memo::chains_from`]).
type Chains = [Option<Chain>; 2];

impl Memo {
    /// Whether nothing is recorded and no scope is open: so between
    /// declarations.
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty() && self.scopes.is_empty()
    }

    /// Takes in the solutions made since last asked, first emptying the
    /// memo if any were taken back.
    fn catch_up(&mut self, cx: &Ctx) {
        let store = cx.metas();
        let trail = store.meta_trail.borrow();
        if store.meta_epoch.get() != self.epoch {
            self.epoch = store.meta_epoch.get();
            self.entries.clear();
            self.pending.clear();
            self.minima.clear();
            self.seen = trail.len();
        }
        for (position, &(meta, _)) in trail.iter().enumerate().skip(self.seen) {
            while self.minima.last().is_some_and(|&(_, m)| m >= meta) {
                self.minima.pop();
            }
            self.minima.push((position, meta));
        }
        self.seen = trail.len();
    }

    /// The position of the next read: an entry recorded now has it as `at`.
    fn next(&self) -> u64 {
        self.clock + 1
    }

    /// Notes a read of the name with hash `name` that could matter.
    fn sensitive(&mut self, name: u64) {
        if let Some(reads) = &mut self.current {
            self.clock += 1;
            reads.sensitive.insert(name, self.clock);
        }
    }

    /// Notes an answer found in the memo by a walk in progress.
    fn hit(&mut self) {
        if let Some(reads) = &mut self.current {
            self.clock += 1;
            reads.last_hit = self.clock;
        }
        crate::bound_names::note_hit();
    }

    fn finished(&self, walk: u32) -> Option<&Reads> {
        let i = self.walks.binary_search_by_key(&walk, |r| r.id).ok()?;
        Some(&self.walks[i])
    }

    /// What a context extending `prev` can continue from: the walk recorded
    /// in `prev`, if any, and the oldest of `prev`'s own chains. The walk
    /// in `prev` may be of the rest of the block, when `prev`'s chains
    /// missed (a binding read in a way that matters), or of something else
    /// (a `let`'s value with a block of its own), when the oldest is the
    /// block's own.
    fn chains_from(&self, prev: u64) -> Chains {
        let older = self.chains.get(&prev).copied().unwrap_or_default();
        let fresh = self.bases.get(&prev).and_then(|&walk| {
            Some(Chain {
                base: prev,
                walk,
                after: self.finished(walk)?.last_hit,
            })
        });
        match fresh {
            None => older,
            Some(fresh) => [
                Some(fresh),
                older
                    .into_iter()
                    .flatten()
                    .filter(|c| c.walk != fresh.walk)
                    .min_by_key(|c| c.walk),
            ],
        }
    }

    /// The chains of the context `identity`, which extends `prev` by a
    /// binding of the name with hash `name`, inert by its type if `inert`
    /// (or, if `pending` is its type, a metavariable not yet solved: the
    /// chain continues, and a reuse checks it still holds),
    /// worked out from `prev`'s and kept.
    fn chain(
        &mut self,
        identity: u64,
        prev: u64,
        name: u64,
        inert: bool,
        pending: Option<Value>,
    ) -> Chains {
        let usable = inert || pending.is_some();
        let chains = self.chains_from(prev).map(|from| {
            let from = from.filter(|_| usable)?;
            let reads = self.finished(from.walk)?;
            Some(Chain {
                after: from
                    .after
                    .max(reads.sensitive.get(&name).copied().unwrap_or(0)),
                ..from
            })
        });
        if let Some(ty) = pending
            && !inert
            && chains.iter().any(Option::is_some)
        {
            self.pending.push(ty);
        }
        self.chains.insert(identity, chains);
        chains
    }

    /// Takes out the entries `walk` recorded past a `let`.
    fn drop_spine(&mut self, walk: u32) {
        let Ok(i) = self.walks.binary_search_by_key(&walk, |r| r.id) else {
            return;
        };
        let spine = std::mem::take(&mut self.walks[i].spine);
        for key in spine {
            if self.entries.get(&key).is_some_and(|e| e.walk == walk) {
                self.entries.remove(&key);
            }
        }
    }

    /// Whether `entry` still holds: no solution since its walk began is of
    /// a metavariable that existed then.
    fn holds(&self, entry: &Entry) -> bool {
        let first = self
            .minima
            .partition_point(|&(at, _)| at < entry.trail as usize);
        self.minima
            .get(first)
            .is_none_or(|&(_, m)| m >= entry.metas as usize)
    }
}

/// A walk's use of the memo: the keys of the expressions it went through
/// in its loop (each has the walk's answer), with the position each was
/// reached at and whether past a `let`, whether it may record them, and
/// its stamp.
pub(crate) struct Walk {
    pub(crate) live: bool,
    /// Whether the loop has gone past a `let`: the parts reached from here
    /// on are asked about again a binding later, and found through
    /// [`Chain`]s, not by their own key.
    pub(crate) past_let: bool,
    keys: Vec<(Key, u64, bool)>,
    epoch: u64,
    metas: usize,
    trail: usize,
    rules: pass_rules::Mark,
}

fn key(cx: &Ctx, expr: &Expr) -> Key {
    // A declaration can't have 2^28 abilities: each is a table entry.
    let abilities = u32::try_from(cx.e.tables.abilities.count()).unwrap_or(u32::MAX >> 4);
    (
        std::ptr::from_ref(expr) as usize,
        cx.identity(),
        abilities << 4
            | u32::from(cx.e.decl.further.unjudged_counted.get()) << 3
            | u32::from(cx.e.decl.recursion.is_some()) << 2
            | u32::from(cx.e.decl.bare_rows_pure.get()) << 1
            | u32::from(cx.e.decl.unjudged_pure.get()),
    )
}

/// Whether the answer for `expr` may depend on `expected` (see
/// `effects::performs_by_expected`, which `literal` is), so that it isn't
/// one of the memo's.
fn depends_on_expected(expr: &Expr, expected: bool, literal: bool) -> bool {
    expected && (literal || matches!(expr, Expr::Interpolated(..)))
}

impl Walk {
    /// The start of a walk of `expr`; `live` if `expr` is a part of an
    /// expression whose answers may be recorded.
    pub(crate) fn start(cx: &Ctx, expr: &Expr, live: bool) -> Walk {
        let mut memo = cx.e.decl.performs_memo.borrow_mut();
        let address = std::ptr::from_ref(expr) as usize;
        let live = !memo.bypass
            && (live
                || memo.scopes.last().is_some_and(|s| s.0 == address)
                || memo.alive.contains(&address));
        memo.depth += 1;
        if memo.depth == 1 && memo.next_walk != NO_WALK {
            let id = memo.next_walk;
            memo.next_walk += 1;
            memo.current = Some(Reads::new(id, memo.scopes.len()));
        }
        // So that `minima` covers the trail from the walk's start on.
        memo.catch_up(cx);
        let store = cx.metas();
        Walk {
            live,
            past_let: false,
            keys: Vec::new(),
            epoch: store.meta_epoch.get(),
            metas: store.metas.borrow().len(),
            trail: store.meta_trail.borrow().len(),
            rules: pass_rules::mark(),
        }
    }

    /// The remembered answer for `expr`, reached by the walk's loop (asked
    /// against `expected` if `expected`); `literal` is whether it's a
    /// literal whose answer depends on the type expected. With no answer,
    /// `expr` is noted to be given the walk's.
    pub(crate) fn known(
        &mut self,
        cx: &Ctx,
        expr: &Expr,
        expected: bool,
        literal: bool,
    ) -> Option<bool> {
        if depends_on_expected(expr, expected, literal) {
            return None;
        }
        let mut memo = cx.e.decl.performs_memo.borrow_mut();
        if memo.bypass {
            return None;
        }
        let key = key(cx, expr);
        memo.catch_up(cx);
        if let Some(entry) = memo.entries.get(&key).copied() {
            if memo.holds(&entry) {
                memo.hit();
                pass_rules::note_all(entry.rules);
                return Some(entry.performs);
            }
            memo.entries.remove(&key);
        }
        let chains = match cx.extends() {
            None => Chains::default(),
            Some(prev) => match memo.chains.get(&key.1) {
                Some(chains) => *chains,
                None if memo.chains_from(prev).iter().all(Option::is_none) => Chains::default(),
                None => {
                    drop(memo);
                    let (name, inert, pending) = match (cx.scope.last(), cx.types.last()) {
                        (Some((name, _)), Some(ty)) => {
                            let inert = crate::effects::inert_binding_type(cx, ty);
                            (
                                crate::check::name_hash(name),
                                inert,
                                (!inert && crate::effects::unsolved_binding_type(cx, ty))
                                    .then(|| ty.clone()),
                            )
                        }
                        _ => {
                            debug_assert!(
                                false,
                                "extends() is Some only while a scope and a type are present"
                            );
                            (0, false, None)
                        }
                    };
                    memo = cx.e.decl.performs_memo.borrow_mut();
                    memo.chain(key.1, prev, name, inert, pending)
                }
            },
        };
        for chain in chains.into_iter().flatten() {
            if let Some(entry) = memo.entries.get(&(key.0, chain.base, key.2)).copied()
                && entry.walk == chain.walk
                && entry.at > chain.after
                && memo.holds(&entry)
            {
                let pending = memo.pending.clone();
                drop(memo);
                let holds = pending
                    .iter()
                    .all(|ty| crate::effects::pending_binding_holds(cx, ty));
                memo = cx.e.decl.performs_memo.borrow_mut();
                if !holds {
                    continue;
                }
                memo.hit();
                pass_rules::note_all(entry.rules);
                return Some(entry.performs);
            }
        }
        if self.live {
            let at = memo.next();
            self.keys.push((key, at, self.past_let));
        }
        None
    }

    /// Ends the walk: records `performs`, its answer if it found one, for
    /// the expressions it went through, if it may.
    pub(crate) fn finish(self, cx: &Ctx, performs: Option<bool>) {
        if let Some(performs) = performs {
            self.record(cx, performs);
        }
        let mut memo = cx.e.decl.performs_memo.borrow_mut();
        memo.depth -= 1;
        if memo.depth > 0 {
            return;
        }
        let Some(reads) = memo.current.take() else {
            return;
        };
        if !reads.used {
            return;
        }
        let id = reads.id;
        let spine = !reads.spine.is_empty();
        memo.walks.push(reads);
        if spine {
            // The contexts after this one continue from this walk and the
            // oldest of this context's chains (`chains_from`): the entries
            // past a `let` of the other walks they might have used are
            // dropped, so a block whose bindings keep breaking the chain
            // doesn't keep a square of them. Dropping one only ever makes
            // a later question walk again.
            let identity = cx.identity();
            let own = memo.chains.get(&identity).copied().unwrap_or_default();
            let oldest = own.iter().flatten().map(|c| c.walk).min();
            let mut superseded: Vec<u32> = own.iter().flatten().map(|c| c.walk).collect();
            if let Some(prev) = cx.extends() {
                superseded.extend(memo.chains_from(prev).iter().flatten().map(|c| c.walk));
            }
            for walk in superseded {
                if walk != id && Some(walk) != oldest {
                    memo.drop_spine(walk);
                }
            }
            memo.bases.insert(identity, id);
        }
    }

    fn record(self, cx: &Ctx, performs: bool) {
        if self.keys.is_empty() {
            return;
        }
        let mut memo = cx.e.decl.performs_memo.borrow_mut();
        for (key, _, past_let) in &self.keys {
            if !past_let {
                memo.alive.insert(key.0);
                memo.log.push(*key);
            }
        }
        // Solutions taken back during the walk: the answer may have read
        // them.
        if cx.metas().meta_epoch.get() != self.epoch {
            return;
        }
        memo.catch_up(cx);
        // Counts too large to hold are not recorded.
        let (Ok(metas), Ok(trail)) = (u32::try_from(self.metas), u32::try_from(self.trail)) else {
            return;
        };
        let walk = memo.current.as_ref().map_or(NO_WALK, |r| r.id);
        let entry = Entry {
            performs,
            metas,
            trail,
            walk,
            at: 0,
            rules: pass_rules::since(self.rules),
        };
        // Or a solution of an older metavariable made during the walk, which
        // may have read it unsolved first.
        if !memo.holds(&entry) {
            return;
        }
        let memo = &mut *memo;
        for (key, at, past_let) in self.keys {
            // An entry past a `let` lives as long as its walk's reads,
            // which a closing scope drops with it.
            // So only one recorded while the scope the walk began in is the
            // innermost: one opened inside it since would have dropped it
            // on closing.
            if past_let {
                match &mut memo.current {
                    Some(reads) if reads.scopes == memo.scopes.len() => reads.spine.push(key),
                    _ => continue,
                }
            }
            if let Some(reads) = &mut memo.current {
                reads.used = true;
            }
            memo.entries.insert(key, Entry { at, ..entry });
        }
        #[cfg(feature = "test-bypass")]
        crate::work_counts::memo_entries(memo.entries.len());
    }
}

/// Whether the shadow mode is on (`STITCHWORT_SHADOW_MEMO=1`).
pub(crate) fn shadow() -> bool {
    static SHADOW: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *SHADOW.get_or_init(|| std::env::var_os("STITCHWORT_SHADOW_MEMO").is_some_and(|v| v == "1"))
}

/// `f`, with the memo neither consulted nor written: the shadow mode's
/// answer worked out afresh.
pub(crate) fn without<T>(cx: &Ctx, f: impl FnOnce() -> T) -> T {
    let before = std::mem::replace(&mut cx.e.decl.performs_memo.borrow_mut().bypass, true);
    let result = f();
    cx.e.decl.performs_memo.borrow_mut().bypass = before;
    result
}

/// An open scope of the memo (see the module doc): answers recorded while
/// it's the innermost are dropped when it closes.
pub(crate) struct Scope<'e> {
    e: &'e Elaborator,
    depth: usize,
}

/// Opens a scope around `expr`, which the caller borrows for as long as the
/// scope is open.
pub(crate) fn scope<'e>(e: &'e Elaborator, expr: &Expr) -> Scope<'e> {
    let mut memo = e.decl.performs_memo.borrow_mut();
    let depth = memo.scopes.len();
    let logged = memo.log.len();
    let walks = memo.walks.len();
    memo.scopes
        .push((std::ptr::from_ref(expr) as usize, logged, walks));
    Scope { e, depth }
}

impl Drop for Scope<'_> {
    fn drop(&mut self) {
        let mut memo = self.e.decl.performs_memo.borrow_mut();
        let Some(&(_, logged, walked)) = memo.scopes.get(self.depth) else {
            return;
        };
        memo.scopes.truncate(self.depth);
        let Memo {
            entries,
            alive,
            log,
            walks,
            ..
        } = &mut *memo;
        for key in log.drain(logged.min(log.len())..) {
            entries.remove(&key);
            alive.remove(&key.0);
        }
        for reads in walks.drain(walked.min(walks.len())..) {
            for key in reads.spine {
                if entries.get(&key).is_some_and(|e| e.walk == reads.id) {
                    entries.remove(&key);
                }
            }
        }
        if memo.scopes.is_empty() {
            memo.chains.clear();
            memo.bases.clear();
        }
    }
}

/// Notes a read of `name` from the context, which found something if
/// `found` (see the module doc): one that may matter unless it's a call
/// head's ([`head`]) that found nothing.
///
/// Takes a `borrow_mut` of the memo, so callers must not hold a borrow of
/// it across this call (nor across anything that may read a name or the
/// context, such as `inert_binding_type`).
pub(crate) fn read(cx: &Ctx, name: &str, found: bool) {
    let mut memo = cx.e.decl.performs_memo.borrow_mut();
    if memo.current.is_some() && (found || !memo.head) {
        memo.sensitive(crate::check::name_hash(name));
    }
}

/// Notes a read of the name with hash `name`, bound inside the expression
/// walked ([`crate::bound_names::note_read`]).
pub(crate) fn read_bound(cx: &Ctx, name: u64) {
    cx.e.decl.performs_memo.borrow_mut().sensitive(name);
}

/// Notes that `name`, as a call's head, is a global.
pub(crate) fn global(cx: &Ctx, name: &str) {
    read(cx, name, true);
}

/// Notes a read of every name in the context: no answer of the walk in
/// progress from here on is reused across a binding.
pub(crate) fn read_all(cx: &Ctx) {
    cx.e.decl.performs_memo.borrow_mut().hit();
}

/// `f`, which resolves a name as a call's head: what each of its reads
/// that finds nothing tells the effects pre-pass is what a variable of an
/// inert type would (see the module doc).
pub(crate) fn head<T>(cx: &Ctx, f: impl FnOnce() -> T) -> T {
    let before = std::mem::replace(&mut cx.e.decl.performs_memo.borrow_mut().head, true);
    let result = f();
    cx.e.decl.performs_memo.borrow_mut().head = before;
    result
}
