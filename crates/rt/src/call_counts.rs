//! Counts of native code's calls into the runtime, for profiling
//! (docs/reviews/SW-2296-native-profiles.md): how often each helper
//! (`sw_cell_new`, `sw_prim` and the rest) is called, and `sw_prim`'s and
//! `sw_prim_owned`'s calls split by operation. A sampling profiler shows
//! where the time goes, but not how many calls it is spread over, nor which
//! operation a generic helper ran. Beyond the helpers, the report splits
//! `sw_apply_prepare` by the kind of function value applied, counts the
//! apply-cache misses `sw_apply_cached` serves (per call site and by
//! whether the cache was cold), and counts the effect runtime's pushes,
//! pops and routes, the routes by handler clause and operation
//! (docs/proposals/parse-runtime.md, stage 0) and the objects the effect
//! runtime builds, by allocation site ([`Made`]). Apply-cache hits are not
//! counted: they are decided inline in compiled code, which has no hook. The
//! cell cache's hits are, only in code compiled with `Options::count_bodies`,
//! which then calls `sw_count_cell_hit` in each hit.
//!
//! Native code compiled with `Options::count_bodies` also counts the
//! entries of each of its bodies, by the body's symbol name
//! (`Definition#code`, `maker/lambdaL#code`), through `hit_body`; the
//! report lists the most called.
//!
//! With the cargo feature `call-counts`, every counted helper adds one to a
//! relaxed atomic, and a native run prints the counts to standard error at
//! its end when the environment variable `STITCHWORT_CALL_COUNTS` is set.
//! Without the feature, every hook is an empty `#[inline(always)]`
//! function. The feature is for a runtime library built apart, which a
//! profiling build links in place of the usual one (`STITCHWORT_RUNTIME`;
//! `dev/profile-native` does both), so no shipped or test build has it.

use crate::ir::PrimOp;

/// The helpers counted. `Prim` and `PrimOwned` are counted by [`hit_op`].
#[derive(Clone, Copy)]
#[cfg_attr(not(feature = "call-counts"), allow(dead_code))]
pub(crate) enum Helper {
    CellNew,
    CtorReuse,
    DropWords,
    ReleaseWords,
    CellFree,
    CellCacheFull,
    Unpack,
    DropReuse,
    Prim,
    PrimOwned,
    Test,
    NatPred,
    NumSwitch,
    ApplyCached,
    ApplyPrepare,
    Closure,
    Pap,
    Unary,
    Bind,
    EffStep,
}

#[cfg(feature = "call-counts")]
const HELPERS: usize = Helper::EffStep as usize + 1;

#[cfg(feature = "call-counts")]
const HELPER_NAMES: [&str; HELPERS] = [
    "sw_cell_new",
    "sw_ctor_reuse",
    "sw_drop_words",
    "sw_release_words",
    "sw_cell_free",
    "sw_cell_cache_full",
    "sw_unpack",
    "sw_drop_reuse",
    "sw_prim",
    "sw_prim_owned",
    "sw_test",
    "sw_nat_pred",
    "sw_num_switch",
    "sw_apply_cached",
    "sw_apply_prepare",
    "sw_closure",
    "sw_pap",
    "sw_unary",
    "sw_bind",
    "sw_eff_step",
];

/// The kind of function value `sw_apply_prepare` was given (each head it
/// enters: `bind (Done x) k` goes round again with `k`).
#[derive(Clone, Copy)]
#[cfg_attr(not(feature = "call-counts"), allow(dead_code))]
pub(crate) enum ApplyKind {
    /// A partial application given exactly its remaining arguments, built
    /// in the plan with no vectors (the fast path).
    PapFast,
    /// Any other partial application (too few or too many arguments, or a
    /// head that isn't compiled code).
    PapSlow,
    GlobalFunction,
    GlobalNative,
    /// `bind` as a value.
    EffectBind,
    /// A fold, `translate`, `runPure` or state-passing handler as a value.
    EffectOther,
    Closure,
    DoneK,
    StateK,
    JumpK,
    DelayK,
    LazyResume,
    EagerResume,
    StateRun,
    Other,
}

#[cfg(feature = "call-counts")]
const APPLY_KINDS: usize = ApplyKind::Other as usize + 1;

#[cfg(feature = "call-counts")]
const APPLY_KIND_NAMES: [&str; APPLY_KINDS] = [
    "partial application, fast path",
    "partial application, slow path",
    "global function (not a fast-path pap)",
    "global native",
    "effect native: bind",
    "effect native: fold/translate/runPure/state handler",
    "closure",
    "DoneK",
    "StateK",
    "JumpK",
    "DelayK",
    "lazy resumption",
    "eager resumption",
    "StateRun",
    "other",
];

/// Events of the effect runtime that native code's steps pass through.
#[derive(Clone, Copy)]
#[cfg_attr(not(feature = "call-counts"), allow(dead_code))]
pub(crate) enum Event {
    /// A `Bind` node's continuation pushed on the pending list.
    Push,
    /// A `Done` met a continuation, which is popped.
    Pop,
    /// A `Done` ended the computation.
    Finish,
    /// An operation routed to a fold, `translate` or state-passing handler
    /// (a call of its clause).
    Route,
    /// An operation reaching `Handler::Step`.
    RouteStep,
    /// An operation's forwarding clause skipped (stage B of
    /// operations-in-place.md): not a route.
    Forward,
    /// `sw_resume_begin`: an eager resumption or state function entered.
    ResumeBegin,
    /// `sw_state_step`.
    StateStep,
    /// A miss in an apply cache that `sw_apply_cached` served with code.
    CacheMissResolved,
    /// A miss that sent the apply to `sw_apply_prepare`.
    CacheMissUnresolved,
    /// A miss in a cache that had never held a target.
    CacheCold,
    /// An effect runtime leaf or resumption planned by `sw_apply_prepare`
    /// without collecting its arguments.
    RuntimeValueFast,
    /// Generated code took a cell from the cell cache (inline; counted only
    /// by code compiled with `Options::count_bodies`).
    CellCacheHit,
    /// A `bind` whose computation is `Call o DoneK`, the computation held
    /// by nothing else (R4 of effect-runtime-allocation.md could write the
    /// continuation into the cell).
    BindOfPerformUnique,
    /// The same, with the `Call` cell shared.
    BindOfPerformShared,
    /// A `bind` whose computation is a `Call o r` with some other `r`.
    BindOfCallOther,
    /// A `bind` whose computation is itself a `Bind` node.
    BindOfBind,
    /// A `bind` whose computation is none of those (a `Done` is answered at
    /// once and not counted).
    BindOfOther,
    /// `sw_eff_step` meeting an operation `Call o DoneK`: a perform in the
    /// form the elaborator writes it, however it got to the loop (bound
    /// first or not). The share of these that were bound as they were made
    /// ([`Event::BindOfPerformUnique`] and shared) is what R4 reaches.
    LoopCallDoneK,
    /// `sw_eff_step` meeting an operation `Call o r` with any other `r`
    /// (a skip's or a clause's resumption).
    LoopCallOther,
}

#[cfg(feature = "call-counts")]
const EVENTS: usize = Event::LoopCallOther as usize + 1;

#[cfg(feature = "call-counts")]
const EVENT_NAMES: [&str; EVENTS] = [
    "bind node pushed (continuation pushed)",
    "continuation popped (Done met a pending one)",
    "computation finished (Done, none pending)",
    "operation routed to a handler clause (fold/state/translate)",
    "operation reached Handler::Step",
    "forwarding clause skipped (not routed)",
    "sw_resume_begin",
    "sw_state_step",
    "apply-cache miss served with code (global/closure)",
    "apply-cache miss sent to sw_apply_prepare",
    "apply-cache miss in a cold cache",
    "sw_apply_prepare: runtime leaf or resumption, no argument Vec",
    "generated code: cell taken from the cell cache (inline hit)",
    "bind of Call o DoneK, Call cell unique (R4 writes k in place)",
    "bind of Call o DoneK, Call cell shared (R4 copies)",
    "bind of Call o r, r not DoneK",
    "bind of a Bind node",
    "bind of anything else (not Done)",
    "loop met Call o DoneK (a perform in its original form)",
    "loop met Call o r, r not DoneK",
];

/// Objects the effect runtime builds itself, by allocation site
/// (docs/proposals/effect-runtime-allocation.md, stage 0). Each hit is one
/// heap object (a cell, an `Rc<Fun>`...), except where the
/// name says otherwise. Cells that generated code builds are not here: those
/// are `sw_cell_new`'s calls plus [`Event::CellCacheHit`].
#[derive(Clone, Copy)]
#[cfg_attr(not(feature = "call-counts"), allow(dead_code))]
pub(crate) enum Made {
    /// `Bind c k` cell of `sw_bind`.
    BindNode,
    /// `Bind c k` cell of the `bind` native applied through
    /// `sw_apply_prepare` (a `bind` passed as a function value).
    BindNodeApply,
    /// Pending-list cell `[k, rest]` of a push in `sw_eff_step`.
    PendingCell,
    /// The `Call o r` cell of a skipped forward ([`crate::effect::skipped`]).
    SkipCall,
    /// The `Call o k` cell a `Handler::Step` loop hands out.
    StepCall,
    /// `Done y` cell of `DoneK`'s apply ([`crate::effect::done_k`]).
    DoneCell,
    /// Cells of a lazy resumption's apply (`Bind (Done y) r`: counts the
    /// `Bind` and the `Done` as two).
    LazyResumeCells,
    /// Cells of a rebuilt forwarded operation (`forwarded`, `renamed`).
    ForwardedOpCells,
    /// The resumption (one `Fun::Resume`) of a skipped forward.
    ResumeSkip,
    /// The resumption of a route to a fold's clause.
    ResumeFold,
    /// The resumption (one `Fun::StateK`) of a route to a state handler's
    /// clause.
    ResumeState,
    /// The resumption of a route to `translate`'s clause.
    ResumeTranslate,
    /// The resumption of an operation reaching `Handler::Step`.
    ResumeStep,
    /// The `Fun::Resume` of a lazy resumption's apply (a copy of the
    /// lazy one's fields, not lazy).
    ResumeLazy,
    /// `Fun::Jumped` of a state clause's jump.
    Jumped,
    /// `StateRun` (and its `Fun` wrapper) of `StateK`'s apply.
    StateRun,
    /// `Handler` of a fold, state handler, `translate` or `runPure` starting.
    Handler,
}

#[cfg(feature = "call-counts")]
const MADE: usize = Made::Handler as usize + 1;

#[cfg(feature = "call-counts")]
const MADE_NAMES: [&str; MADE] = [
    "cell: Bind node, sw_bind",
    "cell: Bind node, bind applied as a function",
    "cell: pending-list cell (push in sw_eff_step)",
    "cell: Call of a skipped forward",
    "cell: Call handed out by Handler::Step",
    "cell: Done from DoneK's apply",
    "cells: lazy resumption's Bind and Done (two each)",
    "cells: rebuilt forwarded operation",
    "resumption (Fun::Resume): skipped forward",
    "resumption (Fun::Resume): fold route",
    "resumption (Fun::StateK): state route",
    "resumption (Fun::Resume): translate route",
    "resumption (Fun::Resume): Handler::Step",
    "resumption (Fun::Resume): lazy resumption's apply",
    "Fun::Jumped: state clause's jump",
    "StateRun + Fun wrapper (two objects): StateK's apply",
    "Rc<Handler>: handler starting",
];

/// What a drop freed, for the free counts (SW-6723): a cell by its
/// number of fields, or a `Fun` or `Delay` by kind. Only the last
/// reference's drop is a free.
#[derive(Clone, Copy)]
#[cfg_attr(not(feature = "call-counts"), allow(dead_code))]
pub(crate) enum Free {
    Cell1,
    Cell2,
    Cell3,
    Cell4,
    Cell5Plus,
    Closure,
    Pap,
    Resume,
    StateK,
    Jumped,
    OtherFun,
    Delay,
}

#[cfg(feature = "call-counts")]
const FREES: usize = Free::Delay as usize + 1;

#[cfg(feature = "call-counts")]
const FREE_NAMES: [&str; FREES] = [
    "cell of 1 field",
    "cell of 2 fields",
    "cell of 3 fields",
    "cell of 4 fields",
    "cell of 5 or more fields",
    "closure",
    "partial application",
    "Fun::Resume",
    "Fun::StateK",
    "Fun::Jumped",
    "other Fun (global, DoneK, JumpK, StateRun, DelayK, TranslateK)",
    "Delay",
];

impl Free {
    /// The kind for a cell of `len` fields.
    #[inline(always)]
    pub(crate) fn cell(len: usize) -> Free {
        match len {
            0 | 1 => Free::Cell1,
            2 => Free::Cell2,
            3 => Free::Cell3,
            4 => Free::Cell4,
            _ => Free::Cell5Plus,
        }
    }
}

/// How many bodies the report lists.
#[cfg(feature = "call-counts")]
const BODY_ROWS: usize = 40;

/// Whether this build counts.
pub const ENABLED: bool = cfg!(feature = "call-counts");

#[cfg(feature = "call-counts")]
mod enabled {
    use std::collections::BTreeMap;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::{APPLY_KINDS, EVENTS, FREES, HELPERS, MADE};

    pub(super) static HELPER_COUNTS: [AtomicU64; HELPERS] = [const { AtomicU64::new(0) }; HELPERS];
    /// Per operation, by its number in the program's table of operations
    /// (`Numbering::op`), plain and owned; numbers past the end share the
    /// last slot.
    pub(super) const OPS: usize = 4096;
    pub(super) static OP_COUNTS: [[AtomicU64; OPS]; 2] =
        [const { [const { AtomicU64::new(0) }; OPS] }; 2];
    /// Each operation's name, made at its first call.
    pub(super) static OP_NAMES: Mutex<BTreeMap<(usize, usize), String>> =
        Mutex::new(BTreeMap::new());

    pub(super) static APPLY_COUNTS: [AtomicU64; APPLY_KINDS] =
        [const { AtomicU64::new(0) }; APPLY_KINDS];
    pub(super) static EVENT_COUNTS: [AtomicU64; EVENTS] = [const { AtomicU64::new(0) }; EVENTS];
    pub(super) static MADE_COUNTS: [AtomicU64; MADE] = [const { AtomicU64::new(0) }; MADE];
    /// Apply-cache misses per cache (call site), by its address.
    pub(super) static SITE_MISSES: Mutex<BTreeMap<usize, u64>> = Mutex::new(BTreeMap::new());
    /// Routes per (handler clause, operation): the clause is described
    /// (`global NAME` or `lambda N`), the operation as its constructor tag
    /// inside the `L`/`R` injections it had been wrapped in.
    pub(super) static ROUTES: Mutex<BTreeMap<(String, String), u64>> = Mutex::new(BTreeMap::new());

    /// Longest chain given its own histogram bucket.
    pub(super) const MAX_DEPTH: usize = 24;
    /// Operations first performed (not re-performed by a clause answering
    /// an earlier one).
    pub(super) static FIRST_PERFORMS: AtomicU64 = AtomicU64::new(0);
    /// Chains of routes by length: how many handler clauses (counting the
    /// generated forwards) an operation passed through before one answered
    /// it; the last bucket takes the longer ones.
    pub(super) static DEPTHS: [AtomicU64; MAX_DEPTH + 1] =
        [const { AtomicU64::new(0) }; MAX_DEPTH + 1];

    pub(super) static FREE_COUNTS: [AtomicU64; FREES] = [const { AtomicU64::new(0) }; FREES];
    /// Of those, the frees that had a child to move out, so that dropping
    /// them builds a work list.
    pub(super) static FREE_WALKED: [AtomicU64; FREES] = [const { AtomicU64::new(0) }; FREES];
    /// Walks of a work list that held something, the values they took off
    /// it in all, and by how many each held (1, 2, 3-4, 5-8, more), and
    /// walks whose list outgrew its inline capacity (more than 8 at once).
    pub(super) static WALKS: AtomicU64 = AtomicU64::new(0);
    pub(super) static WALK_ITEMS: AtomicU64 = AtomicU64::new(0);
    pub(super) static WALK_HIST: [AtomicU64; 5] = [const { AtomicU64::new(0) }; 5];
    pub(super) static WALK_GREW: AtomicU64 = AtomicU64::new(0);

    /// Entries per body, by the address of the body's name (static data in
    /// the compiled program): the name's bytes, and the count.
    pub(super) static BODIES: Mutex<BTreeMap<usize, (&'static [u8], u64)>> =
        Mutex::new(BTreeMap::new());

    thread_local! {
        /// The routes so far of the operation being re-dispatched: `None`
        /// when no clause's result is being run.
        pub(super) static CHAIN: std::cell::Cell<Option<u32>> = const { std::cell::Cell::new(None) };
    }

    pub(super) fn end_chain() {
        if let Some(d) = CHAIN.with(|c| c.take()) {
            DEPTHS[(d as usize).min(MAX_DEPTH)].fetch_add(1, Ordering::Relaxed);
        }
    }

    pub(super) fn add(i: usize) {
        HELPER_COUNTS[i].fetch_add(1, Ordering::Relaxed);
    }

    pub(super) fn load(i: usize) -> u64 {
        HELPER_COUNTS[i].load(Ordering::Relaxed)
    }
}

/// One call of `helper`.
#[inline(always)]
pub(crate) fn hit(helper: Helper) {
    #[cfg(feature = "call-counts")]
    enabled::add(helper as usize);
    #[cfg(not(feature = "call-counts"))]
    let _ = helper;
}

/// One `sw_apply_prepare` entering a function value of `kind`.
#[inline(always)]
pub(crate) fn hit_apply(kind: ApplyKind) {
    #[cfg(feature = "call-counts")]
    enabled::APPLY_COUNTS[kind as usize].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(feature = "call-counts"))]
    let _ = kind;
}

/// One `event` of the effect runtime or apply caches.
#[inline(always)]
pub(crate) fn hit_event(event: Event) {
    #[cfg(feature = "call-counts")]
    enabled::EVENT_COUNTS[event as usize].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(feature = "call-counts"))]
    let _ = event;
}

/// `n` objects built by the effect runtime at `site`.
#[inline(always)]
pub(crate) fn hit_made(site: Made, n: u64) {
    #[cfg(feature = "call-counts")]
    enabled::MADE_COUNTS[site as usize].fetch_add(n, std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(feature = "call-counts"))]
    let _ = (site, n);
}

/// One free of `kind`; `walked` if it had a child to move out (so a work
/// list is built).
#[inline(always)]
pub(crate) fn hit_free(kind: Free, walked: bool) {
    #[cfg(feature = "call-counts")]
    {
        use std::sync::atomic::Ordering::Relaxed;
        enabled::FREE_COUNTS[kind as usize].fetch_add(1, Relaxed);
        if walked {
            enabled::FREE_WALKED[kind as usize].fetch_add(1, Relaxed);
        }
    }
    #[cfg(not(feature = "call-counts"))]
    let _ = (kind, walked);
}

/// One walk of a work list that took `items` values off in all, holding
/// at most `peak` at once. Walks of an empty list aren't counted.
#[inline(always)]
pub(crate) fn hit_walk(items: u64, peak: usize) {
    #[cfg(feature = "call-counts")]
    if items > 0 {
        use std::sync::atomic::Ordering::Relaxed;
        enabled::WALKS.fetch_add(1, Relaxed);
        enabled::WALK_ITEMS.fetch_add(items, Relaxed);
        let bucket = match items {
            1 => 0,
            2 => 1,
            3..=4 => 2,
            5..=8 => 3,
            _ => 4,
        };
        enabled::WALK_HIST[bucket].fetch_add(1, Relaxed);
        if peak > crate::value::work_list_inline_capacity() {
            enabled::WALK_GREW.fetch_add(1, Relaxed);
        }
    }
    #[cfg(not(feature = "call-counts"))]
    let _ = (items, peak);
}

/// One entry of the compiled body named by `name` (bytes that live as long
/// as the run: the executable's data).
#[cfg(feature = "call-counts")]
pub(crate) fn hit_body(name: &'static [u8]) {
    enabled::BODIES
        .lock()
        .unwrap()
        .entry(name.as_ptr() as usize)
        .or_insert((name, 0))
        .1 += 1;
}

/// A miss in the apply cache at address `site`.
#[inline(always)]
pub(crate) fn hit_site_miss(site: usize) {
    #[cfg(feature = "call-counts")]
    {
        *enabled::SITE_MISSES
            .lock()
            .unwrap()
            .entry(site)
            .or_insert(0) += 1;
    }
    #[cfg(not(feature = "call-counts"))]
    let _ = site;
}

/// An operation routed to a handler: `clause` and `op` describe the
/// handler's clause and the operation, made only with the feature.
#[inline(always)]
pub(crate) fn hit_route(clause: impl FnOnce() -> String, op: impl FnOnce() -> String) {
    #[cfg(feature = "call-counts")]
    {
        *enabled::ROUTES
            .lock()
            .unwrap()
            .entry((clause(), op()))
            .or_insert(0) += 1;
    }
    #[cfg(not(feature = "call-counts"))]
    let _ = (clause, op);
}

/// An operation node met by `sw_eff_step`. Straight after a route, with
/// nothing between but `bind` pushes, it is the clause's result
/// re-performing the operation (a forward); otherwise a clause has
/// answered, and it is first performed.
#[inline(always)]
pub(crate) fn hit_chain_op() {
    #[cfg(feature = "call-counts")]
    if enabled::CHAIN.with(|c| c.get()).is_none() {
        enabled::FIRST_PERFORMS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        enabled::CHAIN.with(|c| c.set(Some(0)));
    }
}

/// The operation was routed to a clause.
#[inline(always)]
pub(crate) fn hit_chain_route() {
    #[cfg(feature = "call-counts")]
    enabled::CHAIN.with(|c| c.set(c.get().map(|d| d + 1)));
}

/// Something other than a re-performance followed a route: a clause
/// answered (a `Done`, a resumption, a state step).
#[inline(always)]
pub(crate) fn hit_chain_end() {
    #[cfg(feature = "call-counts")]
    enabled::end_chain();
}

/// One call of `sw_prim` (`owned`: `sw_prim_owned`) running `op`, number
/// `number` in the program's table of operations.
#[inline(always)]
pub(crate) fn hit_op(number: u32, op: PrimOp, owned: bool) {
    #[cfg(feature = "call-counts")]
    {
        use std::sync::atomic::Ordering;
        enabled::add(if owned {
            Helper::PrimOwned
        } else {
            Helper::Prim
        } as usize);
        let at = (number as usize).min(enabled::OPS - 1);
        if enabled::OP_COUNTS[owned as usize][at].fetch_add(1, Ordering::Relaxed) == 0 {
            enabled::OP_NAMES
                .lock()
                .unwrap()
                .entry((owned as usize, at))
                .or_insert_with(|| format!("{}{op:?}", if owned { "owned " } else { "" }));
        }
    }
    #[cfg(not(feature = "call-counts"))]
    let _ = (number, op, owned);
}

/// The counts so far, as lines: each helper called, then each operation,
/// most calls first.
pub fn report() -> Vec<String> {
    #[cfg(feature = "call-counts")]
    {
        let mut lines = vec!["runtime calls from native code:".to_string()];
        let mut helpers: Vec<(u64, &str)> = (0..HELPERS)
            .map(|i| (enabled::load(i), HELPER_NAMES[i]))
            .filter(|(n, _)| *n > 0)
            .collect();
        helpers.sort_by_key(|h| std::cmp::Reverse(h.0));
        for (n, name) in helpers {
            lines.push(format!("  {n:>14}  {name}"));
        }
        lines.push("sw_prim and sw_prim_owned by operation:".to_string());
        let names = enabled::OP_NAMES.lock().unwrap();
        let mut ops: Vec<(u64, &String)> = names
            .iter()
            .map(|(&(owned, at), name)| {
                let n = enabled::OP_COUNTS[owned][at].load(std::sync::atomic::Ordering::Relaxed);
                (n, name)
            })
            .collect();
        ops.sort_by_key(|o| std::cmp::Reverse(o.0));
        for (n, name) in ops {
            lines.push(format!("  {n:>14}  {name}"));
        }
        use std::sync::atomic::Ordering::Relaxed;
        let total: u64 = enabled::APPLY_COUNTS.iter().map(|c| c.load(Relaxed)).sum();
        lines.push(format!(
            "sw_apply_prepare by kind of function value entered ({total} in all; a bind continuing counts twice):"
        ));
        let mut kinds: Vec<(u64, &str)> = (0..APPLY_KINDS)
            .map(|i| (enabled::APPLY_COUNTS[i].load(Relaxed), APPLY_KIND_NAMES[i]))
            .filter(|(n, _)| *n > 0)
            .collect();
        kinds.sort_by_key(|k| std::cmp::Reverse(k.0));
        for (n, name) in kinds {
            lines.push(format!("  {n:>14}  {name}"));
        }
        lines.push("effect runtime and apply-cache events:".to_string());
        for (count, name) in enabled::EVENT_COUNTS.iter().zip(EVENT_NAMES) {
            let n = count.load(Relaxed);
            if n > 0 {
                lines.push(format!("  {n:>14}  {name}"));
            }
        }
        lines.push("objects built by the effect runtime, by allocation site:".to_string());
        let mut total_made = 0;
        for (count, name) in enabled::MADE_COUNTS.iter().zip(MADE_NAMES) {
            let n = count.load(Relaxed);
            if n > 0 {
                total_made += n;
                lines.push(format!("  {n:>14}  {name}"));
            }
        }
        lines.push(format!("  {total_made:>14}  (all, cells and others)"));
        let frees: u64 = enabled::FREE_COUNTS.iter().map(|c| c.load(Relaxed)).sum();
        let walked: u64 = enabled::FREE_WALKED.iter().map(|c| c.load(Relaxed)).sum();
        lines.push(format!(
            "frees by kind (drops of the last reference, through Rust's Drop or the cell cache's release; {frees} in all, {walked} with a child to move out):"
        ));
        for (i, name) in FREE_NAMES.iter().enumerate() {
            let n = enabled::FREE_COUNTS[i].load(Relaxed);
            if n > 0 {
                let w = enabled::FREE_WALKED[i].load(Relaxed);
                lines.push(format!("  {n:>14}  {name}: {w} with a child"));
            }
        }
        let walks = enabled::WALKS.load(Relaxed);
        let items = enabled::WALK_ITEMS.load(Relaxed);
        let inline = crate::value::work_list_inline_capacity();
        lines.push(format!(
            "work-list walks that held something: {walks}, {items} values taken off in all ({:.2} per walk), {} outgrew {inline} at once; by values taken off (1, 2, 3-4, 5-8, 9+): {:?}",
            items as f64 / walks.max(1) as f64,
            enabled::WALK_GREW.load(Relaxed),
            enabled::WALK_HIST.iter().map(|c| c.load(Relaxed)).collect::<Vec<_>>()
        ));
        let sites = enabled::SITE_MISSES.lock().unwrap();
        let mut by_site: Vec<(u64, usize)> = sites.iter().map(|(&a, &n)| (n, a)).collect();
        by_site.sort_by_key(|s| std::cmp::Reverse(s.0));
        lines.push(format!(
            "apply-cache misses by call site ({} sites; top 8):",
            by_site.len()
        ));
        for (n, addr) in by_site.into_iter().take(8) {
            lines.push(format!("  {n:>14}  site {addr:#x}"));
        }
        let bodies = enabled::BODIES.lock().unwrap();
        let mut by_body: Vec<(u64, String)> = bodies
            .values()
            .map(|&(name, n)| (n, String::from_utf8_lossy(name).into_owned()))
            .collect();
        by_body.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        lines.push(format!(
            "entries of compiled bodies ({} bodies counted; top {BODY_ROWS}):",
            by_body.len()
        ));
        for (n, name) in by_body.into_iter().take(BODY_ROWS) {
            lines.push(format!("  {n:>14}  {name}"));
        }
        drop(bodies);
        enabled::end_chain();
        let firsts = enabled::FIRST_PERFORMS.load(Relaxed);
        let routed: u64 = enabled::EVENT_COUNTS[Event::Route as usize].load(Relaxed);
        lines.push(format!(
            "re-dispatch depth: {firsts} operations first performed, {routed} routes ({:.2} per operation); chains by number of routes:",
            routed as f64 / firsts.max(1) as f64
        ));
        for (d, count) in enabled::DEPTHS.iter().enumerate() {
            let n = count.load(Relaxed);
            if n > 0 {
                let more = if d == enabled::MAX_DEPTH { "+" } else { "" };
                lines.push(format!("  {n:>14}  {d}{more} routes"));
            }
        }
        let routes = enabled::ROUTES.lock().unwrap();
        let mut by_route: Vec<(u64, &(String, String))> =
            routes.iter().map(|(k, &n)| (n, k)).collect();
        by_route.sort_by_key(|r| std::cmp::Reverse(r.0));
        lines.push(format!(
            "operations routed, by handler clause and operation ({} pairs; top 40):",
            by_route.len()
        ));
        for (n, (clause, op)) in by_route.into_iter().take(40) {
            lines.push(format!("  {n:>14}  {clause}  {op}"));
        }
        lines
    }
    #[cfg(not(feature = "call-counts"))]
    Vec::new()
}

/// Prints [`report`] to standard error if this build counts and
/// `STITCHWORT_CALL_COUNTS` is set.
pub fn print_if_asked() {
    if ENABLED && stitchwort_core::env_flag::env_flag("STITCHWORT_CALL_COUNTS") {
        for line in report() {
            eprintln!("{line}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::HoleOp;

    /// With the feature, the report lists each helper and operation with
    /// its count; without it, there is nothing to report. (The counts are
    /// process-wide, so this is the one test that counts.)
    #[test]
    fn the_report_counts_helpers_and_operations() {
        for _ in 0..3 {
            hit(Helper::CellNew);
        }
        hit_op(7, PrimOp::Hole(HoleOp::Fill), false);
        hit_op(7, PrimOp::Hole(HoleOp::Fill), false);
        hit_apply(ApplyKind::DoneK);
        hit_apply(ApplyKind::DoneK);
        hit_event(Event::Push);
        hit_made(Made::PendingCell, 2);
        hit_made(Made::Jumped, 1);
        hit_event(Event::CellCacheHit);
        hit_free(Free::Closure, true);
        hit_walk(3, 5);
        hit_site_miss(0x40);
        hit_route(|| "lambda 3".to_string(), || "tag 5".to_string());
        hit_chain_op();
        hit_chain_route();
        hit_chain_op();
        hit_chain_route();
        hit_chain_end();
        let report = report();
        if ENABLED {
            assert!(
                report
                    .iter()
                    .any(|l| l.ends_with("  sw_cell_new") && l.trim_start().starts_with("3 ")),
                "{report:?}"
            );
            assert!(
                report
                    .iter()
                    .any(|l| l.ends_with("  sw_prim") && l.trim_start().starts_with("2 ")),
                "{report:?}"
            );
            assert!(
                report
                    .iter()
                    .any(|l| l.ends_with("  Hole(Fill)") && l.trim_start().starts_with("2 ")),
                "{report:?}"
            );
            assert!(
                report
                    .iter()
                    .any(|l| l.ends_with("  2 routes") && l.trim_start().starts_with("1 ")),
                "{report:?}"
            );
            for (count, name) in [
                ("2 ", "  DoneK"),
                ("1 ", "  bind node pushed (continuation pushed)"),
                ("1 ", "  site 0x40"),
                ("2 ", "  cell: pending-list cell (push in sw_eff_step)"),
                ("1 ", "  Fun::Jumped: state clause's jump"),
                (
                    "1 ",
                    "  generated code: cell taken from the cell cache (inline hit)",
                ),
                ("1 ", "  lambda 3  tag 5"),
                ("1 ", "  closure: 1 with a child"),
            ] {
                assert!(
                    report
                        .iter()
                        .any(|l| l.ends_with(name) && l.trim_start().starts_with(count)),
                    "{name}: {report:?}"
                );
            }
        } else {
            assert!(report.is_empty());
        }
    }
}
