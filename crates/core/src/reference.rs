//! A reference evaluator, for testing the real one
//! (docs/proposals/stack-safe-evaluation.md).
//!
//! This is the straightforward recursive evaluator the abstract machine in
//! `value.rs` was derived from. It's kept so the two can be compared on the
//! same programs: they have different control flow, so a mistake in one
//! (frames applied in the wrong order, a lost argument, a wrong environment)
//! shows up as a disagreement.
//!
//! It must stay independent: it shares the data types (`Term`, `Value`,
//! `Kernel`) and the native number functions, which it calls with its own
//! `force`, but never calls anything in `value.rs` that evaluates. It isn't
//! optimised, and only changes when the language's evaluation rules do. It
//! recurses on the Rust stack, so it's only for small inputs, and it counts
//! no resources unless a test sets it a step budget ([`set_budget`]).
//!
//! Only compiled for tests (the `reference` feature).
//!
//! **The plain evaluator.** [`set_plain`] turns every fold off on this
//! thread (docs/proposals/equality-in-the-round.md, T1): the evaluator that
//! says what is *equal*, against which each lazy mode must agree. In plain
//! mode no value is kept folded or compact, so every call computes as
//! written, whenever its case tree can step:
//!
//! - [`folds`], [`folds_on_lift`] and [`folds_mul`] are false, and they are
//!   the only places this module asks whether a call stays folded
//!   (dictionaries, `decreasing` definitions, calls folded on a
//!   `Quot.lift`, `k * x`); so `is_folded` and `unfold_folded` find nothing.
//!   Fields of calls follow: `(f x).i` projects the computed value.
//! - A number is built from `Zero` and `Succ` only: [`Term::Nat`], a
//!   constructor term ([`native::ctor`] is not used), a compact list's
//!   character codes and the result of `+`'s rules R3 and R4 ([`nat`]), up to
//!   a largest one ([`set_plain_number_limit`]).
//! - The number natives are not run (`Nat.add` and the others compute by
//!   their definitions), nor are the float natives, which only run
//!   programs. `Float.toText`, the one float primitive, computes in neither
//!   evaluator.
//! - It never glues, as always (a call in a value the machine made, such as
//!   a cast's ends, is computed afresh, [`force`]), and a compact list is
//!   expanded on sight.
//!
//! What it still keeps is `+`'s rules R3 and R4 (they define what is equal,
//! not how it's computed) and the number view that a number `match` reads
//! its `Succ`s through, which is a way of looking at a chain of `Succ`s, not
//! a second spelling of one. [`compact_or_lazy`] checks a value for any
//! compact spelling or glued call that slipped in.
//!
//! **Counting calls.** [`count_calls`] counts the calls an evaluation makes
//! ([`Calls`]), for the cost audit (docs/proposals/cost-bounds.md §7,
//! `crates/driver/tests/proofs/cost_audit.rs`). Counts are meant for the
//! plain evaluator: elsewhere a dictionary call can stay folded and later
//! compute uncounted.

use crate::ev::Ev;
use crate::term::ProofMark;
use std::rc::Rc;

use crate::budget::Result;
use crate::native;
use crate::term::{Branch, DefId, Icit, QuotForm, Sort, Term};
use crate::value::{
    Closure, Elim, Ends, Head, LEVEL_CAP, RESERVED_LEVELS, Shared, Spine, Value, quot_mk_rep,
    quot_value,
};
use stitchwort_syntax::Span;

thread_local! {
    static PLAIN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Turns the plain evaluator (see the module doc) on or off on this thread.
/// Not reachable from the CLI: only tests call it.
pub fn set_plain(plain: bool) {
    PLAIN.with(|p| p.set(plain));
}

fn plain() -> bool {
    PLAIN.with(|p| p.get())
}

thread_local! {
    /// Steps left to the plain evaluator.
    static PLAIN_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(u64::MAX) };
}

/// Gives the plain evaluator `steps` evaluations and comparisons before it
/// fails with [`crate::budget::ResourceError::Work`] (never "different":
/// D2543), so that a term that computes slowly can't hang a test. The
/// ordinary reference evaluator counts nothing.
pub fn set_plain_budget(steps: u64) {
    PLAIN_STEPS.with(|s| s.set(steps));
}

/// The largest number the plain evaluator writes out, unless
/// [`set_plain_number_limit`] sets another: a few hundred megabytes of
/// `Succ`s, and more than any character's code.
const PLAIN_NUMBER: u64 = 1 << 22;

thread_local! {
    static PLAIN_NUMBER_LIMIT: std::cell::Cell<u64> = const { std::cell::Cell::new(PLAIN_NUMBER) };
}

/// Lets the plain evaluator write out a number of up to `limit` `Succ`s, or
/// the usual number with `None`. A larger one fails with
/// [`crate::budget::ResourceError::Size`]: `2^1074`, which the library's
/// model of `Float` has, would fill the memory before a step is counted.
pub fn set_plain_number_limit(limit: Option<u64>) {
    PLAIN_NUMBER_LIMIT.with(|l| l.set(limit.unwrap_or(PLAIN_NUMBER)));
}

thread_local! {
    /// Steps left to the evaluator in any mode, or `None` for no limit.
    static STEPS: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

/// Gives this thread's reference evaluator, plain or not, `steps`
/// evaluations, read-back nodes and comparisons before it fails with
/// [`crate::budget::ResourceError::Work`]; `None` removes the limit (the
/// default). It shares nothing, so a normal form that is exponentially large
/// takes exponentially many steps to read back or compare: the budget lets a
/// test report that it is too big instead of filling memory. A run that
/// finishes within it gives the same result as one with no budget.
pub fn set_budget(steps: Option<u64>) {
    STEPS.with(|s| s.set(steps));
}

thread_local! {
    /// Nested calls of [`eval`], [`quote`] and [`conv_in`] on this thread now.
    static DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The nesting [`set_depth_limit`] allows, or `None` for no limit.
    static DEPTH_LIMIT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// The deepest nesting reached since [`take_max_depth`] last ran.
    static MAX_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Lets this thread's reference evaluator nest `depth` calls before it fails
/// with [`crate::budget::ResourceError::Depth`]; `None` removes the limit
/// (the default). It recurses on the Rust stack, so a term nested deeper than
/// the stack holds (a `Fin` of a million, a long literal list) would abort the
/// process: a test sets this to what its stack can take and reports the
/// comparison as too deep instead.
pub fn set_depth_limit(depth: Option<usize>) {
    DEPTH_LIMIT.with(|l| l.set(depth));
}

/// The deepest nesting reached on this thread since the last call, for
/// choosing a limit for [`set_depth_limit`].
pub fn take_max_depth() -> usize {
    MAX_DEPTH.with(|m| m.replace(0))
}

thread_local! {
    /// The calls counted since [`count_calls`] started, by definition, or
    /// `None` when nothing is counting (the default).
    static CALLS: std::cell::RefCell<Option<crate::collections::HashMap<DefId, u64>>> =
        const { std::cell::RefCell::new(None) };
    /// Whether a counted call to a native is computing now: what its
    /// definition calls is part of its one call.
    static IN_NATIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The trusted times the running count charges ([`count_calls_charging`]):
    /// each definition's time function.
    static NATIVE_TIMES: std::cell::RefCell<Vec<(DefId, DefId)>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// What the running count charged for building an `Array` from its list
    /// and reading the list back out ([`charge_array_copy`]), and for the
    /// copies a call pays ([`SiteCharge::Copies`]).
    static COPIED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The calls the running count charges differently by where they are
    /// ([`count_calls_charging`]).
    static SITES: std::cell::RefCell<crate::collections::HashMap<(Span, DefId), SiteCharge>> =
        std::cell::RefCell::new(Default::default());
    /// The innermost source span around what is evaluating now, within the
    /// current definition's body or closure, while a count runs: the key of
    /// [`SITES`], as the elaborator's time functions key their verdicts.
    static SPAN: std::cell::Cell<Option<Span>> = const { std::cell::Cell::new(None) };
}

/// How a count charges one call, found by the elaborator's last-use
/// analysis (`stitchwort_elab::consume`, D3949): an array change (`set`,
/// `push`, `pop`) made in place costs 1 instead of its trusted time, and a
/// call passing a shared array to a parameter its callee changes pays a
/// copy of it, its size plus 1, for each listed parameter and path to the
/// array in it: (constructor, field) steps, 0 for a record's. A value made
/// with another constructor than a step's holds no array there, and pays
/// nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SiteCharge {
    InPlace,
    Copies(Vec<(usize, Vec<(usize, usize)>)>),
}

/// The site key for a call of `id` made now, and what it is charged.
fn site_charge(id: DefId) -> Option<SiteCharge> {
    let span = SPAN.with(|s| s.get())?;
    SITES.with(|s| s.borrow().get(&(span, id)).cloned())
}

/// Runs `f` with `span` around it: a body entered (with its definition's
/// span, which keys the calls its tree's root makes, whose own location
/// `peel_lams` drops), or a closure (with none), whose calls are keyed by
/// its own spans.
fn in_body<T>(span: Option<Span>, f: impl FnOnce() -> T) -> T {
    if !counting() {
        return f();
    }
    let outer = SPAN.with(|s| s.replace(span));
    let out = f();
    SPAN.with(|s| s.set(outer));
    out
}

/// Charges the copies a call of `id` on `spine` pays.
fn charge_copies(g: &Ev, copies: &[(usize, Vec<(usize, usize)>)], spine: &[Elim]) -> Result<()> {
    for (k, path) in copies {
        let Some(Elim::App(arg, _)) = spine.get(*k) else {
            continue;
        };
        let mut value = Some(force(g, arg.clone())?);
        for &(c, j) in path {
            value = match unfold_folded(g, value.take().expect("a value"), false)? {
                Value::Ctor(_, c2, fields) if c2 == c && j < fields.len() => {
                    Some(force(g, fields[j].clone())?)
                }
                _ => None,
            };
            if value.is_none() {
                break;
            }
        }
        if let Some(value) = value
            && let Value::Ctor(d, 0, fields) = unfold_folded(g, value, false)?
            && let [list] = &fields[..]
        {
            charge_array_copy(g, d, list)?;
        }
    }
    Ok(())
}

/// The calls one evaluation made, in the unit of docs/proposals/cost-bounds.md
/// §6.1: one per call of a definition, applied to all its arguments and
/// computed. Constructors, `case`, `let`, projections and literals are free.
/// A kernel native counts as one call whatever its definition does, and a
/// runtime native its trusted time ([`count_calls_charging`]); building an
/// `Array` from its list, or reading the list out of one, costs the list's
/// length plus 1 ([`Calls::copied`]). A lifted helper (`f.%match1`, any name with
/// `.%`) is part of the call that reached it, a `decreasing` definition
/// runs as written, one call per step ([`counted_body`]), and a definition with no
/// parameters (a constant) is a value the runtimes compute once, so neither
/// it nor the calls computing it are counted where it is used. A proof is
/// erased: neither it nor anything in its arguments, nor an argument passed
/// for a proof parameter, is counted.
#[derive(Debug, Default, Clone)]
pub struct Calls {
    by_def: crate::collections::HashMap<DefId, u64>,
    copied: u64,
}

impl Calls {
    /// All the calls counted, with what building and reading arrays was
    /// charged ([`Calls::copied`]).
    pub fn total(&self) -> u64 {
        self.by_def.values().sum::<u64>() + self.copied
    }

    /// What building an `Array` from its list and reading the list back
    /// out was charged: each copies the list, its length plus 1, as the
    /// runtimes' `FromList` and `ToList` do (docs/proposals/array-costs.md
    /// §2).
    pub fn copied(&self) -> u64 {
        self.copied
    }

    /// The calls of each definition counted, most first (ties by id).
    pub fn by_def(&self) -> Vec<(DefId, u64)> {
        let mut all: Vec<(DefId, u64)> = self.by_def.iter().map(|(d, n)| (*d, *n)).collect();
        all.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.0.cmp(&b.0.0)));
        all
    }
}

/// Runs `f` with this thread's reference evaluator counting the calls it
/// makes ([`Calls`]), and returns them with `f`'s result. With no count
/// running, the evaluator pays one thread-local read per full application.
/// Counts don't nest: an inner `count_calls` takes over until it returns.
pub fn count_calls<T>(f: impl FnOnce() -> T) -> (T, Calls) {
    count_calls_charging(&[], &[], f)
}

/// [`count_calls`], with each definition of `times` charged its trusted
/// time (`@[nativeTime]`, the elaborator's `native_times`) instead of
/// counting its call: the time function on the call's arguments, computed
/// uncounted, as `f.time` derived through it charges, with nothing the
/// definition calls counted. `sites` (the elaborator's `consume_sites`)
/// are the calls charged by where they are: a change in place costs 1, and
/// a call passing a shared array to a parameter that is changed pays its
/// copy ([`SiteCharge`]). They are the verdicts `f.time` is derived from,
/// read rather than worked out again, so the audit checks how the time
/// functions add the charges up; whether a change charged 1 really is in
/// place is the machine's copy count's to check.
pub fn count_calls_charging<T>(
    times: &[(DefId, DefId)],
    sites: &[((Span, DefId), SiteCharge)],
    f: impl FnOnce() -> T,
) -> (T, Calls) {
    let outer = CALLS.with(|c| c.replace(Some(Default::default())));
    let was_native = IN_NATIVE.with(|n| n.replace(false));
    let outer_times = NATIVE_TIMES.with(|t| t.replace(times.to_vec()));
    let outer_copied = COPIED.with(|c| c.replace(0));
    let outer_sites = SITES.with(|s| s.replace(sites.iter().cloned().collect()));
    let outer_span = SPAN.with(|s| s.replace(None));
    let out = f();
    let counted = CALLS.with(|c| c.replace(outer)).unwrap_or_default();
    IN_NATIVE.with(|n| n.set(was_native));
    NATIVE_TIMES.with(|t| t.replace(outer_times));
    SITES.with(|s| s.replace(outer_sites));
    SPAN.with(|s| s.set(outer_span));
    let copied = COPIED.with(|c| c.replace(outer_copied));
    (
        out,
        Calls {
            by_def: counted,
            copied,
        },
    )
}

/// Whether a count is charging now: running, and not inside something
/// uncounted.
fn charging() -> bool {
    counting() && !IN_NATIVE.with(|n| n.get())
}

/// Charges a copy of `list`, an `Array`'s list or a `Text`'s, if a count is
/// charging and `d` is either: its length plus 1, what the runtimes'
/// `FromList`, `ToList`, `TextFromList` and `TextToList` cost
/// (`crates/rt/src/natives.rs`). The derived time functions charge the same
/// where the body builds an array or a text or reads its list.
fn charge_array_copy(g: &Ev, d: crate::term::DataId, list: &Value) -> Result<()> {
    use crate::registry::Builtin;
    let buffer = [Builtin::Array, Builtin::Text]
        .iter()
        .any(|b| g.env.registry().is_data(*b, d));
    if !charging() || !buffer {
        return Ok(());
    }
    let mut length = 0u64;
    let mut value = force(g, list.clone())?;
    loop {
        match value {
            Value::Ctor(_, 1, fields) if fields.len() == 2 => {
                length += 1;
                value = force(g, fields[1].clone())?;
            }
            Value::Chars(chars) => {
                length += chars.as_slice().len() as u64;
                break;
            }
            _ => break,
        }
    }
    COPIED.with(|c| c.set(c.get() + length + 1));
    Ok(())
}

/// The trusted time of `id` on `spine`, if the running count charges one.
fn native_time(g: &Ev, id: DefId, spine: &[Elim]) -> Result<Option<u64>> {
    let Some(time) = NATIVE_TIMES.with(|t| t.borrow().iter().find(|(f, _)| *f == id).map(|p| p.1))
    else {
        return Ok(None);
    };
    let value = in_type(|| apply_spine(g, eval(g, &[], &Term::Def(time))?, spine))?;
    let n = in_type(|| native::as_nat_with(g, &value, force))?
        .unwrap_or_else(|| panic!("a trusted time of `{}` isn't a number", g.def(id).name()));
    Ok(Some(
        u64::try_from(n).expect("a trusted time fits in a u64"),
    ))
}

/// Counts a call of `id`, if a count is running and it is one ([`Calls`]).
/// Returns whether the call's own calls aren't counted (a native's, or a
/// type former's, which is never counted), which [`unfold`] must hand back
/// to [`end_native`].
fn count_call(g: &Ev, id: DefId) -> bool {
    if CALLS.with(|c| c.borrow().is_none()) || IN_NATIVE.with(|n| n.get()) {
        return false;
    }
    if g.def(id).name().contains(".%") {
        return false;
    }
    let type_former = g.def(id).ty.is_type_former_type();
    if !type_former
        && !g.env.is_if_glue(id)
        && g.env.row_glue(id).is_none()
        && !g.env.is_effect_plumbing(id)
    {
        CALLS.with(|c| {
            if let Some(calls) = c.borrow_mut().as_mut() {
                *calls.entry(id).or_insert(0) += 1;
            }
        });
    }
    let uncounted = type_former || g.env.builtins().has_native(id);
    if uncounted {
        IN_NATIVE.with(|n| n.set(true));
    }
    uncounted
}

/// Runs `f` with nothing it calls counted, for what a program never
/// computes, or doesn't compute where it is used: part of a type (the
/// checker computes types), a proof (erased), and a constant's value (the
/// runtimes compute it once, before or at its first use, and keep it).
fn in_type<T>(f: impl FnOnce() -> T) -> T {
    if !counting() {
        return f();
    }
    let was = IN_NATIVE.with(|n| n.replace(true));
    let out = f();
    IN_NATIVE.with(|n| n.set(was));
    out
}

/// Whether a count is running ([`count_calls`]).
fn counting() -> bool {
    CALLS.with(|c| c.borrow().is_some())
}

/// Whether the argument `f` is applied to next is erased at run time, so a
/// count charges nothing for computing it: a proof, as the parameter it is
/// passed for says, or a type (or type former), as a parameter whose type
/// is a sort takes. `if a.size > 1000` passes `Decidable.elim` the
/// proposition `1000 < a.size` as its `[p: Prop]`: only the decision
/// computes `a.size`, as `f.time` charges it.
fn erased_argument(g: &Ev, f: &Value) -> bool {
    match f {
        // A lambda carries no domain: a type argument is recognised by the
        // argument itself ([`type_argument`], in `eval_app`).
        Value::Lam(_, _, _, mark) => mark.is_proof(),
        Value::Neutral(Head::Def(id), spine) => {
            let mut ty = g.def(*id).ty.strip_loc();
            for _ in 0..spine.len() {
                match ty {
                    Term::Pi(_, _, _, cod, _) => ty = cod.strip_loc(),
                    _ => return false,
                }
            }
            matches!(ty, Term::Pi(_, _, dom, _, mark)
                if mark.is_proof() || dom.is_type_former_type())
        }
        _ => false,
    }
}

/// Whether `term` is a type or a type former's application (`Vec (n + n)`,
/// `a → b`, `Type`): passed to a literal lambda, which has no domain to
/// say so, it is erased as a definition's type argument is
/// ([`erased_argument`]), and `f.time` charges nothing for it.
fn type_argument(g: &Ev, term: &Term) -> bool {
    let mut head = term;
    loop {
        match head {
            Term::App(f, _, _) | Term::Loc(_, f) | Term::Ann(f, _) => head = f,
            Term::Def(id) => return g.def(*id).ty.is_type_former_type(),
            Term::Sort(_) | Term::Pi(..) | Term::Data(..) => return true,
            _ => return false,
        }
    }
}

/// Whether `term` is an application of a proof (a theorem, or a lemma
/// applied to the facts it needs): erased at run time, so nothing in it is
/// computed, its arguments included.
fn proof_application(g: &Ev, term: &Term) -> bool {
    let mut head = term;
    loop {
        match head {
            Term::App(f, _, _) | Term::Loc(_, f) | Term::Ann(f, _) => head = f,
            Term::Def(id) => return g.def(*id).proof,
            _ => return false,
        }
    }
}

/// The body a count runs for `def`: a `decreasing` definition's run body
/// (`f.%step x (y => f y)`, the recursion as written), as the runtimes run
/// it, so that each recursive call is a call of `f` and the measure isn't
/// computed. Its fuelled body would make one counted call of `f` and run
/// the recursion through the uncounted helpers `f.%go` and `f.%step`.
/// Other run bodies (a lifted helper's, `List.length`'s loop) aren't used:
/// the derived time functions follow the kernel's bodies there.
fn counted_body<'a>(g: &Ev, def: &'a crate::globals::Def, body: &'a Rc<Term>) -> &'a Rc<Term> {
    if CALLS.with(|c| c.borrow().is_none()) {
        return body;
    }
    match def.own_run_body() {
        Some(run) if runs_step(g, def, run) => run,
        _ => body,
    }
}

/// Whether `run` is a `decreasing` definition's run body: a call of its
/// own `.%step`.
fn runs_step(g: &Ev, def: &crate::globals::Def, run: &Term) -> bool {
    let mut head = run.peel_lams(def.arity);
    while let Term::App(f, _, _) | Term::Loc(_, f) = head {
        head = f;
    }
    let step = format!("{}.%step", def.name());
    matches!(head, Term::Def(id) if &**g.def(*id).name() == step.as_str())
}

/// Ends a native's call [`count_call`] started.
fn end_native(native: bool) {
    if native {
        IN_NATIVE.with(|n| n.set(false));
    }
}

/// One level of nesting, released when dropped.
struct Nest;

impl Nest {
    fn enter() -> Result<Nest> {
        let depth = DEPTH.with(|d| d.get() + 1);
        if DEPTH_LIMIT
            .with(|l| l.get())
            .is_some_and(|limit| depth > limit)
        {
            return Err(crate::budget::ResourceError::Depth);
        }
        DEPTH.with(|d| d.set(depth));
        MAX_DEPTH.with(|m| m.set(m.get().max(depth)));
        Ok(Nest)
    }
}

impl Drop for Nest {
    fn drop(&mut self) {
        DEPTH.with(|d| d.set(d.get() - 1));
    }
}

/// One step of the evaluator, counted against [`set_budget`]'s budget and,
/// in plain mode, [`set_plain_budget`]'s.
fn step() -> Result<()> {
    STEPS.with(|s| match s.get() {
        None => Ok(()),
        Some(0) => Err(crate::budget::ResourceError::Work),
        Some(left) => {
            s.set(Some(left - 1));
            Ok(())
        }
    })?;
    plain_step()
}

/// One step of the plain evaluator.
fn plain_step() -> Result<()> {
    if !plain() {
        return Ok(());
    }
    PLAIN_STEPS.with(|s| match s.get().checked_sub(1) {
        Some(left) => {
            s.set(left);
            Ok(())
        }
        None => Err(crate::budget::ResourceError::Work),
    })
}

/// The number `n` as the evaluator builds it: compact, or in plain mode
/// `Succ` applied to `Zero` that many times
/// ([`set_plain_number_limit`] at most).
fn nat(g: &Ev, n: &num_bigint::BigUint) -> Result<Value> {
    if !plain() {
        return Ok(Value::Nat(Rc::new(n.clone())));
    }
    succs(g, n, None)
}

/// `k + base` as `Succ` applied `k` times, or compact outside plain mode.
fn nat_from_view(g: &Ev, k: num_bigint::BigUint, base: Option<Value>) -> Result<Value> {
    if !plain() {
        return Ok(native::from_view(k, base));
    }
    succs(g, &k, base)
}

/// `Succ` applied `k` times to `base`, or to `Zero`.
fn succs(g: &Ev, k: &num_bigint::BigUint, base: Option<Value>) -> Result<Value> {
    let limit = PLAIN_NUMBER_LIMIT.with(|l| l.get());
    let k = (u64::try_from(k).ok().filter(|&k| k <= limit))
        .ok_or(crate::budget::ResourceError::Size(limit))?;
    let data = g.env.builtins().nat.expect("a number needs `Nat`");
    let mut value = base.unwrap_or_else(|| Value::Ctor(data, 0, Vec::new().into()));
    for _ in 0..k {
        value = Value::Ctor(data, 1, vec![value].into());
    }
    Ok(value)
}

/// [`native::folds_mul`], never in plain mode.
fn folds_mul(g: &Ev, id: DefId, spine: &[Elim]) -> bool {
    !plain() && native::folds_mul(g, id, spine)
}

/// A compact number or list, a glued call or a lazy field of a call
/// anywhere in `value`: what plain mode must never produce. Looks through
/// constructors, data types, equations and spines, not into closures, nor
/// into a `Float`.
pub fn compact_or_lazy(g: &Ev, value: &Value) -> Option<&'static str> {
    let find = |xs: &[Value]| xs.iter().find_map(|v| compact_or_lazy(g, v));
    match value {
        Value::Nat(_) | Value::NatAdd(..) => Some("a compact number"),
        Value::Chars(_) => Some("a compact list"),
        Value::Call(..) => Some("a glued call"),
        Value::Ctor(d, _, _) if Some(*d) == g.env.builtins().float.data => None,
        Value::Ctor(_, _, xs) => find(xs),
        Value::Data(_, xs) => find(xs),
        Value::Eq(t, a, b) => [t, a, b].into_iter().find_map(|v| compact_or_lazy(g, v)),
        Value::Pi(_, _, a, _, _) => compact_or_lazy(g, a),
        Value::Neutral(_, spine) => spine.iter().find_map(|e| match e {
            Elim::App(v, _) => compact_or_lazy(g, v),
            Elim::J { motive, base, .. } => {
                compact_or_lazy(g, motive).or_else(|| compact_or_lazy(g, base))
            }
            Elim::Proj(..) => None,
        }),
        _ => None,
    }
}

/// `f a`: an argument for a proof parameter is computed uncounted, as the
/// program never computes it.
#[inline(always)]
fn eval_app(g: &Ev, env: &[Value], term: &Term) -> Result<Value> {
    let Term::App(f, a, i) = term else {
        unreachable!("an application")
    };
    let f = eval(g, env, f)?;
    let a = if counting()
        && (erased_argument(g, &f) || matches!(f, Value::Lam(..)) && type_argument(g, a))
    {
        in_type(|| eval(g, env, a))?
    } else {
        let value = eval(g, env, a)?;
        eta_at_site(g, a, value)?
    };
    apply_icit(g, f, a, *i)
}

/// A named definition passed as an argument (`xs.foldLeft counts bump`) is
/// read as its eta-expansion `x => bump x`, called at the location of the
/// call it is passed to, as `f.time` reads it: where that site copies an
/// array `bump` changes ([`SiteCharge::Copies`]), each call of it is charged
/// the copy there. Elsewhere the value is left as it is.
fn eta_at_site(g: &Ev, arg: &Term, value: Value) -> Result<Value> {
    if !charging() {
        return Ok(value);
    }
    let mut head = arg;
    let mut given = 0;
    loop {
        match head {
            Term::Loc(_, x) | Term::Ann(x, _) => head = x,
            Term::App(f, _, _) => {
                given += 1;
                head = f;
            }
            _ => break,
        }
    }
    let Term::Def(id) = head else {
        return Ok(value);
    };
    let arity = g.def(*id).arity;
    let Some(span) = SPAN.with(|s| s.get()) else {
        return Ok(value);
    };
    if given >= arity || !matches!(site_charge(*id), Some(SiteCharge::Copies(_))) {
        return Ok(value);
    }
    let n = arity - given;
    let mut call = Term::Var(n);
    for j in (0..n).rev() {
        call = Term::App(Rc::new(call), Rc::new(Term::Var(j)), Icit::Explicit);
    }
    let mut eta = Term::Loc(span, Rc::new(call));
    for _ in 0..n {
        eta = Term::Lam(
            crate::term::Name::from("%x"),
            Icit::Explicit,
            Rc::new(eta),
            ProofMark::NotProof,
        );
    }
    eval(g, &[value], &eta)
}

pub fn eval(g: &Ev, env: &[Value], term: &Term) -> Result<Value> {
    step()?;
    let _nest = Nest::enter()?;
    let eval_all = |args: &[Rc<Term>]| -> Result<Vec<Value>> {
        args.iter().map(|a| eval(g, env, a)).collect()
    };
    Ok(match term {
        Term::Var(ix) => env[env.len() - 1 - ix].clone(),
        Term::Def(id) => {
            let def = g.def(*id);
            match seen(g, *id) {
                Some(body) if def.arity == 0 && !folds(g, *id) => in_type(|| eval(g, &[], body))?,
                _ => Value::Neutral(Head::Def(*id), Spine::new()),
            }
        }
        Term::Meta(m) => match g.meta_solution(*m) {
            Some(value) => value,
            None => Value::Neutral(Head::Meta(*m), Spine::new()),
        },
        Term::Data(d, args) => Value::Data(*d, in_type(|| eval_all(args))?.into()),
        Term::Ctor(d, c, args) => {
            let fields = eval_all(args)?;
            // A text written out in full is made when the program is
            // compiled.
            let written = g.env.registry().is_data(crate::registry::Builtin::Text, *d)
                && args.iter().all(|a| a.literal_text().is_some());
            if let [list] = &fields[..]
                && !written
            {
                charge_array_copy(g, *d, list)?;
            }
            if plain() {
                Value::Ctor(*d, *c, fields.into())
            } else {
                native::ctor(g, *d, *c, fields)
            }
        }
        Term::Nat(n) => nat(g, n)?,
        // A compact list is its expansion, built here in full: this evaluator
        // doesn't share the machine's rules for ranges.
        Term::Chars(chars) => expand(g, chars.as_slice())?,
        Term::Sort(s) => Value::Sort(*s),
        Term::Pi(x, i, a, b, mark) => Value::Pi(
            x.clone(),
            *i,
            Shared::new(in_type(|| eval(g, env, a))?),
            Closure {
                env: env.into(),
                body: b.clone(),
            },
            *mark,
        ),
        Term::Lam(x, i, b, mark) => Value::Lam(
            x.clone(),
            *i,
            Closure {
                env: env.into(),
                // While counting, the body keeps the span around the
                // lambda: a call at its top is keyed by the innermost
                // location over it, as `f.time` keys it ([`SiteCharge`]).
                body: match SPAN.with(|s| s.get()) {
                    Some(span) if counting() => Rc::new(Term::Loc(span, b.clone())),
                    _ => b.clone(),
                },
            },
            *mark,
        ),
        Term::App(..) if counting() && proof_application(g, term) => {
            in_type(|| eval_app(g, env, term))?
        }
        Term::App(..) => eval_app(g, env, term)?,
        Term::Ann(e, _) => eval(g, env, e)?,
        Term::Let(_, _, value, body, _, _) => {
            let mut env = env.to_vec();
            env.push(eval(g, &env, value)?);
            eval(g, &env, body)?
        }
        Term::Case(..) | Term::NumCase(..) => {
            let outer = SPAN.with(|c| c.get());
            let out = eval_tree(g, env.to_vec(), term, false, false, None, Vec::new());
            SPAN.with(|c| c.set(outer));
            out?.expect("internal error: a case outside a definition's case tree got stuck")
        }
        Term::Eq(ty, a, b) => in_type(|| {
            Ok::<_, crate::budget::ResourceError>(Value::Eq(
                Shared::new(eval(
                    g,
                    env,
                    ty.as_ref()
                        .expect("internal error: evaluating an unchecked equation"),
                )?),
                Shared::new(eval(g, env, a)?),
                Shared::new(eval(g, env, b)?),
            ))
        })?,
        Term::Refl => Value::Refl,
        Term::J(motive, base, proof, result) => {
            // Rule K: a cast into data is its base when its two ends are
            // equal. They're tested before the proof is evaluated, which
            // then never is (rule F).
            let ends = match (result, Term::j_ends(proof)) {
                (ProofMark::NotProof | ProofMark::Unknown, Some((ty, x, y))) => {
                    Some(Box::new(Ends {
                        ty: eval(g, env, ty)?,
                        x: eval(g, env, x)?,
                        y: eval(g, env, y)?,
                    }))
                }
                _ => None,
            };
            if let Some(ends) = &ends
                && ends_equal(g, ends)?
            {
                eval(g, env, base)?
            } else {
                match unfold_folded(g, force(g, eval(g, env, proof)?)?, false)? {
                    Value::Refl => eval(g, env, base)?,
                    Value::Neutral(head, mut spine) => {
                        spine.push(Elim::J {
                            motive: Box::new(eval(g, env, motive)?),
                            base: Box::new(eval(g, env, base)?),
                            result: *result,
                            ends,
                        });
                        Value::Neutral(head, spine)
                    }
                    _ => return Err(j_on_non_proof(g)),
                }
            }
        }
        // The one computation rule: `Quot.lift f h (Quot.mk a)` is `f a`.
        Term::Quot(form, args, _, mark) => eval_quot(g, env, *form, args, *mark)?,
        Term::Loc(s, t) if counting() => {
            let outer = SPAN.with(|c| c.replace(Some(*s)));
            let out = eval(g, env, t);
            SPAN.with(|c| c.set(outer));
            out?
        }
        Term::Loc(_, t) => eval(g, env, t)?,
        Term::Proj(d, i, t) => project(g, *d, *i, eval(g, env, t)?)?,
    })
}

/// The error for a `J` on something neither `byComputing` nor stuck, which
/// only an ill-typed term the elaborator ran has: evaluation fails with it,
/// as in `value.rs`, and a running program with one fails loudly.
fn j_on_non_proof(g: &Ev) -> crate::budget::ResourceError {
    if g.machine.erasure.program_running() {
        panic!("internal error: J applied to a non-proof");
    }
    crate::budget::ResourceError::IllTyped
}

/// The error for an elimination of something not of its type (`what`:
/// applying a non-function, a field of a non-record), as for a `J` on a
/// non-proof ([`j_on_non_proof`]); a running program with one fails loudly.
fn ill_typed(g: &Ev, what: &str) -> crate::budget::ResourceError {
    if g.machine.erasure.program_running() {
        panic!("internal error: {what}");
    }
    crate::budget::ResourceError::IllTyped
}

/// Field `i` of a value of data type `d`, which has eta: the constructor's
/// field, or the projection stuck on an unknown. Anything else is ill-typed
/// ([`ill_typed`]).
fn project(g: &Ev, d: crate::term::DataId, i: usize, value: Value) -> Result<Value> {
    Ok(match unfold_folded(g, force(g, value)?, false)? {
        Value::Ctor(d2, 0, fields) if d2 == d && i < fields.len() => {
            charge_array_copy(g, d, &fields[i])?;
            fields[i].clone()
        }
        Value::Neutral(head, mut spine) => {
            spine.push(Elim::Proj(d, i));
            Value::Neutral(head, spine)
        }
        _ => return Err(ill_typed(g, "a projection of a non-record")),
    })
}

/// Whether a `case` on type `d` takes its only branch on a neutral by
/// record eta's rule 2: `d` has eta.
fn eta_case(g: &Ev, d: crate::term::DataId) -> bool {
    g.env.get_data(d).is_some_and(|data| data.eta())
}

pub fn apply_closure(g: &Ev, closure: &Closure, arg: Value) -> Result<Value> {
    let mut env = closure.env.to_vec();
    env.push(arg);
    in_body(None, || eval(g, &env, &closure.body))
}

pub fn apply_icit(g: &Ev, f: Value, arg: Value, icit: Icit) -> Result<Value> {
    match f {
        Value::Lam(_, _, closure, _) => apply_closure(g, &closure, arg),
        Value::Neutral(Head::Def(id), mut spine) => {
            spine.push(Elim::App(arg, icit));
            unfold(g, id, spine.into_vec())
        }
        Value::Neutral(head, mut spine) => {
            spine.push(Elim::App(arg, icit));
            Ok(Value::Neutral(head, spine))
        }
        _ => Err(ill_typed(g, "applying a non-function")),
    }
}

fn apply_spine(g: &Ev, mut value: Value, spine: &[Elim]) -> Result<Value> {
    for elim in spine {
        value = match elim {
            Elim::App(arg, icit) => apply_icit(g, value, arg.clone(), *icit)?,
            Elim::J { base, ends, .. } => match unfold_folded(g, force(g, value)?, false)? {
                Value::Refl => (**base).clone(),
                Value::Neutral(..) if matches!(ends, Some(e) if ends_equal(g, e)?) => {
                    (**base).clone()
                }
                Value::Neutral(head, mut spine) => {
                    spine.push(elim.clone());
                    Value::Neutral(head, spine)
                }
                _ => return Err(j_on_non_proof(g)),
            },
            Elim::Proj(d, i) => project(g, *d, *i, value)?,
        };
    }
    Ok(value)
}

/// `Cons (MkChar c byComputing) … Nil`, for the characters `chars`: what a compact
/// list means (docs/proposals/compact-text.md, "Expansion"), written out
/// from the prelude's constructors, independently of [`crate::chars`].
fn expand(g: &Ev, chars: &[char]) -> Result<Value> {
    let list = g
        .env
        .registry()
        .data(crate::registry::Builtin::List)
        .expect("a compact list needs `List`");
    let char = g
        .env
        .registry()
        .data(crate::registry::Builtin::Char)
        .expect("a compact list needs `Char`");
    let mut value = Value::Ctor(list, 0, Vec::new().into());
    for c in chars.iter().rev() {
        let code = nat(g, &u32::from(*c).into())?;
        let head = Value::Ctor(char, 0, vec![code, Value::Refl].into());
        value = Value::Ctor(list, 1, vec![head, value].into());
    }
    Ok(value)
}

/// `term` with every compact list replaced by its expansion, as constructor
/// terms: for comparing the machine's quotation, which keeps compact lists,
/// with this evaluator's, which never makes them.
pub fn expand_term(g: &Ev, term: &Term) -> Term {
    let go = |t: &Rc<Term>| Rc::new(expand_term(g, t));
    match term {
        Term::Chars(chars) => {
            let list = g
                .env
                .registry()
                .data(crate::registry::Builtin::List)
                .expect("a compact list needs `List`");
            let char = g
                .env
                .registry()
                .data(crate::registry::Builtin::Char)
                .expect("a compact list needs `Char`");
            let mut out = Term::Ctor(list, 0, Vec::new());
            for c in chars.as_slice().iter().rev() {
                let code = Term::Nat(Rc::new(u32::from(*c).into()));
                let head = Term::ctor(char, 0, vec![code, Term::Refl]);
                out = Term::ctor(list, 1, vec![head, out]);
            }
            out
        }
        Term::Var(_) | Term::Def(_) | Term::Nat(_) | Term::Sort(_) | Term::Refl | Term::Meta(_) => {
            term.clone()
        }
        Term::Data(d, args) => Term::Data(*d, args.iter().map(go).collect()),
        Term::Ctor(d, c, args) => Term::Ctor(*d, *c, args.iter().map(go).collect()),
        Term::Pi(x, i, a, b, pm) => Term::Pi(x.clone(), *i, go(a), go(b), *pm),
        Term::Lam(x, i, b, pm) => Term::Lam(x.clone(), *i, go(b), *pm),
        Term::App(f, a, i) => Term::App(go(f), go(a), *i),
        Term::Ann(e, t) => Term::Ann(go(e), go(t)),
        Term::Let(x, a, v, b, e, pm) => Term::Let(x.clone(), go(a), go(v), go(b), *e, *pm),
        Term::Case(ix, d, branches) => Term::Case(
            *ix,
            *d,
            branches
                .iter()
                .map(|b| Branch {
                    names: b.names.clone(),
                    body: b.body.as_ref().map(go),
                })
                .collect(),
        ),
        Term::NumCase(ix, arms, default) => Term::NumCase(
            *ix,
            arms.iter()
                .map(|a| crate::term::NumArm {
                    value: a.value.clone(),
                    body: go(&a.body),
                })
                .collect(),
            go(default),
        ),
        Term::Eq(ty, a, b) => Term::Eq(ty.as_ref().map(go), go(a), go(b)),
        Term::J(m, b, p, pm) => Term::J(go(m), go(b), go(p), *pm),
        Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t)),
        Term::Quot(form, args, e, pm) => Term::Quot(*form, args.iter().map(go).collect(), *e, *pm),
        Term::Loc(span, t) => Term::Loc(*span, go(t)),
    }
}

/// Replaces a solved metavariable at the head of `value` by its solution,
/// expands a compact list (which only a metavariable's solution, made by the
/// machine, can hold), and computes a glued call afresh. Only a value the
/// machine made holds a call: a cast's ends are evaluated glued whatever the
/// machine's mode (`value::eval_ends`), so a stuck cast it hands over, to be
/// read back or compared here, may carry one (SW-4693). Its definition
/// applied to its spine, evaluated here, is what it stands for; its
/// unfolding is never read, so nothing the machine computed is trusted.
pub fn force(g: &Ev, value: Value) -> Result<Value> {
    if let Value::Chars(chars) = &value {
        return expand(g, chars.as_slice());
    }
    if let Value::Call(id, spine, _) = &value {
        let call = apply_spine(g, eval(g, &[], &Term::Def(*id))?, spine)?;
        return force(g, call);
    }
    match &value {
        Value::Neutral(Head::Meta(m), spine) => match g.meta_solution(*m) {
            Some(solution) => {
                let applied = apply_spine(g, solution, spine)?;
                force(g, applied)
            }
            None => Ok(value),
        },
        _ => Ok(value),
    }
}

/// Definition `id` applied to `spine`: computed if it can be, counted by
/// [`count_calls`] if a count is running and the call computes.
fn unfold(g: &Ev, id: DefId, spine: Vec<Elim>) -> Result<Value> {
    if CALLS.with(|c| c.borrow().is_none()) {
        return unfold_uncounted(g, id, spine);
    }
    let def = g.def(id);
    let frozen = def.proof && !g.machine.erasure.program_running();
    let computes = def.arity > 0
        && def.arity == spine.len()
        && (def.body.is_some() || g.env.builtins().has_native(id))
        && !crate::value::hidden(g, id)
        && !frozen
        && !folds(g, id);
    let site = if computes && charging() {
        site_charge(id)
    } else {
        None
    };
    if let Some(SiteCharge::Copies(copies)) = &site {
        charge_copies(g, copies, &spine)?;
    }
    if computes
        && charging()
        && let Some(charge) = native_time(g, id, &spine)?
    {
        let charge = if site == Some(SiteCharge::InPlace) {
            1
        } else {
            charge
        };
        CALLS.with(|c| {
            if let Some(calls) = c.borrow_mut().as_mut() {
                *calls.entry(id).or_insert(0) += charge;
            }
        });
        IN_NATIVE.with(|n| n.set(true));
        let out = in_body(None, || unfold_uncounted(g, id, spine));
        end_native(true);
        return out;
    }
    let native = computes && count_call(g, id);
    let out = in_body(Some(g.def(id).span()), || unfold_uncounted(g, id, spine));
    end_native(native);
    out
}

fn unfold_uncounted(g: &Ev, id: DefId, spine: Vec<Elim>) -> Result<Value> {
    // Rule F: a proof definition is never computed while checking, written
    // apart from `value::frozen`.
    let frozen = g.def(id).proof && !g.machine.erasure.program_running();
    if crate::value::hidden(g, id) || frozen {
        return Ok(Value::Neutral(Head::Def(id), spine.into()));
    }
    if let Some(value) = crate::float::run(g, id, &spine, force)? {
        return Ok(value);
    }
    // A folded argument that computes to a number is read as that number,
    // by the native and by the case tree after it, as the machine does
    // (`value::unforced_number_arg`).
    let spine = match g.env.builtins().native(id).filter(|_| !plain()) {
        Some(op) if op.arity() == spine.len() => folded_numbers_read(g, op, spine)?,
        _ => spine,
    };
    if let Some(op) = g.env.builtins().native(id).filter(|_| !plain())
        && op.arity() == spine.len()
    {
        match native::run(g, id, op, &spine, force)? {
            Some(native::Outcome::Done(value)) => return Ok(value),
            Some(native::Outcome::Again(spine)) => return unfold_uncounted(g, id, spine),
            Some(native::Outcome::Succs(k, spine)) => {
                let rest = unfold_uncounted(g, id, spine)?;
                let (k2, base) = native::view_with(g, &rest, force)?;
                return Ok(native::from_view(k + k2, base));
            }
            Some(native::Outcome::TimesStuck { k, product }) => {
                let read = reread_sum(g, &product)?;
                return Ok(native::times_stuck(k, product, read));
            }
            Some(native::Outcome::AddStuck { k, m, n }) => {
                return native::add_stuck(g, id, k, m, n, force);
            }
            None => {}
        }
    }
    let def = g.def(id);
    if let Some(body) = def.body.as_ref().map(|body| counted_body(g, def, body))
        && def.arity == spine.len()
        && !folds(g, id)
    {
        let args: Option<Vec<Value>> = spine
            .iter()
            .map(|e| match e {
                Elim::App(v, _) => Some(v.clone()),
                Elim::J { .. } | Elim::Proj(..) => None,
            })
            .collect();
        if let Some(args) = args
            && let Some(value) = eval_tree(
                g,
                args,
                body.peel_lams(def.arity),
                folds_on_lift(g, id),
                crate::value::eta_held(g, id),
                Some(id),
                Vec::new(),
            )?
        {
            return Ok(value);
        }
        // Stuck: `Nat.add` stuck on its first argument may compute on its
        // second (R3 and R4, `nat_add.rs`).
        if let [Elim::App(m, _), Elim::App(n, _)] = &spine[..]
            && let Some((k, rest)) = crate::nat_add::stuck(g, id, m, n, force)?
        {
            return nat_from_view(g, k, Some(rest));
        }
    }
    Ok(Value::Neutral(Head::Def(id), spine.into()))
}

/// `spine`, the arguments of native `op`, with each folded call
/// ([`is_folded`]) that computes to a number replaced by that number,
/// looking at them in [`native::run`]'s order and stopping where it stops:
/// at an argument whose head is no number. A metavariable stops it too,
/// solved or not, as the machine leaves those to the native; but a glued
/// call is forced through to what it computes to, metavariables solved
/// included, as the machine forces one whose kept unfolding is a
/// metavariable solved since.
fn folded_numbers_read(g: &Ev, op: native::Native, mut spine: Vec<Elim>) -> Result<Vec<Elim>> {
    if !spine
        .iter()
        .all(|e| matches!(e, Elim::App(_, Icit::Explicit)))
    {
        return Ok(spine);
    }
    for elim in spine.iter_mut().take(op.arity()) {
        let Elim::App(arg, _) = elim else {
            unreachable!("checked above")
        };
        if matches!(arg, Value::Neutral(Head::Meta(_), _)) {
            break;
        }
        let head = force(g, arg.clone())?;
        if native::number_head(g, &head) {
            continue;
        }
        if !is_folded(g, &head) {
            break;
        }
        let unfolded = force(g, unfold_folded(g, head, false)?)?;
        if !native::number_head(g, &unfolded) {
            break;
        }
        *elim = Elim::App(unfolded, Icit::Explicit);
    }
    Ok(spine)
}

/// Definition `id`'s body, unless it's opaque and hidden now
/// ([`crate::value::hidden`]) or a proof, frozen (rule F).
fn seen<'a>(g: &Ev<'a>, id: DefId) -> Option<&'a Rc<Term>> {
    let frozen = g.def(id).proof && !g.machine.erasure.program_running();
    g.def(id)
        .body
        .as_ref()
        .filter(|_| !crate::value::hidden(g, id) && !frozen)
}

/// Whether a dictionary (`Def::fold`) stays folded when it has all its
/// arguments, except while a program runs. (A theorem is sealed outside a
/// program, [`crate::value::hidden`].)
fn folds(g: &Ev, id: DefId) -> bool {
    !plain() && g.def(id).fold && !g.machine.erasure.program_running()
}

/// Whether a definition with all its arguments stays folded when its case
/// tree reaches a `Quot.lift` on a quotient that isn't a `Quot.mk`, except
/// while a program runs.
fn folds_on_lift(g: &Ev, id: DefId) -> bool {
    !plain() && g.def(id).lift_leaf && !g.machine.erasure.program_running()
}

/// Whether `value` is a folded definition with all its arguments (or may
/// be, folded on a `Quot.lift`), or `k * x` left folded
/// (`native::folds_mul`).
fn is_folded(g: &Ev, value: &Value) -> bool {
    matches!(value, Value::Neutral(Head::Def(id), spine)
        if (folds(g, *id) || folds_on_lift(g, *id) || folds_mul(g, *id, spine))
            && spine.len() == g.def(*id).arity
            && seen(g, *id).is_some())
}

/// A dictionary left folded (or a definition folded on a
/// `Quot.lift`), unfolded (repeatedly) for a `case` or `J` to take it apart,
/// or a comparison; anything else as it is. A folded product
/// (`native::folds_mul`) is as rule E reads it, and not unfolded, but when
/// `comparing` it with what is no product by the same number: then it is
/// unfolded one step.
fn unfold_folded(g: &Ev, value: Value, comparing: bool) -> Result<Value> {
    let product = native::is_folded_mul(g, &value);
    if product && !comparing {
        return Ok(reread_sum(g, &value)?.unwrap_or(value));
    }
    if let Value::Neutral(Head::Def(id), spine) = &value
        && (folds(g, *id) || folds_on_lift(g, *id) || folds_mul(g, *id, spine))
        && spine.len() == g.def(*id).arity
        && let Some(body) = seen(g, *id).cloned()
    {
        let args: Option<Vec<Value>> = spine
            .iter()
            .map(|e| match e {
                Elim::App(v, _) => Some(v.clone()),
                Elim::J { .. } | Elim::Proj(..) => None,
            })
            .collect();
        if let Some(args) = args
            && let Some(next) = eval_tree(
                g,
                args,
                body.peel_lams(g.def(*id).arity),
                false,
                crate::value::eta_held(g, *id),
                Some(*id),
                Vec::new(),
            )?
        {
            let next = force(g, next)?;
            return match product {
                true => Ok(next),
                false => unfold_folded(g, next, false),
            };
        }
    }
    Ok(value)
}

/// A folded call applied to all its arguments and then eliminated further
/// by a `J` or an application (`bumpBy q 3`, for a `Quot.lift` returning a
/// function): the call unfolded, with the rest of the
/// spine applied to what it computes to, as the machine's conversion
/// compares it (`value::unfold_folded_head`). `None` if `value` isn't one,
/// or the call doesn't unfold.
fn unfold_folded_head(g: &Ev, value: &Value) -> Result<Option<Value>> {
    let Value::Neutral(Head::Def(id), spine) = value else {
        return Ok(None);
    };
    let arity = g.def(*id).arity;
    if spine.len() <= arity
        || !spine[arity..]
            .iter()
            .any(|e| matches!(e, Elim::J { .. } | Elim::App(..)))
        || !spine[..arity].iter().all(|e| matches!(e, Elim::App(..)))
        || !(folds(g, *id) || folds_on_lift(g, *id))
        || seen(g, *id).is_none()
    {
        return Ok(None);
    }
    let call = Value::Neutral(Head::Def(*id), spine[..arity].iter().cloned().collect());
    let unfolded = unfold_folded(g, call.clone(), false)?;
    if matches!((&call, &unfolded), (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2))
        if i1 == i2 && s1.ptr_eq(s2))
    {
        return Ok(None);
    }
    apply_spine(g, unfolded, &spine[arity..]).map(Some)
}

/// A `case`'s scrutinee with its head computed: folded calls unfolded, and
/// a stuck `m + n` read by R3 and R4 through a folded `n` (G2).
fn scrutinee(g: &Ev, value: Value) -> Result<Value> {
    let value = unfold_folded(g, force(g, value)?, false)?;
    Ok(match reread_sum(g, &value)? {
        Some(value) => unfold_folded(g, force(g, value)?, false)?,
        None => value,
    })
}

/// `nat_add::reread` with this evaluator's unfolding: a stuck `m + n` with
/// a folded call in `n`, as what R3 and R4 make of it.
fn reread_sum(g: &Ev, value: &Value) -> Result<Option<Value>> {
    // Without a record of the sums found to have nothing to read
    // (`nat_add::Unread`): this evaluator rereads a chain at each level.
    let unread = &mut crate::nat_add::Unread::default();
    crate::nat_add::reread(
        g,
        value,
        force,
        |x| {
            if !is_folded(g, x) {
                return Ok(None);
            }
            let x2 = unfold_folded(g, x.clone(), false)?;
            Ok(match (x, &x2) {
                (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2))
                    if i1 == i2 && s1.ptr_eq(s2) =>
                {
                    None
                }
                _ => Some(x2),
            })
        },
        unread,
    )
}

/// The number `value` is, as `k` plus what's unknown, a folded definition
/// taken apart first as `value.rs` does. Its own frame, so `eval_tree`'s
/// recursion keeps a small one.
#[inline(never)]
fn number_view(g: &Ev, value: &Value) -> Result<(num_bigint::BigUint, Option<Value>)> {
    let value = unfold_folded(g, force(g, value.clone())?, false)?;
    let (k, base) = native::view_with(g, &value, force)?;
    match base
        .as_ref()
        .map(|b| reread_sum(g, b))
        .transpose()?
        .flatten()
    {
        Some(base) => number_view(g, &native::from_view(k, Some(base))),
        None => Ok((k, base)),
    }
}

/// Where a variable of a case tree's environment past its definition's
/// parameters was bound: field `field` of constructor `ctor` of `d`, by the
/// `case` on the variable at level `scrutinee`, whose fields start at level
/// `first`.
#[derive(Clone, Copy)]
struct Bound {
    d: crate::term::DataId,
    scrutinee: usize,
    ctor: usize,
    field: usize,
    first: usize,
}

/// The case tree `term` run in `env`, which holds `def`'s parameters (if
/// `def` is given) and then the fields `bound` describes, one each.
fn eval_tree(
    g: &Ev,
    mut env: Vec<Value>,
    term: &Term,
    fold_lifts: bool,
    eta_held: bool,
    def: Option<DefId>,
    mut bound: Vec<Bound>,
) -> Result<Option<Value>> {
    // The tree's spans key the calls of the leaf reached, as `f.time`'s
    // tree keys them (`SiteCharge`); a body is entered with none.
    let mut term = term;
    while let Term::Loc(s, inner) = term {
        if counting() {
            SPAN.with(|c| c.set(Some(*s)));
        }
        term = inner;
    }
    match term {
        Term::Case(ix, d, branches) => {
            let (c, fields) = match scrutinee(g, env[env.len() - 1 - ix].clone())? {
                // Another type's constructor, from an ill-typed term the
                // elaborator ran (SW-2961), stays stuck, as in `value.rs`.
                Value::Ctor(d2, c, fields) if d2 == *d => (c, fields.to_vec()),
                // Record eta, rule 2: the only branch, with the fields
                // projected.
                n @ Value::Neutral(..) if eta_case(g, *d) && !eta_held => {
                    let k = g.data(*d).ctors[0].fields.len();
                    let fields = (0..k)
                        .map(|i| project(g, *d, i, n.clone()))
                        .collect::<Result<Vec<_>>>()?;
                    (0, fields)
                }
                other @ (Value::Nat(_) | Value::NatAdd(..)) if Some(*d) == g.env.builtins().nat => {
                    match native::split_value(&other) {
                        Some(split) => split,
                        None => return Ok(None),
                    }
                }
                // Rule S: into data, a proof of a proposition with one
                // constructor and only proof fields is that constructor, its
                // fields that proof's fields.
                n @ Value::Neutral(..) if rule_s(g, def, &bound, *d, &env, env.len() - 1 - ix)? => {
                    let k = g.data(*d).ctors[0].fields.len();
                    let fields = (0..k)
                        .map(|i| project(g, *d, i, n.clone()))
                        .collect::<Result<Vec<_>>>()?;
                    (0, fields)
                }
                _ => return Ok(None),
            };
            let Branch { body, .. } = &branches[c];
            let Some(body) = body else {
                return Ok(None);
            };
            if let [list] = &fields[..]
                && body.mentions(0)
            {
                charge_array_copy(g, *d, list)?;
            }
            let (scrutinee, first) = (env.len() - 1 - ix, env.len());
            bound.extend((0..fields.len()).map(|field| Bound {
                d: *d,
                scrutinee,
                ctor: c,
                field,
                first,
            }));
            env.extend(fields);
            eval_tree(g, env, body, fold_lifts, eta_held, def, bound)
        }
        Term::NumCase(ix, arms, default) => {
            let (k, base) = number_view(g, &env[env.len() - 1 - ix])?;
            let body = if base.is_none() {
                match arms.iter().find(|a| *a.value == k) {
                    Some(arm) => &arm.body,
                    None => default,
                }
            } else if arms.iter().all(|a| *a.value < k) {
                // `k + x` is at least `k`.
                default
            } else if let Some(Value::Neutral(Head::Var(_, apart, _), spine)) = &base
                && spine.is_empty()
                && arms.iter().all(|a| {
                    *a.value < k || apart.numbers(g).binary_search(&(&*a.value - &k)).is_ok()
                })
            {
                // `x` is a variable known not to be any arm's number less `k`.
                default
            } else {
                return Ok(None);
            };
            eval_tree(g, env, body, fold_lifts, eta_held, def, bound)
        }
        // A `Quot.lift` leaf counts as a case on its quotient: stuck, the
        // definition stays folded (`fold_lifts`: only one marked for it,
        // `folds_on_lift`).
        Term::Quot(QuotForm::Lift, args, _, _)
            if fold_lifts && args.len() == QuotForm::Lift.arity() =>
        {
            lift_leaf(g, &env, args)
        }
        // A constructor around `Quot.lift`s, the same, on each lift's
        // quotient (`value::next_wrapped_lift`).
        Term::Ctor(..) if fold_lifts && crate::value::next_wrapped_lift(g, term, 0).is_some() => {
            wrapped_lift_leaf(g, &env, term)
        }
        other => eval(g, &env, other).map(Some),
    }
}

/// Whether rule S takes the only branch of a `case` on a proof of `d` that
/// is the variable at `level` in `env`, in the case tree of `def`, where
/// `bound` says what binds each variable past `def`'s parameters: `d` is a
/// proposition with one constructor whose fields are all proofs, `def`'s
/// result is data, and, if `d` has indices, the variable's type
/// ([`type_at`]) has the indices the constructor's result has, its fields
/// read as the variable's projections.
fn rule_s(
    g: &Ev,
    def: Option<DefId>,
    bound: &[Bound],
    d: crate::term::DataId,
    env: &[Value],
    level: usize,
) -> Result<bool> {
    let Some(f) = def else {
        return Ok(false);
    };
    let data = g.data(d);
    if data.sort != Sort::Prop || data.ctors.len() != 1 || g.def(f).proof {
        return Ok(false);
    }
    let ctor = &data.ctors[0];
    if !ctor.field_sorts.iter().all(|s| *s == Sort::Prop) {
        return Ok(false);
    }
    if data.indices.is_empty() {
        return Ok(true);
    }
    let Some(Value::Data(d2, args)) = type_at(g, f, bound, env, level)? else {
        return Ok(false);
    };
    let n = data.params.len();
    if d2 != d || args.len() != n + ctor.result.len() {
        return Ok(false);
    }
    let mut ctor_env = args[..n].to_vec();
    for i in 0..ctor.fields.len() {
        ctor_env.push(project(g, d, i, env[level].clone())?);
    }
    for (k, index) in ctor.result.iter().enumerate() {
        let wanted = eval(g, &ctor_env, index)?;
        let depth = ENDS_DEPTH.with(|c| c.get());
        let level = ends_level(depth)?;
        ENDS_DEPTH.with(|c| c.set(depth + 1));
        let same = conv(g, level, &wanted, &args[n + k]);
        ENDS_DEPTH.with(|c| c.set(depth));
        if !same? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The type of the variable at `level` in `env`, in the case tree of `f`,
/// forced: a parameter's as `f`'s type gives it, over the parameters before
/// it; a field's as its constructor declares it, over the parameters of
/// the enclosing scrutinee's type and the fields before it. `None` if `f`'s
/// type doesn't compute to a function type that far.
fn type_at(
    g: &Ev,
    f: DefId,
    bound: &[Bound],
    env: &[Value],
    level: usize,
) -> Result<Option<Value>> {
    let arity = g.def(f).arity;
    if level >= arity {
        let b = bound[level - arity];
        let Some(Value::Data(d, args)) = type_at(g, f, bound, env, b.scrutinee)? else {
            return Ok(None);
        };
        let data = g.data(b.d);
        let n = data.params.len();
        if d != b.d || args.len() < n {
            return Ok(None);
        }
        let mut ctor_env = args[..n].to_vec();
        ctor_env.extend(env[b.first..b.first + b.field].iter().cloned());
        let ty = &data.ctors[b.ctor].fields[b.field].1;
        return Ok(Some(force(g, eval(g, &ctor_env, ty)?)?));
    }
    // The parameter's type in `f`'s telescope, over the ones before it, the
    // telescope computed so a type written through a definition is read as
    // what it unfolds to (SW-4796).
    let mut ty = eval(g, &[], g.def(f).ty())?;
    for arg in &env[..level] {
        let Value::Pi(_, _, _, rest, _) = force(g, ty)? else {
            return Ok(None);
        };
        ty = apply_closure(g, &rest, arg.clone())?;
    }
    let Value::Pi(_, _, domain, _, _) = force(g, ty)? else {
        return Ok(None);
    };
    Ok(Some(force(g, (*domain).clone())?))
}

/// A `Quot.lift` leaf of a case tree: `f a` on `Quot.mk a`, else stuck.
#[inline(never)]
fn lift_leaf(g: &Ev, env: &[Value], args: &[std::rc::Rc<Term>]) -> Result<Option<Value>> {
    Ok(lift(g, env, args)?.ok())
}

/// A wrapped `Quot.lift` leaf of a case tree: the constructor if every
/// lift's quotient is a `Quot.mk`, else stuck.
#[inline(never)]
fn wrapped_lift_leaf(g: &Ev, env: &[Value], leaf: &Term) -> Result<Option<Value>> {
    let Term::Ctor(_, _, fields) = leaf else {
        unreachable!("a wrapped lift leaf is a constructor")
    };
    let mut from = 0;
    while let Some(i) = crate::value::next_wrapped_lift(g, leaf, from) {
        let Term::Quot(QuotForm::Lift, args, _, _) = fields[i].strip_loc() else {
            unreachable!("checked by next_wrapped_lift")
        };
        let q = unfold_folded(g, force(g, eval(g, env, &args[5])?)?, false)?;
        if quot_mk_rep(&q).is_none() {
            return Ok(None);
        }
        from = i + 1;
    }
    eval(g, env, leaf).map(Some)
}

/// A quotient form applied to `args`. The one computation rule:
/// `Quot.lift f h (Quot.mk a)` is `f a`.
#[inline(never)]
fn eval_quot(
    g: &Ev,
    env: &[Value],
    form: QuotForm,
    args: &[std::rc::Rc<Term>],
    mark: ProofMark,
) -> Result<Value> {
    let eval_all = |args: &[std::rc::Rc<Term>]| -> Result<Vec<Value>> {
        args.iter().map(|a| eval(g, env, a)).collect()
    };
    if form == QuotForm::Lift && args.len() == QuotForm::Lift.arity() {
        return match lift(g, env, args)? {
            Ok(value) => Ok(value),
            Err(q) => {
                let mut values = eval_all(&args[..5])?;
                values.push(q);
                Ok(quot_value(QuotForm::Lift, values, mark))
            }
        };
    }
    Ok(quot_value(form, eval_all(args)?, mark))
}

/// `Quot.lift` applied to `args`: `f a` if the quotient is `Quot.mk a`, else
/// the quotient's value. Its own frame, so `eval`'s and `eval_tree`'s
/// recursion keep small ones (io.sw's long chain of prints recurses deeply).
#[inline(never)]
fn lift(
    g: &Ev,
    env: &[Value],
    args: &[std::rc::Rc<Term>],
) -> Result<std::result::Result<Value, Value>> {
    let q = unfold_folded(g, force(g, eval(g, env, &args[5])?)?, false)?;
    Ok(match quot_mk_rep(&q) {
        Some(a) => Ok(apply_icit(
            g,
            eval(g, env, &args[3])?,
            a.clone(),
            Icit::Explicit,
        )?),
        None => Err(q),
    })
}

/// Converts a value back into a term, with `level` variables in scope.
pub fn quote(g: &Ev, level: usize, value: &Value) -> Result<Term> {
    step()?;
    let _nest = Nest::enter()?;
    let q = |v: &Value| quote(g, level, v);
    Ok(match force(g, value.clone())? {
        Value::Sort(s) => Term::Sort(s),
        Value::Pi(x, i, a, b, mark) => Term::Pi(
            x.clone(),
            i,
            Rc::new(q(&a)?),
            Rc::new(quote(
                g,
                level + 1,
                &apply_closure(g, &b, Value::var_marked(level, mark))?,
            )?),
            mark,
        ),
        Value::Lam(x, i, b, mark) => Term::Lam(
            x.clone(),
            i,
            Rc::new(quote(
                g,
                level + 1,
                &apply_closure(g, &b, Value::var_marked(level, mark))?,
            )?),
            mark,
        ),
        Value::Data(d, args) => Term::Data(
            d,
            args.iter()
                .map(|a| q(a).map(Rc::new))
                .collect::<Result<_>>()?,
        ),
        Value::Ctor(d, c, args) => Term::Ctor(
            d,
            c,
            args.iter()
                .map(|a| q(a).map(Rc::new))
                .collect::<Result<_>>()?,
        ),
        Value::Nat(n) => Term::Nat(n),
        Value::Chars(_) => unreachable!("forcing expands compact lists"),
        Value::NatAdd(k, base) => native::nat_add_term(g, &k, q(&base)?),
        Value::Eq(ty, a, b) => Term::Eq(Some(Rc::new(q(&ty)?)), Rc::new(q(&a)?), Rc::new(q(&b)?)),
        Value::Refl => Term::Refl,
        Value::Neutral(head, spine) => {
            let (mut term, rest) = match head {
                // Checked in release builds too: past it, the index wraps
                // to one no context has, which a printer shows as some
                // other name rather than failing.
                Head::Var(l, _, _) => {
                    assert!(
                        l < level,
                        "internal error: variable at level {l} read back with {level} in scope: \
                         the caller is quoting outside the context the value was made in"
                    );
                    (Term::Var(level - 1 - l), &spine[..])
                }
                Head::Def(id) => (Term::Def(id), &spine[..]),
                Head::Meta(m) => (Term::Meta(m), &spine[..]),
                Head::Quot(form, mark) => quote_quot(g, level, form, mark, &spine)?,
            };
            for elim in rest {
                term = match elim {
                    Elim::App(v, i) => Term::app_icit(term, q(v)?, *i),
                    Elim::J {
                        motive,
                        base,
                        result,
                        ends,
                    } => {
                        let proof = match ends {
                            None => term,
                            Some(e) => Term::Ann(
                                Rc::new(term),
                                Rc::new(Term::Eq(
                                    Some(Rc::new(q(&e.ty)?)),
                                    Rc::new(q(&e.x)?),
                                    Rc::new(q(&e.y)?),
                                )),
                            ),
                        };
                        Term::J(
                            Rc::new(q(motive)?),
                            Rc::new(q(base)?),
                            Rc::new(proof),
                            *result,
                        )
                    }
                    Elim::Proj(d, i) => Term::Proj(*d, *i, Rc::new(term)),
                };
            }
            term
        }
        Value::Call(..) => unreachable!("the reference evaluator never glues"),
        Value::Resumption(_) => {
            panic!("internal error: a handler's resumption reached the checker")
        }
    })
}

/// A quotient form's own arguments, the first eliminations of `spine`,
/// quoted, as the form applied to them; and the eliminations after them,
/// which apply its result. Its own frame, as `lift` is.
#[inline(never)]
fn quote_quot<'s>(
    g: &Ev,
    level: usize,
    form: QuotForm,
    mark: ProofMark,
    spine: &'s [Elim],
) -> Result<(Term, &'s [Elim])> {
    let n = spine
        .iter()
        .take(form.arity())
        .take_while(|e| matches!(e, Elim::App(..)))
        .count();
    let args = spine[..n]
        .iter()
        .map(|e| match e {
            Elim::App(v, _) => quote(g, level, v).map(Rc::new),
            Elim::J { .. } | Elim::Proj(..) => unreachable!("counted applications"),
        })
        .collect::<Result<_>>()?;
    Ok((Term::Quot(form, args, false, mark), &spine[n..]))
}

thread_local! {
    /// Levels taken by the tests of casts' ends in progress ([`ends_equal`]).
    static ENDS_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many levels each test of ends in progress takes. The kernel hands
/// levels out compactly instead (`value::meet_in_evaluation`); fixed
/// ranges here make the differential tests compare two schemes, where a
/// fresh variable missed by one would show. Recursion stops this evaluator
/// long before a test goes this deep.
const LEVELS_PER_TEST: usize = 1 << 24;

/// The first fresh level of the test of ends `depth` tests deep, or no
/// answer (`E-RESOURCE`) past the top of the levels.
fn ends_level(depth: usize) -> Result<usize> {
    depth
        .checked_mul(LEVELS_PER_TEST)
        .and_then(|used| RESERVED_LEVELS.checked_add(used))
        .filter(|&level| {
            level
                .checked_add(LEVELS_PER_TEST)
                .is_some_and(|top| top <= LEVEL_CAP)
        })
        .ok_or(crate::budget::ResourceError::Nesting("comparison"))
}

/// The level after `k` fresh variables made from `level` by a comparison,
/// or no answer past the top of its range: [`RESERVED_LEVELS`] outside a
/// test, the next test's first level inside one.
fn fresh_past(level: usize, k: usize) -> Result<usize> {
    let used = ENDS_DEPTH.with(|d| d.get()).checked_mul(LEVELS_PER_TEST);
    let top = used.and_then(|used| RESERVED_LEVELS.checked_add(used));
    match (level.checked_add(k), top) {
        (Some(next), Some(top)) if next <= top && next <= LEVEL_CAP => Ok(next),
        _ => Err(crate::budget::ResourceError::Nesting("comparison")),
    }
}

/// Whether a cast's ends are equal (rule K). Evaluation has no count of the
/// variables in scope, so the comparison's fresh variables start far above
/// any context ([`RESERVED_LEVELS`]), each test in progress (one nested in
/// another's comparison) taking its own [`LEVELS_PER_TEST`] of them, so none
/// can be a free variable of the ends.
fn ends_equal(g: &Ev, ends: &Ends) -> Result<bool> {
    let depth = ENDS_DEPTH.with(|d| d.get());
    let level = ends_level(depth)?;
    ENDS_DEPTH.with(|d| d.set(depth + 1));
    let same = conv(g, level, &ends.x, &ends.y);
    ENDS_DEPTH.with(|d| d.set(depth));
    same
}

/// The first elimination in `spine` that is a cast carrying its ends: what
/// comes before it is its proof.
fn cast_at(spine: &[Elim]) -> Option<usize> {
    spine
        .iter()
        .position(|e| matches!(e, Elim::J { ends: Some(_), .. }))
}

/// Definitional equality (the recursive version `value::conv` was derived
/// from), with the same preconditions: `a` and `b` have the same type, as
/// two proofs are equal without being looked at (rule I); and `level` is
/// above every free variable of either, as fresh variables are made from
/// it.
pub fn conv(g: &Ev, level: usize, a: &Value, b: &Value) -> Result<bool> {
    conv_in(g, level, a, b)
}

/// [`conv`]. The shortcuts here are the folded calls, partially applied
/// definitions and hidden opaque calls, each compared by its spine; rules
/// K, S and F keep unfolding from reading a proof, so equal spines give
/// equal unfoldings.
fn conv_in(g: &Ev, level: usize, a: &Value, b: &Value) -> Result<bool> {
    step()?;
    let _nest = Nest::enter()?;
    // A call comes only from a value the machine made (a cast's ends,
    // [`force`]): compared as what the reference computes it to, never
    // quietly unequal to everything (SW-3941, SW-4693).
    // A solved metavariable at the head is compared as its solution, as in
    // the machine's conversion; there are none in the kernel's checking.
    let forced = |v: &Value| match v {
        Value::Call(..) => true,
        Value::Neutral(Head::Meta(m), _) => g.meta_solution(*m).is_some(),
        _ => false,
    };
    if forced(a) || forced(b) {
        return conv_in(g, level, &force(g, a.clone())?, &force(g, b.clone())?);
    }
    // Rule I: two proofs are equal, unlooked at. A proof against something
    // that is visibly data (not merely unmarked) means the caller broke the
    // precondition: in the kernel's own checking, an internal error.
    let (ma, mb) = (is_proof(g, a), is_proof(g, b));
    if ma == ProofMark::Proof && mb == ProofMark::Proof {
        return Ok(true);
    }
    if (ma == ProofMark::Proof && plainly_data(g, b))
        || (mb == ProofMark::Proof && plainly_data(g, a))
    {
        if g.machine.kernel.get() {
            panic!("internal error: the reference conversion compared a proof with data");
        }
        return Ok(false);
    }
    // Folded calls: the same one applied to equal arguments is equal;
    // otherwise they're compared unfolded.
    if is_folded(g, a) || is_folded(g, b) {
        if let (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2)) = (a, b)
            && i1 == i2
            && s1.len() == s2.len()
            && conv_spines(g, level, s1, s2)?
        {
            return Ok(true);
        }
        // Two products by one number differ where their `x`s do.
        if native::same_multiplier(g, a, b).is_some() {
            return Ok(false);
        }
        let a2 = unfold_folded(g, a.clone(), true)?;
        let b2 = unfold_folded(g, b.clone(), true)?;
        let moved = |x: &Value, y: &Value| match (x, y) {
            (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2)) => {
                !(i1 == i2 && s1.ptr_eq(s2))
            }
            _ => true,
        };
        if (is_folded(g, a) && moved(a, &a2)) || (is_folded(g, b) && moved(b, &b2)) {
            return conv_in(g, level, &a2, &b2);
        }
    }
    // A folded call with a `J` or an application after its arguments, as
    // in the machine's conversion: the same call's spines first, otherwise
    // unfolded with the rest applied.
    let head_a = unfold_folded_head(g, a)?;
    let head_b = unfold_folded_head(g, b)?;
    if head_a.is_some() || head_b.is_some() {
        if let (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2)) = (a, b)
            && i1 == i2
            && s1.len() == s2.len()
            && conv_spines(g, level, s1, s2)?
        {
            return Ok(true);
        }
        let a2 = head_a.unwrap_or_else(|| a.clone());
        let b2 = head_b.unwrap_or_else(|| b.clone());
        return conv_in(g, level, &a2, &b2);
    }
    // A sum stuck on its first argument, with a folded call in its second,
    // as what R3 and R4 make of it (G2).
    if let Some(a2) = reread_sum(g, a)? {
        return conv_in(g, level, &a2, b);
    }
    if let Some(b2) = reread_sum(g, b)? {
        return conv_in(g, level, a, &b2);
    }
    if matches!(a, Value::Chars(_)) || matches!(b, Value::Chars(_)) {
        return conv_in(g, level, &force(g, a.clone())?, &force(g, b.clone())?);
    }
    // A base left against a different count of `Succ`s is unequal unless
    // it's a folded call, compared unfolded as above (SW-2157).
    if native::nat_like(g, a) || native::nat_like(g, b) {
        return native::compare_with(
            g,
            a,
            b,
            |x, y| conv_in(g, level, x, y),
            |x, rest| {
                if let Some(x2) = reread_sum(g, x)? {
                    return conv_in(g, level, &x2, rest);
                }
                if let Some(x2) = unfold_folded_head(g, x)? {
                    return conv_in(g, level, &x2, rest);
                }
                if !is_folded(g, x) {
                    return Ok(false);
                }
                let x2 = unfold_folded(g, x.clone(), true)?;
                match (x, &x2) {
                    (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2))
                        if i1 == i2 && s1.ptr_eq(s2) =>
                    {
                        Ok(false)
                    }
                    _ => conv_in(g, level, &x2, rest),
                }
            },
            force,
        );
    }
    let fresh = |mark: ProofMark| Value::var_marked(level, mark);
    let apply = |c: &Closure, v: Value| apply_closure(g, c, v);
    Ok(match (a, b) {
        (Value::Sort(s), Value::Sort(t)) => s == t,
        (Value::Pi(_, i1, a1, b1, m1), Value::Pi(_, i2, a2, b2, m2)) => {
            let fresh = fresh(m1.or(*m2));
            i1 == i2
                && conv_in(g, level, a1, a2)?
                && conv_in(
                    g,
                    fresh_past(level, 1)?,
                    &apply(b1, fresh.clone())?,
                    &apply(b2, fresh)?,
                )?
        }
        (Value::Lam(_, _, b1, m1), Value::Lam(_, _, b2, m2)) => {
            let fresh = fresh(m1.or(*m2));
            conv_in(
                g,
                fresh_past(level, 1)?,
                &apply(b1, fresh.clone())?,
                &apply(b2, fresh)?,
            )?
        }
        // Calls were computed above, so `other` is a function only if it's
        // stuck; anything else is different (`value::may_be_function`).
        (Value::Lam(..), other) | (other, Value::Lam(..)) if !may_apply(other) => false,
        (Value::Lam(_, i, b, mark), other) | (other, Value::Lam(_, i, b, mark)) => {
            let fresh = fresh(*mark);
            conv_in(
                g,
                fresh_past(level, 1)?,
                &apply(b, fresh.clone())?,
                &apply_icit(g, other.clone(), fresh, *i)?,
            )?
        }
        // Proof parameters and proof fields aren't compared.
        (Value::Data(d1, a1), Value::Data(d2, a2)) => {
            let proof = |k| crate::value::proof_param(g, *d1, k);
            d1 == d2 && all_conv_but(g, level, a1, a2, proof)?
        }
        (Value::Ctor(d1, c1, a1), Value::Ctor(d2, c2, a2)) => {
            d1 == d2 && c1 == c2 && {
                let proof = |k| crate::value::proof_field(g, *d1, *c1, k);
                all_conv_but(g, level, a1, a2, proof)?
            }
        }
        (Value::Eq(t1, x1, y1), Value::Eq(t2, x2, y2)) => {
            conv_in(g, level, t1, t2)? && conv_in(g, level, x1, x2)? && conv_in(g, level, y1, y2)?
        }
        (Value::Refl, Value::Refl) => true,
        // Two stuck casts: by their ends' type, their ends, motive and base,
        // then what is applied to them; never by their proofs (the audit's
        // finding B), which prove the same equation once the ends agree.
        (Value::Neutral(_, s1), Value::Neutral(_, s2))
            if cast_at(s1).is_some() && cast_at(s2).is_some() =>
        {
            let (i, j) = (cast_at(s1).unwrap(), cast_at(s2).unwrap());
            let (
                Elim::J {
                    motive: m1,
                    base: b1,
                    ends: Some(e1),
                    ..
                },
                Elim::J {
                    motive: m2,
                    base: b2,
                    ends: Some(e2),
                    ..
                },
            ) = (&s1[i], &s2[j])
            else {
                unreachable!("found by cast_at")
            };
            s1.len() - i == s2.len() - j
                && conv_in(g, level, &e1.ty, &e2.ty)?
                && conv_in(g, level, &e1.x, &e2.x)?
                && conv_in(g, level, &e1.y, &e2.y)?
                && conv_in(g, level, m1, m2)?
                && conv_in(g, level, b1, b2)?
                && conv_spines(g, level, &s1[i + 1..], &s2[j + 1..])?
        }
        // Two calls stuck on a `case`: by their case trees. For two calls of
        // one definition, equal arguments are enough, but different ones
        // aren't a difference (G6, docs/core.md).
        (Value::Neutral(Head::Def(i1), s1), Value::Neutral(Head::Def(i2), s2))
            if crate::value::opens_by_tree(g, a) && crate::value::opens_by_tree(g, b) =>
        {
            // Pairs already found equal, or different, in the outermost
            // tree comparison get the same answer again (SW-395, SW-2269):
            // without this, a chain of helpers each calling the next in two
            // branches takes 2^n comparisons here too, and so do nested
            // calls of one definition that differ, whose arguments and then
            // scrutinees compare the same inner pair. Nothing is solved
            // here, so "different" lasts as "equal" does. Looked up by the
            // quoted pair, printed: its own key, not the machine's
            // `identical`.
            let open = OpenTrees::enter();
            let key = match call_pair_key(g, level, a, b)? {
                Some(key) => key,
                // Too big to print: compared without a record.
                None => {
                    return Ok((i1 == i2 && conv_spines(g, level, s1, s2)?)
                        || same_trees(g, level, tree_of(g, a), tree_of(g, b))?);
                }
            };
            if let Some(same) = open.known(&key) {
                same
            } else {
                let same = (i1 == i2 && conv_spines(g, level, s1, s2)?)
                    || same_trees(g, level, tree_of(g, a), tree_of(g, b))?;
                open.record(key, same);
                same
            }
        }
        // Record eta, rule 1: a constructor against an unknown, field by
        // field against its projections.
        (Value::Ctor(d, 0, fs), n @ Value::Neutral(..))
        | (n @ Value::Neutral(..), Value::Ctor(d, 0, fs))
            if g.env
                .get_data(crate::term::DataId(d.0))
                .is_some_and(|data| data.eta()) =>
        {
            for (k, x) in fs.iter().enumerate() {
                let proof = crate::value::proof_field(g, *d, 0, k);
                if !proof && !conv_in(g, level, x, &project(g, *d, k, n.clone())?)? {
                    return Ok(false);
                }
            }
            true
        }
        (Value::Neutral(h1, s1), Value::Neutral(h2, s2)) => {
            // A partially applied definition, a hidden opaque call, or a
            // call of a member of the group being checked could still unfold
            // (applied to more, where it's transparent, or once the group is
            // admitted): its spine is compared as any is, which agrees with
            // unfolding since nothing unfolding does reads a proof.
            (h1 == h2 && s1.len() == s2.len() && conv_spines(g, level, s1, s2)?)
                || eta(g, level, a, b)?
        }
        _ => eta(g, level, a, b)?,
    })
}

/// A pair of calls compared by their trees: the level and the two, quoted
/// (marks included, so a level reused under binders of different types
/// isn't the same pair).
type CallPair = (usize, String, String);

/// Steps the printed key of a pair of calls may take to build ([`CallPair`]).
/// A stuck call can have a normal form exponentially larger than the call
/// (64 unrolled steps of Newton's square root, each using the last guess
/// four times, make a tree of about 4^64 nodes), and printing it to
/// look the pair up costs more than the comparison it would save; such a
/// pair is compared without a record (SW-4265).
const KEY_STEPS: u64 = 20_000;

/// The key under which a pair of calls' result is remembered, or `None` if
/// printing the pair takes more than [`KEY_STEPS`]. The steps it takes count
/// against the thread's budget, if it has one; the budget running out is
/// still an error.
fn call_pair_key(g: &Ev, level: usize, a: &Value, b: &Value) -> Result<Option<CallPair>> {
    let outer = STEPS.with(|s| s.get());
    let allowed = outer.map_or(KEY_STEPS, |left| left.min(KEY_STEPS));
    STEPS.with(|s| s.set(Some(allowed)));
    let key = quote(g, level, a)
        .and_then(|a| quote(g, level, b).map(|b| (a, b)))
        .map(|(a, b)| (level, format!("{a:?}"), format!("{b:?}")));
    let left = STEPS.with(|s| s.get()).unwrap_or(0);
    STEPS.with(|s| s.set(outer.map(|o| o - (allowed - left))));
    match key {
        Ok(key) => Ok(Some(key)),
        Err(crate::budget::ResourceError::Work) if outer.is_none_or(|o| o > KEY_STEPS) => Ok(None),
        Err(e) => Err(e),
    }
}

thread_local! {
    /// How many tree comparisons are open, and the pairs of calls found
    /// equal or different since the outermost one started.
    static KNOWN_CALLS: std::cell::RefCell<(usize, crate::collections::HashMap<CallPair, bool>)> =
        std::cell::RefCell::new((0, crate::collections::HashMap::default()));
}

/// One open tree comparison; the record is dropped with the outermost.
struct OpenTrees;

impl OpenTrees {
    fn enter() -> OpenTrees {
        KNOWN_CALLS.with(|m| m.borrow_mut().0 += 1);
        OpenTrees
    }

    fn known(&self, pair: &CallPair) -> Option<bool> {
        KNOWN_CALLS.with(|m| m.borrow().1.get(pair).copied())
    }

    fn record(&self, pair: CallPair, same: bool) {
        KNOWN_CALLS.with(|m| m.borrow_mut().1.insert(pair, same));
    }
}

impl Drop for OpenTrees {
    fn drop(&mut self) {
        KNOWN_CALLS.with(|m| {
            let mut m = m.borrow_mut();
            m.0 -= 1;
            if m.0 == 0 {
                m.1.clear();
            }
        });
    }
}

/// A case tree in its environment, with [`crate::value::eta_held`] of the
/// definition it belongs to.
struct Tree {
    term: Rc<Term>,
    env: Vec<Value>,
    held: bool,
}

/// A stuck call's case tree and arguments.
fn tree_of(g: &Ev, value: &Value) -> Tree {
    let Value::Neutral(Head::Def(id), spine) = value else {
        unreachable!()
    };
    let def = g.def(*id);
    let args = spine
        .iter()
        .map(|e| match e {
            Elim::App(v, _) => v.clone(),
            Elim::J { .. } | Elim::Proj(..) => unreachable!(),
        })
        .collect();
    Tree {
        term: Term::peel_lams_rc(def.body().expect("a body"), def.arity),
        env: args,
        held: crate::value::eta_held(g, *id),
    }
}

/// Two case trees in their environments: both stuck on equal scrutinees with
/// equal branches (fields as fresh variables), or both leaves with equal
/// values. A constructor scrutinee takes its branch first.
fn same_trees(g: &Ev, level: usize, mut a: Tree, mut b: Tree) -> Result<bool> {
    // Steps a tree along constructor scrutinees, and by rule 2 unless its
    // definition is held, as `eval_tree` does; `None` if it reaches anything
    // but a stuck `Case` or a leaf.
    let settle = |tree: &mut Tree| -> Result<Option<(Rc<Term>, Option<Value>)>> {
        let mut t = tree.term.clone();
        let (e, held) = (&mut tree.env, tree.held);
        loop {
            match t.strip_loc() {
                Term::Case(ix, d, branches) => {
                    // Rule E: the scrutinee's head, a folded call unfolded
                    // and a number split, as `eval_tree` takes it (G1, G3).
                    let s = unfold_folded(g, force(g, e[e.len() - 1 - ix].clone())?, false)?;
                    let split = match &s {
                        Value::Ctor(d2, c, fields) if d2 == d => Some((*c, fields.to_vec())),
                        Value::Nat(_) | Value::NatAdd(..) if Some(*d) == g.env.builtins().nat => {
                            native::split_value(&s)
                        }
                        _ => None,
                    };
                    if let Some((c, fields)) = split {
                        match &branches[c].body {
                            Some(body) => {
                                e.extend(fields);
                                t = body.clone();
                            }
                            None => return Ok(None),
                        }
                        continue;
                    }
                    match &s {
                        Value::Neutral(..) if !is_folded(g, &s) && !held && eta_case(g, *d) => {
                            match &branches[0].body {
                                Some(body) => {
                                    let k = g.data(*d).ctors[0].fields.len();
                                    for i in 0..k {
                                        e.push(project(g, *d, i, s.clone())?);
                                    }
                                    t = body.clone();
                                }
                                None => return Ok(None),
                            }
                        }
                        Value::Neutral(..) if !is_folded(g, &s) => return Ok(Some((t, Some(s)))),
                        _ => return Ok(None),
                    }
                }
                Term::NumCase(..) => return Ok(None),
                _ => return Ok(Some((t, None))),
            }
        }
    };
    let (Some((t1, s1)), Some((t2, s2))) = (settle(&mut a)?, settle(&mut b)?) else {
        return Ok(false);
    };
    let (e1, e2) = (a.env, b.env);
    match (s1, s2) {
        (None, None) => conv_in(g, level, &eval(g, &e1, &t1)?, &eval(g, &e2, &t2)?),
        (Some(s1), Some(s2)) => {
            let (Term::Case(_, d1, b1), Term::Case(_, d2, b2)) = (t1.strip_loc(), t2.strip_loc())
            else {
                unreachable!()
            };
            if d1 != d2 || b1.len() != b2.len() {
                return Ok(false);
            }
            // Never computes, whatever the scrutinees: equal.
            if b1.iter().chain(b2.iter()).all(|b| b.body.is_none()) {
                return Ok(true);
            }
            // Proofs of a proposition needn't prove the same statement
            // here (two definitions' scrutinees): not compared, as each
            // call is its branch whenever its scrutinee exists.
            if g.data(*d1).sort != crate::term::Sort::Prop && !conv_in(g, level, &s1, &s2)? {
                return Ok(false);
            }
            for (c, (x, y)) in b1.iter().zip(b2.iter()).enumerate() {
                match (&x.body, &y.body) {
                    (None, None) => {}
                    (Some(x), Some(y)) => {
                        let ctor = &g.data(*d1).ctors[c];
                        let next = fresh_past(level, ctor.fields.len())?;
                        let fresh: Vec<Value> = (0..ctor.fields.len())
                            .map(|i| {
                                let mark = ctor
                                    .field_sorts
                                    .get(i)
                                    .map_or(ProofMark::Unknown, |s| ProofMark::of_sort(*s));
                                Value::var_marked(level + i, mark)
                            })
                            .collect();
                        let mut f1 = e1.clone();
                        let mut f2 = e2.clone();
                        f1.extend(fresh.iter().cloned());
                        f2.extend(fresh);
                        let x = Tree {
                            term: x.clone(),
                            env: f1,
                            held: a.held,
                        };
                        let y = Tree {
                            term: y.clone(),
                            env: f2,
                            held: b.held,
                        };
                        if !same_trees(g, next, x, y)? {
                            return Ok(false);
                        }
                    }
                    _ => return Ok(false),
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Whether `xs` and `ys` are equal at every position `skip` doesn't name.
fn all_conv_but(
    g: &Ev,
    level: usize,
    xs: &[Value],
    ys: &[Value],
    skip: impl Fn(usize) -> bool,
) -> Result<bool> {
    if xs.len() != ys.len() {
        return Ok(false);
    }
    for (k, (x, y)) in xs.iter().zip(ys).enumerate() {
        if !skip(k) && !conv_in(g, level, x, y)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Two spines, compared pair by pair; proof arguments by rule I.
fn conv_spines(g: &Ev, level: usize, s1: &[Elim], s2: &[Elim]) -> Result<bool> {
    for pair in s1.iter().zip(s2) {
        let same = match pair {
            (Elim::App(x, _), Elim::App(y, _)) => conv_in(g, level, x, y)?,
            (Elim::Proj(d1, i1), Elim::Proj(d2, i2)) => d1 == d2 && i1 == i2,
            (
                Elim::J {
                    motive: m1,
                    base: b1,
                    ..
                },
                Elim::J {
                    motive: m2,
                    base: b2,
                    ..
                },
            ) => conv_in(g, level, m1, m2)? && conv_in(g, level, b1, b2)?,
            _ => false,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Eta for partially applied definitions: both sides applied to a fresh
/// variable. A definition whose body isn't [`seen`] (a theorem, or a hidden
/// opaque definition) offers no parameters: its body's lambdas are its own.
/// A side that can't be applied ([`may_apply`]) makes them different.
fn eta(g: &Ev, level: usize, a: &Value, b: &Value) -> Result<bool> {
    if !may_apply(a) || !may_apply(b) {
        return Ok(false);
    }
    let next = |v: &Value| -> Option<(Icit, ProofMark)> {
        let Value::Neutral(Head::Def(id), spine) = v else {
            return None;
        };
        let def = g.def(*id);
        let body = seen(g, *id)?;
        if spine.len() >= def.arity {
            return None;
        }
        match body.peel_lams(spine.len()) {
            Term::Lam(_, icit, _, mark) => Some((*icit, *mark)),
            _ => None,
        }
    };
    let Some((icit, mark)) = next(a).or_else(|| next(b)) else {
        return Ok(false);
    };
    let fresh = Value::var_marked(level, mark);
    conv_in(
        g,
        fresh_past(level, 1)?,
        &apply_icit(g, a.clone(), fresh.clone(), icit)?,
        &apply_icit(g, b.clone(), fresh, icit)?,
    )
}

/// Whether [`apply_icit`] can apply `value`: a lambda or a stuck term (calls
/// are computed before conversion looks at a value). Nothing else is a
/// function, so a function compared with it is different (SW-6936).
fn may_apply(value: &Value) -> bool {
    matches!(value, Value::Lam(..) | Value::Neutral(..))
}

/// Whether `value` is plainly not a proof: a type, a number, or a
/// constructor of a data type in `Type`. Unmarked variables and stuck
/// computations aren't counted (the audit's condition C).
fn plainly_data(g: &Ev, value: &Value) -> bool {
    match value {
        Value::Sort(_) | Value::Pi(..) | Value::Data(..) | Value::Eq(..) => true,
        Value::Nat(_) | Value::NatAdd(..) | Value::Chars(_) => true,
        Value::Ctor(d, ..) => g.data(*d).sort != crate::term::Sort::Prop,
        _ => false,
    }
}

/// Whether `value` is a proof, by the marks: written apart from
/// [`crate::value::is_proof`], which it must agree with (docs/core.md,
/// "Proof marks"). Forces nothing.
pub fn is_proof(g: &Ev, value: &Value) -> ProofMark {
    // The innermost elimination that isn't an application decides; with
    // none, the head. Applications keep a proof a proof (impredicativity).
    let (head_mark, spine) = match value {
        Value::Neutral(head, spine) => (
            match head {
                Head::Var(_, _, mark) | Head::Quot(_, mark) => *mark,
                Head::Def(id) => ProofMark::from_bool(g.def(*id).proof()),
                Head::Meta(_) => ProofMark::Unknown,
            },
            spine,
        ),
        Value::Call(id, spine, _) => (ProofMark::from_bool(g.def(*id).proof()), spine),
        Value::Ctor(d, ..) => return ProofMark::from_bool(g.data(*d).sort() == Sort::Prop),
        Value::Refl => return ProofMark::Proof,
        Value::Lam(..) | Value::Resumption(_) => return ProofMark::Unknown,
        _ => return ProofMark::NotProof,
    };
    let mut mark = head_mark;
    for elim in spine.iter() {
        match elim {
            Elim::App(..) => {}
            Elim::J { result, .. } => mark = *result,
            Elim::Proj(d, i) => {
                mark = match g
                    .data(*d)
                    .ctors()
                    .first()
                    .and_then(|c| c.field_sorts.get(*i))
                {
                    Some(sort) => ProofMark::from_bool(*sort == Sort::Prop),
                    None => ProofMark::Unknown,
                }
            }
        }
    }
    mark
}

/// Checks the proof marks of the definitions `ids`, as installed, and
/// panics on one that's wrong or missing (docs/core.md, "Proof marks").
/// Written apart from the kernel's derivation (`check::settle_mark`,
/// `check::prop_mark`): every mark in a type or body is decided; each
/// function type's binder mark is its domain's sort, worked out again by
/// checking the domain; each parameter's lambda has its function type's
/// binder mark; `J`'s second binder is a proof; `Quot.ind` and
/// `Quot.sound` are proofs, `Quot` and `Quot.mk` aren't; and the
/// definition's own mark is its type's sort, from checking the type whole
/// (not peeling its binders, as the kernel's derivation does).
///
/// A parameter's binder may come from a type that computes to a function
/// type (`def f: Reader`): those are found by forcing, with the kernel's
/// budgeted evaluator, only as far as the body has lambdas, as the kernel did
/// to check them. Running out of resources there refuses the group with the
/// error returned, rather than leaving its lambdas unchecked.
pub fn validate_marks(
    g: &Ev,
    ids: &[DefId],
) -> std::result::Result<(), stitchwort_syntax::Diagnostic> {
    for id in ids {
        let def = g.def(*id);
        let name = def.name();
        let mut cx = crate::check::Ctx::new(g, def.span);
        // Glued, under no transparency, as `declare_def` checks a
        // signature: unglued, a type mentioning a call that doubles at each
        // level (`Wrap (grow 44 leaf)`) is unfolded when two copies of it
        // are compared, which only the step limit ends (SW-6578, SW-1779).
        let sorted = {
            let _set = g.machine.transparent.set(Default::default());
            let glued = g.machine.glue.replace(true);
            let sorted = crate::check::check_type(&mut cx, &def.ty);
            g.machine.glue.set(glued);
            sorted
        };
        let Ok((_, sort)) = sorted else {
            continue; // out of resources: no answer, as the kernel would give
        };
        assert!(
            def.proof() == (sort == Sort::Prop),
            "internal error: `{name}` is marked {}a proof, but its type's sort is {sort:?}",
            if def.proof() { "" } else { "not " }
        );
        // The binders are bound, and the rest of the type computed, as the
        // kernel's checking of the body bound and forced them: under the
        // definition's own transparency set, with gluing on (`admit_group`),
        // so a closed call the kernel left glued in a domain is not
        // computed here either. The computed walk gets a budget of its own.
        let _set = g.machine.transparent.set(def.transparent.clone());
        let glued = g.machine.glue.replace(true);
        let mut binders = Vec::new();
        let walked = match validate_pi_marks(&mut cx, &def.ty, def.arity, &mut binders) {
            Ok(Some(rest)) => Some(g.machine.budget.aside(g.machine.budget.limits(), || {
                validate_computed_marks(g, &mut cx, &rest, def.arity, &mut binders)
            })),
            Ok(None) => Some(Ok(())),
            // Running out skips the re-check, as before; any other error
            // means the kernel admitted a type its own checker can't read.
            Err(e) if e.is_resource() => None,
            Err(e) => panic!(
                "internal error: re-checking the proof marks of `{name}`'s parameters off its \
                 written type failed: [{}] {}",
                e.code, e.message
            ),
        };
        g.machine.glue.set(glued);
        match walked {
            None => continue,
            Some(Ok(())) => {}
            // Running out leaves the lambdas unchecked, so the group is
            // refused; any other error means the kernel admitted a body
            // whose type the same evaluation can't read.
            Some(Err(e)) if e.is_resource() => {
                return Err(e.with_note(format!(
                    "it ran out while the reference build re-checked the proof marks of \
                     `{name}`'s parameters, reading them off its type computed"
                )));
            }
            Some(Err(e)) => panic!(
                "internal error: re-checking the proof marks of `{name}`'s parameters off its \
                 type computed failed: [{}] {}",
                e.code, e.message
            ),
        }
        if let Some(body) = &def.body {
            let mut t = body.strip_loc();
            for (k, expected) in binders.iter().enumerate().take(def.arity) {
                let Term::Lam(_, _, inner, mark) = t else {
                    break;
                };
                assert!(
                    mark == expected,
                    "internal error: parameter {k} of `{name}` is marked {mark:?}, but its type's \
                     binder is {expected:?}"
                );
                t = inner.strip_loc();
            }
            validate_local_marks(body, name);
        }
        validate_local_marks(&def.ty, name);
    }
    Ok(())
}

/// The function types along `ty`'s spine of codomains, as written: each
/// binder's mark against its domain's sort, checked again. Collects the
/// marks in order. If the spine stops at a type that isn't written as a
/// function type before `arity` binders, that type is returned, with the
/// binders before it left bound in `cx`, for [`validate_computed_marks`].
fn validate_pi_marks(
    cx: &mut crate::check::Ctx,
    ty: &Term,
    arity: usize,
    marks: &mut Vec<ProofMark>,
) -> std::result::Result<Option<Term>, stitchwort_syntax::Diagnostic> {
    let Term::Pi(x, _, dom, cod, mark) = ty.strip_loc() else {
        // Only as far as the lambdas go: the result type past them is
        // never forced, so a type that computes slowly, or one that the
        // kernel left to compute lazily, costs nothing here.
        return if marks.len() < arity {
            Ok(Some(ty.clone()))
        } else {
            Ok(None)
        };
    };
    let (_, sort) = crate::check::check_type(cx, dom)?;
    let derived = ProofMark::from_bool(sort == Sort::Prop);
    assert!(
        *mark == derived,
        "internal error: binder `{x}` is marked {mark:?}, but its type's sort is {sort:?}"
    );
    marks.push(*mark);
    let dom_value = cx.eval(dom)?;
    cx.bind(x.clone(), dom_value, *mark);
    let result = validate_pi_marks(cx, cod, arity, marks);
    if !matches!(result, Ok(Some(_))) {
        cx.unbind(1);
    }
    result
}

/// [`validate_pi_marks`] past the written spine: `rest`, the rest of the
/// type, evaluated and forced to a function type for each lambda left
/// (weak-head, with the kernel's evaluator: `value::force` takes budgeted
/// steps and keeps to the operation's stack, where the reference
/// evaluator's normal form has no bound), and each binder's mark checked
/// against its domain's sort. The kernel checked each of those lambdas
/// against the type forced to a function type, under the same transparency
/// set, so one that doesn't force to one is an internal error.
fn validate_computed_marks(
    g: &Ev,
    cx: &mut crate::check::Ctx,
    rest: &Term,
    arity: usize,
    marks: &mut Vec<ProofMark>,
) -> std::result::Result<(), stitchwort_syntax::Diagnostic> {
    let mut ty = cx.eval(rest)?;
    while marks.len() < arity {
        let Value::Pi(x, _, dom, cod, mark) = crate::value::force(g, ty)? else {
            panic!(
                "internal error: a definition has {arity} parameters, but its type computes to \
                 only {} function types",
                marks.len()
            );
        };
        let sort = crate::check::sort_of(cx, &dom)?;
        let derived = ProofMark::from_bool(sort == Sort::Prop);
        assert!(
            mark == derived,
            "internal error: binder `{x}` of a computed function type is marked {mark:?}, but its \
             type's sort is {sort:?}"
        );
        marks.push(mark);
        let var = Value::var_marked(cx.level(), mark);
        cx.bind(x.clone(), (*dom).clone(), mark);
        ty = cod.apply(g, var)?;
    }
    Ok(())
}

/// Every mark in `term` decided, and the ones fixed by their form right.
fn validate_local_marks(term: &Term, name: &str) {
    for (t, _) in term.subterms() {
        let (mark, what) = match t {
            Term::Pi(.., m) => (*m, "function type"),
            Term::Lam(.., m) => (*m, "lambda"),
            Term::Let(.., m) => (*m, "`let`"),
            Term::J(motive, _, _, m) => {
                if let Term::Lam(_, _, inner, _) = motive.strip_loc()
                    && let Term::Lam(_, _, _, p) = inner.strip_loc()
                {
                    assert!(
                        *p == ProofMark::Proof,
                        "internal error: in `{name}`, a `J` motive's proof binder is marked {p:?}"
                    );
                }
                (*m, "`J`")
            }
            Term::Quot(form, _, _, m) => {
                let fixed = match form {
                    QuotForm::Ind | QuotForm::Sound => Some(ProofMark::Proof),
                    QuotForm::Type | QuotForm::Mk => Some(ProofMark::NotProof),
                    QuotForm::Lift => None,
                };
                assert!(
                    fixed.is_none_or(|f| f == *m),
                    "internal error: in `{name}`, `{}` is marked {m:?}",
                    form.name()
                );
                (*m, "quotient form")
            }
            _ => continue,
        };
        assert!(
            mark != ProofMark::Unknown,
            "internal error: in `{name}`, a checked {what} has no proof mark"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Reading back a variable from outside the context, `level - 1 - l` with
    /// `l ≥ level`, would wrap to an index no context has: a caller quoting in
    /// the wrong context. It is an internal error in every build, as in
    /// `value.rs`'s quote (SW-3593).
    #[test]
    #[should_panic(expected = "variable at level 0 read back with 0 in scope")]
    fn a_variable_outside_the_context_does_not_read_back() {
        let g = crate::globals::Kernel::default();
        let _ = quote(&g.ev(), 0, &Value::var(0));
    }
}
