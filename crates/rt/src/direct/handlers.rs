//! Handler removal, stage 1 (docs/proposals/handler-removal.md §2; SW-7250):
//! code run under a state handler in view, compiled as plain code.
//!
//! A *convention* is a handler at the closed row whose clauses each resume
//! last (Tail) or never (Abort), seen at a *handle site*:
//!
//! ```text
//! let h = %EffectRunPure(%EffectFoldStateComp(ret, dispatch, c))
//! apply h(s0)
//! ```
//!
//! (fusion's state handler, for one written for a closed row, as
//! `Parse.runFrom` is) or the same with `%EffectFoldState(ret, dispatch, c)`
//! for `h` (one written for any row, as `State.run` is, used at the empty
//! row), with `ret` and `dispatch` lambdas that capture nothing. It is
//! identified by its two lambdas, so every inlined copy of one library
//! handler shares one convention and one set of twins.
//!
//! **Beside operations that never resume** (SW-7580). A handler at a row
//! whose other operations are all final (`{Fail}`, or a user's own whose
//! answer has no values) is lowered to the first form too, with a
//! computation for its answer ([`crate::final_rows`]): each of the other
//! abilities' operations is one more clause that never resumes, whose
//! result performs it again outside ([`ends_the_run`]). So nothing below
//! treats it differently, except that code of a smaller row meets the
//! handler through a signature map. A [`View`] is a convention seen through
//! one ([`maps`]); a twin is made for a function and a view, and what it
//! raises is named as the handler's own row has it.
//!
//! **A catch inside** (SW-7581; docs/proposals/open-row-handlers.md §2.2).
//! An inner handler of another ability none of whose clauses resumes, and
//! which passes every other operation on (`Fail.toResult` inside `State`
//! code, or a program's own), doesn't change what the convention's handler
//! sees: its operations go by, and one of the catch's own ends the code
//! under it there, since no clause continues it. So the code under it is
//! direct code that may also raise the catch's operations, and the catch is
//! a match on its result ([`T::caught`]). The state in a `Raised` is the
//! state at that operation, and the catch's clause goes on from it: the
//! convention's handler is outside the catch, so the state is kept. Whether
//! an operation never resumes is read from the catch's clauses here (none
//! mentions its `k`), not from the operation's type.
//!
//! Code under catches is of a row with their abilities before the
//! handler's, so it too has a [`View`]: under `n` catches an operation is
//! `L` of the innermost catch's, or `R` of one of the row around it, and a
//! `Raised` names it so. Each catch takes its `L`s and passes on the rest
//! with the `R` taken off, so what reaches the convention's handle site is
//! named as its own row has it. A residual fold under catches uses a
//! dispatch that raises their operations ([`caught_dispatch`]).
//!
//! **Around code that may not finish** (SW-7582;
//! docs/proposals/open-row-handlers.md §2.3). A handler whose row has
//! `Partial` is a `Delay` the runner steps, not a fold, and [`partial`]
//! reads a convention from it. Its code is translated by the same rules,
//! with the `Delay` forms beside the `Comp` ones, and three differences:
//!
//! - *Ticks.* The body of a recursive group is entered by `pfix`, and a
//!   call into the group is a request to the runner, which counts a step
//!   and runs the body again. In a twin the request is `%tick()` and then a
//!   call of the body's twin ([`T::request`], [`View::tie`]), so the step
//!   limit stops the same call. Such a twin isn't total: it is named as
//!   SW-7245's twins are ([`super::is_twin`]), the later passes leave it
//!   alone, the optimiser doesn't run over it, and the tick and the call
//!   are each a `let`'s value or in tail position. What the optimiser
//!   would have done that matters is done here: an operation's function is
//!   applied in its clause, and values nothing reads are dropped
//!   ([`drop_unread`]).
//! - *When it runs.* The handle site's value was a `Delay`, which runs
//!   when the runner steps it. It still is: the site becomes `bindD(now(_),
//!   f)` with `f` a function holding all of the site's code
//!   ([`T::partial_site`]), so nothing runs earlier or twice.
//! - *All or nothing.* There is no residual fold: a partial computation
//!   can't be run to its end from inside a twin. So a site is rewritten
//!   only if no code reached from it needs one ([`Twins::declined`]):
//!   every operation is answered in place or caught, and every function
//!   applied is known. Otherwise the site is left to the runner as it was.
//!   This is also why the row need not be known to be closed: an operation
//!   of another ability is code that isn't direct.
//!
//! **The result of direct code.** `T(c, s)` computes `Direct_C(c, s)`: run
//! `c` under the handler from state `s`, giving `Done(v, s′)` (it returned
//! `v`) or `Raised(o, s′)` (it performed `o`, whose clause never resumes;
//! nothing after it ran). The two are the constructors of a type the pass
//! adds to the program, `Direct.Step`.
//!
//! **The fallback is today's runtime.** `Direct_C(c, s)` is always
//! `apply %EffectRunPure(%EffectFoldStateComp(ret′, dispatch′, c))(s)`, the
//! *residual fold*, where `ret′` answers `Done(v, s)` and `dispatch′` is the
//! handler's dispatch with each Abort clause answering `Raised(o, s)`. Any
//! computation `T` has no rule for is run that way, from inside the direct
//! code around it, so nothing is ever refused.
//!
//! **The rules** (§2.4), for `c` in a computation position:
//!
//! | `c` | `T(c, s)` |
//! |---|---|
//! | `Done(v)` | `Done(v, s)` |
//! | `Call(op, done-k)`, `op` a known operation whose clause is Tail | the clause, inlined, with each `jump(v, s′)` read as `Done(v, s′)` |
//! | the same, the clause Abort | `Raised(op, s)` |
//! | `Call(op, k)` | `T(bind(Call(op, done-k), k), s)` |
//! | `bind(c₁, λx. c₂)` | `match T(c₁, s) { Done(x, s₁) => T(c₂, s₁); r => r }`, the lambda inlined |
//! | `bind(c₁, f)`, `f` a function, or one applied to all but one argument | the same, `T(f(…, x), s₁)` |
//! | `bind(c₁, k)`, `k` anything else | the same, with the residual fold of `apply k(x)` from `s₁` |
//! | `f(as…)`, `f` a function | `f[handled](as…, s)`, its twin (made on demand) |
//! | `apply (λ…)(as…)` | the lambda's body, inlined |
//! | `let x = e; c`, `e` a closure literal or a computation, read once | `T(c, s)`, reading `e` where `x` is run or applied |
//! | `let`, `match`, `if`, `switch` | the same, `T` in the body or arms |
//! | `translate m c`, under a handler whose row holds other abilities | `T(c, s)` in the view through `m`, if `m` only renames operations |
//! | `handle c with inner`, `inner` transparent (§2.8: every clause forwards its operation unchanged, or never resumes and catches one that is Abort here) | `match T(c, s) { Done(v, s₁) => T(inner's return clause on v, s₁); Raised(o, s₁) => T(inner's clause for o, s₁), or the same `Raised` if it forwards o }` |
//! | `handle c with inner`, `inner` a catch of another ability (below) | `match T′(c, s) { Done(v, s₁) => T(inner's return clause on v, s₁); Raised(L o, s₁) => T(inner's clause for o, s₁); Raised(R o, s₁) => Raised(o, s₁) }`, `T′` in the view under the catch |
//! | anything else (`apply g(…)` of an unknown function, a variable, another handler) | the residual fold |
//!
//! When `T(c₁, s)` is a chain of `let`s ending in a `Done` or a `Raised`
//! (every operation whose clause has one resumption, every early return),
//! the `match` is taken at compile time, so no result is built. A handle
//! site becomes `let s = s0` and a `match` on `T(c, s)`: `Done` runs the
//! return clause, `Raised` the dispatch (only its Abort clauses can be
//! reached).
//!
//! **Why the output can't change.** Each rule replaces one way of computing
//! `Direct_C(c, s)` by another (§5): a Tail clause uses its `k` never and
//! its `jump` once, last; an Abort clause's result doesn't depend on
//! either; handlers are deep, so what follows an operation runs under the
//! same handler; and the IR is pure and total, so nothing observes when a
//! twin runs. A twin is entered only where the fold would have run the
//! computation, from the state at that point.
//!
//! A transparent inner handler is read from its fold's
//! [`crate::effect::Forwards`] table, which the runtime already trusts to
//! skip those clauses; it is transparent only for a convention whose row
//! has the one ability, the inner handler's.
//!
//! **Switches.** `STITCHWORT_DIRECT=0` turns off the whole direct pass
//! ([`enabled`]: this and the `{Partial}` twins of SW-7245);
//! `STITCHWORT_DIRECT_HANDLERS=0` turns off handler removal alone
//! ([`handlers_enabled`]); `STITCHWORT_DIRECT_ENTRY=0` turns off entries.
//! `STITCHWORT_DIRECT_SIZES` set writes each twin's size to standard error
//! ([`report_sizes`]). `STITCHWORT_DIRECT_RESIDUALS` set writes, for each
//! twin with a residual fold, what the folds run (`T::describe`), to find
//! what the pass doesn't reach, and a line for each handler it left to the
//! runtime, with the reason ([`declined`]) and whether direct code reads it.
//!
//! **The allowance** (§4). Twins may add at most the program's own size, or
//! [`TWIN_ALLOWANCE`] nodes, whichever is more, counted as the size of the
//! originals asked for; past it a call is a residual fold and
//! `run --machine --profile` says how many were refused ([`stats`]). A lambda
//! refused a twin is inlined instead, up to as much again in all
//! ([`T::overrun`]).
//!
//! **Loops not worth it** ([`losing`]). A loop that starts a residual fold
//! on each round pays for a new handler every time, where one fold around
//! the whole loop makes one. So a twin that calls itself, directly or
//! through others, is not made if the twins on that cycle start more
//! residual folds than they answer operations in place.
//!
//! **Direct entries** (§2.6), on unless `STITCHWORT_DIRECT_ENTRY=0`
//! ([`entries_enabled`]): a function value applied under the handler is
//! looked up with [`PrimOp::DirectEntry`] in a constant table of twins, of
//! the lambdas the program makes closures of (captures, parameters, then
//! the state) and of the functions it uses as values (parameters, then the
//! state); a closure of a listed lambda, or a listed function, runs its
//! twin, anything else the residual fold. Off, every such apply is the
//! residual fold.
//!
//! A table lists only *wholly direct* twins ([`finish_tables`]): an entry
//! whose twin still holds a residual fold would start a new handler on
//! every call (§2.6). Once a twin would grow past a size, a lambda it
//! would inline (a bind's continuation, or one applied) is a call of the
//! lambda's own twin instead ([`BUDGET`]), so twins stay small enough for
//! native code to compile well; past half the depth limit too, so a long
//! straight line of operations doesn't end in a fold at the limit. A call
//! passing constructors without fields gets a twin for them (§2.7, row
//! constants first: `List.find[Ops][Total]`), where a `match` on one is
//! taken at compile time; so does a continuation called in place of being
//! inlined, for the constants among its captures.
//!
//! **Not yet:** twins for a function value whose callee is known at the
//! call (`findAllFuel[instruction]`), which would call it without a
//! lookup. A `match` on a step built by a `match` still builds each arm's
//! `Done` and takes it apart: pushing what follows into the arms instead
//! was tried, and gained nothing on Day 18 of 2020 or Day 3 of 2024 while
//! the bodies grew by a third.
//!
//! **Its own depth.** Like the rest of [`super`], the pass bounds its
//! recursion over the IR ([`MAX_DEPTH`]): past it, that computation is a
//! residual fold, and its walks over whole bodies are iterative.

mod partial;

use std::rc::Rc;

use stitchwort_core::DefId;
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::partial::Primitive;

use super::{MAX_DEPTH, maps, rename, with_lets};
use crate::effect::{EffectOp, Rule};
use crate::ir::{
    Arm, Body, CtorInfo, Expr, Global, GlobalId, GlobalKind, LambdaId, Lit, MatchKind, PrimOp,
    Program, Reuse, Slot, TypeId, TypeInfo,
};
use crate::value::{Fun, PapArgs, Value};
use crate::value_census::new_fun;

/// The marker in a handler twin's name: `Std.Parse.many[handled]`.
/// Profiles name it by its function ([`crate::shared::source_name`]).
pub const MARK: &str = "[handled]";

/// Whether global `name` is a handler twin or a copy of one: the optimiser
/// names a copy `Std.Parse.many[handled][3]`, so the mark can be followed
/// by copy suffixes.
pub fn is_twin_name(name: &str) -> bool {
    name.contains(MARK)
}

/// At most this many twins in one program; past it, a call is a residual
/// fold.
const MAX_TWINS: usize = 4096;

/// What twins may add to a program, in IR nodes ([`size`]): its own size
/// or this, whichever is more (§4, the same rule as December's
/// `COPY_BUDGET`, as a separate allowance). Once the twins asked for have
/// spent it, the next call is a residual fold: correct, slower, and
/// `--profile` says so ([`Stats`]).
const TWIN_ALLOWANCE: usize = 32_768;

thread_local! {
    static ALLOWANCE: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

/// `f`, with the twins' allowance set to `nodes` on this thread, whatever
/// the program's size: for tests that run it out.
pub fn with_allowance<R>(nodes: usize, f: impl FnOnce() -> R) -> R {
    let old = ALLOWANCE.replace(Some(nodes));
    let out = f();
    ALLOWANCE.set(old);
    out
}

/// How many row mappings this thread has read off their code
/// ([`maps::Mappings`]): for tests.
pub fn mappings_read() -> usize {
    maps::read_count()
}

/// The name of the marker constant that records the allowance and how
/// many twins it refused, for [`stats`].
pub(crate) const BUDGET_NAME: &str = "%directBudget";

/// What handler removal made in a program, for `--profile`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Twins that something reaches, and their size in IR nodes.
    pub twins: usize,
    pub size: usize,
    /// The allowance: what the twins may add. `0` if the pass made none.
    pub allowance: usize,
    /// Twins not made because the allowance or [`MAX_TWINS`] was spent.
    pub refused: usize,
    /// Residual folds left in twins, counting direct entries' fallbacks.
    pub folds: usize,
}

/// What handler removal made in `program`, read from its twins and the
/// marker the pass leaves.
pub fn stats(program: &Program) -> Stats {
    stats_of(&program.globals)
}

fn stats_of(globals: &[Global]) -> Stats {
    let mut out = Stats::default();
    for g in globals {
        if let Some(rest) = g.name.strip_prefix(BUDGET_NAME)
            && let Some((allowance, refused)) = rest.trim_matches(['[', ']']).split_once('/')
        {
            out.allowance = allowance.parse().unwrap_or(0);
            out.refused = refused.parse().unwrap_or(0);
            continue;
        }
        if !is_twin_name(&g.name) || g.name.contains("%directEntries") {
            continue;
        }
        if let GlobalKind::Function { body, .. } = &g.kind
            && !matches!(body.expr, Expr::Unreachable)
        {
            out.twins += 1;
            super::walk_expr(&body.expr, |e| {
                out.size += 1;
                out.folds += usize::from(matches!(
                    e,
                    Expr::Prim(PrimOp::Effect(EffectOp::FoldStateComp), _)
                ));
            });
        }
    }
    out
}

/// `Direct.Step`'s constructors.
const DONE: u32 = 0;
const RAISED: u32 = 1;

/// A dispatch lambda's parameters: the operation, `k`, `jump`, the state.
const OP: Slot = 0;
const K: Slot = 1;
const JUMP: Slot = 2;
const STATE: Slot = 3;

/// Whether the pass is on: `STITCHWORT_DIRECT=0` turns it off, for
/// comparing the two and for bisecting; [`with_switch`] overrides it on
/// one thread.
pub fn enabled() -> bool {
    SWITCH
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_DIRECT").is_none_or(|v| v != "0"))
}

/// Whether handler removal runs, within the whole pass:
/// `STITCHWORT_DIRECT_HANDLERS=0` turns it off and leaves SW-7245's
/// `{Partial}` twins on, so the two can be compared separately.
/// `STITCHWORT_DIRECT=0` still turns both off.
pub fn handlers_enabled() -> bool {
    HANDLERS
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_DIRECT_HANDLERS").is_none_or(|v| v != "0"))
}

/// `f`, with handler removal on or off on this thread (the `{Partial}`
/// twins follow [`with_switch`] alone).
pub fn with_handlers<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let old = HANDLERS.replace(Some(on));
    let out = f();
    HANDLERS.set(old);
    out
}

thread_local! {
    static HANDLERS: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static SWITCH: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static ENTRIES: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static OPTIMISE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Whether function values get direct entries (§2.6): on unless
/// `STITCHWORT_DIRECT_ENTRY=0`. Without them every function value applied
/// under the handler is a residual fold, which is nearly all of a parser
/// (see the performance log, SW-7250).
pub fn entries_enabled() -> bool {
    ENTRIES
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_DIRECT_ENTRY").is_none_or(|v| v != "0"))
}

/// Whether the optimiser runs again over the twins (stage 5, step 1, in
/// docs/proposals/handler-removal.md §7): on unless
/// `STITCHWORT_DIRECT_OPT=0`.
pub fn optimise_enabled() -> bool {
    OPTIMISE
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_DIRECT_OPT").is_none_or(|v| v != "0"))
}

/// Whether handlers around partial code are removed
/// (docs/proposals/open-row-handlers.md §2.3): on unless
/// `STITCHWORT_DIRECT_PARTIAL=0`, which leaves them to the runner and the
/// rest of handler removal on.
pub fn partial_enabled() -> bool {
    std::env::var_os("STITCHWORT_DIRECT_PARTIAL").is_none_or(|v| v != "0")
}

/// `f`, with the optimiser's run over the twins on or off on this thread.
pub fn with_optimise<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let old = OPTIMISE.replace(Some(on));
    let out = f();
    OPTIMISE.set(old);
    out
}

/// `f`, with direct entries on or off on this thread.
pub fn with_entries<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let old = ENTRIES.replace(Some(on));
    let out = f();
    ENTRIES.set(old);
    out
}

/// `f`, with the pass on or off on this thread whatever the environment
/// says: for tests that compare the two in one process.
pub fn with_switch<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let before = SWITCH.replace(Some(on));
    let result = f();
    SWITCH.set(before);
    result
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Tail,
    Abort,
}

/// A handler that qualifies, and what the pass made for it.
struct Convention {
    ret: LambdaId,
    dispatch: LambdaId,
    /// The residual fold's return clause and dispatch.
    residual_ret: LambdaId,
    residual_dispatch: LambdaId,
    /// The dispatch's body with every Tail clause unreachable: what a
    /// raised operation runs at a handle site.
    aborts: Expr,
    /// When the handler's row has one ability: its type, and the tags of
    /// its Abort operations (what a transparent inner handler may catch).
    ability: Option<(TypeId, Vec<u32>)>,
    /// Whether its row holds other abilities, whose operations never resume
    /// ([`crate::final_rows`]): the handler's last clause raises them.
    others: bool,
    /// The lambdas its handle sites have: `ret` and `dispatch`, or for a
    /// handler around partial code the two those were read from
    /// ([`partial::fuse`]).
    site: (LambdaId, LambdaId),
    /// Whether it is a handler around partial code ([`partial`]): its
    /// twins tick and may not finish, and there is no residual fold for it
    /// (nothing runs a `Delay` from inside a function), so a site of it is
    /// rewritten only if all the code under it is direct.
    partial: bool,
}

/// A convention, and the row a computation under it is written for: what a
/// twin is made for. Under `%EffectTranslate(m, c)`, `c` is run by the same
/// handler, its operations renamed as `m` does on their way there.
#[derive(Clone)]
struct View {
    convention: usize,
    /// How `c`'s operations are renamed to the handler's.
    rules: Vec<Rule>,
    /// The signature maps that do it, the innermost first, for a residual
    /// fold. Not used under a catch, where [`View::dispatch`] renames.
    maps: Vec<Rc<Expr>>,
    /// The catching handlers between the computation and the convention's,
    /// the outermost first, each by its ability's type ([`T::caught`]). The
    /// computation's row is then the handler's with those abilities put
    /// before it, the innermost first: an operation is `L` of the innermost
    /// catch's, or `R` of one of the row around that catch. `rules` rename
    /// to that row, and a `Raised` under the catches names its operation
    /// so; each catch takes its own and strips the `R` from the rest.
    catches: Vec<TypeId>,
    /// Under a catch, the residual fold's dispatch: the handler's, with
    /// the renaming done first and each catch's operations raised
    /// ([`caught_dispatch`]).
    dispatch: Option<LambdaId>,
    /// For code in the body of a recursive partial definition
    /// (`pfix(body, request)`), run under the handler: its recursion
    /// requests are calls of the body's twin ([`T::request`]).
    tie: Option<Tie>,
}

/// The `pfix` a view's code is the body of.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Tie {
    /// The group's body: a function of the request.
    body: GlobalId,
    /// How many of the view's catches are outside the `pfix`. A request
    /// from under the others is wrapped in an `R` for each.
    catches: usize,
    /// The view of the body's own code: this view, or the one it was made
    /// from by going under catches.
    view: usize,
}

/// The most views in a program; a computation that needs one more is a
/// residual fold.
const MAX_VIEWS: usize = 256;

/// The most catches a view may be under. A function that catches around a
/// call of itself would otherwise ask for a view, and twins, per level; past
/// this the catch is a residual fold.
const MAX_CATCHES: usize = 3;

/// The types and shapes the rules match on.
struct Cx<'a> {
    program: &'a Program,
    comp: TypeId,
    plus: TypeId,
    step: TypeId,
    conventions: &'a [Convention],
    /// The lambdas the program makes closures of, with where one is made
    /// (for a twin's name and definition), in order.
    closures: Vec<(LambdaId, DefId, Rc<str>)>,
    /// The functions the program uses as values (`findAll(instruction)`),
    /// in order.
    fun_values: Vec<GlobalId>,
    /// By lambda, whether a closure of it may be applied as a value
    /// ([`applied_as_values`]): only those get a direct entry.
    as_values: Vec<bool>,
    /// The type of recursion requests, `Rec`, if the program has it.
    rec: Option<TypeId>,
    /// Calls read as handlers around partial code ([`partial::Reveal`]).
    reveal: partial::Reveal,
    mappings: maps::Mappings<'a>,
}

/// What a direct entry is for: a closure of a lambda, or a function used
/// as a value.
#[derive(Clone, Copy)]
enum Key {
    Lambda(LambdaId),
    Global(GlobalId),
}

/// The twins asked for so far: `(function, view)` to the twin's id, and
/// those not yet made.
struct Twins {
    /// The views met, the first of each convention's its own row. Kept from
    /// one translation of the program to the next, since [`Twins::skip`]
    /// names them.
    views: Vec<View>,
    ids: HashMap<(Of, usize), GlobalId>,
    todo: Vec<(Of, usize, GlobalId)>,
    next: u32,
    /// The size of the originals the twins asked for so far are of, and
    /// the most it may reach ([`TWIN_ALLOWANCE`]); the twins refused.
    spent: usize,
    allowance: usize,
    refused: usize,
    /// The size of the lambdas inlined past [`BUDGET`] because their twins
    /// were refused: at most another allowance ([`T::overrun`]).
    over: usize,
    /// The tables of direct entries asked for: each one's constant, and
    /// the lambdas it may list with their twins.
    pending: Vec<(GlobalId, Vec<(Key, GlobalId)>)>,
    /// The table of direct entries for a view and an arity: its
    /// constant and its index ([`entry`]); `None` if no lambda qualifies.
    tables: HashMap<(usize, u32), Option<Table>>,
    /// Twins found not worth making ([`losing`]): a call of one is a
    /// residual fold, and no table lists it.
    skip: HashSet<(Of, usize)>,
    /// What `STITCHWORT_DIRECT_RESIDUALS` writes, once the pass is done.
    report: Vec<String>,
    /// The dispatches of the inner handlers that direct code reads itself
    /// ([`T::caught`], [`T::forwarding`]).
    read: HashSet<LambdaId>,
    /// The lambdas made for views ([`View::dispatch`]), to follow the
    /// program's own: kept from one translation to the next, like the views.
    lambdas: Vec<crate::ir::Lambda>,
    /// The code made for handle sites around partial code
    /// ([`T::partial_site`]): a function each, with the residual folds it
    /// would have needed and the site's key.
    sites: Vec<(GlobalId, Global, u32, String)>,
    /// The sites around partial code left as they are, by key: some code
    /// under one wasn't direct.
    declined: HashSet<String>,
}

/// A table of direct entries: its constant, and its index by lambda.
type Table = (GlobalId, Rc<str>);

/// What a twin is of.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Of {
    /// A function, with the constructors without fields that its calls
    /// pass for some parameters (§2.7: a row-generic function's row
    /// constants, put in first).
    Fun(GlobalId, Consts),
    /// A lambda, with the constructors without fields that some of its
    /// captures hold (where it is a continuation called from a twin that
    /// knew them).
    Lambda(LambdaId, Consts),
    /// One arm of a recursive partial group's body, the code for one
    /// member's requests: its twin takes the request's fields, so a
    /// recursive call builds no request.
    Arm(GlobalId, u32),
}

/// Parameters known to hold a constructor without fields: the parameter,
/// the type and the tag.
type Consts = Rc<[(Slot, TypeId, u32)]>;

/// How large a body `T` lets a twin grow by inlining, in IR nodes
/// ([`size`]): once a lambda (a bind's continuation, or one applied) would
/// take it past this, the lambda's own twin is called instead ([`T::bind`],
/// [`T::comp`]). Native code compiles a body of over 512 bytecode
/// instructions or 128 registers several times slower (a register file on
/// the heap, in parts: `stitchwort_native::n1`, "Large bodies"), and a twin
/// that inlines without limit passes both: Day 18 of 2020's `level` reached
/// 4,000 instructions. A rule on depth instead (a call past 8 binds deep)
/// let Day 3 of 2024's `findAllFuel` reach 757 instructions, being wide
/// rather than deep. A body's bytecode is about one and a half instructions
/// per node: at 300, the largest body of Day 18 has 405 instructions and of
/// Day 3 468 (`findAllFuel`, mostly its own code); at 450 both pass 512.
/// See the performance log (SW-7250) for the figures. A handle site in an
/// original body counts from its own computation, as a twin counts from
/// its own body, not from the whole enclosing function.
const BUDGET: usize = 300;

/// Past this depth a bind's continuation is called whatever the size, so
/// a long straight line of operations doesn't reach [`MAX_DEPTH`] and end
/// in a residual fold.
const OUTLINE_DEPTH: usize = MAX_DEPTH / 2;

/// What `T` adds to a body besides what it inlines, in IR nodes: a `match`
/// on a step it can't take at compile time ([`T::seq`]), and a lookup of a
/// direct entry with its fallback ([`T::apply_direct`]).
const SEQ_SIZE: usize = 8;
const LOOKUP_SIZE: usize = 25;

/// How many IR nodes `e` has: [`BUDGET`]'s measure of a body.
fn size(e: &Expr) -> usize {
    let mut n = 0;
    super::walk_expr(e, |_| n += 1);
    n
}

/// The most twins one table of direct entries holds; a lambda past it has
/// no direct entry.
const MAX_TABLE: usize = 250;

/// `Direct.Step`'s constructors for [`PrimOp::DirectEntry`]'s result.
pub const ENTRY: u32 = 2;
pub const NO_ENTRY: u32 = 3;
/// `Entry`'s fields: the twin.
const ENTRY_FIELDS: usize = 1;

/// [`PrimOp::DirectEntry`] on function value `g`: if it is a closure of a
/// lambda, or a function, that `index` lists, `Entry` of its twin with the
/// closure's captures applied; otherwise `NoEntry`. A lambda's twin takes
/// the captures, then the lambda's parameters, then the state; a
/// function's, its parameters and then the state.
///
/// `index` is eight hex digits giving where its part for functions starts,
/// then four hex digits per lambda by its number, then four per function
/// by its number: the twin's place in `table`, or `----`.
pub fn entry(g: &Value, index: &Value, table: &Value) -> Value {
    let found = || -> Option<Value> {
        let (Value::Fun(f), Value::Text(index), Value::Data(_, twins)) = (g, index, table) else {
            return None;
        };
        let (of, captures) = match &**f {
            Fun::Closure { lambda, captures } => (Listed::Lambda(*lambda), &captures[..]),
            Fun::Global(g) => (Listed::Global(*g), &[][..]),
            _ => return None,
        };
        let place = place_in(index.ascii()?, of)?;
        let twin = twins.get(place)?.clone();
        Some(if captures.is_empty() {
            twin
        } else {
            Value::Fun(new_fun(Fun::Pap {
                head: twin,
                args: PapArgs::from_exact(captures.iter().cloned()),
            }))
        })
    };
    match found() {
        Some(twin) => Value::data::<ENTRY_FIELDS>(ENTRY, [twin]),
        None => Value::Tag(NO_ENTRY),
    }
}

/// What a table's index is looked up by: a closure's lambda or a
/// function, by number.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Listed {
    Lambda(u32),
    Global(u32),
}

/// The place in its table of `of`'s twin, by `index` ([`entry`]), if the
/// index lists one. The optimiser reads it too, to take a lookup of a
/// known closure at compile time (`crate::opt`).
pub(crate) fn place_in(index: &str, of: Listed) -> Option<usize> {
    let index = index.as_bytes();
    let functions = hex(index.get(..8)?)? as usize;
    let (part, at) = match of {
        Listed::Lambda(l) => (index.get(..functions)?, 8 + l as usize * 4),
        Listed::Global(g) => (index, functions + g as usize * 4),
    };
    Some(hex(part.get(at..at + 4)?)? as usize)
}

/// Where a body lives.
#[derive(Clone, Copy)]
enum Place {
    Global(usize),
    Lambda(usize),
    Entry,
}

/// What twins may add to `program`: [`TWIN_ALLOWANCE`] or its own size
/// (every body and the entry), whichever is more.
fn allowance(program: &Program) -> usize {
    let own: usize = (program.globals.iter())
        .filter_map(|g| match &g.kind {
            GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => {
                Some(size(&body.expr))
            }
            GlobalKind::Native(_) => None,
        })
        .chain(program.lambdas.iter().map(|l| size(&l.body.expr)))
        .sum::<usize>()
        + size(&program.entry.expr);
    ALLOWANCE.get().unwrap_or_else(|| own.max(TWIN_ALLOWANCE))
}

/// The constant [`stats`] reads the allowance and the twins refused from.
fn budget_marker(program: &Program, allowance: usize, refused: usize) -> Global {
    Global {
        name: format!("{BUDGET_NAME}[{allowance}/{refused}]").into(),
        def: program.globals[0].def,
        kind: GlobalKind::Constant {
            body: Body {
                frame: 0,
                expr: Expr::Lit(Lit::Nat(0u32.into())),
            },
        },
        reuse: Reuse::None,
    }
}

/// What [`apply`] made.
pub(super) struct Made {
    /// Where the twins start: every global from there on is one, a table
    /// or the allowance's marker.
    pub first: usize,
    /// What is left of the twins' allowance.
    pub left: usize,
    /// The `Direct.Step` type the pass added (a program may declare a type
    /// of the same name, so it is not found by name).
    pub step: TypeId,
}

/// Translates the handle sites of every convention in `program`, if it
/// made any twins.
pub(super) fn apply(
    program: &mut Program,
    comp: Option<TypeId>,
    plus: Option<TypeId>,
    rec: Option<TypeId>,
) -> Option<Made> {
    let (Some(comp), Some(plus)) = (comp, plus) else {
        return None;
    };
    // The handlers as they are before the pass, told once it is known which of
    // them the direct code reads.
    let left = match residuals_reported() {
        true => declined(program, plus),
        false => Vec::new(),
    };
    // The conventions, from the handle sites.
    let mut pairs: Vec<(LambdaId, LambdaId)> = Vec::new();
    super::walk_all(program, |e| {
        if let Some((ret, dispatch, _, _)) = site(e)
            && !pairs.contains(&(ret, dispatch))
        {
            pairs.push((ret, dispatch));
        }
    });
    let pairs: Vec<(LambdaId, LambdaId)> = pairs
        .into_iter()
        .filter(|(ret, dispatch)| qualifies(program, plus, *ret, *dispatch))
        .collect();
    // Handlers around partial code, in the program's own code or in a
    // function called with its row as constants.
    let mut reveal = partial::Reveal::default();
    let partial_pairs = if rec.is_some() && partial_enabled() {
        partial_pairs(program, comp, &mut reveal)
    } else {
        Vec::new()
    };
    let fused: Vec<((LambdaId, LambdaId), (LambdaId, LambdaId))> = partial_pairs
        .into_iter()
        .filter_map(|(ret, dispatch)| {
            let (r, d) = partial::fuse(program, plus, ret, dispatch)?;
            let at = program.lambdas.len() as u32;
            program.lambdas.push(r);
            program.lambdas.push(d);
            let fused = (LambdaId(at), LambdaId(at + 1));
            if qualifies(program, plus, fused.0, fused.1) {
                Some(((ret, dispatch), fused))
            } else {
                program.lambdas.truncate(at as usize);
                None
            }
        })
        .collect();
    if pairs.is_empty() && fused.is_empty() {
        for handler in &left {
            eprintln!("{}", handler.said(&HashSet::default()));
        }
        return None;
    }
    let closures = closures(program);
    let fun_values = fun_values(program);
    let as_values = applied_as_values(program, comp);
    let (step, table) = add_types(program, comp);
    let mut conventions = Vec::new();
    for (ret, dispatch) in pairs {
        conventions.push(convention(program, plus, step, ret, dispatch, None));
    }
    for (site, (ret, dispatch)) in fused {
        conventions.push(convention(program, plus, step, ret, dispatch, Some(site)));
    }
    // The handle sites, rewritten.
    let n = program.globals.len();
    let cx = Cx {
        program,
        comp,
        plus,
        step,
        conventions: &conventions,
        closures,
        fun_values,
        as_values,
        rec,
        reveal,
        mappings: maps::Mappings::new(program, plus),
    };
    // Refusing a twin can leave a loop that called it not worth it either,
    // so the translation is done again until no more are refused.
    let mut skip: HashSet<(Of, usize)> = HashSet::default();
    // A site around partial code some of whose code isn't direct is left
    // as it is, and the translation done again without it, until every
    // site rewritten is wholly direct: such a site has no fallback.
    let mut declined: HashSet<String> = HashSet::default();
    let mut views: Vec<View> = (0..conventions.len())
        .map(|convention| View {
            convention,
            rules: maps::identity(),
            maps: Vec::new(),
            catches: Vec::new(),
            dispatch: None,
            tie: None,
        })
        .collect();
    let mut lambdas = Vec::new();
    let mut rounds = 1;
    let round = loop {
        let mut round = translate(&cx, n, views, lambdas, skip.clone(), declined.clone());
        let lost = losing(&round.calls, &round.work);
        let before = skip.len();
        if rounds < MAX_ROUNDS {
            skip.extend(
                (round.twins.ids.iter())
                    .filter(|(_, id)| lost.get(id.0 as usize - n).copied().unwrap_or(false))
                    .map(|(key, _)| key.clone()),
            );
        }
        let direct = wholly_direct(&round.calls, &round.work);
        let refused = declined.len();
        declined.extend(
            (round.sites.iter())
                .filter(|(at, _)| !direct[*at])
                .map(|(_, key)| key.clone()),
        );
        if skip.len() == before && declined.len() == refused {
            break round;
        }
        if declined.len() > refused && residuals_reported() {
            eprintln!(
                "a handler around partial code is left to the runner: code under it isn't direct"
            );
            for line in &round.twins.report {
                eprintln!("  {line}");
            }
        }
        views = round.twins.views;
        lambdas = std::mem::take(&mut round.twins.lambdas);
        rounds += 1;
    };
    let Round {
        mut twins,
        mut rewritten,
        with_sites,
        mut made,
        calls,
        work,
        sites: _,
    } = round;
    for handler in &left {
        eprintln!("{}", handler.said(&twins.read));
    }
    for line in &twins.report {
        eprintln!("{line}");
    }
    let pending = std::mem::take(&mut twins.pending);
    let tables = finish_tables(n, &calls, &work, pending);
    for (at, new) in with_sites {
        if let Some(Global {
            kind: GlobalKind::Function { body, .. },
            ..
        }) = &mut made[at]
        {
            *body = new;
        }
    }
    let mut sizes = Vec::new();
    for (id, fields, index) in tables {
        let at = (id.0 as usize) - n;
        if made.len() <= at {
            made.resize_with(at + 1, || None);
        }
        let ctor = sizes.len() as u32;
        sizes.push(fields.len());
        let (def, name) = (
            cx.program.globals[0].def,
            cx.program.globals[0].name.clone(),
        );
        made[at] = Some(Global {
            name: format!("{name}.%directEntries{ctor}{MARK}").into(),
            def,
            kind: GlobalKind::Constant {
                body: Body {
                    frame: 0,
                    expr: Expr::Ctor(table, ctor, fields),
                },
            },
            reuse: Reuse::None,
        });
        let patch = |e: &mut Expr| set_index(e, id, &index);
        for twin in made.iter_mut().flatten() {
            if let GlobalKind::Function { body, .. } = &mut twin.kind {
                patch(&mut body.expr);
            }
        }
        for (_, body) in &mut rewritten {
            patch(&mut body.expr);
        }
    }
    program.types[table.0 as usize].ctors = (sizes.iter().enumerate())
        .map(|(i, size)| CtorInfo {
            name: format!("Table{i}").into(),
            fields: (0..*size).map(|j| format!("twin{j}").into()).collect(),
            #[cfg(feature = "value-census")]
            enum_fields: vec![false; *size],
        })
        .collect();
    for (place, body) in rewritten {
        match place {
            Place::Entry => program.entry = body,
            Place::Lambda(l) => program.lambdas[l].body = body,
            Place::Global(g) => match &mut program.globals[g].kind {
                GlobalKind::Function { body: b, .. } | GlobalKind::Constant { body: b } => {
                    *b = body
                }
                GlobalKind::Native(_) => {}
            },
        }
    }
    program.globals.extend(
        made.into_iter()
            .map(|t| t.expect("every twin asked for is made")),
    );
    program.lambdas.append(&mut twins.lambdas);
    empty_unused_twins(program, n);
    program
        .globals
        .push(budget_marker(program, twins.allowance, twins.refused));
    Some(Made {
        first: n,
        left: twins.allowance.saturating_sub(twins.spent),
        step,
    })
}

/// One translation of the whole program ([`translate`]).
struct Round {
    twins: Twins,
    /// The program's bodies that hold handle sites, rewritten.
    rewritten: Vec<(Place, Body)>,
    /// The twins' bodies that hold handle sites, rewritten, by twin.
    with_sites: Vec<(usize, Body)>,
    made: Vec<Option<Global>>,
    /// By twin, the twins it calls, and what it does.
    calls: Vec<Vec<usize>>,
    work: Vec<Work>,
    /// The functions made for handle sites around partial code, by their
    /// place among the twins, each with its site's key.
    sites: Vec<(usize, String)>,
}

/// What a twin's body does under its own handler.
#[derive(Clone, Copy, Default)]
struct Work {
    /// Residual folds it starts, not counting direct entries' fallbacks.
    folds: u32,
    /// Operations it answers in place.
    answered: u32,
}

/// The most times the program is translated again without the twins that
/// [`losing`] finds; any twins left after it are correct, only slower.
const MAX_ROUNDS: usize = 8;

/// Rewrites the handle sites of `cx`'s program and makes the twins they
/// need, except `skip`'s. Twin `i` is global `n + i`.
fn translate(
    cx: &Cx,
    n: usize,
    views: Vec<View>,
    lambdas: Vec<crate::ir::Lambda>,
    skip: HashSet<(Of, usize)>,
    declined: HashSet<String>,
) -> Round {
    let program = cx.program;
    let mut twins = Twins {
        views,
        ids: HashMap::default(),
        todo: Vec::new(),
        next: n as u32,
        spent: 0,
        allowance: allowance(program),
        refused: 0,
        over: 0,
        pending: Vec::new(),
        tables: HashMap::default(),
        skip,
        report: Vec::new(),
        read: HashSet::default(),
        lambdas,
        sites: Vec::new(),
        declined,
    };
    let mut places = vec![Place::Entry];
    places.extend((0..program.globals.len()).map(Place::Global));
    places.extend((0..program.lambdas.len()).map(Place::Lambda));
    let mut rewritten: Vec<(Place, Body)> = Vec::new();
    for place in places {
        let body = match place {
            Place::Entry => &program.entry,
            Place::Lambda(l) => &program.lambdas[l].body,
            Place::Global(g) => match &program.globals[g].kind {
                GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => body,
                GlobalKind::Native(_) => continue,
            },
        };
        if let Some(body) = rewrite_sites(cx, &mut twins, body) {
            rewritten.push((place, body));
        }
    }
    // The twins they call, and those calls. A twin is made from its
    // original's own body, so the handle sites in it (a handler run inside
    // a computation handled here) are rewritten too. Those bodies are kept
    // apart until the tables are done: whether a twin is wholly direct is
    // about its own handler, not one it runs inside.
    let mut with_sites: Vec<(usize, Body)> = Vec::new();
    let mut made: Vec<Option<Global>> = Vec::new();
    let mut work: Vec<Work> = Vec::new();
    while let Some((of, conv, id)) = twins.todo.pop() {
        let (twin, does) = match of {
            Of::Fun(g, consts) => make_twin(cx, &mut twins, g, &consts, conv),
            Of::Lambda(l, consts) => make_lambda_twin(cx, &mut twins, l, &consts, conv),
            Of::Arm(g, member) => make_arm_twin(cx, &mut twins, g, member, conv),
        };
        let at = (id.0 as usize) - n;
        if made.len() <= at {
            made.resize_with(at + 1, || None);
            work.resize(at + 1, Work::default());
        }
        if let GlobalKind::Function { body, .. } = &twin.kind
            && let Some(body) = rewrite_sites(cx, &mut twins, body)
        {
            with_sites.push((at, body));
        }
        made[at] = Some(twin);
        work[at] = does;
    }
    let mut sites = Vec::new();
    for (id, global, folds, key) in std::mem::take(&mut twins.sites) {
        let at = (id.0 as usize) - n;
        if made.len() <= at {
            made.resize_with(at + 1, || None);
            work.resize(at + 1, Work::default());
        }
        made[at] = Some(global);
        work[at] = Work { folds, answered: 0 };
        sites.push((at, key));
    }
    let calls = calls_of(n, &made);
    Round {
        twins,
        rewritten,
        with_sites,
        made,
        calls,
        work,
        sites,
    }
}

/// By twin, whether it is wholly direct: it has no residual fold of its
/// own, and every twin it calls is wholly direct. The greatest such set,
/// found by iterating from "all without a residual fold".
fn wholly_direct(calls: &[Vec<usize>], work: &[Work]) -> Vec<bool> {
    let mut direct: Vec<bool> = work.iter().map(|w| w.folds == 0).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for i in 0..direct.len() {
            if direct[i] && calls[i].iter().any(|&j| !direct[j]) {
                direct[i] = false;
                changed = true;
            }
        }
    }
    direct
}

/// The handlers around partial code in `program`, each by its two lambdas
/// as the code has them: in its own code ([`partial::site`]), or in a
/// function a call gives constants ([`partial::Reveal`]).
fn partial_pairs(
    program: &mut Program,
    comp: TypeId,
    reveal: &mut partial::Reveal,
) -> Vec<(LambdaId, LambdaId)> {
    let mut pairs: Vec<(LambdaId, LambdaId)> = Vec::new();
    let mut calls: Vec<(GlobalId, partial::Known)> = Vec::new();
    super::walk_all(program, |e| match e {
        Expr::Call(g, args) => {
            let known = partial::constants(args, comp);
            if !known.is_empty() && !calls.contains(&(*g, known.clone())) {
                calls.push((*g, known));
            }
        }
        Expr::Let(..) | Expr::Prim(PrimOp::Delay(Primitive::BindD), _) => {
            if let Some(site) = partial::site(program, e)
                && !pairs.contains(&(site.ret, site.dispatch))
            {
                pairs.push((site.ret, site.dispatch));
            }
        }
        _ => {}
    });
    for (g, known) in calls {
        reveal.read(program, comp, g, &known);
        if let Some(read) = reveal.get(g, &known)
            && let Some(site) = partial::site(program, &read.body)
            && !pairs.contains(&(site.ret, site.dispatch))
        {
            pairs.push((site.ret, site.dispatch));
        }
    }
    pairs
}

/// The twins of loops that direct code makes slower: by cycle of calls,
/// all of them if together they start more residual folds than they answer
/// operations in place. Starting a fold costs about what an operation
/// answered in place saves (2,900 and 3,300 instructions, measured).
fn losing(calls: &[Vec<usize>], work: &[Work]) -> Vec<bool> {
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); calls.len()];
    for (i, called) in calls.iter().enumerate() {
        for &j in called {
            callers[j].push(i);
        }
    }
    let reached = |edges: &[Vec<usize>], from: usize| {
        let mut seen = vec![false; edges.len()];
        let mut stack = edges[from].clone();
        while let Some(i) = stack.pop() {
            if !std::mem::replace(&mut seen[i], true) {
                stack.extend(&edges[i]);
            }
        }
        seen
    };
    let mut out = vec![false; calls.len()];
    let mut done = vec![false; calls.len()];
    for i in 0..work.len() {
        if work[i].folds == 0 || done[i] {
            continue;
        }
        let (to, from) = (reached(calls, i), reached(&callers, i));
        let cycle: Vec<usize> = (0..work.len()).filter(|&j| to[j] && from[j]).collect();
        let folds: u32 = cycle.iter().map(|&j| work[j].folds).sum();
        let answered: u32 = cycle.iter().map(|&j| work[j].answered).sum();
        for &j in &cycle {
            done[j] = true;
            out[j] = folds > answered;
        }
    }
    out
}

/// By twin, the twins it calls: `made[i]` is global `n + i`.
fn calls_of(n: usize, made: &[Option<Global>]) -> Vec<Vec<usize>> {
    (made.iter())
        .map(|twin| {
            let mut out = Vec::new();
            if let Some(Global {
                kind: GlobalKind::Function { body, .. },
                ..
            }) = twin
            {
                super::walk_expr(&body.expr, |e| {
                    if let Expr::Call(g, _) = e
                        && let Some(i) = (g.0 as usize).checked_sub(n)
                        && i < made.len()
                    {
                        out.push(i);
                    }
                });
            }
            out
        })
        .collect()
}

/// Writes each twin's size in IR nodes to standard error, with whether
/// anything but a table of direct entries reaches it
/// (`STITCHWORT_DIRECT_SIZES`, for measuring the code twins add). Run after
/// the twins' optimiser, so the copies it made (`name[handled][N]`) are
/// listed beside the twins they copy.
pub(super) fn report_sizes(program: &Program, n: usize) {
    let is_table = |g: &Global| g.name.contains("%directEntries");
    let mut seen = vec![false; program.globals.len()];
    let mut stack: Vec<usize> = (0..n).collect();
    let refs = |e: &Expr, out: &mut Vec<usize>| {
        super::walk_expr(e, |e| {
            if let Expr::Call(g, _) | Expr::PartialApp(g, _) | Expr::Global(g) = e {
                out.push(g.0 as usize);
            }
        });
    };
    for lambda in &program.lambdas {
        refs(&lambda.body.expr, &mut stack);
    }
    refs(&program.entry.expr, &mut stack);
    while let Some(i) = stack.pop() {
        if std::mem::replace(&mut seen[i], true) || is_table(&program.globals[i]) {
            continue;
        }
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } =
            &program.globals[i].kind
        {
            refs(&body.expr, &mut stack);
        }
    }
    let body_size = |g: &Global| match &g.kind {
        GlobalKind::Function { body, .. } | GlobalKind::Constant { body } => size(&body.expr),
        GlobalKind::Native(_) => 0,
    };
    let own: usize = program.globals[..n].iter().map(body_size).sum::<usize>()
        + program
            .lambdas
            .iter()
            .map(|l| size(&l.body.expr))
            .sum::<usize>()
        + size(&program.entry.expr);
    let (mut called, mut table_only, mut empty) = ((0, 0), (0, 0), 0);
    for (i, g) in program.globals.iter().enumerate().skip(n) {
        let k = body_size(g);
        let how = if k == 1 {
            empty += 1;
            "empty"
        } else if is_table(g) {
            "table"
        } else if seen[i] {
            called = (called.0 + 1, called.1 + k);
            "called"
        } else {
            table_only = (table_only.0 + 1, table_only.1 + k);
            "table-only"
        };
        eprintln!("direct-size: {k} {how} {i} {}", g.name);
    }
    eprintln!(
        "direct-size total: own {own}, called {} twins {} nodes, table-only {} twins {} nodes, empty {empty}",
        called.0, called.1, table_only.0, table_only.1
    );
}

/// Gives every twin that nothing can reach an unreachable body. A twin
/// asked for by a table but not wholly direct is left out of it
/// ([`finish_tables`]), and is often called by nothing else; its code
/// would still be compiled and kept for the whole run (SW-7298). The
/// twins `n..` keep their places, so no global is renumbered. Reachable
/// means from the program's own globals, lambdas and entry, through
/// calls, partial applications and global values: the only ways IR names
/// a global.
fn empty_unused_twins(program: &mut Program, n: usize) {
    let mut seen = vec![false; program.globals.len()];
    let mut stack: Vec<usize> = (0..n).collect();
    let refs = |e: &Expr, out: &mut Vec<usize>| {
        super::walk_expr(e, |e| {
            if let Expr::Call(g, _) | Expr::PartialApp(g, _) | Expr::Global(g) = e {
                out.push(g.0 as usize);
            }
        });
    };
    for lambda in &program.lambdas {
        refs(&lambda.body.expr, &mut stack);
    }
    refs(&program.entry.expr, &mut stack);
    while let Some(i) = stack.pop() {
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } =
            &program.globals[i].kind
        {
            refs(&body.expr, &mut stack);
        }
    }
    for (global, seen) in program.globals[n..].iter_mut().zip(&seen[n..]) {
        if let (GlobalKind::Function { params, body }, false) = (&mut global.kind, seen) {
            *body = Body {
                frame: *params,
                expr: Expr::Unreachable,
            };
        }
    }
}

/// The tables of direct entries, each with its twins and index, listing
/// only wholly direct twins (§2.6: an entry is never partial). A twin is
/// wholly direct if it has no residual fold of its own and every twin it
/// calls is wholly direct: the greatest such set, found by iterating from
/// "all without a residual fold". A lookup's fallback doesn't count, as it
/// runs only for a function value with no entry. Twin `i`, global `n + i`,
/// calls the twins `calls[i]`.
fn finish_tables(
    n: usize,
    calls: &[Vec<usize>],
    work: &[Work],
    pending: Vec<(GlobalId, Vec<(Key, GlobalId)>)>,
) -> Vec<(GlobalId, Vec<Expr>, Rc<str>)> {
    let direct = wholly_direct(calls, work);
    pending
        .into_iter()
        .map(|(id, entries)| {
            // The lambdas' part, then the functions' ([`entry`]).
            let mut parts = [String::new(), String::new()];
            let mut fields = Vec::new();
            for (key, twin) in entries {
                if !direct[twin.0 as usize - n] {
                    continue;
                }
                let (part, at) = match key {
                    Key::Lambda(l) => (&mut parts[0], l.0 as usize * 4),
                    Key::Global(g) => (&mut parts[1], g.0 as usize * 4),
                };
                if part.len() < at {
                    part.push_str(&"-".repeat(at - part.len()));
                }
                part.push_str(&format!("{:04x}", fields.len()));
                fields.push(Expr::Global(twin));
            }
            let [lambdas, globals] = parts;
            let index = format!("{:08x}{lambdas}{globals}", 8 + lambdas.len());
            (id, fields, Rc::from(index))
        })
        .collect()
}

/// `e` with table `id`'s index put in every lookup in it.
fn set_index(e: &mut Expr, id: GlobalId, index: &Rc<str>) {
    let mut stack: Vec<&mut Expr> = vec![e];
    while let Some(e) = stack.pop() {
        if let Expr::Prim(PrimOp::DirectEntry, args) = e
            && matches!(&args[2], Expr::Global(g) if *g == id)
        {
            args[1] = Expr::Lit(Lit::Text(index.clone()));
            continue;
        }
        children_mut(e, &mut stack);
    }
}

/// A state handler's fold at the closed row, in either of the forms
/// lowering gives it: its return clause, dispatch and computation.
///
/// The forms are interchangeable where the fold is applied to a state.
/// Both run `ret(v, s)` at the end and a clause with the same operation,
/// `jump` and state, and take what either returns as the result
/// (`crate::effect`'s state loop; fusion strips the `Done` that `Comp`'s
/// clauses wrap theirs in). They differ in what `k` returns, `Done` of the
/// state's function or the function itself, and a convention's clauses
/// never mention `k` ([`classify`]).
fn state_fold(e: &Expr) -> Option<&[Expr]> {
    match e {
        Expr::Prim(PrimOp::Effect(EffectOp::FoldState), a) => Some(a),
        Expr::Prim(PrimOp::Effect(EffectOp::RunPure), a) => match &a[..] {
            [Expr::Prim(PrimOp::Effect(EffectOp::FoldStateComp), a)] => Some(a),
            _ => None,
        },
        _ => None,
    }
}

/// A [`state_fold`] applied to its initial state where it is made: the
/// fold's arguments and that state.
fn applied_fold(e: &Expr) -> Option<(&[Expr], &Expr)> {
    let (fold, args) = match e {
        Expr::Let(x, v, b) => match &**b {
            Expr::Apply(f, args)
                if matches!(**f, Expr::Local(y) if y == *x)
                    && !args.iter().any(|a| mentions(a, *x)) =>
            {
                (state_fold(v)?, args)
            }
            _ => return None,
        },
        Expr::Apply(f, args) => (state_fold(f)?, args),
        _ => return None,
    };
    match &args[..] {
        [s0] => Some((fold, s0)),
        _ => None,
    }
}

/// A handle site: its return clause, dispatch, computation and initial
/// state.
fn site(e: &Expr) -> Option<(LambdaId, LambdaId, &Expr, &Expr)> {
    let (fold, s0) = applied_fold(e)?;
    let [Expr::Closure(ret, rc), Expr::Closure(dispatch, dc), c] = fold else {
        return None;
    };
    (rc.is_empty() && dc.is_empty()).then_some((*ret, *dispatch, c, s0))
}

/// A handler that stays with the runtime ([`declined`]).
pub struct Declined {
    /// The function, lambda or entry it is written in.
    name: String,
    pub why: &'static str,
    /// The closures it is given: its clauses, or a computation.
    closures: Vec<LambdaId>,
}

impl Declined {
    /// Its line for `STITCHWORT_DIRECT_RESIDUALS`. A handler whose dispatch is
    /// among `read` is left only in the code as written, which runs where no
    /// direct code calls it (SW-7634).
    fn said(&self, read: &HashSet<LambdaId>) -> String {
        let Declined { name, why, .. } = self;
        match self.closures.iter().any(|l| read.contains(l)) {
            true => {
                format!("handler left in {name}, but not in direct code, which reads it: {why}")
            }
            false => format!("handler left in {name}: {why}"),
        }
    }
}

/// The handlers in `program` that stay with the runtime, each with the
/// reason, for `STITCHWORT_DIRECT_RESIDUALS`.
pub fn declined(program: &Program, plus: TypeId) -> Vec<Declined> {
    let mut out = Vec::new();
    let mut body = |name: &str, body: &Expr| {
        let mut applied: Vec<*const Expr> = Vec::new();
        let mut pure: Vec<*const Expr> = Vec::new();
        // The closures bound by a `let`: a slot is bound once in a body.
        let mut bound: HashMap<Slot, LambdaId> = HashMap::default();
        super::walk_expr(body, |e| {
            if let Expr::Let(x, v, _) = e
                && let Expr::Closure(l, _) = &**v
            {
                bound.insert(*x, *l);
            }
            applied.extend(applied_fold(e).map(|(fold, _)| fold.as_ptr()));
            if let Expr::Prim(PrimOp::Effect(EffectOp::RunPure), a) = e
                && let [Expr::Prim(PrimOp::Effect(_), a)] = &a[..]
            {
                pure.push(a.as_ptr());
            }
        });
        super::walk_expr(body, |e| {
            let Expr::Prim(PrimOp::Effect(op), a) = e else {
                return;
            };
            let why = match op {
                EffectOp::FoldState | EffectOp::FoldStateComp => {
                    if applied.contains(&a.as_ptr()) {
                        refusal(program, plus, a)
                    } else {
                        Some("it isn't applied to its first state where it is made")
                    }
                }
                EffectOp::Fold => Some(not_a_loop(program, &a[0])),
                EffectOp::FoldIn | EffectOp::FoldForwarding
                    if pure.contains(&a.as_ptr())
                        || matches!(&a[0], Expr::Ctor(_, row, _) if *row == program.shapes.row_empty) =>
                {
                    Some(not_a_loop(program, &a[1]))
                }
                EffectOp::FoldLazy | EffectOp::FoldIn | EffectOp::FoldForwarding => {
                    Some("its row may hold an operation that can be resumed")
                }
                EffectOp::Bind | EffectOp::Translate | EffectOp::RunPure => None,
            };
            if let Some(why) = why {
                let closures = (a.iter())
                    .filter_map(|e| match e {
                        Expr::Closure(l, _) => Some(*l),
                        Expr::Local(x) => bound.get(x).copied(),
                        _ => None,
                    })
                    .collect();
                out.push(Declined {
                    name: name.to_string(),
                    why,
                    closures,
                });
            }
        });
    };
    for g in &program.globals {
        if let GlobalKind::Function { body: b, .. } | GlobalKind::Constant { body: b } = &g.kind {
            body(&g.name, &b.expr);
        }
    }
    for (i, l) in program.lambdas.iter().enumerate() {
        let owner = l.origin.as_ref().map_or("", |(_, name)| name);
        body(&format!("{owner}.λ{i}"), &l.body.expr);
    }
    body("the entry", &program.entry.expr);
    out
}

/// Why a handler at the closed row, with return clause `ret`, wasn't
/// lowered to a state loop.
fn not_a_loop(program: &Program, ret: &Expr) -> &'static str {
    let Expr::Closure(l, _) = ret else {
        return "it has no state";
    };
    let lambda = &program.lambdas[l.0 as usize];
    let mut result = &lambda.body.expr;
    loop {
        match result {
            Expr::Let(_, _, b) => result = b,
            // The clause of a computation's carrier wraps its function.
            Expr::Ctor(_, tag, f) if *tag == program.shapes.done && f.len() == 1 => result = &f[0],
            _ => break,
        }
    }
    if lambda.params > 1 || matches!(result, Expr::Closure(..)) {
        "no clause of it resumes last"
    } else {
        "it has no state"
    }
}

/// Why a state fold applied to a state (its arguments, `fold`) isn't a
/// convention; `None` if it is one.
fn refusal(program: &Program, plus: TypeId, fold: &[Expr]) -> Option<&'static str> {
    let [Expr::Closure(ret, rc), Expr::Closure(dispatch, dc), _] = fold else {
        return Some("its clauses aren't in view");
    };
    if !rc.is_empty() || !dc.is_empty() {
        return Some("a clause uses a variable from outside the handler");
    }
    (!qualifies(program, plus, *ret, *dispatch))
        .then_some("a clause doesn't resume last on every path, or never")
}

/// Whether a handler is a convention: lambdas of the expected shape, and
/// every clause Tail or Abort.
fn qualifies(program: &Program, plus: TypeId, ret: LambdaId, dispatch: LambdaId) -> bool {
    let (r, d) = (
        &program.lambdas[ret.0 as usize],
        &program.lambdas[dispatch.0 as usize],
    );
    if r.params != 2 || r.captures != 0 || !d.dispatch || d.params != 4 || d.captures != 0 {
        return false;
    }
    let mut clauses = Vec::new();
    if clauses_of(&d.body.expr, OP, plus, program.shapes.left, &mut clauses).is_none() {
        return false;
    }
    !clauses.is_empty() && clauses.iter().all(|c| classify(c).is_some())
}

/// The operation clauses of a dispatch body (a match on `op`, of type
/// `Plus`, whose `L` arm matches on the ability's operation and whose `R`
/// arm is the rest of the row), in order.
fn clauses_of<'e>(
    e: &'e Expr,
    op: Slot,
    plus: TypeId,
    left: u32,
    out: &mut Vec<&'e Expr>,
) -> Option<()> {
    let Expr::Match(x, MatchKind::Data(t), arms) = e else {
        return None;
    };
    if *t != plus || !matches!(**x, Expr::Local(s) if s == op) {
        return None;
    }
    for arm in arms {
        let field = arm.fields.first().map(|(_, s)| *s);
        if arm.ctor == left {
            let Expr::Match(y, MatchKind::Data(_), ops) = &arm.body else {
                return None;
            };
            if field.is_none() || !matches!(**y, Expr::Local(s) if Some(s) == field) {
                return None;
            }
            out.extend(ops.iter().map(|a| &a.body));
        } else if let Some(f) = field
            && matches!(&arm.body, Expr::Match(y, MatchKind::Data(t), _)
                if *t == plus && matches!(**y, Expr::Local(s) if s == f))
        {
            clauses_of(&arm.body, f, plus, left, out)?;
        } else if ends_the_run(&arm.body) {
            out.push(&arm.body);
        }
        // Otherwise the closed row's end: no operation reaches it.
    }
    Some(())
}

/// Whether `rest`, what a handler does with the operations of the other
/// abilities, is a clause that never resumes: at a row whose operations are
/// all final (`{Fail}`), the lowering makes it the computation that performs
/// the operation ([`crate::final_rows`]). At the closed row it resumes.
fn ends_the_run(rest: &Expr) -> bool {
    !mentions(rest, K) && !mentions(rest, JUMP) && !matches!(rest, Expr::Unreachable)
}

/// Whether dispatch body `e` has such a clause for the operations of the
/// other abilities, after its own abilities' ([`clauses_of`]).
fn raises_others(e: &Expr, plus: TypeId, left: u32) -> bool {
    let mut e = e;
    while let Expr::Match(_, MatchKind::Data(t), arms) = e
        && *t == plus
        && let Some(arm) = arms.iter().find(|a| a.ctor != left)
    {
        e = &arm.body;
    }
    ends_the_run(e)
}

/// The same clauses, to change in place. The closed row's end becomes
/// unreachable: no operation reaches it, and it is the one arm that uses
/// `k`, whose result differs between a handler's two forms ([`state_fold`]).
fn clauses_of_mut(
    e: &mut Expr,
    op: Slot,
    plus: TypeId,
    left: u32,
    clause: &mut dyn FnMut(&mut Expr),
) {
    let Expr::Match(x, MatchKind::Data(t), arms) = e else {
        return;
    };
    if *t != plus || !matches!(**x, Expr::Local(s) if s == op) {
        return;
    }
    for arm in arms {
        let field = arm.fields.first().map(|(_, s)| *s);
        if arm.ctor == left {
            if let Expr::Match(_, _, ops) = &mut arm.body {
                for a in ops {
                    clause(&mut a.body);
                }
            }
        } else if let Some(f) = field
            && matches!(&arm.body, Expr::Match(y, MatchKind::Data(t), _)
                if *t == plus && matches!(**y, Expr::Local(s) if s == f))
        {
            clauses_of_mut(&mut arm.body, f, plus, left, clause);
        } else if ends_the_run(&arm.body) {
            clause(&mut arm.body);
        } else {
            arm.body = Expr::Unreachable;
        }
    }
}

/// A clause's kind: Abort if it uses neither `k` nor `jump`; Tail if it
/// never uses `k` and every path ends in `jump(v, s′)`, with `jump` used
/// nowhere else. Anything else (a clause that resumes on some paths only,
/// or through `k`) isn't in stage 1's scope.
fn classify(clause: &Expr) -> Option<Kind> {
    if mentions(clause, K) {
        return None;
    }
    if !mentions(clause, JUMP) {
        return Some(Kind::Abort);
    }
    tail_jumps(clause, 0).then_some(Kind::Tail)
}

fn tail_jumps(e: &Expr, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    let depth = depth + 1;
    match e {
        Expr::Apply(f, args) if matches!(**f, Expr::Local(JUMP)) => {
            args.len() == 2 && !args.iter().any(|a| mentions(a, JUMP))
        }
        Expr::Let(_, v, b) => !mentions(v, JUMP) && tail_jumps(b, depth),
        Expr::Match(x, _, arms) => {
            !mentions(x, JUMP) && arms.iter().all(|a| tail_jumps(&a.body, depth))
        }
        Expr::NumSwitch(x, cases, default) => {
            !mentions(x, JUMP)
                && cases.iter().all(|(_, e)| tail_jumps(e, depth))
                && tail_jumps(default, depth)
        }
        Expr::If(c, t, f) => !mentions(c, JUMP) && tail_jumps(t, depth) && tail_jumps(f, depth),
        Expr::Unreachable => true,
        _ => false,
    }
}

/// Whether `e` reads slot `s` (not looking into lambdas' bodies, which
/// have frames of their own; a closure's captures are read here).
fn mentions(e: &Expr, s: Slot) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        match e {
            Expr::Local(x) if *x == s => return true,
            Expr::Let(x, _, _) if *x == s => return true,
            Expr::Match(_, _, arms) if arms.iter().any(|a| a.fields.iter().any(|f| f.1 == s)) => {
                return true;
            }
            _ => super::push_children(e, &mut stack),
        }
    }
    false
}

/// An arm of a match on `Direct.Step` that no run reaches.
fn unreachable(ctor: u32) -> Arm {
    Arm {
        ctor,
        fields: vec![],
        body: Expr::Unreachable,
    }
}

/// `body` after the bindings it reads; the IR is pure, so the others can
/// go.
fn with_used_lets(lets: Vec<(Slot, Expr)>, body: Expr) -> Expr {
    lets.into_iter().rev().fold(body, |e, (slot, value)| {
        if mentions(&e, slot) {
            Expr::Let(slot, Box::new(value), Box::new(e))
        } else {
            e
        }
    })
}

/// Adds `Direct.Step` (`Done(value, state)`, `Raised(op, state)`) to the
/// program's types.
fn add_types(program: &mut Program, comp: TypeId) -> (TypeId, TypeId) {
    let ctor = |name: &str, fields: &[&str]| CtorInfo {
        name: name.into(),
        fields: fields.iter().map(|f| (*f).into()).collect(),
        #[cfg(feature = "value-census")]
        enum_fields: vec![false; fields.len()],
    };
    let step = TypeId(u32::try_from(program.types.len()).expect("types fit"));
    let data = program.types[comp.0 as usize].data;
    program.types.push(TypeInfo {
        data,
        name: "Direct.Step".into(),
        record: false,
        ctors: vec![
            ctor("Done", &["value", "state"]),
            ctor("Raised", &["op", "state"]),
            ctor("Entry", &["twin"; ENTRY_FIELDS]),
            ctor("NoEntry", &[]),
        ],
    });
    // Its constructors, one per table, are added once the tables are made.
    program.types.push(TypeInfo {
        data,
        name: "Direct.Table".into(),
        record: false,
        ctors: Vec::new(),
    });
    (step, TypeId(step.0 + 1))
}

/// The lambdas `program` makes closures of, each with the definition and
/// name of a global whose code makes one (the first global's if only
/// lambdas do), in order.
fn closures(program: &Program) -> Vec<(LambdaId, DefId, Rc<str>)> {
    let Some(first) = program.globals.first() else {
        return Vec::new();
    };
    let mut found: HashMap<LambdaId, (DefId, Rc<str>)> = HashMap::default();
    // A lambda written in a definition is named after it, wherever the
    // optimiser's copies put its closures.
    for (l, lambda) in program.lambdas.iter().enumerate() {
        if let Some(origin) = &lambda.origin {
            found.insert(
                LambdaId(u32::try_from(l).expect("lambdas fit")),
                origin.clone(),
            );
        }
    }
    for global in &program.globals {
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } = &global.kind {
            super::walk_expr(&body.expr, |e| {
                if let Expr::Closure(l, _) = e {
                    found
                        .entry(*l)
                        .or_insert_with(|| (global.def, global.name.clone()));
                }
            });
        }
    }
    // A closure only another lambda's body makes belongs to the
    // definition that lambda does, up through the makers, as in
    // `profile::rows`: not to the first global, which would name a parser's
    // lambdas `Std.Nat.add.λ48`.
    let mut made_by: HashMap<LambdaId, LambdaId> = HashMap::default();
    for (m, lambda) in program.lambdas.iter().enumerate() {
        let m = LambdaId(u32::try_from(m).expect("lambdas fit"));
        super::walk_expr(&lambda.body.expr, |e| {
            if let Expr::Closure(l, _) = e {
                made_by.entry(*l).or_insert(m);
            }
        });
    }
    let mut roots: Vec<LambdaId> = Vec::new();
    super::walk_all(program, |e| {
        if let Expr::Closure(l, _) = e {
            roots.push(*l);
        }
    });
    for l in roots {
        if found.contains_key(&l) {
            continue;
        }
        let mut at = l;
        let mut hops = 0;
        let owner = loop {
            match made_by.get(&at) {
                Some(&up) if hops < program.lambdas.len() => {
                    if let Some(owner) = found.get(&up) {
                        break owner.clone();
                    }
                    at = up;
                    hops += 1;
                }
                _ => break (first.def, first.name.clone()),
            }
        };
        found.insert(l, owner);
    }
    let mut out: Vec<(LambdaId, DefId, Rc<str>)> =
        found.into_iter().map(|(l, (d, n))| (l, d, n)).collect();
    out.sort_by_key(|(l, _, _)| l.0);
    out
}

/// By lambda, whether a closure of it may reach an `apply` of a function
/// value, the only place a direct entry is looked up ([`T::apply_direct`]).
/// A closure built where the code says at once how it is used doesn't: as
/// a bind's continuation or an operation's (inlined or called as its twin
/// by `T`, resumed by the effect runtime otherwise), as what an `apply`
/// applies (inlined or called as its twin), or as a handler's clause given
/// to a fold (run by the effect runtime). A lambda all of whose closures
/// are built in those places gets no direct entry, which would be code
/// compiled and kept for nothing: most lambdas are continuations (SW-7272:
/// on Day 11 of 2021, of the 62 twins only a table asked for, 61 were
/// never entered).
/// Anywhere else (bound to a variable, passed, captured, stored, returned)
/// it may be applied as a value.
fn applied_as_values(program: &Program, comp: TypeId) -> Vec<bool> {
    let call = program.shapes.call;
    let mut uses = vec![0u32; program.lambdas.len()];
    let mut placed = vec![0u32; program.lambdas.len()];
    let mut place = |e: &Expr| {
        if let Expr::Closure(l, _) = e {
            placed[l.0 as usize] += 1;
        }
    };
    super::walk_all(program, |e| match e {
        Expr::Closure(l, _) => uses[l.0 as usize] += 1,
        Expr::Prim(PrimOp::Effect(EffectOp::Bind), a) if a.len() == 2 => place(&a[1]),
        Expr::Prim(PrimOp::Effect(op), a) if *op != EffectOp::Bind => a.iter().for_each(&mut place),
        Expr::Ctor(t, tag, f) if *t == comp && *tag == call && f.len() == 2 => place(&f[1]),
        Expr::Apply(f, _) => place(f),
        _ => {}
    });
    uses.iter().zip(&placed).map(|(u, p)| u > p).collect()
}

/// Whether `e` only builds values (constructors, literals, closures,
/// binds), calling nothing.
fn only_built(e: &Expr) -> bool {
    let mut cheap = true;
    super::walk_expr(e, |e| {
        cheap &= matches!(
            e,
            Expr::Ctor(..)
                | Expr::Lit(_)
                | Expr::Global(_)
                | Expr::Closure(..)
                | Expr::DoneK
                | Expr::Prim(PrimOp::Effect(EffectOp::Bind), _)
        );
    });
    cheap
}

/// The functions `program` uses as values rather than calls, in order.
fn fun_values(program: &Program) -> Vec<GlobalId> {
    let mut found: Vec<GlobalId> = Vec::new();
    super::walk_all(program, |e| {
        if let Expr::Global(g) = e
            && matches!(
                program.globals[g.0 as usize].kind,
                GlobalKind::Function { .. }
            )
        {
            found.push(*g);
        }
    });
    found.sort_by_key(|g| g.0);
    found.dedup();
    found
}

/// Whether every result of a lambda's body is positively a value, not a
/// computation (SW-7256 §1): such a lambda gets no direct entry. A call, an
/// apply or a variable may be either, so it counts as a computation.
fn gives_a_value(body: &Expr, comp: TypeId) -> bool {
    let mut stack = vec![body];
    while let Some(e) = stack.pop() {
        match e {
            Expr::Let(_, _, b) => stack.push(b),
            Expr::Match(_, _, arms) => stack.extend(arms.iter().map(|a| &a.body)),
            Expr::If(_, t, f) => stack.extend([&**t, &**f]),
            Expr::NumSwitch(_, cases, default) => {
                stack.extend(cases.iter().map(|(_, e)| e));
                stack.push(default);
            }
            Expr::Ctor(t, _, _) if *t == comp => return false,
            Expr::Prim(PrimOp::Effect(EffectOp::RunPure), _) => {}
            Expr::Prim(PrimOp::Effect(_), _) => return false,
            Expr::Ctor(..)
            | Expr::Lit(_)
            | Expr::PartialApp(..)
            | Expr::Closure(..)
            | Expr::Prim(..)
            | Expr::Unreachable => {}
            Expr::Call(..)
            | Expr::Apply(..)
            | Expr::Local(_)
            | Expr::Captured(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::DoneK => return false,
        }
    }
    true
}

/// The residual fold's lambdas for a convention, and its abort-only
/// dispatch.
fn convention(
    program: &mut Program,
    plus: TypeId,
    step: TypeId,
    ret: LambdaId,
    dispatch: LambdaId,
    partial: Option<(LambdaId, LambdaId)>,
) -> Convention {
    let left = program.shapes.left;
    let original = &program.lambdas[dispatch.0 as usize];
    let others = raises_others(&original.body.expr, plus, left);
    // Under a transparent inner handler every operation is the ability's own.
    let ability = ability_of(&original.body.expr, OP, plus, left).filter(|_| !others);
    let ability = ability.map(|(t, ops)| {
        let aborts = (ops.iter())
            .filter(|a| classify(&a.body) == Some(Kind::Abort))
            .map(|a| a.ctor)
            .collect();
        (t, aborts)
    });
    let mut residual_body = original.body.expr.clone();
    let frame = original.body.frame;
    clauses_of_mut(&mut residual_body, OP, plus, left, &mut |c| {
        if classify(c) == Some(Kind::Abort) {
            *c = Expr::Ctor(step, RAISED, vec![Expr::Local(OP), Expr::Local(STATE)]);
        }
    });
    let mut aborts = original.body.expr.clone();
    clauses_of_mut(&mut aborts, OP, plus, left, &mut |c| {
        if classify(c) != Some(Kind::Abort) {
            *c = Expr::Unreachable;
        }
    });
    let residual_ret = LambdaId(program.lambdas.len() as u32);
    program.lambdas.push(crate::ir::Lambda {
        params: 2,
        captures: 0,
        body: Body {
            frame: 2,
            expr: Expr::Ctor(step, DONE, vec![Expr::Local(0), Expr::Local(1)]),
        },
        dispatch: false,
        origin: None,
    });
    let residual_dispatch = LambdaId(program.lambdas.len() as u32);
    program.lambdas.push(crate::ir::Lambda {
        params: 4,
        captures: 0,
        body: Body {
            frame,
            expr: residual_body,
        },
        dispatch: true,
        origin: None,
    });
    Convention {
        ret,
        dispatch,
        residual_ret,
        residual_dispatch,
        aborts,
        ability,
        others,
        site: partial.unwrap_or((ret, dispatch)),
        partial: partial.is_some(),
    }
}

/// Whether the `let`s of `e`, or what they end in, hold a handler's fold
/// that runs slot `x` as its computation.
fn handled_below(e: &Expr, x: Slot) -> bool {
    let runs = |e: &Expr| {
        let mut e = e;
        while let Expr::Let(_, _, b) = e {
            e = b;
        }
        matches!(e, Expr::Prim(PrimOp::Effect(
            EffectOp::FoldIn | EffectOp::FoldLazy | EffectOp::FoldForwarding)
            | PrimOp::Delay(Primitive::FoldD), a)
            if matches!(a.last(), Some(Expr::Local(y)) if *y == x))
    };
    let mut e = e;
    while let Expr::Let(_, v, b) = e {
        if runs(v) {
            return true;
        }
        e = b;
    }
    runs(e)
}

/// How a fold whose skipped clauses are `table`
/// ([`crate::effect::Forwards`]) renames the other abilities' operations as
/// it passes them on: the rules after the table's `|`. `None` if its
/// generated forward isn't one the runtime skips.
///
/// The rules must cover every operation of the row the fold passes on: the
/// runtime hands one without a rule to the generated forward, but the
/// dispatch made for a catch has no arm for it and would trap. They do, since
/// the elaborator writes a rule for each; only the empty row has none.
fn forward_rules(table: &str) -> Option<Vec<Rule>> {
    let (_, rules) = table.split_once('|')?;
    let side =
        |digits: &str| -> Option<Vec<u32>> { digits.chars().map(|c| c.to_digit(2)).collect() };
    let mut out = Vec::new();
    for rule in rules.split(';').filter(|r| !r.is_empty()) {
        let (from, to) = rule.split_once(':')?;
        out.push(Rule {
            from: side(from)?,
            to: side(to)?,
        });
    }
    (!out.is_empty()).then_some(out)
}

/// Whether `rest`, what a handler's dispatch does with operation `o` of the
/// other abilities, only performs it again and resumes with its answer:
/// `bind(Call(o, done-k), k)` or `Call(o, k)`, with `k` as it is or as a
/// lambda that only applies it. That is the forward the elaborator
/// generates for a handler written for any row around its own ability.
fn passes_on<'e>(program: &Program, comp: TypeId, rest: &'e Expr, o: Slot, k: Slot) -> bool {
    let mut bound: HashMap<Slot, &'e Expr> = HashMap::default();
    let mut e = rest;
    while let Expr::Let(x, v, b) = e {
        if *x == o || *x == k {
            return false;
        }
        bound.insert(*x, v);
        e = b;
    }
    let read = |e: &'e Expr| -> &'e Expr {
        match e {
            Expr::Local(x) => bound.get(x).copied().unwrap_or(e),
            _ => e,
        }
    };
    let resumes = |e: &'e Expr| match read(e) {
        Expr::Local(x) => *x == k,
        Expr::Closure(l, caps) => {
            let lambda = &program.lambdas[l.0 as usize];
            lambda.params == 1
                && matches!(&lambda.body.expr, Expr::Apply(f, args)
                    if matches!(&args[..], [Expr::Local(0)])
                        && matches!(**f, Expr::Captured(i)
                            if matches!(caps.get(i as usize), Some(Expr::Local(x)) if *x == k)))
        }
        _ => false,
    };
    // `Call(o, next)`, as it is or bound by a `let`.
    let performed = |e: &'e Expr| -> Option<&'e Expr> {
        match read(e) {
            Expr::Ctor(t, tag, f) if *t == comp && *tag == program.shapes.call => match &f[..] {
                [Expr::Local(x), next] if *x == o => Some(next),
                _ => None,
            },
            _ => None,
        }
    };
    match e {
        Expr::Prim(PrimOp::Effect(EffectOp::Bind), a) if a.len() == 2 => {
            performed(&a[0]).is_some_and(|next| matches!(next, Expr::DoneK)) && resumes(&a[1])
        }
        // The same around partial code: `bindD(lift(Call(o, done-k)), k)`.
        Expr::Prim(PrimOp::Delay(Primitive::BindD), a) if a.len() == 2 => {
            matches!(read(&a[0]), Expr::Prim(PrimOp::Delay(Primitive::Lift), c)
                if c.len() == 1
                    && performed(&c[0]).is_some_and(|next| matches!(next, Expr::DoneK)))
                && resumes(&a[1])
        }
        _ => performed(e).is_some_and(resumes),
    }
}

/// The residual fold's dispatch for a view of `conv` under `catches`
/// catches ([`View::catches`]), whose computations name operations as
/// `rules` rename them: `conv`'s residual dispatch for the handler's own
/// operations, and `Raised` for a catch's, each `Raised` naming the
/// operation as renamed. `None` if the code can't be moved.
fn caught_dispatch(
    cx: &Cx,
    conv: &Convention,
    rules: &[Rule],
    catches: usize,
) -> Option<crate::ir::Lambda> {
    let program = cx.program;
    let (plus, left, right) = (cx.plus, program.shapes.left, program.shapes.right);
    let original = &program.lambdas[conv.dispatch.0 as usize].body;
    let mut next = original.frame.max(4);
    let mut fresh = || {
        next += 1;
        next - 1
    };
    let renamed = fresh();
    let all: Vec<&Rule> = rules.iter().collect();
    let renaming = renaming(plus, [left, right], &all, 0, OP, &mut fresh)?;
    // The operation with each catch's `R` taken off, the outermost first.
    let inner: Vec<Slot> = (0..catches).map(|_| fresh()).collect();
    let own = *inner.last()?;
    let raised = || {
        Expr::Ctor(
            cx.step,
            RAISED,
            vec![Expr::Local(renamed), Expr::Local(STATE)],
        )
    };
    let moved = |x: Slot| Some(if x == OP { own } else { x });
    let mut body = rename(&original.expr, &moved, &[], 0)?;
    clauses_of_mut(&mut body, own, plus, left, &mut |c| {
        if classify(c) == Some(Kind::Abort) {
            *c = raised();
        }
    });
    for (i, slot) in inner.iter().enumerate().rev() {
        let outer = if i == 0 { renamed } else { inner[i - 1] };
        let mut arms = vec![
            Arm {
                ctor: left,
                fields: vec![],
                body: raised(),
            },
            Arm {
                ctor: right,
                fields: vec![(0, *slot)],
                body,
            },
        ];
        arms.sort_by_key(|a| a.ctor);
        body = Expr::Match(Box::new(Expr::Local(outer)), MatchKind::Data(plus), arms);
    }
    Some(crate::ir::Lambda {
        params: 4,
        captures: 0,
        body: Body {
            frame: next,
            expr: Expr::Let(renamed, Box::new(renaming), Box::new(body)),
        },
        dispatch: true,
        origin: None,
    })
}

/// The operation in slot `x`, which has had `depth` wraps taken off, renamed
/// as `rules` say (those whose `from` starts with the wraps taken off).
/// `None` if they aren't disjoint.
fn renaming(
    plus: TypeId,
    sides: [u32; 2],
    rules: &[&Rule],
    depth: usize,
    x: Slot,
    fresh: &mut dyn FnMut() -> Slot,
) -> Option<Expr> {
    match rules {
        [] => return Some(Expr::Unreachable),
        [rule] if rule.from.len() == depth => {
            return Some(
                (rule.to.iter().rev())
                    .fold(Expr::Local(x), |o, side| Expr::Ctor(plus, *side, vec![o])),
            );
        }
        _ => {}
    }
    if rules.iter().any(|r| r.from.len() <= depth) {
        return None;
    }
    let mut arms = Vec::new();
    for side in sides {
        let under: Vec<&Rule> = (rules.iter().copied())
            .filter(|r| r.from[depth] == side)
            .collect();
        let inner = fresh();
        arms.push(Arm {
            ctor: side,
            fields: vec![(0, inner)],
            body: renaming(plus, sides, &under, depth + 1, inner, fresh)?,
        });
    }
    arms.sort_by_key(|a| a.ctor);
    Some(Expr::Match(
        Box::new(Expr::Local(x)),
        MatchKind::Data(plus),
        arms,
    ))
}

/// A dispatch body (`op` its operation's slot) for a row of one ability:
/// the ability's type and its clauses' arms. `None` for a row of more, or
/// a body of another shape.
fn ability_of(e: &Expr, op: Slot, plus: TypeId, left: u32) -> Option<(TypeId, &[Arm])> {
    let Expr::Match(x, MatchKind::Data(t), arms) = e else {
        return None;
    };
    if *t != plus || !matches!(**x, Expr::Local(s) if s == op) {
        return None;
    }
    let mut found = None;
    for arm in arms {
        let field = arm.fields.first().map(|(_, s)| *s);
        if arm.ctor == left {
            let Expr::Match(y, MatchKind::Data(a), ops) = &arm.body else {
                return None;
            };
            if field.is_none() || !matches!(**y, Expr::Local(s) if Some(s) == field) {
                return None;
            }
            found = Some((*a, &ops[..]));
        } else if matches!(&arm.body, Expr::Match(_, MatchKind::Data(t), _) if *t == plus) {
            return None;
        }
    }
    found
}

/// Whether clause `tag` of a fold whose skipped clauses are `table`
/// ([`crate::effect::Forwards`]) performs the same operation again, with
/// the same argument, as `L` of the same ability, and resumes with what it
/// gives.
fn forwards_same(table: &str, tag: u32, left: u32) -> bool {
    let bytes = table.as_bytes();
    let Some(width) = bytes.get(..2).and_then(hex) else {
        return false;
    };
    let width = width as usize;
    let start = 2 + tag as usize * width;
    let Some(record) = bytes.get(start..start + width) else {
        return false;
    };
    if record.contains(&b'|') || width < 6 || record[0] == b'-' {
        return false;
    }
    let wraps: Vec<u8> = record[5..].iter().copied().filter(|b| *b != b'.').collect();
    hex(&record[1..5]) == Some(tag) && wraps.len() == 1 && hex(&wraps).is_some_and(|w| w == left)
}

fn hex(bytes: &[u8]) -> Option<u32> {
    bytes
        .iter()
        .try_fold(0u32, |n, b| Some(n * 16 + char::from(*b).to_digit(16)?))
}

/// `body` with its handle sites rewritten, if it has any.
fn rewrite_sites(cx: &Cx, twins: &mut Twins, body: &Body) -> Option<Body> {
    let mut found = false;
    super::walk_expr(&body.expr, |e| {
        found |= site(e).is_some_and(|(r, d, _, _)| cx.convention(r, d).is_some())
            || cx.partial_site(e, &twins.declined).is_some();
    });
    if !found {
        return None;
    }
    let mut expr = body.expr.clone();
    let mut t = T {
        cx,
        twins,
        conv: 0,
        next: body.frame,
        known: HashMap::default(),
        work: Default::default(),
        why: Default::default(),
        consts: HashMap::default(),
        size: 0,
    };
    // With each expression, the closures bound around it: a handler around
    // partial code is given its computation as a function, which is often
    // bound before the site.
    type Closures = Rc<HashMap<Slot, Expr>>;
    let rebound = |closures: &Closures, slots: &[Slot]| -> Closures {
        if !(closures.iter()).any(|(x, v)| slots.iter().any(|s| s == x || mentions(v, *s))) {
            return closures.clone();
        }
        let mut inner = (**closures).clone();
        inner.retain(|x, v| !slots.iter().any(|s| s == x || mentions(v, *s)));
        Rc::new(inner)
    };
    let mut stack: Vec<(&mut Expr, Closures)> = vec![(&mut expr, Rc::default())];
    while let Some((e, closures)) = stack.pop() {
        if let Some((ret, dispatch, c, s0)) = site(e)
            && let Some(conv) = cx.convention(ret, dispatch)
        {
            t.conv = conv;
            // The budget counts from the site's computation, not the
            // enclosing body: a site in a large function is as free to
            // inline as one in a small one.
            t.size = size(c);
            // The walk goes on into the new code, which holds a copy of
            // each lambda it inlined, with the handle sites in it.
            if let Some(new) = t.site(c, s0) {
                *e = new;
            }
        } else if let Some((conv, read, key)) = cx.partial_site(e, &t.twins.declined)
            && let Some(new) = t.partial_site(conv, read, key, e, &closures)
        {
            // All of the site's code is in a function of its own.
            *e = new;
            continue;
        }
        match e {
            Expr::Let(x, v, b) => {
                let mut inner = rebound(&closures, &[*x]);
                if matches!(**v, Expr::Closure(..)) && !mentions(v, *x) {
                    let mut with = (*inner).clone();
                    with.insert(*x, (**v).clone());
                    inner = Rc::new(with);
                }
                stack.push((v, closures));
                stack.push((b, inner));
            }
            Expr::Match(x, _, arms) => {
                stack.push((x, closures.clone()));
                for arm in arms {
                    let slots: Vec<Slot> = arm.fields.iter().map(|(_, s)| *s).collect();
                    stack.push((&mut arm.body, rebound(&closures, &slots)));
                }
            }
            _ => {
                let mut children = Vec::new();
                children_mut(e, &mut children);
                stack.extend(children.into_iter().map(|c| (c, closures.clone())));
            }
        }
    }
    t.report("a handle site's body");
    Some(Body {
        frame: t.next,
        expr,
    })
}

/// The name [`T::view_tied`] gives a recursion request in a view's rules,
/// in place of a side of `Plus`.
const REQUEST: u32 = u32::MAX;

/// `e` without the `let`s of values that only name or build something (a
/// variable, a constant, a closure, a constructor of those) and that
/// nothing reads: what the optimiser would remove from a twin it ran over,
/// for the twins of partial code, which it must not. A `%tick()`, a call or
/// arithmetic is never one of these, so nothing that could stop or not
/// finish is dropped. A slot counts as read if anything in `e` reads a slot
/// of that number.
fn drop_unread(e: &mut Expr) {
    fn built(v: &Expr) -> bool {
        match v {
            Expr::Local(_) | Expr::Captured(_) | Expr::Global(_) | Expr::Lit(_) | Expr::Erased => {
                true
            }
            Expr::Closure(_, parts) | Expr::Ctor(_, _, parts) => parts.iter().all(built),
            _ => false,
        }
    }
    loop {
        let mut reads: HashSet<Slot> = HashSet::default();
        super::walk_expr(e, |e| {
            if let Expr::Local(x) = e {
                reads.insert(*x);
            }
        });
        let mut dropped = false;
        let mut stack = vec![&mut *e];
        while let Some(e) = stack.pop() {
            while let Expr::Let(x, v, b) = e
                && !reads.contains(x)
                && built(v)
            {
                *e = std::mem::replace(&mut **b, Expr::Unreachable);
                dropped = true;
            }
            children_mut(e, &mut stack);
        }
        if !dropped {
            return;
        }
    }
}

/// `e` with every slot it reads or binds moved up by `by`.
fn shift_slots(e: &mut Expr, by: Slot) {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        match e {
            Expr::Local(x) | Expr::Let(x, _, _) => *x += by,
            Expr::Match(_, _, arms) => {
                (arms.iter_mut().flat_map(|a| &mut a.fields)).for_each(|(_, x)| *x += by);
            }
            _ => {}
        }
        children_mut(e, &mut stack);
    }
}

fn children_mut<'e>(e: &'e mut Expr, stack: &mut Vec<&'e mut Expr>) {
    match e {
        Expr::Local(_)
        | Expr::Captured(_)
        | Expr::Global(_)
        | Expr::Erased
        | Expr::Lit(_)
        | Expr::DoneK
        | Expr::Unreachable => {}
        Expr::Call(_, a)
        | Expr::Prim(_, a)
        | Expr::PartialApp(_, a)
        | Expr::Closure(_, a)
        | Expr::Ctor(_, _, a) => stack.extend(a.iter_mut()),
        Expr::Apply(f, a) => {
            stack.push(f);
            stack.extend(a.iter_mut());
        }
        Expr::Let(_, v, b) => {
            stack.push(v);
            stack.push(b);
        }
        Expr::Match(x, _, arms) => {
            stack.push(x);
            stack.extend(arms.iter_mut().map(|a| &mut a.body));
        }
        Expr::NumSwitch(x, cases, default) => {
            stack.push(x);
            stack.extend(cases.iter_mut().map(|(_, e)| e));
            stack.push(default);
        }
        Expr::If(c, t, f) => stack.extend([&mut **c, &mut **t, &mut **f]),
    }
}

impl Cx<'_> {
    /// `e` as a handle site around partial code: its convention, the body
    /// read for it if `e` is a call ([`partial::Reveal`]), and the site's
    /// key. `None` if the site was declined.
    fn partial_site(
        &self,
        e: &Expr,
        declined: &HashSet<String>,
    ) -> Option<(usize, Option<Rc<partial::Revealed>>, String)> {
        let (found, read) = match e {
            Expr::Call(g, args) => {
                let read = self.reveal.get(*g, &partial::constants(args, self.comp))?;
                (partial::site(self.program, &read.body)?, Some(read))
            }
            Expr::Let(..) | Expr::Prim(PrimOp::Delay(Primitive::BindD), _) => {
                (partial::site(self.program, e)?, None)
            }
            _ => return None,
        };
        let conv = (self.conventions.iter())
            .position(|c| c.partial && c.site == (found.ret, found.dispatch))?;
        // Sites with the same code are translated alike.
        let key = format!("{conv}:{e:?}");
        (!declined.contains(&key)).then_some((conv, read, key))
    }

    fn convention(&self, ret: LambdaId, dispatch: LambdaId) -> Option<usize> {
        self.conventions
            .iter()
            .position(|c| !c.partial && c.ret == ret && c.dispatch == dispatch)
    }
}

/// Function `g`'s twin for convention `conv`: its parameters and then the
/// state; its body `T` of `g`'s. With it, what the body does. Its calls
/// pass constructors `consts` for those parameters, so the body is
/// translated knowing them.
fn make_twin(
    cx: &Cx,
    twins: &mut Twins,
    g: GlobalId,
    consts: &[(Slot, TypeId, u32)],
    conv: usize,
) -> (Global, Work) {
    let original = &cx.program.globals[g.0 as usize];
    let GlobalKind::Function { params, body } = &original.kind else {
        unreachable!("twins are made of functions only")
    };
    let p = *params;
    let mut t = T {
        cx,
        twins,
        conv,
        next: body.frame + 1,
        known: HashMap::default(),
        work: Default::default(),
        why: Default::default(),
        consts: (consts.iter())
            .map(|(x, ty, tag)| (*x, (*ty, *tag)))
            .collect(),
        size: size(&body.expr),
    };
    let known = const_names(cx, consts, conv);
    // The state is the last parameter, so the body's other slots move up.
    let mut expr = match rename(&body.expr, &|x| Some(if x < p { x } else { x + 1 }), &[], 0) {
        Some(e) => t.comp(&e, p, 0),
        None => {
            let call = Expr::Call(g, (0..p).map(Expr::Local).collect());
            t.residual(&call, p)
        }
    };
    if t.partial() {
        drop_unread(&mut expr);
    }
    t.report(&format!("{}{known}", original.name));
    let ticks = t.ticks();
    let global = Global {
        name: format!("{}{known}{MARK}{ticks}", original.name).into(),
        def: original.def,
        kind: GlobalKind::Function {
            params: p + 1,
            body: Body {
                frame: t.next,
                expr,
            },
        },
        reuse: Reuse::None,
    };
    (global, t.work.get())
}

/// What sets a twin apart from the other twins of its function or lambda,
/// for its name, which must be unique (native code declares a symbol by
/// it): for each slot up to the last in `consts` (which ascend), `[Ctor]`
/// or `[_]` for a slot not among them (`pick[_][True]` beside
/// `pick[True]`); the type too, `[Type.Ctor]`, where another type has a
/// constructor of that name; and `[#conv]` for a convention after the
/// first. Profiles name a twin by what comes before its first `[`.
fn const_names(cx: &Cx, consts: &[(Slot, TypeId, u32)], conv: usize) -> String {
    let types = &cx.program.types;
    let mut out = String::new();
    let mut next: Slot = 0;
    for (x, ty, tag) in consts {
        for _ in next..*x {
            out.push_str("[_]");
        }
        next = x + 1;
        let info = &types[ty.0 as usize];
        match info.ctors.get(*tag as usize) {
            Some(ctor) => {
                let shared = (types.iter().enumerate())
                    .filter(|(t, _)| *t != ty.0 as usize)
                    .any(|(_, other)| other.ctors.iter().any(|c| c.name == ctor.name));
                if shared {
                    out.push_str(&format!("[{}.{}]", info.name, ctor.name));
                } else {
                    out.push_str(&format!("[{}]", ctor.name));
                }
            }
            None => out.push_str(&format!("[{}.{tag}]", info.name)),
        }
    }
    if conv > 0 {
        out.push_str(&format!("[#{conv}]"));
    }
    out
}

/// Lambda `l`'s twin for convention `conv`, its direct entry: its captures,
/// then its parameters, then the state; its body `T` of the lambda's. With
/// it, what the body does. Its calls pass
/// constructors `consts` for those captures.
fn make_lambda_twin(
    cx: &Cx,
    twins: &mut Twins,
    l: LambdaId,
    consts: &[(Slot, TypeId, u32)],
    conv: usize,
) -> (Global, Work) {
    let lambda = &cx.program.lambdas[l.0 as usize];
    let (caps, p) = (lambda.captures, lambda.params);
    let state = caps + p;
    let mut t = T {
        cx,
        twins,
        conv,
        next: state + 1 + lambda.body.frame,
        known: HashMap::default(),
        work: Default::default(),
        why: Default::default(),
        consts: (consts.iter())
            .map(|(x, ty, tag)| (*x, (*ty, *tag)))
            .collect(),
        size: size(&lambda.body.expr),
    };
    let captured: Vec<Slot> = (0..caps).collect();
    let moved = |x: Slot| Some(if x < p { caps + x } else { state + 1 + x });
    let mut expr = match rename(&lambda.body.expr, &moved, &captured, 0) {
        Some(e) => t.comp(&e, state, 0),
        None => {
            let closure = Expr::Closure(l, (0..caps).map(Expr::Local).collect());
            let args = (caps..state).map(Expr::Local).collect();
            t.residual(&Expr::Apply(Box::new(closure), args), state)
        }
    };
    if t.partial() {
        drop_unread(&mut expr);
    }
    let (_, def, name) = (cx.closures.iter())
        .find(|(m, _, _)| *m == l)
        .cloned()
        .unwrap_or((
            l,
            cx.program.globals[0].def,
            cx.program.globals[0].name.clone(),
        ));
    t.report(&format!("{name}.λ{}", l.0));
    let ticks = t.ticks();
    let global = Global {
        // `[closure]` keeps it apart from the twin of the optimiser's lifted
        // copy of the same lambda, `{owner}.λ{l}[handled]`.
        name: format!(
            "{name}.λ{}[closure]{}{MARK}{ticks}",
            l.0,
            const_names(cx, consts, conv)
        )
        .into(),
        def,
        kind: GlobalKind::Function {
            params: state + 1,
            body: Body {
                frame: t.next,
                expr,
            },
        },
        reuse: Reuse::None,
    };
    (global, t.work.get())
}

/// The twin of arm `member` of `g`, the body of a recursive partial group
/// (a `match` on its request), for view `conv`: the request's fields, then
/// the state; its body `T` of the arm's. With it, what the body does.
fn make_arm_twin(
    cx: &Cx,
    twins: &mut Twins,
    g: GlobalId,
    member: u32,
    conv: usize,
) -> (Global, Work) {
    let original = &cx.program.globals[g.0 as usize];
    let (t, frame, arm) = arm_of(cx.program, g, member).expect("asked for an arm the body has");
    let ctor = &cx.program.types[t.0 as usize].ctors[member as usize];
    let p = ctor.fields.len() as Slot;
    let mut t = T {
        cx,
        twins,
        conv,
        next: p + 1 + frame,
        known: HashMap::default(),
        work: Default::default(),
        why: Default::default(),
        consts: HashMap::default(),
        size: size(&arm.body),
    };
    // The fields are the parameters, in the constructor's order, then the
    // state; the body's other slots follow.
    let field_of: HashMap<Slot, Slot> = arm.fields.iter().map(|(i, s)| (*s, *i)).collect();
    let moved = |x: Slot| match field_of.get(&x) {
        Some(i) => Some(*i),
        None if x == 0 => None,
        None => Some(p + 1 + x),
    };
    let mut expr = match rename(&arm.body, &moved, &[], 0) {
        Some(e) => t.comp(&e, p, 0),
        None => t.residual(&Expr::Unreachable, p),
    };
    drop_unread(&mut expr);
    let name = format!(
        "{}.{}{}",
        original.name,
        ctor.name,
        const_names(cx, &[], conv)
    );
    t.report(&name);
    let ticks = t.ticks();
    let global = Global {
        name: format!("{name}{MARK}{ticks}").into(),
        def: original.def,
        kind: GlobalKind::Function {
            params: p + 1,
            body: Body {
                frame: t.next,
                expr,
            },
        },
        reuse: Reuse::None,
    };
    (global, t.work.get())
}

/// Function `g`, the body of a recursive partial group, if it is a `match`
/// on its request: the request's type, the body's frame, and its arm for
/// `member`, if that arm doesn't read the request whole.
fn arm_of(program: &Program, g: GlobalId, member: u32) -> Option<(TypeId, Slot, &Arm)> {
    let GlobalKind::Function { params: 1, body } = &program.globals[g.0 as usize].kind else {
        return None;
    };
    let Expr::Match(x, MatchKind::Data(t), arms) = &body.expr else {
        return None;
    };
    if !matches!(**x, Expr::Local(0)) {
        return None;
    }
    let arm = arms.iter().find(|arm| arm.ctor == member)?;
    (!mentions(&arm.body, 0)).then_some((*t, body.frame, arm))
}

/// Whether `STITCHWORT_DIRECT_RESIDUALS` is set: each twin's residual folds
/// are written to standard error, for finding what the pass doesn't reach.
fn residuals_reported() -> bool {
    std::env::var_os("STITCHWORT_DIRECT_RESIDUALS").is_some()
}

/// The first word of an expression's debug form.
fn variant(e: &Expr) -> String {
    let d = format!("{e:?}");
    d.chars().take_while(|c| c.is_alphanumeric()).collect()
}

/// The translation of one body: its frame grows by the lambdas and clauses
/// it inlines.
struct T<'a, 'b> {
    cx: &'a Cx<'a>,
    twins: &'b mut Twins,
    conv: usize,
    next: Slot,
    /// Slots bound to a closure literal or a computation that `T` reads
    /// through where the slot is applied or run.
    known: HashMap<Slot, Expr>,
    /// What the body does so far. A twin with a residual fold is partial,
    /// and is no closure's entry.
    work: std::cell::Cell<Work>,
    /// What each residual fold runs, for `STITCHWORT_DIRECT_RESIDUALS`.
    why: std::cell::RefCell<Vec<String>>,
    /// Slots known to hold a constructor without fields: its type and tag.
    /// A `match` on one is taken at compile time.
    consts: HashMap<Slot, (TypeId, u32)>,
    /// The body's size so far, in IR nodes: what it started from and
    /// everything inlined into it ([`BUDGET`]).
    size: usize,
}

impl T<'_, '_> {
    /// Records `slot`'s value if it is a closure literal or a copy of a
    /// known slot.
    fn learn(&mut self, slot: Slot, value: &Expr) {
        match self.constant(value) {
            Some(c) => self.consts.insert(slot, c),
            None => self.consts.remove(&slot),
        };
        match value {
            Expr::Closure(..) => {
                self.known.insert(slot, value.clone());
            }
            Expr::Local(y) => {
                if let Some(v) = self.known.get(y).cloned() {
                    self.known.insert(slot, v);
                }
            }
            _ => {}
        }
    }

    /// `e` with slots of its own for the variables it binds: for code moved
    /// into the scope of variables it wasn't in, one of which may have a
    /// slot `e` binds. (The lowerer numbers slots by depth,
    /// so the first `let` inside a slot's value has that very slot.)
    fn fresh_binders(&mut self, e: &Expr) -> Expr {
        let mut bound: HashMap<Slot, Slot> = HashMap::default();
        super::walk_expr(e, |e| match e {
            Expr::Let(x, _, _) => {
                bound.entry(*x).or_insert_with(|| self.fresh());
            }
            Expr::Match(_, _, arms) => {
                for (_, x) in arms.iter().flat_map(|a| &a.fields) {
                    bound.entry(*x).or_insert_with(|| self.fresh());
                }
            }
            _ => {}
        });
        let mut out = e.clone();
        if bound.is_empty() {
            return out;
        }
        // A slot bound in `e` isn't read from outside it: it would be bound
        // again while in scope.
        let moved = |x: &mut Slot| *x = bound.get(x).copied().unwrap_or(*x);
        let mut stack = vec![&mut out];
        while let Some(e) = stack.pop() {
            match e {
                Expr::Local(x) | Expr::Let(x, _, _) => moved(x),
                Expr::Match(_, _, arms) => {
                    (arms.iter_mut().flat_map(|a| &mut a.fields)).for_each(|(_, x)| moved(x));
                }
                _ => {}
            }
            children_mut(e, &mut stack);
        }
        out
    }

    /// The value a slot is known to hold, to be read in its place.
    fn known(&mut self, x: Slot) -> Option<Expr> {
        let value = self.known.get(&x).cloned()?;
        Some(self.fresh_binders(&value))
    }

    /// `f` as a closure literal, if it is one or a slot known to hold one.
    fn closure(&mut self, f: &Expr) -> Option<Expr> {
        match f {
            Expr::Closure(..) => Some(f.clone()),
            Expr::Local(x) if matches!(self.known.get(x), Some(Expr::Closure(..))) => {
                self.known(*x)
            }
            _ => None,
        }
    }

    /// Whether a `let`'s value may be read where its slot is used instead:
    /// a closure literal, or a computation `T` has a rule for.
    fn movable(&self, v: &Expr) -> bool {
        let plain = |e: &Expr| {
            matches!(
                e,
                Expr::Local(_) | Expr::Captured(_) | Expr::Global(_) | Expr::Lit(_)
            )
        };
        match v {
            Expr::Closure(..) => true,
            // A function value applied, giving a computation: the IR is
            // pure, so it may run where it's read (`List.find`'s test).
            // (Around partial code a handler's computation is a function
            // applied to the unit value.)
            Expr::Apply(f, args) => {
                let unit = |e: &Expr| matches!(e, Expr::Ctor(_, _, f) if f.is_empty());
                plain(f) && args.iter().all(|a| plain(a) || (self.partial() && unit(a)))
            }
            // A call likewise. If it gives something else, its one use
            // isn't in a computation's place, and it stays where it is.
            // Its arguments may be anything a `bind`'s may (a list
            // literal the optimiser hasn't lifted out yet).
            Expr::Call(..) => true,
            Expr::Ctor(t, _, _) => *t == self.cx.comp,
            // A computation moved into another row may be the one a catch
            // runs, whose row has the catch's ability too.
            Expr::Prim(PrimOp::Effect(EffectOp::Bind | EffectOp::Translate), _) => true,
            // A partial computation is a value until it is run: building
            // it where it is read builds the same one.
            Expr::Prim(PrimOp::Delay(_), _) => self.partial(),
            // `Fail.ensure`, inlined and moved into the row: `let c = if …;
            // Translate(m, c)`. (Only here, as in `T::view_under`.)
            // A handler's fold whose result is a computation, with the
            // clauses bound before it: a catch ([`T::caught`]).
            _ if self.folds(v) => true,
            _ => (self.open() || self.partial()) && self.gives_a_computation(v),
        }
    }

    /// Whether `v` is a handler's fold that gives a computation, after any
    /// `let`s: at a row known to hold something, or of a carrier that is
    /// always one.
    fn folds(&self, v: &Expr) -> bool {
        let mut e = v;
        while let Expr::Let(_, _, b) = e {
            e = b;
        }
        match e {
            Expr::Prim(PrimOp::Effect(EffectOp::FoldLazy), _) => true,
            Expr::Prim(PrimOp::Effect(EffectOp::FoldIn), a) => self.at_a_row(&a[0]),
            Expr::Prim(PrimOp::Effect(EffectOp::FoldForwarding), a) => {
                matches!(a[0], Expr::Erased) || self.at_a_row(&a[0])
            }
            Expr::Prim(PrimOp::Delay(Primitive::FoldD), _) => self.partial(),
            _ => false,
        }
    }

    /// Whether `row`, a fold's row, is known to hold an ability: the fold's
    /// result is then a computation.
    fn at_a_row(&self, row: &Expr) -> bool {
        self.constant(row)
            .is_some_and(|(_, row)| row != self.cx.program.shapes.row_empty)
    }

    /// Whether a result of `v` is positively a computation.
    fn gives_a_computation(&self, v: &Expr) -> bool {
        let mut stack = vec![v];
        while let Some(e) = stack.pop() {
            match e {
                Expr::Let(_, _, b) => stack.push(b),
                Expr::Match(_, _, arms) => stack.extend(arms.iter().map(|a| &a.body)),
                Expr::If(_, t, f) => stack.extend([&**t, &**f]),
                Expr::NumSwitch(_, cases, default) => {
                    stack.extend(cases.iter().map(|(_, e)| e));
                    stack.push(default);
                }
                Expr::Ctor(t, _, _) if *t == self.cx.comp => return true,
                Expr::Prim(PrimOp::Effect(EffectOp::Bind | EffectOp::Translate), _) => return true,
                Expr::Prim(PrimOp::Delay(_), _) if self.partial() => return true,
                _ => {}
            }
        }
        false
    }

    /// How many times `e` reads slot `s`, leaving out the arms of a `match`
    /// on a slot known to hold a constructor ([`T::consts`]) that it won't
    /// take.
    fn live_uses(&self, e: &Expr, s: Slot) -> usize {
        let mut n = 0;
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            if let Expr::Match(x, MatchKind::Data(t), arms) = e
                && let Expr::Local(y) = &**x
                && let Some((ty, tag)) = self.consts.get(y)
                && ty == t
                && let Some(arm) = arms.iter().find(|a| a.ctor == *tag)
            {
                n += usize::from(*y == s);
                stack.push(&arm.body);
                continue;
            }
            if matches!(e, Expr::Local(x) if *x == s) {
                n += 1;
            }
            super::push_children(e, &mut stack);
        }
        n
    }

    fn fresh(&mut self) -> Slot {
        self.next += 1;
        self.next - 1
    }

    /// Room for an inlined frame of `n` slots: its slot `x` is `base + x`.
    fn frame(&mut self, n: u32) -> Slot {
        let base = self.next;
        self.next += n.max(1);
        base
    }

    fn conv(&self) -> &Convention {
        &self.cx.conventions[self.twins.views[self.conv].convention]
    }

    /// The view of a computation under signature map `m` in this one, made
    /// if new. `None` if `m` isn't read as a renaming.
    ///
    /// Only under a handler whose row holds other abilities, to leave what
    /// the others compile to as it was: the rule is as true for them.
    fn view_under(&mut self, m: &Expr) -> Option<usize> {
        if !(self.open() || self.partial()) || !maps::closed(m) {
            return None;
        }
        let rules = self.cx.mappings.rules(m)?;
        let here = &self.twins.views[self.conv];
        let rules = maps::compose(&rules, &here.rules);
        let maps = [&[Rc::new(m.clone())][..], &here.maps[..]].concat();
        let catches = here.catches.clone();
        // Code of another row makes no request of this body's.
        self.view(rules, maps, catches, None)
    }

    /// The view of the code in `body`, the body of a recursive partial
    /// group entered here by `pfix`. Its row is this one's with the
    /// group's requests before it: an operation there is `L` of a request,
    /// or `R` of one of this row's.
    fn view_tied(&mut self, body: GlobalId) -> Option<usize> {
        let right = self.cx.program.shapes.right;
        let here = self.twins.views[self.conv].clone();
        let mut rules: Vec<Rule> = (here.rules.iter())
            .map(|r| Rule {
                from: [&[right][..], &r.from[..]].concat(),
                to: r.to.clone(),
            })
            .collect();
        // A request keeps a name no operation has, through the maps and
        // catches inside the body, where [`T::request`] reads it.
        rules.push(Rule {
            from: vec![self.cx.program.shapes.left],
            to: vec![REQUEST],
        });
        let tie = Tie {
            body,
            catches: here.catches.len(),
            view: usize::MAX,
        };
        let at = self.view(rules, here.maps, here.catches, Some(tie))?;
        if let Some(tie) = &mut self.twins.views[at].tie {
            tie.view = at;
        }
        Some(at)
    }

    /// Whether this view's handler is around partial code: its twins tick,
    /// and it has no residual fold ([`Convention::partial`]).
    fn partial(&self) -> bool {
        self.conv().partial
    }

    /// What follows [`MARK`] in the name of a twin for this view: the mark
    /// of code that ticks, which the later passes leave as it is
    /// ([`super::is_twin`]).
    fn ticks(&self) -> &'static str {
        if self.partial() { super::MARK } else { "" }
    }

    /// The view of a computation under a catch of `ability`'s operations in
    /// this one, made if new ([`View::catches`]). The catch passes the
    /// other operations on renamed as `passed` says.
    fn view_caught(&mut self, ability: TypeId, passed: &[Rule]) -> Option<usize> {
        let shapes = self.cx.program.shapes;
        let here = &self.twins.views[self.conv];
        if here.catches.len() >= MAX_CATCHES {
            return None;
        }
        let outside = maps::compose(passed, &here.rules);
        let rules = maps::under_catch(&outside, shapes.left, shapes.right);
        let catches = [&here.catches[..], &[ability]].concat();
        let tie = here.tie;
        self.view(rules, Vec::new(), catches, tie)
    }

    /// Whether code under this view may be of a row with more abilities
    /// than the handler's own: the handler's row holds others, or a catch
    /// is between.
    fn open(&self) -> bool {
        self.conv().others || !self.twins.views[self.conv].catches.is_empty()
    }

    /// This view's convention seen through `rules` under `catches`, made if
    /// new. `None` if there are too many, or its dispatch can't be made.
    fn view(
        &mut self,
        rules: Vec<Rule>,
        maps: Vec<Rc<Expr>>,
        catches: Vec<TypeId>,
        tie: Option<Tie>,
    ) -> Option<usize> {
        let convention = self.twins.views[self.conv].convention;
        let same_tie =
            |a: &Option<Tie>| a.map(|t| (t.body, t.catches)) == tie.map(|t| (t.body, t.catches));
        let found = (self.twins.views.iter()).position(|v| {
            v.convention == convention
                && v.rules == rules
                && v.catches == catches
                && same_tie(&v.tie)
        });
        if found.is_some() || self.twins.views.len() >= MAX_VIEWS {
            return found;
        }
        // (A handler around partial code has no residual fold to give one.)
        let dispatch = if catches.is_empty() || self.partial() {
            None
        } else {
            let lambda = caught_dispatch(self.cx, self.conv(), &rules, catches.len())?;
            let id = self.cx.program.lambdas.len() + self.twins.lambdas.len();
            self.twins.lambdas.push(lambda);
            Some(LambdaId(id as u32))
        };
        self.twins.views.push(View {
            convention,
            rules,
            maps,
            catches,
            dispatch,
            tie,
        });
        Some(self.twins.views.len() - 1)
    }

    fn done(&self, v: Expr, s: Expr) -> Expr {
        Expr::Ctor(self.cx.step, DONE, vec![v, s])
    }

    /// What a residual fold runs, in a few words: the function it calls, or
    /// the kind of expression.
    fn describe(&self, c: &Expr) -> String {
        match c {
            Expr::Call(g, _) => format!("call {}", self.cx.program.globals[g.0 as usize].name),
            Expr::Apply(f, a) => match &**f {
                Expr::Closure(l, _) => format!("apply closure λ{} ({} args)", l.0, a.len()),
                Expr::Global(g) => format!("apply {}", self.cx.program.globals[g.0 as usize].name),
                other => format!("apply {}", variant(other)),
            },
            other => variant(other),
        }
    }

    /// Notes this body's residual folds, for standard error
    /// (`STITCHWORT_DIRECT_RESIDUALS`).
    fn report(&mut self, name: &str) {
        let why = self.why.get_mut();
        if !why.is_empty() {
            let line = format!("residual in {name}: {}", why.join("; "));
            self.twins.report.push(line);
        }
    }

    /// The residual fold: `c` run by today's runtime from state `s`.
    fn residual(&self, c: &Expr, s: Slot) -> Expr {
        let mut work = self.work.get();
        work.folds += 1;
        self.work.set(work);
        if residuals_reported() {
            self.why.borrow_mut().push(self.describe(c));
        }
        if self.partial() {
            // No fold can run a partial computation from here. The count
            // above has the site left as it was, so this is never run.
            return Expr::Unreachable;
        }
        self.fold(c, s)
    }

    /// The residual fold, not counted as making this body partial: a
    /// direct entry's fallback, run only for a function value with no entry.
    fn fold(&self, c: &Expr, s: Slot) -> Expr {
        let conv = self.conv();
        let view = &self.twins.views[self.conv];
        let (dispatch, c) = match view.dispatch {
            Some(dispatch) => (dispatch, c.clone()),
            None => (
                conv.residual_dispatch,
                maps::translated(&view.maps, c.clone()),
            ),
        };
        let fold = Expr::Prim(
            PrimOp::Effect(EffectOp::FoldStateComp),
            vec![
                Expr::Closure(conv.residual_ret, vec![]),
                Expr::Closure(dispatch, vec![]),
                c,
            ],
        );
        Expr::Apply(
            Box::new(Expr::Prim(PrimOp::Effect(EffectOp::RunPure), vec![fold])),
            vec![Expr::Local(s)],
        )
    }

    /// `T` of a recursion request, for code in the body of a recursive
    /// partial group ([`View::tie`]): `%tick()`, which does what the runner
    /// does when it answers a request, then a call of the body's twin from
    /// this state. `None` if `op` isn't a request of that body's.
    ///
    /// The tick and the call are each a `let`'s value: twins of partial
    /// code are not total, so nothing may drop or move either
    /// ([`super`], "Nothing may drop a tick").
    fn request(&mut self, op: &Expr, s: Slot) -> Option<Expr> {
        let view = &self.twins.views[self.conv];
        let (tie, rec) = (view.tie?, self.cx.rec?);
        let (plus, step, shapes) = (self.cx.plus, self.cx.step, self.cx.program.shapes);
        // Under each catch inside the `pfix`, a request is another
        // ability's operation: an `R` more.
        let inside = view.catches.len() - tie.catches;
        let named = maps::rename_operation(plus, &view.rules, op)?;
        let mut op = &named;
        for _ in 0..inside {
            match op {
                Expr::Ctor(t, side, f) if *t == plus && *side == shapes.right && f.len() == 1 => {
                    op = &f[0]
                }
                _ => return None,
            }
        }
        let Expr::Ctor(t, REQUEST, f) = op else {
            return None;
        };
        let [Expr::Ctor(r, recur, request)] = &f[..] else {
            return None;
        };
        if *t != plus || *r != rec || *recur != shapes.recur {
            return None;
        }
        let request = request.first()?;
        self.work.get_mut().answered += 1;
        let outer = std::mem::replace(&mut self.conv, tie.view);
        let call = self.enter(tie.body, request, s);
        self.conv = outer;
        let tick = self.fresh();
        let tick = |rest: Expr| {
            Expr::Let(
                tick,
                Box::new(Expr::Prim(PrimOp::Tick, vec![])),
                Box::new(rest),
            )
        };
        if inside == 0 {
            return Some(tick(call));
        }
        // What the call raises is named as the body's row has it; here it
        // is an operation that passes the catches inside.
        let (r, v, s1, o, s2) = (
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
        );
        let passing = (0..inside).fold(Expr::Local(o), |o, _| {
            Expr::Ctor(plus, shapes.right, vec![o])
        });
        let renamed = Expr::Match(
            Box::new(Expr::Local(r)),
            MatchKind::Data(step),
            vec![
                Arm {
                    ctor: DONE,
                    fields: vec![(0, v), (1, s1)],
                    body: self.done(Expr::Local(v), Expr::Local(s1)),
                },
                Arm {
                    ctor: RAISED,
                    fields: vec![(0, o), (1, s2)],
                    body: Expr::Ctor(step, RAISED, vec![passing, Expr::Local(s2)]),
                },
                unreachable(ENTRY),
                unreachable(NO_ENTRY),
            ],
        );
        Some(tick(Expr::Let(r, Box::new(call), Box::new(renamed))))
    }

    /// A call of the twin of `body`, the body of a recursive partial group,
    /// on `request` from state `s`, in this view (the body's own): of the
    /// arm for the request's member on its fields, when the request is a
    /// constructor, so that none is built; otherwise of the whole body.
    fn enter(&mut self, body: GlobalId, request: &Expr, s: Slot) -> Expr {
        let program = self.cx.program;
        if let Expr::Ctor(t, member, fields) = request
            && let Some((rt, _, _)) = arm_of(program, body, *member)
            && rt == *t
            && program.types[t.0 as usize].ctors[*member as usize]
                .fields
                .len()
                == fields.len()
            && let Some(twin) = self.twin_of(Of::Arm(body, *member))
        {
            let mut args = fields.clone();
            args.push(Expr::Local(s));
            return Expr::Call(twin, args);
        }
        match self.twin(body) {
            Some(twin) => Expr::Call(twin, vec![request.clone(), Expr::Local(s)]),
            None => self.residual(&Expr::Call(body, vec![request.clone()]), s),
        }
    }

    /// A handle site around partial code ([`partial::site`]), of convention
    /// `conv`: `e`, or for a call the callee's body `read` for it. The
    /// site's code, `let s = s0` and a match on `T(c, s)` that gives the
    /// return clause's `Delay` or the raised operation's clause's, goes in
    /// a function of its own, of the variables it reads and one argument
    /// more; the site becomes `bindD(now(erased), that function)`. So, as
    /// before, nothing runs until the runner steps the site's value, and
    /// then all of it does, in a function the later passes leave alone
    /// ([`super::is_twin`]). `closures` are the closures bound around `e`.
    ///
    /// `None` leaves the site as it is. A site whose code needed a residual
    /// fold is rewritten here all the same, and found and declined once
    /// the twins are made ([`Twins::declined`]).
    fn partial_site(
        &mut self,
        conv: usize,
        read: Option<Rc<partial::Revealed>>,
        key: String,
        e: &Expr,
        closures: &HashMap<Slot, Expr>,
    ) -> Option<Expr> {
        let program = self.cx.program;
        self.conv = conv;
        self.known = closures.clone();
        self.consts.clear();
        let (params, code) = match (e, read) {
            (Expr::Call(_, args), Some(read)) => {
                let base = self.frame(read.frame.max(read.params));
                let mut body = read.body.clone();
                shift_slots(&mut body, base);
                let params: Vec<(Slot, Expr)> =
                    (0..).map(|i| base + i).zip(args.iter().cloned()).collect();
                (params, body)
            }
            _ => (Vec::new(), e.clone()),
        };
        for (slot, value) in &params {
            self.learn(*slot, value);
        }
        let found = partial::site(program, &code)?;
        let folds = self.work.get().folds;
        self.size = size(&found.c);
        let c = self.fresh_binders(&found.c);
        let (ret, dispatch, site) = {
            let conv = self.conv();
            (conv.ret, conv.dispatch, conv.site)
        };
        let r = &program.lambdas[ret.0 as usize].body;
        let rb = self.frame(r.frame.max(2));
        let ret_body = rename(&r.expr, &|x| Some(rb + x), &[], 0)?;
        let d = &program.lambdas[dispatch.0 as usize].body;
        let db = self.frame(d.frame.max(4));
        let aborts = rename(&self.conv().aborts.clone(), &|x| Some(db + x), &[], 0)?;
        let s = self.fresh();
        let first = self.comp(&c, s, 0);
        let body = self.seq(
            first,
            rb,
            rb + 1,
            ret_body,
            Some((db + OP, db + STATE, aborts)),
        );
        let mut code = with_lets(params, Expr::Let(s, Box::new(found.s0), Box::new(body)));
        drop_unread(&mut code);
        let folds = self.work.get().folds - folds;
        self.report("a handle site around partial code");
        self.why.get_mut().clear();
        // What the enclosing lambda captured is passed like a variable.
        let mut captured: Vec<(u32, Slot)> = Vec::new();
        let mut stack = vec![&mut code];
        while let Some(e) = stack.pop() {
            if let Expr::Captured(i) = e {
                let slot = match captured.iter().find(|(j, _)| j == i) {
                    Some((_, slot)) => *slot,
                    None => {
                        let slot = self.fresh();
                        captured.push((*i, slot));
                        slot
                    }
                };
                *e = Expr::Local(slot);
            }
            children_mut(e, &mut stack);
        }
        let free = partial::free(&code);
        let shift = free.len() as Slot + 1;
        shift_slots(&mut code, shift);
        let expr = with_lets(
            (free.iter().enumerate())
                .map(|(i, x)| (x + shift, Expr::Local(i as Slot)))
                .collect(),
            code,
        );
        let id = self.global_id();
        let (def, owner) = (program.lambdas[site.1.0 as usize].origin.clone())
            .unwrap_or((program.globals[0].def, program.globals[0].name.clone()));
        let global = Global {
            name: format!("{owner}.%handled{}{MARK}{}", id.0, super::MARK).into(),
            def,
            kind: GlobalKind::Function {
                params: shift,
                body: Body {
                    frame: self.next + shift,
                    expr,
                },
            },
            reuse: Reuse::None,
        };
        self.twins.sites.push((id, global, folds, key));
        let given: Vec<Expr> = (free.iter())
            .map(|x| match captured.iter().find(|(_, slot)| slot == x) {
                Some((i, _)) => Expr::Captured(*i),
                None => Expr::Local(*x),
            })
            .collect();
        let entry = if given.is_empty() {
            Expr::Global(id)
        } else {
            Expr::PartialApp(id, given)
        };
        Some(Expr::Prim(
            PrimOp::Delay(Primitive::BindD),
            vec![
                Expr::Prim(PrimOp::Delay(Primitive::Now), vec![Expr::Erased]),
                entry,
            ],
        ))
    }

    /// A handle site: `let s = s0`, then a match on `T(c, s)` that runs the
    /// return clause or the raised operation's clause. `None` leaves the
    /// site as it is.
    fn site(&mut self, c: &Expr, s0: &Expr) -> Option<Expr> {
        // What an earlier site in the same body learned is about its own
        // slots: the lowerer reuses slot numbers across sibling scopes, so
        // a slot that site bound may be a variable this one reads from
        // outside `c`, which `T` never sees bound.
        self.known.clear();
        self.consts.clear();
        let conv = self.conv();
        let (ret, dispatch) = (conv.ret, conv.dispatch);
        let program = self.cx.program;
        let r = &program.lambdas[ret.0 as usize].body;
        let rb = self.frame(r.frame.max(2));
        let ret_body = rename(&r.expr, &|x| Some(rb + x), &[], 0)?;
        let d = &program.lambdas[dispatch.0 as usize].body;
        let db = self.frame(d.frame.max(4));
        let aborts = rename(&self.conv().aborts.clone(), &|x| Some(db + x), &[], 0)?;
        let s = self.fresh();
        let first = self.comp(c, s, 0);
        let body = self.seq(
            first,
            rb,
            rb + 1,
            ret_body,
            Some((db + OP, db + STATE, aborts)),
        );
        Some(Expr::Let(s, Box::new(s0.clone()), Box::new(body)))
    }

    /// `match first { Done(x, s1) => rest; Raised(o, s2) => raised }`,
    /// `raised` passing the result on when `None`; taken at compile time
    /// when `first` is a chain of `let`s ending in either.
    fn seq(
        &mut self,
        first: Expr,
        x: Slot,
        s1: Slot,
        rest: Expr,
        raised: Option<(Slot, Slot, Expr)>,
    ) -> Expr {
        let step = self.cx.step;
        let mut lets = Vec::new();
        let mut e = first;
        while let Expr::Let(a, v, b) = e {
            lets.push((a, *v));
            e = *b;
        }
        let out = match e {
            Expr::Ctor(t, DONE, mut f) if t == step && f.len() == 2 => {
                let st = f.pop().expect("two fields");
                let v = f.pop().expect("two fields");
                Expr::Let(
                    x,
                    Box::new(v),
                    Box::new(Expr::Let(s1, Box::new(st), Box::new(rest))),
                )
            }
            Expr::Ctor(t, RAISED, mut f) if t == step && f.len() == 2 => match raised {
                None => Expr::Ctor(t, RAISED, f),
                Some((o, s2, handler)) => {
                    let st = f.pop().expect("two fields");
                    let op = f.pop().expect("two fields");
                    Expr::Let(
                        o,
                        Box::new(op),
                        Box::new(Expr::Let(s2, Box::new(st), Box::new(handler))),
                    )
                }
            },
            other => {
                self.size += SEQ_SIZE;
                let r = self.fresh();
                let raised = match raised {
                    None => Arm {
                        ctor: RAISED,
                        fields: vec![],
                        body: Expr::Local(r),
                    },
                    Some((o, s2, handler)) => Arm {
                        ctor: RAISED,
                        fields: vec![(0, o), (1, s2)],
                        body: handler,
                    },
                };
                Expr::Let(
                    r,
                    Box::new(other),
                    Box::new(Expr::Match(
                        Box::new(Expr::Local(r)),
                        MatchKind::Data(step),
                        vec![
                            Arm {
                                ctor: DONE,
                                fields: vec![(0, x), (1, s1)],
                                body: rest,
                            },
                            raised,
                            unreachable(ENTRY),
                            unreachable(NO_ENTRY),
                        ],
                    )),
                )
            }
        };
        with_lets(lets, out)
    }

    /// `T(c, s)`: `Direct_C(c, s)` as an expression in tail form.
    fn comp(&mut self, c: &Expr, s: Slot, depth: usize) -> Expr {
        if depth > MAX_DEPTH {
            return self.residual(c, s);
        }
        let depth = depth + 1;
        let shapes = self.cx.program.shapes;
        match c {
            Expr::Ctor(t, tag, f) if *t == self.cx.comp && *tag == shapes.done && f.len() == 1 => {
                self.done(f[0].clone(), Expr::Local(s))
            }
            Expr::Ctor(t, tag, f) if *t == self.cx.comp && *tag == shapes.call && f.len() == 2 => {
                if !matches!(f[1], Expr::DoneK) {
                    let op = Expr::Ctor(*t, *tag, vec![f[0].clone(), Expr::DoneK]);
                    return self.bind(&op, &f[1], s, depth);
                }
                if let Some(e) = self.request(&f[0], s) {
                    return e;
                }
                match self.operation(&f[0], s) {
                    Some(e) => e,
                    None => self.residual(c, s),
                }
            }
            Expr::Prim(PrimOp::Effect(EffectOp::Bind), a) if a.len() == 2 => {
                self.bind(&a[0], &a[1], s, depth)
            }
            Expr::Prim(PrimOp::Delay(prim), a) if self.partial() => match (prim, &a[..]) {
                (Primitive::Now, [v]) => self.done(v.clone(), Expr::Local(s)),
                (Primitive::Lift, [c]) => self.comp(c, s, depth),
                (Primitive::BindD, [d, k]) => self.bind(d, k, s, depth),
                (Primitive::MapSig, [m, d]) => match self.view_under(m) {
                    Some(view) => {
                        let outer = std::mem::replace(&mut self.conv, view);
                        let out = self.comp(d, s, depth);
                        self.conv = outer;
                        out
                    }
                    None => self.residual(c, s),
                },
                // Entering a `pfix` isn't a tick, as for the runner.
                (Primitive::Pfix, [Expr::Global(body), request]) => match self.view_tied(*body) {
                    Some(view) => {
                        let outer = std::mem::replace(&mut self.conv, view);
                        let out = self.enter(*body, request, s);
                        self.conv = outer;
                        out
                    }
                    None => self.residual(c, s),
                },
                (Primitive::FoldD, [ret, dispatch, inner]) => {
                    match self.caught(ret, dispatch, None, inner, s, depth) {
                        Some(e) => e,
                        None => self.residual(c, s),
                    }
                }
                _ => self.residual(c, s),
            },
            Expr::Prim(PrimOp::Effect(EffectOp::Translate), a) if a.len() == 2 => {
                match self.view_under(&a[0]) {
                    Some(view) => {
                        let outer = std::mem::replace(&mut self.conv, view);
                        let out = self.comp(&a[1], s, depth);
                        self.conv = outer;
                        out
                    }
                    None => self.residual(c, s),
                }
            }
            Expr::Prim(PrimOp::Effect(EffectOp::FoldForwarding), a) if a.len() == 5 => {
                let caught = match self.forwarding(&a[1], &a[2], &a[3], &a[4], s, depth) {
                    Some(e) => Some(e),
                    // Lazy always (no row), or at a row that holds something.
                    None if matches!(a[0], Expr::Erased) || self.at_a_row(&a[0]) => {
                        self.caught(&a[1], &a[2], Some(&a[3]), &a[4], s, depth)
                    }
                    None => None,
                };
                match caught {
                    Some(e) => e,
                    None => self.residual(c, s),
                }
            }
            Expr::Prim(PrimOp::Effect(EffectOp::FoldIn), a)
                if a.len() == 4 && self.at_a_row(&a[0]) =>
            {
                match self.caught(&a[1], &a[2], None, &a[3], s, depth) {
                    Some(e) => e,
                    None => self.residual(c, s),
                }
            }
            Expr::Prim(PrimOp::Effect(EffectOp::FoldLazy), a) if a.len() == 3 => {
                match self.caught(&a[0], &a[1], None, &a[2], s, depth) {
                    Some(e) => e,
                    None => self.residual(c, s),
                }
            }
            Expr::Call(g, args) => match self.twin_called(*g, args) {
                Some(twin) => {
                    let mut args = args.clone();
                    args.push(Expr::Local(s));
                    Expr::Call(twin, args)
                }
                None => self.residual(c, s),
            },
            Expr::Let(..) => {
                // A chain of `let`s is one step, however long: inlining
                // makes long ones, and a step each would spend the depth
                // limit on them.
                let mut lets: Vec<(Slot, &Expr, bool)> = Vec::new();
                let mut rest = c;
                while let Expr::Let(x, v, b) = rest {
                    // A computation or closure bound once and read once is
                    // translated where it's read (SW-7256 §4(a):
                    // `List.find`'s test); a copy of a known one is known
                    // too.
                    let known = match &**v {
                        Expr::Local(y) => self.known.get(y).cloned(),
                        v if self.movable(v) && self.live_uses(b, *x) == 1 => Some(v.clone()),
                        // What a handler below runs is a computation, of
                        // that handler's row: if it is a catch, `T` reads
                        // it under the catch.
                        v if self.gives_a_computation(v)
                            && handled_below(b, *x)
                            && self.live_uses(b, *x) == 1 =>
                        {
                            Some(v.clone())
                        }
                        _ => None,
                    };
                    match self.constant(v) {
                        Some(c) => self.consts.insert(*x, c),
                        None => self.consts.remove(x),
                    };
                    match known {
                        Some(known) => {
                            self.known.insert(*x, known);
                        }
                        // Sibling branches may bind the same slot.
                        None => {
                            self.known.remove(x);
                        }
                    }
                    lets.push((*x, v, self.known.contains_key(x)));
                    rest = b;
                }
                let mut body = self.comp(rest, s, depth);
                // (Around partial code, where no optimiser follows, a
                // closure nothing reads is dropped here too.)
                let unread = |v: &Expr| self.partial() && matches!(v, Expr::Closure(..));
                for (x, v, known) in lets.into_iter().rev() {
                    if mentions(&body, x) || !(known || unread(v)) {
                        body = Expr::Let(x, Box::new(v.clone()), Box::new(body));
                    }
                }
                body
            }
            Expr::Local(x) if let Some(known) = self.known(*x) => self.comp(&known, s, depth),
            // A constant computation the optimiser lifted out
            // (`bumpBy.%match1 = Done(UnitValue)`): its body reads no slot,
            // and the IR is pure, so it is read in place, if building it
            // computes nothing a constant would have saved.
            Expr::Global(g)
                if let GlobalKind::Constant { body } =
                    &self.cx.program.globals[g.0 as usize].kind
                    && body.frame == 0
                    && only_built(&body.expr) =>
            {
                self.size += size(&body.expr);
                self.comp(&body.expr, s, depth)
            }
            Expr::Match(x, MatchKind::Data(t), arms)
                if let Expr::Local(y) = &**x
                    && let Some((ty, tag)) = self.consts.get(y).copied()
                    && ty == *t
                    && let Some(arm) =
                        arms.iter().find(|a| a.ctor == tag && a.fields.is_empty()) =>
            {
                self.comp(&arm.body, s, depth)
            }
            Expr::Match(x, kind, arms) => Expr::Match(
                x.clone(),
                *kind,
                arms.iter()
                    .map(|arm| {
                        for (_, slot) in &arm.fields {
                            self.known.remove(slot);
                            self.consts.remove(slot);
                        }
                        Arm {
                            ctor: arm.ctor,
                            fields: arm.fields.clone(),
                            body: self.comp(&arm.body, s, depth),
                        }
                    })
                    .collect(),
            ),
            Expr::NumSwitch(x, cases, default) => Expr::NumSwitch(
                x.clone(),
                cases
                    .iter()
                    .map(|(n, e)| (n.clone(), self.comp(e, s, depth)))
                    .collect(),
                Box::new(self.comp(default, s, depth)),
            ),
            Expr::If(x, a, b) => Expr::If(
                x.clone(),
                Box::new(self.comp(a, s, depth)),
                Box::new(self.comp(b, s, depth)),
            ),
            Expr::Apply(f, args) => match self.closure(f) {
                Some(Expr::Closure(l, caps))
                    if !self.fits(&l)
                        && self.cx.program.lambdas[l.0 as usize].params as usize == args.len()
                        && let Some(twin) = self.outlined(&l, &caps) =>
                {
                    let mut args: Vec<Expr> = caps.iter().chain(args).cloned().collect();
                    args.push(Expr::Local(s));
                    Expr::Call(twin, args)
                }
                Some(Expr::Closure(l, _)) if !self.fits(&l) && self.overrun(l) => {
                    self.residual(c, s)
                }
                Some(Expr::Closure(l, caps)) => match self.inline(l, &caps, args) {
                    Some((lets, body)) => {
                        let body = self.comp(&body, s, depth);
                        with_used_lets(lets, body)
                    }
                    None => self.residual(c, s),
                },
                _ => self.apply_direct(f, args, s),
            },
            Expr::Unreachable => Expr::Unreachable,
            _ => self.residual(c, s),
        }
    }

    /// Lambda `l` applied to `args`, moved into this frame: the bindings of
    /// its captures and parameters, and its body.
    fn inline(
        &mut self,
        l: LambdaId,
        caps: &[Expr],
        args: &[Expr],
    ) -> Option<(Vec<(Slot, Expr)>, Expr)> {
        let lambda = &self.cx.program.lambdas[l.0 as usize];
        if lambda.dispatch || lambda.params as usize != args.len() {
            return None;
        }
        self.size += size(&lambda.body.expr);
        let base = self.frame(lambda.body.frame);
        let slots: Vec<Slot> = caps.iter().map(|_| self.fresh()).collect();
        // `rename` is a walk of its own, bounded by its own depth, so it
        // starts from 0 wherever `T` is: deep in an inlined body, `T`'s
        // depth plus the lambda's would otherwise pass the limit and leave
        // a residual fold on the hot path. The stack stays bounded, by
        // twice the limit.
        let body = rename(&lambda.body.expr, &|x| Some(base + x), &slots, 0)?;
        let mut lets: Vec<(Slot, Expr)> = slots.into_iter().zip(caps.iter().cloned()).collect();
        lets.extend((0..).map(|i| base + i).zip(args.iter().cloned()));
        for (slot, value) in &lets {
            self.learn(*slot, value);
        }
        Some((lets, body))
    }

    /// `T(bind(c₁, k), s)`.
    fn bind(&mut self, first: &Expr, k: &Expr, s: Slot, depth: usize) -> Expr {
        let program = self.cx.program;
        if matches!(k, Expr::DoneK) {
            return self.comp(first, s, depth);
        }
        // It moves into the scope of what `first` binds.
        let k = &self.fresh_binders(k);
        let head = self.comp(first, s, depth);
        let s1 = self.fresh();
        let known = self.closure(k);
        match known.as_ref().unwrap_or(k) {
            Expr::Closure(l, caps) if program.lambdas[l.0 as usize].params == 1 => {
                let lambda = &program.lambdas[l.0 as usize];
                // Once inlining it would make this body too large, or deep
                // in a straight line of operations, the continuation is
                // called, as its own twin translated from depth 0
                // ([`BUDGET`], [`OUTLINE_DEPTH`]).
                if (!self.fits(l) || depth > OUTLINE_DEPTH)
                    && let Some(twin) = self.outlined(l, caps)
                {
                    let x = self.fresh();
                    let mut args = caps.clone();
                    args.push(Expr::Local(x));
                    args.push(Expr::Local(s1));
                    return self.seq(head, x, s1, Expr::Call(twin, args), None);
                }
                if !self.fits(l) && self.overrun(*l) {
                    let x = self.fresh();
                    let applied = Expr::Apply(Box::new(k.clone()), vec![Expr::Local(x)]);
                    let rest = self.residual(&applied, s1);
                    return self.seq(head, x, s1, rest, None);
                }
                if !lambda.dispatch {
                    self.size += size(&lambda.body.expr);
                    let base = self.frame(lambda.body.frame);
                    let slots: Vec<Slot> = caps.iter().map(|_| self.fresh()).collect();
                    if let Some(body) = rename(&lambda.body.expr, &|x| Some(base + x), &slots, 0) {
                        let lets: Vec<(Slot, Expr)> =
                            slots.into_iter().zip(caps.iter().cloned()).collect();
                        for (slot, value) in &lets {
                            self.learn(*slot, value);
                        }
                        let rest = self.comp(&body, s1, depth);
                        let out = self.seq(head, base, s1, rest, None);
                        return with_used_lets(lets, out);
                    }
                }
            }
            Expr::Global(f) | Expr::PartialApp(f, _) => {
                let held: &[Expr] = match k {
                    Expr::PartialApp(_, held) => held,
                    _ => &[],
                };
                if program.globals[f.0 as usize].kind.params() as usize == held.len() + 1
                    && let Some(twin) = self.twin(*f)
                {
                    let x = self.fresh();
                    let slots: Vec<Slot> = held.iter().map(|_| self.fresh()).collect();
                    let mut args: Vec<Expr> = slots.iter().map(|s| Expr::Local(*s)).collect();
                    args.push(Expr::Local(x));
                    args.push(Expr::Local(s1));
                    let out = self.seq(head, x, s1, Expr::Call(twin, args), None);
                    return with_lets(slots.into_iter().zip(held.iter().cloned()).collect(), out);
                }
            }
            _ => {}
        }
        let x = self.fresh();
        let rest = self.apply_direct(k, &[Expr::Local(x)], s1);
        self.seq(head, x, s1, rest, None)
    }

    /// An operation answered in place: its clause, selected by matching the
    /// dispatch on the known operation. `None` if the operation isn't a
    /// known constructor.
    fn operation(&mut self, op: &Expr, s: Slot) -> Option<Expr> {
        let program = self.cx.program;
        // As the handler's row has it, under the catches' abilities if
        // there are any, which is how a `Raised` carries it.
        // An operation the optimiser lifted out as a constant
        // (`lower.%1 = R(L(%get(UnitValue)))`) is read in place.
        let op = match op {
            Expr::Global(g)
                if let GlobalKind::Constant { body } = &program.globals[g.0 as usize].kind
                    && body.frame == 0
                    && only_built(&body.expr) =>
            {
                &body.expr
            }
            _ => op,
        };
        let view = &self.twins.views[self.conv];
        let raised = maps::rename_operation(self.cx.plus, &view.rules, op)?;
        let mut op = &raised;
        for ability in view.catches.iter().rev() {
            let Expr::Ctor(t, side, inner) = op else {
                return None;
            };
            let [inner] = &inner[..] else {
                return None;
            };
            if *t != self.cx.plus || *side == REQUEST {
                return None;
            }
            if *side == program.shapes.left {
                // The catch's own: its clause never resumes. Code of
                // another row (below) has another type here, and is left
                // to a residual fold in the same way.
                return match inner {
                    Expr::Ctor(a, _, _) if a == ability => Some(Expr::Ctor(
                        self.cx.step,
                        RAISED,
                        vec![raised.clone(), Expr::Local(s)],
                    )),
                    _ => None,
                };
            }
            op = inner;
        }
        let d = &program.lambdas[self.conv().dispatch.0 as usize].body;
        let mut known: HashMap<Slot, &Expr> = HashMap::default();
        known.insert(OP, op);
        let mut lets: Vec<(Slot, Expr)> = Vec::new();
        let mut e = &d.expr;
        while let Expr::Match(x, MatchKind::Data(t), arms) = e
            && let Expr::Local(v) = **x
            && let Some(Expr::Ctor(t2, tag, fields)) = known.get(&v).copied()
            && t2 == t
        {
            let arm = arms.iter().find(|a| a.ctor == *tag)?;
            for (i, slot) in &arm.fields {
                let field = fields.get(*i as usize)?;
                lets.push((*slot, field.clone()));
                known.insert(*slot, field);
            }
            e = &arm.body;
        }
        // An operation of an ability this handler doesn't have: the code
        // around it is of another row. A table asks for a twin of every
        // lambda of its arity ([`T::table`]), whatever its row, since the
        // IR has no rows; one of another row is never applied under this
        // handler, so its twin would never run. But the clause's answer is
        // not of the type that follows it, and nothing downstream should
        // read such code. A residual fold keeps it out of the table.
        if let Expr::Match(x, MatchKind::Data(_), _) = e
            && let Expr::Local(v) = **x
            && matches!(known.get(&v), Some(Expr::Ctor(..)))
        {
            return None;
        }
        // Around partial code, an operation of another ability: nothing
        // at the site would answer it ([`partial::fuse`]).
        if self.partial() && matches!(e, Expr::Unreachable) {
            return None;
        }
        match classify(e)? {
            Kind::Abort => Some(Expr::Ctor(
                self.cx.step,
                RAISED,
                vec![raised.clone(), Expr::Local(s)],
            )),
            Kind::Tail => {
                self.work.get_mut().answered += 1;
                self.size += size(e);
                let base = self.frame(d.frame.max(4));
                let body = rename(e, &|x| Some(base + x), &[], 0)?;
                // A walk of its own, like `rename`'s.
                let mut body = self.jumps(body, base + JUMP, 0)?;
                if self.partial() {
                    // A function the operation carries, applied by its
                    // clause (`State.modify`'s): the optimiser, which
                    // inlines it into other twins, doesn't run over these.
                    for (slot, field) in &lets {
                        if let Some(Expr::Closure(l, caps)) = self.closure(field) {
                            body = self.applied(body, base + slot, l, &caps);
                        }
                    }
                }
                let mut bound = vec![(base + STATE, Expr::Local(s))];
                if mentions(e, OP) {
                    bound.push((base + OP, op.clone()));
                }
                bound.extend(
                    lets.into_iter()
                        .filter(|(slot, _)| mentions(e, *slot))
                        .map(|(slot, v)| (base + slot, v)),
                );
                Some(if self.partial() {
                    with_used_lets(bound, body)
                } else {
                    with_lets(bound, body)
                })
            }
        }
    }

    /// `e` with each `apply slot(args)` in it replaced by the body of lambda
    /// `l`, a closure of which with captures `caps` is what `slot` holds.
    fn applied(&mut self, mut e: Expr, slot: Slot, l: LambdaId, caps: &[Expr]) -> Expr {
        // The slots that hold it: the clause's lambdas captured it, and a
        // capture read here is a `let` of the slot.
        let mut holders = vec![slot];
        loop {
            let before = holders.len();
            super::walk_expr(&e, |e| {
                if let Expr::Let(x, v, _) = e
                    && matches!(**v, Expr::Local(y) if holders.contains(&y))
                    && !holders.contains(x)
                {
                    holders.push(*x);
                }
            });
            if holders.len() == before {
                break;
            }
        }
        let mut stack = vec![&mut e];
        while let Some(e) = stack.pop() {
            if let Expr::Apply(f, args) = e
                && matches!(**f, Expr::Local(x) if holders.contains(&x))
                && let Some((lets, body)) = self.inline(l, caps, args)
            {
                *e = with_lets(lets, body);
                continue;
            }
            children_mut(e, &mut stack);
        }
        e
    }

    /// `T(handle c with inner, s)` for an inner handler transparent for this
    /// convention (§2.8): each of its clauses either performs its operation
    /// again unchanged ([`forwards_same`]), or never resumes and catches an
    /// operation that is Abort here too. Code under it then performs
    /// operations exactly as under the convention alone, so it is `T(c,
    /// s)`, and the inner handle site is a match on that: `Done` runs the
    /// inner return clause, `Raised` the inner clause for the operation,
    /// which passes a forwarded one on. `None` if it isn't transparent.
    fn forwarding(
        &mut self,
        ret: &Expr,
        dispatch: &Expr,
        table: &Expr,
        c: &Expr,
        s: Slot,
        depth: usize,
    ) -> Option<Expr> {
        let program = self.cx.program;
        let (Expr::Closure(rl, rcaps), Expr::Closure(dl, dcaps), Expr::Lit(Lit::Text(table))) =
            (ret, dispatch, table)
        else {
            return None;
        };
        let (r, d) = (
            &program.lambdas[rl.0 as usize],
            &program.lambdas[dl.0 as usize],
        );
        if r.params != 1 || r.dispatch || d.params != 2 || !d.dispatch {
            return None;
        }
        // In another view the operations it forwards have other names.
        let view = &self.twins.views[self.conv];
        if !view.maps.is_empty() || !view.catches.is_empty() {
            return None;
        }
        let (ability, aborts) = self.conv().ability.clone()?;
        let left = program.shapes.left;
        let (inner, ops) = ability_of(&d.body.expr, 0, self.cx.plus, left)?;
        if inner != ability {
            return None;
        }
        let forwarded: Vec<bool> = (ops.iter())
            .map(|a| forwards_same(table, a.ctor, left))
            .collect();
        for (arm, forward) in ops.iter().zip(&forwarded) {
            if !forward && (mentions(&arm.body, 1) || !aborts.contains(&arm.ctor)) {
                return None;
            }
        }
        // The inner lambdas' frames and captures, moved into this one.
        self.size += size(&r.body.expr) + size(&d.body.expr);
        let rbase = self.frame(r.body.frame);
        let rslots: Vec<Slot> = rcaps.iter().map(|_| self.fresh()).collect();
        let ret_body = rename(&r.body.expr, &|x| Some(rbase + x), &rslots, 0)?;
        let dbase = self.frame(d.body.frame.max(2));
        let dslots: Vec<Slot> = dcaps.iter().map(|_| self.fresh()).collect();
        let mut handler = rename(&d.body.expr, &|x| Some(dbase + x), &dslots, 0)?;
        let (s1, s2) = (self.fresh(), self.fresh());
        // What a raised operation runs: its clause, or for a forwarded one
        // the same `Raised`; nothing else in the row can be raised.
        let Expr::Match(_, _, arms) = &mut handler else {
            return None;
        };
        for arm in arms.iter_mut() {
            if arm.ctor != left {
                arm.body = Expr::Unreachable;
                continue;
            }
            let Expr::Match(_, _, clauses) = &mut arm.body else {
                return None;
            };
            for (clause, forward) in clauses.iter_mut().zip(&forwarded) {
                clause.body = if *forward {
                    Expr::Ctor(
                        self.cx.step,
                        RAISED,
                        vec![Expr::Local(dbase), Expr::Local(s2)],
                    )
                } else {
                    let body = std::mem::replace(&mut clause.body, Expr::Unreachable);
                    self.comp(&body, s2, depth)
                };
            }
        }
        let first = self.comp(c, s, depth);
        let rest = self.comp(&ret_body, s1, depth);
        let out = self.seq(first, rbase, s1, rest, Some((dbase, s2, handler)));
        let mut lets: Vec<(Slot, Expr)> = rslots.into_iter().zip(rcaps.iter().cloned()).collect();
        lets.extend(dslots.into_iter().zip(dcaps.iter().cloned()));
        self.twins.read.insert(*dl);
        Some(with_lets(lets, out))
    }

    /// `T(handle c with inner, s)` for an inner handler of another ability
    /// that catches (docs/proposals/open-row-handlers.md §2.2; SW-7581):
    /// none of its own clauses resumes, and it passes every other operation
    /// on unchanged ([`passes_on`]), as `Fail.toResult` does inside `State`
    /// code. Its result must be a computation of the row around it, so that
    /// its clauses are code `T` reads.
    ///
    /// Code under it then meets the convention's handler exactly as code
    /// around it does, and an operation of the catch's ends it there with
    /// nothing after it run: `T(c, s)` in the view under the catch
    /// ([`View::catches`]) gives `Done`, or `Raised` with the state as it
    /// was at that operation. The handle site is a match on that: `Done`
    /// runs the inner return clause and a raised operation of the catch's
    /// its clause, each from that state, since the convention's handler is
    /// outside the catch; any other raised operation goes on outwards,
    /// named as the row around the catch has it. `None` if it isn't such a
    /// handler.
    ///
    /// `table` is the fold's [`crate::effect::Forwards`], if it has one. A
    /// handler written for one row passes the other operations on renamed
    /// for the row around it; the table then has that renaming, which the
    /// runtime trusts to skip the forward, and it is read from there.
    fn caught(
        &mut self,
        ret: &Expr,
        dispatch: &Expr,
        table: Option<&Expr>,
        c: &Expr,
        s: Slot,
        depth: usize,
    ) -> Option<Expr> {
        let program = self.cx.program;
        let (Some(Expr::Closure(rl, rcaps)), Some(Expr::Closure(dl, dcaps))) =
            (self.closure(ret), self.closure(dispatch))
        else {
            return None;
        };
        let (r, d) = (
            &program.lambdas[rl.0 as usize],
            &program.lambdas[dl.0 as usize],
        );
        if r.params != 1 || r.dispatch || d.params != 2 || !d.dispatch {
            return None;
        }
        let (left, right) = (program.shapes.left, program.shapes.right);
        // The dispatch's parameters: the operation and `k`.
        let (operation, k) = (0, 1);
        let Expr::Match(x, MatchKind::Data(t), arms) = &d.body.expr else {
            return None;
        };
        if *t != self.cx.plus || !matches!(**x, Expr::Local(o) if o == operation) || arms.len() != 2
        {
            return None;
        }
        let own = arms.iter().find(|a| a.ctor == left)?;
        let rest = arms.iter().find(|a| a.ctor == right)?;
        let (&[(0, own_op)], &[(0, rest_op)]) = (&own.fields[..], &rest.fields[..]) else {
            return None;
        };
        let Expr::Match(y, MatchKind::Data(ability), _) = &own.body else {
            return None;
        };
        if !matches!(**y, Expr::Local(o) if o == own_op) || mentions(&own.body, k) {
            return None;
        }
        let renamed = match table {
            Some(Expr::Lit(Lit::Text(table))) => forward_rules(table),
            Some(_) => return None,
            None => None,
        };
        let passed = match renamed {
            Some(rules) => rules,
            None if passes_on(program, self.cx.comp, &rest.body, rest_op, k) => maps::identity(),
            None => return None,
        };
        let view = self.view_caught(*ability, &passed)?;
        // The inner lambdas' frames and captures, moved into this one.
        self.size += size(&r.body.expr) + size(&d.body.expr);
        let rbase = self.frame(r.body.frame);
        let rslots: Vec<Slot> = rcaps.iter().map(|_| self.fresh()).collect();
        let ret_body = rename(&r.body.expr, &|x| Some(rbase + x), &rslots, 0)?;
        let dbase = self.frame(d.body.frame.max(2));
        let dslots: Vec<Slot> = dcaps.iter().map(|_| self.fresh()).collect();
        let mut handler = rename(&d.body.expr, &|x| Some(dbase + x), &dslots, 0)?;
        let (s1, s2) = (self.fresh(), self.fresh());
        let Expr::Match(_, _, arms) = &mut handler else {
            return None;
        };
        for arm in arms.iter_mut() {
            if arm.ctor == left {
                let Expr::Match(_, _, clauses) = &mut arm.body else {
                    return None;
                };
                for clause in clauses.iter_mut() {
                    let body = std::mem::replace(&mut clause.body, Expr::Unreachable);
                    clause.body = self.comp(&body, s2, depth);
                }
            } else {
                arm.body = Expr::Ctor(
                    self.cx.step,
                    RAISED,
                    vec![Expr::Local(dbase + rest_op), Expr::Local(s2)],
                );
            }
        }
        let outer = std::mem::replace(&mut self.conv, view);
        let first = self.comp(c, s, depth);
        self.conv = outer;
        let rest = self.comp(&ret_body, s1, depth);
        let out = self.seq(
            first,
            rbase,
            s1,
            rest,
            Some((dbase + operation, s2, handler)),
        );
        let mut lets: Vec<(Slot, Expr)> = rslots.into_iter().zip(rcaps.iter().cloned()).collect();
        lets.extend(dslots.into_iter().zip(dcaps.iter().cloned()));
        self.twins.read.insert(dl);
        Some(with_lets(lets, out))
    }

    /// A Tail clause's body with each `jump(v, s′)` in tail position read as
    /// `Done(v, s′)`.
    fn jumps(&self, e: Expr, jump: Slot, depth: usize) -> Option<Expr> {
        if depth > MAX_DEPTH {
            return None;
        }
        let depth = depth + 1;
        Some(match e {
            Expr::Apply(f, mut args) if matches!(*f, Expr::Local(j) if j == jump) => {
                let st = args.pop()?;
                let v = args.pop()?;
                self.done(v, st)
            }
            Expr::Let(x, v, b) => Expr::Let(x, v, Box::new(self.jumps(*b, jump, depth)?)),
            Expr::Match(x, kind, arms) => Expr::Match(
                x,
                kind,
                arms.into_iter()
                    .map(|arm| {
                        Some(Arm {
                            ctor: arm.ctor,
                            fields: arm.fields,
                            body: self.jumps(arm.body, jump, depth)?,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            ),
            Expr::NumSwitch(x, cases, default) => Expr::NumSwitch(
                x,
                cases
                    .into_iter()
                    .map(|(n, e)| Some((n, self.jumps(e, jump, depth)?)))
                    .collect::<Option<Vec<_>>>()?,
                Box::new(self.jumps(*default, jump, depth)?),
            ),
            Expr::If(c, t, f) => Expr::If(
                c,
                Box::new(self.jumps(*t, jump, depth)?),
                Box::new(self.jumps(*f, jump, depth)?),
            ),
            Expr::Unreachable => Expr::Unreachable,
            _ => return None,
        })
    }

    /// Whether inlining lambda `l` keeps this body within [`BUDGET`].
    fn fits(&self, l: &LambdaId) -> bool {
        self.size + size(&self.cx.program.lambdas[l.0 as usize].body.expr) <= BUDGET
    }

    /// Counts lambda `l`, about to be inlined into a body it doesn't fit
    /// because it can have no twin, and says whether such lambdas have added
    /// the twins' allowance once more: it is then run by a residual fold.
    /// Several branches may go on with one lambda, which a twin would be made
    /// for once and inlining copies into each, so without a limit a chain of
    /// them doubles the code at every step (SW-9255).
    fn overrun(&mut self, l: LambdaId) -> bool {
        self.twins.over += size(&self.cx.program.lambdas[l.0 as usize].body.expr);
        self.twins.over > self.twins.allowance
    }

    /// The twin to call in place of inlining lambda `l` with captures
    /// `caps`: one for the constructors without fields among them.
    fn outlined(&mut self, l: &LambdaId, caps: &[Expr]) -> Option<GlobalId> {
        if self.cx.program.lambdas[l.0 as usize].dispatch {
            return None;
        }
        let consts: Vec<(Slot, TypeId, u32)> = (caps.iter().enumerate())
            .filter_map(|(i, a)| Some((i as Slot, self.constant(a)?)))
            .map(|(i, (t, tag))| (i, t, tag))
            .collect();
        self.twin_of(Of::Lambda(*l, consts.into()))
    }

    /// The twin of function `g` for this convention, asked for if new.
    fn twin(&mut self, g: GlobalId) -> Option<GlobalId> {
        self.twin_called(g, &[])
    }

    /// The twin of function `g` for a call with `args`: one for the
    /// constructors without fields among them, put in first.
    fn twin_called(&mut self, g: GlobalId, args: &[Expr]) -> Option<GlobalId> {
        if !matches!(
            self.cx.program.globals[g.0 as usize].kind,
            GlobalKind::Function { .. }
        ) {
            return None;
        }
        let consts: Vec<(Slot, TypeId, u32)> = (args.iter().enumerate())
            .filter_map(|(i, a)| Some((i as Slot, self.constant(a)?)))
            .map(|(i, (t, tag))| (i, t, tag))
            .collect();
        self.twin_of(Of::Fun(g, consts.into()))
    }

    /// `e`'s value, if it is a constructor without fields, of a type that
    /// isn't a computation's.
    fn constant(&self, e: &Expr) -> Option<(TypeId, u32)> {
        match e {
            Expr::Ctor(t, tag, f) if f.is_empty() && *t != self.cx.comp => Some((*t, *tag)),
            Expr::Local(x) => self.consts.get(x).copied(),
            _ => None,
        }
    }

    fn twin_of(&mut self, of: Of) -> Option<GlobalId> {
        if let Some(id) = self.twins.ids.get(&(of.clone(), self.conv)) {
            return Some(*id);
        }
        if self.twins.skip.contains(&(of.clone(), self.conv)) {
            return None;
        }
        let cost = match &of {
            Of::Fun(g, _) => match &self.cx.program.globals[g.0 as usize].kind {
                GlobalKind::Function { body, .. } => size(&body.expr),
                _ => 0,
            },
            Of::Lambda(l, _) => size(&self.cx.program.lambdas[l.0 as usize].body.expr),
            Of::Arm(g, member) => {
                arm_of(self.cx.program, *g, *member).map_or(0, |(_, _, arm)| size(&arm.body))
            }
        };
        if self.twins.ids.len() >= MAX_TWINS || self.twins.spent >= self.twins.allowance {
            self.twins.refused += 1;
            return None;
        }
        self.twins.spent += cost;
        let id = self.global_id();
        self.twins.ids.insert((of.clone(), self.conv), id);
        self.twins.todo.push((of, self.conv, id));
        Some(id)
    }

    fn global_id(&mut self) -> GlobalId {
        self.twins.next += 1;
        GlobalId(self.twins.next - 1)
    }

    /// This convention's table of direct entries for closures applied to
    /// `arity` arguments: its constant and index, made on first use, with
    /// a twin asked for every lambda of that arity the program makes
    /// closures of whose body may be a computation. `None` if there is no
    /// such lambda.
    fn table(&mut self, arity: u32) -> Option<Table> {
        let key = (self.conv, arity);
        if let Some(table) = self.twins.tables.get(&key) {
            return table.clone();
        }
        let program = self.cx.program;
        let lambdas: Vec<LambdaId> = (self.cx.closures.iter())
            .map(|(l, _, _)| *l)
            .filter(|l| {
                let lambda = &program.lambdas[l.0 as usize];
                !lambda.dispatch
                    && self.cx.as_values[l.0 as usize]
                    && lambda.params == arity
                    && !gives_a_value(&lambda.body.expr, self.cx.comp)
            })
            .take(MAX_TABLE)
            .collect();
        let functions: Vec<GlobalId> = (self.cx.fun_values.iter().copied())
            .filter(|g| match &program.globals[g.0 as usize].kind {
                GlobalKind::Function { params, body } => {
                    *params == arity && !gives_a_value(&body.expr, self.cx.comp)
                }
                _ => false,
            })
            .take(MAX_TABLE - lambdas.len())
            .collect();
        // A twin not worth making has a residual fold or calls one that
        // does, so it wouldn't be listed; `None` below is the allowance's.
        let skip = |of: &Of| self.twins.skip.contains(&(of.clone(), self.conv));
        let lambdas: Vec<LambdaId> = (lambdas.into_iter())
            .filter(|l| !skip(&Of::Lambda(*l, Rc::from([]))))
            .collect();
        let functions: Vec<GlobalId> = (functions.into_iter())
            .filter(|g| !skip(&Of::Fun(*g, Rc::from([]))))
            .collect();
        let mut entries = Vec::new();
        for l in lambdas {
            let Some(twin) = self.twin_of(Of::Lambda(l, Rc::from([]))) else {
                break;
            };
            entries.push((Key::Lambda(l), twin));
        }
        for g in functions {
            let Some(twin) = self.twin_of(Of::Fun(g, Rc::from([]))) else {
                break;
            };
            entries.push((Key::Global(g), twin));
        }
        // The constant and the index are made once every twin is, listing
        // only those that are wholly direct ([`finish_tables`]); until
        // then the index is empty.
        let table = if entries.is_empty() {
            None
        } else {
            let id = self.global_id();
            self.twins.pending.push((id, entries));
            Some((id, Rc::from("")))
        };
        self.twins.tables.insert(key, table.clone());
        table
    }

    /// `T(apply g(args), s)` for a function value `g` not known here: its
    /// direct entry, if its closure's lambda has one, with the arguments
    /// and the state; otherwise the residual fold (§2.6).
    fn apply_direct(&mut self, g: &Expr, args: &[Expr], s: Slot) -> Expr {
        let apply = |g: Expr, args: Vec<Expr>| Expr::Apply(Box::new(g), args);
        if self.partial() {
            // A direct entry's fallback is a residual fold.
            return self.residual(&apply(g.clone(), args.to_vec()), s);
        }
        let table = if entries_enabled() {
            self.table(args.len() as u32)
        } else {
            None
        };
        let Some((table, index)) = table else {
            return self.residual(&apply(g.clone(), args.to_vec()), s);
        };
        self.size += LOOKUP_SIZE;
        let f = self.fresh();
        let slots: Vec<Slot> = args.iter().map(|_| self.fresh()).collect();
        let (entry, twin) = (self.fresh(), self.fresh());
        let locals: Vec<Expr> = slots.iter().map(|x| Expr::Local(*x)).collect();
        let mut direct = locals.clone();
        direct.push(Expr::Local(s));
        let fallback = self.fold(&apply(Expr::Local(f), locals), s);
        let lookup = Expr::Prim(
            PrimOp::DirectEntry,
            vec![
                Expr::Local(f),
                Expr::Lit(Lit::Text(index)),
                Expr::Global(table),
            ],
        );
        let choose = Expr::Match(
            Box::new(Expr::Local(entry)),
            MatchKind::Data(self.cx.step),
            vec![
                unreachable(DONE),
                unreachable(RAISED),
                Arm {
                    ctor: ENTRY,
                    fields: vec![(0, twin)],
                    body: apply(Expr::Local(twin), direct),
                },
                Arm {
                    ctor: NO_ENTRY,
                    fields: vec![],
                    body: fallback,
                },
            ],
        );
        let mut lets = vec![(f, g.clone())];
        lets.extend(slots.into_iter().zip(args.iter().cloned()));
        lets.push((entry, lookup));
        with_lets(lets, choose)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text::Text;

    /// Twins `Nat(10)`, `Nat(11)`; an index with lambdas 0 (twin 1) and 1
    /// (none), then functions 0 (twin 0) and 1 (none).
    const INDEX: &str = "000000100001----0000----";

    fn closure(lambda: u32, captures: Vec<Value>) -> Value {
        Value::Fun(new_fun(Fun::Closure {
            lambda,
            captures: captures.into(),
        }))
    }

    fn lookup(g: Value, index: &str) -> Value {
        let table = Value::data(0, [Value::Nat(10), Value::Nat(11)]);
        entry(&g, &Value::text(Text::from(index.to_string())), &table)
    }

    fn entered(v: &Value) -> Option<&Value> {
        match v {
            Value::Data(ENTRY, fields) => Some(&fields[0]),
            _ => None,
        }
    }

    #[test]
    fn stats_count_copies_of_twins() {
        let function = |name: &str, expr| Global {
            name: name.into(),
            def: DefId(0),
            kind: GlobalKind::Function {
                params: 1,
                body: Body { frame: 1, expr },
            },
            reuse: Reuse::default(),
        };
        let one = || Expr::Local(0);
        let globals = [
            function("f", one()),
            function("f[handled]", one()),
            function("f[handled][3]", one()),
            function("f[_][Nil][handled][7]", one()),
            function("g[2]", one()),
        ];
        let got = stats_of(&globals);
        assert_eq!((got.twins, got.size), (3, 3));
    }

    #[test]
    fn a_closure_or_function_the_index_lists_enters_its_twin() {
        let hit = lookup(closure(0, vec![]), INDEX);
        assert!(matches!(entered(&hit), Some(Value::Nat(11))), "{hit:?}");
        let hit = lookup(Value::Fun(new_fun(Fun::Global(0))), INDEX);
        assert!(matches!(entered(&hit), Some(Value::Nat(10))), "{hit:?}");
    }

    #[test]
    fn captures_are_applied_to_the_twin() {
        let hit = lookup(closure(0, vec![Value::Nat(5)]), INDEX);
        let Some(Value::Fun(f)) = entered(&hit) else {
            panic!("{hit:?}");
        };
        assert!(
            matches!(&**f, Fun::Pap { head: Value::Nat(11), args } if matches!(&args[..], [Value::Nat(5)])),
            "{f:?}"
        );
    }

    #[test]
    fn every_miss_is_no_entry() {
        let misses = [
            // Listed as `----`.
            (closure(1, vec![]), INDEX),
            (Value::Fun(new_fun(Fun::Global(1))), INDEX),
            // Past the index's end.
            (closure(5, vec![]), INDEX),
            (Value::Fun(new_fun(Fun::Global(9))), INDEX),
            // A twin's place past the table.
            (closure(0, vec![]), "0000000C0009"),
            // A malformed or truncated index.
            (closure(0, vec![]), "zz"),
            (closure(0, vec![]), "0000"),
            (closure(0, vec![]), "00000099000100"),
            (closure(0, vec![]), "0000000C000x"),
            // Not a closure or a function.
            (
                Value::Fun(new_fun(Fun::Pap {
                    head: closure(0, vec![]),
                    args: vec![Value::Nat(1)].into(),
                })),
                INDEX,
            ),
            (Value::Nat(3), INDEX),
        ];
        for (g, index) in misses {
            let miss = lookup(g.clone(), index);
            assert!(
                matches!(miss, Value::Tag(NO_ENTRY)),
                "{g:?} in {index}: {miss:?}"
            );
        }
    }

    /// A fold's table has the renaming of its generated forward after the
    /// `|`, if the runtime skips that forward; under a catch the catch's
    /// own operations keep their `L` and the rest are renamed inside `R`.
    #[test]
    fn a_catchs_renaming_is_read_from_its_table() {
        let rule = |from: &[u32], to: &[u32]| Rule {
            from: from.to_vec(),
            to: to.to_vec(),
        };
        assert_eq!(forward_rules("05-----|0:0;"), Some(vec![rule(&[0], &[0])]));
        assert_eq!(
            forward_rules("05-----|0:10;1:0;"),
            Some(vec![rule(&[0], &[1, 0]), rule(&[1], &[0])])
        );
        assert_eq!(forward_rules("05-----"), None);
        assert_eq!(forward_rules("05-----|0:2;"), None);
        assert_eq!(
            maps::under_catch(&[rule(&[0], &[1, 0]), rule(&[1], &[0])], 0, 1),
            vec![
                rule(&[0], &[0]),
                rule(&[1, 0], &[1, 1, 0]),
                rule(&[1, 1], &[1, 0])
            ]
        );
        assert_eq!(maps::under_catch(&maps::identity(), 0, 1), maps::identity());
    }

    #[test]
    fn forwards_same_reads_one_record_per_clause() {
        // Width 6: a field letter, the tag in four hex digits, one wrap.
        let table = "06------n00011";
        assert!(forwards_same(table, 1, 1));
        assert!(!forwards_same(table, 1, 0), "another ability's wrap");
        assert!(!forwards_same(table, 0, 0), "a clause that isn't skipped");
        assert!(!forwards_same(table, 2, 1), "past the table");
        // The record's tag must be the clause's own.
        assert!(!forwards_same("06n00021", 0, 1));
        // Padding dots don't count as wraps; two wraps do.
        assert!(forwards_same("08n00001..", 0, 1));
        assert!(!forwards_same("08n000012.", 0, 1));
        // Too narrow to hold a wrap, a rule section, a malformed width.
        assert!(!forwards_same("05n0001", 0, 1));
        assert!(!forwards_same("06n00011|0:1;.", 1, 1), "the rules section");
        assert!(!forwards_same("zzn00011", 0, 1));
    }
}
