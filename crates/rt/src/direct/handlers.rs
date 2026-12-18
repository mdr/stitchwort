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
//! (fusion's state handler, `Parse.runFrom`'s shape), with `ret` and
//! `dispatch` lambdas that capture nothing. It is identified by its two
//! lambdas, so every inlined copy of one library handler shares one
//! convention and one set of twins.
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
//! | `handle c with inner`, `inner` transparent (§2.8: every clause forwards its operation unchanged, or never resumes and catches one that is Abort here) | `match T(c, s) { Done(v, s₁) => T(inner's return clause on v, s₁); Raised(o, s₁) => T(inner's clause for o, s₁), or the same `Raised` if it forwards o }` |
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
//! **Closures' direct entries** (§2.6), off unless
//! `STITCHWORT_DIRECT_ENTRY=1` ([`entries_enabled`]): a function value
//! applied under the handler is looked up with [`PrimOp::DirectEntry`] in
//! a constant table of lambda twins (captures, parameters, then the state);
//! a closure of a listed lambda runs its twin, anything else the residual
//! fold. Off, every such apply is the residual fold.
//!
//! A table lists only *wholly direct* twins ([`finish_tables`]): an entry
//! whose twin still holds a residual fold would start a new handler on
//! every call (§2.6). Past a few binds deep, a bind's continuation is a
//! call of its lambda's twin instead of inlined ([`OUTLINE`]), so twins
//! stay small enough for native code to compile well, and a long straight
//! line of operations doesn't end in a fold at the depth limit. A call
//! passing constructors without fields gets a twin for them (§2.7, row
//! constants first: `List.find[Ops][Total]`), where a `match` on one is
//! taken at compile time.
//!
//! **Why entries are still off by default:** with them, Day 18's hot path
//! runs wholly direct (every lookup finds an entry), and the machine runs
//! it faster, but native code runs it about 1.7 times slower than the
//! effect runtime: the twins are large (1,500 slots, frames of 7.7 KB),
//! and `level`'s own code takes 60% of the samples. See the performance
//! log (SW-7250).
//!
//! **Not yet:** a second run of the optimiser over the twins (slot reuse,
//! smaller frames); lambda twins with known captures.
//!
//! **Its own depth.** Like the rest of [`super`], the pass bounds its
//! recursion over the IR ([`MAX_DEPTH`]): past it, that computation is a
//! residual fold, and its walks over whole bodies are iterative.

use std::rc::Rc;

use stitchwort_core::DefId;
use stitchwort_core::collections::HashMap;

use super::{MAX_DEPTH, rename, with_lets};
use crate::effect::EffectOp;
use crate::ir::{
    Arm, Body, CtorInfo, Expr, Global, GlobalId, GlobalKind, LambdaId, Lit, MatchKind, PrimOp,
    Program, Reuse, Slot, TypeId, TypeInfo,
};
use crate::value::{Fun, Value};
use crate::value_census::new_fun;

/// The marker in a handler twin's name: `Std.Parse.many[handled]`.
/// Profiles name it by its function ([`crate::shared::source_name`]).
pub const MARK: &str = "[handled]";

/// At most this many twins in one program; past it, a call is a residual
/// fold.
const MAX_TWINS: usize = 4096;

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

thread_local! {
    static SWITCH: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    static ENTRIES: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// Whether closures get direct entries (§2.6): off unless
/// `STITCHWORT_DIRECT_ENTRY=1`. With them native code runs Day 18 of 2020
/// 2.7 times faster and Day 3 of 2024 a fifth faster
/// (docs/reviews/SW-7250-native-spike.md); they stay off until the
/// differential tests have run over the examples and AoC with them on.
pub fn entries_enabled() -> bool {
    ENTRIES
        .get()
        .unwrap_or_else(|| std::env::var_os("STITCHWORT_DIRECT_ENTRY").is_some_and(|v| v == "1"))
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
}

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
}

/// The twins asked for so far: `(function, convention)` to the twin's id,
/// and those not yet made.
struct Twins {
    ids: HashMap<(Of, usize), GlobalId>,
    todo: Vec<(Of, usize, GlobalId)>,
    next: u32,
    /// The tables of direct entries asked for: each one's constant, and
    /// the lambdas it may list with their twins.
    pending: Vec<(GlobalId, Vec<(LambdaId, GlobalId)>)>,
    /// The table of direct entries for a convention and an arity: its
    /// constant and its index ([`entry`]); `None` if no lambda qualifies.
    tables: HashMap<(usize, u32), Option<Table>>,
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
    Lambda(LambdaId),
}

/// Parameters known to hold a constructor without fields: the parameter,
/// the type and the tag.
type Consts = Rc<[(Slot, TypeId, u32)]>;

/// How deeply `T` inlines a bind's continuation: past it, the continuation
/// is a call of its lambda's twin ([`T::bind`]). It keeps twins small. A
/// continuation inlined is copied into every branch that reaches it, and
/// native code compiles a body of over 512 instructions or 128 registers
/// several times slower (a register file on the heap, in parts:
/// `stitchwort_native::n1`, "Large bodies"). Day 18 of 2020, in units of
/// 10⁹ instructions for 180 copies of its input, closures' entries on: 256
/// at 100 (twins of up to 4,000 instructions), 61 at 24, 53 at 16 and 12,
/// 56 at 8, 92 at 0 (a call for every bind). 8 leaves room under the 512:
/// the largest twin there has about 370. A limit on the twin's size would
/// fit better than one on depth: Day 3 of 2024's `findAllFuel` is 757
/// instructions at 8, being wide rather than deep.
const OUTLINE: usize = 8;

/// The most twins one table of direct entries holds; a lambda past it has
/// no direct entry.
const MAX_TABLE: usize = 250;

/// `Direct.Step`'s constructors for [`PrimOp::DirectEntry`]'s result.
pub const ENTRY: u32 = 2;
pub const NO_ENTRY: u32 = 3;

/// [`PrimOp::DirectEntry`] on function value `g`: if it is a closure of a
/// lambda that `index` lists (four hex digits per lambda, by its number:
/// its twin's place in `table`, or `----`), `Entry` of that twin with the
/// closure's captures applied; otherwise `NoEntry`. The twin takes the
/// captures, then the lambda's parameters, then the state.
pub fn entry(g: &Value, index: &Value, table: &Value) -> Value {
    let found = || -> Option<Value> {
        let (Value::Fun(f), Value::Text(index), Value::Data(_, twins)) = (g, index, table) else {
            return None;
        };
        let Fun::Closure { lambda, captures } = &**f else {
            return None;
        };
        let at = *lambda as usize * 4;
        let place = hex(index.ascii()?.as_bytes().get(at..at + 4)?)?;
        let twin = twins.get(place as usize)?.clone();
        Some(if captures.is_empty() {
            twin
        } else {
            Value::Fun(new_fun(Fun::Pap {
                head: twin,
                args: captures.clone(),
            }))
        })
    };
    match found() {
        Some(twin) => Value::data(ENTRY, [twin]),
        None => Value::Tag(NO_ENTRY),
    }
}

/// Where a body lives.
#[derive(Clone, Copy)]
enum Place {
    Global(usize),
    Lambda(usize),
    Entry,
}

/// Translates the handle sites of every convention in `program`.
pub(super) fn apply(program: &mut Program, comp: Option<TypeId>, plus: Option<TypeId>) {
    let (Some(comp), Some(plus)) = (comp, plus) else {
        return;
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
    if pairs.is_empty() {
        return;
    }
    let closures = closures(program);
    let (step, table) = add_types(program, comp);
    let mut conventions = Vec::new();
    for (ret, dispatch) in pairs {
        conventions.push(convention(program, plus, step, ret, dispatch));
    }
    // The handle sites, rewritten.
    let n = program.globals.len();
    let mut twins = Twins {
        ids: HashMap::default(),
        todo: Vec::new(),
        next: n as u32,
        pending: Vec::new(),
        tables: HashMap::default(),
    };
    let cx = Cx {
        program,
        comp,
        plus,
        step,
        conventions: &conventions,
        closures,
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
        if let Some(body) = rewrite_sites(&cx, &mut twins, body) {
            rewritten.push((place, body));
        }
    }
    // The twins they call, and those calls.
    let mut made: Vec<Option<Global>> = Vec::new();
    let mut partial: Vec<bool> = Vec::new();
    while let Some((of, conv, id)) = twins.todo.pop() {
        let (twin, hard) = match of {
            Of::Fun(g, consts) => make_twin(&cx, &mut twins, g, &consts, conv),
            Of::Lambda(l) => make_lambda_twin(&cx, &mut twins, l, conv),
        };
        let at = (id.0 as usize) - n;
        if made.len() <= at {
            made.resize_with(at + 1, || None);
            partial.resize(at + 1, false);
        }
        made[at] = Some(twin);
        partial[at] = hard;
    }
    let pending = std::mem::take(&mut twins.pending);
    let tables = finish_tables(n, &made, &partial, pending);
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
}

/// The tables of direct entries, each with its twins and index, listing
/// only wholly direct twins (§2.6: an entry is never partial). A twin is
/// wholly direct if it has no residual fold of its own and every twin it
/// calls is wholly direct: the greatest such set, found by iterating from
/// "all without a residual fold". A lookup's fallback doesn't count, as it
/// runs only for a function value with no entry. `made[i]` is twin
/// `n + i`.
fn finish_tables(
    n: usize,
    made: &[Option<Global>],
    partial: &[bool],
    pending: Vec<(GlobalId, Vec<(LambdaId, GlobalId)>)>,
) -> Vec<(GlobalId, Vec<Expr>, Rc<str>)> {
    let callees: Vec<Vec<usize>> = (made.iter())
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
                        && i < partial.len()
                    {
                        out.push(i);
                    }
                });
            }
            out
        })
        .collect();
    let mut direct: Vec<bool> = partial.iter().map(|p| !p).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for i in 0..direct.len() {
            if direct[i] && callees[i].iter().any(|&j| !direct[j]) {
                direct[i] = false;
                changed = true;
            }
        }
    }
    pending
        .into_iter()
        .map(|(id, entries)| {
            let mut index = String::new();
            let mut fields = Vec::new();
            for (l, twin) in entries {
                if !direct[twin.0 as usize - n] {
                    continue;
                }
                let at = l.0 as usize * 4;
                if index.len() < at {
                    index.push_str(&"-".repeat(at - index.len()));
                }
                index.push_str(&format!("{:04x}", fields.len()));
                fields.push(Expr::Global(twin));
            }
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

/// A handle site: its return clause, dispatch, computation and initial
/// state.
fn site(e: &Expr) -> Option<(LambdaId, LambdaId, &Expr, &Expr)> {
    fn fold(f: &Expr) -> Option<(LambdaId, LambdaId, &Expr)> {
        let Expr::Prim(PrimOp::Effect(EffectOp::RunPure), a) = f else {
            return None;
        };
        let [Expr::Prim(PrimOp::Effect(EffectOp::FoldStateComp), a)] = &a[..] else {
            return None;
        };
        let [Expr::Closure(ret, rc), Expr::Closure(dispatch, dc), c] = &a[..] else {
            return None;
        };
        (rc.is_empty() && dc.is_empty()).then_some((*ret, *dispatch, c))
    }
    match e {
        Expr::Let(x, v, b) => {
            let (ret, dispatch, c) = fold(v)?;
            let Expr::Apply(f, args) = &**b else {
                return None;
            };
            let [s0] = &args[..] else {
                return None;
            };
            (matches!(**f, Expr::Local(y) if y == *x) && !mentions(s0, *x))
                .then_some((ret, dispatch, c, s0))
        }
        Expr::Apply(f, args) => {
            let (ret, dispatch, c) = fold(f)?;
            let [s0] = &args[..] else {
                return None;
            };
            Some((ret, dispatch, c, s0))
        }
        _ => None,
    }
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
        }
        // Otherwise the closed row's end: no operation reaches it.
    }
    Some(())
}

/// The same clauses, to change in place; `rest` replaces the closed row's
/// end too.
fn clauses_of_mut(
    e: &mut Expr,
    op: Slot,
    plus: TypeId,
    left: u32,
    clause: &mut dyn FnMut(&mut Expr),
    rest: bool,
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
            clauses_of_mut(&mut arm.body, f, plus, left, clause, rest);
        } else if rest {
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
            ctor("Entry", &["twin"]),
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
    super::walk_all(program, |e| {
        if let Expr::Closure(l, _) = e {
            found
                .entry(*l)
                .or_insert_with(|| (first.def, first.name.clone()));
        }
    });
    let mut out: Vec<(LambdaId, DefId, Rc<str>)> =
        found.into_iter().map(|(l, (d, n))| (l, d, n)).collect();
    out.sort_by_key(|(l, _, _)| l.0);
    out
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
) -> Convention {
    let left = program.shapes.left;
    let original = &program.lambdas[dispatch.0 as usize];
    let ability = ability_of(&original.body.expr, OP, plus, left).map(|(t, ops)| {
        let aborts = (ops.iter())
            .filter(|a| classify(&a.body) == Some(Kind::Abort))
            .map(|a| a.ctor)
            .collect();
        (t, aborts)
    });
    let mut residual_body = original.body.expr.clone();
    let frame = original.body.frame;
    clauses_of_mut(
        &mut residual_body,
        OP,
        plus,
        left,
        &mut |c| {
            if classify(c) == Some(Kind::Abort) {
                *c = Expr::Ctor(step, RAISED, vec![Expr::Local(OP), Expr::Local(STATE)]);
            }
        },
        false,
    );
    let mut aborts = original.body.expr.clone();
    clauses_of_mut(
        &mut aborts,
        OP,
        plus,
        left,
        &mut |c| {
            if classify(c) != Some(Kind::Abort) {
                *c = Expr::Unreachable;
            }
        },
        true,
    );
    let residual_ret = LambdaId(program.lambdas.len() as u32);
    program.lambdas.push(crate::ir::Lambda {
        params: 2,
        captures: 0,
        body: Body {
            frame: 2,
            expr: Expr::Ctor(step, DONE, vec![Expr::Local(0), Expr::Local(1)]),
        },
        dispatch: false,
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
    });
    Convention {
        ret,
        dispatch,
        residual_ret,
        residual_dispatch,
        aborts,
        ability,
    }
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
        found |= site(e).is_some_and(|(r, d, _, _)| cx.convention(r, d).is_some());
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
        hard: Default::default(),
        consts: HashMap::default(),
    };
    let mut stack: Vec<&mut Expr> = vec![&mut expr];
    while let Some(e) = stack.pop() {
        if let Some((ret, dispatch, c, s0)) = site(e)
            && let Some(conv) = cx.convention(ret, dispatch)
        {
            t.conv = conv;
            if let Some(new) = t.site(c, s0) {
                *e = new;
                continue;
            }
        }
        children_mut(e, &mut stack);
    }
    Some(Body {
        frame: t.next,
        expr,
    })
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
    fn convention(&self, ret: LambdaId, dispatch: LambdaId) -> Option<usize> {
        self.conventions
            .iter()
            .position(|c| c.ret == ret && c.dispatch == dispatch)
    }
}

/// Function `g`'s twin for convention `conv`: its parameters and then the
/// state; its body `T` of `g`'s. With it, whether the body has a residual
/// fold of its own. Its calls pass constructors `consts` for those
/// parameters, so the body is translated knowing them.
fn make_twin(
    cx: &Cx,
    twins: &mut Twins,
    g: GlobalId,
    consts: &[(Slot, TypeId, u32)],
    conv: usize,
) -> (Global, bool) {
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
        hard: Default::default(),
        consts: (consts.iter())
            .map(|(x, ty, tag)| (*x, (*ty, *tag)))
            .collect(),
    };
    let known: String = (consts.iter())
        .map(
            |(_, ty, tag)| match cx.program.types[ty.0 as usize].ctors.get(*tag as usize) {
                Some(ctor) => format!("[{}]", ctor.name),
                None => format!("[{tag}]"),
            },
        )
        .collect();
    // The state is the last parameter, so the body's other slots move up.
    let expr = match rename(&body.expr, &|x| Some(if x < p { x } else { x + 1 }), &[], 0) {
        Some(e) => t.comp(&e, p, 0),
        None => {
            let call = Expr::Call(g, (0..p).map(Expr::Local).collect());
            t.residual(&call, p)
        }
    };
    let global = Global {
        name: format!("{}{known}{MARK}", original.name).into(),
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
    (global, t.hard.get() > 0)
}

/// Lambda `l`'s twin for convention `conv`, its direct entry: its captures,
/// then its parameters, then the state; its body `T` of the lambda's. With
/// it, whether the body has a residual fold of its own.
fn make_lambda_twin(cx: &Cx, twins: &mut Twins, l: LambdaId, conv: usize) -> (Global, bool) {
    let lambda = &cx.program.lambdas[l.0 as usize];
    let (caps, p) = (lambda.captures, lambda.params);
    let state = caps + p;
    let mut t = T {
        cx,
        twins,
        conv,
        next: state + 1 + lambda.body.frame,
        known: HashMap::default(),
        hard: Default::default(),
        consts: HashMap::default(),
    };
    let captured: Vec<Slot> = (0..caps).collect();
    let moved = |x: Slot| Some(if x < p { caps + x } else { state + 1 + x });
    let expr = match rename(&lambda.body.expr, &moved, &captured, 0) {
        Some(e) => t.comp(&e, state, 0),
        None => {
            let closure = Expr::Closure(l, (0..caps).map(Expr::Local).collect());
            let args = (caps..state).map(Expr::Local).collect();
            t.residual(&Expr::Apply(Box::new(closure), args), state)
        }
    };
    let (_, def, name) = (cx.closures.iter())
        .find(|(m, _, _)| *m == l)
        .cloned()
        .unwrap_or((
            l,
            cx.program.globals[0].def,
            cx.program.globals[0].name.clone(),
        ));
    let global = Global {
        name: format!("{name}.λ{}{MARK}", l.0).into(),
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
    (global, t.hard.get() > 0)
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
    /// How many residual folds the body has, not counting direct entries'
    /// fallbacks: a twin with any is partial, and is no closure's entry.
    hard: std::cell::Cell<u32>,
    /// Slots known to hold a constructor without fields: its type and tag.
    /// A `match` on one is taken at compile time.
    consts: HashMap<Slot, (TypeId, u32)>,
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

    /// `f` as a closure literal, if it is one or a slot known to hold one.
    fn closure(&self, f: &Expr) -> Option<Expr> {
        match f {
            Expr::Closure(..) => Some(f.clone()),
            Expr::Local(x) => self
                .known
                .get(x)
                .filter(|v| matches!(v, Expr::Closure(..)))
                .cloned(),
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
            Expr::Apply(f, args) => plain(f) && args.iter().all(plain),
            Expr::Ctor(t, _, _) => *t == self.cx.comp,
            Expr::Prim(PrimOp::Effect(EffectOp::Bind), _) => true,
            _ => false,
        }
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
        &self.cx.conventions[self.conv]
    }

    fn done(&self, v: Expr, s: Expr) -> Expr {
        Expr::Ctor(self.cx.step, DONE, vec![v, s])
    }

    /// The residual fold: `c` run by today's runtime from state `s`.
    fn residual(&self, c: &Expr, s: Slot) -> Expr {
        self.hard.set(self.hard.get() + 1);
        self.fold(c, s)
    }

    /// The residual fold, not counted as making this body partial: a
    /// direct entry's fallback, run only for a function value with no entry.
    fn fold(&self, c: &Expr, s: Slot) -> Expr {
        let conv = self.conv();
        let fold = Expr::Prim(
            PrimOp::Effect(EffectOp::FoldStateComp),
            vec![
                Expr::Closure(conv.residual_ret, vec![]),
                Expr::Closure(conv.residual_dispatch, vec![]),
                c.clone(),
            ],
        );
        Expr::Apply(
            Box::new(Expr::Prim(PrimOp::Effect(EffectOp::RunPure), vec![fold])),
            vec![Expr::Local(s)],
        )
    }

    /// A handle site: `let s = s0`, then a match on `T(c, s)` that runs the
    /// return clause or the raised operation's clause. `None` leaves the
    /// site as it is.
    fn site(&mut self, c: &Expr, s0: &Expr) -> Option<Expr> {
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
                match self.operation(&f[0], s) {
                    Some(e) => e,
                    None => self.residual(c, s),
                }
            }
            Expr::Prim(PrimOp::Effect(EffectOp::Bind), a) if a.len() == 2 => {
                self.bind(&a[0], &a[1], s, depth)
            }
            Expr::Prim(PrimOp::Effect(EffectOp::FoldForwarding), a) if a.len() == 5 => {
                match self.forwarding(&a[1], &a[2], &a[3], &a[4], s, depth) {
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
                for (x, v, known) in lets.into_iter().rev() {
                    if !known || mentions(&body, x) {
                        body = Expr::Let(x, Box::new(v.clone()), Box::new(body));
                    }
                }
                body
            }
            Expr::Local(x) if self.known.contains_key(x) => {
                let known = self.known[x].clone();
                self.comp(&known, s, depth)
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
        let head = self.comp(first, s, depth);
        let s1 = self.fresh();
        let known = self.closure(k);
        match known.as_ref().unwrap_or(k) {
            Expr::Closure(l, caps) if program.lambdas[l.0 as usize].params == 1 => {
                let lambda = &program.lambdas[l.0 as usize];
                // Past a few binds deep, the continuation is called, as
                // its own twin translated from depth 0, instead of inlined
                // ([`OUTLINE`]). Besides keeping twins small, a long
                // straight line of operations (a parser's) would otherwise
                // reach the depth limit and end in a residual fold, which
                // makes the whole twin partial.
                if !lambda.dispatch
                    && depth > OUTLINE
                    && let Some(twin) = self.twin_of(Of::Lambda(*l))
                {
                    let x = self.fresh();
                    let mut args = caps.clone();
                    args.push(Expr::Local(x));
                    args.push(Expr::Local(s1));
                    return self.seq(head, x, s1, Expr::Call(twin, args), None);
                }
                if !lambda.dispatch {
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
        match classify(e)? {
            Kind::Abort => Some(Expr::Ctor(
                self.cx.step,
                RAISED,
                vec![op.clone(), Expr::Local(s)],
            )),
            Kind::Tail => {
                let base = self.frame(d.frame.max(4));
                let body = rename(e, &|x| Some(base + x), &[], 0)?;
                // A walk of its own, like `rename`'s.
                let body = self.jumps(body, base + JUMP, 0)?;
                let mut bound = vec![(base + STATE, Expr::Local(s))];
                if mentions(e, OP) {
                    bound.push((base + OP, op.clone()));
                }
                bound.extend(
                    lets.into_iter()
                        .filter(|(slot, _)| mentions(e, *slot))
                        .map(|(slot, v)| (base + slot, v)),
                );
                Some(with_lets(bound, body))
            }
        }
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
        if self.twins.ids.len() >= MAX_TWINS {
            return None;
        }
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
                    && lambda.params == arity
                    && !gives_a_value(&lambda.body.expr, self.cx.comp)
            })
            .take(MAX_TABLE)
            .collect();
        let mut entries = Vec::new();
        for l in lambdas {
            let Some(twin) = self.twin_of(Of::Lambda(l)) else {
                break;
            };
            entries.push((l, twin));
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
        let table = if entries_enabled() {
            self.table(args.len() as u32)
        } else {
            None
        };
        let Some((table, index)) = table else {
            return self.residual(&apply(g.clone(), args.to_vec()), s);
        };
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
