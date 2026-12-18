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
//! **Not yet** (stage 1's second lane): closures' direct entries
//! (`%applyDirect`, §2.6), so a parser that is a function value runs by the
//! residual fold; twins of row-generic functions with the row put in first
//! (§2.7); a second run of the optimiser over the twins.
//!
//! **Its own depth.** Like the rest of [`super`], the pass bounds its
//! recursion over the IR ([`MAX_DEPTH`]): past it, that computation is a
//! residual fold, and its walks over whole bodies are iterative.

use stitchwort_core::collections::HashMap;

use super::{MAX_DEPTH, rename, with_lets};
use crate::effect::EffectOp;
use crate::ir::{
    Arm, Body, CtorInfo, Expr, Global, GlobalId, GlobalKind, LambdaId, Lit, MatchKind, PrimOp,
    Program, Reuse, Slot, TypeId, TypeInfo,
};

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
}

/// The twins asked for so far: `(function, convention)` to the twin's id,
/// and those not yet made.
struct Twins {
    ids: HashMap<(GlobalId, usize), GlobalId>,
    todo: Vec<(GlobalId, usize, GlobalId)>,
    next: u32,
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
    let step = add_step(program, comp);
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
    };
    let cx = Cx {
        program,
        comp,
        plus,
        step,
        conventions: &conventions,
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
    while let Some((g, conv, id)) = twins.todo.pop() {
        let twin = make_twin(&cx, &mut twins, g, conv);
        let at = (id.0 as usize) - n;
        if made.len() <= at {
            made.resize_with(at + 1, || None);
        }
        made[at] = Some(twin);
    }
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

/// How many times `e` reads slot `s` (a closure's captures included, not
/// looking into lambdas' bodies).
fn uses(e: &Expr, s: Slot) -> usize {
    let mut n = 0;
    super::walk_expr(e, |e| {
        n += usize::from(matches!(e, Expr::Local(x) if *x == s))
    });
    n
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
fn add_step(program: &mut Program, comp: TypeId) -> TypeId {
    let ctor = |name: &str, first: &str| CtorInfo {
        name: name.into(),
        fields: vec![first.into(), "state".into()],
        #[cfg(feature = "value-census")]
        enum_fields: vec![false, false],
    };
    let t = TypeId(u32::try_from(program.types.len()).expect("types fit"));
    let data = program.types[comp.0 as usize].data;
    program.types.push(TypeInfo {
        data,
        name: "Direct.Step".into(),
        record: false,
        ctors: vec![ctor("Done", "value"), ctor("Raised", "op")],
    });
    t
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
/// state; its body `T` of `g`'s.
fn make_twin(cx: &Cx, twins: &mut Twins, g: GlobalId, conv: usize) -> Global {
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
    };
    // The state is the last parameter, so the body's other slots move up.
    let expr = match rename(&body.expr, &|x| Some(if x < p { x } else { x + 1 }), &[], 0) {
        Some(e) => t.comp(&e, p, 0),
        None => {
            let call = Expr::Call(g, (0..p).map(Expr::Local).collect());
            t.residual(&call, p)
        }
    };
    Global {
        name: format!("{}{MARK}", original.name).into(),
        def: original.def,
        kind: GlobalKind::Function {
            params: p + 1,
            body: Body {
                frame: t.next,
                expr,
            },
        },
        reuse: Reuse::None,
    }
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
}

impl T<'_, '_> {
    /// Records `slot`'s value if it is a closure literal or a copy of a
    /// known slot.
    fn learn(&mut self, slot: Slot, value: &Expr) {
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
        match v {
            Expr::Closure(..) => true,
            Expr::Ctor(t, _, _) => *t == self.cx.comp,
            Expr::Prim(PrimOp::Effect(EffectOp::Bind), _) => true,
            _ => false,
        }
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
                match self.operation(&f[0], s, depth) {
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
            Expr::Call(g, args) => match self.twin(*g) {
                Some(twin) => {
                    let mut args = args.clone();
                    args.push(Expr::Local(s));
                    Expr::Call(twin, args)
                }
                None => self.residual(c, s),
            },
            Expr::Let(x, v, b) => {
                // A computation or closure bound once and read once is
                // translated where it's read (SW-7256 §4(a): `List.find`'s
                // test); a copy of a known one is known too.
                let known = match &**v {
                    Expr::Local(y) => self.known.get(y).cloned(),
                    v if self.movable(v) && uses(b, *x) == 1 => Some(v.clone()),
                    _ => None,
                };
                let Some(known) = known else {
                    // Sibling branches may bind the same slot.
                    self.known.remove(x);
                    return Expr::Let(*x, v.clone(), Box::new(self.comp(b, s, depth)));
                };
                self.known.insert(*x, known);
                let body = self.comp(b, s, depth);
                if mentions(&body, *x) {
                    Expr::Let(*x, v.clone(), Box::new(body))
                } else {
                    body
                }
            }
            Expr::Local(x) if self.known.contains_key(x) => {
                let known = self.known[x].clone();
                self.comp(&known, s, depth)
            }
            Expr::Match(x, kind, arms) => Expr::Match(
                x.clone(),
                *kind,
                arms.iter()
                    .map(|arm| {
                        for (_, slot) in &arm.fields {
                            self.known.remove(slot);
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
                Some(Expr::Closure(l, caps)) => match self.inline(l, &caps, args, depth) {
                    Some((lets, body)) => {
                        let body = self.comp(&body, s, depth);
                        with_used_lets(lets, body)
                    }
                    None => self.residual(c, s),
                },
                _ => self.residual(c, s),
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
        depth: usize,
    ) -> Option<(Vec<(Slot, Expr)>, Expr)> {
        let lambda = &self.cx.program.lambdas[l.0 as usize];
        if lambda.dispatch || lambda.params as usize != args.len() {
            return None;
        }
        let base = self.frame(lambda.body.frame);
        let slots: Vec<Slot> = caps.iter().map(|_| self.fresh()).collect();
        let body = rename(&lambda.body.expr, &|x| Some(base + x), &slots, depth)?;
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
                if !lambda.dispatch {
                    let base = self.frame(lambda.body.frame);
                    let slots: Vec<Slot> = caps.iter().map(|_| self.fresh()).collect();
                    if let Some(body) =
                        rename(&lambda.body.expr, &|x| Some(base + x), &slots, depth)
                    {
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
        let rest = self.residual(&Expr::Apply(Box::new(k.clone()), vec![Expr::Local(x)]), s1);
        self.seq(head, x, s1, rest, None)
    }

    /// An operation answered in place: its clause, selected by matching the
    /// dispatch on the known operation. `None` if the operation isn't a
    /// known constructor.
    fn operation(&mut self, op: &Expr, s: Slot, depth: usize) -> Option<Expr> {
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
                let body = rename(e, &|x| Some(base + x), &[], depth)?;
                let body = self.jumps(body, base + JUMP, depth)?;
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
        let ret_body = rename(&r.body.expr, &|x| Some(rbase + x), &rslots, depth)?;
        let dbase = self.frame(d.body.frame.max(2));
        let dslots: Vec<Slot> = dcaps.iter().map(|_| self.fresh()).collect();
        let mut handler = rename(&d.body.expr, &|x| Some(dbase + x), &dslots, depth)?;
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
        if !matches!(
            self.cx.program.globals[g.0 as usize].kind,
            GlobalKind::Function { .. }
        ) {
            return None;
        }
        if let Some(id) = self.twins.ids.get(&(g, self.conv)) {
            return Some(*id);
        }
        if self.twins.ids.len() >= MAX_TWINS {
            return None;
        }
        let id = GlobalId(self.twins.next);
        self.twins.next += 1;
        self.twins.ids.insert((g, self.conv), id);
        self.twins.todo.push((g, self.conv, id));
        Some(id)
    }
}
