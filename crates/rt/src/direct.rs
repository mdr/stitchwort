//! Partial code run as ordinary recursion (docs/proposals/partial-as-recursion.md,
//! stage 1; D4109, D4112).
//!
//! A definition whose only ability is `Partial` builds a `Delay` that the
//! runner steps: each recursive call is a request routed to a `Tie`, at
//! thousands of instructions a call. This pass gives such a definition `d`
//! a *direct twin* `d[direct]`, an ordinary function computing the
//! `Delay`'s value, in which each recursive call is a plain call preceded
//! by `%tick()` ([`PrimOp::Tick`]), which does what the runner does for a
//! request: refuse it at the tick limit, count it, start a new stretch of
//! steps. So tick counts are exactly the runner's and the reference
//! evaluator's; what moves is where a long stretch runs out of steps, and
//! that a deep non-tail recursion now holds real frames, bounded by the
//! ordinary depth limit (D4112).
//!
//! **Where the twins are entered.** The original definitions stay: other
//! code may still build the `Delay`. Where any code builds `pfix(G.body,
//! r)` for a group whose body has a twin, it builds `bindD(now(r),
//! G.body[run])` instead, `G.body[run] x` being `now(G.body[direct](x))`:
//! a `Delay` that, like `pfix`, runs nothing until the runner steps it,
//! and is entered with no tick.
//!
//! **What translates** (`Translator::delay`), for an expression of `Delay`
//! type in a twin's tail position:
//!
//! | `Delay` expression | in the twin |
//! |---|---|
//! | `now(e)` | `e` |
//! | `bindD(d, λx. body)` | `let x = T(d) in T(body)`, the lambda inlined |
//! | `bindD(d, f)`, `f` a global or partly applied one with a twin | `let x = T(d) in f[direct](…, x)` |
//! | `lift(Call(L(Recur(m(as…))), done))` | `let _ = %tick() in E(G.body, m(as…))`, `G` the group whose request it is |
//! | `lift(Done(v))` | `v` |
//! | `pfix(G.body, r)` | `E(G.body, r)`: entering a `pfix` isn't a tick |
//!
//! where entering a group body `E(G.body, m(as…))` calls the twin of the
//! code that body's arm for member `m` runs: the member's description
//! itself when the arm only calls it, otherwise the arm's own twin
//! (`G.body.m.request[direct]`), which takes the request's fields as
//! arguments, so no request is built. A request that isn't a constructor
//! goes to `G.body[direct]`.
//! | `mapSig(sigFromNo, d)` | `T(d)`: nothing can cross it |
//! | `f(as…)`, `f` with a twin | `f[direct](as…)` |
//! | `let`, `match`, `switch`, `if` | the same, `T` in the body or arms |
//!
//! Anything else (a `Delay` held in a variable, a call of a function value,
//! an operation of another ability) doesn't translate, and in stage 1 the
//! whole definition then keeps today's path, as does every definition
//! whose twin would call its twin. That is decided by a fixpoint over the
//! candidates, so no twin ever calls one that doesn't exist.
//!
//! **Nothing may drop a tick.** The passes after this one (`sums`, `trmc`,
//! `dead_params`, `reuse`) assume pure, total code, as the optimiser does;
//! this pass runs after the optimiser for that reason. Every `%tick()` and
//! every call of a twin it makes is a `let`'s value or in tail position,
//! never an argument or a field, so that a pass that drops an unread
//! argument can't drop one; `Program::validate` checks it.
//!
//! **Its own depth.** The playground lowers programs in WebAssembly, so
//! this pass bounds its recursion over the IR ([`MAX_DEPTH`]: past it, a
//! definition keeps today's path), and its walks over whole bodies are
//! iterative.
//!
//! **Extending it.** Handler removal (docs/proposals/handler-removal.md §2)
//! translates `Comp` expressions under a handler with the same machinery:
//! candidates, the fixpoint, the twin table and names, the entry rewrite,
//! and the bounded walks are shared; only the translation of a computation
//! ([`Translator::delay`]) is particular to `Delay`. Its first stage is
//! [`handlers`], which runs first. `STITCHWORT_DIRECT=0` turns the whole
//! pass off ([`handlers::enabled`]); `STITCHWORT_DIRECT_HANDLERS=0` turns
//! off handler removal alone ([`handlers::handlers_enabled`]).

pub mod handlers;
mod maps;

use stitchwort_core::DefId;
use stitchwort_core::collections::HashMap;
use stitchwort_core::partial::Primitive;

use crate::ir::{
    Arm, Body, Expr, Global, GlobalId, GlobalKind, PrimOp, Program, Reuse, Shapes, Slot, TypeId,
};

/// How deeply a twin's tail positions, and a lambda body inlined into one,
/// are followed. Past it, the definition keeps today's path.
const MAX_DEPTH: usize = 200;

/// The marker in a twin's name: `Main.f.description[direct]`. The depth
/// note and profiles name a twin by its member (`Main.f`,
/// [`crate::shared::source_name`]).
pub const MARK: &str = "[direct]";

/// What gets a twin: a global, or one arm of a group's body (the code for
/// one member's requests), so that a recursive call passes the request's
/// fields as arguments rather than building the request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Unit {
    Def(GlobalId),
    /// Body `g`'s arm for request constructor `member`.
    Arm(GlobalId, u32),
}

/// What the pass needs to know beyond the program, from the checked
/// program it was lowered from.
pub struct Facts {
    /// For each global, whether its definition's result is a `Delay` whose
    /// only ability is `Partial` ([`crate::erasure::DefShape::pure_partial`]).
    pub pure_partial: Vec<bool>,
    /// The IR's types of `Comp`, `Plus` and `Rec`, if the program has them.
    pub comp: Option<TypeId>,
    pub plus: Option<TypeId>,
    pub rec: Option<TypeId>,
    /// `Effect.sigFromNo`: the signature map out of `NoOp`.
    pub from_no: Option<DefId>,
    /// What the optimiser needs to run again over handler twins
    /// ([`crate::opt::optimize_twins`]); `None` leaves them as made.
    pub optimize: Option<crate::opt::Types>,
}

/// Gives every definition of `program` whose only ability is `Partial`,
/// and that translates, a direct twin, and enters the twins wherever code
/// builds a `pfix` of one.
pub fn apply(program: &mut Program, facts: &Facts) {
    if !handlers::enabled() {
        return;
    }
    if handlers::handlers_enabled()
        && let Some(made) = handlers::apply(program, facts.comp, facts.plus, facts.rec)
    {
        if let Some(types) = facts.optimize
            && handlers::optimise_enabled()
        {
            // Before any `{Partial}` twin exists: handler twins are as
            // total as the code the first run saw, and no `%tick()` is
            // there to drop (docs/proposals/handler-removal.md §7, stage
            // 5).
            crate::opt::optimize_twins(program, types, made.step, made.first, made.left);
        }
        if std::env::var_os("STITCHWORT_DIRECT_SIZES").is_some() {
            handlers::report_sizes(program, made.first);
        }
    }
    let bodies = group_bodies(program);
    let n = program.globals.len();
    let mut candidate: Vec<bool> = (0..n)
        .map(|g| {
            facts.pure_partial.get(g).copied().unwrap_or(false)
                && matches!(program.globals[g].kind, GlobalKind::Function { .. })
        })
        .collect();
    if !candidate.iter().any(|c| *c) {
        return;
    }
    // The fixpoint: a candidate whose twin doesn't translate, or would call
    // a twin that doesn't, keeps today's path. (A group body's arms
    // translate when the body does.)
    let mut refs: HashMap<Unit, Vec<Unit>> = HashMap::default();
    let placeholder = |u: Unit| match u {
        Unit::Def(g) | Unit::Arm(g, _) => g,
    };
    loop {
        let mut changed = false;
        refs.clear();
        for g in 0..n {
            if !candidate[g] {
                continue;
            }
            let mut t = Translator::new(program, facts, &bodies, &candidate, &placeholder);
            match t.twin(Unit::Def(GlobalId(g as u32))) {
                Some(_) => {
                    refs.insert(Unit::Def(GlobalId(g as u32)), t.refs);
                }
                None => {
                    candidate[g] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    // The twins entered from today's code, and what they call.
    let entries: Vec<GlobalId> = pfix_sites(program)
        .into_iter()
        .filter(|b| candidate[b.0 as usize])
        .collect();
    if entries.is_empty() {
        return;
    }
    let mut needed: Vec<Unit> = Vec::new();
    let mut seen: HashMap<Unit, ()> = HashMap::default();
    let mut stack: Vec<Unit> = entries.iter().map(|b| Unit::Def(*b)).collect();
    while let Some(u) = stack.pop() {
        if seen.insert(u, ()).is_some() {
            continue;
        }
        needed.push(u);
        let called = match refs.get(&u) {
            Some(called) => called.clone(),
            None => {
                let mut t = Translator::new(program, facts, &bodies, &candidate, &placeholder);
                t.twin(u).expect("an arm of a body that translates");
                t.refs
            }
        };
        stack.extend(called);
    }
    needed.sort();
    let mut twin_of: HashMap<Unit, GlobalId> = HashMap::default();
    let mut next = n as u32;
    for u in &needed {
        twin_of.insert(*u, GlobalId(next));
        next += 1;
    }
    let mut twins = Vec::new();
    for u in &needed {
        let lookup = |u: Unit| twin_of[&u];
        let mut t = Translator::new(program, facts, &bodies, &candidate, &lookup);
        let (params, body) = t.twin(*u).expect("translated in the fixpoint");
        let (Unit::Def(g) | Unit::Arm(g, _)) = *u;
        let original = &program.globals[g.0 as usize];
        let name = match *u {
            Unit::Def(_) => format!("{}{MARK}", original.name),
            Unit::Arm(_, member) => {
                format!("{}.{}{MARK}", original.name, t.member_name(g, member))
            }
        };
        twins.push(Global {
            name: name.into(),
            def: original.def,
            kind: GlobalKind::Function { params, body },
            reuse: Reuse::None,
        });
    }
    // `G.body[run] x = now(G.body[direct](x))`, for each entry.
    let mut runs: HashMap<GlobalId, GlobalId> = HashMap::default();
    for b in &entries {
        if runs.contains_key(b) {
            continue;
        }
        let id = GlobalId(next);
        next += 1;
        runs.insert(*b, id);
        let original = &program.globals[b.0 as usize];
        twins.push(Global {
            name: format!("{}{MARK}[run]", original.name).into(),
            def: original.def,
            kind: GlobalKind::Function {
                params: 1,
                body: Body {
                    frame: 2,
                    expr: Expr::Let(
                        1,
                        Box::new(Expr::Call(twin_of[&Unit::Def(*b)], vec![Expr::Local(0)])),
                        Box::new(delay(Primitive::Now, vec![Expr::Local(1)])),
                    ),
                },
            },
            reuse: Reuse::None,
        });
    }
    // Today's code enters the twins.
    for global in &mut program.globals {
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } = &mut global.kind
        {
            enter_twins(&mut body.expr, &runs);
        }
    }
    for lambda in &mut program.lambdas {
        enter_twins(&mut lambda.body.expr, &runs);
    }
    enter_twins(&mut program.entry.expr, &runs);
    program.globals.extend(twins);
}

fn delay(prim: Primitive, args: Vec<Expr>) -> Expr {
    Expr::Prim(PrimOp::Delay(prim), args)
}

/// The group body that ties each request type, from the `pfix(G.body,
/// G.request(…))` sites anywhere in the program.
fn group_bodies(program: &Program) -> HashMap<TypeId, GlobalId> {
    let mut bodies = HashMap::default();
    walk_all(program, |e| {
        if let Expr::Prim(PrimOp::Delay(Primitive::Pfix), args) = e
            && let [Expr::Global(b), Expr::Ctor(t, _, _)] = &args[..]
        {
            bodies.entry(*t).or_insert(*b);
        }
    });
    bodies
}

/// The group bodies that code builds a `pfix` of.
fn pfix_sites(program: &Program) -> Vec<GlobalId> {
    let mut sites = Vec::new();
    walk_all(program, |e| {
        if let Expr::Prim(PrimOp::Delay(Primitive::Pfix), args) = e
            && let [Expr::Global(b), _] = &args[..]
            && !sites.contains(b)
        {
            sites.push(*b);
        }
    });
    sites
}

/// Calls `visit` on every expression in `root`, without recursing.
fn walk_expr(root: &Expr, mut visit: impl FnMut(&Expr)) {
    let mut stack: Vec<&Expr> = vec![root];
    while let Some(e) = stack.pop() {
        visit(e);
        push_children(e, &mut stack);
    }
}

/// Calls `visit` on every expression of the program, without recursing.
fn walk_all(program: &Program, mut visit: impl FnMut(&Expr)) {
    let mut stack: Vec<&Expr> = Vec::new();
    for global in &program.globals {
        if let GlobalKind::Function { body, .. } | GlobalKind::Constant { body } = &global.kind {
            stack.push(&body.expr);
        }
    }
    stack.extend(program.lambdas.iter().map(|l| &l.body.expr));
    stack.push(&program.entry.expr);
    while let Some(e) = stack.pop() {
        visit(e);
        push_children(e, &mut stack);
    }
}

fn push_children<'e>(e: &'e Expr, stack: &mut Vec<&'e Expr>) {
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
        | Expr::Ctor(_, _, a) => stack.extend(a),
        Expr::Apply(f, a) => {
            stack.push(f);
            stack.extend(a);
        }
        Expr::Let(_, v, b) => {
            stack.push(v);
            stack.push(b);
        }
        Expr::Match(x, _, arms) => {
            stack.push(x);
            stack.extend(arms.iter().map(|a| &a.body));
        }
        Expr::NumSwitch(x, cases, default) => {
            stack.push(x);
            stack.extend(cases.iter().map(|(_, e)| e));
            stack.push(default);
        }
        Expr::If(c, t, e) => stack.extend([&**c, &**t, &**e]),
    }
}

/// Replaces each `pfix(G.body, r)` in `root` whose body is entered
/// directly (`runs`) by `bindD(now(r), G.body[run])`, without recursing.
fn enter_twins(root: &mut Expr, runs: &HashMap<GlobalId, GlobalId>) {
    let mut stack: Vec<&mut Expr> = vec![root];
    while let Some(e) = stack.pop() {
        if let Expr::Prim(PrimOp::Delay(Primitive::Pfix), args) = e
            && let [Expr::Global(b), _] = &args[..]
            && let Some(run) = runs.get(b)
        {
            let r = args.pop().expect("two arguments");
            *e = delay(
                Primitive::BindD,
                vec![delay(Primitive::Now, vec![r]), Expr::Global(*run)],
            );
        }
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
}

/// Makes one twin's body: `T` of the original's, in a frame that grows by
/// the lambdas it inlines.
struct Translator<'a> {
    program: &'a Program,
    facts: &'a Facts,
    shapes: Shapes,
    /// The group body that ties each request type.
    bodies: &'a HashMap<TypeId, GlobalId>,
    /// Which globals have twins.
    has_twin: &'a [bool],
    /// A unit's twin (while finding which translate: a placeholder).
    twin_of: &'a dyn Fn(Unit) -> GlobalId,
    /// The next free slot of the twin's frame.
    next: Slot,
    /// The units whose twins this one calls.
    refs: Vec<Unit>,
}

impl<'a> Translator<'a> {
    fn new(
        program: &'a Program,
        facts: &'a Facts,
        bodies: &'a HashMap<TypeId, GlobalId>,
        has_twin: &'a [bool],
        twin_of: &'a dyn Fn(Unit) -> GlobalId,
    ) -> Translator<'a> {
        Translator {
            program,
            facts,
            shapes: program.shapes,
            bodies,
            has_twin,
            twin_of,
            next: 0,
            refs: Vec::new(),
        }
    }

    /// A unit's twin: its parameters and body, if it translates.
    fn twin(&mut self, u: Unit) -> Option<(u32, Body)> {
        match u {
            Unit::Def(g) => {
                let GlobalKind::Function { params, body } =
                    &self.program.globals[g.0 as usize].kind
                else {
                    return None;
                };
                self.next = body.frame;
                let expr = self.delay(&body.expr, 0)?;
                Some((
                    *params,
                    Body {
                        frame: self.next,
                        expr,
                    },
                ))
            }
            Unit::Arm(g, member) => {
                // The arm's fields are the twin's parameters, in order; the
                // body's other slots follow them.
                let (t, frame, arm) = self.arm(g, member)?;
                let params = self.fields(t, member);
                let field_of: HashMap<Slot, Slot> =
                    arm.fields.iter().map(|(i, s)| (*s, *i)).collect();
                let renamed = rename(
                    &arm.body,
                    &|s| match field_of.get(&s) {
                        Some(i) => Some(*i),
                        None if s == 0 => None,
                        None => Some(params + s),
                    },
                    &[],
                    0,
                )?;
                self.next = params + frame;
                let expr = self.delay(&renamed, 0)?;
                Some((
                    params.max(1),
                    Body {
                        frame: self.next.max(1),
                        expr,
                    },
                ))
            }
        }
    }

    /// Group body `g`, a match on its request of type `t`: `t`, the body's
    /// frame, and its arm for `member`.
    fn arm(&self, g: GlobalId, member: u32) -> Option<(TypeId, Slot, &'a Arm)> {
        let GlobalKind::Function { params: 1, body } = &self.program.globals[g.0 as usize].kind
        else {
            return None;
        };
        let Expr::Match(x, crate::ir::MatchKind::Data(t), arms) = &body.expr else {
            return None;
        };
        if !matches!(**x, Expr::Local(0)) {
            return None;
        }
        let arm = arms.iter().find(|arm| arm.ctor == member)?;
        Some((*t, body.frame, arm))
    }

    /// How many runtime fields constructor `member` of `t` has.
    fn fields(&self, t: TypeId, member: u32) -> u32 {
        self.program.types[t.0 as usize].ctors[member as usize]
            .fields
            .len() as u32
    }

    /// What to call body `g`'s arm for `member`: its constructor's name.
    fn member_name(&self, g: GlobalId, member: u32) -> String {
        match self.arm(g, member) {
            Some((t, _, _)) => self.program.types[t.0 as usize].ctors[member as usize]
                .name
                .to_string(),
            None => member.to_string(),
        }
    }

    fn fresh(&mut self) -> Slot {
        self.next += 1;
        self.next - 1
    }

    fn twinned(&self, g: GlobalId) -> bool {
        self.has_twin.get(g.0 as usize).copied().unwrap_or(false)
    }

    /// A call of `f`'s twin (which exists).
    fn call(&mut self, f: GlobalId, args: Vec<Expr>) -> Expr {
        self.call_unit(Unit::Def(f), args)
    }

    fn call_unit(&mut self, u: Unit, args: Vec<Expr>) -> Expr {
        self.refs.push(u);
        Expr::Call((self.twin_of)(u), args)
    }

    /// `T(e)` for `e` of `Delay` type: an expression computing its value.
    fn delay(&mut self, e: &Expr, depth: usize) -> Option<Expr> {
        if depth > MAX_DEPTH {
            return None;
        }
        let depth = depth + 1;
        Some(match e {
            Expr::Prim(PrimOp::Delay(prim), args) => match (prim, &args[..]) {
                (Primitive::Now, [v]) => v.clone(),
                (Primitive::BindD, [d, k]) => self.bind(d, k, depth)?,
                (Primitive::Lift, [c]) => self.lift(c)?,
                (Primitive::Pfix, [Expr::Global(b), r]) if self.twinned(*b) => {
                    let (lets, call) = self.enter(*b, r);
                    with_lets(lets, call)
                }
                (Primitive::MapSig, [Expr::Global(m), d])
                    if Some(self.program.globals[m.0 as usize].def) == self.facts.from_no =>
                {
                    self.delay(d, depth)?
                }
                _ => return None,
            },
            Expr::Call(f, args) if self.twinned(*f) => self.call(*f, args.clone()),
            Expr::Let(s, v, b) => Expr::Let(*s, v.clone(), Box::new(self.delay(b, depth)?)),
            Expr::Match(x, kind, arms) => {
                let arms = arms
                    .iter()
                    .map(|arm| {
                        Some(Arm {
                            ctor: arm.ctor,
                            fields: arm.fields.clone(),
                            body: self.delay(&arm.body, depth)?,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
                Expr::Match(x.clone(), *kind, arms)
            }
            Expr::NumSwitch(x, cases, default) => {
                let cases = cases
                    .iter()
                    .map(|(n, e)| Some((n.clone(), self.delay(e, depth)?)))
                    .collect::<Option<Vec<_>>>()?;
                Expr::NumSwitch(x.clone(), cases, Box::new(self.delay(default, depth)?))
            }
            Expr::If(c, t, f) => Expr::If(
                c.clone(),
                Box::new(self.delay(t, depth)?),
                Box::new(self.delay(f, depth)?),
            ),
            Expr::Unreachable => Expr::Unreachable,
            _ => return None,
        })
    }

    /// `T(bindD(d, k))`: `d`'s value, then `k`'s body on it.
    fn bind(&mut self, d: &Expr, k: &Expr, depth: usize) -> Option<Expr> {
        let first = self.delay(d, depth)?;
        match k {
            Expr::Closure(l, captures) => {
                let lambda = &self.program.lambdas[l.0 as usize];
                if lambda.params != 1 {
                    return None;
                }
                // The lambda's frame, moved to fresh slots of the twin's;
                // its parameter is the first.
                let base = self.next;
                self.next += lambda.body.frame.max(1);
                let slots: Vec<Slot> = captures.iter().map(|_| self.fresh()).collect();
                let body = rename(&lambda.body.expr, &|s| Some(base + s), &slots, depth)?;
                let mut rest = self.delay(&body, depth)?;
                for (slot, capture) in slots.iter().zip(captures).rev() {
                    rest = Expr::Let(*slot, Box::new(capture.clone()), Box::new(rest));
                }
                Some(Expr::Let(base, Box::new(first), Box::new(rest)))
            }
            Expr::Global(f) | Expr::PartialApp(f, _) if self.twinned(*f) => {
                let held: &[Expr] = match k {
                    Expr::PartialApp(_, held) => held,
                    _ => &[],
                };
                if self.program.globals[f.0 as usize].kind.params() as usize != held.len() + 1 {
                    return None;
                }
                let x = self.fresh();
                let slots: Vec<Slot> = held.iter().map(|_| self.fresh()).collect();
                let mut args: Vec<Expr> = slots.iter().map(|s| Expr::Local(*s)).collect();
                args.push(Expr::Local(x));
                let mut rest = self.call(*f, args);
                for (slot, value) in slots.iter().zip(held).rev() {
                    rest = Expr::Let(*slot, Box::new(value.clone()), Box::new(rest));
                }
                Some(Expr::Let(x, Box::new(first), Box::new(rest)))
            }
            _ => None,
        }
    }

    /// `T(lift(c))`: a computation that is done, or a recursion request.
    fn lift(&mut self, c: &Expr) -> Option<Expr> {
        let s = self.shapes;
        let comp = self.facts.comp?;
        match c {
            Expr::Ctor(t, tag, fields) if *t == comp && *tag == s.done => Some(fields[0].clone()),
            Expr::Ctor(t, tag, fields) if *t == comp && *tag == s.call => {
                let [Expr::Ctor(p, left, op), Expr::DoneK] = &fields[..] else {
                    return None;
                };
                let [Expr::Ctor(r, recur, request)] = &op[..] else {
                    return None;
                };
                if Some(*p) != self.facts.plus
                    || *left != s.left
                    || Some(*r) != self.facts.rec
                    || *recur != s.recur
                {
                    return None;
                }
                self.recursion(&request[0])
            }
            _ => None,
        }
    }

    /// A recursion request answered in place: a tick, then the group's body
    /// on the request, or straight the member's code it routes to.
    fn recursion(&mut self, request: &Expr) -> Option<Expr> {
        let Expr::Ctor(t, _, _) = request else {
            return None;
        };
        let body = *self.bodies.get(t)?;
        if !self.twinned(body) {
            return None;
        }
        let (mut lets, call) = self.enter(body, request);
        let tick = self.fresh();
        lets.push((tick, Expr::Prim(PrimOp::Tick, vec![])));
        Some(with_lets(lets, call))
    }

    /// Group body `body` (which has a twin) entered on `request`, as values
    /// to bind and a call: of the member's code the request routes to, on
    /// its fields, when the request is a constructor; otherwise of the
    /// body's twin on the request.
    fn enter(&mut self, body: GlobalId, request: &Expr) -> (Vec<(Slot, Expr)>, Expr) {
        let Expr::Ctor(t, member, fields) = request else {
            return (Vec::new(), self.call(body, vec![request.clone()]));
        };
        match self.arm(body, *member) {
            Some((rt, _, _)) if rt == *t => {}
            _ => return (Vec::new(), self.call(body, vec![request.clone()])),
        }
        if let Some(routed) = self.routed(body, *member, fields) {
            return routed;
        }
        let slots: Vec<Slot> = fields.iter().map(|_| self.fresh()).collect();
        let mut args: Vec<Expr> = slots.iter().map(|s| Expr::Local(*s)).collect();
        if args.is_empty() {
            args.push(Expr::Erased);
        }
        let lets = slots.into_iter().zip(fields.iter().cloned()).collect();
        (lets, self.call_unit(Unit::Arm(body, *member), args))
    }

    /// Where group body `body` sends request `member` (with `fields`), when
    /// that is a call of a function with a twin on the request's fields: the
    /// fields bound to fresh slots, and that call.
    fn routed(
        &mut self,
        body: GlobalId,
        member: u32,
        fields: &[Expr],
    ) -> Option<(Vec<(Slot, Expr)>, Expr)> {
        let (_, _, arm) = self.arm(body, member)?;
        let Expr::Call(f, args) = &arm.body else {
            return None;
        };
        if !self.twinned(*f) {
            return None;
        }
        let mut lets = Vec::new();
        let mut renamed: HashMap<Slot, Slot> = HashMap::default();
        for (i, slot) in &arm.fields {
            let fresh = self.fresh();
            renamed.insert(*slot, fresh);
            lets.push((fresh, fields.get(*i as usize)?.clone()));
        }
        let args = args
            .iter()
            .map(|a| match a {
                Expr::Local(s) => renamed.get(s).map(|n| Expr::Local(*n)),
                Expr::Erased | Expr::Lit(_) | Expr::Global(_) => Some(a.clone()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        Some((lets, self.call(*f, args)))
    }
}

/// `body` after binding each slot to its value, in order.
fn with_lets(lets: Vec<(Slot, Expr)>, body: Expr) -> Expr {
    lets.into_iter().rev().fold(body, |e, (slot, value)| {
        Expr::Let(slot, Box::new(value), Box::new(e))
    })
}

/// Code moved into another frame: its slot `s` becomes `slot(s)` (`None`:
/// it can't be moved), and what it captured, if it is a lambda's body, is
/// read from `captures`.
fn rename(
    e: &Expr,
    slot: &dyn Fn(Slot) -> Option<Slot>,
    captures: &[Slot],
    depth: usize,
) -> Option<Expr> {
    if depth > MAX_DEPTH {
        return None;
    }
    let depth = depth + 1;
    let all = |es: &[Expr]| -> Option<Vec<Expr>> {
        es.iter()
            .map(|e| rename(e, slot, captures, depth))
            .collect()
    };
    let one = |e: &Expr| rename(e, slot, captures, depth).map(Box::new);
    Some(match e {
        Expr::Local(s) => Expr::Local(slot(*s)?),
        Expr::Captured(i) => Expr::Local(*captures.get(*i as usize)?),
        Expr::Global(_) | Expr::Erased | Expr::Lit(_) | Expr::DoneK | Expr::Unreachable => {
            e.clone()
        }
        Expr::Call(g, a) => Expr::Call(*g, all(a)?),
        Expr::Prim(op, a) => Expr::Prim(*op, all(a)?),
        Expr::PartialApp(g, a) => Expr::PartialApp(*g, all(a)?),
        Expr::Apply(f, a) => Expr::Apply(one(f)?, all(a)?),
        Expr::Closure(l, a) => Expr::Closure(*l, all(a)?),
        Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, all(a)?),
        Expr::Let(s, v, b) => Expr::Let(slot(*s)?, one(v)?, one(b)?),
        Expr::Match(x, kind, arms) => Expr::Match(
            one(x)?,
            *kind,
            arms.iter()
                .map(|arm| {
                    Some(Arm {
                        ctor: arm.ctor,
                        fields: (arm.fields.iter())
                            .map(|(i, s)| Some((*i, slot(*s)?)))
                            .collect::<Option<Vec<_>>>()?,
                        body: rename(&arm.body, slot, captures, depth)?,
                    })
                })
                .collect::<Option<Vec<_>>>()?,
        ),
        Expr::NumSwitch(x, cases, default) => Expr::NumSwitch(
            one(x)?,
            cases
                .iter()
                .map(|(n, e)| Some((n.clone(), rename(e, slot, captures, depth)?)))
                .collect::<Option<Vec<_>>>()?,
            one(default)?,
        ),
        Expr::If(c, t, f) => Expr::If(one(c)?, one(t)?, one(f)?),
    })
}

/// Whether global `name` is a twin or a twin's entry.
pub fn is_twin(name: &str) -> bool {
    name.contains(MARK)
}
