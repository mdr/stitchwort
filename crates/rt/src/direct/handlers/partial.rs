//! State handlers around partial code, read for handler removal
//! (docs/proposals/open-row-handlers.md §2.3; SW-7582).
//!
//! Where the handled code may not finish (`{State s, Partial}`), a handler
//! is not a fold the runtime loops over but a `Delay` the runner steps:
//!
//! ```text
//! bindD(foldD(ret, dispatch, c), λgo. apply go(s0))
//! ```
//!
//! with `ret = λx. now(λs. r)` and each clause `now(λs. …)`, a clause that
//! resumes last ending in `bindD(apply k(v), λgo. apply go(s′))`. Nothing
//! before this pass rewrites that form, and a handler written for any row
//! (`State.run`) meets it only inside its generic code, the row a run-time
//! value. This module does three things, all on the IR, so that with the
//! pass off the program is what it was:
//!
//! - [`Reveal`]: a call that passes constructors without fields for
//!   parameters (`State.run(Empty, MayDiverge, s0, prog)`) is read as the
//!   callee's body with each `match` on such a parameter taken, in the body
//!   and in the lambdas that capture one, if that body is such a handler.
//! - [`site`]: recognises the form above.
//! - [`fuse`]: writes the handler's two lambdas in the form the rest of
//!   [`super`] reads a convention from: a return clause of the result and
//!   the state, and a dispatch of the operation, `k`, `jump` and the state
//!   in which a clause that resumes last ends in `apply jump(v, s′)`. A
//!   clause it can't write so leaves the handler with the runner.
//!
//! What a return clause or a clause that never resumes gives is still a
//! `Delay`: the code that replaces a handle site hands it to the runner.

use std::rc::Rc;

use stitchwort_core::collections::HashMap;
use stitchwort_core::partial::Primitive;

use super::super::rename;
use super::{JUMP, K, OP, STATE, mentions};
use crate::ir::{
    Arm, Body, Expr, GlobalId, GlobalKind, Lambda, LambdaId, MatchKind, PrimOp, Program, Slot,
    TypeId,
};

/// A parameter or capture known to hold a constructor without fields: its
/// place, the type and the tag.
pub(super) type Known = Vec<(u32, TypeId, u32)>;

/// A function's body read for a call that passes constants: its frame, and
/// the body, in which the parameters are still slots `0..params`.
pub(super) struct Revealed {
    pub params: u32,
    pub frame: Slot,
    pub body: Expr,
}

/// The bodies read so far, by function and constants, and the lambdas
/// copied for constant captures.
#[derive(Default)]
pub(super) struct Reveal {
    bodies: HashMap<(GlobalId, Known), Option<Rc<Revealed>>>,
    lambdas: HashMap<(LambdaId, Known), LambdaId>,
}

/// The arguments of a call that are constructors without fields, of a type
/// that isn't a computation's.
pub(super) fn constants(args: &[Expr], comp: TypeId) -> Known {
    (args.iter().enumerate())
        .filter_map(|(i, a)| match a {
            Expr::Ctor(t, tag, f) if f.is_empty() && *t != comp => Some((i as u32, *t, *tag)),
            _ => None,
        })
        .collect()
}

impl Reveal {
    /// What was read for `g` called with `known`, if it is a handler
    /// around partial code.
    pub(super) fn get(&self, g: GlobalId, known: &Known) -> Option<Rc<Revealed>> {
        self.bodies.get(&(g, known.clone())).cloned().flatten()
    }

    /// Reads `g` for a call with `known`, once: kept if the body is a
    /// handler around partial code ([`site`]).
    pub(super) fn read(&mut self, program: &mut Program, comp: TypeId, g: GlobalId, known: &Known) {
        let key = (g, known.clone());
        if known.is_empty() || self.bodies.contains_key(&key) {
            return;
        }
        let GlobalKind::Function { params, body } = &program.globals[g.0 as usize].kind else {
            self.bodies.insert(key, None);
            return;
        };
        let (params, frame, expr) = (*params, body.frame, body.expr.clone());
        // Only a body that holds a handler of this kind at all.
        let mut holds = false;
        super::super::walk_expr(&expr, |e| {
            holds |= matches!(e, Expr::Prim(PrimOp::Delay(Primitive::FoldD), _));
        });
        if !holds {
            self.bodies.insert(key, None);
            return;
        }
        let locals: HashMap<Slot, (TypeId, u32)> =
            known.iter().map(|(i, t, tag)| (*i, (*t, *tag))).collect();
        let lambdas_before = program.lambdas.len();
        let mut folder = Folder {
            program,
            comp,
            made: &mut self.lambdas,
        };
        let body = folder.fold(&expr, &locals, &HashMap::default(), &[]);
        let found = site(program, &body).is_some().then(|| {
            Rc::new(Revealed {
                params,
                frame,
                body,
            })
        });
        if found.is_none() {
            // The copies are of no use: nothing names them.
            program.lambdas.truncate(lambdas_before);
            self.lambdas.retain(|_, l| (l.0 as usize) < lambdas_before);
        }
        self.bodies.insert(key, found);
    }
}

/// Takes each `match` on a slot or capture known to hold a constructor
/// without fields, copying the lambdas that capture one.
struct Folder<'p> {
    program: &'p mut Program,
    comp: TypeId,
    made: &'p mut HashMap<(LambdaId, Known), LambdaId>,
}

impl Folder<'_> {
    fn constant(&self, e: &Expr, locals: &HashMap<Slot, (TypeId, u32)>) -> Option<(TypeId, u32)> {
        match e {
            Expr::Ctor(t, tag, f) if f.is_empty() && *t != self.comp => Some((*t, *tag)),
            Expr::Local(x) => locals.get(x).copied(),
            _ => None,
        }
    }

    /// `e` with what is known put in: `locals` for its slots, `captured`
    /// for its captures, the others of which are renumbered by `kept`.
    fn fold(
        &mut self,
        e: &Expr,
        locals: &HashMap<Slot, (TypeId, u32)>,
        captured: &HashMap<u32, (TypeId, u32)>,
        kept: &[Option<u32>],
    ) -> Expr {
        let all = |this: &mut Self, es: &[Expr]| -> Vec<Expr> {
            es.iter()
                .map(|e| this.fold(e, locals, captured, kept))
                .collect()
        };
        match e {
            Expr::Captured(i) => match captured.get(i) {
                Some((t, tag)) => Expr::Ctor(*t, *tag, Vec::new()),
                None => match kept.get(*i as usize) {
                    Some(Some(j)) => Expr::Captured(*j),
                    _ => e.clone(),
                },
            },
            Expr::Local(_)
            | Expr::Global(_)
            | Expr::Erased
            | Expr::Lit(_)
            | Expr::DoneK
            | Expr::Unreachable => e.clone(),
            Expr::Call(g, a) => Expr::Call(*g, all(self, a)),
            Expr::Prim(op, a) => Expr::Prim(*op, all(self, a)),
            Expr::PartialApp(g, a) => Expr::PartialApp(*g, all(self, a)),
            Expr::Ctor(t, c, a) => Expr::Ctor(*t, *c, all(self, a)),
            Expr::Apply(f, a) => {
                Expr::Apply(Box::new(self.fold(f, locals, captured, kept)), all(self, a))
            }
            Expr::Closure(l, caps) => {
                let caps = all(self, caps);
                let known: Known = (caps.iter().enumerate())
                    .filter_map(|(i, c)| {
                        let (t, tag) = self.constant(c, locals)?;
                        Some((i as u32, t, tag))
                    })
                    .collect();
                if known.is_empty() {
                    return Expr::Closure(*l, caps);
                }
                let copy = self.lambda(*l, &known);
                let rest = (caps.into_iter().enumerate())
                    .filter(|(i, _)| !known.iter().any(|(k, _, _)| *k == *i as u32))
                    .map(|(_, c)| c)
                    .collect();
                Expr::Closure(copy, rest)
            }
            Expr::Let(x, v, b) => {
                let v = self.fold(v, locals, captured, kept);
                let mut inner = locals.clone();
                match self.constant(&v, locals) {
                    Some(c) => inner.insert(*x, c),
                    None => inner.remove(x),
                };
                let b = self.fold(b, &inner, captured, kept);
                Expr::Let(*x, Box::new(v), Box::new(b))
            }
            Expr::Match(x, kind, arms) => {
                let scrutinee = match &**x {
                    Expr::Local(y) => locals.get(y).copied(),
                    Expr::Captured(i) => captured.get(i).copied(),
                    _ => None,
                };
                if let (Some((t, tag)), MatchKind::Data(ty)) = (scrutinee, kind)
                    && t == *ty
                    && let Some(arm) = arms.iter().find(|a| a.ctor == tag && a.fields.is_empty())
                {
                    return self.fold(&arm.body, locals, captured, kept);
                }
                let x = self.fold(x, locals, captured, kept);
                let arms = arms
                    .iter()
                    .map(|arm| {
                        let mut inner = locals.clone();
                        for (_, slot) in &arm.fields {
                            inner.remove(slot);
                        }
                        Arm {
                            ctor: arm.ctor,
                            fields: arm.fields.clone(),
                            body: self.fold(&arm.body, &inner, captured, kept),
                        }
                    })
                    .collect();
                Expr::Match(Box::new(x), *kind, arms)
            }
            Expr::NumSwitch(x, cases, default) => Expr::NumSwitch(
                Box::new(self.fold(x, locals, captured, kept)),
                cases
                    .iter()
                    .map(|(n, e)| (n.clone(), self.fold(e, locals, captured, kept)))
                    .collect(),
                Box::new(self.fold(default, locals, captured, kept)),
            ),
            Expr::If(c, t, f) => Expr::If(
                Box::new(self.fold(c, locals, captured, kept)),
                Box::new(self.fold(t, locals, captured, kept)),
                Box::new(self.fold(f, locals, captured, kept)),
            ),
        }
    }

    /// The copy of lambda `l` for captures `known`, which it no longer
    /// takes.
    fn lambda(&mut self, l: LambdaId, known: &Known) -> LambdaId {
        if let Some(copy) = self.made.get(&(l, known.clone())) {
            return *copy;
        }
        let original = &self.program.lambdas[l.0 as usize];
        let (params, captures, dispatch, origin) = (
            original.params,
            original.captures,
            original.dispatch,
            original.origin.clone(),
        );
        let body = original.body.clone();
        // Its place first, so that a closure of itself in its body finds it.
        let copy = LambdaId(self.program.lambdas.len() as u32);
        self.program.lambdas.push(Lambda {
            params,
            captures: captures - known.len() as u32,
            body: Body {
                frame: body.frame,
                expr: Expr::Unreachable,
            },
            dispatch,
            origin,
        });
        self.made.insert((l, known.clone()), copy);
        let captured: HashMap<u32, (TypeId, u32)> =
            known.iter().map(|(i, t, tag)| (*i, (*t, *tag))).collect();
        let mut next = 0;
        let kept: Vec<Option<u32>> = (0..captures)
            .map(|i| {
                (!captured.contains_key(&i)).then(|| {
                    next += 1;
                    next - 1
                })
            })
            .collect();
        let expr = self.fold(&body.expr, &HashMap::default(), &captured, &kept);
        self.program.lambdas[copy.0 as usize].body.expr = expr;
        copy
    }
}

/// A handler around partial code, given its state where it is made.
pub(super) struct Site {
    /// The handler's lambdas as the code has them.
    pub ret: LambdaId,
    pub dispatch: LambdaId,
    /// The computation, with the `let`s it was bound under.
    pub c: Expr,
    /// The first state.
    pub s0: Expr,
}

/// `e` read through the `let`s `binds`, the innermost last, while it is a
/// slot one of them binds.
fn resolve<'e>(mut e: &'e Expr, binds: &[(Slot, &'e Expr)]) -> &'e Expr {
    let mut upto = binds.len();
    while let Expr::Local(x) = e {
        match binds[..upto].iter().rposition(|(slot, _)| slot == x) {
            Some(at) => {
                e = binds[at].1;
                upto = at;
            }
            None => break,
        }
    }
    e
}

/// The state a lambda `λgo. apply go(s)` gives `go`, read where a closure
/// of it with `caps` is made: an expression of its captures that only
/// builds, computes and calls. Such code is total (what may not finish is
/// a `Delay`, which is refused here), so it gives the same state computed
/// where the closure is made as it does when `go` arrives.
fn given_state(program: &Program, l: LambdaId, caps: &[Expr]) -> Option<Expr> {
    fn over(e: &Expr, caps: &[Expr]) -> Option<Expr> {
        let all = |es: &[Expr]| es.iter().map(|e| over(e, caps)).collect::<Option<Vec<_>>>();
        Some(match e {
            Expr::Captured(i) => caps.get(*i as usize).filter(|c| simple(c))?.clone(),
            Expr::Lit(_) | Expr::Global(_) | Expr::Erased => e.clone(),
            Expr::Ctor(t, c, f) => Expr::Ctor(*t, *c, all(f)?),
            Expr::Prim(op, a)
                if !matches!(op, PrimOp::Delay(_) | PrimOp::Effect(_) | PrimOp::Tick) =>
            {
                Expr::Prim(*op, all(a)?)
            }
            Expr::Call(g, a) => Expr::Call(*g, all(a)?),
            Expr::Apply(f, a) => Expr::Apply(Box::new(over(f, caps)?), all(a)?),
            _ => return None,
        })
    }
    let lambda = &program.lambdas[l.0 as usize];
    let Expr::Apply(f, args) = &lambda.body.expr else {
        return None;
    };
    if lambda.params != 1 || !matches!(**f, Expr::Local(0)) {
        return None;
    }
    let [state] = &args[..] else {
        return None;
    };
    over(state, caps)
}

/// `e` as a handle site: `bindD(foldD(ret, dispatch, c), λgo. apply go(s0))`
/// with `ret` and `dispatch` closures that capture nothing. The fold may be
/// bound by a `let` that is `e`'s first, the continuation by one after it,
/// and the fold's own parts by `let`s inside its value.
pub(super) fn site(program: &Program, e: &Expr) -> Option<Site> {
    let mut outer: Vec<(Slot, &Expr)> = Vec::new();
    let mut tail = e;
    while let Expr::Let(x, v, b) = tail {
        outer.push((*x, v));
        tail = b;
    }
    let Expr::Prim(PrimOp::Delay(Primitive::BindD), a) = tail else {
        return None;
    };
    let [first, next] = &a[..] else {
        return None;
    };
    // The site starts at the fold: only closures are bound after it.
    match outer.split_first() {
        None => {}
        Some(((x, _), rest)) => {
            if !matches!(first, Expr::Local(y) if y == x)
                || rest.iter().any(|(_, v)| !matches!(v, Expr::Closure(..)))
            {
                return None;
            }
        }
    }
    let fold = resolve(first, &outer);
    let Expr::Closure(go, caps) = resolve(next, &outer) else {
        return None;
    };
    let s0 = given_state(program, *go, caps)?;
    if outer.iter().any(|(x, _)| mentions(&s0, *x)) {
        return None;
    }
    let mut inner: Vec<(Slot, &Expr)> = Vec::new();
    let mut tail = fold;
    while let Expr::Let(x, v, b) = tail {
        inner.push((*x, v));
        tail = b;
    }
    let Expr::Prim(PrimOp::Delay(Primitive::FoldD), a) = tail else {
        return None;
    };
    let [ret, dispatch, c] = &a[..] else {
        return None;
    };
    let (Expr::Closure(ret, rc), Expr::Closure(dispatch, dc)) =
        (resolve(ret, &inner), resolve(dispatch, &inner))
    else {
        return None;
    };
    if !rc.is_empty() || !dc.is_empty() {
        return None;
    }
    let c = inner.iter().rev().fold(c.clone(), |c, (x, v)| {
        Expr::Let(*x, Box::new((*v).clone()), Box::new(c))
    });
    Some(Site {
        ret: *ret,
        dispatch: *dispatch,
        c,
        s0,
    })
}

/// `e` after its `let`s, with them.
fn peel(e: Expr) -> (Vec<(Slot, Expr)>, Expr) {
    let mut lets = Vec::new();
    let mut tail = e;
    while let Expr::Let(x, v, b) = tail {
        lets.push((x, *v));
        tail = *b;
    }
    (lets, tail)
}

/// `e`, which is `now(λs. body)` after its `let`s, as those `let`s and then
/// `body` with `s` in slot `state`, the lambda's other slots from `next` on.
fn of_the_state(program: &Program, e: Expr, state: Slot, next: &mut Slot) -> Option<Expr> {
    let (mut lets, tail) = peel(e);
    let Expr::Prim(PrimOp::Delay(Primitive::Now), a) = &tail else {
        return None;
    };
    let binds: Vec<(Slot, &Expr)> = lets.iter().map(|(x, v)| (*x, v)).collect();
    let Expr::Closure(l, caps) = resolve(a.first()?, &binds) else {
        return None;
    };
    let lambda = &program.lambdas[l.0 as usize];
    if lambda.params != 1 || lambda.dispatch {
        return None;
    }
    let base = *next;
    *next += lambda.body.frame.max(1);
    let slots: Vec<Slot> = caps
        .iter()
        .map(|_| {
            *next += 1;
            *next - 1
        })
        .collect();
    let moved = |x: Slot| Some(if x == 0 { state } else { base + x });
    let body = rename(&lambda.body.expr, &moved, &slots, 0)?;
    let caps = caps.clone();
    lets.extend(slots.into_iter().zip(caps));
    Some(super::with_lets(lets, body))
}

/// `e` without the `let`s nothing after them reads, down its tail
/// positions. The IR here is pure: these values are closures and
/// applications of `k`, which only build.
fn prune(e: Expr) -> Expr {
    match e {
        Expr::Let(x, v, b) => {
            let b = prune(*b);
            if mentions(&b, x) {
                Expr::Let(x, v, Box::new(b))
            } else {
                b
            }
        }
        Expr::Match(x, kind, arms) => Expr::Match(
            x,
            kind,
            arms.into_iter()
                .map(|arm| Arm {
                    ctor: arm.ctor,
                    fields: arm.fields,
                    body: prune(arm.body),
                })
                .collect(),
        ),
        Expr::NumSwitch(x, cases, default) => Expr::NumSwitch(
            x,
            cases.into_iter().map(|(n, e)| (n, prune(e))).collect(),
            Box::new(prune(*default)),
        ),
        Expr::If(c, t, f) => Expr::If(c, Box::new(prune(*t)), Box::new(prune(*f))),
        other => other,
    }
}

/// Whether `e` only names a value: it can be read again later in the same
/// straight line of code.
fn simple(e: &Expr) -> bool {
    match e {
        Expr::Local(_) | Expr::Lit(_) | Expr::Global(_) | Expr::Erased => true,
        Expr::Ctor(_, _, f) => f.iter().all(simple),
        _ => false,
    }
}

/// `e` with each tail `bindD(apply k(v), λgo. apply go(s′))` made
/// `apply jump(v, s′)`; other tails are left.
fn jumps(program: &Program, e: Expr, binds: &mut Vec<(Slot, Expr)>) -> Expr {
    match e {
        Expr::Let(x, v, b) => {
            binds.push((x, (*v).clone()));
            let b = jumps(program, *b, binds);
            binds.pop();
            Expr::Let(x, v, Box::new(b))
        }
        Expr::Match(x, kind, arms) => Expr::Match(
            x,
            kind,
            arms.into_iter()
                .map(|arm| {
                    // A field hides an outer binding of its slot.
                    let before = binds.len();
                    binds.extend(arm.fields.iter().map(|(_, s)| (*s, Expr::Unreachable)));
                    let body = jumps(program, arm.body, binds);
                    binds.truncate(before);
                    Arm {
                        ctor: arm.ctor,
                        fields: arm.fields,
                        body,
                    }
                })
                .collect(),
        ),
        Expr::NumSwitch(x, cases, default) => Expr::NumSwitch(
            x,
            cases
                .into_iter()
                .map(|(n, e)| (n, jumps(program, e, binds)))
                .collect(),
            Box::new(jumps(program, *default, binds)),
        ),
        Expr::If(c, t, f) => Expr::If(
            c,
            Box::new(jumps(program, *t, binds)),
            Box::new(jumps(program, *f, binds)),
        ),
        Expr::Prim(PrimOp::Delay(Primitive::BindD), a) => {
            let refs: Vec<(Slot, &Expr)> = binds.iter().map(|(x, v)| (*x, v)).collect();
            let jump = || -> Option<Expr> {
                let [first, next] = &a[..] else {
                    return None;
                };
                let Expr::Apply(f, args) = resolve(first, &refs) else {
                    return None;
                };
                let [v] = &args[..] else {
                    return None;
                };
                if !matches!(resolve(f, &refs), Expr::Local(K)) {
                    return None;
                }
                let Expr::Closure(go, caps) = resolve(next, &refs) else {
                    return None;
                };
                let state = given_state(program, *go, caps)?;
                simple(v).then(|| Expr::Apply(Box::new(Expr::Local(JUMP)), vec![v.clone(), state]))
            };
            match jump() {
                Some(jump) => jump,
                None => Expr::Prim(PrimOp::Delay(Primitive::BindD), a),
            }
        }
        other => other,
    }
}

/// Each operation clause of dispatch body `e` (a match on `op`, of type
/// `Plus`, as [`super::clauses_of`] reads it) rewritten by `clause`.
fn clauses(
    e: &mut Expr,
    op: Slot,
    plus: TypeId,
    left: u32,
    clause: &mut dyn FnMut(Expr) -> Option<Expr>,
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
            let Expr::Match(_, MatchKind::Data(_), ops) = &mut arm.body else {
                return None;
            };
            for a in ops {
                let body = std::mem::replace(&mut a.body, Expr::Unreachable);
                a.body = clause(body)?;
            }
        } else if let Some(f) = field
            && matches!(&arm.body, Expr::Match(y, MatchKind::Data(t), _)
                if *t == plus && matches!(**y, Expr::Local(s) if s == f))
        {
            clauses(&mut arm.body, f, plus, left, clause)?;
        } else {
            // The other abilities' operations. None reaches a handler whose
            // site is rewritten: that is done only where every operation
            // under it is seen and answered in place.
            arm.body = Expr::Unreachable;
        }
    }
    Some(())
}

/// The handler `ret`, `dispatch` of a [`Site`] in the form a convention is
/// read from: a return clause of the result and the state, and a dispatch
/// of the operation, `k`, `jump` and the state. `None` if a clause isn't
/// `now` of a function of the state.
pub(super) fn fuse(
    program: &Program,
    plus: TypeId,
    ret: LambdaId,
    dispatch: LambdaId,
) -> Option<(Lambda, Lambda)> {
    let (r, d) = (
        &program.lambdas[ret.0 as usize],
        &program.lambdas[dispatch.0 as usize],
    );
    if r.params != 1 || r.captures != 0 || r.dispatch {
        return None;
    }
    if d.params != 2 || d.captures != 0 || !d.dispatch {
        return None;
    }
    // The return clause: its result in slot 0, the state in slot 1.
    let mut next = r.body.frame.max(1) + 1;
    let body = rename(
        &r.body.expr,
        &|x| Some(if x == 0 { 0 } else { x + 1 }),
        &[],
        0,
    )?;
    let ret_body = prune(of_the_state(program, body, 1, &mut next)?);
    let fused_ret = Lambda {
        params: 2,
        captures: 0,
        body: Body {
            frame: next,
            expr: ret_body,
        },
        dispatch: false,
        origin: r.origin.clone(),
    };
    // The dispatch: the operation and `k` stay in slots 0 and 1; `jump` and
    // the state take 2 and 3.
    debug_assert!(OP == 0 && K == 1 && JUMP == 2 && STATE == 3);
    let mut next = d.body.frame.max(2) + 2;
    let mut body = rename(
        &d.body.expr,
        &|x| Some(if x < 2 { x } else { x + 2 }),
        &[],
        0,
    )?;
    clauses(&mut body, OP, plus, program.shapes.left, &mut |clause| {
        let clause = of_the_state(program, clause, STATE, &mut next)?;
        Some(prune(jumps(program, clause, &mut Vec::new())))
    })?;
    let fused_dispatch = Lambda {
        params: 4,
        captures: 0,
        body: Body {
            frame: next,
            expr: body,
        },
        dispatch: true,
        origin: d.origin.clone(),
    };
    Some((fused_ret, fused_dispatch))
}

/// The slots `e` reads that nothing in it binds, in order.
pub(super) fn free(e: &Expr) -> Vec<Slot> {
    fn go(e: &Expr, bound: &mut Vec<Slot>, out: &mut Vec<Slot>) {
        match e {
            Expr::Local(x) => {
                if !bound.contains(x) && !out.contains(x) {
                    out.push(*x);
                }
            }
            Expr::Let(x, v, b) => {
                go(v, bound, out);
                bound.push(*x);
                go(b, bound, out);
                bound.pop();
            }
            Expr::Match(x, _, arms) => {
                go(x, bound, out);
                for arm in arms {
                    let before = bound.len();
                    bound.extend(arm.fields.iter().map(|(_, s)| *s));
                    go(&arm.body, bound, out);
                    bound.truncate(before);
                }
            }
            _ => {
                let mut children = Vec::new();
                super::super::push_children(e, &mut children);
                for child in children {
                    go(child, bound, out);
                }
            }
        }
    }
    let mut out = Vec::new();
    go(e, &mut Vec::new(), &mut out);
    out.sort_unstable();
    out
}
