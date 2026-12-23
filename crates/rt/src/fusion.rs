//! State-passing handlers run as a loop (docs/proposals/effect-runtime.md
//! §4 A′ and §9.1.5, D1162; stage 4d), shared by the runtime's lowering and
//! the JS backend.
//!
//! A handler whose result is a function of a state, at the empty row,
//!
//! ```text
//! handle prog() with
//!   | return x => s => x
//!   | next u, k => s => k s (s + 1)
//! ```
//!
//! is a fold whose clauses each return a function of the state, and a
//! clause that resumes calls `k`'s function with the next state. In JS that
//! is a chain of calls, one per operation, each a tail call that JS doesn't
//! optimise, so it overflows the stack. This pass recognises the shape in
//! the elaborated term, after elaboration (no elaborator change, so no hash
//! changes), and rewrites the fold's clauses so that the backends can run
//! it as a loop with the state in a variable:
//!
//! - each operation clause `x, k => s => body` (under `Done` at the closed
//!   empty row) becomes `x, k => jump => s => body′`, where `body′` is
//!   `body` with every `k v s′` in tail position (through `let`s, applied
//!   lambdas, `if`, `Decidable.elim` and, where the caller supplies their
//!   bodies, `match`es) replaced by `jump v s′`;
//! - at the closed empty row the return clause `x => Done e` becomes
//!   `x => e`, so it gives the state's function directly.
//!
//! The backends' fold (`effFoldState` in JS, [`crate::effect::EffectOp`]'s
//! `FoldState…` natively) applies a clause to the operation, a real `k`, a
//! `jump` that only records its two arguments, and the state; if the clause
//! returns a recorded jump, it goes on with the rest of the computation from
//! `v` and the state `s′`, in the same loop; anything else is the result.
//! Every other use of `k` (not in tail position, twice, stored, under a
//! lambda) gets the real `k`, which runs the same loop from where the
//! operation was, so the meaning is the tree's whatever the clause does.
//!
//! Recognised, for a `foldComp` whose carrier is
//!
//! - `Comp NoOp NoRes (S -> R)` (the closed empty row: `handle` with
//!   `runPure` around it): the return clause must be `Done e` and every
//!   operation clause `Done e`;
//! - `CompIn Empty (S -> R)`, or `S -> R` once empty-row specialisation has
//!   reduced that (an empty-row variant of a handler written for `{e}`):
//!   any clauses, since `doneIn Empty` is the identity.
//!
//! At a row whose operations never resume (`{Fail}`), the runtime's lowering
//! rewrites a fold given its state at once in the same way
//! ([`StateFusion::fuse_final`], [`crate::final_rows`]).
//!
//! A clause that is `k v` itself, at the closed empty row (where `k v` is
//! `Done` of the state's function), is `s => k v s`: a jump.
//!
//! A clause whose `e` isn't a lambda is eta-expanded (`s => e s`), which
//! is sound since generated code is pure and total. A fold none of whose
//! clauses has a tail `k v s′` is left alone.
//!
//! A `match` is a call of a lifted definition (`f.%match1`) whose body is a
//! case tree. Called in tail position with `k` among its arguments, it is
//! inlined, its parameters bound to the arguments (or replaced by them,
//! where they're variables), so that the arms' `k v s′` are in the clause;
//! the case tree is then followed into each arm. Only a backend that can
//! lower a case tree inside an expression supplies the bodies (the
//! runtime's lowering does; JS's doesn't), and the call is left as it was
//! if no arm resumes in tail position.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::budget::Result;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, Icit, NumArm};
use stitchwort_core::{DataId, DefId, Ev, Term};

use crate::erasure::def_shape;

/// How deeply the tail positions of a clause are followed.
const MAX_DEPTH: usize = 200;

/// How many `match`es are inlined into one fold's clauses.
const MAX_INLINED: usize = 64;

/// The case tree of a lifted `match` (`f.%match1`) for a call with these
/// arguments, under all of its parameters; `None` leaves the call alone.
pub type MatchBodies<'a> = &'a dyn Fn(DefId, &[&Term]) -> Option<Rc<Term>>;

/// What the rewrite of one fold's clauses has done so far.
struct Walk<'a> {
    bodies: Option<MatchBodies<'a>>,
    /// `bind`, at a row of final operations, where `k v` is a computation
    /// that gives the state's function.
    bind: Option<DefId>,
    /// Tail resumptions made jumps.
    jumps: usize,
    /// `match`es inlined.
    inlined: usize,
}

/// What the rewrite needs to know about the core.
pub struct StateFusion {
    comp: DataId,
    no_op: DataId,
    comp_in: Option<DefId>,
    /// `Effects` and the index of its `Empty`.
    row: Option<(DataId, usize)>,
    run_pure: DefId,
    /// `runPure`'s parameters, implicit ones included.
    run_pure_params: usize,
    handle_plus: DefId,
    /// Which of `handlePlus`'s parameters are erased.
    handle_plus_mask: Vec<bool>,
    if_then_else: Option<DefId>,
    elim_dec: Option<DefId>,
    call_d: Option<DefId>,
}

/// A fold to run as a loop: its rewritten return clause and operation
/// function (`foldComp`'s `done` and `call`).
pub struct Fused {
    /// The carrier is a computation (`Comp NoOp NoRes`): the fold's result,
    /// and `k`'s, are `Done` of the state's function.
    pub comp: bool,
    pub done: Term,
    pub call: Term,
    /// How many tail resumptions were made jumps, over all clauses.
    pub jumps: usize,
}

impl StateFusion {
    pub fn new(g: &Ev) -> Option<StateFusion> {
        let r = &g.env.registry();
        let run_pure = r.loaded_def(Builtin::RunPure)?;
        let run_pure_params = def_shape(g, run_pure, false).ok()?.mask().len();
        let handle_plus = r.loaded_def(Builtin::HandlePlus)?;
        let handle_plus_mask = def_shape(g, handle_plus, false).ok()?.mask().to_vec();
        let row = r.loaded_data(Builtin::Row).and_then(|d| {
            let empty = g.data(d).ctors().iter().position(|c| &*c.name == "Empty")?;
            Some((d, empty))
        });
        Some(StateFusion {
            comp: r.loaded_data(Builtin::Comp)?,
            no_op: r.loaded_data(Builtin::NoOp)?,
            comp_in: r.loaded_def(Builtin::CompIn),
            row,
            run_pure,
            run_pure_params,
            handle_plus,
            handle_plus_mask,
            if_then_else: r.loaded_def(Builtin::IfThenElse),
            elim_dec: r.loaded_def(Builtin::ElimDec),
            call_d: r.loaded_def(Builtin::CallD),
        })
    }

    /// `foldComp`'s arguments (`ops`, `res`, `t`, the carrier, `done`,
    /// `call`, `c`, and any it's applied to after), rewritten if the fold is
    /// a state-passing handler at the empty row. `bodies` gives the case
    /// trees of the `match`es to follow, if the backend can inline them.
    pub fn fuse(
        &self,
        g: &Ev,
        args: &[&Term],
        bodies: Option<MatchBodies>,
    ) -> Result<Option<Fused>> {
        if args.len() < 7 {
            return Ok(None);
        }
        let Some(comp) = self.carrier(args[3]) else {
            return Ok(None);
        };
        self.rewrite(g, args, comp, None, bodies)
    }

    /// The same for a fold whose carrier is `Comp op res (S -> Comp op res
    /// R)`, `op` holding only operations that never resume, and whose
    /// result is given its state at once ([`crate::final_rows`], which
    /// checks both): `Done` of a function from the state to the
    /// computation that the fold and its state give. `bind` is the
    /// library's.
    ///
    /// An operation of the other abilities ends the run, whatever the
    /// state, so it is a clause like any other that never resumes: the
    /// computation that performs it.
    pub(crate) fn fuse_final(
        &self,
        g: &Ev,
        args: &[&Term],
        bind: DefId,
        bodies: Option<MatchBodies>,
    ) -> Result<Option<Fused>> {
        if args.len() != 7 {
            return Ok(None);
        }
        self.rewrite(g, args, true, Some(bind), bodies)
    }

    fn rewrite(
        &self,
        g: &Ev,
        args: &[&Term],
        comp: bool,
        bind: Option<DefId>,
        bodies: Option<MatchBodies>,
    ) -> Result<Option<Fused>> {
        let done = if comp {
            let Term::Lam(x, i, body, _) = args[4].strip_loc() else {
                return Ok(None);
            };
            let e = match (self.done_field(body), bind) {
                (Some(e), _) => e.clone(),
                (None, Some(bind)) => given_state(g, body, bind)?,
                (None, None) => return Ok(None),
            };
            Term::Lam(x.clone(), *i, Rc::new(e), ProofMark::Unknown)
        } else {
            args[4].clone()
        };
        // `handlePlus [5 implicit] (elim [implicit…] clause…) forward`. The
        // runtime arguments are told by erasure, not by how they're applied
        // (a term may have every application marked explicit).
        let Some((head, plus_args)) = spine_icit(args[5]) else {
            return Ok(None);
        };
        if !matches!(head, Term::Def(id) if *id == self.handle_plus)
            || plus_args.len() > self.handle_plus_mask.len()
        {
            return Ok(None);
        }
        let runtime: Vec<usize> = (0..plus_args.len())
            .filter(|i| !self.handle_plus_mask[*i])
            .collect();
        let [elim_at, forward_at] = runtime[..] else {
            return Ok(None);
        };
        if forward_at != plus_args.len() - 1 {
            return Ok(None);
        }
        let Some((elim_head, elim_args)) = spine_icit(plus_args[elim_at].0) else {
            return Ok(None);
        };
        let Term::Def(elim_id) = elim_head else {
            return Ok(None);
        };
        let Ok(elim_shape) = def_shape(g, *elim_id, false) else {
            return Ok(None);
        };
        let elim_mask = elim_shape.mask();
        if elim_args.len() > elim_mask.len() {
            return Ok(None);
        }
        let forward = if let Some(bind) = bind {
            let Some(forward) = self.final_forward(g, plus_args[forward_at].0, bind)? else {
                return Ok(None);
            };
            Some(forward)
        } else {
            None
        };
        let mut walk = Walk {
            bodies,
            bind,
            jumps: 0,
            inlined: 0,
        };
        let mut elim = elim_head.clone();
        for (i, (arg, icit)) in elim_args.iter().enumerate() {
            let arg = if elim_mask[i] {
                (*arg).clone()
            } else {
                let Some(clause) = self.clause(g, arg, comp, &mut walk)? else {
                    return Ok(None);
                };
                clause
            };
            elim = Term::app_icit(elim, arg, *icit);
        }
        if walk.jumps == 0 {
            return Ok(None);
        }
        let mut call = head.clone();
        for (i, (arg, icit)) in plus_args.iter().enumerate() {
            let arg = match &forward {
                _ if i == elim_at => elim.clone(),
                Some(forward) if i == forward_at => forward.clone(),
                _ => (*arg).clone(),
            };
            call = Term::app_icit(call, arg, *icit);
        }
        Ok(Some(Fused {
            comp,
            done,
            call,
            jumps: walk.jumps,
        }))
    }

    /// Whether the carrier is a state's function at the empty row: `Some
    /// (true)` for `Comp NoOp NoRes (S -> R)`, `Some(false)` for `CompIn
    /// Empty (S -> R)` or, once specialisation has reduced that, `S -> R`.
    fn carrier(&self, carrier: &Term) -> Option<bool> {
        let (head, args) = carrier.spine();
        let (comp, t) = match head.strip_loc() {
            Term::Data(d, params) if *d == self.comp && args.is_empty() && params.len() == 3 => {
                if !matches!(params[0].strip_loc(), Term::Data(n, a) if *n == self.no_op && a.is_empty())
                {
                    return None;
                }
                (true, &*params[2])
            }
            Term::Def(id) if Some(*id) == self.comp_in && args.len() == 2 => {
                let (row, empty) = self.row?;
                if !matches!(args[0].strip_loc(), Term::Ctor(d, c, _) if *d == row && *c == empty) {
                    return None;
                }
                (false, args[1])
            }
            // `CompIn Empty (S -> R)` with the `CompIn` already reduced away,
            // as the empty-row specialisation does: a plain type can be a
            // fold's carrier only that way.
            Term::Pi(..) if args.is_empty() => (false, carrier),
            _ => return None,
        };
        matches!(strip(t), Term::Pi(..)).then_some(comp)
    }

    /// `e`, if `term` is `Done e`.
    fn done_field<'t>(&self, term: &'t Term) -> Option<&'t Term> {
        match strip(term) {
            Term::Ctor(d, 0, fields) if *d == self.comp && fields.len() == 1 => Some(&fields[0]),
            _ => None,
        }
    }

    /// Operation clause `x => k => body` as `x => k => jump => s => body′`.
    fn clause(&self, g: &Ev, clause: &Term, comp: bool, walk: &mut Walk) -> Result<Option<Term>> {
        let Term::Lam(x, xi, inner, _) = strip(clause) else {
            return Ok(None);
        };
        let Term::Lam(k, ki, body, _) = strip(inner) else {
            return Ok(None);
        };
        // The state's function, under `x` and `k`.
        let eta;
        let f = if comp {
            match self.done_field(body) {
                Some(f) => f,
                None if let Some(bind) = walk.bind => {
                    eta = given_state(g, body, bind)?;
                    &eta
                }
                None => {
                    // `k v` itself, not `Done` of a function: `k` gives
                    // `Done` of the state's function, so the clause is
                    // `s => k v s`, a jump.
                    let Term::App(kf, v, _) = strip(body) else {
                        return Ok(None);
                    };
                    if !matches!(strip(kf), Term::Var(0)) || v.mentions(0) {
                        return Ok(None);
                    }
                    walk.jumps += 1;
                    let v = v.shift(g, 2, 0)?;
                    let body = Term::app(Term::app(Term::Var(1), v), Term::Var(0));
                    let lam =
                        |name, icit, body| Term::Lam(name, icit, Rc::new(body), ProofMark::Unknown);
                    return Ok(Some(lam(
                        x.clone(),
                        *xi,
                        lam(
                            k.clone(),
                            *ki,
                            lam(
                                "jump".into(),
                                Icit::Explicit,
                                lam("s".into(), Icit::Explicit, body),
                            ),
                        ),
                    )));
                }
            }
        } else {
            &**body
        };
        // Its body under `x`, `k`, `jump` and `s`: `jump` is a new binder
        // between `k` and `s`.
        let (s, body) = match strip(f) {
            Term::Lam(s, _, b, _) => (s.clone(), b.shift(g, 1, 1)?),
            other => ("s".into(), Term::app(other.shift(g, 2, 0)?, Term::Var(0))),
        };
        let body = self.tail(g, &body, 0, walk)?;
        let lam = |name, icit, body| Term::Lam(name, icit, Rc::new(body), ProofMark::Unknown);
        Ok(Some(lam(
            x.clone(),
            *xi,
            lam(
                k.clone(),
                *ki,
                lam("jump".into(), Icit::Explicit, lam(s, Icit::Explicit, body)),
            ),
        )))
    }

    /// `term`, under `depth` more binders than the clause's body (where `s`
    /// is 0, `jump` 1 and `k` 2), with its tail resumptions made jumps.
    fn tail(&self, g: &Ev, term: &Term, depth: usize, walk: &mut Walk) -> Result<Term> {
        if depth > MAX_DEPTH {
            return Ok(term.clone());
        }
        let jump =
            |v: &Term, s: &Term| Term::app(Term::app(Term::Var(1 + depth), v.clone()), s.clone());
        match term {
            Term::Loc(span, inner) => {
                return Ok(Term::Loc(*span, Rc::new(self.tail(g, inner, depth, walk)?)));
            }
            Term::Ann(inner, _) => return self.tail(g, inner, depth, walk),
            // `k v s′`.
            Term::App(f, s, _) => {
                if let Some(v) = self.resume(f, depth) {
                    walk.jumps += 1;
                    return Ok(jump(v, s));
                }
            }
            _ => {}
        }
        // `bind (k v) (r => r s′)`.
        if let Some(bind) = walk.bind
            && let Some((Term::Def(id), args)) = spine_icit(term)
            && *id == bind
            && let [_, _, _, _, (value, _), (next, _)] = args[..]
            && let Some(v) = self.resume(value, depth)
            && let Some(s) = applied_first(next)
        {
            walk.jumps += 1;
            return Ok(jump(v, &s.instantiate_var(g, 0)?));
        }
        // `let r := k v; r s′`, or the same as an applied lambda.
        let bound = match term {
            Term::Let(_, _, value, body, false, _) => Some((&**value, &**body)),
            Term::App(f, value, _) => match strip(f) {
                Term::Lam(_, _, body, _) => Some((&**value, &**body)),
                _ => None,
            },
            _ => None,
        };
        if let Some((value, body)) = bound {
            if let Some(v) = self.resume(value, depth)
                && let Term::App(r, s, _) = strip(body)
                && matches!(strip(r), Term::Var(0))
                && !s.mentions(0)
            {
                walk.jumps += 1;
                // `s` is under the `let`'s binder, which it doesn't use.
                return Ok(jump(v, &s.instantiate_var(g, 0)?));
            }
            let body = self.tail(g, body, depth + 1, walk)?;
            return Ok(match term {
                Term::Let(x, ty, value, _, skip, _) => Term::Let(
                    x.clone(),
                    ty.clone(),
                    value.clone(),
                    Rc::new(body),
                    *skip,
                    ProofMark::Unknown,
                ),
                Term::App(f, value, icit) => {
                    let Term::Lam(x, li, _, _) = strip(f) else {
                        unreachable!("matched above")
                    };
                    Term::App(
                        Rc::new(Term::Lam(x.clone(), *li, Rc::new(body), ProofMark::Unknown)),
                        value.clone(),
                        *icit,
                    )
                }
                _ => unreachable!("matched above"),
            });
        }
        if let Term::Let(x, ty, value, body, true, _) = term {
            let body = self.tail(g, body, depth + 1, walk)?;
            return Ok(Term::Let(
                x.clone(),
                ty.clone(),
                value.clone(),
                Rc::new(body),
                true,
                ProofMark::Unknown,
            ));
        }
        // `Bool.ifThenElse [a] c (_ => t) (_ => e)` and `Decidable.elim [p]
        // [a] d (h => t) (r => e)`: both branches. Each gives its branch's
        // result as its own, in tail position (`Bool.ifThenElse` is lowered
        // to a test; `Decidable.elim`'s cases are `yes h` and `no r`).
        if let Some((Term::Def(id), args)) = spine_icit(term)
            && let Some(at) = self.branches(*id, args.len())
            && let (Term::Lam(xt, it, t, _), Term::Lam(xe, ie, e, _)) =
                (strip(args[at].0), strip(args[at + 1].0))
        {
            let t = self.tail(g, t, depth + 1, walk)?;
            let e = self.tail(g, e, depth + 1, walk)?;
            let mut out = Term::Def(*id);
            for (i, (arg, icit)) in args.iter().enumerate() {
                let arg = if i == at {
                    Term::Lam(xt.clone(), *it, Rc::new(t.clone()), ProofMark::Unknown)
                } else if i == at + 1 {
                    Term::Lam(xe.clone(), *ie, Rc::new(e.clone()), ProofMark::Unknown)
                } else {
                    (*arg).clone()
                };
                out = Term::app_icit(out, arg, *icit);
            }
            return Ok(out);
        }
        // A case tree's arms, each under its constructor's fields.
        match term {
            Term::Case(ix, d, branches) => {
                let mut out = Vec::with_capacity(branches.len());
                for branch in branches.iter() {
                    let body = match &branch.body {
                        Some(body) => Some(Rc::new(self.tail(
                            g,
                            body,
                            depth + branch.names.len(),
                            walk,
                        )?)),
                        None => None,
                    };
                    out.push(Branch {
                        names: branch.names.clone(),
                        body,
                    });
                }
                return Ok(Term::Case(*ix, *d, out.into()));
            }
            Term::NumCase(ix, arms, default) => {
                let mut out = Vec::with_capacity(arms.len());
                for arm in arms.iter() {
                    out.push(NumArm {
                        value: arm.value.clone(),
                        body: Rc::new(self.tail(g, &arm.body, depth, walk)?),
                    });
                }
                let default = self.tail(g, default, depth, walk)?;
                return Ok(Term::NumCase(*ix, out.into(), Rc::new(default)));
            }
            _ => {}
        }
        // A lifted `match` given `k`, inlined: kept only if an arm jumps.
        if let Some(bodies) = walk.bodies
            && walk.inlined < MAX_INLINED
            && let Some((Term::Def(id), args)) = spine_icit(term)
            && is_lifted_match(g, *id)
            && args.len() == g.def(*id).arity()
            && args.iter().any(|(arg, _)| arg.mentions(2 + depth))
        {
            let args: Vec<&Term> = args.iter().map(|(arg, _)| *arg).collect();
            if let Some(tree) = bodies(*id, &args) {
                walk.inlined += 1;
                let before = walk.jumps;
                let inlined = inline(g, &tree, &args)?;
                let out = self.tail(g, &inlined, depth, walk)?;
                if walk.jumps > before {
                    return Ok(out);
                }
            }
        }
        Ok(term.clone())
    }

    /// The forward `o => k => …` of a row whose operations never resume, as
    /// `o => k => jump => s => Call o′ Done`, where `Call o′ …` is what it
    /// performs. `None` if it has another shape than the elaborator's.
    fn final_forward(&self, g: &Ev, forward: &Term, bind: DefId) -> Result<Option<Term>> {
        let Term::Lam(o, oi, inner, _) = strip(forward) else {
            return Ok(None);
        };
        let Term::Lam(k, ki, body, _) = strip(inner) else {
            return Ok(None);
        };
        // `callD d row o′ k`, `Call o′ rest`, or `bind (Call o′ rest) k`.
        let call = |t: &Term| match strip(t) {
            Term::Ctor(d, 1, fields) if *d == self.comp && fields.len() == 2 => {
                Some(fields[0].clone())
            }
            _ => None,
        };
        let performed = match spine_icit(body) {
            Some((Term::Def(id), args)) if *id == bind && args.len() == 6 => call(args[4].0),
            Some((Term::Def(id), args)) if Some(*id) == self.call_d && args.len() == 5 => {
                Some(Rc::new(args[3].0.clone()))
            }
            _ => call(body),
        };
        let Some(performed) = performed.filter(|o| !o.mentions(0)) else {
            return Ok(None);
        };
        let lam =
            |x: &str, icit, body| Term::Lam(x.into(), icit, Rc::new(body), ProofMark::Unknown);
        let done = Term::Ctor(self.comp, 0, vec![Rc::new(Term::Var(0))]);
        let call = Term::Ctor(
            self.comp,
            1,
            vec![
                Rc::new(performed.shift(g, 2, 0)?),
                Rc::new(lam("y", Icit::Explicit, done)),
            ],
        );
        let state = lam("jump", Icit::Explicit, lam("s", Icit::Explicit, call));
        Ok(Some(lam(o, *oi, lam(k, *ki, state))))
    }

    /// Where the two branches are among the arguments of `id` applied to
    /// `n` arguments, if it's a conditional whose result is a branch's.
    fn branches(&self, id: DefId, n: usize) -> Option<usize> {
        if Some(id) == self.if_then_else && n == 4 {
            Some(2)
        } else if Some(id) == self.elim_dec && n == 5 {
            Some(3)
        } else {
            None
        }
    }

    /// `v`, if `term` is `k`'s state function for `v`: `k v` (an empty-row
    /// variant, where `k` gives the function), or `runPure (k v)` (the
    /// closed empty row, where `k` gives `Done` of it).
    fn resume<'t>(&self, term: &'t Term, depth: usize) -> Option<&'t Term> {
        let k = 2 + depth;
        let call = |t: &'t Term| match strip(t) {
            Term::App(f, v, _) if matches!(strip(f), Term::Var(i) if *i == k) => Some(&**v),
            _ => None,
        };
        if let Some(v) = call(term) {
            return Some(v);
        }
        let (head, args) = term.spine();
        match head {
            Term::Def(id) if *id == self.run_pure && args.len() == self.run_pure_params => {
                call(args[args.len() - 1])
            }
            _ => None,
        }
    }
}

/// `s`, if `next` is `r => r s` and `s` doesn't mention `r` (it is under its
/// binder).
pub(crate) fn applied_first(next: &Term) -> Option<&Term> {
    let Term::Lam(_, _, body, _) = strip(next) else {
        return None;
    };
    match strip(body) {
        Term::App(r, s, _) if matches!(strip(r), Term::Var(0)) && !s.mentions(0) => Some(&**s),
        _ => None,
    }
}

/// `s => bind c (f => f s)`: computation `c`, which gives a function of the
/// state, as a function of the state.
fn given_state(g: &Ev, c: &Term, bind: DefId) -> Result<Term> {
    let lam =
        |x: &str, body| Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown);
    let next = lam("f", Term::app(Term::Var(0), Term::Var(1)));
    // `bind`'s first four arguments are types, which nothing reads.
    let mut call = Term::Def(bind);
    for _ in 0..4 {
        call = Term::app_icit(call, Term::Refl, Icit::Implicit);
    }
    call = Term::app(call, c.shift(g, 1, 0)?);
    Ok(lam("s", Term::app(call, next)))
}

/// Whether `id` is a `match` lifted out of a definition (`f.%match1`).
pub(crate) fn is_lifted_match(g: &Ev, id: DefId) -> bool {
    g.def(id)
        .path()
        .rsplit('.')
        .next()
        .is_some_and(|last| last.starts_with("%match"))
}

/// `tree`, under one binder per argument, applied to `args`: a variable argument replaces its
/// parameter, and any other is bound to it by an applied lambda, so that a
/// case tree's scrutinee stays a variable.
pub(crate) fn inline(g: &Ev, tree: &Term, args: &[&Term]) -> Result<Term> {
    let mut lams = tree.clone();
    for _ in args {
        lams = Term::Lam(
            "x".into(),
            Icit::Explicit,
            Rc::new(lams),
            ProofMark::Unknown,
        );
    }
    bind(g, &lams, args, 0)
}

/// [`inline`] on `lams`, a lambda per argument, with `bound` arguments
/// bound by lambdas so far.
fn bind(g: &Ev, lams: &Term, args: &[&Term], bound: usize) -> Result<Term> {
    let Some((first, rest)) = args.split_first() else {
        return Ok(lams.clone());
    };
    let Term::Lam(x, icit, body, _) = lams else {
        unreachable!("a lambda per argument")
    };
    let first = first.shift(g, bound, 0)?;
    if let Term::Var(to) = strip(&first) {
        return bind(g, &body.instantiate_var(g, *to)?, rest, bound);
    }
    let body = bind(g, body, rest, bound + 1)?;
    Ok(Term::App(
        Rc::new(Term::Lam(
            x.clone(),
            *icit,
            Rc::new(body),
            ProofMark::Unknown,
        )),
        Rc::new(first),
        Icit::Explicit,
    ))
}

/// Locations and annotations taken off.
pub(crate) fn strip(term: &Term) -> &Term {
    let mut term = term;
    while let Term::Loc(_, t) | Term::Ann(t, _) = term {
        term = t;
    }
    term
}

/// `f a b c` as `f` and its arguments with how each is applied, looking
/// through locations; `None` if it isn't an application.
pub(crate) fn spine_icit(term: &Term) -> Option<(&Term, Vec<(&Term, Icit)>)> {
    let mut args = Vec::new();
    let mut head = strip(term);
    while let Term::App(f, a, icit) = head {
        args.push((a.as_ref(), *icit));
        head = strip(f);
    }
    if args.is_empty() {
        return None;
    }
    args.reverse();
    Some((head, args))
}
