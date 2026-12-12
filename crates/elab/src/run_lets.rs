//! Run twins: a local definition that uses a `let` of its owner's body
//! re-creates the `let` inside it (docs/proposals/let.md §A.4), so that
//! proofs about it know the value; but then every call computes the value
//! again. So each such definition `owner.f` also gets a twin `owner.f%run`
//! (`lift.rs`) taking the values of those `let`s after its captures: for
//! the kernel it is `owner.f` with the values unused, and for the runtimes
//! it reads them from its parameters. Once the owner is admitted, the run
//! bodies of the owner and of its helpers call the twin wherever the
//! `let`s are in scope, as a closure capturing them would (SW-6607).
//! Nothing the kernel checks a proof with changes: run bodies are in no
//! hash, and none unfolds in the kernel.
//!
//! A call `owner.f a…` finds each `let` by its value: a `let` in scope
//! whose value is the twin's for those captures `a…`, spelled the same.
//! A `match` helper that calls one gets a twin too, taking the `let`s to
//! pass on; one that takes a `let` as a capture is known to be given its
//! value. Mutually recursive local definitions each take the `let`s any of
//! them uses. A call where one isn't found (from outside the owner, say)
//! stays a call of `owner.f`, which is slower but the same.

use std::rc::Rc;

use stitchwort_core::globals::State;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::same_term;
use stitchwort_core::{DefId, Ev, Icit, Term};

use crate::Elaborator;
use crate::check::Result;
use crate::kernel;
use crate::lift::replace;

/// A local definition's run twin.
pub(crate) struct RunTwin {
    /// The local definition.
    pub helper: DefId,
    /// Its twin, which takes the `let`s' values after `caps` captures.
    pub twin: DefId,
    pub caps: usize,
    /// The `let`s' values, the `j`th a term over the captures and the `j`
    /// `let`s before it.
    pub values: Vec<Term>,
    /// The `let`s, by level in the helper's context, as they were made:
    /// a helper that calls it is given the same ones to pass on.
    pub levels: Vec<usize>,
    pub lets: Vec<Rc<crate::check::LetDef>>,
    /// The whole lifting group of the local definition: its mutually
    /// recursive group, it among them, and the `match` helpers lifted from
    /// those members. Their calls of each other in their own run bodies
    /// stay calls of them, which is what keeps a `%match` helper's call of
    /// its `go` unrouted.
    pub members: Vec<DefId>,
}

impl Elaborator {
    /// After `owner` is admitted: routes the calls in its run body, and in
    /// those of its helpers and twins, through the twins of this
    /// declaration ([`crate::run_lets`]).
    pub(crate) fn route_run_twins(&mut self, owner: DefId) -> Result<()> {
        let prefix = self.kernel.def(owner).path().to_string();
        let within = |path: &str| path == prefix || path.starts_with(&format!("{prefix}."));
        // Another member of the owner's group keeps its own.
        let (twins, others): (Vec<RunTwin>, Vec<RunTwin>) =
            std::mem::take(&mut self.decl.run_twins)
                .into_iter()
                .partition(|t| within(self.kernel.def(t.helper).path()));
        self.decl.run_twins = others;
        let (seeds, others): (Vec<_>, Vec<_>) = std::mem::take(&mut self.decl.run_seeds)
            .into_iter()
            .partition(|(h, _)| within(self.kernel.def(*h).path()));
        self.decl.run_seeds = others;
        let twins: Vec<RunTwin> = twins
            .into_iter()
            .filter(|t| {
                let (h, w) = (self.kernel.def(t.helper), self.kernel.def(t.twin));
                h.state() == State::Final
                    && w.state() == State::Final
                    && **w.path() == *format!("{}%run", h.path())
            })
            .collect();
        if twins.is_empty() {
            return Ok(());
        }
        let first = twins
            .iter()
            .map(|t| t.helper.0)
            .chain(seeds.iter().map(|(h, _)| h.0))
            .chain([owner.0])
            .min()
            .expect("at least the owner");
        for i in first..self.kernel.env.defs().len() {
            let id = DefId(i);
            let def = self.kernel.def(id);
            if def.state() != State::Final
                || def.proof()
                || def.stated()
                || def.assumption().is_some()
            {
                continue;
            }
            if !within(def.path()) {
                continue;
            }
            let Some(body) = def.run_body().cloned() else {
                continue;
            };
            let own = def.own_run_body().cloned();
            // A twin's `let` parameters are known to hold those values, as
            // are a helper's captures that are `let`s (and its twin's).
            let twin = twins.iter().find(|t| t.twin == id);
            let helper = twin.map_or(id, |t| t.helper);
            let captured = seeds.iter().find(|(h, _)| *h == helper).map(|(_, s)| s);
            let mut seed: Vec<Option<Term>> = captured.cloned().unwrap_or_default();
            if let Some(t) = twin {
                seed.resize(t.caps, None);
                seed.extend(t.values.iter().cloned().map(Some));
            }
            // A local definition's calls of its own group stay calls of it
            // in its own run body: they are where a `@[tailrec]` one loops,
            // and its twin takes its place only where it's called.
            let stay: Vec<DefId> = match twins.iter().find(|t| t.members.contains(&id)) {
                Some(t) => t.members.clone(),
                None => vec![id],
            };
            let routed = {
                let g = &self.ev();
                let mut router = Router {
                    g,
                    twins: &twins,
                    stay: &stay,
                    changed: false,
                };
                let routed = router.leading(&body, &seed)?;
                router.changed.then_some(routed)
            };
            let Some(routed) = routed else {
                continue;
            };
            kernel::clear_run_body(&mut self.kernel, id);
            if let Err(e) = kernel::set_run_body(&mut self.kernel, id, &routed) {
                if crate::undo::fatal(&e) {
                    return Err(e);
                }
                if let Some(old) = own {
                    kernel::set_run_body(&mut self.kernel, id, &old)?;
                }
            }
        }
        Ok(())
    }
}

/// Rewrites calls of local definitions with twins into calls of the twins.
struct Router<'a> {
    g: &'a Ev<'a>,
    twins: &'a [RunTwin],
    /// The definitions whose calls aren't routed: the one whose run body
    /// this is, and its mutually recursive group.
    stay: &'a [DefId],
    changed: bool,
}

impl Router<'_> {
    /// `term` with its leading lambdas' variables known to hold `seed`'s
    /// values, where it has one.
    fn leading(&mut self, term: &Term, seed: &[Option<Term>]) -> Result<Term> {
        let mut lams = Vec::new();
        let mut t = term;
        while lams.len() < seed.len() {
            match t {
                Term::Loc(_, inner) => t = inner,
                Term::Lam(x, i, b, m) => {
                    lams.push((x.clone(), *i, *m));
                    t = b;
                }
                _ => break,
            }
        }
        let mut scope: Vec<Option<Term>> = seed[..lams.len()].to_vec();
        let mut out = self.go(t, &mut scope)?;
        for (x, i, m) in lams.into_iter().rev() {
            out = Term::Lam(x, i, Rc::new(out), m);
        }
        Ok(out)
    }

    /// `term`, under binders whose `let` values (over the binders before
    /// each) are `scope`.
    fn go(&mut self, term: &Term, scope: &mut Vec<Option<Term>>) -> Result<Term> {
        self.g.machine.budget.nesting(crate::check::PASS)?;
        let rc =
            |r: &mut Self, t: &Rc<Term>, scope: &mut Vec<Option<Term>>| r.go(t, scope).map(Rc::new);
        Ok(match term {
            Term::Var(_)
            | Term::Def(_)
            | Term::Nat(_)
            | Term::Chars(_)
            | Term::Sort(_)
            | Term::Refl
            | Term::Meta(_) => term.clone(),
            Term::Loc(span, t) => Term::Loc(*span, rc(self, t, scope)?),
            Term::App(..) => {
                let (head, args) = term.spine_icit();
                let mut new_args: Vec<(Term, Icit)> = Vec::with_capacity(args.len());
                for (a, i) in args {
                    new_args.push((self.go(a, scope)?, i));
                }
                let routed = match head.strip_loc() {
                    Term::Def(f) if self.stay.contains(f) => None,
                    Term::Def(f) => match self.twins.iter().find(|t| t.helper == *f) {
                        Some(twin) if new_args.len() >= twin.caps => {
                            self.find(twin, &new_args, scope)?.map(|vars| {
                                let mut call = Term::Def(twin.twin);
                                for (a, i) in &new_args[..twin.caps] {
                                    call = Term::app_icit(call, a.clone(), *i);
                                }
                                for v in vars {
                                    call = Term::app(call, Term::Var(v));
                                }
                                for (a, i) in &new_args[twin.caps..] {
                                    call = Term::app_icit(call, a.clone(), *i);
                                }
                                call
                            })
                        }
                        _ => None,
                    },
                    _ => None,
                };
                match routed {
                    Some(call) => {
                        self.changed = true;
                        call
                    }
                    None => {
                        let mut call = self.go(head, scope)?;
                        for (a, i) in new_args {
                            call = Term::app_icit(call, a, i);
                        }
                        call
                    }
                }
            }
            Term::Lam(x, i, b, m) => {
                scope.push(None);
                let b = rc(self, b, scope);
                scope.pop();
                Term::Lam(x.clone(), *i, b?, *m)
            }
            Term::Pi(x, i, a, b, m) => {
                let a = rc(self, a, scope)?;
                scope.push(None);
                let b = rc(self, b, scope);
                scope.pop();
                Term::Pi(x.clone(), *i, a, b?, *m)
            }
            Term::Let(x, a, v, b, e, m) => {
                let a2 = rc(self, a, scope)?;
                let v2 = rc(self, v, scope)?;
                scope.push(Some((**v).clone()));
                let b = rc(self, b, scope);
                scope.pop();
                Term::Let(x.clone(), a2, v2, b?, *e, *m)
            }
            Term::Case(ix, d, branches) => {
                let mut out = Vec::with_capacity(branches.len());
                for b in branches.iter() {
                    let body = match &b.body {
                        Some(body) => {
                            let at = scope.len();
                            scope.extend(b.names.iter().map(|_| None));
                            let body = rc(self, body, scope);
                            scope.truncate(at);
                            Some(body?)
                        }
                        None => None,
                    };
                    out.push(Branch {
                        names: b.names.clone(),
                        body,
                    });
                }
                Term::Case(*ix, *d, out.into())
            }
            Term::NumCase(ix, arms, default) => {
                let mut out = Vec::with_capacity(arms.len());
                for a in arms.iter() {
                    out.push(NumArm {
                        value: a.value.clone(),
                        body: rc(self, &a.body, scope)?,
                    });
                }
                Term::NumCase(*ix, out.into(), rc(self, default, scope)?)
            }
            Term::Data(d, args) => Term::Data(
                *d,
                args.iter()
                    .map(|a| rc(self, a, scope))
                    .collect::<Result<_>>()?,
            ),
            Term::Ctor(d, c, args) => Term::Ctor(
                *d,
                *c,
                args.iter()
                    .map(|a| rc(self, a, scope))
                    .collect::<Result<_>>()?,
            ),
            Term::Quot(form, args, erased, m) => Term::Quot(
                *form,
                args.iter()
                    .map(|a| rc(self, a, scope))
                    .collect::<Result<_>>()?,
                *erased,
                *m,
            ),
            Term::Ann(e, t) => Term::Ann(rc(self, e, scope)?, rc(self, t, scope)?),
            Term::Eq(ty, a, b) => Term::Eq(
                ty.as_ref().map(|t| rc(self, t, scope)).transpose()?,
                rc(self, a, scope)?,
                rc(self, b, scope)?,
            ),
            Term::J(mo, b, p, m) => Term::J(
                rc(self, mo, scope)?,
                rc(self, b, scope)?,
                rc(self, p, scope)?,
                *m,
            ),
            Term::Proj(d, i, t) => Term::Proj(*d, *i, rc(self, t, scope)?),
        })
    }

    /// For a call of `twin`'s local definition with `args` (under `scope`),
    /// the variable (an index) of each `let` it takes, if every one is in
    /// scope.
    fn find(
        &self,
        twin: &RunTwin,
        args: &[(Term, Icit)],
        scope: &[Option<Term>],
    ) -> Result<Option<Vec<usize>>> {
        let depth = scope.len();
        let k = twin.caps;
        // The levels the `let`s were found at.
        let mut found: Vec<usize> = Vec::new();
        for (j, value) in twin.values.iter().enumerate() {
            let target = replace(self.g, value, k + j, &|l| {
                Ok(if l < k {
                    args[l].0.clone()
                } else {
                    Term::Var(depth - 1 - found[l - k])
                })
            })?;
            let mut hit = None;
            for p in (0..depth).rev() {
                let Some(v) = &scope[p] else { continue };
                if same_term(&target, &v.shift(self.g, depth - p, 0)?) {
                    hit = Some(p);
                    break;
                }
            }
            match hit {
                Some(p) => found.push(p),
                None => return Ok(None),
            }
        }
        Ok(Some(found.iter().map(|p| depth - 1 - p).collect()))
    }
}
