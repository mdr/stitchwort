//! The casts a run stops at rather than trusting (D3820): a cast into data
//! (`J`) whose proof relies on an open goal's assumption.
//!
//! Every runtime takes a cast's base without looking at its proof
//! (`erase.rs`, rule 4), which is right only if the proof's equation holds.
//! A `?` standing for a proof is an assumption whose statement may be false
//! (`? : Nat = Bool`), and a cast along it would treat a value as the wrong
//! type: the run would print something wrong, or crash. So when `run` or
//! `build` goes ahead with holes (D3818), each such cast stops the run where
//! it's reached, naming the `?` its proof relies on, as a `?` standing for
//! data does. A program that relies on no assumption has no stops, and is
//! lowered exactly as before.
//!
//! Which casts: one whose proof mentions a definition that relies on an
//! assumption ([`crate::assumption::relies_on`]), or a variable bound to
//! such a proof: a `let`, or a parameter that some call in the program
//! passes such a proof to. Parameters are tracked per definition, not per
//! call: a function called once with a proof that relies on a `?` stops at
//! its cast on every call, including calls whose proof relies on none. A
//! proof stored in a constructor's field and taken out later, or passed to
//! a function that is a variable, isn't followed.
//!
//! The casts found by following variables are named by the address of
//! their proof in a definition's checked body, which the reference
//! evaluator reads in place, and the lowerers in place or in copies that
//! share the proof. A copy whose proof was copied too (substituted into by
//! inlining) has another address: it stops only if its own proof mentions
//! such a definition.

use std::rc::Rc;

use crate::assumption::{Decl, relies_on};
use crate::collections::HashMap;
use crate::ev::Ev;
use crate::term::{DefId, ProofMark, Term};

/// The casts of a program with holes that stop the run
/// ([`CastStops::stop`]).
pub struct CastStops {
    /// Definitions with a smaller index were final before the first
    /// assumption was made, so rely on none.
    floor: usize,
    /// The casts found by following variables, by the address of their
    /// proof, with the assumption each relies on.
    found: HashMap<usize, DefId>,
}

impl CastStops {
    /// The stops of the programs `g` can run, or `None` if it holds no
    /// assumption, so that no cast needs one.
    pub fn of(g: &Ev) -> Option<Rc<CastStops>> {
        let defs = g.env.defs();
        let floor = defs.iter().position(|d| d.assumption.is_some())?;
        let mut stops = CastStops {
            floor,
            found: HashMap::default(),
        };
        // For each definition, the assumption each parameter may be bound
        // to a proof relying on. Only calls from definitions above the
        // floor can pass one at first; a definition whose parameters gain
        // one is walked (again) to follow them.
        let mut params: HashMap<DefId, Vec<Option<DefId>>> = HashMap::default();
        let mut pending: Vec<DefId> = (floor..defs.len()).map(DefId).collect();
        while let Some(id) = pending.pop() {
            let def = g.def(id);
            if def.assumption.is_some() || crate::erase::of_def(g, id).is_some_and(|e| e.result) {
                continue;
            }
            let mut env: Vec<Option<DefId>> = params
                .get(&id)
                .cloned()
                .unwrap_or_else(|| vec![None; def.arity()]);
            env.resize(def.arity(), None);
            let mut calls: Vec<(DefId, usize, DefId)> = Vec::new();
            let bodies = def.body.iter().chain(def.run_body.iter());
            for body in bodies {
                if let Some(tree) = peel(body, def.arity()) {
                    stops.walk(g, tree, &mut env, &mut calls);
                }
            }
            for (callee, i, hole) in calls {
                let arity = g.def(callee).arity();
                if i >= arity {
                    continue;
                }
                let slots = params.entry(callee).or_insert_with(|| vec![None; arity]);
                if slots[i].is_none() {
                    slots[i] = Some(hole);
                    pending.push(callee);
                }
            }
        }
        Some(Rc::new(stops))
    }

    /// The assumption the run stops at when it reaches cast `j` (a
    /// `Term::J`), or `None` if it takes the cast's base as usual.
    pub fn stop(&self, g: &Ev, j: &Term) -> Option<DefId> {
        let Term::J(_, _, proof, mark) = j else {
            return None;
        };
        if *mark == ProofMark::Proof {
            return None;
        }
        if let Some(hole) = self.found.get(&(Rc::as_ptr(proof) as usize)) {
            return Some(*hole);
        }
        self.mentioned(g, proof, 0, &[])
    }

    /// An assumption `id` relies on.
    fn relies(&self, g: &Ev, id: DefId) -> Option<DefId> {
        let floor = self.floor;
        relies_on(
            g,
            Decl::Def(id),
            &|d| matches!(d, Decl::Def(x) if x.0 < floor),
        )
    }

    /// An assumption `term` relies on, under `binders` binders of its own
    /// over `env`: through a definition it mentions, or a variable of `env`.
    fn mentioned(
        &self,
        g: &Ev,
        term: &Term,
        binders: usize,
        env: &[Option<DefId>],
    ) -> Option<DefId> {
        term.subterms().find_map(|(t, under)| match t {
            Term::Def(id) => self.relies(g, *id),
            Term::Var(ix) => {
                let outer = ix.checked_sub(under + binders)?;
                env.len().checked_sub(outer + 1).and_then(|l| env[l])
            }
            _ => None,
        })
    }

    /// Walks a body under `env`, noting its casts along a proof that
    /// relies on an assumption, and in `calls` each argument that is one.
    fn walk(
        &mut self,
        g: &Ev,
        term: &Term,
        env: &mut Vec<Option<DefId>>,
        calls: &mut Vec<(DefId, usize, DefId)>,
    ) {
        match term {
            Term::J(_, base, proof, mark) => {
                if *mark != ProofMark::Proof
                    && let Some(hole) = self.mentioned(g, proof, 0, env)
                {
                    self.found.insert(Rc::as_ptr(proof) as usize, hole);
                }
                self.walk(g, base, env, calls);
            }
            Term::Let(_, _, value, body, _, _) => {
                self.walk(g, value, env, calls);
                let bound = self.mentioned(g, value, 0, env);
                env.push(bound);
                self.walk(g, body, env, calls);
                env.pop();
            }
            Term::App(..) => {
                let (head, args) = term.spine();
                if let Term::Def(id) = head {
                    for (i, arg) in args.iter().enumerate() {
                        if let Some(hole) = self.mentioned(g, arg, 0, env) {
                            calls.push((*id, i, hole));
                        }
                    }
                } else {
                    self.walk(g, head, env, calls);
                }
                for arg in args {
                    self.walk(g, arg, env, calls);
                }
            }
            // Types and proofs aren't run.
            Term::Pi(..) | Term::Data(..) | Term::Eq(..) | Term::Sort(_) => {}
            _ => term.for_each_child(|child, under| {
                let level = env.len();
                env.resize(level + under, None);
                self.walk(g, child, env, calls);
                env.truncate(level);
            }),
        }
    }
}

/// `body` without its first `n` lambdas, if it has them.
fn peel(body: &Term, n: usize) -> Option<&Term> {
    let mut term = body.strip_loc();
    for _ in 0..n {
        match term {
            Term::Lam(_, _, inner, _) => term = inner.strip_loc(),
            _ => return None,
        }
    }
    Some(term)
}
