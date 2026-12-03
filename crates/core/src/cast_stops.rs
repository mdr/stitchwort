//! The casts a run stops at rather than trusting (D3820): a cast into data
//! whose proof may rely on an open goal's assumption. A cast is a `J`, or a
//! `case` on a proof of a proposition with indices (an equality of the
//! user's own, `Same a b`): its branch is checked with the indices
//! identified, as `J`'s base is with the equation's sides.
//!
//! Every runtime takes a cast's base, or such a `case`'s only branch,
//! without looking at the proof (`erase.rs`, rule 4 and `E-PROP-ELIM`'s
//! exception), which is right only if what the proof states holds.
//! A `?` standing for a proof is an assumption whose statement may be false
//! (`? : Nat = Bool`), and a cast along it would treat a value as the wrong
//! type: the run would print something wrong, or crash. So when `run` or
//! `build` goes ahead with holes (D3818), each such cast stops the run where
//! it's reached, naming a `?`, as a `?` standing for data does. A program
//! is its entry points and everything they mention, at any depth
//! ([`crate::assumption::mentions`]). One that reaches no assumption has
//! no stops, and is lowered and run exactly as before, whatever else is
//! loaded beside it; and calls from definitions outside the program taint
//! nothing, so a `?` it never uses changes nothing.
//!
//! The analysis over-approximates: in a program that relies on a hole, a
//! cast stops unless its proof is shown to rely on none. A proof is shown to when
//! everything it mentions is: a definition that relies on no assumption
//! ([`crate::assumption::relies_on`]) and takes no proof out of data; a
//! variable that is data (a value can't make a proof false; a proof it
//! carries comes out through a field, below); a `let` whose value is shown
//! to; or a proof parameter of a definition that is only ever called
//! directly, every call passing a proof shown to (a fixpoint over the whole
//! environment, per definition, not per call). What can't be traced counts
//! as relying on a hole: a proof bound by a lambda (unless applied there
//! and then) or taken out of a field of data (by a match or a projection,
//! there or anywhere in a definition the proof mentions, or in one that
//! definition mentions in turn: `proofOf box`, where `proofOf` matches on
//! the box, is as untraced as `box.proof`), and a proof parameter of a
//! definition used as a value, applied to too few arguments, or exported.
//! A cast that stops because of one of those names the first open goal the
//! program relies on, since it can't know which.
//!
//! A `J` is named by the address of its proof in a definition's checked
//! body, which the reference evaluator reads in place, and the lowerers in
//! place or in copies that share the proof. A copy whose proof was copied
//! too (substituted into by inlining) has another address, and is judged
//! by its proof alone: a free variable in it counts as relying on a hole.
//! A `case` is named by the address of its branches, and the lowerers'
//! passes rebuild those, so a copy is judged by its proposition: it stops
//! if any `case` on a proof of that proposition does.

use std::cell::RefCell;
use std::rc::Rc;

use crate::assumption::{Decl, mentions, relies_on};
use crate::budget::{Limits, Result};
use crate::collections::{HashMap, HashSet};
use crate::ev::Ev;
use crate::term::{Branch, DataId, DefId, ProofMark, Sort, Term};

/// The casts of a program with holes that stop the run
/// ([`CastStops::stop`]).
pub struct CastStops {
    /// Definitions with a smaller index were final before the first
    /// assumption was made, so rely on none.
    floor: usize,
    /// The hole named where the analysis can't tell which: the first open
    /// goal the program relies on (or, failing one, its first assumption).
    unknown: DefId,
    /// The walk ran out of nesting (or work) before finishing, so what it
    /// found is incomplete: every cast stops, naming `unknown`.
    overflowed: bool,
    /// Each cast in a checked body, by the address of its proof (a `J`) or
    /// of its branches (a `case`), with the assumption it may rely on, or
    /// `None` if it's shown to rely on none.
    found: HashMap<usize, Option<DefId>>,
    /// The propositions some `case` in a checked body casts along a proof
    /// that may rely on an assumption, with one such assumption: what a
    /// copy of a `case` is judged by.
    matched: HashMap<DataId, DefId>,
    /// Whether the definition being walked is one the program runs: only
    /// those count towards `matched`.
    running: bool,
    /// For each definition asked about, whether it may take a proof out of
    /// data ([`CastStops::extracts`]).
    extracting: RefCell<HashMap<DefId, bool>>,
}

const PASS: &str = "cast stops";

/// What a variable is known to be bound to: `None` for something that
/// relies on no assumption, or an assumption it may rely on.
type Bound = Option<DefId>;

impl CastStops {
    /// The stops of the program whose entry points are `roots` (one
    /// `main`, or every export of a build), or `None` if it relies on no
    /// assumption, so that no cast needs one.
    pub fn of(g: &Ev, roots: &[DefId]) -> Option<Rc<CastStops>> {
        let defs = g.env.defs();
        let floor = defs.iter().position(|d| d.assumption.is_some())?;
        let mut program: HashSet<Decl> = HashSet::default();
        let mut reached: Vec<Decl> = roots.iter().map(|id| Decl::Def(*id)).collect();
        while let Some(node) = reached.pop() {
            if program.insert(node) {
                mentions(g, node, &mut |d| reached.push(d));
            }
        }
        let in_program = |id: DefId| program.contains(&Decl::Def(id));
        let relied = |goal: bool| {
            (floor..defs.len()).map(DefId).find(|id| {
                let def = &defs[id.0];
                in_program(*id) && def.assumption.is_some() && (!goal || def.is_open_goal())
            })
        };
        let unknown = relied(true).or_else(|| relied(false))?;
        // `Budget::nesting` checks the stack only inside an operation. This
        // one starts with fresh counters (so no earlier exhaustion makes a
        // cast stop) and ends, restoring the caller's, when `of` returns.
        let _op = g
            .machine
            .budget
            .operation(Limits::stack_only(Limits::default().stack));
        let mut stops = CastStops {
            floor,
            unknown,
            overflowed: false,
            found: HashMap::default(),
            matched: HashMap::default(),
            running: false,
            extracting: RefCell::default(),
        };
        // For each definition, what each of its proof parameters may be
        // bound to; absent, all rely on none. A definition whose
        // parameters change is walked again.
        let mut params: HashMap<DefId, Vec<Bound>> = HashMap::default();
        for (index, def) in defs.iter().enumerate() {
            if def.export() {
                let id = DefId(index);
                let proofs = proof_params(g, id);
                let slots = params.entry(id).or_insert_with(|| vec![None; proofs.len()]);
                for (slot, proof) in slots.iter_mut().zip(proofs) {
                    if proof {
                        *slot = Some(unknown);
                    }
                }
            }
        }
        let mut pending: Vec<DefId> = (0..defs.len()).map(DefId).collect();
        while let Some(id) = pending.pop() {
            let def = g.def(id);
            if def.assumption.is_some() || crate::erase::of_def(g, id).is_some_and(|e| e.result) {
                continue;
            }
            let mut env: Vec<Bound> = params
                .get(&id)
                .cloned()
                .unwrap_or_else(|| vec![None; def.arity()]);
            env.resize(def.arity(), None);
            let mut calls: Vec<(DefId, usize, DefId)> = Vec::new();
            stops.running = in_program(id);
            for body in def.body.iter().chain(def.run_body.iter()) {
                // A body that doesn't open as its arity says can't be
                // walked, which counts as unfinished too.
                let walked = peel(body, def.arity())
                    .is_some_and(|tree| stops.walk(g, tree, &mut env, &mut calls).is_ok());
                if !walked {
                    // The analysis is unfinished: over-approximate by
                    // stopping at every cast (D3820), never running one
                    // unchecked.
                    stops.overflowed = true;
                    return Some(Rc::new(stops));
                }
            }
            // A definition outside the program isn't run, so what it passes
            // reaches no cast. Its own casts are still judged, in case a
            // runtime copies one from it.
            if !in_program(id) {
                continue;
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
        if self.overflowed {
            return Some(self.unknown);
        }
        if let Some(known) = self.found.get(&(Rc::as_ptr(proof) as usize)) {
            return *known;
        }
        // A copy: what it mentions from outside can't be traced.
        self.mentioned(g, proof, &[], true)
    }

    /// The assumption the run stops at when it reaches a `case` with these
    /// `branches` on an erased proof of proposition `d`, or `None` if it
    /// takes the branch as usual.
    pub fn stop_match(&self, g: &Ev, d: DataId, branches: &[Branch]) -> Option<DefId> {
        if !casts(g, d) || branches.is_empty() {
            return None;
        }
        if self.overflowed {
            return Some(self.unknown);
        }
        match self.found.get(&(branches.as_ptr() as usize)) {
            Some(known) => *known,
            None => self.matched.get(&d).copied(),
        }
    }

    /// Whether proof definition `root` may give a proof that was stored in
    /// data: it, or a definition it mentions (in its body, at any depth),
    /// reads a proof field of a value. Such a proof is only as good as the
    /// value's, which can't be traced, even when `root` relies on no
    /// assumption itself.
    fn extracts(&self, g: &Ev, root: DefId) -> bool {
        if let Some(known) = self.extracting.borrow().get(&root) {
            return *known;
        }
        let proof_field = |d: DataId, c: usize, i: usize| {
            let data = g.data(d);
            data.sort() != Sort::Prop
                && (data.ctors().get(c))
                    .is_none_or(|ctor| ctor.field_sorts.get(i).is_none_or(|s| *s == Sort::Prop))
        };
        let mut seen: HashSet<DefId> = HashSet::default();
        let mut pending = vec![root];
        let mut found = false;
        'defs: while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            match self.extracting.borrow().get(&id) {
                Some(true) => {
                    found = true;
                    break;
                }
                Some(false) => continue,
                None => {}
            }
            let def = g.def(id);
            for body in def.body.iter().chain(def.run_body.iter()) {
                for (term, _) in body.subterms() {
                    found = match term {
                        Term::Def(next) => {
                            pending.push(*next);
                            false
                        }
                        Term::Proj(d, i, _) => proof_field(*d, 0, *i),
                        Term::Case(_, d, branches) => (branches.iter().enumerate())
                            .any(|(c, b)| (0..b.names.len()).any(|i| proof_field(*d, c, i))),
                        _ => false,
                    };
                    if found {
                        break 'defs;
                    }
                }
            }
        }
        let mut memo = self.extracting.borrow_mut();
        if found {
            memo.insert(root, true);
        } else {
            // Everything `root` reaches was walked, and none reads a field.
            memo.extend(seen.into_iter().map(|id| (id, false)));
        }
        found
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

    /// An assumption proof `term` may rely on, over `env`: through a
    /// definition it mentions, a variable of `env` (any variable from
    /// outside, if `untraced`), or a proof taken out of a field, by `term`
    /// or by a definition it mentions. A variable counts only where it is
    /// a sub-term, which is everywhere a proof can use one: a `case`, whose
    /// scrutinee is an index and no sub-term, appears only in a
    /// definition's case tree, never inline in a proof.
    fn mentioned(&self, g: &Ev, term: &Term, env: &[Bound], untraced: bool) -> Option<DefId> {
        term.subterms().find_map(|(t, under)| match t {
            Term::Def(id) => self
                .relies(g, *id)
                .or_else(|| self.extracts(g, *id).then_some(self.unknown)),
            Term::Var(ix) => {
                let outer = ix.checked_sub(under)?;
                if untraced {
                    return Some(self.unknown);
                }
                env.len()
                    .checked_sub(outer + 1)
                    .map_or(Some(self.unknown), |l| env[l])
            }
            Term::Proj(d, i, _) => g
                .data(*d)
                .ctors()
                .first()
                .is_none_or(|c| c.field_erased.get(*i).is_none_or(|e| *e))
                .then_some(self.unknown),
            _ => None,
        })
    }

    /// Records what the cast at `address` may rely on. An assumption found
    /// on any walk stays: the same term may be walked under several
    /// environments (a definition walked again, a term shared by two
    /// places), and the cast stops if any of them finds one.
    fn note(&mut self, address: usize, relied: Bound) {
        let known = self.found.entry(address).or_insert(relied);
        if known.is_none() {
            *known = relied;
        }
    }

    /// What a binder marked `mark`, bound to something untraced, may rely
    /// on: data relies on nothing a cast could use.
    fn untraced(&self, mark: ProofMark) -> Bound {
        (mark != ProofMark::NotProof).then_some(self.unknown)
    }

    /// Notes that definition `id` is used other than by a direct call with
    /// its first `given` arguments: its later proof parameters may be bound
    /// to anything.
    fn escapes(&self, g: &Ev, id: DefId, given: usize, calls: &mut Vec<(DefId, usize, DefId)>) {
        for (i, proof) in proof_params(g, id).into_iter().enumerate().skip(given) {
            if proof {
                calls.push((id, i, self.unknown));
            }
        }
    }

    /// Walks a body under `env`, noting each cast and what its proof may
    /// rely on, and in `calls` each proof argument that may rely on one.
    fn walk(
        &mut self,
        g: &Ev,
        term: &Term,
        env: &mut Vec<Bound>,
        calls: &mut Vec<(DefId, usize, DefId)>,
    ) -> Result<()> {
        g.machine.budget.nesting(PASS)?;
        match term {
            Term::J(_, base, proof, mark) => {
                if *mark != ProofMark::Proof {
                    let relied = self.mentioned(g, proof, env, false);
                    self.note(Rc::as_ptr(proof) as usize, relied);
                }
                self.walk(g, base, env, calls)?;
            }
            Term::Let(_, _, value, body, _, mark) => {
                self.walk(g, value, env, calls)?;
                let bound = match mark {
                    ProofMark::NotProof => None,
                    _ => self.mentioned(g, value, env, false),
                };
                env.push(bound);
                self.walk(g, body, env, calls)?;
                env.pop();
            }
            Term::Def(id) => self.escapes(g, *id, 0, calls),
            Term::Ann(t, _) | Term::Loc(_, t) => self.walk(g, t, env, calls)?,
            Term::App(..) => {
                let (head, args) = term.spine();
                match head {
                    Term::Def(id) => {
                        let proofs = proof_params(g, *id);
                        self.escapes(g, *id, args.len(), calls);
                        for (i, arg) in args.iter().enumerate() {
                            if proofs.get(i).copied().unwrap_or(false) {
                                // A proof isn't run: only what it relies on counts.
                                if let Some(hole) = self.mentioned(g, arg, env, false) {
                                    calls.push((*id, i, hole));
                                }
                            } else {
                                self.walk(g, arg, env, calls)?;
                            }
                        }
                    }
                    // `(x => body) a`: `x` is bound to `a`.
                    Term::Lam(..) => {
                        let level = env.len();
                        let mut body = head;
                        let mut used = 0;
                        while let (Term::Lam(_, _, inner, mark), Some(arg)) =
                            (body.strip_loc(), args.get(used))
                        {
                            let bound = match mark {
                                ProofMark::NotProof => None,
                                _ => self.mentioned(g, arg, &env[..level], false),
                            };
                            env.push(bound);
                            body = inner;
                            used += 1;
                        }
                        self.walk(g, body, env, calls)?;
                        env.truncate(level);
                        for arg in &args {
                            self.walk(g, arg, env, calls)?;
                        }
                    }
                    _ => {
                        self.walk(g, head, env, calls)?;
                        for arg in &args {
                            self.walk(g, arg, env, calls)?;
                        }
                    }
                }
            }
            Term::Lam(_, _, body, mark) => {
                env.push(self.untraced(*mark));
                self.walk(g, body, env, calls)?;
                env.pop();
            }
            Term::Case(ix, d, branches) => {
                let data = g.data(*d);
                let scrutinee =
                    (env.len().checked_sub(ix + 1)).map_or(Some(self.unknown), |l| env[l]);
                if casts(g, *d) && !branches.is_empty() {
                    self.note(branches.as_ptr() as usize, scrutinee);
                    if let Some(hole) = scrutinee
                        && self.running
                    {
                        self.matched.entry(*d).or_insert(hole);
                    }
                }
                for (c, branch) in branches.iter().enumerate() {
                    let Some(body) = &branch.body else {
                        continue;
                    };
                    let level = env.len();
                    for f in 0..branch.names.len() {
                        let erased = (data.ctors().get(c))
                            .and_then(|ctor| ctor.field_erased.get(f).copied())
                            .unwrap_or(true);
                        env.push(erased.then_some(self.unknown));
                    }
                    self.walk(g, body, env, calls)?;
                    env.truncate(level);
                }
            }
            // Types and proofs aren't run.
            Term::Pi(..) | Term::Data(..) | Term::Eq(..) | Term::Sort(_) => {}
            _ => {
                let mut done = Ok(());
                term.for_each_child(|child, under| {
                    if done.is_err() {
                        return;
                    }
                    let level = env.len();
                    env.resize(level + under, Some(self.unknown));
                    done = self.walk(g, child, env, calls);
                    env.truncate(level);
                });
                done?;
            }
        }
        Ok(())
    }
}

/// Whether a `case` on a proof of `d`, in code that runs, is a cast: `d`
/// is a proposition with indices, which the branch is checked with as its
/// constructor gives them. One without indices refines nothing.
fn casts(g: &Ev, d: DataId) -> bool {
    let data = g.data(d);
    data.sort() == Sort::Prop && !data.indices().is_empty()
}

/// For each parameter of definition `id` (up to its arity), whether it may
/// be a proof: its binder in the type isn't marked as data.
fn proof_params(g: &Ev, id: DefId) -> Vec<bool> {
    let def = g.def(id);
    let mut ty = def.ty.strip_loc();
    (0..def.arity())
        .map(|_| match ty {
            Term::Pi(_, _, _, codomain, mark) => {
                ty = codomain.strip_loc();
                *mark != ProofMark::NotProof
            }
            _ => true,
        })
        .collect()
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
