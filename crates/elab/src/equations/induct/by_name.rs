//! A recursive call on a variable that an arm has matched to a number
//! literal (SW-9281): `f m` in `| 7 => f m`, where `m` is a part of `n`.
//!
//! A case's statement has the literal there: its hypothesis is `motive 7 (f
//! 7)`, and `f.induct … 7` proves it. But the termination check relates a
//! number to nothing, where it relates a constructor's rebuilt value (`Succ
//! k`, `[c, ..s]`) to what a `match` took apart. The definition is accepted
//! because its own call says `m`. So the proof's calls say it too: in the
//! arm of the case tree where `m` is 7, `f.induct … m` proves the same
//! statement. A character is the same, a constructor around its number.
//!
//! The literal needn't be in any statement (SW-9387): `f rest` in `| [_, ..rest]
//! => f rest`, below an arm `['a', 'b', 'c', ..r]`, is also reached where that
//! arm stopped after the `'b'`, and there `rest` is `['b', ..]`. So whether
//! this helps is known only once the proof's tree is built.
//!
//! Where `f`'s own call says a variable, so does the proof's, with the same
//! variables taken apart above it: the check then relates the two as it did for
//! `f`, whatever the patterns are.
//!
//! Under a lifted `match` that isn't in tail position, `m` is 7 only by the
//! hypothesis's premise `e: m = 7`: there `f.induct … m`, a proof of `motive
//! m (f m)`, is carried along `e` by `J`.
//!
//! Only tried where the proof without it isn't seen to terminate. The kernel
//! checks what comes out as any proof.

use super::*;

/// Whether `t` has a number literal in it.
pub(super) fn has_number(t: &Term) -> bool {
    t.subterms().any(|(t, _)| matches!(t, Term::Nat(_)))
}

/// Whether `t`, a term at depth `at`, is the value `v`. Of a constructor's
/// fields a proof is any other (a character's, that its number is one).
///
/// Depth: one frame for each constructor of `v` inside another, and a number
/// is compared with `Succ`s one by one: as deep as the arms' patterns.
fn same(g: &Ev, t: &Term, at: usize, v: &PV) -> bool {
    let nat = |d: &DataId| g.env.builtins().nat == Some(*d);
    let before = |n: &BigUint| Rc::new(n.clone() - 1u32);
    match (t.strip_loc(), v) {
        (Term::Var(i), PV::Var(l)) => at.checked_sub(1 + i) == Some(*l),
        (Term::Nat(n), PV::Nat(m)) => n == m,
        (Term::Ctor(d, c, ts), PV::Ctor(e, k, vs)) => {
            d == e
                && c == k
                && ts.len() == vs.len()
                && ts.iter().zip(vs).all(|(t, v)| same(g, t, at, v))
        }
        (Term::Nat(n), PV::Ctor(d, c, vs)) if nat(d) => match vs.as_slice() {
            [v] => *c == 1 && n.bits() > 0 && same(g, &Term::Nat(before(n)), at, v),
            _ => *c == 0 && n.bits() == 0,
        },
        (Term::Ctor(d, c, ts), PV::Nat(n)) if nat(d) => match ts.as_slice() {
            [t] => *c == 1 && n.bits() > 0 && same(g, t, at, &PV::Nat(before(n))),
            _ => *c == 0 && n.bits() == 0,
        },
        (Term::Refl, _) => true,
        _ => false,
    }
}

/// `t`, a term at depth `at`, with `with` for the value `v` where it is that
/// or has it in a constructor's field.
///
/// Depth: one frame for each constructor inside another, as deep as the
/// alternative's pattern.
fn put(g: &Ev, t: &Term, at: usize, v: &PV, with: &Term) -> Term {
    if same(g, t, at, v) {
        return with.clone();
    }
    match t.strip_loc() {
        Term::Ctor(d, c, ts) => {
            let ts = ts.iter().map(|t| put(g, t, at, v, with)).collect();
            Term::ctor(*d, *c, ts)
        }
        _ => t.clone(),
    }
}

/// An argument of a call.
type Arg = (Term, Icit);

/// A premise `x = value` of an induction hypothesis, about a variable `x` of
/// the case. Levels are those of the case's proof.
struct Premise {
    level: usize,
    x: usize,
    value: PV,
}

/// The premises `x = value` of `ih`, whose own binders end at depth `at`, if
/// one is about a number literal, and `ih`'s arguments with the values they
/// have named: as they are, then with the last premise's, and so on to all.
fn premises(g: &Ev, ih: &Ih, at: usize) -> Option<(Vec<Premise>, Vec<Vec<Arg>>)> {
    let first = at - ih.under.len();
    let mut premises = Vec::new();
    let mut numbers = false;
    for (j, (_, _, ty)) in ih.under.iter().enumerate() {
        if let Term::Eq(_, x, value) = ty.strip_loc()
            && let Term::Var(x) = x.strip_loc()
            && *x >= j
        {
            numbers |= has_number(value);
            let level = first + j;
            premises.push(Premise {
                level,
                x: level - 1 - x,
                value: PV::of(value, level),
            });
        }
    }
    if !numbers {
        return None;
    }
    let mut args = ih.args.clone();
    let mut named = vec![args.clone()];
    for p in premises.iter().rev() {
        let x = Term::Var(at - 1 - p.x);
        for (t, _) in &mut args {
            *t = put(g, t, at, &p.value, &x);
        }
        named.push(args.clone());
    }
    Some((premises, named))
}

/// Whether `ih`, at depth `at` of its case, is proved by a call about the
/// case's variables alone, which its premises name: it needs no theorem of
/// its own (`parts.rs`).
pub(super) fn premises_name_all(g: &Ev, ih: &Ih, at: usize) -> bool {
    let k = ih.under.len();
    premises(g, ih, at + k)
        .and_then(|(_, mut named)| named.pop())
        .is_some_and(|args| (args.iter()).all(|(t, _)| !(0..k).any(|ix| t.mentions(ix))))
}

impl Elaborator {
    /// `f.induct`'s call for `ih`, whose own binders end at depth `at`,
    /// where it has a premise that gives a variable a number: `call` makes it
    /// for the arguments given, here the variables, and it is carried along
    /// the premises to `ih`'s own. `None` where there is no such premise.
    pub(super) fn induct_by_premise(
        &self,
        d: &Def,
        lay: &Layout,
        ih: &Ih,
        at: usize,
        call: &dyn Fn(&[Arg]) -> Term,
    ) -> R<Option<Term>> {
        let g = &self.ev();
        let Some((premises, mut named)) = premises(g, ih, at) else {
            return Ok(None);
        };
        let Some(args) = named.pop() else {
            return Ok(None);
        };
        let mut proof = call(&args);
        for (p, args) in premises.iter().zip(named.iter().rev()) {
            let to = at + 2;
            let along = |i: usize| -> R<Term> {
                let arg = args[i].0.shift(g, 2, 0)?;
                Ok(put(g, &arg, to, &p.value, &Term::Var(1)))
            };
            let motive = self.induct_motive_at(d, lay, to, &|i, _| along(i), &|_| {
                let args = (args.iter().enumerate())
                    .map(|(i, (_, icit))| Ok((along(i)?, *icit)))
                    .collect::<R<Vec<_>>>()?;
                Ok(apps(Term::Def(d.f), args))
            })?;
            let lam = |x: &str, body| {
                Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
            };
            proof = Term::transport(
                lam("y", lam("e", motive)),
                proof,
                Term::Var(at - 1 - p.level),
                ProofMark::Unknown,
            );
        }
        Ok(Some(proof))
    }
}

impl Tree<'_> {
    /// `proof`, the proof at a leaf whose body in the definition is `body`,
    /// with each argument of its calls of `f.induct` (`id`) that has a number
    /// literal in it given by the variable that is that value here: the one
    /// `f`'s own call there has, if it says one, else a part of the parameter
    /// in the argument's own place, else the innermost.
    pub(super) fn calls_by_name(
        &mut self,
        id: DefId,
        proof: &Term,
        body: &Term,
        fvals: &[PV],
    ) -> R<Term> {
        let g = &self.g();
        let lay = self.lay;
        let own = self.own_calls(body, fvals);
        let mut said = false;
        let named = proof.rewrite_up(g, &mut |t| {
            if !matches!(t, Term::App(..)) {
                return Ok(None);
            }
            let (head, mut args) = {
                let (head, args) = t.spine_icit();
                let args: Vec<(Term, Icit)> = args
                    .into_iter()
                    .map(|(a, icit)| (a.clone(), icit))
                    .collect();
                (head.clone(), args)
            };
            if !matches!(head, Term::Def(x) if x == id) || args.len() != lay.params() {
                return Ok(None);
            }
            // How deep the call is, by the motive's variable, which it
            // passes on.
            let Term::Var(motive) = args[lay.motive()].0.strip_loc() else {
                return Ok(None);
            };
            let at = motive + 1 + lay.motive();
            let place = |j: usize| lay.case(lay.cases) + j;
            let others: Vec<(usize, usize)> = (lay.roles.iter().enumerate())
                .filter_map(|(i, role)| match role {
                    Role::Other(j) => Some((i, place(*j))),
                    _ => None,
                })
                .collect();
            let theirs = own.iter().find(|call| {
                others.iter().all(|&(i, p)| {
                    call[i].is_none_or(|l| same(g, &args[p].0, at, &self.resolve(&PV::Var(l))))
                })
            });
            for &(i, p) in &others {
                if has_number(&args[p].0) {
                    args[p].0 = match theirs.and_then(|call| call[i]) {
                        Some(l) => Term::Var(at - 1 - l),
                        None => self.by_name(g, &args[p].0, at, p),
                    };
                    said |= !has_number(&args[p].0);
                }
            }
            Ok(Some(apps(head, args)))
        })?;
        self.named |= said;
        Ok(named)
    }

    /// `f`'s calls of itself in `body`, a leaf of its tree: the variable here
    /// that each of `f`'s parameters is given, where it is one.
    fn own_calls(&self, body: &Term, fvals: &[PV]) -> Vec<Vec<Option<usize>>> {
        let n = self.d.binders.len();
        (body.subterms())
            .filter_map(|(t, under)| {
                let (head, args) = t.spine();
                if !matches!(head, Term::Def(x) if *x == self.d.f) || args.len() != n {
                    return None;
                }
                let level = |t: &Term| match t.strip_loc() {
                    Term::Var(i) => {
                        let ix = i.checked_sub(under)?;
                        match fvals.get(fvals.len().checked_sub(1 + ix)?)? {
                            PV::Var(l) => Some(*l),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                Some(args.into_iter().map(level).collect())
            })
            .collect()
    }

    /// `t`, a value at depth `at` that `f.induct`'s parameter `param` is
    /// given, by the variables that are it, or are in it, here.
    ///
    /// Depth: one frame for each constructor inside another, as deep as the
    /// arms' patterns.
    fn by_name(&self, g: &Ev, t: &Term, at: usize, param: usize) -> Term {
        if !has_number(t) {
            return t.clone();
        }
        let found = (0..self.depth())
            .filter(|&l| same(g, t, at, &self.resolve(&PV::Var(l))))
            .max_by_key(|&l| (self.part_of(l) == param, l));
        match (found, t.strip_loc()) {
            (Some(l), _) => Term::Var(at - 1 - l),
            (None, Term::Ctor(d, c, ts)) => {
                let ts = ts.iter().map(|t| self.by_name(g, t, at, param)).collect();
                Term::ctor(*d, *c, ts)
            }
            (None, _) => t.clone(),
        }
    }

    /// The variable that the one at `level` was matched out of, through every
    /// split above it, or itself.
    fn part_of(&self, level: usize) -> usize {
        let mut level = level;
        while let Some(whole) = (self.pvals[..level].iter()).position(|v| match v {
            PV::Ctor(_, _, fields) => {
                (fields.iter()).any(|f| matches!(f, PV::Var(l) if *l == level))
            }
            _ => false,
        }) {
            level = whole;
        }
        level
    }
}
