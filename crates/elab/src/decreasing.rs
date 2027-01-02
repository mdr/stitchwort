//! `decreasing`: recursion justified by a measure, compiled to fuel that
//! carries its own proof of being enough (docs/proposals/well-founded-recursion.md,
//! option B, stage 1). The kernel sees only structural recursion.
//!
//! For `def f (x: A) (c: C): B decreasing m x := body` (the header's
//! parameters `x`, the measure's; `c`, any after the colon), the compiler
//! makes:
//!
//! 1. `f.%step (x: A) (%rec: (y: A) -> (c: C) -> [auto decreasing: m y < m x] -> B) (c: C): B`,
//!    the body as written, elaborated with each recursive call `f y c'`
//!    standing for `%rec y c'`, whose `decreasing` argument is found by
//!    `auto` or given as `[decreasing := p]`. It isn't recursive. Each such
//!    proof (and each tactic written in the body) is lifted to a theorem
//!    `f.%step.%proofN` closed over what it uses, and the step passes its
//!    call ([`crate::lift::lift_proof`]), so the step mentions the proof by
//!    its statement only.
//! 2. `f.%go (k: Nat) (x: A) (c: C) (h: m x < k): B`, structural on `k`:
//!    `Zero` is impossible (`m x < 0`), and `Succ k` is `f.%step` with
//!    `%rec` = `y c' p => f.%go k y c' (Nat.leTrans … p h)`.
//! 3. `f (x: A) (c: C): B := f.%go (Succ (m x)) x c (Nat.leRefl (m x))`,
//!    marked to stay folded until something takes it apart, so a goal
//!    shows `f x c`, not the fuel (a theorem isn't: it is sealed outside a
//!    program, and the mark would make its interface digest depend on
//!    whether its proof was checked).
//! 4. `f.%step.%respects`: `f.%step` gives equal results for two `%rec`s
//!    that agree everywhere (and the same for each `match` or local
//!    definition lifted from it that uses `%rec`, those whose lemmas refer
//!    to each other defined as one group), by the same case tree, each leaf by rewriting one
//!    recursive call at a time (`J`), through an `if` by
//!    `Decidable.elimCong`/`Bool.ifThenElseCong`.
//! 5. `f.%irrel`: the amount of fuel doesn't matter, by induction on it.
//! 6. `f.unfold (x: A) (c: C): f x c = f.%step x (y c' => f y c') c`, the
//!    definition's own equation (Lean's `f.eq_def`). Where a plain `if` gave
//!    a recursive call its condition, it is `f x c = f.%plain x (y c' => f y
//!    c') c` instead, with that `if` plain ([`plain`]).
//!
//! The runtimes run `f.%step x (y c' => f y c') c` instead of the fuelled
//! body ([`stitchwort_core::globals::Def::run_body`]). A `theorem` gets 1 to
//! 3 only: its proof recurses on the measure, and nothing unfolds it.
//!
//! A tuple `decreasing (m1, m2)` is lexicographic (stage 3d): the proof is a
//! `Nat.LexLess` (`Nat.LexLess3` and `Nat.LexLess4` for three and four
//! parts, SW-6207), and 2, 3, 5 and 6 have a fuel per part
//! ([`Plan::lex_parts`], `lex_go`, `lex_irrel`, `lex_unfold_parts`).

mod plain;

use std::cell::Cell;
use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::collections::HashMap;
use stitchwort_core::globals::State;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::{Elim, Head, eval, force, same_term};
use stitchwort_core::{DataId, DefId, Ev, Icit, Name, Term, Value};
use stitchwort_syntax::ast::{self, Decl, Expr, Pattern};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, check};
use crate::congruence::{self, Lookup, without_rows};
use crate::term_util::apps;
use crate::{Elaborator, Global, Result, kernel, retries, scope};

/// The parameter of `f.%step` that recursive calls stand for.
pub(crate) const REC: &str = "%rec";

/// The name of a `match`'s equation in a `decreasing` body when the source
/// doesn't name it (`match e with`, an arm calling the definition): the
/// call's proof can use it, and no source can name it.
pub(crate) const FOUND: &str = "%found";

/// Whether a `match` with alternatives `alts` is in a `decreasing` body and
/// an alternative may call the definition, in its guard or its body: by
/// name, as a function or a dot call, which is enough to give the `match`
/// its equation (an unused one costs nothing: the lifted helper captures
/// only what it uses, so it never takes the equation).
pub(crate) fn arms_call_itself(cx: &Ctx, alts: &[ast::Alt]) -> bool {
    let Some(target) = cx.e.decl.decreasing.borrow().as_ref().map(|a| a.target) else {
        return false;
    };
    let g = cx.g();
    let full = g.def(target).name().to_string();
    let last = full.rsplit('.').next().unwrap_or(&full);
    let last_of = |text: &str| text.rsplit('.').next() == Some(last);
    let calls = |e: &Expr| {
        crate::module::free_names_of(e).iter().any(|r| match r {
            crate::module::Ref::Name(n) => last_of(&n.text),
            crate::module::Ref::Dot(_, method, _) => method == last,
        })
    };
    alts.iter().any(|alt| {
        alt.guard.as_ref().is_some_and(|g| calls(&g.cond)) || alt.body.as_ref().is_some_and(calls)
    })
}

/// The name of the auto parameter a recursive call's proof is passed as:
/// `[decreasing := p]`.
const PROOF: &str = "decreasing";

const PASS: &str = "decreasing checker";

/// While the body of a definition with `decreasing` is elaborated: which
/// definition a recursive call names, and what its measure is, for the
/// message when a call's obligation can't be proved.
pub(crate) struct Active {
    pub target: DefId,
    /// Whether the body calls the definition at all.
    pub used: Cell<bool>,
    /// The measure of the definition's own parameters (the first `header`
    /// variables of the body's context).
    pub measure: Term,
    /// A lexicographic measure's parts after the first, `decreasing (m1,
    /// m2, …)`; empty for a single measure.
    pub more: Vec<Term>,
    pub header: usize,
}

/// The most parts a lexicographic measure may have: std core has
/// `Nat.LexLess`, `Nat.LexLess3` and `Nat.LexLess4`.
const MAX_PARTS: usize = 4;

/// A parameter in a telescope: its name, how it's passed, and its type (in
/// the context of the ones before it).
#[derive(Clone)]
pub(crate) struct Binder {
    pub(crate) name: Name,
    pub(crate) icit: Icit,
    pub(crate) ty: Term,
}

/// The first `count` parameters of type `ty` (all of them if `None`), and
/// what's left.
pub(crate) fn split_pis(ty: &Term, count: Option<usize>) -> (Vec<Binder>, Term) {
    let mut binders = Vec::new();
    let mut ty = ty.strip_loc();
    while count.is_none_or(|c| binders.len() < c) {
        let Term::Pi(name, icit, dom, cod, _) = ty else {
            break;
        };
        binders.push(Binder {
            name: name.clone(),
            icit: *icit,
            ty: (**dom).clone(),
        });
        ty = cod.strip_loc();
    }
    (binders, ty.clone())
}

pub(crate) fn pis(binders: &[Binder], body: Term) -> Term {
    binders.iter().rev().fold(body, |body, b| {
        Term::Pi(
            b.name.clone(),
            b.icit,
            Rc::new(b.ty.clone()),
            Rc::new(body),
            ProofMark::Unknown,
        )
    })
}

pub(crate) fn lams(binders: &[(Name, Icit)], body: Term) -> Term {
    binders.iter().rev().fold(body, |body, (x, icit)| {
        Term::Lam(x.clone(), *icit, Rc::new(body), ProofMark::Unknown)
    })
}

fn explicit(args: impl IntoIterator<Item = Term>) -> Vec<(Term, Icit)> {
    args.into_iter().map(|a| (a, Icit::Explicit)).collect()
}

/// The variable at `level` in a context of `depth` variables.
fn var(depth: usize, level: usize) -> Term {
    Term::Var(depth - 1 - level)
}

/// Rebuilds `t`, a term `depth` binders deep, with `f(index, binders)`
/// for each variable, where `binders` is how many binders inside `t` it's
/// under. A `case` must stay on a variable.
pub(crate) fn map_vars(
    g: &Ev,
    t: &Term,
    depth: usize,
    f: &dyn Fn(usize, usize) -> Result<Term>,
) -> Result<Term> {
    g.machine.budget.nesting(PASS)?;
    let go = |t: &Rc<Term>, d: usize| -> Result<Rc<Term>> { Ok(Rc::new(map_vars(g, t, d, f)?)) };
    let scrutinee = |ix: usize| -> Result<usize> {
        match f(ix, depth)? {
            Term::Var(new) => Ok(new),
            _ => Err(internal_error(
                "a `case` on a variable that isn't one any more",
            )),
        }
    };
    Ok(match t {
        Term::Var(ix) => f(*ix, depth)?,
        Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Sort(_)
        | Term::Refl
        | Term::Meta(_) => t.clone(),
        Term::Data(d, args) => Term::Data(
            *d,
            args.iter().map(|a| go(a, depth)).collect::<Result<_>>()?,
        ),
        Term::Ctor(d, c, args) => Term::Ctor(
            *d,
            *c,
            args.iter().map(|a| go(a, depth)).collect::<Result<_>>()?,
        ),
        Term::Pi(x, i, a, b, _) => Term::Pi(
            x.clone(),
            *i,
            go(a, depth)?,
            go(b, depth + 1)?,
            ProofMark::Unknown,
        ),
        Term::Lam(x, i, b, _) => Term::Lam(x.clone(), *i, go(b, depth + 1)?, ProofMark::Unknown),
        Term::App(a, b, i) => Term::App(go(a, depth)?, go(b, depth)?, *i),
        Term::Ann(a, b) => Term::Ann(go(a, depth)?, go(b, depth)?),
        Term::Let(x, a, v, b, e, _) => Term::Let(
            x.clone(),
            go(a, depth)?,
            go(v, depth)?,
            go(b, depth + 1)?,
            *e,
            ProofMark::Unknown,
        ),
        Term::Case(ix, d, branches) => Term::Case(
            scrutinee(*ix)?,
            *d,
            branches
                .iter()
                .map(|b| {
                    Ok(Branch {
                        names: b.names.clone(),
                        body: b
                            .body
                            .as_ref()
                            .map(|body| go(body, depth + b.names.len()))
                            .transpose()?,
                    })
                })
                .collect::<Result<_>>()?,
        ),
        Term::NumCase(ix, arms, default) => Term::NumCase(
            scrutinee(*ix)?,
            arms.iter()
                .map(|a| {
                    Ok(NumArm {
                        value: a.value.clone(),
                        body: go(&a.body, depth)?,
                    })
                })
                .collect::<Result<_>>()?,
            go(default, depth)?,
        ),
        Term::Eq(ty, a, b) => Term::Eq(
            ty.as_ref().map(|t| go(t, depth)).transpose()?,
            go(a, depth)?,
            go(b, depth)?,
        ),
        Term::J(m, b, p, _) => Term::J(
            go(m, depth)?,
            go(b, depth)?,
            go(p, depth)?,
            ProofMark::Unknown,
        ),
        Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t, depth)?),
        Term::Quot(form, args, e, _) => Term::Quot(
            *form,
            args.iter().map(|a| go(a, depth)).collect::<Result<_>>()?,
            *e,
            ProofMark::Unknown,
        ),
        Term::Loc(span, t) => Term::Loc(*span, go(t, depth)?),
    })
}

/// `t`, a term in a context of `src` variables, moved to a context of `tgt`
/// variables where the variable at level `l` is at level `map(l)`.
fn reindex(g: &Ev, t: &Term, src: usize, tgt: usize, map: &dyn Fn(usize) -> usize) -> Result<Term> {
    map_vars(g, t, 0, &|ix, d| {
        Ok(if ix < d {
            Term::Var(ix)
        } else {
            let level = src - 1 - (ix - d);
            Term::Var(tgt - 1 - map(level) + d)
        })
    })
}

/// `t` with the variable at level `from` replaced by the one at `to`, in a
/// context of `depth` variables.
fn rename(g: &Ev, t: &Term, depth: usize, from: usize, to: usize) -> Result<Term> {
    reindex(g, t, depth, depth, &|l| if l == from { to } else { l })
}

/// `body`, under one binder, with `value` (outside it) for that binder.
fn instantiate(g: &Ev, body: &Term, value: &Term) -> Result<Term> {
    map_vars(g, body, 0, &|ix, d| {
        Ok(if ix < d {
            Term::Var(ix)
        } else if ix == d {
            value.shift(g, d, 0)?
        } else {
            Term::Var(ix - 1)
        })
    })
}

/// `t` with every `let` replaced by its value (they're transparent, so this
/// changes no meaning): the proofs rewrite under them.
fn zeta(g: &Ev, t: &Term) -> Result<Term> {
    g.machine.budget.nesting(PASS)?;
    let go = |t: &Rc<Term>| -> Result<Rc<Term>> { Ok(Rc::new(zeta(g, t)?)) };
    Ok(match t {
        Term::Let(_, _, v, b, _, _) => {
            let v = zeta(g, v)?;
            let b = zeta(g, b)?;
            instantiate(g, &b, &v)?
        }
        Term::Var(_)
        | Term::Def(_)
        | Term::Nat(_)
        | Term::Chars(_)
        | Term::Sort(_)
        | Term::Refl
        | Term::Meta(_) => t.clone(),
        Term::Data(d, args) => Term::Data(*d, args.iter().map(go).collect::<Result<_>>()?),
        Term::Ctor(d, c, args) => Term::Ctor(*d, *c, args.iter().map(go).collect::<Result<_>>()?),
        Term::Pi(x, i, a, b, _) => Term::Pi(x.clone(), *i, go(a)?, go(b)?, ProofMark::Unknown),
        Term::Lam(x, i, b, _) => Term::Lam(x.clone(), *i, go(b)?, ProofMark::Unknown),
        Term::App(a, b, i) => Term::App(go(a)?, go(b)?, *i),
        Term::Ann(a, b) => Term::Ann(go(a)?, go(b)?),
        Term::Eq(ty, a, b) => Term::Eq(ty.as_ref().map(go).transpose()?, go(a)?, go(b)?),
        Term::J(m, b, p, _) => Term::J(go(m)?, go(b)?, go(p)?, ProofMark::Unknown),
        Term::Proj(d, i, t) => Term::Proj(*d, *i, go(t)?),
        Term::Quot(form, args, e, _) => Term::Quot(
            *form,
            args.iter().map(go).collect::<Result<_>>()?,
            *e,
            ProofMark::Unknown,
        ),
        Term::Loc(span, inner) => Term::Loc(*span, go(inner)?),
        Term::Case(..) | Term::NumCase(..) => t.clone(),
    })
}

fn internal_error(message: &str) -> Diagnostic {
    Diagnostic::error("E-DECREASING", format!("internal error: {message}"))
}

/// The definitions `decreasing` refers to, from the core.
struct Prelude {
    nat: DataId,
    succ: usize,
    less_than: DefId,
    le_trans: DefId,
    le_refl: DefId,
    absurd: DefId,
    exfalso: DefId,
    false_not_true: DefId,
    elim: DefId,
    elim_cong: DefId,
    if_then_else: DefId,
    elim_eq: DefId,
    elim_proof: DefId,
    dec_less: DefId,
    lex_less: DataId,
    lex_keeps_first: DefId,
    lex_second_less: DefId,
    lex_less3: DataId,
    lex3_keeps_first: DefId,
    lex3_rest: DefId,
    lex_less4: DataId,
    lex4_keeps_first: DefId,
    lex4_rest: DefId,
}

impl Prelude {
    /// The relation for a lexicographic measure of `k` parts.
    fn lex_data(&self, k: usize) -> DataId {
        match k {
            3 => self.lex_less3,
            4 => self.lex_less4,
            _ => self.lex_less,
        }
    }

    /// From a proof of the `k`-part relation and the first part not
    /// getting smaller: the first part is still below its fuel.
    fn lex_keeps_first(&self, k: usize) -> DefId {
        match k {
            3 => self.lex3_keeps_first,
            4 => self.lex4_keeps_first,
            _ => self.lex_keeps_first,
        }
    }

    /// From a proof of the `k`-part relation (`k` at least 3) and the first
    /// part not getting smaller: the relation for the other `k - 1`.
    fn lex_rest(&self, k: usize) -> DefId {
        if k == 4 {
            self.lex4_rest
        } else {
            self.lex3_rest
        }
    }

    fn new(g: &Ev) -> Result<Prelude> {
        let r = &g.env.registry();
        let missing = || {
            Diagnostic::error(
                "E-DECREASING",
                "`decreasing` needs the prelude, which isn't loaded",
            )
        };
        let def = |b: Builtin| r.def(b).ok_or_else(missing);
        let (nat_succ, succ) = r.ctor(Builtin::Succ).ok_or_else(missing)?;
        Ok(Prelude {
            nat: nat_succ,
            succ,
            less_than: def(Builtin::LessThan)?,
            le_trans: def(Builtin::LeTrans)?,
            le_refl: def(Builtin::LeRefl)?,
            absurd: def(Builtin::VoidAbsurd)?,
            exfalso: def(Builtin::VoidImpossible)?,
            false_not_true: def(Builtin::FalseNotTrue)?,
            elim: def(Builtin::ElimDec)?,
            elim_cong: def(Builtin::ElimDecCong)?,
            if_then_else: def(Builtin::IfThenElse)?,
            elim_eq: def(Builtin::ElimDecEq)?,
            elim_proof: def(Builtin::ElimDecProof)?,
            dec_less: def(Builtin::DecLessThanNat)?,
            lex_less: r.data(Builtin::LexLess).ok_or_else(missing)?,
            lex_keeps_first: def(Builtin::LexKeepsFirst)?,
            lex_second_less: def(Builtin::LexSecondLess)?,
            lex_less3: r.data(Builtin::LexLess3).ok_or_else(missing)?,
            lex3_keeps_first: def(Builtin::Lex3KeepsFirst)?,
            lex3_rest: def(Builtin::Lex3Rest)?,
            lex_less4: r.data(Builtin::LexLess4).ok_or_else(missing)?,
            lex4_keeps_first: def(Builtin::Lex4KeepsFirst)?,
            lex4_rest: def(Builtin::Lex4Rest)?,
        })
    }

    fn succ(&self, n: Term) -> Term {
        Term::ctor(self.nat, self.succ, vec![n])
    }

    fn less(&self, a: Term, b: Term) -> Term {
        apps(Term::Def(self.less_than), explicit([a, b]))
    }
}

/// Everything about the definition being generated that doesn't change.
struct Plan {
    f: DefId,
    name: String,
    /// `f`'s parameters, all of them.
    tel: Vec<Binder>,
    /// Its result type, after them.
    result: Term,
    /// How many of `tel` are the header's: the measure's context.
    header: usize,
    /// The measure, in the context of `tel[..header]`; the first part of a
    /// lexicographic one.
    measure: Term,
    /// A lexicographic measure's other parts, `decreasing (m1, m2, …)`
    /// (stage 3d); empty for a single measure.
    more: Vec<Term>,
    theorem: bool,
    span: Span,
    p: Prelude,
}

impl Plan {
    fn n(&self) -> usize {
        self.tel.len()
    }

    /// The measure of parameters at levels `level(0) … level(header - 1)`,
    /// in a context of `depth` variables.
    fn measure_at(&self, g: &Ev, depth: usize, level: &dyn Fn(usize) -> usize) -> Result<Term> {
        reindex(g, &self.measure, self.header, depth, level)
    }

    /// How many parts the measure has: 1, or a lexicographic one's.
    fn parts(&self) -> usize {
        1 + self.more.len()
    }

    /// Part `i` of the measure, as [`Plan::measure_at`].
    fn part_at(
        &self,
        g: &Ev,
        i: usize,
        depth: usize,
        level: &dyn Fn(usize) -> usize,
    ) -> Result<Term> {
        if i == 0 {
            return self.measure_at(g, depth, level);
        }
        let part = self
            .more
            .get(i - 1)
            .ok_or_else(|| internal_error("a measure's part past its last"))?;
        reindex(g, part, self.header, depth, level)
    }

    /// Parts `from…` of the measure, as [`Plan::measure_at`].
    fn parts_at(
        &self,
        g: &Ev,
        from: usize,
        depth: usize,
        level: &dyn Fn(usize) -> usize,
    ) -> Result<Vec<Term>> {
        (from..self.parts())
            .map(|i| self.part_at(g, i, depth, level))
            .collect()
    }

    /// What a recursive call on the parameters at `ys` shows about those at
    /// `xs`: `m y < m x`, or for a lexicographic measure `Nat.LexLess (m1 y)
    /// (m2 y) (m1 x) (m2 x)` (`Nat.LexLess3` for three parts, and so on).
    fn obligation(
        &self,
        g: &Ev,
        depth: usize,
        ys: &dyn Fn(usize) -> usize,
        xs: &dyn Fn(usize) -> usize,
    ) -> Result<Term> {
        if self.more.is_empty() {
            return Ok(self.p.less(
                self.measure_at(g, depth, ys)?,
                self.measure_at(g, depth, xs)?,
            ));
        }
        let mut params = self.parts_at(g, 0, depth, ys)?;
        params.extend(self.parts_at(g, 0, depth, xs)?);
        Ok(Term::data(self.p.lex_data(self.parts()), params))
    }

    /// Parameter `i`'s type, with parameter `l` at level `level(l)`, in a
    /// context of `depth` variables.
    fn param_ty(
        &self,
        g: &Ev,
        i: usize,
        depth: usize,
        level: &dyn Fn(usize) -> usize,
    ) -> Result<Term> {
        reindex(g, &self.tel[i].ty, i, depth, level)
    }

    fn result_at(&self, g: &Ev, depth: usize, level: &dyn Fn(usize) -> usize) -> Result<Term> {
        reindex(g, &self.result, self.n(), depth, level)
    }

    /// The parameters as arguments: parameter `i` at level `level(i)`.
    fn args(
        &self,
        depth: usize,
        level: &dyn Fn(usize) -> usize,
        range: std::ops::Range<usize>,
    ) -> Vec<(Term, Icit)> {
        range
            .map(|i| (var(depth, level(i)), self.tel[i].icit))
            .collect()
    }

    /// The parameters again, as binders, starting at level `base`.
    fn binders(&self, g: &Ev, base: usize) -> Result<Vec<Binder>> {
        (0..self.n())
            .map(|i| {
                Ok(Binder {
                    name: self.tel[i].name.clone(),
                    icit: self.tel[i].icit,
                    ty: self.param_ty(g, i, base + i, &|l| base + l)?,
                })
            })
            .collect()
    }

    fn lam_names(&self) -> Vec<(Name, Icit)> {
        self.tel.iter().map(|b| (b.name.clone(), b.icit)).collect()
    }

    /// The type of `%rec` in a context of `depth` variables where the
    /// header's parameter `l` is at level `level(l)`.
    fn rec_ty(&self, g: &Ev, depth: usize, level: &dyn Fn(usize) -> usize) -> Result<Term> {
        let n = self.n();
        let ys = self.binders(g, depth)?;
        let inner = depth + n;
        let proof = Binder {
            name: PROOF.into(),
            icit: Icit::Auto,
            ty: self.obligation(g, inner, &|l| depth + l, level)?,
        };
        let result = self.result_at(g, inner + 1, &|l| depth + l)?;
        Ok(pis(&ys, pis(&[proof], result)))
    }

    /// `y… p => go fuel y… (Nat.leTrans (Succ (m y)) (m x) fuel p hyp)`: what
    /// `%rec` is in `f.%go`, given `fuel` and `hyp: m x <= fuel` (terms in a
    /// context of `depth` variables, where `x`'s are at `level`).
    fn rec_lam(
        &self,
        g: &Ev,
        go: DefId,
        depth: usize,
        fuel: &Term,
        hyp: &Term,
        level: &dyn Fn(usize) -> usize,
    ) -> Result<Term> {
        let n = self.n();
        let inner = depth + n + 1;
        let fuel = fuel.shift(g, n + 1, 0)?;
        let hyp = hyp.shift(g, n + 1, 0)?;
        let glue = self.glue(g, inner, depth, Term::Var(0), &fuel, hyp, level)?;
        let call = apps(
            Term::Def(go),
            [(fuel, Icit::Explicit)]
                .into_iter()
                .chain(self.args(inner, &|l| depth + l, 0..n))
                .chain([(glue, Icit::Explicit)]),
        );
        let mut names = self.lam_names();
        names.push((PROOF.into(), Icit::Auto));
        Ok(lams(&names, call))
    }

    /// `Nat.leTrans (Succ (m y)) (m x) fuel p hyp: m y < fuel`, in a context
    /// of `depth` variables, the `y`s from level `ys`, the `x`s at `level`.
    #[allow(clippy::too_many_arguments)]
    fn glue(
        &self,
        g: &Ev,
        depth: usize,
        ys: usize,
        p: Term,
        fuel: &Term,
        hyp: Term,
        level: &dyn Fn(usize) -> usize,
    ) -> Result<Term> {
        Ok(apps(
            Term::Def(self.p.le_trans),
            explicit([
                self.p.succ(self.measure_at(g, depth, &|l| ys + l)?),
                self.measure_at(g, depth, level)?,
                fuel.clone(),
                p,
                hyp,
            ]),
        ))
    }

    /// From a proof of `False = True`, anything of type `goal`.
    fn absurd(&self, goal: Term, proof: Term) -> Term {
        let via = if self.theorem {
            self.p.exfalso
        } else {
            self.p.absurd
        };
        apps(
            Term::Def(via),
            [
                (goal, Icit::Implicit),
                (
                    Term::app(Term::Def(self.p.false_not_true), proof),
                    Icit::Explicit,
                ),
            ],
        )
    }
}

/// How a definition elaborated with `%rec` in it is told apart: the levels of
/// `r1`, `r2` and `e` in the context of a `respects` lemma's leaf.
#[derive(Clone, Copy)]
struct Leaf {
    depth: usize,
    r1: usize,
    r2: usize,
    e: usize,
    /// How many arguments a recursive call takes (with its proof).
    arity: usize,
}

impl Leaf {
    fn under(self, n: usize) -> Leaf {
        Leaf {
            depth: self.depth + n,
            ..self
        }
    }

    fn mentions(&self, t: &Term) -> bool {
        t.mentions(self.depth - 1 - self.r1)
    }
}

/// A part of a leaf, with the recursive calls in it marked (`Site`): what
/// the proof rewrites, one at a time.
#[derive(Clone)]
enum Tpl {
    Plain(Term),
    Site(usize),
    /// A recursive call with recursive calls in its arguments, as one site
    /// after theirs: `r1` or `r2` applied to the arguments as they are.
    Call {
        site: usize,
        args: Vec<(Tpl, Icit)>,
    },
    /// A call of a helper lifted from the body that passes `%rec` on, as
    /// argument `rec`.
    Helper {
        site: usize,
        head: DefId,
        args: Vec<(Tpl, Icit)>,
        rec: usize,
    },
    /// A call rewritten by a congruence lemma, as one site, after its
    /// ordinary arguments' own sites.
    Cong {
        site: usize,
        head: Term,
        args: Vec<CongArg>,
    },
    App(Box<Tpl>, Box<Tpl>, Icit),
    Ctor(DataId, usize, Vec<Tpl>),
    Ann(Box<Tpl>, Term),
    /// An equation with a recursive call in a side: the proposition of an
    /// `if` on a `Bool` that calls the definition, `c = True`.
    Eq(Option<Term>, Box<Tpl>, Box<Tpl>),
    Loc(Span, Box<Tpl>),
}

/// A recursive call to rewrite: the call as it is in the leaf (for a
/// helper's, unused), and a proof that it gives the same with `r2`.
struct Site {
    pre: Term,
    proof: Term,
    /// For a site that isn't a plain call (a congruence, a call with calls
    /// in its arguments, a helper's call): the term it was made for and its
    /// template, so the same term written again (an `if`'s proposition and
    /// its `Decidable` instance) is rewritten with it at once, keeping the
    /// terms between well typed.
    made_for: Option<(Term, Tpl)>,
}

#[derive(Clone, Copy, PartialEq)]
enum Choice {
    Pre,
    Post,
    Hole,
}

/// The state of generating the `respects` lemmas.
struct Gen {
    /// The definition's name, for messages.
    name: String,
    /// The helpers lifted from `f.%step`, which may pass `%rec` on.
    helpers: Vec<DefId>,
    /// Each helper's lemma, once declared, by the helper and the parameter
    /// `%rec` is passed as: a local definition taking functions may be
    /// passed the definition itself at different parameters in different
    /// calls (`both f other`, `both other f`), each needing its own lemma.
    respects: HashMap<(DefId, usize), DefId>,
    /// The congruence lemmas looked up, by the function they're for.
    congs: HashMap<DefId, Lookup>,
    /// The definitions generated, in order, for the module's records.
    made: Vec<DefId>,
    /// The lemmas declared but not yet defined, each with the lowest
    /// [`Gen::building`] index its proof refers to, directly or through
    /// another such lemma (Tarjan's low link). A recursive local definition
    /// whose `match` is lifted calls that helper, which calls it back, so
    /// their lemmas refer to each other and are defined as one group, whose
    /// recursion the kernel checks as it checks the helpers'.
    open: HashMap<DefId, usize>,
    /// The lemmas whose proofs are being built, outermost first.
    building: Vec<DefId>,
    /// The lowest `building` index the proof being built refers to.
    low: usize,
    /// Finished proofs waiting for a lemma below them in `building`, which
    /// they refer to, to be defined with it.
    waiting: Vec<(DefId, Term)>,
}

/// A `decreasing` measure, as an error frame (D2091): a measure that isn't a
/// `Nat` is told what a measure is, also when a check inside it waits and
/// fails when the measure is finished.
struct MeasureFrame;

impl crate::queue::ErrorFrame for MeasureFrame {
    fn map(&self, _cx: &mut Ctx, d: Diagnostic) -> Diagnostic {
        if d.code == "E-TYPE-MISMATCH" {
            d.with_generic_note(
                "the measure after `decreasing` is a `Nat` that gets smaller at every recursive \
                 call",
            )
        } else {
            d
        }
    }
}

impl Elaborator {
    /// A group with a member that has `decreasing`: refused unless it is
    /// that definition on its own (a group of one), which gets its
    /// signature, then everything [the module's documentation](self) lists.
    /// The member with `decreasing` needn't be the first: a theorem that
    /// names `g.unfold` where `g` names it back is a group of two (SW-1077).
    pub(crate) fn decreasing_group(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
    ) -> Vec<(usize, Diagnostic)> {
        let Some(&(item, signature, equations)) = members.iter().find(|(_, s, _)| {
            matches!(
                s,
                Decl::Signature {
                    decreasing: Some(_),
                    ..
                }
            )
        }) else {
            unreachable!("only called for a group with a `decreasing` signature")
        };
        let Decl::Signature {
            name,
            decreasing: Some(measure),
            theorem,
            span,
            ..
        } = signature
        else {
            unreachable!("found as a signature with `decreasing`")
        };
        let mut out = Vec::new();
        self.unit.module.item = Some(item);
        // Its user-written body becomes the transparent `f.%step`, which
        // can't unfold opaque definitions (docs/proposals/opaque-definitions.md
        // §6.4).
        if let Decl::Signature { unfolding, .. } = signature
            && let (Some(first), Some(last)) = (unfolding.first(), unfolding.last())
        {
            out.push((
                item,
                Diagnostic::error(
                    "E-DECREASING",
                    "`decreasing` and `unfolding` can't be used together yet",
                )
                .with_label(first.span.to(last.span), "this `unfolding`")
                .with_note(format!(
                    "rewrite with `{}.unfold` instead, or prove what needs the body in a \
                     theorem with `unfolding`",
                    first.text
                )),
            ));
            return out;
        }
        if members.len() > 1 {
            let names: Vec<String> = members
                .iter()
                .filter_map(|(_, s, _)| match s {
                    Decl::Signature { name, .. } => Some(format!("`{}`", name.text)),
                    _ => None,
                })
                .collect();
            let mut d = Diagnostic::error(
                "E-DECREASING",
                "`decreasing` isn't supported for definitions that call each other yet",
            )
            .with_label(measure.span(), "this measure")
            .with_note(format!(
                "{} call each other; give them a fuel argument for now",
                names.join(", ")
            ));
            // They may not: a dot call whose receiver has no written type
            // is linked to every method of that name.
            let indices: Vec<usize> = members.iter().map(|(i, _, _)| *i).collect();
            if let Some(note) = self.speculative_note(&indices) {
                d = d.with_note(note);
            }
            out.push((item, d));
            return out;
        }
        let result = self.signature(signature);
        out.extend(self.unit.warnings.drain(..).map(|w| (item, w)));
        out.extend(
            self.attempt
                .lambda_warnings
                .take()
                .into_iter()
                .map(|w| (item, w)),
        );
        let f = match result {
            Ok(id) => id,
            Err(d) => {
                out.push((item, d));
                return out;
            }
        };
        if let Ok(key) = self.declaration_key(name) {
            self.scope.insert(&key, Global::Def(f), name.span, false);
        }
        // Where what is made for the body begins, its defaults' helpers
        // first: made again if `f` is given another type.
        let start = self.kernel.mark();
        if let Err(d) = self.param_defaults(signature, f, false) {
            out.push((item, d));
            return out;
        }
        let define = |e: &mut Self| {
            e.unit.module.phase = crate::module::Phase::Body;
            e.decl.local_helpers.clear();
            e.decl.preadmitted.borrow_mut().clear();
            e.attempt.branch_errors.take();
            let result = e.decreasing_definition(f, name, measure, *theorem, *span, equations);
            *e.decl.decreasing.borrow_mut() = None;
            result
        };
        self.attempt.take_rigid_divergence();
        let mut result = define(self);
        // A body that needs its row variable total is checked again with it,
        // as in any other definition (`declaration_group`, D1215), and the
        // defaults' helpers are made again at that type.
        if self.attempt.take_rigid_divergence()
            && let Err(first) = &result
            && !crate::undo::fatal(first)
            && self.kernel.def(f).state() == State::Pending
        {
            let at = first.labels.first().map(|l| l.span);
            match self.retype_total(signature, f, start) {
                Ok(true) => {
                    let fired = retries::fire(retries::Site::RetypeTotal, None, first);
                    self.attempt.branch_errors.take();
                    self.attempt.lambda_warnings.take();
                    self.unit.warnings.clear();
                    result = self
                        .param_defaults(signature, f, true)
                        .and_then(|()| define(self));
                    fired.outcome(&result);
                    if result.is_ok()
                        && let Some(at) = at
                    {
                        self.tables.total_rows.insert(&self.session.owners, f, at);
                    }
                }
                Ok(false) => {}
                Err(d) => result = Err(d),
            }
        }
        out.extend(
            self.attempt
                .lambda_warnings
                .take()
                .into_iter()
                .map(|w| (item, w)),
        );
        out.extend(self.unit.warnings.drain(..).map(|w| (item, w)));
        match result {
            Ok(()) => {
                let local_helpers = self.decl.local_helpers.clone();
                if let Err(d) = self.bind_local_helpers() {
                    out.push((item, d));
                }
                if let Err(d) = self.local_equations(&local_helpers, true) {
                    out.push((item, d));
                }
                if let Err(d) = self.after_definition(signature, f) {
                    out.push((item, d));
                }
                out.extend(self.unit.warnings.drain(..).map(|w| (item, w)));
                if !self.defers_equations()
                    && let Err(d) = self.decreasing_equations(f, signature, equations, None)
                {
                    out.push((item, d));
                }
            }
            Err(d) => {
                // `f` itself is admitted partway through generating, so a
                // later refusal must fail it, or its tests would run.
                kernel::fail_admitted(&mut self.kernel, f);
                self.report_failed_body(item, d, &mut out);
            }
        }
        out
    }

    fn decreasing_definition(
        &mut self,
        f: DefId,
        def_name: &ast::Name,
        measure: &Expr,
        theorem: bool,
        span: Span,
        equations: &[Decl],
    ) -> Result<()> {
        let key = self.declaration_key(def_name)?;
        let display = scope::display(&key).to_string();
        let (tel, result) = split_pis(&self.kernel.def(f).ty().clone(), None);
        // The header's parameters: those up to the last one the equations
        // name before their own patterns.
        let named = match equations.first() {
            Some(Decl::Equation { arm, patterns, .. }) => arm.unwrap_or(patterns.len()),
            _ => 0,
        };
        let mut header = 0;
        let mut explicit_seen = 0;
        while explicit_seen < named && header < tel.len() {
            if tel[header].icit == Icit::Explicit {
                explicit_seen += 1;
            }
            header += 1;
        }
        if named == 0 || explicit_seen < named {
            return Err(Diagnostic::error(
                "E-DECREASING",
                format!(
                    "`{}`'s measure needs the parameters it uses named in its header",
                    def_name.text
                ),
            )
            .with_label(measure.span(), "this measure")
            .with_note(format!(
                "write them before the colon: `def {} (n: Nat): … decreasing n`",
                def_name.text
            )));
        }
        // A tuple is a lexicographic measure (stage 3d), `(a, b, c)` written
        // as `(a, (b, c))`.
        let mut parts = Vec::new();
        let mut rest = measure;
        while let Expr::Tuple(a, b, _) = rest {
            parts.push(&**a);
            rest = b;
        }
        parts.push(rest);
        for part in &parts {
            if let Expr::Tuple(_, _, span) = part {
                return Err(Diagnostic::error(
                    "E-DECREASING",
                    "a part of a lexicographic measure is a `Nat`, not a tuple",
                )
                .with_label(*span, "a tuple inside the tuple")
                .with_note("write `decreasing (m1, m2, m3)`, each a `Nat`"));
            }
        }
        if parts.len() > MAX_PARTS {
            return Err(Diagnostic::error(
                "E-DECREASING",
                format!(
                    "a lexicographic measure has at most {MAX_PARTS} parts; this one has {}",
                    parts.len()
                ),
            )
            .with_label(measure.span(), "this measure"));
        }
        let measure_term = self.measure_term(&key, &tel[..header], parts[0])?;
        let more = parts[1..]
            .iter()
            .map(|part| self.measure_term(&key, &tel[..header], part))
            .collect::<Result<Vec<_>>>()?;
        let p = Prelude::new(&self.ev())?;
        let plan = Plan {
            f,
            name: display.clone(),
            tel,
            result,
            header,
            measure: measure_term,
            more,
            theorem,
            span,
            p,
        };
        // 1. The step.
        let (step, first_helper) = self.decreasing_step(&plan, &key, def_name, equations)?;
        let g = &self.ev();
        let n = plan.n();
        if g.def(step).arity() != n + 1 {
            return Err(Diagnostic::error(
                "E-DECREASING",
                format!(
                    "`decreasing` needs `{}`'s body to take all its arguments",
                    def_name.text
                ),
            )
            .with_label(def_name.span, "its body returns a function")
            .with_note(
                "match every argument after the colon in its arms, or name them in the header",
            ));
        }
        let helpers: Vec<DefId> = (first_helper..self.kernel.env.def_count())
            .map(DefId)
            .collect();
        let mut made = vec![step];
        // 2. The fuelled function.
        let go = self.generated(&plan, |e| e.decreasing_go(&plan, step))?;
        made.push(go);
        // 3. The function itself.
        self.decreasing_wrapper(&plan, go)?;
        if !theorem {
            let mut st = Gen {
                name: def_name.text.clone(),
                helpers,
                respects: HashMap::default(),
                congs: HashMap::default(),
                made: Vec::new(),
                open: HashMap::default(),
                building: Vec::new(),
                low: usize::MAX,
                waiting: Vec::new(),
            };
            let respects = self.generated(&plan, |e| e.respects(&mut st, step, plan.header))?;
            made.extend(st.made.iter().copied());
            let irrel = self.generated(&plan, |e| e.decreasing_irrel(&plan, step, go, respects))?;
            made.push(irrel);
            let mut twins = Vec::new();
            let view = self.plain_view_or_not(&plan, step, &st.helpers, &mut twins)?;
            made.extend(twins);
            if let Some(v) = &view {
                made.extend([v.view, v.same]);
            }
            let unfold = self.generated(&plan, |e| {
                e.decreasing_unfold(&plan, step, go, irrel, respects, view.as_ref())
            })?;
            made.push(unfold);
            // What the runtimes run: the recursion as written.
            let g = &self.ev();
            let r_f = plan_rec_f(&plan, g, n)?;
            let run = lams(
                &plan.lam_names(),
                apps(
                    Term::Def(step),
                    plan.args(n, &|l| l, 0..plan.header)
                        .into_iter()
                        .chain([(r_f, Icit::Explicit)])
                        .chain(plan.args(n, &|l| l, plan.header..n)),
                ),
            );
            self.generated(&plan, |e| {
                kernel::set_run_body(&mut e.kernel, f, &run)?;
                Ok(f)
            })?;
            // Named from outside as `f.unfold`, as a local definition is
            // (`dot::helper`).
            let unfold_key = format!("{key}.unfold");
            self.scope
                .insert(&unfold_key, Global::Def(unfold), def_name.span, false);
            self.tables.helper_keys.add(unfold_key);
        }
        if let Some(item) = self.unit.module.item {
            for id in made {
                self.unit.module.note_def(id, item);
            }
        }
        let used = self
            .decl
            .decreasing
            .borrow()
            .as_ref()
            .is_some_and(|a| a.used.get());
        if !used {
            self.unit.warnings.push(
                Diagnostic::warning(
                    "L-DECREASING-UNUSED",
                    format!(
                        "`{}` never calls itself, so it doesn't need `decreasing`",
                        def_name.text
                    ),
                )
                .with_label(measure.span(), "this measure isn't needed"),
            );
        }
        Ok(())
    }

    /// `f` itself: `go (Succ (m x)) x (Nat.leRefl (m x))`, with a fuel for
    /// each part of a lexicographic measure.
    fn decreasing_wrapper(&mut self, plan: &Plan, go: DefId) -> Result<()> {
        let g = &self.ev();
        let n = plan.n();
        let measures = plan.parts_at(g, 0, n, &|l| l)?;
        let starts = measures
            .iter()
            .map(|m| (plan.p.succ(m.clone()), Icit::Explicit));
        let refls = measures.iter().map(|m| {
            (
                Term::app(Term::Def(plan.p.le_refl), m.clone()),
                Icit::Explicit,
            )
        });
        let body = lams(
            &plan.lam_names(),
            apps(
                Term::Def(go),
                starts.chain(plan.args(n, &|l| l, 0..n)).chain(refls),
            ),
        );
        if !plan.theorem {
            kernel::mark_folded(&mut self.kernel, plan.f);
        }
        self.generated_admit(plan, &[(plan.f, body)])
    }

    /// The measure of `decreasing` definition `f` (and a lexicographic
    /// one's other parts), in the context of all its parameters, read off
    /// its body `go (Succ m) … x… (Nat.leRefl m) …`.
    pub(crate) fn decreasing_measure(&self, f: DefId) -> Option<(Term, Vec<Term>)> {
        let g = &self.ev();
        let def = g.def(f);
        let n = def.arity();
        let body = def.body()?;
        let (head, args) = body.peel_lams(n).spine_icit();
        if !matches!(head.strip_loc(), Term::Def(go) if g.def(*go).name().ends_with(".%go")) {
            return None;
        }
        let p = Prelude::new(g).ok()?;
        let fuel = |t: &Term| match t.strip_loc() {
            Term::Ctor(d, c, a) if *d == p.nat && *c == p.succ && a.len() == 1 => {
                Some((*a[0]).clone())
            }
            _ => None,
        };
        let k = args.len().checked_sub(n).filter(|l| l % 2 == 0)? / 2;
        if k == 0 || k > MAX_PARTS {
            return None;
        }
        let mut parts = (0..k)
            .map(|i| fuel(args[i].0))
            .collect::<Option<Vec<_>>>()?;
        let first = parts.remove(0);
        Some((first, parts))
    }

    /// Declared theorem `id` (`name`, of type `(tel) → result`) proved by
    /// recursion on `measure` (lexicographic with `more`), in the context of all
    /// of `tel`, as a `decreasing` theorem is: `step`, a term in the
    /// context of `tel` then `%rec: (y: tel) → [decreasing: m y < m x] →
    /// result y`, becomes `name.%step`, then `name.%go` and `id`'s proof
    /// are made from it. For `f.induct` (`equations/induct.rs`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn decreasing_theorem(
        &mut self,
        id: DefId,
        name: &str,
        tel: Vec<Binder>,
        result: Term,
        measure: Term,
        more: Vec<Term>,
        span: Span,
        step: Term,
    ) -> Result<()> {
        let p = Prelude::new(&self.ev())?;
        let n = tel.len();
        let plan = Plan {
            f: id,
            name: name.to_string(),
            tel,
            result,
            header: n,
            measure,
            more,
            theorem: true,
            span,
            p,
        };
        let g = &self.ev();
        let mut binders = plan.binders(g, 0)?;
        binders.push(Binder {
            name: REC.into(),
            icit: Icit::Explicit,
            ty: plan.rec_ty(g, n, &|l| l)?,
        });
        let ty = pis(&binders, plan.result_at(g, n + 1, &|l| l)?);
        let step_name: Name = format!("{name}.%step").into();
        let step_id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &step_name,
            &ty,
            true,
            false,
            span,
        )?;
        let mut names = plan.lam_names();
        names.push((REC.into(), Icit::Explicit));
        kernel::define_group(
            &mut self.kernel,
            &self.tables,
            &[(step_id, lams(&names, step))],
        )?;
        let go = self.decreasing_go(&plan, step_id)?;
        let made = [step_id, go];
        self.decreasing_wrapper(&plan, go)?;
        if let Some(item) = self.unit.module.item {
            for id in made {
                self.unit.module.note_def(id, item);
            }
        }
        Ok(())
    }

    /// The measure, elaborated in the context of the header's parameters: a
    /// `Nat`.
    fn measure_term(&mut self, key: &str, header: &[Binder], measure: &Expr) -> Result<Term> {
        self.stated_further(|e| e.measure_term_once(key, header, measure))
    }

    fn measure_term_once(&mut self, key: &str, header: &[Binder], measure: &Expr) -> Result<Term> {
        self.clear_metas();
        *self.decl.owner.borrow_mut() = vec![key.to_string()];
        let nat = self
            .kernel
            .env
            .registry()
            .data(Builtin::Nat)
            .ok_or_else(|| internal_error("no `Nat`"))?;
        let term = (|| {
            let mut cx = Ctx::new(self, measure.span());
            for b in header {
                let ty = cx.eval(&b.ty)?;
                cx.bind(&b.name, ty);
            }
            let nat_ty = cx.eval(&Term::data(nat, Vec::new()))?;
            crate::queue::framed(&mut cx, |cx| check(cx, measure, &nat_ty), |_| MeasureFrame)
        })();
        self.decl.owner.borrow_mut().clear();
        let term = term?;
        if !self.attempt.drafts.borrow().is_empty() {
            self.attempt.drafts.borrow_mut().clear();
            return Err(Diagnostic::error(
                "E-DECREASING",
                "a measure can't contain a `match` or a local definition",
            )
            .with_label(measure.span(), "this measure")
            .with_note("define the measure as a function and call it here"));
        }
        let term = self.finish(&term, header.len())?;
        self.clear_metas();
        Ok(term)
    }

    /// `f.%step`: declared, its body elaborated with recursive calls going
    /// to `%rec`, and admitted. Also the first id after it, where the
    /// helpers lifted from it start.
    fn decreasing_step(
        &mut self,
        plan: &Plan,
        key: &str,
        def_name: &ast::Name,
        equations: &[Decl],
    ) -> Result<(DefId, usize)> {
        let g = &self.ev();
        let (n, s) = (plan.n(), plan.header);
        // Parameter `l` of `f` is at level `l` before `%rec` and `l + 1` after.
        let after = |l: usize| if l < s { l } else { l + 1 };
        let mut binders = Vec::new();
        for i in 0..n {
            if i == s {
                binders.push(Binder {
                    name: REC.into(),
                    icit: Icit::Explicit,
                    ty: plan.rec_ty(g, s, &|l| l)?,
                });
            }
            binders.push(Binder {
                name: plan.tel[i].name.clone(),
                icit: plan.tel[i].icit,
                ty: plan.param_ty(g, i, after(i), &after)?,
            });
        }
        if s == n {
            binders.push(Binder {
                name: REC.into(),
                icit: Icit::Explicit,
                ty: plan.rec_ty(g, s, &|l| l)?,
            });
        }
        let ty = pis(&binders, plan.result_at(g, n + 1, &after)?);
        let step_key = format!("{key}.%step");
        let step = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &scope::display(&step_key).into(),
            &ty,
            plan.theorem,
            false,
            plan.span,
        )
        .map_err(|d| self.generator_failed(plan, d))?;
        let first_helper = self.kernel.env.def_count();
        // The equations, with a pattern for `%rec` after the header's.
        let equations: Vec<Decl> = equations
            .iter()
            .map(|eq| match eq {
                Decl::Equation {
                    name,
                    patterns,
                    guard,
                    rhs,
                    arm,
                    span,
                } => {
                    let at = arm.unwrap_or(patterns.len());
                    let mut patterns = patterns.clone();
                    patterns.insert(
                        at,
                        Pattern::Var(ast::Name {
                            text: REC.to_string(),
                            span: name.span,
                        }),
                    );
                    Decl::Equation {
                        guard: guard.clone(),
                        name: name.clone(),
                        patterns,
                        rhs: rhs.clone(),
                        arm: arm.map(|a| a + 1),
                        span: *span,
                    }
                }
                other => other.clone(),
            })
            .collect();
        *self.decl.decreasing.borrow_mut() = Some(Active {
            target: plan.f,
            used: Cell::new(false),
            measure: plan.measure.clone(),
            more: plan.more.clone(),
            header: s,
        });
        let ty_value = self.kernel.def(step).ty_value().clone();
        let written = Rc::new(self.kernel.def(step).ty().clone());
        let (body, joined) = self.with_local_retries(&step_key, def_name, |e| {
            let mut cx = Ctx::new(e, def_name.span);
            let term = e.with_body_type(&ty_value, def_name.span, || {
                e.body_in(
                    &mut cx,
                    ty_value.clone(),
                    Some(written.clone()),
                    def_name,
                    &equations,
                )
            })?;
            let joined = e.lift_seeing(&step_key, true, crate::lift::Reach::Batch)?;
            Ok((e.finish(&term, 0)?, joined))
        })?;
        if !joined.is_empty() {
            return Err(internal_error(
                "a `match` in a definition with `decreasing` refers to it directly",
            ));
        }
        kernel::define_group(&mut self.kernel, &self.tables, &[(step, body)])
            .map_err(|d| self.explain_lifted(d))?;
        Ok((step, first_helper))
    }

    /// Runs one step of generating, turning a refusal into a message that
    /// says what failed.
    fn generated(
        &mut self,
        plan: &Plan,
        step: impl FnOnce(&mut Self) -> Result<DefId>,
    ) -> Result<DefId> {
        step(self).map_err(|d| self.generator_failed(plan, d))
    }

    fn generated_admit(&mut self, plan: &Plan, members: &[(DefId, Term)]) -> Result<()> {
        kernel::define_group(&mut self.kernel, &self.tables, members)
            .map_err(|d| self.generator_failed(plan, d))
    }

    /// [`Elaborator::plain_view`], or, if generating it fails, none: then
    /// `f.unfold` is stated over `f.%step`, as before plain `if`s were shown,
    /// with a warning. The definition and the rest are fine, so a gap in
    /// `plain.rs` costs the plain view, not the program (D3100).
    fn plain_view_or_not(
        &mut self,
        plan: &Plan,
        step: DefId,
        helpers: &[DefId],
        made: &mut Vec<DefId>,
    ) -> Result<Option<plain::PlainView>> {
        let mark = self.kernel.mark();
        let mut lifted = Vec::new();
        match self.plain_view(plan, step, helpers, made, &mut lifted) {
            Ok(view) => {
                lifted.into_iter().for_each(|l| self.tables.lifted.push(l));
                Ok(view)
            }
            Err(d) if crate::undo::fatal(&d) => Err(d),
            Err(d) => {
                // The twins made before the failure go with the rest.
                made.clear();
                self.rewind_globals(&mark);
                let reason = match d.labels.first() {
                    Some(l) => format!("{}: {} ({})", d.code, d.message, l.message),
                    None => format!("{}: {}", d.code, d.message),
                };
                self.unit.warnings.push(
                    Diagnostic::warning(
                        "W-DECREASING-UNFOLD",
                        format!(
                            "`{}.unfold` shows the step `decreasing` made, not the body as written",
                            plan.name
                        ),
                    )
                    .with_label(plan.span, "its plain form couldn't be generated")
                    .with_note(format!("the reason: {reason}"))
                    .with_note("this is a bug in the compiler, not in the program"),
                );
                Ok(None)
            }
        }
    }

    fn generator_failed(&self, plan: &Plan, d: Diagnostic) -> Diagnostic {
        if crate::undo::fatal(&d) || d.code == "E-DECREASING" {
            return d;
        }
        Diagnostic::error(
            "E-DECREASING",
            format!(
                "internal error: the definitions `decreasing` generates for `{}` were refused",
                plan.name
            ),
        )
        .with_label(plan.span, "while generating these")
        .with_note(match d.labels.first() {
            Some(l) => format!(
                "the kernel's reason: {}: {} ({})",
                d.code, d.message, l.message
            ),
            None => format!("the kernel's reason: {}: {}", d.code, d.message),
        })
        .with_note("this is a bug in the compiler, not in the program")
    }

    /// `f.%go`.
    fn decreasing_go(&mut self, plan: &Plan, step: DefId) -> Result<DefId> {
        if !plan.more.is_empty() {
            return self.lex_go(plan, step);
        }
        let g = &self.ev();
        let (n, s) = (plan.n(), plan.header);
        // k at level 0, x… at 1…n, h at n + 1.
        let x = |l: usize| 1 + l;
        let mut binders = vec![Binder {
            name: "k".into(),
            icit: Icit::Explicit,
            ty: Term::data(plan.p.nat, Vec::new()),
        }];
        binders.extend(plan.binders(g, 1)?);
        binders.push(Binder {
            name: "h".into(),
            icit: Icit::Explicit,
            ty: plan.p.less(plan.measure_at(g, n + 1, &x)?, var(n + 1, 0)),
        });
        let ty = pis(&binders, plan.result_at(g, n + 2, &x)?);
        let name: Name = format!("{}.%go", plan.name).into();
        let go = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            plan.theorem,
            false,
            plan.span,
        )?;
        let g = &self.ev();
        // `Zero`: `h: m x < 0` is `False = True`.
        let zero = plan.absurd(plan.result_at(g, n + 2, &x)?, var(n + 2, n + 1));
        // `Succ k'`, with `k'` at level n + 2.
        let depth = n + 3;
        let rec = plan.rec_lam(g, go, depth, &var(depth, n + 2), &var(depth, n + 1), &x)?;
        let succ = apps(
            Term::Def(step),
            plan.args(depth, &x, 0..s)
                .into_iter()
                .chain([(rec, Icit::Explicit)])
                .chain(plan.args(depth, &x, s..n)),
        );
        // The case is on `k`, at level 0 of n + 2.
        let tree = Term::Case(
            n + 1,
            plan.p.nat,
            vec![
                Branch {
                    names: Vec::new(),
                    body: Some(Rc::new(zero)),
                },
                Branch {
                    names: vec!["k".into()],
                    body: Some(Rc::new(succ)),
                },
            ]
            .into(),
        );
        let mut names = vec![("k".into(), Icit::Explicit)];
        names.extend(plan.lam_names());
        names.push(("h".into(), Icit::Explicit));
        kernel::define_group(&mut self.kernel, &self.tables, &[(go, lams(&names, tree))])?;
        Ok(go)
    }

    /// `f.%irrel`: `go k x h = go j x g`.
    fn decreasing_irrel(
        &mut self,
        plan: &Plan,
        step: DefId,
        go: DefId,
        respects: DefId,
    ) -> Result<DefId> {
        if !plan.more.is_empty() {
            return self.lex_irrel(plan, go, respects);
        }
        let g = &self.ev();
        let (n, s) = (plan.n(), plan.header);
        // k at 0, j at 1, x… at 2…n+1, h at n+2, g at n+3.
        let x = |l: usize| 2 + l;
        let (hl, gl) = (n + 2, n + 3);
        let nat = Term::data(plan.p.nat, Vec::new());
        let mut binders = vec![
            Binder {
                name: "k".into(),
                icit: Icit::Explicit,
                ty: nat.clone(),
            },
            Binder {
                name: "j".into(),
                icit: Icit::Explicit,
                ty: nat,
            },
        ];
        binders.extend(plan.binders(g, 2)?);
        binders.push(Binder {
            name: "h".into(),
            icit: Icit::Explicit,
            ty: plan.p.less(plan.measure_at(g, hl, &x)?, var(hl, 0)),
        });
        binders.push(Binder {
            name: "g".into(),
            icit: Icit::Explicit,
            ty: plan.p.less(plan.measure_at(g, gl, &x)?, var(gl, 1)),
        });
        let goal = |depth: usize| -> Term {
            let call = |fuel: usize, hyp: usize| {
                apps(
                    Term::Def(go),
                    [(var(depth, fuel), Icit::Explicit)]
                        .into_iter()
                        .chain(plan.args(depth, &x, 0..n))
                        .chain([(var(depth, hyp), Icit::Explicit)]),
                )
            };
            Term::Eq(None, Rc::new(call(0, hl)), Rc::new(call(1, gl)))
        };
        let ty = pis(&binders, goal(n + 4));
        let name: Name = format!("{}.%irrel", plan.name).into();
        let irrel = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            true,
            false,
            plan.span,
        )?;
        let g = &self.ev();
        // Case on k (level 0); in its `Succ` branch k' is at n + 4, then a
        // case on j (level 1), whose `Succ` branch has j' at n + 5.
        let depth = n + 6;
        let (k1, j1) = (n + 4, n + 5);
        let r_k = plan.rec_lam(g, go, depth, &var(depth, k1), &var(depth, hl), &x)?;
        let r_j = plan.rec_lam(g, go, depth, &var(depth, j1), &var(depth, gl), &x)?;
        // e: y… p => irrel k' j' y… (glue p h) (glue p g)
        let inner = depth + n + 1;
        let e = {
            let call = apps(
                Term::Def(irrel),
                explicit([var(inner, k1), var(inner, j1)])
                    .into_iter()
                    .chain(plan.args(inner, &|l| depth + l, 0..n))
                    .chain(explicit([
                        plan.glue(
                            g,
                            inner,
                            depth,
                            Term::Var(0),
                            &var(inner, k1),
                            var(inner, hl),
                            &x,
                        )?,
                        plan.glue(
                            g,
                            inner,
                            depth,
                            Term::Var(0),
                            &var(inner, j1),
                            var(inner, gl),
                            &x,
                        )?,
                    ])),
            );
            let mut names = plan.lam_names();
            names.push(("p".into(), Icit::Explicit));
            lams(&names, call)
        };
        let succ_succ = apps(
            Term::Def(respects),
            plan.args(depth, &x, 0..s)
                .into_iter()
                .chain(explicit([r_k, r_j, e]))
                .chain(plan.args(depth, &x, s..n)),
        );
        let _ = step;
        let zero_k = plan_exfalso(plan, goal(n + 4), var(n + 4, hl));
        let zero_j = plan_exfalso(plan, goal(n + 5), var(n + 5, gl));
        let inner_case = Term::Case(
            (n + 5) - 1 - 1,
            plan.p.nat,
            vec![
                Branch {
                    names: Vec::new(),
                    body: Some(Rc::new(zero_j)),
                },
                Branch {
                    names: vec!["j".into()],
                    body: Some(Rc::new(succ_succ)),
                },
            ]
            .into(),
        );
        let tree = Term::Case(
            n + 3,
            plan.p.nat,
            vec![
                Branch {
                    names: Vec::new(),
                    body: Some(Rc::new(zero_k)),
                },
                Branch {
                    names: vec!["k".into()],
                    body: Some(Rc::new(inner_case)),
                },
            ]
            .into(),
        );
        let mut names = vec![("k".into(), Icit::Explicit), ("j".into(), Icit::Explicit)];
        names.extend(plan.lam_names());
        names.push(("h".into(), Icit::Explicit));
        names.push(("g".into(), Icit::Explicit));
        kernel::define_group(
            &mut self.kernel,
            &self.tables,
            &[(irrel, lams(&names, tree))],
        )?;
        Ok(irrel)
    }

    /// `f.unfold: f x = f.%step x (y… => f y…)`.
    fn decreasing_unfold(
        &mut self,
        plan: &Plan,
        step: DefId,
        go: DefId,
        irrel: DefId,
        respects: DefId,
        view: Option<&plain::PlainView>,
    ) -> Result<DefId> {
        let g = &self.ev();
        let (n, s) = (plan.n(), plan.header);
        let id = |l: usize| l;
        let r_f = plan_rec_f(plan, g, n)?;
        // `y… => f y…`, `%rec` of `f.%plain`.
        let r_plain = lams(
            &plan.lam_names(),
            apps(Term::Def(plan.f), plan.args(2 * n, &|l| n + l, 0..n)),
        );
        let step_call = |r: Term| {
            apps(
                Term::Def(step),
                plan.args(n, &id, 0..s)
                    .into_iter()
                    .chain([(r, Icit::Explicit)])
                    .chain(plan.args(n, &id, s..n)),
            )
        };
        let lhs = apps(Term::Def(plan.f), plan.args(n, &id, 0..n));
        let shown = match view {
            Some(v) => apps(
                Term::Def(v.view),
                plan.args(n, &id, 0..s)
                    .into_iter()
                    .chain([(r_plain.clone(), Icit::Explicit)])
                    .chain(plan.args(n, &id, s..n)),
            ),
            None => step_call(r_f.clone()),
        };
        let ty = pis(
            &plan.binders(g, 0)?,
            Term::Eq(None, Rc::new(lhs.clone()), Rc::new(shown)),
        );
        let name: Name = format!("{}.unfold", plan.name).into();
        let unfold = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            true,
            false,
            plan.span,
        )?;
        // Of an opaque `f`, it unfolds `f`, so it's opaque too
        // (docs/proposals/opaque-definitions.md §6.3).
        if self.kernel.def(plan.f).opaque() {
            kernel::mark_opaque(&mut self.kernel, unfold);
            kernel::set_unfolding(&mut self.kernel, unfold, &[plan.f]);
        }
        let g = &self.ev();
        let (r_go, e) = if !plan.more.is_empty() {
            lex_unfold_parts(plan, g, go, irrel)?
        } else {
            single_unfold_parts(plan, g, go, irrel)?
        };
        let proof = apps(
            Term::Def(respects),
            plan.args(n, &id, 0..s)
                .into_iter()
                .chain(explicit([r_go, r_f.clone(), e]))
                .chain(plan.args(n, &id, s..n)),
        );
        // With plain `if`s that proof is `f.%unfoldStep`, which the
        // generated equations use, being about `f.%step`'s tree; then
        // `f.%step x… (y… p => f y…) = f.%plain x… (y… => f y…)`, by `J`.
        let proof = match view {
            Some(v) => {
                let old_ty = pis(
                    &plan.binders(g, 0)?,
                    Term::Eq(None, Rc::new(lhs.clone()), Rc::new(step_call(r_f.clone()))),
                );
                let old_name: Name = format!("{}.%unfoldStep", plan.name).into();
                let old = kernel::declare_def(
                    &mut self.kernel,
                    &self.tables,
                    &self.unit,
                    &old_name,
                    &old_ty,
                    true,
                    false,
                    plan.span,
                )?;
                if self.kernel.def(plan.f).opaque() {
                    kernel::mark_opaque(&mut self.kernel, old);
                    kernel::set_unfolding(&mut self.kernel, old, &[plan.f]);
                }
                kernel::define_group(
                    &mut self.kernel,
                    &self.tables,
                    &[(old, lams(&plan.lam_names(), proof))],
                )?;
                let g = &self.ev();
                let proof = apps(Term::Def(old), plan.args(n, &id, 0..n));
                let same = apps(
                    Term::Def(v.same),
                    plan.args(n, &id, 0..s)
                        .into_iter()
                        .chain([(r_plain, Icit::Explicit)])
                        .chain(plan.args(n, &id, s..n)),
                );
                let motive = lams(
                    &[("y".into(), Icit::Explicit), ("p".into(), Icit::Explicit)],
                    Term::Eq(
                        Some(Rc::new(plan.result_at(g, n + 2, &id)?)),
                        Rc::new(lhs.shift(g, 2, 0)?),
                        Rc::new(Term::Var(1)),
                    ),
                );
                Term::transport(
                    Rc::new(motive),
                    Rc::new(proof),
                    Rc::new(same),
                    ProofMark::Unknown,
                )
            }
            None => proof,
        };
        kernel::define_group(
            &mut self.kernel,
            &self.tables,
            &[(unfold, lams(&plan.lam_names(), proof))],
        )?;
        Ok(unfold)
    }
}

/// For `f.unfold` with one measure: `%rec` as `f`'s unfolding has it, and
/// `e`, the proof that it agrees with `y… => f y…`.
fn single_unfold_parts(plan: &Plan, g: &Ev, go: DefId, irrel: DefId) -> Result<(Term, Term)> {
    let n = plan.n();
    let id = |l: usize| l;
    let m_x = plan.measure_at(g, n, &id)?;
    let refl_x = Term::app(Term::Def(plan.p.le_refl), m_x.clone());
    let r_go = plan.rec_lam(g, go, n, &m_x, &refl_x, &id)?;
    // e: y… p => irrel (m x) (Succ (m y)) y… (glue p (leRefl (m x))) (leRefl (m y))
    let inner = n + n + 1;
    let m_x_in = m_x.shift(g, n + 1, 0)?;
    let m_y_in = plan.measure_at(g, inner, &|l| n + l)?;
    let e = {
        let call = apps(
            Term::Def(irrel),
            explicit([m_x_in.clone(), plan.p.succ(m_y_in.clone())])
                .into_iter()
                .chain(plan.args(inner, &|l| n + l, 0..n))
                .chain(explicit([
                    plan.glue(
                        g,
                        inner,
                        n,
                        Term::Var(0),
                        &m_x_in,
                        refl_x.shift(g, n + 1, 0)?,
                        &id,
                    )?,
                    Term::app(Term::Def(plan.p.le_refl), m_y_in),
                ])),
        );
        let mut names = plan.lam_names();
        names.push(("p".into(), Icit::Explicit));
        lams(&names, call)
    };
    Ok((r_go, e))
}

impl Elaborator {
    /// The lemma that definition `d` (`f.%step`, or a helper lifted from it)
    /// gives equal results for two values of its parameter `c` (`%rec`) that
    /// agree on every argument: declared and admitted once for each `d`
    /// and `c`.
    fn respects(&mut self, st: &mut Gen, d: DefId, c: usize) -> Result<DefId> {
        if let Some(id) = st.respects.get(&(d, c)) {
            if let Some(low) = st.open.get(id) {
                st.low = st.low.min(*low);
            }
            return Ok(*id);
        }
        let g = &self.ev();
        let def = g.def(d);
        let a = def.arity();
        let body = def
            .body()
            .cloned()
            .ok_or_else(|| internal_error("a helper without a body"))?;
        let (tel, result) = split_pis(def.ty(), Some(a));
        if tel.len() < a || c >= a {
            return Err(internal_error(
                "a helper whose type doesn't show its parameters",
            ));
        }
        let rec_ty = tel[c].ty.clone();
        let (rec_tel, _) = split_pis(&rec_ty, None);
        let arity = rec_tel.len();
        if rec_tel.last().is_none_or(|b| b.icit != Icit::Auto) {
            return Err(internal_error("a recursive call's type without its proof"));
        }
        // Parameter l at level l up to `c` (`r1`), then r2, e, and the rest
        // two further on.
        let map = move |l: usize| if l <= c { l } else { l + 2 };
        let mut binders = Vec::new();
        for (i, b) in tel.iter().enumerate() {
            if i == c {
                binders.push(Binder {
                    name: "r1".into(),
                    icit: b.icit,
                    ty: b.ty.clone(),
                });
                binders.push(Binder {
                    name: "r2".into(),
                    icit: b.icit,
                    ty: b.ty.shift(g, 1, 0)?,
                });
                // e: y… (p: P) -> r1 y… p = r2 y… p
                let ys = arity - 1;
                let mut e_binders = Vec::new();
                for (j, yb) in rec_tel.iter().enumerate() {
                    e_binders.push(Binder {
                        name: yb.name.clone(),
                        icit: if j == ys { Icit::Explicit } else { yb.icit },
                        ty: reindex(g, &yb.ty, c + j, c + 2 + j, &|l| {
                            if l < c { l } else { l + 2 }
                        })?,
                    });
                }
                let inner = c + 2 + arity;
                let call = |r: usize| {
                    apps(
                        var(inner, r),
                        rec_tel
                            .iter()
                            .enumerate()
                            .map(|(j, yb)| (var(inner, c + 2 + j), yb.icit)),
                    )
                };
                binders.push(Binder {
                    name: "e".into(),
                    icit: Icit::Explicit,
                    ty: pis(
                        &e_binders,
                        Term::Eq(None, Rc::new(call(c)), Rc::new(call(c + 1))),
                    ),
                });
                continue;
            }
            binders.push(Binder {
                name: b.name.clone(),
                icit: b.icit,
                ty: reindex(g, &b.ty, i, map(i), &map)?,
            });
        }
        let depth = a + 2;
        let call = |r: usize| {
            apps(
                Term::Def(d),
                (0..a).map(|i| {
                    let level = if i == c { r } else { map(i) };
                    (var(depth, level), tel[i].icit)
                }),
            )
        };
        let ty = pis(
            &binders,
            Term::Eq(None, Rc::new(call(c)), Rc::new(call(c + 1))),
        );
        // The first lemma of a helper is `%respects`, so the usual case of
        // one per helper keeps its name; a further one is named by its
        // parameter.
        let name: Name = if st.respects.keys().any(|(k, _)| *k == d) {
            format!("{}.%respects{c}", def.name())
        } else {
            format!("{}.%respects", def.name())
        }
        .into();
        let span = def.span();
        let id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            true,
            false,
            span,
        )?;
        st.respects.insert((d, c), id);
        st.made.push(id);
        let index = st.building.len();
        st.building.push(id);
        st.open.insert(id, index);
        let outer_low = std::mem::replace(&mut st.low, index);
        let waiting_from = st.waiting.len();
        let g = &self.ev();
        let tree = reindex(g, &Term::peel_lams_rc(&body, a), a, depth, &map)?;
        let leaf = Leaf {
            depth,
            r1: c,
            r2: c + 1,
            e: c + 2,
            arity,
        };
        let proof = self.tree_proofs(st, &tree, &result, a, &map, leaf)?;
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        st.building.pop();
        let low = st.low;
        st.low = outer_low;
        if low < index {
            st.low = st.low.min(low);
            // It refers to a lemma still being built: defined with that one.
            st.open.insert(id, low);
            st.waiting.push((id, lams(&names, proof)));
            return Ok(id);
        }
        // Every lemma waiting since this one started refers to it or to one
        // after it, and so belongs to its group.
        let mut group = vec![(id, lams(&names, proof))];
        group.extend(st.waiting.drain(waiting_from..));
        for (member, _) in &group {
            st.open.remove(member);
        }
        kernel::define_group(&mut self.kernel, &self.tables, &group)?;
        Ok(id)
    }

    /// A proof for each leaf of case tree `tree` (a respects lemma's), of
    /// type `result` (in the context of the `a` parameters, moved by `map`).
    fn tree_proofs(
        &mut self,
        st: &mut Gen,
        tree: &Term,
        result: &Term,
        a: usize,
        map: &dyn Fn(usize) -> usize,
        leaf: Leaf,
    ) -> Result<Term> {
        self.kernel.machine.budget.nesting(PASS)?;
        Ok(match tree {
            Term::Loc(span, inner) => Term::Loc(
                *span,
                Rc::new(self.tree_proofs(st, inner, result, a, map, leaf)?),
            ),
            Term::Case(ix, d, branches) => {
                let mut out = Vec::new();
                for b in branches.iter() {
                    out.push(Branch {
                        names: b.names.clone(),
                        body: match &b.body {
                            Some(body) => Some(Rc::new(self.tree_proofs(
                                st,
                                body,
                                result,
                                a,
                                map,
                                leaf.under(b.names.len()),
                            )?)),
                            None => None,
                        },
                    });
                }
                Term::Case(*ix, *d, out.into())
            }
            Term::NumCase(ix, arms, default) => {
                let mut out = Vec::new();
                for arm in arms.iter() {
                    out.push(NumArm {
                        value: arm.value.clone(),
                        body: Rc::new(self.tree_proofs(st, &arm.body, result, a, map, leaf)?),
                    });
                }
                let default = self.tree_proofs(st, default, result, a, map, leaf)?;
                Term::NumCase(*ix, out.into(), Rc::new(default))
            }
            t => {
                let ty = reindex(&self.ev(), result, a, leaf.depth, map)?;
                self.cong(st, t, &ty, leaf, None)?.unwrap_or(Term::Refl)
            }
        })
    }

    /// A proof that `t` (at `leaf`, mentioning `r1`) equals itself with
    /// `r2` for `r1`, given `e`; `None` if it doesn't mention `r1`. `ty` is
    /// `t`'s type.
    fn cong(
        &mut self,
        st: &mut Gen,
        t: &Term,
        ty: &Term,
        leaf: Leaf,
        span: Option<Span>,
    ) -> Result<Option<Term>> {
        let g = &self.ev();
        let t = zeta(g, t)?;
        if !leaf.mentions(&t) {
            return Ok(None);
        }
        let mut sites = Vec::new();
        let tpl = self.template(st, &t, leaf, &mut sites, span)?;
        let g = &self.ev();
        let ty2 = ty.shift(g, 2, 0)?;
        let orig2 = t.shift(g, 2, 0)?;
        let mut proof = Term::Refl;
        for i in 0..sites.len() {
            let choose = |j: usize| match j.cmp(&i) {
                std::cmp::Ordering::Less => Choice::Post,
                std::cmp::Ordering::Equal => Choice::Hole,
                std::cmp::Ordering::Greater => Choice::Pre,
            };
            let rhs = rebuild(g, &tpl, &sites, leaf, &choose, 2, &Term::Var(1))?;
            let motive = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "p".into(),
                    Icit::Explicit,
                    Rc::new(Term::Eq(
                        Some(Rc::new(ty2.clone())),
                        Rc::new(orig2.clone()),
                        Rc::new(rhs),
                    )),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            );
            proof = Term::transport(
                Rc::new(motive),
                Rc::new(proof),
                Rc::new(sites[i].proof.clone()),
                ProofMark::Unknown,
            );
        }
        Ok(Some(proof))
    }

    /// `t` with its recursive calls marked, each one's proof recorded in
    /// `sites` in the order they're rewritten.
    fn template(
        &mut self,
        st: &mut Gen,
        t: &Term,
        leaf: Leaf,
        sites: &mut Vec<Site>,
        span: Option<Span>,
    ) -> Result<Tpl> {
        self.kernel.machine.budget.nesting(PASS)?;
        if !leaf.mentions(t) {
            return Ok(Tpl::Plain(t.clone()));
        }
        let g = &self.ev();
        let depth = leaf.depth;
        let r1 = var(depth, leaf.r1);
        Ok(match t {
            Term::Loc(s, inner) => Tpl::Loc(
                *s,
                Box::new(self.template(st, inner, leaf, sites, Some(*s))?),
            ),
            Term::Ann(inner, ty) if !leaf.mentions(ty) => Tpl::Ann(
                Box::new(self.template(st, inner, leaf, sites, span)?),
                (**ty).clone(),
            ),
            Term::Eq(ty, a, b) if ty.as_ref().is_none_or(|ty| !leaf.mentions(ty)) => Tpl::Eq(
                ty.as_deref().cloned(),
                Box::new(self.template(st, a, leaf, sites, span)?),
                Box::new(self.template(st, b, leaf, sites, span)?),
            ),
            Term::Ctor(d, c, fields) => {
                if fields.iter().any(|f| leaf.mentions(f) && is_lambda(f)) {
                    return Err(unsupported_shape(
                        span,
                        &st.name,
                        "inside a function stored in data",
                        Some(
                            "equal data would need equal functions, which is function \
                             extensionality",
                        ),
                    ));
                }
                let mut out = Vec::new();
                for f in fields.iter() {
                    out.push(self.template(st, f, leaf, sites, span)?);
                }
                Tpl::Ctor(*d, *c, out)
            }
            Term::App(..) => {
                if let Some((_, tpl)) = sites
                    .iter()
                    .filter_map(|s| s.made_for.as_ref())
                    .find(|(made_for, _)| same_term(made_for, t))
                {
                    return Ok(tpl.clone());
                }
                let (head, args) = t.spine_icit();
                let head = head.clone();
                let args: Vec<(Term, Icit)> =
                    args.into_iter().map(|(a, i)| (a.clone(), i)).collect();
                let p = Prelude::new(g)?;
                let (core, used) = if matches!(&head, Term::Var(ix) if *ix == depth - 1 - leaf.r1) {
                    // A recursive call.
                    if args.len() < leaf.arity {
                        return Err(unsupported(
                            span,
                            "a recursive call that isn't given all its arguments",
                        ));
                    }
                    // `e y… p`, the proof that the call with arguments
                    // `y… p` gives the same with `r2`.
                    let site_proof = |args: Vec<(Term, Icit)>| {
                        apps(
                            var(depth, leaf.e),
                            args.into_iter().enumerate().map(|(j, (a, icit))| {
                                (a, if j + 1 == leaf.arity { Icit::Explicit } else { icit })
                            }),
                        )
                    };
                    if args[..leaf.arity].iter().any(|(a, _)| leaf.mentions(a)) {
                        // A recursive call in another's arguments
                        // (Ackermann's `ack k (ack (Succ k) j)`): the inner
                        // calls are rewritten first, then this one, with its
                        // arguments as they are by then.
                        let mut targs = Vec::new();
                        for (a, icit) in &args[..leaf.arity] {
                            targs.push((self.template(st, a, leaf, sites, span)?, *icit));
                        }
                        let g = &self.ev();
                        let mut post = Vec::new();
                        for (a, icit) in &targs {
                            post.push((
                                rebuild(g, a, sites, leaf, &|_| Choice::Post, 0, &Term::Refl)?,
                                *icit,
                            ));
                        }
                        sites.push(Site {
                            pre: Term::Refl,
                            proof: site_proof(post),
                            made_for: None,
                        });
                        (
                            Tpl::Call {
                                site: sites.len() - 1,
                                args: targs,
                            },
                            leaf.arity,
                        )
                    } else {
                        let pre = apps(r1.clone(), args[..leaf.arity].iter().cloned());
                        // The same call written twice (in an argument and in
                        // a proof's implicit argument, say) is one site, so
                        // both are rewritten at once and the terms between
                        // stay well typed.
                        let plain = |s: &Site| {
                            let (head, args) = s.pre.spine_icit();
                            leaf.mentions(head) && !args.iter().any(|(a, _)| leaf.mentions(a))
                        };
                        let index = match sites
                            .iter()
                            .position(|s| plain(s) && same_term(&s.pre, &pre))
                        {
                            Some(index) => index,
                            None => {
                                let proof = site_proof(args[..leaf.arity].to_vec());
                                sites.push(Site {
                                    pre,
                                    proof,
                                    made_for: None,
                                });
                                sites.len() - 1
                            }
                        };
                        (Tpl::Site(index), leaf.arity)
                    }
                } else if let Some((tpl, used)) = self.congruence(st, &p, &head, &args, leaf, sites, span)? {
                    (tpl, used)
                } else if let Term::Def(k) = head
                    && st.helpers.contains(&k)
                    && let Some(c) = args.iter().position(|(a, _)| {
                        matches!(a.strip_loc(), Term::Var(ix) if *ix == depth - 1 - leaf.r1)
                    })
                    && c < self.kernel.def(k).arity()
                {
                    let ka = self.kernel.def(k).arity();
                    if args.len() < ka {
                        return Err(unsupported(span, "a `match` that returns a function"));
                    }
                    let respects = self.respects(st, k, c)?;
                    let mut targs = Vec::new();
                    for (i, (a, icit)) in args[..ka].iter().enumerate() {
                        if i == c {
                            targs.push((Tpl::Plain(Term::Var(usize::MAX)), *icit));
                        } else {
                            targs.push((self.template(st, a, leaf, sites, span)?, *icit));
                        }
                    }
                    let g = &self.ev();
                    // Its arguments as they are once everything before it is
                    // rewritten: every site so far, with `r2`.
                    let mut proof_args = Vec::new();
                    for (i, (a, icit)) in targs.iter().enumerate() {
                        if i == c {
                            proof_args.push((var(depth, leaf.r1), *icit));
                            proof_args.push((var(depth, leaf.r2), *icit));
                            proof_args.push((var(depth, leaf.e), Icit::Explicit));
                        } else {
                            proof_args.push((
                                rebuild(g, a, sites, leaf, &|_| Choice::Post, 0, &Term::Refl)?,
                                *icit,
                            ));
                        }
                    }
                    let proof = apps(Term::Def(respects), proof_args);
                    sites.push(Site {
                        pre: Term::Refl,
                        proof,
                        made_for: None,
                    });
                    (
                        Tpl::Helper {
                            site: sites.len() - 1,
                            head: k,
                            args: targs,
                            rec: c,
                        },
                        ka,
                    )
                } else {
                    if leaf.mentions(&head) {
                        return Err(match head.strip_loc() {
                            Term::Lam(..) => unsupported_shape(
                                span,
                                &st.name,
                                "inside a function that is applied where it's written",
                                None,
                            ),
                            _ => unsupported(span, "a recursive call in this position"),
                        });
                    }
                    if !matches!(head.strip_loc(), Term::Def(_))
                        && args.iter().any(|(a, _)| leaf.mentions(a) && is_lambda(a))
                    {
                        return Err(unsupported_shape(
                            span,
                            &st.name,
                            "inside a function passed to a local function",
                            Some(
                                "congruence lemmas are found by the function's name, and none \
                                 can be for a local variable",
                            ),
                        ));
                    }
                    (Tpl::Plain(head.clone()), 0)
                };
                let site = match &core {
                    Tpl::Call { site, .. } | Tpl::Helper { site, .. } | Tpl::Cong { site, .. } => {
                        Some(*site)
                    }
                    _ => None,
                };
                let mut tpl = core;
                for (a, icit) in &args[used..] {
                    let a = self.template(st, a, leaf, sites, span)?;
                    tpl = Tpl::App(Box::new(tpl), Box::new(a), *icit);
                }
                if let Some(site) = site {
                    sites[site].made_for = Some((t.clone(), tpl.clone()));
                }
                tpl
            }
            Term::Lam(..) => {
                return Err(unsupported_shape(
                    span,
                    &st.name,
                    "inside a function that isn't passed straight to another",
                    Some(
                        "`decreasing` follows a recursive call into a function only when the \
                         function is an argument of a call whose congruence lemma covers it",
                    ),
                ));
            }
            _ => {
                return Err(unsupported(span, "a recursive call in this position"));
            }
        })
    }

    /// A call of a definition `F` with a recursive call inside a function
    /// passed to it (a callback, or an `if`'s branches): rewritten with `F`'s
    /// congruence lemma `FCong` (D517, D518), and how many arguments it
    /// takes. `None` for a call this doesn't apply to: no callback mentions
    /// `%rec`, so its arguments are rewritten one at a time as usual.
    #[allow(clippy::too_many_arguments)]
    fn congruence(
        &mut self,
        st: &mut Gen,
        p: &Prelude,
        head: &Term,
        args: &[(Term, Icit)],
        leaf: Leaf,
        sites: &mut Vec<Site>,
        span: Option<Span>,
    ) -> Result<Option<(Tpl, usize)>> {
        let Term::Def(f) = head.strip_loc() else {
            return Ok(None);
        };
        let f = *f;
        if st.helpers.contains(&f) || !args.iter().any(|(a, _)| leaf.mentions(a)) {
            return Ok(None);
        }
        let lambda = args.iter().any(|(a, _)| leaf.mentions(a) && is_lambda(a));
        let f_name = self.kernel.def(f).name().to_string();
        let desc = match self.cong_lookup(st, f)? {
            Lookup::Found(desc) => desc,
            Lookup::Missing(lemma) if lambda => {
                return Err(no_cong_lemma(span, &st.name, &f_name, &lemma));
            }
            Lookup::Bad(lemma, why) if lambda => {
                return Err(bad_cong_lemma(span, &st.name, &f_name, &lemma, &why));
            }
            _ => return Ok(None),
        };
        let n = desc.params;
        // The effect-row arguments left out: the lemma is about the empty
        // row's, so a call in another row isn't rewritten.
        let all_args = args;
        let Some(kept) = without_rows(&self.ev(), all_args, &desc.rows) else {
            return Ok(None);
        };
        let args: &[(Term, Icit)] = &kept;
        let is_callback = |i: usize| desc.callbacks.contains(&i);
        let callback_used = desc
            .callbacks
            .iter()
            .any(|&i| i < args.len() && leaf.mentions(&args[i].0));
        if !callback_used && !lambda {
            return Ok(None);
        }
        if args.len() < n {
            return Err(unsupported_shape(
                span,
                &st.name,
                &format!(
                    "inside a function passed to `{f_name}`, which isn't given all its \
                     arguments here"
                ),
                None,
            ));
        }
        let ordinary_used = (0..n).any(|i| !is_callback(i) && leaf.mentions(&args[i].0));
        if ordinary_used && (f == p.elim || f == p.if_then_else) {
            return Err(unsupported(
                span,
                "a recursive call in the condition of an `if` whose branches call it too",
            ));
        }
        if (0..n).any(|i| desc.dependent[i] && leaf.mentions(&args[i].0)) {
            return Err(unsupported_shape(
                span,
                &st.name,
                &format!(
                    "in an argument of `{f_name}` that the types of its other arguments \
                     depend on"
                ),
                None,
            ));
        }
        // The ordinary arguments first: their recursive calls are rewritten
        // before the callbacks are (`F c1 i1 = F c1 i2 = F c2 i2`).
        let mut out = Vec::new();
        for (i, (a, icit)) in args[..n].iter().enumerate() {
            out.push(if is_callback(i) {
                CongArg::Callback(a.clone(), *icit)
            } else {
                CongArg::Ordinary(self.template(st, a, leaf, sites, span)?, *icit)
            });
        }
        // The lemma's arguments, its parameters as they are once the
        // ordinary arguments are rewritten.
        let depth = leaf.depth;
        let mut values = Vec::new();
        let mut lemma_args = Vec::new();
        let mut level = 0;
        for arg in &out {
            match arg {
                CongArg::Ordinary(tpl, _) => {
                    let t = rebuild(
                        &self.ev(),
                        tpl,
                        sites,
                        leaf,
                        &|_| Choice::Post,
                        0,
                        &Term::Refl,
                    )?;
                    values.push(t.clone());
                    lemma_args.push((t, desc.tel[level].icit));
                    level += 1;
                }
                CongArg::Callback(c, _) => {
                    let c2 = rename(&self.ev(), c, depth, leaf.r1, leaf.r2)?;
                    values.push(c.clone());
                    values.push(c2.clone());
                    lemma_args.push((c.clone(), desc.tel[level].icit));
                    lemma_args.push((c2, desc.tel[level + 1].icit));
                    level += 2;
                }
            }
        }
        // One premise per callback: `(x…) -> c1 x… = c2 x…`, proved under
        // exactly the premise's binders, never more (3a.4 step 3).
        for (m, &i) in desc.callbacks.iter().enumerate() {
            let premise = &desc.tel[level + m];
            let callback = &args[i].0;
            let binders = &desc.premises[m];
            let k = binders.len();
            let names: Vec<(Name, Icit)> =
                binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
            let proof = if leaf.mentions(callback) {
                let g = &self.ev();
                let mut env = values.clone();
                env.extend(std::iter::repeat_n(Term::Refl, m));
                let ty = substitute(g, &premise.ty, &env)?;
                let (_, body) = split_pis(&ty, Some(k));
                let eq_ty = match body.strip_loc() {
                    Term::Eq(Some(t), ..) => (**t).clone(),
                    _ => {
                        let c1 = desc.callback_level(m);
                        let c1_ty = substitute(g, &desc.tel[c1].ty, &env[..c1])?;
                        split_pis(&c1_ty, Some(k)).1
                    }
                };
                let inner = leaf.under(k);
                let body = beta(g, callback, &names)?;
                if leaf_lambda(&body) && inner.mentions(&body) {
                    return Err(unsupported_shape(
                        span,
                        &st.name,
                        &format!(
                            "inside a function passed to `{f_name}` whose result is itself a \
                             function"
                        ),
                        Some(&format!(
                            "{} needs the results of the two functions it compares to be \
                             equal, and equal functions would need function extensionality",
                            desc.name
                        )),
                    ));
                }
                self.cong(st, &body, &eq_ty, inner, span)?
                    .unwrap_or(Term::Refl)
            } else {
                Term::Refl
            };
            lemma_args.push((lams(&names, proof), premise.icit));
        }
        let proof = apps(desc.proof.clone(), lemma_args);
        sites.push(Site {
            pre: Term::Refl,
            proof,
            made_for: None,
        });
        // The call as written, its effect-row arguments (the empty row) back
        // in their places.
        let mut kept = out.into_iter();
        let mut full = Vec::new();
        for (i, (a, icit)) in all_args[..n + desc.rows.len()].iter().enumerate() {
            if desc.rows.contains(&i) {
                full.push(CongArg::Ordinary(Tpl::Plain(a.clone()), *icit));
            } else {
                full.push(kept.next().expect("one kept argument per parameter"));
            }
        }
        Ok(Some((
            Tpl::Cong {
                site: sites.len() - 1,
                head: head.clone(),
                args: full,
            },
            n + desc.rows.len(),
        )))
    }

    /// `F`'s congruence lemma ([`congruence::lookup`]), checked against `F`
    /// once per definition.
    fn cong_lookup(&self, st: &mut Gen, f: DefId) -> Result<Lookup> {
        if let Some(found) = st.congs.get(&f) {
            return Ok(found.clone());
        }
        let found = congruence::lookup(self, f)?;
        st.congs.insert(f, found.clone());
        Ok(found)
    }
}

/// An argument of a call rewritten by a congruence lemma.
#[derive(Clone)]
enum CongArg {
    Ordinary(Tpl, Icit),
    Callback(Term, Icit),
}

/// Whether `t` is a lambda, written out (a `let` is unfolded before this).
fn is_lambda(t: &Term) -> bool {
    leaf_lambda(t)
}

fn leaf_lambda(t: &Term) -> bool {
    match t.strip_loc() {
        Term::Lam(..) => true,
        Term::Ann(inner, _) => leaf_lambda(inner),
        _ => false,
    }
}

/// `c x1 … xk`, in a context `k` deeper than `c`'s, with the lambdas `c`
/// starts with applied: the callback's body under the premise's binders.
fn beta(g: &Ev, c: &Term, binders: &[(Name, Icit)]) -> Result<Term> {
    let k = binders.len();
    let mut t = c.shift(g, k, 0)?;
    for (j, (_, icit)) in binders.iter().enumerate() {
        let x = Term::Var(k - 1 - j);
        let mut head = &t;
        while let Term::Loc(_, inner) | Term::Ann(inner, _) = head {
            head = inner;
        }
        t = match head {
            Term::Lam(_, _, body, _) => instantiate(g, body, &x)?,
            _ => Term::app_icit(t.clone(), x, *icit),
        };
    }
    Ok(t)
}

/// `t`, in a context of `env.len()` variables, with `env[l]` (a term of the
/// context `t` is moved to) for the variable at level `l`.
fn substitute(g: &Ev, t: &Term, env: &[Term]) -> Result<Term> {
    let n = env.len();
    map_vars(g, t, 0, &|ix, d| {
        if ix < d {
            Ok(Term::Var(ix))
        } else {
            let level = n - 1 - (ix - d);
            Ok(env[level].shift(g, d, 0)?)
        }
    })
}

/// `y… => [p] => f y…`, in a context of `depth` variables.
fn plan_rec_f(plan: &Plan, g: &Ev, depth: usize) -> Result<Term> {
    let _ = g;
    let n = plan.n();
    let inner = depth + n + 1;
    let call = apps(Term::Def(plan.f), plan.args(inner, &|l| depth + l, 0..n));
    let mut names = plan.lam_names();
    names.push((PROOF.into(), Icit::Auto));
    Ok(lams(&names, call))
}

fn plan_exfalso(plan: &Plan, goal: Term, proof: Term) -> Term {
    apps(
        Term::Def(plan.p.exfalso),
        [
            (goal, Icit::Implicit),
            (
                Term::app(Term::Def(plan.p.false_not_true), proof),
                Icit::Explicit,
            ),
        ],
    )
}

/// The term `tpl` stands for, with each site as `choose` says, moved under
/// `shift` more binders, a hole being `hole`.
fn rebuild(
    g: &Ev,
    tpl: &Tpl,
    sites: &[Site],
    leaf: Leaf,
    choose: &dyn Fn(usize) -> Choice,
    shift: usize,
    hole: &Term,
) -> Result<Term> {
    g.machine.budget.nesting(PASS)?;
    let go = |t: &Tpl| rebuild(g, t, sites, leaf, choose, shift, hole);
    Ok(match tpl {
        Tpl::Plain(t) => t.shift(g, shift, 0)?,
        Tpl::Site(i) => match choose(*i) {
            Choice::Pre => sites[*i].pre.shift(g, shift, 0)?,
            Choice::Post => {
                rename(g, &sites[*i].pre, leaf.depth, leaf.r1, leaf.r2)?.shift(g, shift, 0)?
            }
            Choice::Hole => hole.clone(),
        },
        Tpl::Call { site, args } => {
            let r = match choose(*site) {
                Choice::Hole => return Ok(hole.clone()),
                Choice::Pre => leaf.r1,
                Choice::Post => leaf.r2,
            };
            let mut term = var(leaf.depth + shift, r);
            for (a, icit) in args {
                term = Term::app_icit(term, go(a)?, *icit);
            }
            term
        }
        Tpl::Helper {
            site,
            head,
            args,
            rec,
        } => {
            let r = match choose(*site) {
                Choice::Hole => return Ok(hole.clone()),
                Choice::Pre => leaf.r1,
                Choice::Post => leaf.r2,
            };
            let mut term = Term::Def(*head);
            for (i, (a, icit)) in args.iter().enumerate() {
                let a = if i == *rec {
                    var(leaf.depth + shift, r)
                } else {
                    go(a)?
                };
                term = Term::app_icit(term, a, *icit);
            }
            term
        }
        Tpl::Cong { site, head, args } => {
            let post = match choose(*site) {
                Choice::Hole => return Ok(hole.clone()),
                Choice::Pre => false,
                Choice::Post => true,
            };
            let mut term = head.shift(g, shift, 0)?;
            for a in args {
                let (a, icit) = match a {
                    CongArg::Ordinary(t, icit) => (go(t)?, *icit),
                    CongArg::Callback(c, icit) => {
                        let c = if post {
                            rename(g, c, leaf.depth, leaf.r1, leaf.r2)?
                        } else {
                            c.clone()
                        };
                        (c.shift(g, shift, 0)?, *icit)
                    }
                };
                term = Term::app_icit(term, a, icit);
            }
            term
        }
        Tpl::App(f, a, icit) => Term::App(Rc::new(go(f)?), Rc::new(go(a)?), *icit),
        Tpl::Ctor(d, c, fields) => Term::Ctor(
            *d,
            *c,
            fields
                .iter()
                .map(|f| Ok(Rc::new(go(f)?)))
                .collect::<Result<_>>()?,
        ),
        Tpl::Ann(inner, ty) => Term::Ann(Rc::new(go(inner)?), Rc::new(ty.shift(g, shift, 0)?)),
        Tpl::Eq(ty, a, b) => Term::Eq(
            ty.as_ref()
                .map(|ty| ty.shift(g, shift, 0))
                .transpose()?
                .map(Rc::new),
            Rc::new(go(a)?),
            Rc::new(go(b)?),
        ),
        Tpl::Loc(span, inner) => Term::Loc(*span, Rc::new(go(inner)?)),
    })
}

fn labelled(d: Diagnostic, span: Option<Span>, label: &str) -> Diagnostic {
    match span {
        Some(span) => d.with_label(span, label),
        None => d,
    }
}

/// Error 1 of 3a.4 step 5: `F` has no congruence lemma.
fn no_cong_lemma(span: Option<Span>, name: &str, f: &str, lemma: &str) -> Diagnostic {
    let d = Diagnostic::error(
        "E-DECREASING",
        format!("`{name}` is called inside a function passed to `{f}`, and there is no `{lemma}`"),
    )
    .with_note(format!(
        "`decreasing` needs `{lemma}` to show that `{f}` gives the same result for two \
         functions that agree on every argument"
    ))
    .with_note(format!(
        "write it with `{f}`'s parameters in order, each function parameter twice (`f1`, \
         `f2`), then `(x…) → f1 x… = f2 x…` for each, proving `{f} … f1 … = {f} … f2 …` \
         (as `List.sumByCong` does); or give `{name}` a fuel argument for now"
    ));
    labelled(d, span, "this function calls it")
}

/// Error 2: `FCong` exists, but isn't a congruence lemma for `F`.
fn bad_cong_lemma(span: Option<Span>, name: &str, f: &str, lemma: &str, why: &str) -> Diagnostic {
    let d = Diagnostic::error(
        "E-DECREASING",
        format!("`{lemma}` exists, but its statement isn't a congruence lemma for `{f}`"),
    )
    .with_note(why.to_string())
    .with_note(format!(
        "`{name}` is called inside a function passed to `{f}`, so `decreasing` needs it: \
         `{f}`'s parameters in order, each function parameter twice (`f1`, `f2`), then \
         `(x…) → f1 x… = f2 x…` for each, proving `{f} … f1 … = {f} … f2 …`"
    ));
    labelled(d, span, "this function calls it")
}

/// Error 3: a recursive call where the generator can't follow it, whatever
/// lemmas exist.
fn unsupported_shape(span: Option<Span>, name: &str, what: &str, why: Option<&str>) -> Diagnostic {
    let mut d = Diagnostic::error(
        "E-DECREASING",
        format!("`{name}` is called {what}, which `decreasing` can't handle"),
    );
    if let Some(why) = why {
        d = d.with_note(why.to_string());
    }
    let d = d.with_note(format!("give `{name}` a fuel argument for now"));
    labelled(d, span, "the recursive call is in here")
}

fn unsupported(span: Option<Span>, what: &str) -> Diagnostic {
    let d = Diagnostic::error(
        "E-DECREASING",
        format!("{what} can't be used with `decreasing` yet"),
    )
    .with_note("give this definition a fuel argument for now");
    match span {
        Some(span) => d.with_label(span, "here"),
        None => d,
    }
}

impl Ctx<'_> {
    /// While a definition with `decreasing` is elaborated, a name that
    /// refers to it, in its body: the recursive call's stand-in, `%rec`.
    pub(crate) fn decreasing_call(&self, name: &str) -> Option<(Term, Value)> {
        let target = self.e.decl.decreasing.borrow().as_ref()?.target;
        if self.lookup(name).is_some() {
            return None;
        }
        match self.e.named(name) {
            Some((Global::Def(id), _)) if *id == target => {}
            _ => return None,
        }
        self.decreasing_rec(None)
    }

    /// The definition with `decreasing` that the variable at `level` stands
    /// for, if that is its `%rec`.
    pub(crate) fn decreasing_target(&self, level: usize) -> Option<DefId> {
        let target = self.e.decl.decreasing.borrow().as_ref()?.target;
        (self.lookup(REC)? == level).then_some(target)
    }

    /// `%rec`, if definition `id` (or with `None`, the one whose body is
    /// being elaborated) is the definition with `decreasing` it stands for.
    pub(crate) fn decreasing_rec(&self, id: Option<DefId>) -> Option<(Term, Value)> {
        let active = self.e.decl.decreasing.borrow();
        let active = active.as_ref()?;
        if id.is_some_and(|id| id != active.target) {
            return None;
        }
        let level = self.lookup(REC)?;
        active.used.set(true);
        Some((
            Term::Var(self.level() - 1 - level),
            self.types[level].clone(),
        ))
    }
}

/// A recursive call of the `decreasing` definition being elaborated gives
/// its proof as `[decreasing := proof]` (`name` as written, `goal` the
/// measure's decrease): whether `auto` proves `goal` too, in the context the
/// call is in, for `L-DECREASING-REDUNDANT` (the caller notes it once the
/// proof is checked and holds no `?`). The search is `auto`'s own, bounded
/// by its step budget, and undone whatever it finds; a goal that still
/// mentions an unknown is left alone, since what `auto` finds then isn't
/// what it would find once the call is elaborated.
pub(crate) fn auto_finds_given(cx: &mut Ctx, name: &ast::Name, goal: &Value) -> Result<bool> {
    if &*name.text != PROOF
        || !cx.e.lints_on()
        || cx.e.decl.decreasing.borrow().is_none()
        || crate::queue::search_pending_in(cx, goal)?.is_some()
    {
        return Ok(false);
    }
    let found = crate::undo::for_a_hint(cx, |cx| {
        crate::undo::attempt(cx, |cx| {
            crate::auto::prove(cx, goal, 0)?;
            Ok(())
        })
    })?;
    Ok(found.flatten().is_some())
}

/// If `goal`, an obligation that couldn't be proved, is a recursive call's
/// `decreasing` one: the message for it, else `error` as it was.
pub(crate) fn explain_obligation(cx: &mut Ctx, goal: &Value, error: Diagnostic) -> Diagnostic {
    if crate::undo::fatal(&error) {
        return error;
    }
    let (measure, more, header) = match cx.e.decl.decreasing.borrow().as_ref() {
        Some(active) => (active.measure.clone(), active.more.clone(), active.header),
        None => return error,
    };
    if cx.level() < header {
        return error;
    }
    let declared: Vec<String> = (std::iter::once(&measure).chain(&more))
        .filter_map(|part| as_declared(cx, part, header))
        .collect();
    if declared.len() != 1 + more.len() {
        return error;
    }
    if !more.is_empty() {
        return explain_lex(cx, goal, &declared, error);
    }
    let declared = &declared[0];
    let g = cx.g();
    let Some(less) = g.env.registry().def(Builtin::LessThan) else {
        return error;
    };
    // In the obligation's context, where a case may have refined the parameters.
    let env: Vec<Value> = cx.env[..header].to_vec();
    let Ok(old) = eval(&g, &env, &measure) else {
        return error;
    };
    // Is the goal `_ < m x`?
    let matches = crate::undo::attempt(cx, |cx| {
        let meta = match cx.g().env.builtins().nat {
            Some(nat) => cx.fresh_meta_of(&Value::Data(nat, Vec::new().into())),
            None => cx.fresh_meta(),
        };
        let new = cx.eval(&meta)?;
        let shape = stitchwort_core::value::apply(
            &cx.g(),
            stitchwort_core::value::apply(&cx.g(), eval(&cx.g(), &[], &Term::Def(less))?, new)?,
            old.clone(),
        )?;
        if cx.unify(goal, &shape)? {
            Ok(meta)
        } else {
            Err(cx.error("E-DECREASING", "not a decreasing obligation", "here"))
        }
    });
    let new = match matches {
        Ok(Some(meta)) => folded_new_measure(cx, goal, less)
            .map(Ok)
            .unwrap_or_else(|| cx.eval(&meta)),
        // Where both sides compute to a successor, `Succ a < Succ b` has
        // computed to `a < b`, which no `_ < Succ b` is: the goal as the
        // call made it has the two measures whole.
        _ => match folded_measures(cx, goal, less) {
            Some((new, whole))
                if stitchwort_core::value::conv(&cx.g(), cx.level(), &whole, &old)
                    .unwrap_or(false) =>
            {
                Ok(new)
            }
            _ => return error,
        },
    };
    let old_shown = cx.show(&old);
    // A pattern may have taken the measure apart, down to helpers of the
    // compiler's that no program can write: then it is shown as declared.
    let helper = crate::auto::hidden_name_note(&old_shown);
    let old_written = match helper {
        Some(_) => declared,
        None => &old_shown,
    };
    let new_shown = new.ok().map(|new| cx.show(&new));
    let new_helper = (new_shown.as_deref()).and_then(crate::auto::hidden_name_note);
    let shown = match &new_shown {
        Some(new) => format!("{new} < {old_written}"),
        None => cx.show(goal),
    };
    // What the call's measure computed to has such a helper too, and is all
    // that is left of it: nothing to ask a program for in those words.
    let (message, advice) = match new_helper {
        Some(_) => (
            format!(
                "can't show that `{declared}`, given after `decreasing`, is smaller for this call"
            ),
            "give a proof with `[decreasing := …]`".to_string(),
        ),
        None => (
            format!("can't show `{shown}` here, which `decreasing {declared}` needs for this call"),
            format!(
                "give a proof with `[decreasing := …]`, or test it with `if {shown} then … else …`"
            ),
        ),
    };
    let d = Diagnostic::error("E-DECREASING", message).with_label(cx.span, "this recursive call");
    let mut d = in_scope(cx, d).with_note(advice);
    if let (Some(_), Some(new)) = (&new_helper, &new_shown) {
        d = d.with_note(format!("for this call it has computed to `{new}`"));
    }
    if helper.is_some() {
        d = d.with_note(format!("`{declared}` has computed to `{old_shown}` here"));
    }
    if let Some(helper) = helper.or(new_helper) {
        d = d.with_note(helper);
    }
    crate::if_line::note_below_step(cx, cx.span, d)
}

/// `measure`, of the `header` first variables, in the names it was declared
/// with, whatever a pattern has since made of them.
fn as_declared(cx: &Ctx, measure: &Term, header: usize) -> Option<String> {
    let here = measure.shift(&cx.g(), cx.level() - header, 0).ok()?;
    Some(cx.show_term(&here))
}

/// The equations in scope, as a note on `d`.
fn in_scope(cx: &Ctx, d: Diagnostic) -> Diagnostic {
    let mut hypotheses = Vec::new();
    let mut unnamed = false;
    for level in 0..cx.level() {
        let name = cx.names[level].to_string();
        let found = name == FOUND;
        if (name.starts_with('%') && !found) || name.is_empty() {
            continue;
        }
        if let Ok(Value::Eq(..)) = force(&cx.g(), cx.types[level].clone()) {
            let ty = cx.show(&cx.types[level].clone());
            hypotheses.push(if found {
                unnamed = true;
                format!("`{ty}` (this `match`'s arm)")
            } else {
                format!("`{name}: {ty}`")
            });
        }
    }
    let d = if hypotheses.is_empty() {
        d
    } else {
        d.with_note(format!("in scope: {}", hypotheses.join(", ")))
    };
    if unnamed {
        d.with_note(
            "to use the `match`'s fact in a proof, name it, `match found: … with`, and pass \
             `found` to a lemma: `[decreasing := arithmetic [lemma found]]`",
        )
    } else {
        d
    }
}

/// How many parts `d`, applied to `params` parameters, compares, if it's a
/// lexicographic measure's relation: `Nat.LexLess` (2), `Nat.LexLess3` or
/// `Nat.LexLess4`.
pub(crate) fn lex_parts_of(g: &Ev, d: DataId, params: usize) -> Option<usize> {
    let r = g.env.registry();
    [
        (Builtin::LexLess, 2),
        (Builtin::LexLess3, 3),
        (Builtin::LexLess4, 4),
    ]
    .into_iter()
    .find(|&(b, k)| r.data(b) == Some(d) && params == 2 * k)
    .map(|(_, k)| k)
}

/// [`explain_obligation`] for a lexicographic measure: the goal is
/// `Nat.LexLess n1 n2 o1 o2`, or `Nat.LexLess3` for three parts, and so on.
/// `declared` is the measure's parts as the program has them.
fn explain_lex(cx: &mut Ctx, goal: &Value, declared: &[String], error: Diagnostic) -> Diagnostic {
    let (params, k) = match force(&cx.g(), goal.clone()) {
        Ok(Value::Data(d, params)) => match lex_parts_of(&cx.g(), d, params.len()) {
            Some(k) => (params, k),
            None => return error,
        },
        _ => return error,
    };
    if k > 2 {
        return explain_lex_long(cx, &params, k, declared);
    }
    let [n1, n2, o1, o2] = [0, 1, 2, 3].map(|i| cx.show(&params[i]));
    let d = Diagnostic::error(
        "E-DECREASING",
        format!(
            "can't show that `({n1}, {n2})` comes before `({o1}, {o2})` here, which \
             `decreasing ({})` needs for this call",
            declared.join(", ")
        ),
    )
    .with_label(cx.span, "this recursive call")
    .with_note(format!(
        "that's `{n1} < {o1}`, or `{n1}` the same as `{o1}` and `{n2} < {o2}`"
    ));
    in_scope(cx, d).with_note(
        "give a proof with `[decreasing := Nat.LexLess.First …]` (the first got smaller) or \
         `[decreasing := Nat.LexLess.Second byComputing …]` (the first stayed the same); \
         `[decreasing := arithmetic]` finds either from the facts in scope",
    )
}

/// [`explain_lex`] for three or four parts.
fn explain_lex_long(cx: &mut Ctx, params: &[Value], k: usize, declared: &[String]) -> Diagnostic {
    let new: Vec<String> = params[..k].iter().map(|v| cx.show(v)).collect();
    let old: Vec<String> = params[k..].iter().map(|v| cx.show(v)).collect();
    let (new_tuple, old_tuple) = (new.join(", "), old.join(", "));
    let ways: Vec<String> = (0..k)
        .map(|i| {
            let same: Vec<String> = (0..i)
                .map(|j| format!("`{}` the same as `{}`", new[j], old[j]))
                .collect();
            let less = format!("`{} < {}`", new[i], old[i]);
            if same.is_empty() {
                less
            } else {
                format!("{} and {less}", same.join(", "))
            }
        })
        .collect();
    let d = Diagnostic::error(
        "E-DECREASING",
        format!(
            "can't show that `({new_tuple})` comes before `({old_tuple})` here, which \
             `decreasing ({})` needs for this call",
            declared.join(", ")
        ),
    )
    .with_label(cx.span, "this recursive call")
    .with_note(format!("that's {}", ways.join("; or ")));
    let relation = format!("Nat.LexLess{k}");
    let named = ["First", "Second", "Third", "Fourth"];
    let constructors: Vec<String> = (0..k)
        .map(|i| {
            let computed = "byComputing ".repeat(i);
            format!("`[decreasing := {relation}.{} {computed}…]`", named[i])
        })
        .collect();
    in_scope(cx, d).with_note(format!(
        "give a proof with {} (the first part that got smaller); \
         `[decreasing := arithmetic]` finds one from the facts in scope",
        constructors.join(", ")
    ))
}

/// A case on the `Nat` at `level`, in a context of `depth` variables:
/// `zero`, or `succ` with the predecessor (named `name`) bound.
fn nat_case(plan: &Plan, depth: usize, level: usize, zero: Term, name: &str, succ: Term) -> Term {
    Term::Case(
        depth - 1 - level,
        plan.p.nat,
        vec![
            Branch {
                names: Vec::new(),
                body: Some(Rc::new(zero)),
            },
            Branch {
                names: vec![name.into()],
                body: Some(Rc::new(succ)),
            },
        ]
        .into(),
    )
}

fn lam(name: &str, body: Term) -> Term {
    Term::Lam(
        name.into(),
        Icit::Explicit,
        Rc::new(body),
        ProofMark::Unknown,
    )
}

// A lexicographic measure, `decreasing (m1, m2, …)` (stage 3d): a fuel per
// part, and the kernel's termination check sees them decrease
// lexicographically, which it accepts (`crates/core/src/sct.rs`).

/// `%rec` in `f.%go` for a lexicographic measure of `k` parts, taken apart
/// under its `y… p` (the `y`s from level `depth`, `p` at `depth + n`): a
/// chain of `k - 1` decisions, decision `i` whether part `i` got smaller, in
/// a context of `depth + n + 1 + i` (under the "no" branches' `r`s before
/// it). Each leaf is `go` on `k` fuels, the `y`s and `k` proofs; its
/// arguments are the fuels then the proofs, in the leaf's context, under
/// its branch's binder.
struct LexParts {
    go: DefId,
    depth: usize,
    n: usize,
    icits: Vec<Icit>,
    steps: Vec<LexStep>,
    /// The leaf after every decision said no: the last part got smaller.
    last: Vec<Term>,
}

/// One decision of [`LexParts`], `Decidable.elim [prop] [result] dec`, and
/// its "yes" leaf.
struct LexStep {
    prop: Term,
    result: Term,
    dec: Term,
    yes: Vec<Term>,
}

impl LexParts {
    /// The size of decision `i`'s context.
    fn at(&self, i: usize) -> usize {
        self.depth + self.n + 1 + i
    }

    fn implicits(&self, i: usize) -> [(Term, Icit); 2] {
        [
            (self.steps[i].prop.clone(), Icit::Implicit),
            (self.steps[i].result.clone(), Icit::Implicit),
        ]
    }

    /// `go f… y… q…` in a context of `ctx` variables.
    fn call(&self, ctx: usize, args: &[Term]) -> Term {
        let k = args.len() / 2;
        apps(
            Term::Def(self.go),
            explicit(args[..k].iter().cloned())
                .into_iter()
                .chain((0..self.n).map(|l| (var(ctx, self.depth + l), self.icits[l])))
                .chain(explicit(args[k..].iter().cloned())),
        )
    }

    /// Decision `i`'s "yes" branch.
    fn yes(&self, i: usize) -> Term {
        lam("h", self.call(self.at(i) + 1, &self.steps[i].yes))
    }

    /// Whether decision `i`'s "no" branch is a leaf, the last.
    fn last_after(&self, i: usize) -> bool {
        i + 1 == self.steps.len()
    }

    /// Decision `i`'s "no" branch: the next decision, or the last leaf.
    fn no(&self, p: &Prelude, theorem: bool, i: usize) -> Term {
        let body = if self.last_after(i) {
            self.call(self.at(i) + 1, &self.last)
        } else {
            self.elim(p, theorem, i + 1)
        };
        lam("r", body)
    }

    /// Decision `i` and those after it.
    ///
    /// Depth: one frame for each part of the measure, as written.
    fn elim(&self, p: &Prelude, theorem: bool, i: usize) -> Term {
        apps(
            Term::Def(if theorem { p.elim_proof } else { p.elim }),
            self.implicits(i).into_iter().chain(explicit([
                self.steps[i].dec.clone(),
                self.yes(i),
                self.no(p, theorem, i),
            ])),
        )
    }
}

impl Plan {
    /// `%rec` in `f.%go` taken apart ([`LexParts`]), given the fuels'
    /// predecessors `k…` and `h…: m x < Succ k` for each part (terms in a
    /// context of `depth` variables, where the `x`s are at `level`).
    /// Decision `i` asks whether `m_i y < m_i x`. If so, fuel `i` goes down,
    /// those before it stay (the parts did: `p` and the "no"s before it say
    /// so), and those after start again from `m_j y`. If no decision says
    /// so, the last part got smaller, and so does its fuel.
    fn lex_parts(
        &self,
        g: &Ev,
        go: DefId,
        depth: usize,
        fuels: &[Term],
        hyps: &[Term],
        level: &dyn Fn(usize) -> usize,
    ) -> Result<LexParts> {
        let (n, k) = (self.n(), self.parts());
        let inner = depth + n + 1;
        let ys = |l: usize| depth + l;
        let up = |t: &Term, ctx: usize| t.shift(g, ctx - depth, 0);
        // The relation for parts `j…`, in a context of `ctx` variables under
        // the "no"s before decision `j` (`r_i` at `inner + i`).
        let lex_from = |j: usize, ctx: usize| -> Result<Term> {
            let mut proof = var(ctx, depth + n);
            for i in 0..j {
                let mut args = self.parts_at(g, i, ctx, &ys)?;
                args.extend(self.parts_at(g, i, ctx, level)?);
                args.extend([proof, var(ctx, inner + i)]);
                proof = apps(Term::Def(self.p.lex_rest(k - i)), explicit(args));
            }
            Ok(proof)
        };
        // `lemma` on parts `j…`, from decision `j`'s "no".
        let after_no =
            |j: usize, ctx: usize, lemma: DefId, fuel: Term, hyp: Term| -> Result<Term> {
                let mut args = self.parts_at(g, j, ctx, &ys)?;
                args.extend(self.parts_at(g, j, ctx, level)?);
                args.extend([fuel, lex_from(j, ctx)?, var(ctx, inner + j), hyp]);
                Ok(apps(Term::Def(lemma), explicit(args)))
            };
        // The leaf where part `i` went down, in a context of `ctx`.
        let leaf = |i: usize, ctx: usize| -> Result<Vec<Term>> {
            let mut args = Vec::new();
            let mut proofs = Vec::new();
            for j in 0..k {
                let (kj, hj) = (up(&fuels[j], ctx)?, up(&hyps[j], ctx)?);
                let mjy = self.part_at(g, j, ctx, &ys)?;
                if j < i {
                    let kept = self.p.succ(kj);
                    let lemma = self.p.lex_keeps_first(k - j);
                    proofs.push(after_no(j, ctx, lemma, kept.clone(), hj)?);
                    args.push(kept);
                } else if j == i && i == k - 1 {
                    proofs.push(after_no(
                        j - 1,
                        ctx,
                        self.p.lex_second_less,
                        kj.clone(),
                        hj,
                    )?);
                    args.push(kj);
                } else if j == i {
                    proofs.push(apps(
                        Term::Def(self.p.le_trans),
                        explicit([
                            self.p.succ(mjy),
                            self.part_at(g, j, ctx, level)?,
                            kj.clone(),
                            var(ctx, inner + i),
                            hj,
                        ]),
                    ));
                    args.push(kj);
                } else {
                    args.push(self.p.succ(mjy.clone()));
                    proofs.push(Term::app(Term::Def(self.p.le_refl), mjy));
                }
            }
            args.extend(proofs);
            Ok(args)
        };
        let mut steps = Vec::new();
        for i in 0..k - 1 {
            let ctx = inner + i;
            let (miy, mix) = (
                self.part_at(g, i, ctx, &ys)?,
                self.part_at(g, i, ctx, level)?,
            );
            steps.push(LexStep {
                prop: self.p.less(miy.clone(), mix.clone()),
                result: self.result_at(g, ctx, &ys)?,
                dec: apps(Term::Def(self.p.dec_less), explicit([miy, mix])),
                yes: leaf(i, ctx + 1)?,
            });
        }
        Ok(LexParts {
            go,
            depth,
            n,
            icits: self.tel.iter().map(|b| b.icit).collect(),
            steps,
            last: leaf(k - 1, inner + k - 1)?,
        })
    }

    /// `%rec` in `f.%go` for a lexicographic measure: `y… p =>
    /// Decidable.elim (m1 y < m1 x) yes no`, from [`Plan::lex_parts`].
    fn lex_rec_lam(&self, parts: &LexParts) -> Term {
        let mut names = self.lam_names();
        names.push((PROOF.into(), Icit::Auto));
        lams(&names, parts.elim(&self.p, self.theorem, 0))
    }
}

impl Elaborator {
    /// `f.%go` for a measure of `k` parts: `(k1 … kk: Nat) -> (x…) -> m1 x
    /// < k1 -> … -> mk x < kk -> B`. `Zero` for any fuel is impossible; with
    /// all `Succ`, it's `f.%step` with `%rec` from [`Plan::lex_parts`].
    fn lex_go(&mut self, plan: &Plan, step: DefId) -> Result<DefId> {
        let g = &self.ev();
        let (n, s, k) = (plan.n(), plan.header, plan.parts());
        // Fuels at 0…k-1, x… at k…k+n-1, then the h's.
        let x = |l: usize| k + l;
        let nat = Term::data(plan.p.nat, Vec::new());
        let mut binders: Vec<Binder> = (0..k)
            .map(|i| Binder {
                name: format!("k{}", i + 1).into(),
                icit: Icit::Explicit,
                ty: nat.clone(),
            })
            .collect();
        binders.extend(plan.binders(g, k)?);
        for i in 0..k {
            let at = k + n + i;
            binders.push(Binder {
                name: format!("h{}", i + 1).into(),
                icit: Icit::Explicit,
                ty: plan.p.less(plan.part_at(g, i, at, &x)?, var(at, i)),
            });
        }
        let ty = pis(&binders, plan.result_at(g, 2 * k + n, &x)?);
        let name: Name = format!("{}.%go", plan.name).into();
        let go = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            plan.theorem,
            false,
            plan.span,
        )?;
        let g = &self.ev();
        // All fuels `Succ`, their predecessors at 2k+n….
        let depth = 3 * k + n;
        let fuels: Vec<Term> = (0..k).map(|i| var(depth, 2 * k + n + i)).collect();
        let hyps: Vec<Term> = (0..k).map(|i| var(depth, k + n + i)).collect();
        let parts = plan.lex_parts(g, go, depth, &fuels, &hyps, &x)?;
        let rec = plan.lex_rec_lam(&parts);
        let mut tree = apps(
            Term::Def(step),
            plan.args(depth, &x, 0..s)
                .into_iter()
                .chain([(rec, Icit::Explicit)])
                .chain(plan.args(depth, &x, s..n)),
        );
        // Fuel `i` is `Zero`: `h_i: m_i x < 0` is `False = True`.
        for i in (0..k).rev() {
            let at = 2 * k + n + i;
            let zero = plan.absurd(plan.result_at(g, at, &x)?, var(at, k + n + i));
            tree = nat_case(plan, at, i, zero, &format!("k{}", i + 1), tree);
        }
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        kernel::define_group(&mut self.kernel, &self.tables, &[(go, lams(&names, tree))])?;
        Ok(go)
    }

    /// `f.%irrel` for a measure of `k` parts: `go k… x… h… = go j… x… g…`,
    /// by induction on the fuels: both sides take the same branches of the
    /// same decisions (`Decidable.elimCong`), and each leaf is this lemma
    /// again on smaller fuels.
    fn lex_irrel(&mut self, plan: &Plan, go: DefId, respects: DefId) -> Result<DefId> {
        let g = &self.ev();
        let (n, s, k) = (plan.n(), plan.header, plan.parts());
        // k… at 0…k-1, j… at k…2k-1, x… at 2k…, then h… and g…: fuel `i`'s
        // proof at 2k + n + i.
        let x = |l: usize| 2 * k + l;
        let fuel_name = |i: usize| -> Name {
            if i < k {
                format!("k{}", i + 1).into()
            } else {
                format!("j{}", i - k + 1).into()
            }
        };
        let hyp_name = |i: usize| -> Name {
            if i < k {
                format!("h{}", i + 1).into()
            } else {
                format!("g{}", i - k + 1).into()
            }
        };
        let nat = Term::data(plan.p.nat, Vec::new());
        let mut binders: Vec<Binder> = (0..2 * k)
            .map(|i| Binder {
                name: fuel_name(i),
                icit: Icit::Explicit,
                ty: nat.clone(),
            })
            .collect();
        binders.extend(plan.binders(g, 2 * k)?);
        for i in 0..2 * k {
            let at = 2 * k + n + i;
            binders.push(Binder {
                name: hyp_name(i),
                icit: Icit::Explicit,
                ty: plan.p.less(plan.part_at(g, i % k, at, &x)?, var(at, i)),
            });
        }
        let goal = |depth: usize| -> Term {
            let call = |side: usize| {
                let fuels = (0..k).map(|i| var(depth, side + i));
                let hyps = (0..k).map(|i| var(depth, 2 * k + n + side + i));
                apps(
                    Term::Def(go),
                    explicit(fuels)
                        .into_iter()
                        .chain(plan.args(depth, &x, 0..n))
                        .chain(explicit(hyps)),
                )
            };
            Term::Eq(None, Rc::new(call(0)), Rc::new(call(k)))
        };
        let ty = pis(&binders, goal(4 * k + n));
        let name: Name = format!("{}.%irrel", plan.name).into();
        let irrel = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            true,
            false,
            plan.span,
        )?;
        let g = &self.ev();
        // The fuels' predecessors at 4k + n + i.
        let depth = 6 * k + n;
        let side = |from: usize| -> Result<LexParts> {
            let fuels: Vec<Term> = (0..k).map(|i| var(depth, 4 * k + n + from + i)).collect();
            let hyps: Vec<Term> = (0..k).map(|i| var(depth, 2 * k + n + from + i)).collect();
            plan.lex_parts(g, go, depth, &fuels, &hyps, &x)
        };
        let (pk, pj) = (side(0)?, side(k)?);
        // `irrel` on two leaves' arguments, in a context of `ctx`.
        let leaf = |ctx: usize, kargs: &[Term], jargs: &[Term]| {
            apps(
                Term::Def(irrel),
                explicit(kargs[..k].iter().chain(&jargs[..k]).cloned())
                    .into_iter()
                    .chain(plan.args(ctx, &|l| depth + l, 0..n))
                    .chain(explicit(kargs[k..].iter().chain(&jargs[k..]).cloned())),
            )
        };
        // Decision `i` and those after it, on both sides.
        let mut cong = None;
        for i in (0..k - 1).rev() {
            let inside = pk.at(i) + 1;
            let no = match cong.take() {
                Some(next) => next,
                None => leaf(inside, &pk.last, &pj.last),
            };
            cong = Some(apps(
                Term::Def(plan.p.elim_cong),
                pk.implicits(i).into_iter().chain(explicit([
                    pk.steps[i].dec.clone(),
                    pk.yes(i),
                    pj.yes(i),
                    pk.no(&plan.p, plan.theorem, i),
                    pj.no(&plan.p, plan.theorem, i),
                    lam("h", leaf(inside, &pk.steps[i].yes, &pj.steps[i].yes)),
                    lam("r", no),
                ])),
            ));
        }
        let cong = cong.ok_or_else(|| internal_error("a lexicographic measure of one part"))?;
        let e = {
            let mut names = plan.lam_names();
            names.push(("p".into(), Icit::Explicit));
            lams(&names, cong)
        };
        let mut tree = apps(
            Term::Def(respects),
            plan.args(depth, &x, 0..s)
                .into_iter()
                .chain(explicit([plan.lex_rec_lam(&pk), plan.lex_rec_lam(&pj), e]))
                .chain(plan.args(depth, &x, s..n)),
        );
        // Cases on each fuel in turn; a `Zero` contradicts its proof.
        for i in (0..2 * k).rev() {
            let at = 4 * k + n + i;
            let zero = plan_exfalso(plan, goal(at), var(at, 2 * k + n + i));
            tree = nat_case(plan, at, i, zero, &fuel_name(i), tree);
        }
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        kernel::define_group(
            &mut self.kernel,
            &self.tables,
            &[(irrel, lams(&names, tree))],
        )?;
        Ok(irrel)
    }
}

/// For `f.unfold` with a lexicographic measure: `%rec` as `f`'s unfolding
/// has it (fuels `m_i x`), and `e`, the proof that it agrees with `y… => f
/// y…`: whichever branches the decisions take, it's `go` on other fuels,
/// which `f.%irrel` equates with `f y…`'s own.
fn lex_unfold_parts(plan: &Plan, g: &Ev, go: DefId, irrel: DefId) -> Result<(Term, Term)> {
    let (n, k) = (plan.n(), plan.parts());
    let id = |l: usize| l;
    let mx = plan.parts_at(g, 0, n, &id)?;
    let refls: Vec<Term> = mx
        .iter()
        .map(|m| Term::app(Term::Def(plan.p.le_refl), m.clone()))
        .collect();
    let parts = plan.lex_parts(g, go, n, &mx, &refls, &id)?;
    let r_go = plan.lex_rec_lam(&parts);
    let ys = |l: usize| n + l;
    // `irrel` from a leaf's arguments to `f y…`'s, in a context of `ctx`.
    let leaf = |ctx: usize, args: &[Term]| -> Result<Term> {
        let my = plan.parts_at(g, 0, ctx, &ys)?;
        Ok(apps(
            Term::Def(irrel),
            explicit(
                args[..k]
                    .iter()
                    .cloned()
                    .chain(my.iter().map(|m| plan.p.succ(m.clone()))),
            )
            .into_iter()
            .chain(plan.args(ctx, &ys, 0..n))
            .chain(explicit(
                args[k..].iter().cloned().chain(
                    my.iter()
                        .map(|m| Term::app(Term::Def(plan.p.le_refl), m.clone())),
                ),
            )),
        ))
    };
    let mut proof = None;
    for i in (0..k - 1).rev() {
        let (at, inside) = (parts.at(i), parts.at(i) + 1);
        let no = match proof.take() {
            Some(next) => next,
            None => leaf(inside, &parts.last)?,
        };
        let f_y = apps(Term::Def(plan.f), plan.args(at, &ys, 0..n));
        proof = Some(apps(
            Term::Def(plan.p.elim_eq),
            parts.implicits(i).into_iter().chain(explicit([
                parts.steps[i].dec.clone(),
                parts.yes(i),
                parts.no(&plan.p, plan.theorem, i),
                f_y,
                lam("h", leaf(inside, &parts.steps[i].yes)?),
                lam("r", no),
            ])),
        ));
    }
    let proof = proof.ok_or_else(|| internal_error("a lexicographic measure of one part"))?;
    let mut names = plan.lam_names();
    names.push(("p".into(), Icit::Explicit));
    Ok((r_go, lams(&names, proof)))
}

/// The left side of obligation `new < old` as the call wrote it, folded:
/// reading the goal's own arguments instead of the solved metavariable
/// keeps `n / 2` from showing as its unfolding, `Nat.divFuel n n 2`.
fn folded_new_measure(cx: &Ctx, goal: &Value, less: DefId) -> Option<Value> {
    folded_measures(cx, goal, less).map(|(new, _)| new)
}

/// Both sides of obligation `new < old` as the call wrote them.
fn folded_measures(cx: &Ctx, goal: &Value, less: DefId) -> Option<(Value, Value)> {
    let goal = stitchwort_core::value::force_solved(&cx.g(), goal.clone()).ok()?;
    let spine = match &goal {
        Value::Call(id, spine, _) | Value::Neutral(Head::Def(id), spine) if *id == less => spine,
        _ => return None,
    };
    match &spine[..] {
        [Elim::App(new, _), Elim::App(old, _)] => Some((new.clone(), old.clone())),
        _ => None,
    }
}
