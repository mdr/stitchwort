//! Functional induction, `f.induct` (docs/proposals/function-equations.md
//! §5, stage 2a; D2181): for a recursive definition, structural or
//! `decreasing`, one theorem in the unfolding form,
//!
//! ```text
//! Garden.fill.induct (garden: Garden) (plant: Char)
//!     (motive: (stack: List Position) → (visited: Set Position) → (members: List Position) → (result: List Position) → Prop)
//!     (eq1: (visited: Set Position) → (members: List Position) → motive Nil visited members members)
//!     (eq2IfTrueIfTrue: (position: Position) → (rest: List Position) → … →
//!        (fresh: visited.contains position = False) → (grows: …) →
//!        (ih: motive (… ++ rest) (visited.insert position) (Cons position members) (Garden.fill garden plant …)) →
//!        motive (Cons position rest) visited members (Garden.fill garden plant …))
//!     …:
//!     (stack: List Position) → (visited: Set Position) → (members: List Position) →
//!     motive stack visited members (Garden.fill garden plant stack visited members)
//! ```
//!
//! **Its cases** are the definition's equations' (§3.1): one for each arm
//! with no split below it and one for each branch, named after the
//! equation (`f.eq2.ifTrue.ifFalse` is case `eq2IfTrueIfFalse`), with the
//! equation's variables and hypotheses in its order, then one induction
//! hypothesis per distinct recursive call made on the way to it: those in
//! the scrutinees and conditions of the splits it is below, in the order
//! the splits happen, then those in its right side (an inner call before
//! the call it is an argument of), a statement already listed not listed
//! again (SW-5170, as Lean's `f.induct`), and the motive at the left side's
//! arguments and the right side: the unfolding form, so no case rewrites
//! with an equation. The **fixed prefix** (the leading parameters every
//! recursive call passes on unchanged) is taken once and isn't the
//! motive's.
//!
//! **A guarded arm that a later arm partly overlaps** (G1, D3697) adds no
//! case: the later arm's case takes the hypothesis its equation does, that
//! wherever the guarded arm's patterns match, its condition is false
//! (`notArm2: ∀ closer after1 => after = [closer, ..after1] → ¬(…)`), one
//! per such guarded arm, as Lean's `f.induct` does.
//!
//! **A call inside a lifted `match` that isn't in tail position** (G2,
//! docs/proposals/functional-induction.md) has its induction hypothesis
//! under the alternative it is in: quantified over the alternative's
//! variables, with its equation `e = C fields` as a premise.
//!
//! **Its proof** is a kernel term, checked like any theorem. A case tree
//! that is the definition's own (its `f.%step`'s for `decreasing`) on the
//! parameters; at each leaf, the arm's variables read off it, and below,
//! one split per `if` or lifted `match` the arm's branches go through:
//! `Bool.inspect` for a `Bool` `if` (and for `if h: b = X`, whose `else` is
//! the other equation, D2186), `Decidable.elimProof` for any other `if h:`,
//! and for a lifted `match` a hidden lemma `f.induct.%splitN` that splits
//! the scrutinee's type, each case with the equation `e = C fields`. At
//! each branch, the case applied (its induction hypotheses are recursive
//! calls of `f.induct` itself) and carried to `motive … (f lhs)` along the
//! branch's equation by `J`. Structural recursion is checked by the
//! kernel's termination check as `f`'s was; a `decreasing` definition's
//! `f.induct` recurses on the same measure, through `decreasing.rs`
//! (`Elaborator::decreasing_theorem`), each call with the decrease proof
//! `f`'s own call was made with (kept by [`Def::mark_rec`]). Where that
//! check refuses a structural one, the parts a lifted `match` binds are
//! proved by theorems of their own (`parts.rs`), and failing that too, a
//! call on a number literal says the variable that is it (`by_name.rs`).
//!
//! **A lifted `match`** is split as far as its alternatives' patterns go:
//! the scrutinee by its type's lemma, then, below each
//! constructor, the first field where the first alternative that agrees
//! with the splits so far has a constructor, and so on; a number literal is
//! `Zero` or `Succ` of the one before it. Where that alternative's
//! constructors are all split, it takes the place: its variables are the
//! values there, its equation `e = pattern` is built from the splits' by
//! `J`, and each hypothesis that an earlier alternative `p` didn't match
//! (`(vars) → v = p → Void`, about the scrutinee for a catch-all, about a
//! variable for an alternative that overlaps an earlier one) is proved
//! where the value there and `p` differ in a constructor.
//!
//! **A guarded alternative of a lifted `match`** (SW-5492) has its `Bool`
//! condition `c` split where its pattern's constructors are all split, by
//! `Bool.inspect`: where `c = True` it takes the place, that being its
//! `guard`; where `c = False` the alternatives after it do, as far as
//! their patterns go. A later alternative's hypothesis about it ends `c =
//! False` at the hypothesis's variables (`(vars) → v = p → c = False`, or
//! just `c = False` where its pattern is the guarded one's): where the
//! value differs from `p` in a constructor, from `Void`; where `p`
//! matches it, from the split's fact, carried along the equation by `J`
//! with the variables read off by hidden projections (`%fieldN`), as for
//! an arm. A condition written as a proposition isn't split (not made).
//!
//! **A `match` on several expressions** (`match e1, e2 with`, SW-5171) is
//! split one expression at a time, as if they were the fields of one value:
//! below each constructor, the next expression or field the first agreeing
//! alternative has a constructor at. Its case takes its equation's premises
//! unchanged (SW-1074): an alternative with a pattern, `(e1, e2) = (p1,
//! p2)`, built by one `J` per expression split from their equations `ek =
//! vk`; one of catch-alls, `(vars) → e1 = p1 → e2 ≠ p2` for each earlier
//! alternative, proved from the equation of an expression whose value
//! differs from its pattern in a constructor.
//!
//! An overlap hypothesis is proved at each leaf of the later arm: where
//! the values there and the earlier pattern differ in a constructor, by a
//! hidden definition that tells them apart (`%apartN`); where the earlier
//! arm's patterns match them, its guard was tested above and failed, and
//! along the hypothesis's equations by `J` (its variables read off the
//! values by hidden projections, `%fieldN`) the guard there is the one the
//! split refuted.
//!
//! **Not made** (recorded with the reason, `E-NO-EQUATION` when named): a
//! definition one of whose cases has no equation, or takes an overlap
//! hypothesis the proof can't establish (an earlier pattern on an indexed
//! family, where the values don't differ in a constructor or a number, as two
//! characters do in their codes); a
//! recursive call whose arguments depend on a binder it is under (a lambda
//! passed to `List.map`, §5.1), or, inside a lifted `match` on an indexed
//! family that isn't in tail position, on what that `match` binds (the
//! premise would be an equation between two indices); a lifted `match` whose
//! patterns aren't constructors, variables and number literals up to 64,
//! or on an indexed type; a definition whose only recursive calls are in a
//! split's scrutinee or condition, under a binder their arguments depend
//! on (such a premise adds no hypothesis, rather than refuse a principle
//! whose other cases are stated). Mutual groups get none (D2181).

use super::*;
use stitchwort_core::Ev;
use stitchwort_core::ProofMark;
use stitchwort_core::unify_index::{Outcome, Scope, unify};

mod by_name;
mod parts;

/// How the hypotheses of `f.induct`'s cases are proved.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Calls {
    /// By `f.induct`'s own calls, at the arguments the hypotheses state.
    Plain,
    /// One about what a lifted `match` binds by a theorem of its own, which
    /// splits what the `match` does (`parts.rs`).
    Parts,
    /// As [`Calls::Parts`], and the calls say the variable that an arm has
    /// matched to a number literal, not the number (`by_name.rs`).
    ByName,
}

/// One recursive call in a case's right side: `f`'s arguments, and the
/// decrease proof it was made with (`decreasing`). A call inside a lifted
/// `match` that isn't in tail position (G2) is under that `match`'s
/// alternative: `under` are its pattern variables and its equation
/// `e = C fields` (each binder's type at the case's depth plus the binders
/// before it), and `args` are at the case's depth plus `under.len()`.
struct Ih {
    under: Vec<(Name, Icit, Term)>,
    args: Vec<(Term, Icit)>,
    proof: Option<Term>,
    /// The theorem that proves it, where `f.induct`'s own call under the
    /// binders isn't seen to terminate (`parts.rs`).
    part: Option<DefId>,
}

/// One case of `f.induct`: a branch below row `row`, or the row itself.
struct Case {
    row: usize,
    name: Name,
    eq: DefId,
    /// How many of `binders` are the row's: its variables (`nvars`), then
    /// its overlap hypotheses (each, how many variables it takes and the
    /// position of the row variable each of its equations is about).
    tk: usize,
    nvars: usize,
    hyps: Vec<HypProof>,
    binders: Vec<(Name, Icit, Term)>,
    steps: Vec<Step>,
    choices: Vec<usize>,
    /// `f`'s arguments on the left side, at depth `tk`.
    lhs: Vec<(Term, Icit)>,
    /// The right side and the recursive calls in it, at `binders.len()`.
    rhs: Term,
    ihs: Vec<Ih>,
}

/// What each of `f`'s parameters is in `f.induct`.
#[derive(Clone)]
enum Role {
    /// The fixed prefix: at this level, before the motive.
    Fixed(usize),
    /// The motive's: the `j`th of them, after the cases.
    Other(usize),
    /// An implicit row of abilities or divergence: `Empty`, `Total` (the
    /// equations are at the empty row).
    Special(Term),
}

/// The layout of `f.induct`'s parameters: the fixed ones, the motive, the
/// cases, the others, and for `decreasing`, `%rec` after them.
struct Layout {
    roles: Vec<Role>,
    fixed: usize,
    cases: usize,
    others: usize,
    decreasing: bool,
    calls: Calls,
}

impl Layout {
    fn motive(&self) -> usize {
        self.fixed
    }

    fn case(&self, c: usize) -> usize {
        self.fixed + 1 + c
    }

    /// The parameters of `f.induct`.
    fn params(&self) -> usize {
        self.fixed + 1 + self.cases + self.others
    }

    /// The proof's context before the case tree's fields: the parameters,
    /// and `%rec` for `decreasing`.
    fn prefix(&self) -> usize {
        self.params() + usize::from(self.decreasing)
    }

    /// `f`'s parameter `i` as a term at `depth` (in a context whose first
    /// levels are the parameters'), or its special value.
    fn param(&self, i: usize, depth: usize) -> Term {
        match &self.roles[i] {
            Role::Fixed(l) => Term::Var(depth - 1 - l),
            Role::Other(j) => Term::Var(depth - 1 - (self.fixed + 1 + self.cases + j)),
            Role::Special(t) => t.clone(),
        }
    }
}

/// The name of the case for the equation `suffix`: `eq2.ifTrue.ifFalse` is
/// `eq2IfTrueIfFalse`.
fn case_name(suffix: &str) -> String {
    let mut out = String::new();
    for (i, part) in suffix.split('.').enumerate() {
        if i == 0 {
            out.push_str(part);
        } else {
            let mut cs = part.chars();
            if let Some(c) = cs.next() {
                out.extend(c.to_uppercase());
                out.push_str(cs.as_str());
            }
        }
    }
    out
}

/// Whether `h`, one of `f`'s own helpers (`f.%match1`, `f.go`), calls `f`,
/// itself or through another.
fn helper_calls(g: &Ev, f: DefId, h: DefId, seen: &mut Vec<DefId>) -> bool {
    if seen.contains(&h) {
        return false;
    }
    seen.push(h);
    let prefix = format!("{}.", g.def(f).name());
    if !g.def(h).name().starts_with(&prefix) {
        return false;
    }
    let Some(body) = g.def(h).body().cloned() else {
        return false;
    };
    body.subterms().any(|(t, _)| match t {
        Term::Def(x) if *x == f => true,
        Term::Def(x) if *x != h => helper_calls(g, f, *x, seen),
        _ => false,
    })
}

/// Whether `f`'s tree calls `f`, directly or through its own helpers.
fn recursive(g: &Ev, d: &Def) -> bool {
    if matches!(d.kind, Kind::Decreasing { .. }) {
        return true;
    }
    let mut seen = Vec::new();
    d.tree.subterms().any(|(t, _)| match t {
        Term::Def(x) if *x == d.f => true,
        Term::Def(x) => helper_calls(g, d.f, *x, &mut seen),
        _ => false,
    })
}

/// Whether `f`'s body calls `f`, directly or through its own helpers. A
/// `decreasing` definition's recursion is in its run body, without the fuel
/// its checked body recurses on.
pub(super) fn calls_itself(g: &Ev, f: DefId) -> bool {
    let d = g.def(f);
    [d.body(), d.run_body()].into_iter().flatten().any(|body| {
        let mut seen = Vec::new();
        body.subterms().any(|(t, _)| match t {
            Term::Def(x) if *x == f => true,
            Term::Def(x) => helper_calls(g, f, *x, &mut seen),
            _ => false,
        })
    })
}

/// Records why `f.induct` isn't made when `f`'s equations aren't (`why`),
/// if `f` calls itself. A theorem or instance gets no row: `no_equation`
/// answers a use of its `induct` from the definition's flag, and a row would
/// make its proof (which may call the theorem) part of its namespace's
/// interface.
pub(super) fn no_equations(e: &mut Elaborator, f: DefId, kind: Kind, why: &str) {
    if e.kernel.def(f).theorem() || e.kernel.def(f).instance() {
        return;
    }
    let g = &e.ev();
    let calls = match kind {
        Kind::Decreasing { .. } => true,
        _ => calls_itself(g, f),
    };
    if calls {
        e.tables.equation_skips.push((
            f,
            "induct".to_string(),
            format!(
                "no equations are generated for it, so `f.induct` isn't generated either: {why}"
            ),
        ));
    }
}

/// The recursive calls in `t` (at `depth`, under `under` binders of its
/// own), innermost first, as terms at `depth - under`; `walking` are the
/// helpers whose case trees this is inside (G2).
fn calls(
    g: &Ev,
    d: &Def,
    t: &Term,
    (depth, under): (usize, usize),
    walking: &[DefId],
    out: &mut Vec<Ih>,
) -> R<()> {
    g.machine.budget.nesting("equation compiler")?;
    let n = d.binders.len();
    let decreasing = matches!(d.kind, Kind::Decreasing { .. });
    let (head, args) = spine_icit(t);
    // Out from under the binders, if the term doesn't mention them.
    let lower = |t: &Term| -> R<Term> {
        let top = depth - under;
        remap(g, t, depth, top, &|l| {
            (l < top).then(|| Term::Var(top - 1 - l))
        })?
        .ok_or_else(|| {
            Stop::Skip(
                "a recursive call's arguments depend on a binder it is under (a function passed \
                 to another, as to `List.map`): it would need an induction hypothesis for every \
                 value of it, which isn't made"
                    .into(),
            )
        })
    };
    match head {
        Term::Def(x) if *x == d.f => {
            let arity = n + usize::from(decreasing);
            if args.len() != arity {
                return skip(format!(
                    "`{}` is used other than called with all its arguments",
                    d.display
                ));
            }
            for (a, _) in &args[..n] {
                calls(g, d, a, (depth, under), walking, out)?;
            }
            let mut ys = Vec::new();
            for (a, icit) in &args[..n] {
                ys.push((unmark(g, d, &lower(a)?)?, *icit));
            }
            let proof = match decreasing {
                true => Some(unmark(g, d, &lower(&args[n].0)?)?),
                false => None,
            };
            out.push(Ih {
                under: Vec::new(),
                args: ys,
                proof,
                part: None,
            });
            return Ok(());
        }
        // A `decreasing` definition's helper calls `%rec`, passed to it.
        Term::Def(x)
            if own_helper(g, d, *x)
                && ((!decreasing && helper_calls(g, d.f, *x, &mut Vec::new()))
                    || (decreasing && args.iter().any(|(a, _)| rec_lambda(d, a)))) =>
        {
            for (a, _) in &args {
                // `decreasing`'s `%rec`, passed on to the helper: its calls
                // are the helper's, below.
                if !(decreasing && rec_lambda(d, a)) {
                    calls(g, d, a, (depth, under), walking, out)?;
                }
            }
            let mut vals = Vec::new();
            for (a, _) in &args {
                vals.push((lower(a)?, depth - under));
            }
            return helper_calls_under(g, d, *x, vals, depth - under, walking, out);
        }
        _ => {}
    }
    if !args.is_empty() {
        calls(g, d, head, (depth, under), walking, out)?;
        for (a, _) in &args {
            calls(g, d, a, (depth, under), walking, out)?;
        }
        return Ok(());
    }
    match t {
        Term::Lam(_, _, b, _) => calls(g, d, b, (depth + 1, under + 1), walking, out),
        Term::Pi(_, _, a, b, _) => {
            calls(g, d, a, (depth, under), walking, out)?;
            calls(g, d, b, (depth + 1, under + 1), walking, out)
        }
        Term::Let(_, a, v, b, _, _) => {
            calls(g, d, a, (depth, under), walking, out)?;
            calls(g, d, v, (depth, under), walking, out)?;
            calls(g, d, b, (depth + 1, under + 1), walking, out)
        }
        Term::Loc(_, inner) => calls(g, d, inner, (depth, under), walking, out),
        Term::Ann(a, b) => {
            calls(g, d, a, (depth, under), walking, out)?;
            calls(g, d, b, (depth, under), walking, out)
        }
        Term::Ctor(_, _, xs) | Term::Data(_, xs) | Term::Quot(_, xs, _, _) => {
            for x in xs {
                calls(g, d, x, (depth, under), walking, out)?;
            }
            Ok(())
        }
        Term::Eq(ty, a, b) => {
            if let Some(ty) = ty {
                calls(g, d, ty, (depth, under), walking, out)?;
            }
            calls(g, d, a, (depth, under), walking, out)?;
            calls(g, d, b, (depth, under), walking, out)
        }
        Term::J(m, b, p, _) => {
            calls(g, d, m, (depth, under), walking, out)?;
            calls(g, d, b, (depth, under), walking, out)?;
            calls(g, d, p, (depth, under), walking, out)
        }
        Term::Proj(_, _, t) => calls(g, d, t, (depth, under), walking, out),
        Term::Case(..) | Term::NumCase(..) => {
            skip("a branch's right side is a case tree, which isn't followed")
        }
        _ => Ok(()),
    }
}

/// Whether `t` is `%rec` of a `decreasing` definition as the equations
/// have it, `(y… decreasing => f y… decreasing)` ([`Def::mark_rec`]).
fn rec_lambda(d: &Def, t: &Term) -> bool {
    let mut t = t.strip_loc();
    for _ in 0..=d.binders.len() {
        match t {
            Term::Lam(_, _, b, _) => t = b.strip_loc(),
            _ => return false,
        }
    }
    matches!(t.spine().0.strip_loc(), Term::Def(x) if *x == d.f)
}

/// Whether `t` calls `f`, directly or through its own helpers.
fn calls_f(g: &Ev, d: &Def, t: &Term) -> bool {
    let mut seen = Vec::new();
    t.subterms().any(|(t, _)| match t {
        Term::Def(x) if *x == d.f => true,
        Term::Def(x) => helper_calls(g, d.f, *x, &mut seen),
        _ => false,
    })
}

/// Whether `h` is one of `f`'s own helpers (`f.%match1`, `f.go`), by name.
fn own_helper(g: &Ev, d: &Def, h: DefId) -> bool {
    let prefix = format!("{}.", g.def(d.f).name());
    g.def(h).name().starts_with(&prefix)
}

/// G2: the recursive calls inside `h`, a lifted `match`'s helper (or a
/// local definition) of `f` called with `vals` (at `top`) where the call
/// isn't in tail position. Each gets an induction hypothesis under the
/// alternative it is in: quantified over the alternative's pattern
/// variables, with its equation `e = C fields` as a premise, one for each
/// split of the helper's case tree the alternative goes through. Its proof
/// is `f.induct`'s own call under those binders: for structural recursion
/// it uses neither; for `decreasing`, the call's decrease proof is the one
/// `f`'s call was made with, read in the alternative, where the split
/// variables are their patterns, and carried back along each premise to
/// the values the helper was called with ([`HelperWalk::carry`]).
#[allow(clippy::too_many_arguments)]
fn helper_calls_under(
    g: &Ev,
    d: &Def,
    h: DefId,
    vals: Vec<(Term, usize)>,
    top: usize,
    walking: &[DefId],
    out: &mut Vec<Ih>,
) -> R<()> {
    let name = g.def(h).name().to_string();
    let why = |what: &str| -> R<()> {
        skip(format!(
            "it calls itself inside `{name}`, a lifted `match` or local definition that isn't in \
             tail position, {what}: its induction hypothesis can't be stated"
        ))
    };
    if let Some(i) = walking.iter().position(|w| *w == h) {
        return why(&format!(
            "which calls itself through `{}`",
            g.def(walking[(i + 1) % walking.len()]).name()
        ));
    }
    let n_h = vals.len();
    let def = g.def(h);
    let Some(body) = def.body().cloned() else {
        return why("which has no body to read");
    };
    if body
        .subterms()
        .any(|(t, _)| matches!(t, Term::Def(x) if *x == h))
    {
        return why("which calls itself");
    }
    let (hb, _) = split_pis(def.ty(), Some(n_h));
    if def.arity() != n_h || hb.len() != n_h {
        return why("which isn't called with all its parameters");
    }
    let mut tys = Vec::new();
    for (p, b) in hb.iter().enumerate() {
        tys.push((instantiate(g, &b.ty, p, &vals[..p], top)?, top));
    }
    let mut tree: &Term = &body;
    for _ in 0..n_h {
        match tree.strip_loc() {
            Term::Lam(_, _, b, _) => tree = b,
            _ => return why("whose body isn't a function of its parameters"),
        }
    }
    // Each parameter that is a `match h: e`'s equation `e = x` about the
    // parameter `x`, by `x`: in an alternative it is the premise.
    let mut eqs: Vec<(usize, usize)> = Vec::new();
    for (p, b) in hb.iter().enumerate() {
        if let Term::Eq(_, _, r) = b.ty.strip_loc()
            && let Term::Var(i) = r.strip_loc()
            && *i < p
        {
            eqs.push((p - 1 - i, p));
        }
    }
    // `decreasing`: `%rec`'s parameter and its decrease condition, a term
    // under the parameters before it and the call's arguments.
    let n = d.binders.len();
    let mut rec = None;
    if let Some(r) = (0..n_h).find(|&l| rec_lambda(d, &vals[l].0)) {
        let mut ty = hb[r].ty.strip_loc();
        for _ in 0..n {
            match ty {
                Term::Pi(_, _, _, b, _) => ty = b.strip_loc(),
                _ => return why("whose `%rec` isn't of the definition's type"),
            }
        }
        let Term::Pi(_, _, cond, _, _) = ty else {
            return why("whose `%rec` isn't of the definition's type");
        };
        rec = Some((r, (**cond).clone()));
    }
    let mut walking = walking.to_vec();
    walking.push(h);
    let mut walk = HelperWalk {
        g,
        d,
        why: &why,
        eqs: &eqs,
        rec,
        splits: Vec::new(),
        unstated: Vec::new(),
        walking: &walking,
        top,
        out,
    };
    walk.tree(tree, vals, tys, &mut Vec::new())
}

/// One split of a helper's case tree on the way to a call (G2): the
/// helper's variable split, the values before it, and the level of its
/// premise `e = pattern`.
struct Split {
    var: usize,
    before: Vec<(Term, usize)>,
    premise: usize,
}

/// The walk of a helper's case tree for [`helper_calls_under`].
struct HelperWalk<'a> {
    g: &'a Ev<'a>,
    d: &'a Def,
    why: &'a dyn Fn(&str) -> R<()>,
    eqs: &'a [(usize, usize)],
    /// `%rec`'s parameter and its decrease condition, for `decreasing`.
    rec: Option<(usize, Term)>,
    splits: Vec<Split>,
    /// Which binders are the fields of a split of an indexed family, which
    /// no premise is about.
    unstated: Vec<std::ops::Range<usize>>,
    walking: &'a [DefId],
    top: usize,
    out: &'a mut Vec<Ih>,
}

impl HelperWalk<'_> {
    /// Whether `body`, under `extra` binders more than `vals`, calls `f`
    /// (for `decreasing`, `%rec`).
    fn reaches_f(&self, vals: &[(Term, usize)], body: &Term, extra: usize) -> bool {
        let inner = vals.len() + extra;
        calls_f(self.g, self.d, body)
            || (0..vals.len())
                .any(|l| rec_lambda(self.d, &vals[l].0) && body.mentions(inner - 1 - l))
    }

    /// The values below a split of variable `var` whose premise is at level
    /// `premise`: `var` is the pattern (at `at`), and a `match h: e`'s
    /// equation about it is the premise.
    fn refine(
        &mut self,
        vals: &mut [(Term, usize)],
        var: usize,
        pattern: Term,
        at: usize,
        premise: usize,
    ) {
        self.splits.push(Split {
            var,
            before: vals.to_vec(),
            premise,
        });
        vals[var] = (pattern, at);
        for &(x, p) in self.eqs {
            if x == var {
                vals[p] = (Term::Var(0), premise + 1);
            }
        }
    }

    /// Below the splits of `binders` (at `top` plus those before each):
    /// `vals` and `tys` are the helper's variables' values and types there,
    /// each at the depth given.
    fn tree(
        &mut self,
        tree: &Term,
        vals: Vec<(Term, usize)>,
        tys: Vec<(Term, usize)>,
        binders: &mut Vec<(Name, Icit, Term)>,
    ) -> R<()> {
        let (g, d, why) = (self.g, self.d, self.why);
        g.machine.budget.nesting("equation compiler")?;
        let cd = self.top + binders.len();
        let unread = || why("whose case tree couldn't be read");
        match tree.strip_loc() {
            Term::Case(ix, data, branches) => {
                let Some(hl) = vals.len().checked_sub(1 + ix) else {
                    return unread();
                };
                let (v, vat) = &vals[hl];
                let (ty, tat) = &tys[hl];
                let ty = normal_at(g, *tat, ty)?;
                let Term::Data(dd, dargs) = ty.strip_loc() else {
                    return unread();
                };
                if dd != data {
                    return unread();
                }
                let decl = g.data(*data);
                let indexed = !decl.indices().is_empty();
                let np = decl.params().len();
                let dargs: Vec<Term> = (dargs.iter())
                    .map(|a| Ok(a.shift(g, cd - tat, 0)?))
                    .collect::<R<_>>()?;
                let dargs = &dargs[..np];
                let v = unmark(g, d, &v.shift(g, cd - vat, 0)?)?;
                for (c, br) in branches.iter().enumerate() {
                    let Some(body) = &br.body else { continue };
                    if !self.reaches_f(&vals, body, br.names.len()) {
                        continue;
                    }
                    let ctor = &decl.ctors()[c];
                    let m = ctor.fields.len();
                    let mark = binders.len();
                    let mut vals = vals.clone();
                    let mut tys = tys.clone();
                    for (f, (x, fty)) in ctor.fields.iter().enumerate() {
                        let to = cd + f;
                        let fty = remap(g, fty, np + f, to, &|l| {
                            Some(if l < np {
                                dargs[l].shift(g, f, 0).ok()?
                            } else {
                                Term::Var(to - 1 - (cd + l - np))
                            })
                        })?
                        .ok_or_else(|| {
                            Stop::Skip("a constructor's field type couldn't be read".into())
                        })?;
                        let x: Name = match br.names.get(f) {
                            Some(n) if !n.starts_with('%') => n.clone(),
                            _ => x.clone(),
                        };
                        binders.push((x, Icit::Explicit, fty.clone()));
                        tys.push((fty, to));
                        vals.push((Term::Var(0), to + 1));
                    }
                    let at = cd + m;
                    let pattern =
                        Term::ctor(*data, c, (0..m).map(|f| Term::Var(m - 1 - f)).collect());
                    // The pattern's type has other indices than the value's,
                    // so no equation says that they are equal. A call that
                    // needs none of the fields needs no premise.
                    if indexed {
                        vals[hl] = (pattern, at);
                        self.unstated.push(mark..mark + m);
                        let done = self.tree(body, vals, tys, binders);
                        self.unstated.pop();
                        done?;
                        binders.truncate(mark);
                        continue;
                    }
                    let dargs_at: Vec<Term> = (dargs.iter())
                        .map(|a| Ok(a.shift(g, m, 0)?))
                        .collect::<R<_>>()?;
                    let eq = Term::Eq(
                        Some(Rc::new(Term::data(*data, dargs_at))),
                        Rc::new(v.shift(g, m, 0)?),
                        Rc::new(pattern.clone()),
                    );
                    binders.push((format!("is{}", ctor.name).into(), Icit::Explicit, eq));
                    self.refine(&mut vals, hl, pattern, at, at);
                    let done = self.tree(body, vals, tys, binders);
                    self.splits.pop();
                    done?;
                    binders.truncate(mark);
                }
                Ok(())
            }
            // On numbers: an arm's premise is `e = k`; the default's has
            // none (that `e` is none of the arms' numbers isn't stated).
            Term::NumCase(ix, arms, default) => {
                let Some(hl) = vals.len().checked_sub(1 + ix) else {
                    return unread();
                };
                let Some(nat) = g.env.builtins().nat else {
                    return why("which splits a number before `Nat` is bound");
                };
                let (v, vat) = &vals[hl];
                let v = unmark(g, d, &v.shift(g, cd - vat, 0)?)?;
                for arm in arms.iter() {
                    if !self.reaches_f(&vals, &arm.body, 0) {
                        continue;
                    }
                    let k = Term::Nat(arm.value.clone());
                    let mark = binders.len();
                    binders.push((
                        format!("is{}", arm.value).into(),
                        Icit::Explicit,
                        Term::Eq(
                            Some(Rc::new(Term::data(nat, Vec::new()))),
                            Rc::new(v.clone()),
                            Rc::new(k.clone()),
                        ),
                    ));
                    let mut vals = vals.clone();
                    self.refine(&mut vals, hl, k, cd, cd);
                    let done = self.tree(&arm.body, vals, tys.clone(), binders);
                    self.splits.pop();
                    done?;
                    binders.truncate(mark);
                }
                if self.reaches_f(&vals, default, 0) {
                    self.tree(default, vals, tys, binders)?;
                }
                Ok(())
            }
            leaf => {
                let mut body = instantiate(g, leaf, vals.len(), &vals, cd)?;
                if matches!(d.kind, Kind::Decreasing { .. }) {
                    body = beta_rec(g, body)?;
                }
                let mut inner = Vec::new();
                calls(g, d, &body, (cd, 0), self.walking, &mut inner)?;
                for ih in inner {
                    let at = cd + ih.under.len();
                    let proof = match ih.proof {
                        Some(p) => Some(self.carry(p, &ih.args, at)?),
                        None => None,
                    };
                    let mut under = binders.clone();
                    under.extend(ih.under);
                    let ih = Ih {
                        under,
                        args: ih.args,
                        proof,
                        part: None,
                    };
                    match self.without_unstated(ih)? {
                        Some(ih) => self.out.push(ih),
                        None => {
                            return why(
                                "which splits an indexed family, and the call uses something \
                                 that it binds",
                            );
                        }
                    }
                }
                Ok(())
            }
        }
    }

    /// `ih` without the binders that no premise is about, or `None` where
    /// the call or a premise depends on one.
    fn without_unstated(&self, ih: Ih) -> R<Option<Ih>> {
        if self.unstated.is_empty() {
            return Ok(Some(ih));
        }
        let (g, top) = (self.g, self.top);
        let gone = |i: usize| self.unstated.iter().any(|r| r.contains(&i));
        // How many of the first `i` binders stay.
        let kept = |i: usize| (0..i).filter(|&j| !gone(j)).count();
        let all = ih.under.len();
        let moved = |t: &Term, i: usize| {
            let to = top + kept(i);
            remap(g, t, top + i, to, &|l| match l.checked_sub(top) {
                None => Some(Term::Var(to - 1 - l)),
                Some(j) if gone(j) => None,
                Some(j) => Some(Term::Var(to - 1 - (top + kept(j)))),
            })
        };
        let mut under = Vec::new();
        for (i, (x, icit, ty)) in ih.under.iter().enumerate() {
            if gone(i) {
                continue;
            }
            let Some(ty) = moved(ty, i)? else {
                return Ok(None);
            };
            under.push((x.clone(), *icit, ty));
        }
        let mut args = Vec::new();
        for (a, icit) in &ih.args {
            let Some(a) = moved(a, all)? else {
                return Ok(None);
            };
            args.push((a, *icit));
        }
        let proof = match &ih.proof {
            None => None,
            Some(p) => match moved(p, all)? {
                Some(p) => Some(p),
                None => return Ok(None),
            },
        };
        Ok(Some(Ih {
            under,
            args,
            proof,
            part: None,
        }))
    }

    /// A `decreasing` call's decrease proof `proof` (at `at`, the call's
    /// arguments `ys`), read where each split variable is its pattern:
    /// carried back along each split's premise `e = pattern`, innermost
    /// first, by `J`, to the condition at the values the helper was called
    /// with, which is what `f.induct`'s own `%rec` takes. A split of a
    /// variable the condition can't mention (after `%rec`) needs none.
    fn carry(&self, mut proof: Term, ys: &[(Term, Icit)], at: usize) -> R<Term> {
        let g = self.g;
        let Some((r, cond)) = &self.rec else {
            return Ok(proof);
        };
        let r = *r;
        let lam2 = |body: Term| {
            Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "e".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            )
        };
        for split in self.splits.iter().rev() {
            if split.var >= r {
                continue;
            }
            let to = at + 2;
            let mut env: Vec<(Term, usize)> = split.before[..r].to_vec();
            env[split.var] = (Term::Var(0), at + 1);
            env.extend(ys.iter().map(|(y, _)| (y.clone(), at)));
            let motive = unmark(g, self.d, &instantiate(g, cond, env.len(), &env, to)?)?;
            let (v, vat) = &split.before[split.var];
            let v = unmark(g, self.d, &v.shift(g, at - vat, 0)?)?;
            let premise = Term::Var(at - 1 - split.premise);
            // `pattern = e`, from the premise `e = pattern`.
            let back = Term::transport(
                lam2(Term::Eq(
                    None,
                    Rc::new(Term::Var(1)),
                    Rc::new(v.shift(g, 2, 0)?),
                )),
                Term::Refl,
                premise,
                ProofMark::Unknown,
            );
            proof = Term::transport(lam2(motive), proof, back, ProofMark::Unknown);
        }
        Ok(proof)
    }
}

/// `step` with the marks of [`Def::mark_rec`] dropped from the terms the
/// proof takes from it.
fn unmark_step(g: &Ev, d: &Def, step: Step) -> R<Step> {
    let all = |ts: Vec<(Term, Icit)>| -> R<Vec<(Term, Icit)>> {
        (ts.into_iter())
            .map(|(t, icit)| Ok((unmark(g, d, &t)?, icit)))
            .collect()
    };
    Ok(match step {
        Step::Ite {
            depth,
            head,
            args,
            yes,
        } => Step::Ite {
            depth,
            head,
            args: all(args)?,
            yes,
        },
        Step::Dec {
            depth,
            args,
            yes,
            uniq,
            normal,
            reads_hyp,
        } => Step::Dec {
            depth,
            args: all(args)?,
            yes,
            uniq,
            reads_hyp,
            normal: match normal {
                Some((t, x)) => Some((unmark(g, d, &t)?, x)),
                None => None,
            },
        },
        Step::Helper {
            depth,
            after,
            head,
            args,
            cols,
            col_tys,
            eq,
            hyp,
            alt_hyps,
            proof,
            result,
        } => Step::Helper {
            depth,
            after,
            head,
            args: all(args)?,
            cols,
            col_tys: (col_tys.iter())
                .map(|t| Ok(unmark(g, d, t)?))
                .collect::<R<_>>()?,
            eq,
            hyp,
            alt_hyps,
            proof,
            result,
        },
    })
}

/// The core's lemmas the proof splits with.
struct Splitters {
    inspect: DefId,
    elim_proof: DefId,
    elim_proof_icits: Vec<Icit>,
}

/// Where a case's variables go in a statement over `f.induct`'s: the ones
/// that are fixed parameters are those, and the others stand from level
/// `at` on, in their order.
struct Placed {
    /// The case's variables that are fixed parameters, with which.
    fixed_of: HashMap<usize, usize>,
    /// How many of the case's variables before each are kept.
    newpos: Vec<usize>,
    kept: usize,
    /// How many variables the case has.
    of: usize,
    at: usize,
}

impl Placed {
    fn new(lay: &Layout, case: &Case, at: usize) -> Placed {
        let mut fixed_of: HashMap<usize, usize> = HashMap::default();
        for (i, (t, _)) in case.lhs.iter().enumerate() {
            if let (Role::Fixed(f), Term::Var(ix)) = (&lay.roles[i], t.strip_loc()) {
                fixed_of.insert(case.tk - 1 - ix, *f);
            }
        }
        let of = case.binders.len();
        let mut newpos = vec![0; of];
        let mut kept = 0;
        for (l, slot) in newpos.iter_mut().enumerate() {
            *slot = kept;
            if !fixed_of.contains_key(&l) {
                kept += 1;
            }
        }
        Placed {
            fixed_of,
            newpos,
            kept,
            of,
            at,
        }
    }

    /// A term under the first `from` of the case's variables, or under all
    /// of them and `from - of` of an induction hypothesis's own (G2), at
    /// `to`, whose last variables are the hypothesis's.
    fn term(&self, g: &Ev, t: &Term, from: usize, to: usize) -> R<Term> {
        let own = from.saturating_sub(self.of);
        remap(g, t, from, to, &|l| {
            Some(Term::Var(
                to - 1
                    - if l >= self.of {
                        to - own + (l - self.of)
                    } else {
                        match self.fixed_of.get(&l) {
                            Some(f) => *f,
                            None => self.at + self.newpos[l],
                        }
                    },
            ))
        })?
        .ok_or_else(|| Stop::Skip("a case's statement couldn't be read".into()))
    }

    /// The case's variables that aren't fixed parameters.
    fn binders(&self, g: &Ev, case: &Case) -> R<Vec<Binder>> {
        let mut out = Vec::new();
        for (l, (x, icit, ty)) in case.binders.iter().enumerate() {
            if self.fixed_of.contains_key(&l) {
                continue;
            }
            out.push(Binder {
                name: x.clone(),
                icit: *icit,
                ty: self.term(g, ty, l, self.at + self.newpos[l])?,
            });
        }
        Ok(out)
    }

    /// The induction hypothesis `ih`'s own binders, the first at `depth`.
    fn under(&self, g: &Ev, ih: &Ih, depth: usize) -> R<Vec<Binder>> {
        (ih.under.iter().enumerate())
            .map(|(j, (x, icit, ty))| {
                Ok(Binder {
                    name: x.clone(),
                    icit: *icit,
                    ty: self.term(g, ty, self.of + j, depth + j)?,
                })
            })
            .collect()
    }
}

impl Elaborator {
    /// `f.induct` for the definition `d` whose equations were just made
    /// (`shapes` and `leaves` by row), or the reason it isn't, recorded as
    /// `E-NO-EQUATION`'s. Nothing for a definition that isn't recursive.
    pub(super) fn function_induct(
        &mut self,
        d: &Def,
        shapes: &[std::result::Result<Shape, String>],
        leaves: &[Option<Found>],
        helpers: &mut HashMap<DefId, Rc<Helper>>,
    ) -> Result<()> {
        if !recursive(&self.ev(), d) {
            return Ok(());
        }
        let suffix = "induct".to_string();
        if self.scope.get(&format!("{}.{suffix}", d.key)).is_some() {
            self.tables.equation_skips.push((
                d.f,
                suffix,
                "the name is already declared".to_string(),
            ));
            return Ok(());
        }
        let mark = self.kernel.mark();
        d.mark_rec.set(true);
        let mut result = self.attempt(|e| e.make_induct(d, shapes, leaves, helpers, Calls::Plain));
        // A structural recursion that isn't seen to get smaller in the
        // hypotheses' proofs: once more for each other way to write them.
        if let Err(Stop::Error(e)) = &result
            && e.kind == stitchwort_syntax::Kind::NoDescent
            && !matches!(d.kind, Kind::Decreasing { .. })
        {
            for calls in [Calls::Parts, Calls::ByName] {
                self.rewind_globals(&mark);
                helpers.clear();
                match self.attempt(|e| e.make_induct(d, shapes, leaves, helpers, calls)) {
                    Ok(()) => result = Ok(()),
                    Err(Stop::Error(e)) if crate::undo::fatal(&e) => result = Err(Stop::Error(e)),
                    Err(_) => continue,
                }
                break;
            }
        }
        d.mark_rec.set(false);
        match result {
            Ok(()) => {}
            Err(Stop::Skip(why)) => {
                self.rewind_globals(&mark);
                if !why.is_empty() {
                    self.tables.equation_skips.push((d.f, suffix, why));
                }
            }
            Err(Stop::Error(e)) if crate::undo::fatal(&e) => return Err(e),
            Err(Stop::Error(e)) => {
                self.rewind_globals(&mark);
                self.tables
                    .equation_skips
                    .push((d.f, suffix, super::kernel_refusal(&e)));
            }
        }
        Ok(())
    }

    /// The cases of `f.induct`, in the equations' order.
    fn induct_cases(
        &mut self,
        d: &Def,
        shapes: &[std::result::Result<Shape, String>],
        leaves: &[Option<Found>],
        helpers: &mut HashMap<DefId, Rc<Helper>>,
    ) -> R<(Vec<Case>, Option<String>)> {
        let mut cases = Vec::new();
        // Why a premise's recursive calls weren't stated, if one's weren't.
        let mut unstated = None;
        for (k, row) in d.rows.iter().enumerate() {
            if !row.has_rhs || matches!(leaves[k], Some(Found::Match)) {
                continue;
            }
            let shape = match &shapes[k] {
                Ok(s) => s,
                Err(why) => {
                    return skip(format!(
                        "`{}.{}` has no equation: {why}",
                        d.display, row.suffix
                    ));
                }
            };
            let mut paths = row.rhs.as_ref().map(branch_paths).unwrap_or_default();
            // A row whose first split is a `<-` on a type without one (a
            // `List`) has no branch equations, but has its own: it is one
            // case, as it was before the arrow was a split.
            if let Some(first) = paths.first()
                && matches!(first[0].split, TailSplit::Bind { .. })
                && let Some((Global::Def(_), _)) =
                    self.scope.get(&format!("{}.{}", d.key, row.suffix))
            {
                let suffix = format!("{}.{}", row.suffix, path_suffix(first));
                let other_type = (self.equation_skips_of(d.f))
                    .any(|(_, t, why)| *t == suffix && why == BIND_OTHER_TYPE);
                if other_type {
                    paths.clear();
                }
            }
            if paths.is_empty() && row.arm == 0 && row.parent.is_none() {
                return skip("its body has no `if` or `match` in tail position to split on");
            }
            let suffixes: Vec<String> = if paths.is_empty() {
                vec![row.suffix()]
            } else {
                paths
                    .iter()
                    .map(|p| format!("{}.{}", row.suffix, path_suffix(p)))
                    .collect()
            };
            // Each case's equation, made already.
            let mut eqs = Vec::new();
            for s in &suffixes {
                match self.scope.get(&format!("{}.{s}", d.key)) {
                    Some((Global::Def(id), _)) => eqs.push(id),
                    _ => {
                        let why = (self.equation_skips_of(d.f).rev())
                            .find(|(_, t, _)| t == s)
                            .map_or("it wasn't made".to_string(), |x| x.2.clone());
                        return skip(format!(
                            "its case `{}` has no equation `{}.{s}`: {why}",
                            case_name(s),
                            d.display
                        ));
                    }
                }
            }
            let s = self.stated(d, k, shape, shapes)?;
            // The overlap hypotheses, each refuted at the leaves of the
            // row (`Tree::refute`): how many variables it takes, and the
            // row variable each of its equations is about. A condition's
            // is the fact its guard's split gives.
            let mut hyps = Vec::new();
            for h in &s.hyps {
                match h {
                    Hyp::Overlap {
                        row,
                        vars,
                        eqs,
                        guarded,
                        ..
                    } => {
                        let mut at = Vec::new();
                        for (lk, _) in eqs {
                            at.push(shape.tele.iter().position(|l| l == lk).ok_or_else(|| {
                                Stop::Skip("an equation's variable isn't the arm's".into())
                            })?);
                        }
                        hyps.push(HypProof::Refute {
                            row: *row,
                            vars: vars.len(),
                            eqs: at,
                            guarded: *guarded,
                        });
                    }
                    Hyp::NotGuard { row: j, .. } => hyps.push(HypProof::Fact(*j)),
                    Hyp::Guard => hyps.push(HypProof::Fact(k)),
                    Hyp::Listed { level, rows } => {
                        let var = shape.tele.iter().position(|l| l == level).ok_or_else(|| {
                            Stop::Skip("an equation's variable isn't the arm's".into())
                        })?;
                        let chars = rows.iter().map(|(_, c)| *c).collect();
                        hyps.push(HypProof::Unlisted { var, chars });
                    }
                }
            }
            let (_, lhs) = spine_icit(&s.lhs);
            let tk = s.binders.len();
            let nvars = shape.tele.len();
            let mut stepped = Vec::new();
            if paths.is_empty() {
                // An overlapped arm whose leaves capture what they refined
                // has no equation (SW-1071), so it was refused above.
                let Some(rhs) = s.rhs.clone() else {
                    return skip("an arm has no one right side (SW-1071)");
                };
                stepped.push((s.binders.clone(), Vec::new(), rhs, Vec::new()));
            } else {
                for path in &paths {
                    let st = self.branch_steps(d, &s, path, helpers, true)?;
                    let choices = path.iter().map(|t| t.choice).collect();
                    stepped.push((st.binders, st.steps, st.cur, choices));
                }
            }
            for ((binders, steps, cur, choices), (suffix, eq)) in
                stepped.into_iter().zip(suffixes.iter().zip(eqs))
            {
                let g = &self.ev();
                let depth = binders.len();
                // For a `&&` guard stated as its `Bool` (`tested`), `cur`
                // holds the arm's proof as `sound guard`, while the split
                // below binds its own `h` (`guard` is `complete h`), so the
                // IHs and the splits' conditions see `sound (complete h)`
                // where the tree has `h`. They still convert: a conjunction
                // has no proof-uniqueness lemma, so the arm has an equation
                // only if its whole branch reaches `h` at positions
                // conversion skips (`proof_is_inert_in`, D2180), and those
                // stay skipped whatever proof fills them (SW-4360).
                // A recursive call in a split's scrutinee or condition
                // (`match f rest with`, `if f rest == None`) is made before
                // the branch is chosen, so every case below the split has
                // its hypothesis, first, in the order the splits happen
                // (Lean's `f.induct` too). It is in the split's premise, a
                // binder after the row's, at the depth of the binders
                // before it. A premise whose calls can't be stated (one
                // under a binder it depends on) adds none rather than refuse
                // the principle: the case then asks for less than the rule
                // gives, which is weaker but never false (D3688).
                let mut ihs = Vec::new();
                for (j, (_, _, ty)) in binders.iter().enumerate().skip(tk) {
                    let mut found = Vec::new();
                    match calls(g, d, ty, (j, 0), &[], &mut found) {
                        Ok(()) => {}
                        Err(Stop::Skip(why)) => {
                            unstated.get_or_insert(why);
                            continue;
                        }
                        Err(e) => return Err(e),
                    }
                    let by = depth - j;
                    for ih in found {
                        let nu = ih.under.len();
                        let under = (ih.under.into_iter().enumerate())
                            .map(|(i, (x, icit, ty))| Ok((x, icit, ty.shift(g, by, i)?)))
                            .collect::<R<Vec<_>>>()?;
                        let args = (ih.args.into_iter())
                            .map(|(a, icit)| Ok((a.shift(g, by, nu)?, icit)))
                            .collect::<R<Vec<_>>>()?;
                        let proof = match ih.proof {
                            Some(p) => Some(p.shift(g, by, nu)?),
                            None => None,
                        };
                        ihs.push(Ih {
                            under,
                            args,
                            proof,
                            part: None,
                        });
                    }
                }
                calls(g, d, &cur, (depth, 0), &[], &mut ihs)?;
                let ihs = distinct(ihs);
                let rhs = unmark(g, d, &cur)?;
                // Steps through a `match` compiled into the tree aren't
                // splits of the proof: they are in the tree.
                if steps.len() != choices.len() {
                    return skip("a branch's splits couldn't be followed");
                }
                // A premise's calls are marked too (`match f rest with`).
                // A mark is no term the kernel takes (`f y… p` applies
                // `f`'s result to `p`); the hypotheses above have their
                // proofs already.
                let binders = (binders.into_iter())
                    .map(|(x, icit, ty)| Ok((x, icit, unmark(g, d, &ty)?)))
                    .collect::<R<Vec<_>>>()?;
                let steps = (steps.into_iter())
                    .map(|s| unmark_step(g, d, s))
                    .collect::<R<Vec<_>>>()?;
                cases.push(Case {
                    row: k,
                    name: case_name(suffix).into(),
                    eq,
                    tk,
                    nvars,
                    hyps: hyps.clone(),
                    binders,
                    steps,
                    choices,
                    lhs: lhs.clone(),
                    rhs,
                    ihs,
                });
            }
        }
        Ok((cases, unstated))
    }

    /// `f.induct`, declared and checked, its hypotheses proved as `calls`
    /// says; it is an error if there is none to prove that way.
    fn make_induct(
        &mut self,
        d: &Def,
        shapes: &[std::result::Result<Shape, String>],
        leaves: &[Option<Found>],
        helpers: &mut HashMap<DefId, Rc<Helper>>,
        calls: Calls,
    ) -> R<()> {
        let none = || Stop::Skip("the core's logic isn't loaded yet".into());
        let elim_proof = self
            .lookup_def("Std.Decidable.elimProof")
            .ok_or_else(none)?;
        let sp = Splitters {
            inspect: self.lookup_def("Std.Bool.inspect").ok_or_else(none)?,
            elim_proof,
            elim_proof_icits: split_pis(self.kernel.def(elim_proof).ty(), None)
                .0
                .iter()
                .map(|b| b.icit)
                .collect(),
        };
        let (mut cases, unstated) = self.induct_cases(d, shapes, leaves, helpers)?;
        if cases.iter().all(|c| c.ihs.is_empty()) {
            // Its only calls are in premises whose calls couldn't be
            // stated, or (a call only in a proof) it isn't recursive after
            // all, which needs no reason.
            return skip(unstated.unwrap_or_default());
        }
        let numbers = |ih: &Ih| ih.args.iter().any(|(a, _)| by_name::has_number(a));
        let stated = cases.iter().flat_map(|c| &c.ihs).any(numbers);
        let g = &self.ev();
        let n = d.binders.len();
        let decreasing = matches!(d.kind, Kind::Decreasing { .. });
        // The fixed prefix: a parameter every case's left side has as a
        // variable, which every recursive call passes on as it is.
        let fixed_at = |i: usize| -> R<bool> {
            for c in &cases {
                let (l, _) = &c.lhs[i];
                if !matches!(l.strip_loc(), Term::Var(_)) {
                    return Ok(false);
                }
                let at = l.shift(g, c.binders.len() - c.tk, 0)?;
                for ih in &c.ihs {
                    if !same_var(&ih.args[i].0, &at.shift(g, ih.under.len(), 0)?) {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        };
        let mut roles = Vec::new();
        let mut fixed = 0;
        let mut prefix = true;
        let mut others = 0;
        for i in 0..n {
            if let Some(t) = &d.special[i] {
                roles.push(Role::Special(t.clone()));
                continue;
            }
            if prefix && fixed_at(i)? {
                roles.push(Role::Fixed(fixed));
                fixed += 1;
            } else {
                prefix = false;
                roles.push(Role::Other(others));
                others += 1;
            }
        }
        let lay = Layout {
            roles,
            fixed,
            cases: cases.len(),
            others,
            decreasing,
            calls,
        };
        // The statement. A parameter the type doesn't name is `x`, `x2`, ….
        let (_, result_ty) = split_pis(g.def(d.f).ty(), Some(n));
        let mut used: Vec<Name> = vec!["motive".into(), "result".into()];
        used.extend(cases.iter().map(|c| c.name.clone()));
        let mut pnames: Vec<Name> = Vec::new();
        for (i, plain) in probe_names(&d.binders).iter().enumerate() {
            let name: Name = if plain.starts_with('%') {
                fresh(&used, "x").into()
            } else if used.iter().any(|u| &**u == plain.as_str()) {
                fresh(&used, plain).into()
            } else {
                d.binders[i].name.clone()
            };
            used.push(name.clone());
            pnames.push(name);
        }
        let mut params: Vec<Binder> = Vec::new();
        for (i, name) in pnames.iter().enumerate() {
            if let Role::Fixed(f) = lay.roles[i] {
                params.push(Binder {
                    name: name.clone(),
                    icit: d.binders[i].icit,
                    ty: reindex(g, &lay, &d.binders[i].ty, i, f, &|j| j)?,
                });
            }
        }
        // The motive: `(others) → (result: R) → Prop`.
        let others_of: Vec<usize> = (0..n)
            .filter(|i| matches!(lay.roles[*i], Role::Other(_)))
            .collect();
        let mut motive_binders = Vec::new();
        for (j, &i) in others_of.iter().enumerate() {
            motive_binders.push(Binder {
                name: pnames[i].clone(),
                icit: Icit::Explicit,
                ty: reindex(g, &lay, &d.binders[i].ty, i, fixed + j, &|j| fixed + j)?,
            });
        }
        motive_binders.push(Binder {
            name: "result".into(),
            icit: Icit::Explicit,
            ty: reindex(g, &lay, &result_ty, n, fixed + others, &|j| fixed + j)?,
        });
        params.push(Binder {
            name: "motive".into(),
            icit: Icit::Explicit,
            ty: pis(&motive_binders, Term::Sort(Sort::Prop)),
        });
        for (c, case) in cases.iter().enumerate() {
            let ty = self.induct_case_type(d, &lay, case, lay.case(c))?;
            params.push(Binder {
                name: case.name.clone(),
                icit: Icit::Explicit,
                ty,
            });
        }
        let g = &self.ev();
        let base = lay.case(cases.len());
        for (j, &i) in others_of.iter().enumerate() {
            params.push(Binder {
                name: pnames[i].clone(),
                icit: d.binders[i].icit,
                ty: reindex(g, &lay, &d.binders[i].ty, i, base + j, &|j| base + j)?,
            });
        }
        let pn = lay.params();
        let conclusion =
            self.induct_motive_at(d, &lay, pn, &|i, depth| Ok(lay.param(i, depth)), &|depth| {
                Ok(apps(
                    Term::Def(d.f),
                    (0..n).map(|i| (lay.param(i, depth), d.binders[i].icit)),
                ))
            })?;
        let ty = pis(&params, conclusion.clone());
        // The proof: the row's splits, then the definition's tree.
        let name: Name = format!("{}.induct", d.display).into();
        let span = d.rows[cases[0].row].span;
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
        let mut splits = Splits::default();
        let mut members: Vec<(DefId, Term)> = Vec::new();
        if calls != Calls::Plain {
            for case in &mut cases {
                for q in 0..case.ihs.len() {
                    let n = members.len() + 1;
                    let ih = &case.ihs[q];
                    if calls == Calls::ByName
                        && by_name::premises_name_all(&self.ev(), ih, case.binders.len())
                    {
                        continue;
                    }
                    let made =
                        self.induct_part(d, &lay, id, &params[..base], case, ih, n, &mut splits)?;
                    if let Some((part, body)) = made {
                        case.ihs[q].part = Some(part);
                        members.push((part, body));
                    }
                }
            }
            if members.is_empty() && calls == Calls::Parts {
                return skip("no hypothesis is about what a lifted `match` binds");
            }
        }
        let mut row_proofs: HashMap<usize, RowProof> = HashMap::default();
        for k in 0..d.rows.len() {
            let mine: Vec<(usize, &Case)> = cases
                .iter()
                .enumerate()
                .filter(|(_, c)| c.row == k)
                .collect();
            let Some((_, first)) = mine.first() else {
                continue;
            };
            let tk = first.tk;
            let term = self.induct_split(d, &lay, &sp, id, &mine, 0, tk, &mut splits)?;
            row_proofs.insert(
                k,
                RowProof {
                    term,
                    nvars: first.nvars,
                    binders: first.binders[..tk].to_vec(),
                    hyps: first.hyps.clone(),
                },
            );
        }
        let q = lay.prefix();
        let g = &self.ev();
        let families = d.tree.subterms().any(
            |(t, _)| matches!(t, Term::Case(_, data, _) if !g.data(*data).indices().is_empty()),
        );
        let mut types: Vec<Option<Term>> = params.iter().map(|b| Some(b.ty.clone())).collect();
        types.resize(q, None);
        let mut made: Vec<DefId> = splits.made();
        made.extend(members.iter().map(|(part, _)| *part));
        let mut walk = Tree {
            e: self,
            d,
            lay: &lay,
            shapes,
            rows: &row_proofs,
            pvals: (0..q).map(PV::Var).collect(),
            facts: Vec::new(),
            sp: &sp,
            discs: std::mem::take(&mut splits.discs),
            fields: std::mem::take(&mut splits.fields),
            made: &mut made,
            apart: Vec::new(),
            by_name: (calls == Calls::ByName).then_some(id),
            named: false,
            types: families.then_some(types),
        };
        let mut fvals = Vec::new();
        for level in 0..d.tree_params() {
            fvals.push(match d.param_of_tree_level(level) {
                Some(i) => match &lay.roles[i] {
                    Role::Special(t) => PV::Term(t.clone(), 0),
                    _ => match lay.param(i, q) {
                        Term::Var(ix) => PV::Var(q - 1 - ix),
                        _ => return skip("a parameter isn't a variable"),
                    },
                },
                None => PV::Rec,
            });
        }
        let tree = walk.go(&d.tree, &mut fvals, &mut Vec::new())?;
        // A hypothesis about an arm's variable says no number, while the value
        // that variable has where an earlier arm stopped matching does: `rest`
        // is `['b', ..r]` below `['a', 'b', 'c', ..r]`.
        if calls == Calls::ByName && !stated && !walk.named {
            return skip("no call is about a number literal");
        }
        let names: Vec<(Name, Icit)> = params.iter().map(|b| (b.name.clone(), b.icit)).collect();
        if decreasing {
            let (m1, m2) = self
                .decreasing_measure(d.f)
                .ok_or_else(|| Stop::Skip("its measure couldn't be read off it".into()))?;
            let g = &self.ev();
            let measure = reindex(g, &lay, &m1, n, pn, &|j| base + j)?;
            let more = m2
                .iter()
                .map(|m| reindex(g, &lay, m, n, pn, &|j| base + j))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let display = name.to_string();
            self.decreasing_theorem(id, &display, params, conclusion, measure, more, span, tree)?;
        } else {
            members.insert(0, (id, lams(&names, tree)));
            kernel::define_group(&mut self.kernel, &self.tables, &members)?;
        }
        if let Some(item) = self.unit.module.item {
            self.unit.module.note_def(id, item);
            for s in made {
                self.unit.module.note_def(s, item);
            }
        }
        let key = format!("{}.induct", d.key);
        self.scope.insert(&key, Global::Def(id), span, false);
        self.tables.helper_keys.add(key);
        Ok(())
    }

    /// `motive args… result` at `depth`, the motive's arguments `f`'s
    /// parameters that are others, each `arg(i, depth)`.
    fn induct_motive_at(
        &self,
        d: &Def,
        lay: &Layout,
        depth: usize,
        arg: &dyn Fn(usize, usize) -> R<Term>,
        result: &dyn Fn(usize) -> R<Term>,
    ) -> R<Term> {
        let mut out = Term::Var(depth - 1 - lay.motive());
        for i in 0..d.binders.len() {
            if matches!(lay.roles[i], Role::Other(_)) {
                out = Term::app(out, arg(i, depth)?);
            }
        }
        Ok(Term::app(out, result(depth)?))
    }

    /// Case `case`'s type, at `at` (the fixed parameters, the motive and
    /// the cases before it): its variables but the fixed ones, the splits'
    /// binders, the induction hypotheses, and the motive at the left side
    /// and the right side.
    fn induct_case_type(&self, d: &Def, lay: &Layout, case: &Case, at: usize) -> R<Term> {
        let g = &self.ev();
        let place = Placed::new(lay, case, at);
        let mut binders = place.binders(g, case)?;
        let depth0 = at + place.kept;
        let several = case.ihs.len() > 1;
        for (q, ih) in case.ihs.iter().enumerate() {
            let depth = depth0 + q;
            let under = place.under(g, ih, depth)?;
            let goal = self.induct_ih_goal(d, lay, &place, ih, depth + under.len())?;
            let name = if several {
                format!("ih{}", q + 1)
            } else {
                "ih".to_string()
            };
            binders.push(Binder {
                name: name.into(),
                icit: Icit::Explicit,
                ty: pis(&under, goal),
            });
        }
        let depth = depth0 + case.ihs.len();
        let conclusion = self.induct_motive_at(
            d,
            lay,
            depth,
            &|i, depth| place.term(g, &case.lhs[i].0, case.tk, depth),
            &|depth| place.term(g, &case.rhs, place.of, depth),
        )?;
        Ok(pis(&binders, conclusion))
    }

    /// The proof, below a row's leaf, that splits as `cases` (all of the
    /// row, through the same first `level` splits) do: a term in the
    /// context of `f.induct`'s prefix then the row's binders, the first
    /// `rd` of them.
    #[allow(clippy::too_many_arguments)]
    fn induct_split(
        &mut self,
        d: &Def,
        lay: &Layout,
        sp: &Splitters,
        id: DefId,
        cases: &[(usize, &Case)],
        level: usize,
        rd: usize,
        splits: &mut Splits,
    ) -> R<Term> {
        let q = lay.prefix();
        let (ci, first) = cases[0];
        // The goal here: `motive lhs (f lhs)`.
        let goal = |e: &Elaborator, rd: usize| -> R<Term> {
            let g = &e.ev();
            let depth = q + rd;
            e.induct_motive_at(
                d,
                lay,
                depth,
                &|i, _| Ok(first.lhs[i].0.shift(g, rd - first.tk, 0)?),
                &|_| {
                    let mut call = Term::Def(d.f);
                    for (a, icit) in &first.lhs {
                        call = Term::app_icit(call, a.shift(g, rd - first.tk, 0)?, *icit);
                    }
                    Ok(call)
                },
            )
        };
        if level == first.steps.len() {
            if cases.len() != 1 || rd != first.binders.len() {
                return skip("two branches reach the same place");
            }
            return self.induct_leaf(d, lay, id, ci, first);
        }
        // The cases by the way they go at this split.
        let mut ways: Vec<(usize, Vec<(usize, &Case)>)> = Vec::new();
        for &(c, case) in cases {
            let choice = case.choices[level];
            match ways.iter_mut().find(|(w, _)| *w == choice) {
                Some((_, v)) => v.push((c, case)),
                None => ways.push((choice, vec![(c, case)])),
            }
        }
        let way = |w: usize| -> R<&Vec<(usize, &Case)>> {
            ways.iter()
                .find(|(x, _)| *x == w)
                .map(|(_, v)| v)
                .ok_or_else(|| Stop::Skip("a branch of a split has no case".into()))
        };
        let lam = |x: &str, body: Term| {
            Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
        };
        let lib = self.branch_lib()?;
        let up = |e: &Elaborator, t: &Term, from: usize| -> R<Term> {
            Ok(t.shift(&e.ev(), rd - from, 0)?)
        };
        match &first.steps[level] {
            Step::Ite { depth, args, .. } => {
                let c = up(self, &args[1].0, *depth)?;
                let gl = goal(self, rd)?;
                let (yes, no) = (way(0)?.clone(), way(1)?.clone());
                let t = self.induct_split(d, lay, sp, id, &yes, level + 1, rd + 1, splits)?;
                let f = self.induct_split(d, lay, sp, id, &no, level + 1, rd + 1, splits)?;
                Ok(self.induct_inspect(sp, c, gl, lam("h", t), lam("h", f))?)
            }
            Step::Dec { depth, args, .. } => {
                let p = up(self, &args[0].0, *depth)?;
                let decision = up(self, &args[2].0, *depth)?;
                let gl = goal(self, rd)?;
                let (yes, no) = (way(0)?.clone(), way(1)?.clone());
                let y = self.induct_split(d, lay, sp, id, &yes, level + 1, rd + 1, splits)?;
                let n = self.induct_split(d, lay, sp, id, &no, level + 1, rd + 1, splits)?;
                match lib.bool_test(&p) {
                    // `if h: b = X`: by `b`, the `else` being `b = notX`.
                    Some((b, x)) => {
                        let (t, f) = if x { (y, n) } else { (n, y) };
                        Ok(self.induct_inspect(sp, b, gl, lam("h", t), lam("h", f))?)
                    }
                    None => {
                        let given = [p, gl, decision, lam("h", y), lam("r", n)];
                        if sp.elim_proof_icits.len() != given.len() {
                            return skip("`Decidable.elimProof` isn't as expected");
                        }
                        Ok(apps(
                            Term::Def(sp.elim_proof),
                            given.into_iter().zip(sp.elim_proof_icits.iter().copied()),
                        ))
                    }
                }
            }
            Step::Helper {
                depth,
                head,
                args,
                cols,
                ..
            } => {
                let depth = *depth;
                let Term::Def(h) = head else {
                    return skip("its `match` isn't a call of a lifted `match`'s helper here");
                };
                let g = &self.ev();
                let several = cols.len() > 1;
                // Each scrutinee's type, the helper's parameter's.
                let (hb, _) = split_pis(g.def(*h).ty(), Some(args.len()));
                let mut col_tys = Vec::new();
                for &col in cols {
                    let at: Vec<(Term, usize)> = args[..col]
                        .iter()
                        .map(|(a, _)| (a.clone(), depth))
                        .collect();
                    let col_ty = instantiate(g, &hb[col].ty, col, &at, depth)?;
                    col_tys.push(normal_at(g, depth, &col_ty)?);
                }
                // On one expression it is split first, so it must be data; on
                // several, an expression is split only where a pattern has a
                // constructor in its column.
                let mut first_split = None;
                if !several {
                    let Term::Data(data, data_args) = col_tys[0].strip_loc() else {
                        return skip("a lifted `match`'s scrutinee isn't of a data type");
                    };
                    if !g.data(*data).indices().is_empty() {
                        return skip("a lifted `match` on an indexed family isn't split");
                    }
                    let data_args: Vec<Term> = data_args.iter().map(|a| (**a).clone()).collect();
                    first_split = Some((*data, data_args));
                }
                // Each alternative's pattern, from its equation `e = pattern`
                // (`(e1, e2, …) = (p1, p2, …)` on several), the binder `hyp`
                // after the pattern's variables and before the hypotheses that
                // the earlier alternatives didn't match; or none for a
                // catch-all, which has only those hypotheses. A pattern is
                // stored as one on a tuple of the columns, `ROOT`.
                let nat = g.env.builtins().nat;
                let pair = if several { Some(tuple_parts(g)?) } else { None };
                let mut alts: Vec<Alt> = Vec::new();
                for (choice, group) in &ways {
                    let case = group[0].1;
                    let Step::Helper {
                        after,
                        hyp,
                        alt_hyps,
                        ..
                    } = &case.steps[level]
                    else {
                        return skip("a branch's splits couldn't be followed");
                    };
                    let after = *after;
                    let Some(h) = *hyp else {
                        if after < depth {
                            return skip("a branch's splits couldn't be followed");
                        }
                        if alts.iter().any(|a| a.pat.is_none()) {
                            return skip("a lifted `match` has two catch-all alternatives");
                        }
                        alts.push(Alt {
                            choice: *choice,
                            group: group.clone(),
                            after,
                            pat: None,
                            eq: None,
                            order: Vec::new(),
                            hyps: alt_hyps.clone(),
                        });
                        continue;
                    };
                    if h < depth || h >= after {
                        return skip(
                            "a lifted `match`'s alternative doesn't have its equation `e = \
                             pattern` after its variables, which is what is split on",
                        );
                    }
                    let (_, _, eq_ty) = &case.binders[h];
                    let vars = h - depth;
                    let whole = match eq_ty.strip_loc() {
                        Term::Eq(_, _, whole) => Some(&**whole),
                        _ => None,
                    };
                    let parts = match (whole, pair) {
                        (Some(whole), Some(pair)) => untuple(pair, whole, cols.len()),
                        (Some(whole), None) => Some(vec![whole.clone()]),
                        (None, _) => None,
                    };
                    // The variables are bound left to right, except that on
                    // several expressions a catch-all's may come elsewhere.
                    let mut seen = Vec::new();
                    let pats = parts
                        .and_then(|ps| {
                            (ps.iter())
                                .map(|p| parse_pat(p, vars, nat, &mut seen))
                                .collect::<Option<Vec<_>>>()
                        })
                        .filter(|_| {
                            seen.len() == vars
                                && (several || seen.iter().enumerate().all(|(i, &v)| i == v))
                        });
                    let ok = pats
                        .as_ref()
                        .is_some_and(|ps| several || matches!(ps.as_slice(), [Pat::Node { .. }]));
                    let Some(pats) = pats.filter(|_| ok) else {
                        if whole.is_some_and(big_literal) {
                            return skip(format!(
                                "a lifted `match`'s alternative has a number literal above \
                                 {LITERAL_LIMIT}, which would be split one `Succ` at a time"
                            ));
                        }
                        return skip(
                            "a lifted `match`'s alternative isn't a constructor applied to \
                             variables, nested constructors or number literals, the patterns \
                             that are split on",
                        );
                    };
                    if let (
                        Some((data, _)),
                        [
                            Pat::Node {
                                data: pd,
                                ctor: c,
                                fields: pf,
                            },
                        ],
                    ) = (&first_split, pats.as_slice())
                        && (pd != data || g.data(*data).ctors()[*c].fields.len() != pf.len())
                    {
                        return skip(
                            "a lifted `match`'s alternative isn't of its scrutinee's type, or \
                             isn't applied to the fields of that type's constructor",
                        );
                    }
                    alts.push(Alt {
                        choice: *choice,
                        group: group.clone(),
                        after,
                        pat: Some(Pat::Node {
                            data: ROOT,
                            ctor: 0,
                            fields: pats,
                        }),
                        eq: Some(h),
                        order: seen,
                        hyps: alt_hyps.clone(),
                    });
                }
                alts.sort_by_key(|a| a.choice);
                // The alternatives' proofs are moved below the splits, which
                // binds the variables after the row's (`rd`) at `depth`.
                if rd != depth {
                    return skip("a lifted `match` is below a split of its own");
                }
                let scruts: Vec<Term> = cols.iter().map(|&c| args[c].0.clone()).collect();
                let gl = goal(self, rd)?;
                let mut x = AltSplit {
                    d,
                    lay,
                    sp,
                    id,
                    level,
                    depth,
                    scruts: &scruts,
                    col_tys: &col_tys,
                    goal: &gl,
                    alts: &alts,
                    subs: vec![None; alts.len()],
                    failed: Vec::new(),
                };
                let root = Open {
                    data: ROOT,
                    ctor: 0,
                    args: Vec::new(),
                    args_at: depth,
                    kids: vec![None; cols.len()],
                    fields: Vec::new(),
                    eq: depth,
                    parent: None,
                };
                let Some((data, data_args)) = first_split else {
                    return self.alt_descend(&mut x, splits, &mut vec![root], depth);
                };
                let ctors = self.kernel.data(data).ctors().len();
                let split = match splits.get(&data) {
                    Some(s) => *s,
                    None => {
                        let s = self.induct_declare_split(d, data, splits.len() + 1)?;
                        splits.insert(data, s);
                        s
                    }
                };
                let mut out = Term::Def(split);
                for a in data_args.iter().cloned() {
                    out = Term::app_icit(out, a, Icit::Implicit);
                }
                out = Term::app(out, gl.clone());
                out = Term::app(out, scruts[0].clone());
                for c in 0..ctors {
                    // The proofs of the alternatives on this constructor
                    // first, so the hidden lemmas are numbered in the
                    // alternatives' order.
                    for (a, alt) in alts.iter().enumerate() {
                        let on_c = |p: &Pat| matches!(p, Pat::Node { ctor, .. } if *ctor == c);
                        if matches!(&alt.pat, Some(Pat::Node { fields, .. }) if on_c(&fields[0])) {
                            self.alt_sub(&mut x, a, splits)?;
                        }
                    }
                    let m = self.kernel.data(data).ctors()[c].fields.len();
                    let column =
                        Open::new(data, c, m, data_args.clone(), Some((0, 0, None)), depth);
                    let mut nodes = vec![root.clone(), column];
                    nodes[0].kids[0] = Some(1);
                    let body = self.alt_descend(&mut x, splits, &mut nodes, depth + m + 1)?;
                    out = Term::app(out, lams(&self.field_names(data, c), body));
                }
                Ok(out)
            }
        }
    }

    /// `Bool.inspect b (_ => goal) t f`.
    fn induct_inspect(&self, sp: &Splitters, b: Term, goal: Term, t: Term, f: Term) -> R<Term> {
        let g = &self.ev();
        let motive = Term::Lam(
            "b".into(),
            Icit::Explicit,
            Rc::new(goal.shift(g, 1, 0)?),
            ProofMark::Unknown,
        );
        Ok(apps(
            Term::Def(sp.inspect),
            [b, motive, t, f].into_iter().map(|t| (t, Icit::Explicit)),
        ))
    }

    /// At a case: the case applied, its induction hypotheses `f.induct`'s
    /// own recursive calls, carried to `motive lhs (f lhs)` along the
    /// case's equation (`J`, twice: the equation turned round, then the
    /// motive).
    fn induct_leaf(&self, d: &Def, lay: &Layout, id: DefId, c: usize, case: &Case) -> R<Term> {
        let g = &self.ev();
        let q = lay.prefix();
        let rd = case.binders.len();
        let depth = q + rd;
        let var = |level: usize| Term::Var(depth - 1 - level);
        // The equation, applied to all the case's binders.
        let mut eqn = Term::Def(case.eq);
        for (l, (_, icit, _)) in case.binders.iter().enumerate() {
            eqn = Term::app_icit(eqn, Term::Var(rd - 1 - l), *icit);
        }
        let lhs: Vec<(Term, Icit)> = case
            .lhs
            .iter()
            .map(|(t, icit)| Ok((t.shift(g, rd - case.tk, 0)?, *icit)))
            .collect::<R<_>>()?;
        let f_lhs = apps(Term::Def(d.f), lhs.clone());
        // The case, applied.
        let mut fixed_of: Vec<usize> = Vec::new();
        for (i, (t, _)) in case.lhs.iter().enumerate() {
            if let (Role::Fixed(_), Term::Var(ix)) = (&lay.roles[i], t.strip_loc()) {
                fixed_of.push(case.tk - 1 - ix);
            }
        }
        let mut applied = var(lay.case(c));
        for (l, (_, icit, _)) in case.binders.iter().enumerate() {
            if !fixed_of.contains(&l) {
                applied = Term::app_icit(applied, Term::Var(rd - 1 - l), *icit);
            }
        }
        let n = d.binders.len();
        for ih in &case.ihs {
            // Under the hypothesis's own binders (G2), which the call
            // doesn't use.
            let k = ih.under.len();
            let var = |level: usize| Term::Var(depth + k - 1 - level);
            let mut call = match ih.part {
                Some(part) => Term::Def(part),
                None if lay.decreasing => var(lay.params()),
                None => Term::Def(id),
            };
            for i in 0..n {
                if let Role::Fixed(f) = lay.roles[i] {
                    call = Term::app_icit(call, var(f), d.binders[i].icit);
                }
            }
            call = Term::app(call, var(lay.motive()));
            for k in 0..lay.cases {
                call = Term::app(call, var(lay.case(k)));
            }
            if ih.part.is_some() {
                // The theorem takes the case's variables, then the
                // hypothesis's.
                for (l, (_, icit, _)) in case.binders.iter().enumerate() {
                    if !fixed_of.contains(&l) {
                        call = Term::app_icit(call, var(q + l), *icit);
                    }
                }
                for (j, (_, icit, _)) in ih.under.iter().enumerate() {
                    call = Term::app_icit(call, var(depth + j), *icit);
                }
            } else {
                let given = |args: &[(Term, Icit)]| {
                    let others = (args.iter().zip(&lay.roles))
                        .filter(|(_, role)| matches!(role, Role::Other(_)))
                        .map(|(arg, _)| arg.clone());
                    apps(call.clone(), others)
                };
                call = match lay.calls {
                    Calls::ByName => self.induct_by_premise(d, lay, ih, depth + k, &given)?,
                    Calls::Plain | Calls::Parts => None,
                }
                .unwrap_or_else(|| given(&ih.args));
            }
            if let Some(p) = &ih.proof {
                call = Term::app_icit(call, p.clone(), Icit::Auto);
            }
            for (x, icit, _) in ih.under.iter().rev() {
                call = Term::Lam(x.clone(), *icit, Rc::new(call), ProofMark::Unknown);
            }
            applied = Term::app(applied, call);
        }
        // `J (y _ => y = f lhs) byComputing eqn: rhs = f lhs`.
        let lam2 = |body: Term| {
            Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "e".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            )
        };
        let back = Term::J(
            Rc::new(lam2(Term::Eq(
                None,
                Rc::new(Term::Var(1)),
                Rc::new(f_lhs.shift(g, 2, 0)?),
            ))),
            Rc::new(Term::Refl),
            Rc::new(eqn),
            ProofMark::Unknown,
        );
        // `J (y _ => motive lhs y) applied back`.
        let motive = self.induct_motive_at(
            d,
            lay,
            depth + 2,
            &|i, _| Ok(lhs[i].0.shift(g, 2, 0)?),
            &|_| Ok(Term::Var(1)),
        )?;
        Ok(Term::J(
            Rc::new(lam2(motive)),
            Rc::new(applied),
            Rc::new(back),
            ProofMark::Unknown,
        ))
    }

    /// The hidden definition `[params] → (y: root params) → Prop` that is
    /// `Unit` for a value with the constructors of `path`, then `at`, and
    /// `Void` for any other (for a number `at`, `Void` for it and `Unit` for
    /// the others); with `inst`, `(y: root inst) → Prop`, for a
    /// path through a field whose declared type is a parameter, which only
    /// the instance makes a data type.
    fn induct_apart(
        &mut self,
        d: &Def,
        discs: &mut HashMap<String, DefId>,
        root: DataId,
        path: &[(DataId, usize, usize)],
        at: &Differs,
        inst: Option<&[Term]>,
    ) -> R<DefId> {
        let key = match inst {
            None => format!("{root:?}{path:?}{at:?}"),
            Some(args) => format!("{root:?}{args:?}{path:?}{at:?}"),
        };
        if let Some(id) = discs.get(&key) {
            return Ok(*id);
        }
        let g = self.ev();
        let unit = g
            .env
            .registry()
            .data(Builtin::Unit)
            .ok_or_else(|| Stop::Skip("no `Unit`".into()))?;
        let void = g
            .env
            .registry()
            .data(Builtin::Void)
            .ok_or_else(|| Stop::Skip("no `Void`".into()))?;
        let sort = g.data(unit).sort();
        if g.data(void).sort() != sort {
            return skip("`Unit` and `Void` aren't in one universe");
        }
        let decl = g.data(root);
        let (mut binders, y) = match inst {
            None => {
                let np = decl.params().len();
                let params: Vec<Binder> = (decl.params().iter())
                    .map(|(x, ty)| Binder {
                        name: x.clone(),
                        icit: Icit::Implicit,
                        ty: ty.clone(),
                    })
                    .collect();
                let y = Term::data(root, (0..np).map(|j| Term::Var(np - 1 - j)).collect());
                (params, y)
            }
            Some(args) => (Vec::new(), Term::data(root, args.to_vec())),
        };
        let np = binders.len();
        binders.push(Binder {
            name: "y".into(),
            icit: Icit::Explicit,
            ty: y,
        });
        // The case tree, from the scrutinee at `level` in a context of
        // `depth`, at step `i` of the path.
        #[allow(clippy::too_many_arguments)]
        fn build(
            g: &Ev,
            path: &[(DataId, usize, usize)],
            at: &Differs,
            unit: DataId,
            void: DataId,
            level: usize,
            depth: usize,
            i: usize,
        ) -> Term {
            let (data, take, field) = match (path.get(i), at) {
                (Some(&(d, c, f)), _) => (d, c, Some(f)),
                (None, Differs::Ctor(d, c)) => (*d, *c, None),
                (None, Differs::Number(_, n)) => {
                    let arm = NumArm {
                        value: n.clone(),
                        body: Rc::new(Term::Data(void, Vec::new())),
                    };
                    return Term::NumCase(
                        depth - 1 - level,
                        vec![arm].into(),
                        Rc::new(Term::Data(unit, Vec::new())),
                    );
                }
            };
            let branches: Vec<Branch> = g
                .data(data)
                .ctors()
                .iter()
                .enumerate()
                .map(|(c, ctor)| {
                    let m = ctor.fields.len();
                    let body = match (c == take, field) {
                        (true, Some(f)) => {
                            build(g, path, at, unit, void, depth + f, depth + m, i + 1)
                        }
                        (true, None) => Term::Data(unit, Vec::new()),
                        (false, _) => Term::Data(void, Vec::new()),
                    };
                    Branch {
                        names: ctor.fields.iter().map(|(x, _)| x.clone()).collect(),
                        body: Some(Rc::new(body)),
                    }
                })
                .collect();
            Term::Case(depth - 1 - level, data, branches.into())
        }
        let tree = build(&g, path, at, unit, void, np, np + 1, 0);
        let ty = pis(&binders, Term::Sort(sort));
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        let name: Name = format!("{}.induct.%apart{}", d.display, discs.len() + 1).into();
        let span = d.rows[0].span;
        let id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            false,
            false,
            span,
        )?;
        kernel::define_group(&mut self.kernel, &self.tables, &[(id, lams(&names, tree))])?;
        discs.insert(key, id);
        Ok(id)
    }

    /// The hidden definition `(y: Char) → (other: P y) → List.Mem y chars →
    /// Void`, where `P y` is `Void` for a character of `chars` and computes to
    /// `Unit` for one known to be none of them, as at a leaf below the arms of
    /// all of them. With `P` where it was made now.
    fn induct_unlisted(
        &mut self,
        d: &Def,
        discs: &mut HashMap<String, DefId>,
        chars: &Rc<[char]>,
    ) -> R<(DefId, Option<DefId>)> {
        let key = format!("unlisted {chars:?}");
        if let Some(id) = discs.get(&key) {
            return Ok((*id, None));
        }
        let g = self.ev();
        let lib =
            Lib::new(&g).ok_or_else(|| Stop::Skip("the core's logic isn't loaded yet".into()))?;
        let unit =
            (g.env.registry().data(Builtin::Unit)).ok_or_else(|| Stop::Skip("no `Unit`".into()))?;
        let sort = g.data(unit).sort();
        if g.data(lib.void).sort() != sort {
            return skip("`Unit` and `Void` aren't in one universe");
        }
        let fields = |data: DataId, c: usize| -> Vec<Name> {
            let fields = &g.data(data).ctors()[c].fields;
            fields.iter().map(|(x, _)| x.clone()).collect()
        };
        let sides = [fields(lib.or, 0), fields(lib.or, 1)];
        let branch = |names: &Vec<Name>, body: Term| Branch {
            names: names.clone(),
            body: Some(Rc::new(body)),
        };
        let binder = |name: &str, ty: Term| Binder {
            name: name.into(),
            icit: Icit::Explicit,
            ty,
        };
        let lam = |x: &str, body: Term| {
            Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
        };
        let void = Term::Data(lib.void, Vec::new());
        let char_ty = Term::Data(lib.char, Vec::new());
        // `P`, by the character's code, the first of its two fields.
        let mut codes: Vec<BigUint> = chars.iter().map(|c| u32::from(*c).into()).collect();
        codes.sort();
        codes.dedup();
        let arms: Vec<NumArm> = (codes.into_iter())
            .map(|code| NumArm {
                value: Rc::new(code),
                body: Rc::new(void.clone()),
            })
            .collect();
        let by_code = Term::NumCase(1, arms.into(), Rc::new(Term::Data(unit, Vec::new())));
        let other = Term::Case(
            0,
            lib.char,
            vec![branch(&fields(lib.char, 0), by_code)].into(),
        );
        // `List.Mem y chars` computes to `c1 = y ∨ (c2 = y ∨ … ∨ Void)`: each
        // step splits what is left of it, the last variable. `y` and `other`
        // are the first two.
        let refute = |p: DefId| {
            let mut tree = Term::Case(0, lib.void, Vec::new().into());
            for i in (0..chars.len()).rev() {
                // Where the equation is the last variable: `P` along it takes
                // `other` to `Void`.
                let depth = i + 4;
                let motive = lam(
                    "z",
                    lam(
                        "e",
                        Term::Pi(
                            "_".into(),
                            Icit::Explicit,
                            Rc::new(Term::app(Term::Def(p), Term::Var(1))),
                            Rc::new(void.clone()),
                            ProofMark::Unknown,
                        ),
                    ),
                );
                let along = Term::J(
                    Rc::new(motive),
                    Rc::new(lam("v", Term::Var(0))),
                    Rc::new(Term::Var(0)),
                    ProofMark::Unknown,
                );
                let left = Term::app(along, Term::Var(depth - 2));
                let branches = vec![branch(&sides[0], left), branch(&sides[1], tree)];
                tree = Term::Case(0, lib.or, branches.into());
            }
            tree
        };
        let mem = apps(
            Term::Def(lib.mem),
            [
                (char_ty.clone(), Icit::Implicit),
                (Term::Var(1), Icit::Explicit),
                (lib.char_list(&g, chars)?, Icit::Explicit),
            ],
        );
        let y = binder("y", char_ty);
        let n = discs.len() + 1;
        let p = self.hidden_def(
            d,
            &format!("%apart{n}"),
            std::slice::from_ref(&y),
            Term::Sort(sort),
            other,
        )?;
        let given = binder("other", Term::app(Term::Def(p), Term::Var(0)));
        let id = self.hidden_def(
            d,
            &format!("%unlisted{n}"),
            &[y, given, binder("listed", mem)],
            void.clone(),
            refute(p),
        )?;
        discs.insert(key, id);
        Ok((id, Some(p)))
    }

    /// Declares `d`'s hidden definition `name` of `binders`, with the case
    /// tree `tree` of type `ret`.
    fn hidden_def(
        &mut self,
        d: &Def,
        name: &str,
        binders: &[Binder],
        ret: Term,
        tree: Term,
    ) -> R<DefId> {
        let name: Name = format!("{}.induct.{name}", d.display).into();
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        let id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &pis(binders, ret),
            false,
            false,
            d.rows[0].span,
        )?;
        kernel::define_group(&mut self.kernel, &self.tables, &[(id, lams(&names, tree))])?;
        Ok(id)
    }

    /// `y` (at `at`, a value of the data type `args` are the arguments
    /// of) projected along `path`: one hidden projection of a field per
    /// step, whose value for another constructor is `x`'s field there.
    #[allow(clippy::too_many_arguments)]
    fn induct_project(
        &mut self,
        d: &Def,
        fields_made: &mut HashMap<String, DefId>,
        made: &mut Vec<DefId>,
        y: Term,
        x: &Term,
        args: &[Term],
        path: &[(DataId, usize, usize)],
        at: usize,
    ) -> R<Term> {
        let mut cur = y;
        let mut x = x.clone();
        let mut args = args.to_vec();
        for (i, &(data, c, f)) in path.iter().enumerate() {
            let (field, next) = {
                let g = self.ev();
                let Some((xd, xc, fields)) = ctor_of(&g, &x) else {
                    return skip(
                        "a value isn't split where an earlier guarded arm's pattern has a \
                         constructor",
                    );
                };
                let decl = g.data(data);
                if xd != data || xc != c || fields.len() <= f || args.len() != decl.params().len() {
                    return skip("an earlier guarded arm's pattern doesn't match its value");
                }
                let np = args.len();
                let ty = remap(&g, &decl.ctors()[c].fields[f].1, np + f, at, &|l| {
                    (l < np).then(|| args[l].clone())
                })?
                .ok_or_else(|| {
                    Stop::Skip("a pattern's field's type depends on an earlier field".into())
                })?;
                let next = if i + 1 < path.len() {
                    let ty = normal_at(&g, at, &ty)?;
                    let Term::Data(_, a) = ty.strip_loc() else {
                        return skip("a pattern's field isn't of a data type");
                    };
                    a.iter().map(|a| (**a).clone()).collect()
                } else {
                    Vec::new()
                };
                (fields[f].clone(), next)
            };
            let key = format!("{data:?}.{c}.{f}");
            let id = match fields_made.get(&key) {
                Some(id) => *id,
                None => {
                    let id = self.induct_field(d, data, c, f, fields_made.len() + 1)?;
                    fields_made.insert(key, id);
                    made.push(id);
                    id
                }
            };
            cur = apps(
                Term::Def(id),
                (args.iter().map(|a| (a.clone(), Icit::Implicit)))
                    .chain([(cur, Icit::Explicit), (field.clone(), Icit::Explicit)]),
            );
            x = field;
            args = next;
        }
        Ok(cur)
    }

    /// A hidden definition `f.induct.%fieldN {params} (y: T params) (d: A):
    /// A`: field `field` of `y` where `y` is constructor `ctor`, else `d`.
    /// It reads a pattern's variable off a value ([`Tree::refute_guard`]).
    fn induct_field(
        &mut self,
        d: &Def,
        data: DataId,
        ctor: usize,
        field: usize,
        n: usize,
    ) -> R<DefId> {
        let g = self.ev();
        let decl = g.data(data);
        if !decl.indices().is_empty() {
            return skip("an earlier guarded arm's pattern is on an indexed family");
        }
        let np = decl.params().len();
        let mut binders: Vec<Binder> = (decl.params().iter())
            .map(|(x, ty)| Binder {
                name: x.clone(),
                icit: Icit::Implicit,
                ty: ty.clone(),
            })
            .collect();
        binders.push(Binder {
            name: "y".into(),
            icit: Icit::Explicit,
            ty: Term::data(data, (0..np).map(|j| Term::Var(np - 1 - j)).collect()),
        });
        let ft = &decl.ctors()[ctor].fields[field].1;
        let at = |to: usize| -> R<Term> {
            remap(&g, ft, np + field, to, &|l| {
                (l < np).then(|| Term::Var(to - 1 - l))
            })?
            .ok_or_else(|| {
                Stop::Skip("a pattern's field's type depends on an earlier field".into())
            })
        };
        binders.push(Binder {
            name: "d".into(),
            icit: Icit::Explicit,
            ty: at(np + 1)?,
        });
        let ret = at(np + 2)?;
        let branches: Vec<Branch> = (decl.ctors().iter().enumerate())
            .map(|(c, k)| {
                let m = k.fields.len();
                let body = if c == ctor {
                    Term::Var(m - 1 - field)
                } else {
                    Term::Var(m)
                };
                Branch {
                    names: k.fields.iter().map(|(x, _)| x.clone()).collect(),
                    body: Some(Rc::new(body)),
                }
            })
            .collect();
        let tree = Term::Case(1, data, branches.into());
        let ty = pis(&binders, ret);
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        let name: Name = format!("{}.induct.%field{n}", d.display).into();
        let span = d.rows[0].span;
        let id = kernel::declare_def(
            &mut self.kernel,
            &self.tables,
            &self.unit,
            &name,
            &ty,
            false,
            false,
            span,
        )?;
        kernel::define_group(&mut self.kernel, &self.tables, &[(id, lams(&names, tree))])?;
        Ok(id)
    }

    /// Alternative `a`'s proof below the split, made once: a term in the
    /// context of the prefix and its `after` binders.
    fn alt_sub(&mut self, x: &mut AltSplit, a: usize, splits: &mut Splits) -> R<Term> {
        if let Some(sub) = &x.subs[a] {
            return Ok(sub.clone());
        }
        let alt = &x.alts[a];
        let sub = self.induct_split(
            x.d,
            x.lay,
            x.sp,
            x.id,
            &alt.group,
            x.level + 1,
            alt.after,
            splits,
        )?;
        x.subs[a] = Some(sub.clone());
        Ok(sub)
    }

    /// Below the split of a lifted `match`'s scrutinee and of the fields
    /// opened in `nodes`, in a context of `cur` variables: the first
    /// alternative that agrees with every split so far takes this place,
    /// once its pattern's constructors are all split. Until then, the first
    /// field it has a constructor at is split by its type's lemma.
    fn alt_descend(
        &mut self,
        x: &mut AltSplit,
        splits: &mut Splits,
        nodes: &mut Vec<Open>,
        cur: usize,
    ) -> R<Term> {
        // An alternative whose condition failed here doesn't take it.
        let Some(a) = (x.alts.iter().enumerate()).position(|(i, alt)| {
            !x.failed.iter().any(|f| f.alt == i)
                && alt.pat.as_ref().is_none_or(|p| agrees(nodes, 0, p))
        }) else {
            return skip("a lifted `match`'s alternatives don't cover its type");
        };
        let next = x.alts[a].pat.as_ref().and_then(|p| unsplit(nodes, p));
        let Some((ni, k, pd)) = next else {
            return self.alt_leaf(x, splits, a, nodes, cur, None);
        };
        let g = &self.ev();
        // The field's type here; for the root, a column's: the expression it
        // matches, at `depth`.
        let (fty, target, level) = if ni == 0 {
            let target = x.scruts[k].shift(g, cur - x.depth, 0)?;
            (x.col_tys[k].shift(g, cur - x.depth, 0)?, target, None)
        } else {
            let node = nodes[ni].clone();
            let decl = g.data(node.data);
            // A later field whose type mentions this one: splitting the field
            // would need the later field's type rewritten by the split, which
            // stage 2a's lemma doesn't do.
            let fields = &decl.ctors()[node.ctor].fields;
            if let Some(j) = (k + 1..fields.len()).find(|&j| fields[j].1.mentions(j - 1 - k)) {
                return skip(format!(
                    "a later field `{}` of the constructor has a type that depends on the \
                     nested field `{}`, so it isn't split",
                    fields[j].0, fields[k].0
                ));
            }
            let np = decl.params().len();
            let mut vals: Vec<(Term, usize)> = node
                .args
                .iter()
                .map(|a| (a.clone(), node.args_at))
                .collect();
            for j in 0..k {
                vals.push((Term::Var(cur - 1 - node.fields[j]), cur));
            }
            let fty = instantiate(g, &fields[k].1, np + k, &vals, cur)?;
            let field = node.fields[k];
            (
                normal_at(g, cur, &fty)?,
                Term::Var(cur - 1 - field),
                Some(field),
            )
        };
        let Term::Data(fd, fargs) = fty.strip_loc() else {
            return skip(if ni == 0 {
                "a lifted `match`'s scrutinee isn't of a data type"
            } else {
                "a nested pattern's field isn't of a data type"
            });
        };
        let fd = *fd;
        if fd != pd {
            return skip("a nested pattern isn't of its field's type");
        }
        if !g.data(fd).indices().is_empty() {
            return skip(if ni == 0 {
                "a lifted `match` on an indexed family isn't split"
            } else {
                "a nested pattern on an indexed family isn't split"
            });
        }
        let fargs: Vec<Term> = fargs.iter().map(|a| (**a).clone()).collect();
        let goal = x.goal.shift(g, cur - x.depth, 0)?;
        let split = match splits.get(&fd) {
            Some(s) => *s,
            None => {
                let s = self.induct_declare_split(x.d, fd, splits.len() + 1)?;
                splits.insert(fd, s);
                s
            }
        };
        let mut out = Term::Def(split);
        for a in fargs.iter().cloned() {
            out = Term::app_icit(out, a, Icit::Implicit);
        }
        out = Term::app(out, goal);
        out = Term::app(out, target);
        for c in 0..self.kernel.data(fd).ctors().len() {
            let m = self.kernel.data(fd).ctors()[c].fields.len();
            let open = Open::new(fd, c, m, fargs.clone(), Some((ni, k, level)), cur);
            nodes.push(open);
            nodes[ni].kids[k] = Some(nodes.len() - 1);
            let body = self.alt_descend(x, splits, nodes, cur + m + 1);
            nodes.pop();
            nodes[ni].kids[k] = None;
            out = Term::app(out, lams(&self.field_names(fd, c), body?));
        }
        Ok(out)
    }

    /// Alternative `a`'s proof where every constructor of its pattern is
    /// split: its variables are the values the splits gave, its equation
    /// `e = pattern` is built from theirs by `J`, and each hypothesis that
    /// an earlier alternative `p` didn't match, `(vars) → v = p → Void`, is
    /// proved where the value here and `p` differ in a constructor, bound by
    /// a `let`.
    ///
    /// A guarded alternative's condition `c` is split first, by
    /// `Bool.inspect` (SW-5492): where it holds, `guard` is its proof
    /// (`c = True`, at `cur`); where it fails, the alternatives after it
    /// take the place, with the fact `c = False` for their hypotheses
    /// about it ([`Self::alt_failed`]).
    fn alt_leaf(
        &mut self,
        x: &mut AltSplit,
        splits: &mut Splits,
        a: usize,
        nodes: &[Open],
        cur: usize,
        guard: Option<Term>,
    ) -> R<Term> {
        let sub = self.alt_sub(x, a, splits)?;
        let alts = x.alts;
        let alt = &alts[a];
        let depth = x.depth;
        let g = &self.ev();
        // Each column's value here and its equation `e = value`.
        let mut cols: Vec<(Term, Term)> = Vec::new();
        for (k, e) in x.scruts.iter().enumerate() {
            cols.push(match nodes[0].kids[k] {
                Some(c) => node_proof(g, x.scruts, depth, nodes, c, cur)?,
                None => (e.shift(g, cur - depth, 0)?, Term::Refl),
            });
        }
        let proof = match cols.as_slice() {
            [(_, proof)] => proof.clone(),
            _ => tuple_proof(g, x, &cols, cur)?,
        };
        // The pattern's variables, each the value here and the node it is,
        // if a split made it one.
        let mut vs: Vec<(Term, Option<usize>)> = Vec::new();
        if let Some(p) = &alt.pat {
            let mut found = Vec::new();
            values(nodes, 0, p, cur, &cols, &mut found)?;
            if found.len() != alt.order.len() {
                return skip("a lifted `match`'s alternative's variables aren't its pattern's");
            }
            let mut placed = vec![None; found.len()];
            for (v, &at) in found.into_iter().zip(&alt.order) {
                placed[at] = Some(v);
            }
            vs = placed.into_iter().flatten().collect();
        }
        let from = alt.eq.map_or(depth, |h| h + 1);
        if alt.eq.is_some_and(|h| h - depth != vs.len()) {
            return skip("a lifted `match`'s alternative's variables aren't its pattern's");
        }
        let nh = alt.after - from;
        if alt.hyps.len() != nh {
            return skip("a lifted `match`'s alternative's hypotheses couldn't be read");
        }
        // The alternative's binder at level `l`, where `j` hypotheses are
        // bound after the `cur` variables.
        let at = |g: &Ev, l: usize, j: usize| -> R<Term> {
            Ok(if l < depth {
                Term::Var(cur + j - 1 - l)
            } else if l < depth + vs.len() {
                vs[l - depth].0.shift(g, j, 0)?
            } else if l < from {
                proof.shift(g, j, 0)?
            } else {
                Term::Var(j - 1 - (l - from))
            })
        };
        if alt.hyps.last() == Some(&AltHyp::Guard) && guard.is_none() {
            // The condition, the last binder, at the values here; it is
            // about the variables, not the hypotheses before it.
            let level = alt.after - 1;
            let (_, _, ty) = &alt.group[0].1.binders[level];
            let cond = remap(g, ty, level, cur, &|l| {
                if l < from { at(g, l, 0).ok() } else { None }
            })?
            .ok_or_else(|| Stop::Skip("an alternative's condition couldn't be moved".into()))?;
            let blib = self.branch_lib()?;
            let Some((c, true)) = blib.bool_test(&cond) else {
                return skip(
                    "a lifted `match`'s guarded alternative's condition is a proposition, which \
                     isn't split",
                );
            };
            let goal = x.goal.shift(g, cur - depth, 0)?;
            let failed_ty = Term::Eq(
                Some(Rc::new(blib.bool_ty())),
                Rc::new(c.shift(g, 1, 0)?),
                Rc::new(blib.bool_value(false)),
            );
            // Depth: one level; the call passes `Some` guard, so it skips
            // this branch.
            let yes = self.alt_leaf(x, splits, a, nodes, cur + 1, Some(Term::Var(0)))?;
            x.failed.push(Failed {
                alt: a,
                proof: Term::Var(0),
                ty: failed_ty,
                at: cur + 1,
            });
            let no = self.alt_descend(x, splits, &mut nodes.to_vec(), cur + 1);
            x.failed.pop();
            let lam = |body: Term| {
                Term::Lam(
                    "h".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                )
            };
            return self.induct_inspect(x.sp, c, goal, lam(yes), lam(no?));
        }
        let mut lets: Vec<(Name, Term, Term)> = Vec::new();
        for j in 0..nh {
            let level = from + j;
            let binders = &alt.group[0].1.binders;
            let (name, _, ty) = &binders[level];
            let g = &self.ev();
            // On several expressions an overlap hypothesis's equations on
            // the variables are untyped, and one whose variable is replaced
            // by a constructor's value here (`[]`) would have a type the
            // kernel can't infer.
            let mut typed = ty.clone();
            if x.scruts.len() > 1 {
                for (l, (_, _, var_ty)) in binders.iter().enumerate().skip(depth).take(vs.len()) {
                    let var_ty = var_ty.shift(g, level - l, 0)?;
                    typed = typed_equations(g, &typed, &Term::Var(level - 1 - l), &var_ty, 0)?;
                }
            }
            let here =
                remap(g, &typed, level, cur + j, &|l| at(g, l, j).ok())?.ok_or_else(|| {
                    Stop::Skip("an alternative's hypothesis couldn't be moved".into())
                })?;
            let value = match alt.hyps[j] {
                AltHyp::Guard => (guard.as_ref())
                    .ok_or_else(|| Stop::Skip("an alternative's condition wasn't split".into()))?
                    .shift(g, j, 0)?,
                AltHyp::NotGuard { row } => {
                    let fact = self.alt_failed(x, row)?;
                    let n = cur + j;
                    let g = &self.ev();
                    let ty = fact.ty.shift(g, n - fact.at, 0)?;
                    if !same_type(g, n, &ty, &here)? {
                        return skip(
                            "a lifted `match`'s alternative's hypothesis that an earlier \
                             guarded one's condition failed isn't the failure its split gave",
                        );
                    }
                    fact.proof.shift(g, n - fact.at, 0)?
                }
                // Where the earlier alternative's pattern matches the
                // value here, its condition was split and failed.
                AltHyp::Overlap { row, guarded: true } => {
                    let fact = Some(self.alt_failed(x, row));
                    let at = (j, cur);
                    self.alt_refute(x, splits, a, ty, &here, at, nodes, &vs, &cols, fact)?
                }
                _ => {
                    let at = (j, cur);
                    self.alt_refute(x, splits, a, ty, &here, at, nodes, &vs, &cols, None)?
                }
            };
            lets.push((name.clone(), here, value));
        }
        let g = &self.ev();
        let q = x.lay.prefix();
        let to = q + cur + nh;
        let mut body = remap(g, &sub, q + alt.after, to, &|l| {
            if l < q {
                Some(Term::Var(to - 1 - l))
            } else {
                at(g, l - q, nh).ok()
            }
        })?
        .ok_or_else(|| Stop::Skip("a lifted `match`'s alternative couldn't be moved".into()))?;
        for (name, ty, value) in lets.into_iter().rev() {
            body = Term::let_(name, ty, value, body);
        }
        Ok(body)
    }

    /// A proof of an alternative's hypothesis `(vars) → v = p → Void`
    /// (`ty` as stated, `here` at the leaf, after `j` hypotheses), where
    /// `v` is the scrutinee (a catch-all's) or one of the alternative's
    /// variables: `J` with the hidden definition that tells `p` from the
    /// value here (`Unit` for that value, `Void` for `p`), carried along
    /// the scrutinee's equation for the former.
    ///
    /// About an earlier guarded alternative (`fact`, the failure of its
    /// condition where it was split above, if it was), the hypothesis ends
    /// `c = False` instead: from `Void` where the value differs from `p`,
    /// else from the failure ([`Self::alt_guard_failed`]).
    #[allow(clippy::too_many_arguments)]
    fn alt_refute(
        &mut self,
        x: &AltSplit,
        splits: &mut Splits,
        a: usize,
        ty: &Term,
        here: &Term,
        (j, cur): (usize, usize),
        nodes: &[Open],
        vs: &[(Term, Option<usize>)],
        cols: &[(Term, Term)],
        fact: Option<R<Failed>>,
    ) -> R<Term> {
        let alt = &x.alts[a];
        let g = &self.ev();
        let (Some((nv, eqs, _)), Some((_, patterns, tail))) =
            (hyp_parts(g, ty), hyp_parts(g, here))
        else {
            return skip("an alternative's hypothesis isn't `v = pattern → Void`");
        };
        let neq = eqs.len();
        if patterns.len() != neq {
            return skip("an alternative's hypothesis isn't `v = pattern → Void`");
        }
        // The first equation, from the last, whose value here differs from
        // its pattern in a constructor: about one of the variables (by its
        // level in the hypothesis's own context), or about a scrutinee.
        let mut found = None;
        let mut why = None;
        // The value an earlier guarded alternative's pattern matches, where
        // its condition failed: the equation, the value, its node, and the
        // column it is, if it is one.
        let mut matched = None;
        for i in (0..neq).rev() {
            let (lhs, _) = &eqs[i];
            let own = alt.eq.map_or(x.depth, |h| h + 1) + j + nv + i;
            let var = match lhs.strip_loc() {
                Term::Var(ix) if *ix < own => (own - 1 - ix).checked_sub(x.depth),
                _ => None,
            }
            .filter(|&i| i < vs.len());
            let col = match x.scruts {
                [_] => Some(0),
                _ => (0..x.scruts.len()).find(|&k| {
                    (x.scruts[k].shift(g, own - x.depth, 0))
                        .is_ok_and(|e| stitchwort_core::value::same_term(lhs, &e))
                }),
            };
            let node = |c: usize| -> R<(DataId, Vec<Term>)> {
                let n = &nodes[c];
                let args: Vec<Term> = (n.args.iter())
                    .map(|t| t.shift(g, cur - n.args_at, 0))
                    .collect::<std::result::Result<_, _>>()?;
                Ok((n.data, args))
            };
            let (mine, (data, args), transport) = match (var, col) {
                (Some(i), _) => {
                    let Some(c) = vs[i].1 else {
                        why.get_or_insert(
                            "an alternative's hypothesis is about a variable that no split takes \
                             apart, so it isn't proved",
                        );
                        continue;
                    };
                    (vs[i].0.clone(), node(c)?, None)
                }
                (None, Some(k)) if alt.pat.is_none() => {
                    let Some(c) = nodes[0].kids[k] else {
                        why.get_or_insert(
                            "a lifted `match`'s alternative follows one that a value it takes \
                             doesn't differ from in a constructor, so its hypothesis isn't \
                             proved",
                        );
                        continue;
                    };
                    (cols[k].0.clone(), node(c)?, Some(k))
                }
                _ => {
                    why.get_or_insert(
                        "an alternative's hypothesis isn't about its scrutinee or its \
                         variables, so it isn't proved",
                    );
                    continue;
                }
            };
            let mut path = Vec::new();
            let Some(at) = clash(g, &mine, &patterns[i].1, &mut path) else {
                matched.get_or_insert((i, mine.clone(), (data, args.clone()), transport));
                why.get_or_insert(
                    "a lifted `match`'s alternative follows one that a value it takes doesn't \
                     differ from in a constructor, so its hypothesis isn't proved",
                );
                continue;
            };
            found = Some((i, data, args, transport, path, at));
            break;
        }
        let Some((i, data, args, transport, path, at)) = found else {
            if let (Some(fact), Some(m)) = (fact, matched) {
                let fact = &fact?;
                let parts = (nv, neq, &patterns[..], &tail);
                return self.alt_guard_failed(x, splits, parts, (j, cur), m, cols, fact);
            }
            return skip(why.unwrap_or("an alternative's hypothesis isn't `v = pattern → Void`"));
        };
        let inst = apart_instance(g, &path, &at, &args, cur)?;
        let disc = self.induct_apart(x.d, &mut splits.discs, data, &path, &at, inst.as_deref())?;
        let args = if inst.is_some() { Vec::new() } else { args };
        let g = &self.ev();
        let registry = g.env.registry();
        let (Some(unit), Some((_, trivial))) = (
            registry.data(Builtin::Unit),
            registry.ctor(Builtin::Trivial),
        ) else {
            return skip("no `Unit`");
        };
        // Under the `j` hypotheses and this one's variables and equations.
        let under = j + nv + neq;
        let applied = |y: Term, extra: usize| -> R<Term> {
            let mut t = Term::Def(disc);
            for a in &args {
                t = Term::app_icit(t, a.shift(g, under + extra, 0)?, Icit::Implicit);
            }
            Ok(Term::app(t, y))
        };
        let lam = |x: &str, body: Term| {
            Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
        };
        let trivial = Term::Ctor(unit, trivial, Vec::new());
        // `disc v`: by computation for a variable, which is the value here;
        // for the scrutinee, from its equation turned round.
        let got = if let Some(k) = transport {
            let (e, proof) = (&x.scruts[k], &cols[k].1);
            let e = e.shift(g, cur - x.depth + under, 0)?;
            let m1 = lam(
                "y",
                lam(
                    "e",
                    Term::Pi(
                        "w".into(),
                        Icit::Explicit,
                        Rc::new(applied(Term::Var(1), 2)?),
                        Rc::new(applied(e.shift(g, 3, 0)?, 3)?),
                        ProofMark::Unknown,
                    ),
                ),
            );
            Term::app(
                Term::J(
                    Rc::new(m1),
                    Rc::new(lam("w", Term::Var(0))),
                    Rc::new(proof.shift(g, under, 0)?),
                    ProofMark::Unknown,
                ),
                trivial,
            )
        } else {
            trivial
        };
        let m2 = lam("y", lam("e", applied(Term::Var(1), 2)?));
        let void = Term::J(
            Rc::new(m2),
            Rc::new(got),
            Rc::new(Term::Var(neq - 1 - i)),
            ProofMark::Unknown,
        );
        // About a guarded alternative: its condition's failure, `c = False`,
        // follows from `Void`.
        let void = match fact {
            Some(_) => self.branch_lib()?.exfalso(tail, void),
            None => void,
        };
        let names: Vec<(Name, Icit)> = (0..nv + neq)
            .map(|i| (format!("x{i}").into(), Icit::Explicit))
            .collect();
        Ok(lams(&names, void))
    }

    /// The failure of the condition of the alternative that is the
    /// helper's row `row`, split above here ([`Self::alt_leaf`]).
    fn alt_failed(&self, x: &AltSplit, row: usize) -> R<Failed> {
        let alt = x.alts.iter().position(|a| a.choice == row);
        (x.failed.iter().rev())
            .find(|f| Some(f.alt) == alt)
            .cloned()
            .ok_or_else(|| {
                Stop::Skip(
                    "a lifted `match`'s alternative takes a hypothesis about an earlier guarded \
                     one whose condition isn't tested where its pattern matches"
                        .into(),
                )
            })
    }

    /// A proof of a hypothesis `(vars) → v = p → c = False` about an
    /// earlier guarded alternative whose pattern `p` matches the value
    /// here, `mine`, so its condition was split above and failed: `fact`,
    /// `c = False` at the values here. Along the equation by `J`, with
    /// motive `y => c[proj y] = False`, where `proj y` reads each of the
    /// variables off `y` by hidden projections (`%fieldN`): at `mine` they
    /// compute to the values here, at `p` to the variables. A catch-all's
    /// equation is about the scrutinee, so the fact is first carried from
    /// `mine` to it along the scrutinee's equation, turned round.
    /// `parts` are the hypothesis's variables' and equations' counts, the
    /// equations' patterns and the conclusion; `m` is the equation, the
    /// value, its node's type and the column it is, if one.
    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    fn alt_guard_failed(
        &mut self,
        x: &AltSplit,
        splits: &mut Splits,
        (nv, neq, patterns, tail): (usize, usize, &[(Term, Term)], &Term),
        (j, cur): (usize, usize),
        (i, mine, (_, args), transport): (usize, Term, (DataId, Vec<Term>), Option<usize>),
        cols: &[(Term, Term)],
        fact: &Failed,
    ) -> R<Term> {
        if neq != 1 || i != 0 {
            return skip(
                "a hypothesis about an earlier guarded alternative of a `match` on several \
                 expressions isn't proved",
            );
        }
        // Under the `j` hypotheses before it, its variables and equation.
        let base = cur + j;
        let n = base + nv + 1;
        let mut places: Vec<Option<Place>> = vec![None; nv];
        find_places(
            &patterns[0].1,
            base + nv,
            base,
            0,
            &mut Vec::new(),
            &mut places,
        );
        // The conclusion with each variable read off `y`, a term at `to`.
        let at_y = |e: &mut Elaborator, splits: &mut Splits, y: &Term, to: usize| -> R<Term> {
            let g = &e.ev();
            let x_at = mine.shift(g, to - cur, 0)?;
            let args_at = (args.iter())
                .map(|a| Ok(a.shift(g, to - cur, 0)?))
                .collect::<R<Vec<Term>>>()?;
            let mut read = Vec::new();
            for place in &places {
                read.push(match place {
                    Some((_, path)) => Some(e.induct_project(
                        x.d,
                        &mut splits.fields,
                        &mut Vec::new(),
                        y.clone(),
                        &x_at,
                        &args_at,
                        path,
                        to,
                    )?),
                    None => None,
                });
            }
            let g = &e.ev();
            remap(g, tail, n, to, &|l| {
                if l < base {
                    Some(Term::Var(to - 1 - l))
                } else if l < base + nv {
                    read[l - base].clone()
                } else {
                    None
                }
            })?
            .ok_or_else(|| {
                Stop::Skip(
                    "an earlier guarded alternative's condition uses a variable its pattern \
                     doesn't bind"
                        .into(),
                )
            })
        };
        let lam = |x: &str, body: Term| {
            Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
        };
        // The fact is the conclusion at `mine`, by computation.
        let g = &self.ev();
        let mine_n = mine.shift(g, n - cur, 0)?;
        let fact_ty = fact.ty.shift(g, n - fact.at, 0)?;
        let mut proof = fact.proof.shift(g, n - fact.at, 0)?;
        let at_mine = at_y(self, splits, &mine_n, n)?;
        if !same_type(&self.ev(), n, &fact_ty, &at_mine)? {
            return skip(
                "an earlier guarded alternative's failed condition isn't its condition at the \
                 values here",
            );
        }
        let motive_body = at_y(self, splits, &Term::Var(1), n + 2)?;
        let g = &self.ev();
        if let Some(k) = transport {
            // `J (y _ => M y → M e) (w => w) (e = mine) fact`: `M e`.
            let e = x.scruts[k].shift(g, n - x.depth, 0)?;
            let to_e = at_y(self, splits, &e.shift(&self.ev(), 3, 0)?, n + 3)?;
            let g = &self.ev();
            let m1 = lam(
                "y",
                lam(
                    "e",
                    Term::Pi(
                        "w".into(),
                        Icit::Explicit,
                        Rc::new(motive_body.clone()),
                        Rc::new(to_e),
                        ProofMark::Unknown,
                    ),
                ),
            );
            let col = cols[k].1.shift(g, n - cur, 0)?;
            proof = Term::app(
                Term::J(
                    Rc::new(m1),
                    Rc::new(lam("w", Term::Var(0))),
                    Rc::new(col),
                    ProofMark::Unknown,
                ),
                proof,
            );
        }
        // Along the hypothesis's equation, the innermost binder.
        let body = Term::J(
            Rc::new(lam("y", lam("e", motive_body))),
            Rc::new(proof),
            Rc::new(Term::Var(0)),
            ProofMark::Unknown,
        );
        let names: Vec<(Name, Icit)> = (0..nv + 1)
            .map(|i| (format!("x{i}").into(), Icit::Explicit))
            .collect();
        Ok(lams(&names, body))
    }

    /// A hidden lemma `f.induct.%splitN` that splits a value of `data`:
    /// `[params] → (P: Prop) → (x: data params) → ((fields) → x = C fields
    /// → P) → … → P`, by a case on `x`.
    fn induct_declare_split(&mut self, d: &Def, data: DataId, n: usize) -> R<DefId> {
        let g = &self.ev();
        let decl = g.data(data);
        let np = decl.params().len();
        let k = decl.ctors().len();
        let mut binders: Vec<Binder> = decl
            .params()
            .iter()
            .map(|(x, ty)| Binder {
                name: x.clone(),
                icit: Icit::Implicit,
                ty: ty.clone(),
            })
            .collect();
        binders.push(Binder {
            name: "P".into(),
            icit: Icit::Explicit,
            ty: Term::Sort(Sort::Prop),
        });
        let params_at =
            |depth: usize| -> Vec<Term> { (0..np).map(|j| Term::Var(depth - 1 - j)).collect() };
        binders.push(Binder {
            name: "x".into(),
            icit: Icit::Explicit,
            ty: Term::data(data, params_at(np + 1)),
        });
        for (i, ctor) in decl.ctors().iter().enumerate() {
            let at = np + 2 + i;
            let m = ctor.fields.len();
            let mut fields = Vec::new();
            for (f, (x, ty)) in ctor.fields.iter().enumerate() {
                let to = at + f;
                let ty = remap(g, ty, np + f, to, &|l| {
                    Some(if l < np {
                        Term::Var(to - 1 - l)
                    } else {
                        Term::Var(to - 1 - (l + 2 + i))
                    })
                })?
                .ok_or_else(|| Stop::Skip("a constructor's field type couldn't be read".into()))?;
                fields.push(Binder {
                    name: x.clone(),
                    icit: Icit::Explicit,
                    ty,
                });
            }
            let de = at + m;
            let eq = Term::Eq(
                Some(Rc::new(Term::data(data, params_at(de)))),
                Rc::new(Term::Var(de - 1 - (np + 1))),
                Rc::new(Term::ctor(
                    data,
                    i,
                    (0..m).map(|f| Term::Var(m - 1 - f)).collect(),
                )),
            );
            fields.push(Binder {
                name: "e".into(),
                icit: Icit::Explicit,
                ty: eq,
            });
            let p = Term::Var(de + 1 - 1 - np);
            binders.push(Binder {
                name: format!("case{}", i + 1).into(),
                icit: Icit::Explicit,
                ty: pis(&fields, p),
            });
        }
        let top = np + 2 + k;
        let ty = pis(&binders, Term::Var(top - 1 - np));
        let branches: Vec<Branch> = decl
            .ctors()
            .iter()
            .enumerate()
            .map(|(i, ctor)| {
                let m = ctor.fields.len();
                let depth = top + m;
                let mut body = Term::Var(depth - 1 - (np + 2 + i));
                for f in 0..m {
                    body = Term::app(body, Term::Var(m - 1 - f));
                }
                Branch {
                    names: ctor.fields.iter().map(|(x, _)| x.clone()).collect(),
                    body: Some(Rc::new(Term::app(body, Term::Refl))),
                }
            })
            .collect();
        let tree = Term::Case(top - 1 - (np + 1), data, branches.into());
        let names: Vec<(Name, Icit)> = binders.iter().map(|b| (b.name.clone(), b.icit)).collect();
        let name: Name = format!("{}.induct.%split{n}", d.display).into();
        let span = d.rows[0].span;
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
        kernel::define_group(&mut self.kernel, &self.tables, &[(id, lams(&names, tree))])?;
        Ok(id)
    }

    /// A constructor's fields' names, then `e` for its equation.
    fn field_names(&self, data: DataId, ctor: usize) -> Vec<(Name, Icit)> {
        let mut names: Vec<(Name, Icit)> = self.kernel.data(data).ctors()[ctor]
            .fields
            .iter()
            .map(|(x, _)| (x.clone(), Icit::Explicit))
            .collect();
        names.push(("e".into(), Icit::Explicit));
        names
    }
}

/// A lifted `match` alternative's pattern, as its equation `e = pattern`
/// states it: a constructor applied to variables or to constructors, a
/// number being `Zero` or `Succ` of the number before it.
#[derive(Clone)]
enum Pat {
    Leaf,
    Node {
        data: DataId,
        ctor: usize,
        fields: Vec<Pat>,
    },
}

/// The largest number literal a pattern is split for, one `Succ` at a
/// time: each is a split of its own in the proof.
const LITERAL_LIMIT: u32 = 64;

/// `t`, the right side of an alternative's equation with `n` variables, as
/// a pattern; `seen` gets the position of each variable, left to right.
fn parse_pat(t: &Term, n: usize, nat: Option<DataId>, seen: &mut Vec<usize>) -> Option<Pat> {
    match t.strip_loc() {
        Term::Var(i) if *i < n && !seen.contains(&(n - 1 - i)) => {
            seen.push(n - 1 - i);
            Some(Pat::Leaf)
        }
        Term::Ctor(data, ctor, xs) => {
            let fields = xs
                .iter()
                .map(|x| parse_pat(x, n, nat, seen))
                .collect::<Option<Vec<_>>>()?;
            Some(Pat::Node {
                data: *data,
                ctor: *ctor,
                fields,
            })
        }
        Term::Nat(k) if **k <= LITERAL_LIMIT.into() => {
            let nat = nat?;
            let mut pat = Pat::Node {
                data: nat,
                ctor: 0,
                fields: Vec::new(),
            };
            for _ in 0..k.to_u32_digits().first().copied().unwrap_or(0) {
                pat = Pat::Node {
                    data: nat,
                    ctor: 1,
                    fields: vec![pat],
                };
            }
            Some(pat)
        }
        _ => None,
    }
}

/// Whether a pattern has a number literal above [`LITERAL_LIMIT`].
fn big_literal(t: &Term) -> bool {
    match t.strip_loc() {
        Term::Nat(k) => **k > LITERAL_LIMIT.into(),
        Term::Ctor(_, _, xs) => xs.iter().any(|x| big_literal(x)),
        _ => false,
    }
}

/// The hidden definitions the proof of `f.induct` shares: the lemma that
/// splits each data type (`%splitN`), and those that tell a constructor
/// apart (`%apartN`), by the constructors on the way to it, and those that
/// read a constructor's field (`%fieldN`), by the constructor and field.
#[derive(Default)]
struct Splits {
    data: HashMap<DataId, DefId>,
    discs: HashMap<String, DefId>,
    fields: HashMap<String, DefId>,
}

impl Splits {
    fn get(&self, data: &DataId) -> Option<&DefId> {
        self.data.get(data)
    }

    fn insert(&mut self, data: DataId, id: DefId) {
        self.data.insert(data, id);
    }

    fn len(&self) -> usize {
        self.data.len()
    }

    fn made(&self) -> Vec<DefId> {
        (self.data.values().chain(self.discs.values()))
            .chain(self.fields.values())
            .copied()
            .collect()
    }
}

/// One alternative of a lifted `match`: its cases, how many binders its
/// proof has (`after`), and its pattern and the level of its equation `e =
/// pattern` (none for a catch-all).
struct Alt<'c> {
    choice: usize,
    group: Vec<(usize, &'c Case)>,
    after: usize,
    pat: Option<Pat>,
    eq: Option<usize>,
    /// The position among the alternative's variables of each of its
    /// pattern's, left to right.
    order: Vec<usize>,
    /// What each of its hypotheses after the equation says.
    hyps: Vec<AltHyp>,
}

/// A guarded alternative's condition that failed where the split has got
/// to: the alternative, and a proof of `c = False` and its type, in a
/// context of `at` variables.
#[derive(Clone)]
struct Failed {
    alt: usize,
    proof: Term,
    ty: Term,
    at: usize,
}

/// A lifted `match`'s split ([`Elaborator::alt_descend`]): the
/// expressions it matches, `scruts`, of types `col_tys` (normalised), and
/// the goal, at `depth`, and its alternatives' proofs, each made once.
struct AltSplit<'a, 'c> {
    d: &'a Def,
    lay: &'a Layout,
    sp: &'a Splitters,
    id: DefId,
    level: usize,
    depth: usize,
    scruts: &'a [Term],
    col_tys: &'a [Term],
    goal: &'a Term,
    alts: &'a [Alt<'c>],
    subs: Vec<Option<Term>>,
    /// The guards that failed on the way here, innermost last.
    failed: Vec<Failed>,
}

/// The data type of the root of a lifted `match`'s split: the tuple of the
/// expressions it matches, never itself split, whose fields are those
/// expressions. A pattern of an alternative is one on it.
const ROOT: DataId = DataId(usize::MAX);

/// A constructor split out of an expression a lifted `match` matches, or
/// out of a field of another such: where its fields are bound, and those
/// split again. Node 0 is the root ([`ROOT`]), whose kids are the
/// expressions split, and which binds nothing.
#[derive(Clone)]
struct Open {
    data: DataId,
    ctor: usize,
    /// The data type's arguments, in a context of `args_at` variables.
    args: Vec<Term>,
    args_at: usize,
    kids: Vec<Option<usize>>,
    /// Levels of its fields, and of its equation `target = C fields`.
    fields: Vec<usize>,
    eq: usize,
    /// The node and field it was split out of, and that field's level
    /// (none for an expression the `match` matches, the root's field; no
    /// parent: the root).
    parent: Option<(usize, usize, Option<usize>)>,
}

impl Open {
    fn new(
        data: DataId,
        ctor: usize,
        m: usize,
        args: Vec<Term>,
        parent: Option<(usize, usize, Option<usize>)>,
        at: usize,
    ) -> Open {
        Open {
            data,
            ctor,
            args,
            args_at: at,
            kids: vec![None; m],
            fields: (at..at + m).collect(),
            eq: at + m,
            parent,
        }
    }
}

/// Whether pattern `p` takes the value node `i` stands for, as far as the
/// splits go.
fn agrees(nodes: &[Open], i: usize, p: &Pat) -> bool {
    match p {
        Pat::Leaf => true,
        Pat::Node { ctor, fields, .. } => {
            *ctor == nodes[i].ctor
                && fields.len() == nodes[i].kids.len()
                && (fields.iter().zip(&nodes[i].kids))
                    .all(|(f, kid)| kid.is_none_or(|c| agrees(nodes, c, f)))
        }
    }
}

/// The part of pattern `p` at node `i`, if `p` has a constructor there.
fn pat_at<'p>(nodes: &[Open], i: usize, p: &'p Pat) -> Option<&'p Pat> {
    let Some((parent, k, _)) = nodes[i].parent else {
        return Some(p);
    };
    match pat_at(nodes, parent, p)? {
        Pat::Node { fields, .. } => fields.get(k),
        Pat::Leaf => None,
    }
}

/// The first field (by node, then field) where pattern `p` has a
/// constructor that isn't split yet, and that constructor's type.
fn unsplit(nodes: &[Open], p: &Pat) -> Option<(usize, usize, DataId)> {
    for i in 0..nodes.len() {
        let Some(Pat::Node { fields, .. }) = pat_at(nodes, i, p) else {
            continue;
        };
        for (k, f) in fields.iter().enumerate() {
            if let (None, Pat::Node { data, .. }) = (nodes[i].kids[k], f) {
                return Some((i, k, *data));
            }
        }
    }
    None
}

/// The values of pattern `p`'s variables at node `i`, in a context of `cur`
/// variables, left to right: each a field (for the root, the column's
/// value in `cols`), or the term of the node split out of it.
fn values(
    nodes: &[Open],
    i: usize,
    p: &Pat,
    cur: usize,
    cols: &[(Term, Term)],
    out: &mut Vec<(Term, Option<usize>)>,
) -> R<()> {
    let Pat::Node { fields, .. } = p else {
        return skip("a nested pattern isn't a constructor");
    };
    for (k, f) in fields.iter().enumerate() {
        match (f, nodes[i].kids[k]) {
            (Pat::Node { .. }, Some(c)) => values(nodes, c, f, cur, cols, out)?,
            (Pat::Node { .. }, None) => return skip("a nested pattern isn't split"),
            (Pat::Leaf, Some(c)) => out.push((node_term(nodes, c, cur), Some(c))),
            (Pat::Leaf, None) if i == 0 => out.push((cols[k].0.clone(), None)),
            (Pat::Leaf, None) => out.push((Term::Var(cur - 1 - nodes[i].fields[k]), None)),
        }
    }
    Ok(())
}

/// The value node `i` stands for, in a context of `cur` variables.
fn node_term(nodes: &[Open], i: usize, cur: usize) -> Term {
    let node = &nodes[i];
    let args = (node.fields.iter().zip(&node.kids))
        .map(|(&l, kid)| match kid {
            Some(c) => node_term(nodes, *c, cur),
            None => Term::Var(cur - 1 - l),
        })
        .collect();
    Term::ctor(node.data, node.ctor, args)
}

/// The term of node `i` and a proof `target = term` of it, from the
/// equations bound on the way, in a context of `cur` variables; a root's
/// field's target is its expression in `scruts`, at `depth`.
fn node_proof(
    g: &Ev,
    scruts: &[Term],
    depth: usize,
    nodes: &[Open],
    i: usize,
    cur: usize,
) -> R<(Term, Term)> {
    let node = &nodes[i];
    let target = match node.parent {
        Some((_, _, Some(l))) => Term::Var(cur - 1 - l),
        Some((_, k, None)) => scruts[k].shift(g, cur - depth, 0)?,
        None => return skip("the root of a `match`'s split isn't a value"),
    };
    let mut args: Vec<Term> = node
        .fields
        .iter()
        .map(|&l| Term::Var(cur - 1 - l))
        .collect();
    let mut proof = Term::Var(cur - 1 - node.eq);
    let ty = Term::data(
        node.data,
        node.args
            .iter()
            .map(|a| a.shift(g, cur - node.args_at, 0))
            .collect::<std::result::Result<Vec<_>, _>>()?,
    );
    for k in 0..args.len() {
        let Some(c) = node.kids[k] else { continue };
        let (t, p) = node_proof(g, scruts, depth, nodes, c, cur)?;
        let mut shifted = Vec::new();
        for (j, a) in args.iter().enumerate() {
            shifted.push(if j == k {
                Term::Var(1)
            } else {
                a.shift(g, 2, 0)?
            });
        }
        let motive = Term::Lam(
            "z".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "e".into(),
                Icit::Explicit,
                Rc::new(Term::Eq(
                    Some(Rc::new(ty.shift(g, 2, 0)?)),
                    Rc::new(target.shift(g, 2, 0)?),
                    Rc::new(Term::ctor(node.data, node.ctor, shifted)),
                )),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        proof = Term::J(
            Rc::new(motive),
            Rc::new(proof),
            Rc::new(p),
            ProofMark::Unknown,
        );
        args[k] = t;
    }
    Ok((Term::ctor(node.data, node.ctor, args), proof))
}

/// The `n` components of `t`, a tuple `(t1, t2, …)` nested to the right.
fn untuple(pair: (DataId, usize), t: &Term, n: usize) -> Option<Vec<Term>> {
    let mut out = Vec::new();
    let mut t = t.clone();
    while out.len() + 1 < n {
        let Term::Ctor(d, c, xs) = t.strip_loc() else {
            return None;
        };
        let [a, rest] = xs.as_slice() else {
            return None;
        };
        if (*d, *c) != pair {
            return None;
        }
        out.push((**a).clone());
        t = (**rest).clone();
    }
    out.push(t);
    Some(out)
}

/// A proof of `(e1, e2, …) = (v1, v2, …)` from each column's `ek = vk`
/// (`cols`, in a context of `cur` variables), one `J` for each column
/// split: an alternative's equation on several expressions.
fn tuple_proof(g: &Ev, x: &AltSplit, cols: &[(Term, Term)], cur: usize) -> R<Term> {
    let pair = tuple_parts(g)?;
    let up = |t: &Term, by: usize| t.shift(g, by, 0);
    let es: Vec<Term> = (x.scruts.iter())
        .map(|e| up(e, cur - x.depth))
        .collect::<std::result::Result<_, _>>()?;
    let tys: Vec<Term> = (x.col_tys.iter())
        .map(|t| up(t, cur - x.depth + 2))
        .collect::<std::result::Result<_, _>>()?;
    let ty = Rc::new(tuple_ty(pair.0, &tys));
    let lhs = Rc::new(up(&tuple(pair, &es), 2)?);
    let mut rhs = es.clone();
    let mut proof = Term::Refl;
    for (k, (value, eq)) in cols.iter().enumerate() {
        if matches!(eq, Term::Refl) {
            continue;
        }
        let mut under: Vec<Term> = (rhs.iter())
            .map(|t| up(t, 2))
            .collect::<std::result::Result<_, _>>()?;
        under[k] = Term::Var(1);
        let motive = Term::Lam(
            "z".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "e".into(),
                Icit::Explicit,
                Rc::new(Term::Eq(
                    Some(ty.clone()),
                    lhs.clone(),
                    Rc::new(tuple(pair, &under)),
                )),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        proof = Term::J(
            Rc::new(motive),
            Rc::new(proof),
            Rc::new(eq.clone()),
            ProofMark::Unknown,
        );
        rhs[k] = value.clone();
    }
    Ok(proof)
}

/// What [`hyp_parts`] reads off a hypothesis.
type HypParts = (usize, Vec<(Term, Term)>, Term);

/// A hypothesis `(vars) → v1 = p1 → … → vn = pn → Void` (or ending
/// `¬(vn = pn)`): how many variables, and each `vi` and `pi`, under the
/// variables and the equations before it. The equations are the binders
/// after the last one that isn't an equation. Last, what the hypothesis
/// concludes, under every binder (`c = False` for an earlier guarded
/// alternative's failed condition).
fn hyp_parts(g: &Ev, ty: &Term) -> Option<HypParts> {
    let not = g.env.registry().def(Builtin::Not);
    let mut binders: Vec<Term> = Vec::new();
    let mut t = ty.strip_loc();
    loop {
        match t {
            Term::Pi(_, _, dom, cod, _) => {
                binders.push((**dom).clone());
                t = cod.strip_loc();
            }
            Term::App(f, a, _) if matches!(f.strip_loc(), Term::Def(x) if Some(*x) == not) => {
                binders.push((**a).clone());
                break;
            }
            _ => break,
        }
    }
    let eq = |t: &Term| match t.strip_loc() {
        Term::Eq(_, v, p) => Some(((**v).clone(), (**p).clone())),
        _ => None,
    };
    let nv = (binders.iter().rposition(|b| eq(b).is_none())).map_or(0, |i| i + 1);
    let eqs: Vec<(Term, Term)> = binders[nv..].iter().filter_map(eq).collect();
    (!eqs.is_empty()).then(|| (nv, eqs, t.clone()))
}

/// `t`, a term in the context of `f`'s first `from` parameters, at `to`,
/// where the fixed ones are at their levels and the others at `other(j)`.
fn reindex(
    g: &Ev,
    lay: &Layout,
    t: &Term,
    from: usize,
    to: usize,
    other: &dyn Fn(usize) -> usize,
) -> R<Term> {
    remap(g, t, from, to, &|l| {
        Some(match &lay.roles[l] {
            Role::Fixed(f) => Term::Var(to - 1 - f),
            Role::Other(j) => Term::Var(to - 1 - other(*j)),
            Role::Special(t) => t.clone(),
        })
    })?
    .ok_or_else(|| Stop::Skip("a parameter's type couldn't be read".into()))
}

/// `ihs` without a hypothesis whose statement (its binders and the call's
/// arguments) is an earlier one's, apart from names and source locations:
/// the same call reached twice in one case, as a scrutinee and again in
/// the right side, or written twice (`f rest ++ f rest`), states one fact,
/// as Lean's `deduplicateIHs` has it. The first is kept, with its decrease
/// proof; either proof proves the same statement.
fn distinct(ihs: Vec<Ih>) -> Vec<Ih> {
    use stitchwort_core::value::same_term;
    let same = |a: &Ih, b: &Ih| {
        a.under.len() == b.under.len()
            && a.args.len() == b.args.len()
            && (a.under.iter().zip(&b.under))
                .all(|((_, i, x), (_, j, y))| i == j && same_term(x, y))
            && (a.args.iter().zip(&b.args)).all(|((x, i), (y, j))| i == j && same_term(x, y))
    };
    let mut out: Vec<Ih> = Vec::new();
    for ih in ihs {
        if !out.iter().any(|o| same(o, &ih)) {
            out.push(ih);
        }
    }
    out
}

/// Whether `a` and `b` are the same variable.
fn same_var(a: &Term, b: &Term) -> bool {
    matches!((a.strip_loc(), b.strip_loc()), (Term::Var(x), Term::Var(y)) if x == y)
}

/// The proof's case tree: the definition's, on `f.induct`'s parameters,
/// each leaf its row's splits read at the arm's variables there.
struct Tree<'a> {
    e: &'a mut Elaborator,
    d: &'a Def,
    lay: &'a Layout,
    shapes: &'a [std::result::Result<Shape, String>],
    /// Each row's splits.
    rows: &'a HashMap<usize, RowProof>,
    /// What each variable of the proof's context is.
    pvals: Vec<PV>,
    /// The guards split on above here: the row, and the fact its split
    /// gave (that its condition holds, for the row's own leaf, or that it
    /// fails, for those below), a proof in a context of the given size.
    facts: Vec<(usize, Term, usize)>,
    sp: &'a Splitters,
    /// The hidden definitions that tell a constructor apart, by the
    /// constructors on the way to it (`Tree::refute`).
    discs: HashMap<String, DefId>,
    /// The hidden projections of a constructor's field, by the constructor
    /// and field (`Tree::refute_guard`).
    fields: HashMap<String, DefId>,
    /// The hidden declarations made.
    made: &'a mut Vec<DefId>,
    /// The numbers a variable (by level) isn't here: those of the arms of a
    /// number `match` whose default this is below.
    apart: Vec<(usize, Rc<BigUint>)>,
    /// `f.induct`, where its calls are to say the variables that are number
    /// literals here ([`Calls::ByName`]).
    by_name: Option<DefId>,
    /// Whether one of them has said one.
    named: bool,
    /// Each variable's type, a term in the variables before it, where it is
    /// one that a split can be on: kept only where the tree splits an
    /// indexed family.
    types: Option<Vec<Option<Term>>>,
}

/// A row's splits ([`Elaborator::induct_split`]), a term in the context of
/// the prefix and the row's binders: its variables and its overlap
/// hypotheses.
struct RowProof {
    term: Term,
    nvars: usize,
    binders: Vec<(Name, Icit, Term)>,
    hyps: Vec<HypProof>,
}

/// How a case's hypothesis is established at its leaf.
#[derive(Clone)]
enum HypProof {
    /// An overlap hypothesis about row `row`, refuted ([`Tree::refute`]):
    /// how many variables it takes, the row variable each of its equations
    /// is about, and whether the earlier row is guarded (its condition one
    /// more premise).
    Refute {
        row: usize,
        vars: usize,
        eqs: Vec<usize>,
        guarded: bool,
    },
    /// What the split on row `j`'s guard gave.
    Fact(usize),
    /// `notListed`: the row variable `var` is none of these characters
    /// ([`Elaborator::induct_unlisted`]).
    Unlisted { var: usize, chars: Rc<[char]> },
}

/// Where a pattern's variable is: the equation, and the constructors and
/// fields on the way to it.
type Place = (usize, Vec<(DataId, usize, usize)>);

/// Where each of an overlap hypothesis's variables (levels `base` and on,
/// in `out`) is in the pattern `p` (at `at`) of its equation `e`: the
/// constructors and fields on the way, recorded for the first equation
/// that has it.
fn find_places(
    p: &Term,
    at: usize,
    base: usize,
    e: usize,
    path: &mut Vec<(DataId, usize, usize)>,
    out: &mut [Option<Place>],
) {
    match p.strip_loc() {
        Term::Var(i) if *i < at => {
            let l = at - 1 - i;
            if l >= base && l - base < out.len() && out[l - base].is_none() {
                out[l - base] = Some((e, path.clone()));
            }
        }
        Term::Ctor(d, c, fields) => {
            for (f, x) in fields.iter().enumerate() {
                path.push((*d, *c, f));
                find_places(x, at, base, e, path, out);
                path.pop();
            }
        }
        _ => {}
    }
}

/// Whether types `a` and `b`, at `depth`, are the same by computation.
fn same_type(g: &Ev, depth: usize, a: &Term, b: &Term) -> R<bool> {
    let env: Vec<Value> = (0..depth).map(Value::var_unmarked).collect();
    let (a, b) = (eval(g, &env, a)?, eval(g, &env, b)?);
    Ok(stitchwort_core::value::conv(g, depth, &a, &b)?)
}

/// `t`, a term at `depth`, normalised by evaluation and quoted back: a type
/// read after computation (a field's or an alternative's).
fn normal_at(g: &Ev, depth: usize, t: &Term) -> R<Term> {
    let env: Vec<Value> = (0..depth).map(Value::var_unmarked).collect();
    Ok(crate::check::quote_internal(
        g,
        depth,
        &force(g, eval(g, &env, t)?)?,
    )?)
}

/// `t` as a constructor applied to fields (a number as `Zero` or `Succ`).
fn ctor_of(g: &Ev, t: &Term) -> Option<(DataId, usize, Vec<Term>)> {
    match t.strip_loc() {
        Term::Ctor(d, c, args) => Some((*d, *c, args.iter().map(|a| (**a).clone()).collect())),
        Term::Nat(n) => {
            let nat = g.env.builtins().nat?;
            Some(if n.bits() == 0 {
                (nat, 0, Vec::new())
            } else {
                (nat, 1, vec![Term::Nat(Rc::new((**n).clone() - 1u32))])
            })
        }
        _ => None,
    }
}

/// How two values differ where they do.
#[derive(Clone, Debug)]
enum Differs {
    /// The first is this constructor of the type, the other another.
    Ctor(DataId, usize),
    /// The second is this number (the type is `Nat`), and the first another,
    /// or a variable known not to be it.
    Number(DataId, Rc<BigUint>),
}

impl Differs {
    /// The type of the two.
    fn data(&self) -> DataId {
        match self {
            Differs::Ctor(d, _) | Differs::Number(d, _) => *d,
        }
    }
}

/// `t` as a number, if it is one with no variable in it.
fn number_of(g: &Ev, t: &Term) -> Option<BigUint> {
    let nat = g.env.builtins().nat?;
    let mut t = t.strip_loc();
    let mut above = 0u32;
    loop {
        match t {
            Term::Nat(n) => return Some((**n).clone() + above),
            Term::Ctor(d, 0, _) if *d == nat => return Some(BigUint::from(above)),
            Term::Ctor(d, 1, args) if *d == nat => {
                above += 1;
                t = args.first()?.strip_loc();
            }
            _ => return None,
        }
    }
}

/// Where `a` (at `depth`) has a variable that a number `match` found to be
/// none of its arms' numbers (`apart`, by level) and `b` has one of those
/// numbers: as [`clash`].
///
/// Depth: one frame for each constructor inside another in a pattern.
fn clash_number(
    g: &Ev,
    a: &Term,
    depth: usize,
    b: &Term,
    apart: &[(usize, Rc<BigUint>)],
    path: &mut Vec<(DataId, usize, usize)>,
) -> Option<Differs> {
    if let Term::Var(i) = a.strip_loc() {
        let n = number_of(g, b)?;
        let level = depth.checked_sub(1 + i)?;
        let (_, n) = apart.iter().find(|(l, m)| *l == level && **m == n)?;
        return Some(Differs::Number(g.env.builtins().nat?, n.clone()));
    }
    // A number has no variable in it, and may be too large to look into.
    if number_of(g, a).is_some() {
        return None;
    }
    let (d, ca, fa) = ctor_of(g, a)?;
    let (d2, cb, fb) = ctor_of(g, b)?;
    if d != d2 || ca != cb || fa.len() != fb.len() {
        return None;
    }
    for (i, (x, y)) in fa.iter().zip(&fb).enumerate() {
        path.push((d, ca, i));
        if let Some(found) = clash_number(g, x, depth, y, apart, path) {
            return Some(found);
        }
        path.pop();
    }
    None
}

/// The largest number told apart from a larger one constructor by
/// constructor. The proof has a step for each: 1000 of them are more than
/// the generator allows itself.
const COUNTED: u32 = 32;

/// Where `a` and `b` differ in a constructor: the constructors and fields
/// on the way there (each a type, `a`'s constructor and the field taken),
/// and the type and `a`'s constructor there. Two numbers that are both over
/// [`COUNTED`] differ as numbers instead.
///
/// Depth: one frame for each constructor inside another in a pattern, and
/// at most [`COUNTED`] for a number: equal ones aren't looked into.
fn clash(g: &Ev, a: &Term, b: &Term, path: &mut Vec<(DataId, usize, usize)>) -> Option<Differs> {
    if let (Some(m), Some(n)) = (number_of(g, a), number_of(g, b)) {
        if m == n {
            return None;
        }
        if m.clone().min(n.clone()) > BigUint::from(COUNTED) {
            return Some(Differs::Number(g.env.builtins().nat?, Rc::new(n)));
        }
    }
    let (d, ca, fa) = ctor_of(g, a)?;
    let (d2, cb, fb) = ctor_of(g, b)?;
    if d != d2 || fa.len() != fb.len() && ca == cb {
        return None;
    }
    if ca != cb {
        return Some(Differs::Ctor(d, ca));
    }
    for (i, (x, y)) in fa.iter().zip(&fb).enumerate() {
        path.push((d, ca, i));
        if let Some(found) = clash(g, x, y, path) {
            return Some(found);
        }
        path.pop();
    }
    None
}

impl Tree<'_> {
    fn g(&self) -> Ev<'_> {
        self.e.ev()
    }

    /// A proof, at the leaf (`depth`), of an overlap hypothesis whose type
    /// here is `ty` (`(vars) → x = p → … → Void`, or `Not (x = p)`), with
    /// `vars` variables and the row variables of type `types` in its
    /// equations: an equation whose sides differ in a constructor gives
    /// `Void` by `J` with a hidden definition that tells the two apart
    /// (and, where the type ends `c = False`, anything from it).
    /// About a guarded row (`guarded`, its index) whose patterns match the
    /// leaf's values, its condition failed above: [`Self::refute_guard`].
    fn refute(
        &mut self,
        ty: &Term,
        vars: usize,
        types: &[Term],
        guarded: Option<usize>,
        depth: usize,
    ) -> R<Term> {
        // A guarded row's condition that fails as a `Bool` is the
        // conclusion (`c = False`), not a premise.
        let bool_tail = match guarded {
            Some(j) => {
                let blib = self.e.branch_lib()?;
                self.shapes[j]
                    .as_ref()
                    .ok()
                    .and_then(|s| s.guard.as_ref())
                    .ok_or_else(|| Stop::Skip("an earlier arm's condition wasn't read".into()))?
                    .fails_as_bool(&blib)
            }
            None => false,
        };
        let g = self.g();
        let not = g.env.registry().def(Builtin::Not);
        // The binders: the variables, then the equations; and what's left.
        let mut binders: Vec<Term> = Vec::new();
        let mut t = ty.strip_loc();
        loop {
            match t {
                Term::Pi(_, _, dom, cod, _) => {
                    binders.push((**dom).clone());
                    t = cod.strip_loc();
                }
                Term::App(f, a, _) if matches!(f.strip_loc(), Term::Def(x) if Some(*x) == not) => {
                    binders.push((**a).clone());
                    break;
                }
                _ => break,
            }
        }
        let tail = t.clone();
        // A guarded row's condition is otherwise the last premise, after
        // the equations.
        let premise = usize::from(guarded.is_some() && !bool_tail);
        let eqs = binders.len().saturating_sub(vars + premise);
        if eqs != types.len() {
            return skip("an overlap hypothesis isn't of a form that is read");
        }
        let mut found = None;
        for e in 0..eqs {
            if let Term::Eq(_, a, b) = binders[vars + e].strip_loc() {
                let mut path = Vec::new();
                if let Some(at) = clash(&g, a, b, &mut path) {
                    found = Some((e, path, at));
                    break;
                }
            }
        }
        if found.is_none() {
            for e in 0..eqs {
                if let Term::Eq(_, a, b) = binders[vars + e].strip_loc() {
                    let mut path = Vec::new();
                    let here = depth + vars + e;
                    if let Some(at) = clash_number(&g, a, here, b, &self.apart, &mut path) {
                        found = Some((e, path, at));
                        break;
                    }
                }
            }
        }
        let Some((e, path, at)) = found else {
            if let Some(j) = guarded {
                let tail = bool_tail.then_some(&tail);
                return self.refute_guard(&binders, vars, types, j, tail, depth);
            }
            return skip(
                "at one of its cases, an overlap hypothesis's equations don't differ in a \
                 constructor (a number or a character `match` refines it), as its proof needs",
            );
        };
        // The type of the equation's sides: the row variable's.
        let root_ty = normal_at(&g, depth, &types[e])?;
        let Term::Data(root, args) = root_ty.strip_loc() else {
            return skip("an overlap hypothesis's equation isn't about a data type");
        };
        let root = *root;
        if !g.data(root).indices().is_empty() {
            return skip("an overlap hypothesis on an indexed family isn't proved");
        }
        let args: Vec<Term> = args.iter().map(|a| (**a).clone()).collect();
        let inst = apart_instance(&g, &path, &at, &args, depth)?;
        let disc = self.disc(root, &path, &at, inst.as_deref())?;
        let args = if inst.is_some() { Vec::new() } else { args };
        let g = self.g();
        let unit = g
            .env
            .registry()
            .data(Builtin::Unit)
            .ok_or_else(|| Stop::Skip("no `Unit`".into()))?;
        let (_, trivial) = g
            .env
            .registry()
            .ctor(Builtin::Trivial)
            .ok_or_else(|| Stop::Skip("no `Trivial`".into()))?;
        let inner = vars + eqs + premise;
        let mut applied = Term::Def(disc);
        for a in &args {
            applied = Term::app_icit(applied, a.shift(&g, inner + 2, 0)?, Icit::Implicit);
        }
        let motive = Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "e".into(),
                Icit::Explicit,
                Rc::new(Term::app(applied, Term::Var(1))),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        let mut void = Term::J(
            Rc::new(motive),
            Rc::new(Term::Ctor(unit, trivial, Vec::new())),
            Rc::new(Term::Var(eqs - 1 - e + premise)),
            ProofMark::Unknown,
        );
        if bool_tail {
            void = self.e.branch_lib()?.exfalso(tail, void);
        }
        let names: Vec<(Name, Icit)> = (0..inner)
            .map(|i| (format!("x{i}").into(), Icit::Explicit))
            .collect();
        Ok(lams(&names, void))
    }

    /// A proof, at the leaf (`depth`), of the overlap hypothesis about
    /// guarded row `j` where `j`'s patterns match the values here, so its
    /// condition was tested above and failed (G1, D3697). `binders` are the
    /// hypothesis's: its `vars` variables, its equations `x = p` (`x` a
    /// value here, of the row variable's type in `types`) and `j`'s
    /// condition at the variables, or, where it fails as a `Bool`, `tail`,
    /// the conclusion `c = False`, which is the split's fact carried back.
    /// Along each equation by `J`, the
    /// variables in its `p` become projections of the equation's side
    /// (hidden definitions, [`Elaborator::induct_field`]): at `p` they
    /// compute to the variables, at `x` to the values here, where the
    /// condition is the one whose failure the split gave.
    fn refute_guard(
        &mut self,
        binders: &[Term],
        vars: usize,
        types: &[Term],
        j: usize,
        tail: Option<&Term>,
        depth: usize,
    ) -> R<Term> {
        let eqs = types.len();
        let premise = usize::from(tail.is_none());
        let top = depth + vars + eqs + premise;
        let under = top + 2;
        let Some((_, fact, at)) = self.facts.iter().rev().find(|(r, ..)| *r == j).cloned() else {
            return skip(
                "at one of its cases, an overlap hypothesis about a guarded earlier arm is \
                 needed where that arm's pattern has a number or character literal, which the \
                 split doesn't refine to a constructor",
            );
        };
        // Each variable's place: the first equation whose pattern has it,
        // and the constructors and fields on the way; each equation's side
        // here, and its type's arguments, under the motive's binders.
        let mut places: Vec<Option<Place>> = vec![None; vars];
        let mut sides = Vec::new();
        let mut roots = Vec::new();
        {
            let g = self.g();
            for (e, ty) in types.iter().enumerate() {
                let at_e = depth + vars + e;
                let Term::Eq(_, x, p) = binders[vars + e].strip_loc() else {
                    return skip("an overlap hypothesis isn't of a form that is read");
                };
                find_places(p, at_e, depth, e, &mut Vec::new(), &mut places);
                let x = remap(&g, x, at_e, under, &|l| {
                    (l < depth).then(|| Term::Var(under - 1 - l))
                })?
                .ok_or_else(|| {
                    Stop::Skip("an overlap hypothesis's value depends on its variables".into())
                })?;
                sides.push(x);
                let root_ty = normal_at(&g, depth, ty)?;
                let Term::Data(root, args) = root_ty.strip_loc() else {
                    return skip("an overlap hypothesis's equation isn't about a data type");
                };
                if !g.data(*root).indices().is_empty() {
                    return skip("an overlap hypothesis on an indexed family isn't proved");
                }
                let args = (args.iter())
                    .map(|a| Ok(a.shift(&g, under - depth, 0)?))
                    .collect::<R<Vec<Term>>>()?;
                roots.push(args);
            }
        }
        // Each variable read off the equation's side here, and off the
        // motive's `y`.
        let mut from_x: Vec<Option<Term>> = vec![None; vars];
        let mut from_y: Vec<Option<Term>> = vec![None; vars];
        for (v, place) in places.iter().enumerate() {
            let Some((e, path)) = place else { continue };
            from_x[v] =
                Some(self.project(sides[*e].clone(), &sides[*e], &roots[*e], path, under)?);
            from_y[v] = Some(self.project(Term::Var(1), &sides[*e], &roots[*e], path, under)?);
        }
        let read = self.shapes[j]
            .as_ref()
            .ok()
            .and_then(|s| s.guard.as_ref())
            .ok_or_else(|| Stop::Skip("an earlier arm's condition wasn't read".into()))?;
        let blib = self.e.branch_lib()?;
        let g = self.g();
        // Under `h'`, the condition at the values here: `Void` from it and
        // the fact, in the form `NotGuard` states the fact.
        let fact = fact.shift(&g, top + premise - at, 0)?;
        let h = Term::Var(0);
        let (is_prop, cond) = read.stated();
        let bool_clash = |x: bool| {
            let motive = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "e".into(),
                    Icit::Explicit,
                    Rc::new(Term::Eq(
                        Some(Rc::new(blib.bool_ty())),
                        Rc::new(Term::Var(1)),
                        Rc::new(blib.bool_value(!x)),
                    )),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            );
            // `x = notX`, along `h': c = x` from the fact `c = notX`.
            let swapped = Term::J(
                Rc::new(motive),
                Rc::new(fact.clone()),
                Rc::new(h.clone()),
                ProofMark::Unknown,
            );
            let apart = if x {
                blib.true_not_false
            } else {
                blib.false_not_true
            };
            Term::app(Term::Def(apart), swapped)
        };
        let void_here = if tail.is_some() {
            // The conclusion is the fact itself, carried back below.
            fact.clone()
        } else if read.negated.is_some() {
            Term::app(h.clone(), fact.clone())
        } else if !is_prop {
            bool_clash(true)
        } else if let Some((_, x)) = blib.bool_test(cond).filter(|_| read.prop.is_none()) {
            bool_clash(x)
        } else {
            // A proposition stated as itself (not `b = X`): the fact says it.
            Term::app(fact.clone(), h.clone())
        };
        let void = g
            .env
            .registry()
            .data(Builtin::Void)
            .ok_or_else(|| Stop::Skip("no `Void`".into()))?;
        // `c = False` at the values here (a `Bool`'s failure), or
        // `h' => Void` from the condition `h'` (a proposition's).
        let (mut proof, stated) = match tail {
            Some(tail) => (void_here, tail),
            None => (
                Term::Lam(
                    "h".into(),
                    Icit::Explicit,
                    Rc::new(void_here),
                    ProofMark::Unknown,
                ),
                &binders[vars + eqs],
            ),
        };
        let stated_at = depth + vars + eqs;
        for e in (0..eqs).rev() {
            let body = remap(&g, stated, stated_at, under, &|l| {
                if l < depth || l >= depth + vars {
                    return Some(Term::Var(under - 1 - l));
                }
                let v = l - depth;
                match &places[v] {
                    Some((e2, _)) if *e2 < e => from_x[v].clone(),
                    Some((e2, _)) if *e2 == e => from_y[v].clone(),
                    Some(_) => Some(Term::Var(under - 1 - l)),
                    None => None,
                }
            })?
            .ok_or_else(|| {
                Stop::Skip(
                    "an earlier arm's condition uses a variable its patterns don't bind".into(),
                )
            })?;
            let body = if tail.is_some() {
                body
            } else {
                Term::Pi(
                    "_".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    Rc::new(Term::Data(void, Vec::new())),
                    ProofMark::Unknown,
                )
            };
            let motive = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "e".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            );
            let eq = Term::Var(top - 1 - (depth + vars + e));
            proof = Term::J(
                Rc::new(motive),
                Rc::new(proof),
                Rc::new(eq),
                ProofMark::Unknown,
            );
        }
        let names: Vec<(Name, Icit)> = (0..top - depth)
            .map(|i| (format!("x{i}").into(), Icit::Explicit))
            .collect();
        Ok(lams(
            &names,
            if tail.is_some() {
                proof
            } else {
                Term::app(proof, Term::Var(0))
            },
        ))
    }

    /// `y` projected along `path` ([`Elaborator::induct_project`]).
    fn project(
        &mut self,
        y: Term,
        x: &Term,
        args: &[Term],
        path: &[(DataId, usize, usize)],
        at: usize,
    ) -> R<Term> {
        let made = &mut *self.made;
        (self.e).induct_project(self.d, &mut self.fields, made, y, x, args, path, at)
    }

    /// The hidden definition that tells a constructor apart
    /// ([`Elaborator::induct_apart`]).
    fn disc(
        &mut self,
        root: DataId,
        path: &[(DataId, usize, usize)],
        at: &Differs,
        inst: Option<&[Term]>,
    ) -> R<DefId> {
        let before = self.discs.len();
        let id = self
            .e
            .induct_apart(self.d, &mut self.discs, root, path, at, inst)?;
        if self.discs.len() > before {
            self.made.push(id);
        }
        Ok(id)
    }

    fn depth(&self) -> usize {
        self.pvals.len()
    }

    fn resolve(&self, v: &PV) -> PV {
        match v {
            PV::Var(l) => match &self.pvals[*l] {
                PV::Var(m) if m == l => v.clone(),
                other => self.resolve(&other.clone()),
            },
            PV::Ctor(d, c, args) => {
                PV::Ctor(*d, *c, args.iter().map(|a| self.resolve(a)).collect())
            }
            other => other.clone(),
        }
    }

    fn term(&self, v: &PV) -> R<Term> {
        let depth = self.depth();
        Ok(match self.resolve(v) {
            PV::Var(l) => Term::Var(depth - 1 - l),
            PV::Ctor(d, c, args) => Term::Ctor(
                d,
                c,
                args.iter()
                    .map(|a| Ok(Rc::new(self.term(a)?)))
                    .collect::<R<_>>()?,
            ),
            PV::Nat(n) => Term::Nat(n),
            PV::Term(t, at) => t.shift(&self.g(), depth - at, 0)?,
            PV::Rec => return skip("`%rec` escaped into a proof term"),
        })
    }

    fn go(&mut self, t: &Term, fvals: &mut Vec<PV>, path: &mut Vec<u32>) -> R<Term> {
        self.g().machine.budget.nesting("equation compiler")?;
        if self.d.row_at(path).is_none()
            && let Some(j) = self.d.guard_row_at(&self.g(), t, path)
        {
            return self.guard(j, t, fvals, path);
        }
        match t.strip_loc() {
            Term::Case(ix, data, branches) => {
                let x = fvals.len() - 1 - ix;
                let v = self.resolve(&fvals[x]);
                let nat = self.g().env.builtins().nat == Some(*data);
                let follow = |me: &mut Self,
                              c: usize,
                              args: Vec<PV>,
                              fvals: &mut Vec<PV>,
                              path: &mut Vec<u32>|
                 -> R<Term> {
                    let Some(body) = &branches[c].body else {
                        return skip("a branch it takes is impossible");
                    };
                    let mark = fvals.len();
                    fvals.extend(args);
                    path.push(c as u32);
                    let r = me.go(body, fvals, path);
                    path.pop();
                    fvals.truncate(mark);
                    r
                };
                match v {
                    PV::Ctor(d, c, args) if d == *data => follow(self, c, args, fvals, path),
                    PV::Nat(n) if nat => {
                        let (c, args) = if n.bits() == 0 {
                            (0, Vec::new())
                        } else {
                            (1, vec![PV::Nat(Rc::new((*n).clone() - 1u32))])
                        };
                        follow(self, c, args, fvals, path)
                    }
                    PV::Var(v) => {
                        let indexed = !self.g().data(*data).indices().is_empty();
                        let depth = self.depth();
                        let mut out = Vec::new();
                        for (c, b) in branches.iter().enumerate() {
                            let Some(body) = &b.body else {
                                out.push(Branch {
                                    names: b.names.clone(),
                                    body: None,
                                });
                                continue;
                            };
                            let m = b.names.len();
                            let fields: Vec<PV> = (depth..depth + m).map(PV::Var).collect();
                            let entered = match self.types {
                                Some(_) => self.enter(v, *data, c)?,
                                None => Entered::default(),
                            };
                            if indexed && entered.conflict {
                                out.push(Branch {
                                    names: b.names.clone(),
                                    body: None,
                                });
                                continue;
                            }
                            let saved = self.pvals.clone();
                            self.pvals.extend(fields.iter().cloned());
                            for (y, value) in entered.solved {
                                self.pvals[y] = value;
                            }
                            if let Some(types) = &mut self.types {
                                types.extend(entered.types.into_iter().map(Some));
                            }
                            self.pvals[v] = PV::Ctor(*data, c, fields.clone());
                            let mark = fvals.len();
                            fvals.extend(fields);
                            path.push(c as u32);
                            let r = self.go(body, fvals, path);
                            path.pop();
                            fvals.truncate(mark);
                            self.pvals = saved;
                            if let Some(types) = &mut self.types {
                                types.truncate(depth);
                            }
                            out.push(Branch {
                                names: b.names.clone(),
                                body: Some(Rc::new(r?)),
                            });
                        }
                        Ok(Term::Case(depth - 1 - v, *data, out.into()))
                    }
                    _ => skip(
                        "the definition's case tree is stuck on something that isn't a variable",
                    ),
                }
            }
            Term::NumCase(ix, arms, default) => {
                let x = fvals.len() - 1 - ix;
                match self.resolve(&fvals[x]) {
                    PV::Nat(n) => {
                        let i = arms
                            .iter()
                            .position(|a| *a.value == *n)
                            .unwrap_or(arms.len());
                        let body = arms.get(i).map_or(&**default, |a| &*a.body);
                        path.push(i as u32);
                        let r = self.go(body, fvals, path);
                        path.pop();
                        r
                    }
                    PV::Var(v) => {
                        let depth = self.depth();
                        let mut out = Vec::new();
                        for (i, a) in arms.iter().enumerate() {
                            let saved = self.pvals.clone();
                            self.pvals[v] = PV::Nat(a.value.clone());
                            path.push(i as u32);
                            let r = self.go(&a.body, fvals, path);
                            path.pop();
                            self.pvals = saved;
                            out.push(NumArm {
                                value: a.value.clone(),
                                body: Rc::new(r?),
                            });
                        }
                        path.push(arms.len() as u32);
                        let mark = self.apart.len();
                        (self.apart).extend(arms.iter().map(|a| (v, a.value.clone())));
                        let r = self.go(default, fvals, path);
                        self.apart.truncate(mark);
                        path.pop();
                        Ok(Term::NumCase(depth - 1 - v, out.into(), Rc::new(r?)))
                    }
                    _ => skip(
                        "the definition's number case is stuck on something that isn't a variable",
                    ),
                }
            }
            _ => match self.impossible(t, fvals, path)? {
                Some(proof) => Ok(proof),
                None => {
                    let proof = self.leaf(fvals, path)?;
                    match self.by_name {
                        Some(id) => self.calls_by_name(id, &proof, t, fvals),
                        None => Ok(proof),
                    }
                }
            },
        }
    }

    /// What the branch of a split on variable `v` for constructor `c` of
    /// `data` knows: its fields' types and, for an indexed family, what the
    /// kernel's unifier finds the indices to be, as the kernel will when it
    /// checks the branch.
    fn enter(&self, v: usize, data: DataId, c: usize) -> R<Entered> {
        let unread = || Stop::Skip("the type its case tree splits couldn't be read".into());
        let types = self.types.as_ref().ok_or_else(unread)?;
        let g = &self.g();
        let depth = self.depth();
        let vars: Vec<Value> = (0..depth).map(Value::var_unmarked).collect();
        let mut env = Vec::new();
        for l in 0..depth {
            env.push(eval(g, &vars, &self.term(&PV::Var(l))?)?);
        }
        let mut tys = Vec::new();
        for (l, ty) in types.iter().enumerate() {
            // One no split is on: nothing is solved from it.
            let ty = ty.clone().unwrap_or(Term::Sort(Sort::Prop));
            tys.push(eval(g, &env[..l], &ty)?);
        }
        let Value::Data(d, args) = force(g, tys[v].clone())? else {
            return Err(unread());
        };
        let decl = g.data(data);
        let ctor = &decl.ctors()[c];
        if d != data || args.len() != decl.params().len() + decl.indices().len() {
            return Err(unread());
        }
        let (params, indices) = args.split_at(decl.params().len());
        let mut out = Entered::default();
        let mut field_env = params.to_vec();
        for (_, ty) in &ctor.fields {
            let level = env.len();
            let ty = eval(g, &field_env, ty)?;
            (out.types).push(crate::check::quote_internal(g, level, &ty)?);
            field_env.push(Value::var_unmarked(level));
            env.push(Value::var_unmarked(level));
            tys.push(ty);
        }
        if decl.indices().is_empty() {
            return Ok(out);
        }
        let result = (ctor.result.iter())
            .map(|r| eval(g, &field_env, r))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let level = env.len();
        let mut scope = Scope {
            env,
            types: tys,
            extra: Vec::new(),
            rigid: vec![v],
        };
        let binders = decl.indices();
        let base = params.to_vec();
        match unify(g, &mut scope, binders, base, indices.to_vec(), result)? {
            Outcome::Conflict(_) => out.conflict = true,
            Outcome::Stuck(..) => {
                return skip("its case tree's split of an indexed family couldn't be read");
            }
            Outcome::Solved(solved) => {
                for (y, value) in solved {
                    let value = crate::check::quote_internal(g, level, &value)?;
                    out.solved.push((y, PV::of(&value, level)));
                }
            }
        }
        Ok(out)
    }

    /// At a leaf no arm covers, since a hypothesis rules its case out: the
    /// checker filled in `Void.absurd void` or `Void.impossible void` there
    /// (`impossible_case`), and `void`, read here, proves the goal as well.
    /// The theorem has no case for it, as the definition has no arm. `None`
    /// for any other leaf.
    fn impossible(&self, t: &Term, fvals: &[PV], path: &[u32]) -> R<Option<Term>> {
        let g = self.g();
        let Some(void) = filled_in(&g, t).filter(|_| self.d.row_at(path).is_none()) else {
            return Ok(None);
        };
        let mut terms: Vec<Option<Term>> = Vec::new();
        for v in fvals {
            terms.push(match v {
                PV::Rec => None,
                v => Some(self.term(v)?),
            });
        }
        let void = remap(&g, void, fvals.len(), self.depth(), &|l| terms[l].clone())?.ok_or_else(
            || Stop::Skip("why a case can't happen couldn't be read in the proof".into()),
        )?;
        let goal = self.goal_here(fvals)?;
        Ok(Some(self.e.branch_lib()?.exfalso(goal, void)))
    }

    /// Argument `i` of the `if` `node` at a guard, here.
    fn guard_arg(&self, node: &GuardIf, i: usize, fvals: &[PV]) -> R<Term> {
        let depth = self.depth();
        let mut terms: Vec<Option<Term>> = Vec::new();
        for v in fvals {
            terms.push(match v {
                PV::Rec => None,
                v => Some(self.term(v)?),
            });
        }
        remap(&self.g(), &node.args[i].0, fvals.len(), depth, &|l| {
            terms[l].clone()
        })?
        .ok_or_else(|| Stop::Skip("an arm's condition couldn't be read in the proof".into()))
    }

    /// `motive args… (f args…)` here, `f`'s arguments its parameters as the
    /// tree has refined them.
    fn goal_here(&self, fvals: &[PV]) -> R<Term> {
        let n = self.d.binders.len();
        let mut params: Vec<Option<Term>> = vec![None; n];
        for (level, v) in fvals.iter().enumerate().take(self.d.tree_params()) {
            if let Some(i) = self.d.param_of_tree_level(level) {
                params[i] = Some(match &self.lay.roles[i] {
                    Role::Special(t) => t.clone(),
                    _ => self.term(v)?,
                });
            }
        }
        let params: Vec<Term> = params
            .into_iter()
            .map(|p| p.ok_or_else(|| Stop::Skip("a parameter has no value in the proof".into())))
            .collect::<R<_>>()?;
        let d = self.d;
        self.e.induct_motive_at(
            d,
            self.lay,
            self.depth(),
            &|i, _| Ok(params[i].clone()),
            &|_| {
                Ok(apps(
                    Term::Def(d.f),
                    (0..n).map(|i| (params[i].clone(), d.binders[i].icit)),
                ))
            },
        )
    }

    /// One way of the split at row `j`'s guard: `body`, the branch of its
    /// `if`, under the split's binder, whose fact is for the leaves below
    /// (as `fact`, a term under the binder, if set).
    #[allow(clippy::too_many_arguments)]
    fn guard_side(
        &mut self,
        j: usize,
        body: &Term,
        binder: PV,
        side: u32,
        fact: Option<Term>,
        fvals: &mut Vec<PV>,
        path: &mut Vec<u32>,
    ) -> R<Term> {
        let depth = self.depth();
        self.pvals.push(PV::Var(depth));
        if let Some(types) = &mut self.types {
            types.push(None);
        }
        self.facts
            .push((j, fact.unwrap_or(Term::Var(0)), depth + 1));
        fvals.push(binder);
        path.push(side);
        let r = self.go(body, fvals, path);
        path.pop();
        fvals.pop();
        self.facts.pop();
        self.pvals.pop();
        if let Some(types) = &mut self.types {
            types.pop();
        }
        r
    }

    /// At row `j`'s guard, `t`: a split on its condition, `Bool.inspect`
    /// (`Decidable.elimProof` for a proposition but `b = X`), its `then`
    /// leading to row `j`'s leaf with the fact that the condition holds,
    /// its `else` to the rows below with the fact that it fails, as their
    /// hypotheses `guard` and `notArmJ` say them.
    fn guard(&mut self, j: usize, t: &Term, fvals: &mut Vec<PV>, path: &mut Vec<u32>) -> R<Term> {
        let g = self.g();
        let node = guard_if(&g, t)?;
        let depth = self.depth();
        let goal = self.goal_here(fvals)?;
        let lam = |x: &str, body: Term| {
            Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
        };
        let sp = self.sp;
        if !node.dec {
            let (d, c) = g
                .env
                .registry()
                .ctor(Builtin::Trivial)
                .ok_or_else(|| Stop::Skip("no `Unit`".into()))?;
            let unit = PV::Term(Term::Ctor(d, c, Vec::new()), depth + 1);
            let cond = self.guard_arg(&node, 1, fvals)?;
            // A decided proposition stated as itself, tested by its `Bool`
            // `holds d`: the facts are `d.sound h` and
            // `Decidable.refute d h`.
            let stated = self.shapes[j]
                .as_ref()
                .ok()
                .and_then(|s| s.guard.as_ref())
                .is_some_and(|r| r.prop.is_some());
            let (yes_fact, no_fact) = if stated {
                let blib = self.e.branch_lib()?;
                let view = blib.decided_view(&g, &cond)?.ok_or_else(|| {
                    Stop::Skip(
                        "an arm's condition is a decided proposition in its statement but not \
                         where the definition tests it"
                            .into(),
                    )
                })?;
                let view = view.shift(&g, 1)?;
                let failed = view.lemma(&blib, 3, Term::Var(0))?;
                // A condition `¬Q` fails as `Q`: by `Q`'s decision.
                let negated = self.shapes[j]
                    .as_ref()
                    .ok()
                    .and_then(|s| s.guard.as_ref())
                    .is_some_and(|r| r.negated.is_some());
                let failed = match (&view, negated) {
                    (Decided::One(p, d), true) => {
                        let (not_not, _) = blib.not_not.ok_or_else(|| {
                            Stop::Skip("`Decidable.notNotOf` isn't loaded".into())
                        })?;
                        let (q, dq) = blib.negation(p, d).ok_or_else(|| {
                            Stop::Skip("an arm's condition isn't `¬Q` where it is tested".into())
                        })?;
                        apps(
                            Term::Def(not_not),
                            [
                                (q, Icit::Implicit),
                                (dq, Icit::Explicit),
                                (failed, Icit::Explicit),
                            ],
                        )
                    }
                    _ => failed,
                };
                (Some(view.lemma(&blib, 2, Term::Var(0))?), Some(failed))
            } else {
                (None, None)
            };
            let yes = self.guard_side(
                j,
                &node.then,
                unit.clone(),
                crate::GUARD_THEN,
                yes_fact,
                fvals,
                path,
            )?;
            let no = self.guard_side(
                j,
                &node.otherwise,
                unit,
                crate::GUARD_ELSE,
                no_fact,
                fvals,
                path,
            )?;
            return self
                .e
                .induct_inspect(sp, cond, goal, lam("h", yes), lam("h", no));
        }
        let p = self.guard_arg(&node, 0, fvals)?;
        let blib = self.e.branch_lib()?;
        let unfolded = self.shapes[j]
            .as_ref()
            .ok()
            .and_then(|s| s.guard.as_ref())
            .is_some_and(|r| r.unfolded);
        let test = if unfolded {
            self.e
                .bool_equation(&p, depth)?
                .and_then(|eq| blib.bool_test(&eq))
        } else {
            blib.bool_test(&p)
        };
        match test {
            // `b = X`: by `b`, the `else` being `b = notX` (D2186).
            Some((b, x)) => {
                let yes = self.guard_side(
                    j,
                    &node.then,
                    PV::Var(depth),
                    crate::GUARD_THEN,
                    None,
                    fvals,
                    path,
                )?;
                let refuted = PV::Term(blib.refutation_of_other(x), depth + 1);
                let no = self.guard_side(
                    j,
                    &node.otherwise,
                    refuted,
                    crate::GUARD_ELSE,
                    None,
                    fvals,
                    path,
                )?;
                let (t, f) = if x { (yes, no) } else { (no, yes) };
                self.e.induct_inspect(sp, b, goal, lam("h", t), lam("h", f))
            }
            None => {
                let decision = self.guard_arg(&node, 2, fvals)?;
                // A `Bool` stated over the proposition `P` tested: the facts
                // are `d.complete h` and `Decidable.holdsFalse d r`, its
                // `c = True` and `c = False`.
                let tested = self.shapes[j]
                    .as_ref()
                    .ok()
                    .and_then(|s| s.guard.as_ref())
                    .is_some_and(|r| r.tested);
                let (yes_fact, no_fact) = if tested {
                    let fact = |which: usize| -> R<Term> {
                        blib.to_bool_lemma(
                            which,
                            p.shift(&g, 1, 0)?,
                            decision.shift(&g, 1, 0)?,
                            Term::Var(0),
                        )
                    };
                    (Some(fact(0)?), Some(fact(1)?))
                } else {
                    (None, None)
                };
                let yes = self.guard_side(
                    j,
                    &node.then,
                    PV::Var(depth),
                    crate::GUARD_THEN,
                    yes_fact,
                    fvals,
                    path,
                )?;
                let no = self.guard_side(
                    j,
                    &node.otherwise,
                    PV::Var(depth),
                    crate::GUARD_ELSE,
                    no_fact,
                    fvals,
                    path,
                )?;
                let given = [p, goal, decision, lam("h", yes), lam("r", no)];
                if sp.elim_proof_icits.len() != given.len() {
                    return skip("`Decidable.elimProof` isn't as expected");
                }
                Ok(apps(
                    Term::Def(sp.elim_proof),
                    given.into_iter().zip(sp.elim_proof_icits.iter().copied()),
                ))
            }
        }
    }

    /// At a leaf of row `row`: its splits, at the arm's variables as they
    /// are here.
    fn leaf(&mut self, fvals: &[PV], path: &[u32]) -> R<Term> {
        let row = self.d.row_at(path).ok_or_else(|| {
            Stop::Skip("a leaf of the definition's case tree belongs to no arm".into())
        })?;
        let rows = self.rows;
        let Some(rp) = rows.get(&row) else {
            return skip("a leaf of the definition's case tree has no case");
        };
        let shape = self.shapes[row]
            .as_ref()
            .map_err(|e| Stop::Skip(e.clone()))?;
        let mut vals: Vec<Option<PV>> = vec![None; rp.nvars];
        for (level, v) in fvals.iter().enumerate().take(self.d.tree_params()) {
            if let Some(i) = self.d.param_of_tree_level(level)
                && !matches!(self.lay.roles[i], Role::Special(_))
            {
                let v = self.resolve(v);
                bind(&self.g(), &shape.lhs[i], shape, &v, &mut vals)?;
            }
        }
        let mut terms = Vec::new();
        for v in &vals {
            let v = v
                .as_ref()
                .ok_or_else(|| Stop::Skip("an arm's variable has no value at its leaf".into()))?;
            terms.push(self.term(v)?);
        }
        let to = self.depth();
        // The overlap hypotheses, refuted here.
        let at_leaf = |me: &Self, t: &Term, from: usize, terms: &[Term]| -> R<Term> {
            remap(&me.g(), t, from, to, &|l| terms.get(l).cloned())?.ok_or_else(|| {
                Stop::Skip("a case's hypothesis couldn't be read at its leaf".into())
            })
        };
        for (h, how) in rp.hyps.iter().enumerate() {
            let at = rp.nvars + h;
            let proof = match how {
                HypProof::Refute {
                    row,
                    vars,
                    eqs,
                    guarded,
                } => {
                    let ty = at_leaf(self, &rp.binders[at].2, at, &terms)?;
                    let types: Vec<Term> = eqs
                        .iter()
                        .map(|&j| at_leaf(self, &rp.binders[j].2, j, &terms))
                        .collect::<R<_>>()?;
                    self.refute(&ty, *vars, &types, guarded.then_some(*row), to)?
                }
                HypProof::Fact(j) => {
                    let (_, fact, at) =
                        self.facts
                            .iter()
                            .rev()
                            .find(|(r, ..)| r == j)
                            .ok_or_else(|| {
                                Stop::Skip(
                                    "a case's hypothesis about an earlier arm's condition is \
                                 needed where that condition wasn't tested"
                                        .into(),
                                )
                            })?;
                    fact.shift(&self.g(), to - at, 0)?
                }
                HypProof::Unlisted { var, chars } => {
                    let (id, new) = self.e.induct_unlisted(self.d, &mut self.discs, chars)?;
                    if let Some(p) = new {
                        self.made.extend([p, id]);
                    }
                    let (_, trivial) = (self.g().env.registry().ctor(Builtin::Trivial))
                        .ok_or_else(|| Stop::Skip("no `Trivial`".into()))?;
                    let unit = (self.g().env.registry().data(Builtin::Unit))
                        .ok_or_else(|| Stop::Skip("no `Unit`".into()))?;
                    let given = [terms[*var].clone(), Term::Ctor(unit, trivial, Vec::new())];
                    apps(
                        Term::Def(id),
                        given.into_iter().map(|t| (t, Icit::Explicit)),
                    )
                }
            };
            terms.push(proof);
        }
        let q = self.lay.prefix();
        let tk = rp.binders.len();
        let proof = &rp.term;
        remap(&self.g(), proof, q + tk, to, &|l| {
            Some(if l < q {
                Term::Var(to - 1 - l)
            } else {
                terms[l - q].clone()
            })
        })?
        .ok_or_else(|| Stop::Skip("a case's proof couldn't be moved to its leaf".into()))
    }
}

/// What a branch of a split knows ([`Tree::enter`]).
#[derive(Default)]
struct Entered {
    /// The constructor's result can't have the indices here.
    conflict: bool,
    /// The fields' types, each at its own level.
    types: Vec<Term>,
    /// The variables the indices fix, by level.
    solved: Vec<(usize, PV)>,
}

impl PV {
    /// `t`, a term at `depth`, as far as it is constructors, numbers and
    /// variables.
    ///
    /// Depth: one frame for each constructor inside another in an index.
    fn of(t: &Term, depth: usize) -> PV {
        match t.strip_loc() {
            Term::Var(i) => PV::Var(depth - 1 - i),
            Term::Ctor(d, c, args) => {
                PV::Ctor(*d, *c, args.iter().map(|a| PV::of(a, depth)).collect())
            }
            Term::Nat(n) => PV::Nat(n.clone()),
            t => PV::Term(t.clone(), depth),
        }
    }
}

/// Matches the arm's pattern `pat` (a term of its shape) against `v`,
/// recording the value of each of its variables (by position in the
/// shape's telescope).
fn bind(g: &Ev, pat: &Term, shape: &Shape, v: &PV, out: &mut Vec<Option<PV>>) -> R<()> {
    let mismatch = || Stop::Skip("an arm's patterns don't match its leaf".into());
    match pat.strip_loc() {
        Term::Var(i) => {
            let l = shape.depth - 1 - i;
            let j = shape
                .tele
                .iter()
                .position(|&x| x == l)
                .ok_or_else(mismatch)?;
            out[j] = Some(v.clone());
            Ok(())
        }
        Term::Ctor(d, c, args) => match v {
            PV::Ctor(vd, vc, vs) if vd == d && vc == c && vs.len() == args.len() => {
                for (a, x) in args.iter().zip(vs) {
                    bind(g, a, shape, x, out)?;
                }
                Ok(())
            }
            PV::Nat(n) if g.env.builtins().nat == Some(*d) => {
                let (vc, vs) = if n.bits() == 0 {
                    (0, Vec::new())
                } else {
                    (1, vec![PV::Nat(Rc::new((**n).clone() - 1u32))])
                };
                if vc != *c || vs.len() != args.len() {
                    return Err(mismatch());
                }
                for (a, x) in args.iter().zip(&vs) {
                    bind(g, a, shape, x, out)?;
                }
                Ok(())
            }
            _ => Err(mismatch()),
        },
        Term::Nat(n) => {
            let nat = g.env.builtins().nat.ok_or_else(mismatch)?;
            match v {
                PV::Nat(m) if m == n => Ok(()),
                PV::Ctor(d, c, vs) if *d == nat => {
                    if n.bits() == 0 {
                        return if *c == 0 { Ok(()) } else { Err(mismatch()) };
                    }
                    let [inner] = vs.as_slice() else {
                        return Err(mismatch());
                    };
                    if *c != 1 {
                        return Err(mismatch());
                    }
                    bind(
                        g,
                        &Term::Nat(Rc::new((**n).clone() - 1u32)),
                        shape,
                        inner,
                        out,
                    )
                }
                _ => Err(mismatch()),
            }
        }
        // A proof field (a character literal's `MkChar 97 byComputing`): it
        // binds nothing, and any two proofs are equal.
        Term::Refl => Ok(()),
        _ => skip("an arm's pattern isn't constructors and variables, the patterns that are read"),
    }
}

/// Whether each field on `path` is declared at a data type, so the hidden
/// definition that follows it can be stated over its root type's parameters.
fn generic_path(g: &Ev, path: &[(DataId, usize, usize)], at: &Differs) -> bool {
    path.iter().enumerate().all(|(i, &(data, ctor, field))| {
        let next = path.get(i + 1).map_or(at.data(), |p| p.0);
        let fields = &g.data(data).ctors()[ctor].fields;
        matches!(fields[field].1.strip_loc(), Term::Data(d, _) if *d == next)
    })
}

/// The closed instance of the type (`args`, at `depth`) that a hidden
/// definition telling a value apart along `path` is stated at, where a
/// field on the path is declared at a parameter's type (as `Some`'s): only
/// the instance makes it a data type. None where the definition can be
/// stated over the type's parameters.
fn apart_instance(
    g: &Ev,
    path: &[(DataId, usize, usize)],
    at: &Differs,
    args: &[Term],
    depth: usize,
) -> R<Option<Vec<Term>>> {
    if generic_path(g, path, at) {
        return Ok(None);
    }
    let closed: Option<Vec<Term>> = (args.iter())
        .map(|a| remap(g, a, depth, 0, &|_| None).ok().flatten())
        .collect();
    match closed {
        Some(closed) => Ok(Some(closed)),
        None => skip(
            "two patterns differ inside a field whose type is a type parameter's, at a type \
             with variables, so it isn't proved",
        ),
    }
}
