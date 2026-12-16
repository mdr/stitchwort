//! The quoted facts, the linear search around them, and the splits on disjunctions among the facts.

use super::*;

/// A fact with its sides quoted (and, for an operation, its atom `t`).
pub(super) struct Quoted {
    pub(super) fact: Fact,
    pub(super) t: Option<NTerm>,
    pub(super) sides: Sides,
}

impl Quoted {
    pub(super) fn t(&self) -> &NTerm {
        self.t.as_ref().expect("an operation fact has its atom")
    }

    /// The sides of a fact about `Nat`s.
    pub(super) fn nat(&self) -> (&NTerm, &NTerm) {
        match &self.sides {
            Sides::Nat(a, b) => (a, b),
            Sides::Int(..) => unreachable!("a fact about `Nat`s"),
        }
    }

    /// Its rows, as `Std.Omega.Fact.rows` makes them.
    pub(super) fn rows(&self, n: usize) -> Option<Vec<Row>> {
        if let Sides::Int(a, b) = &self.sides {
            return Some(match self.fact.kind {
                Kind::Le => vec![ile_row(a, b, n)?],
                Kind::NotLe => vec![ile_row(&b.succ(), a, n)?],
                Kind::Lt => vec![ile_row(&a.succ(), b, n)?],
                Kind::NotLt => vec![ile_row(b, a, n)?],
                Kind::Eq => vec![ile_row(a, b, n)?, ile_row(b, a, n)?],
                Kind::Ne => Vec::new(),
                Kind::Op(_) => unreachable!("operation facts are about `Nat`s"),
            });
        }
        let (a, b) = self.nat();
        Some(match self.fact.kind {
            Kind::Le => vec![le_row(a, b, n)?],
            Kind::Eq => vec![le_row(a, b, n)?, le_row(b, a, n)?],
            Kind::NotLe => vec![le_row(&NTerm::Succ(Box::new(b.clone())), a, n)?],
            Kind::Lt | Kind::NotLt => unreachable!("only `Int` facts are `Lt`/`NotLt`"),
            Kind::Ne => Vec::new(),
            Kind::Op(OpKind::Sub) => {
                let tb = NTerm::Add(Box::new(self.t().clone()), Box::new(b.clone()));
                vec![le_row(self.t(), a, n)?, le_row(a, &tb, n)?]
            }
            Kind::Op(OpKind::Max) => vec![le_row(a, self.t(), n)?, le_row(b, self.t(), n)?],
            Kind::Op(OpKind::Min) => vec![le_row(self.t(), a, n)?, le_row(self.t(), b, n)?],
        })
    }

    /// How many rows it has.
    pub(super) fn row_count(&self) -> usize {
        match self.fact.kind {
            Kind::Ne => 0,
            Kind::Le | Kind::NotLe | Kind::Lt | Kind::NotLt => 1,
            Kind::Eq | Kind::Op(_) => 2,
        }
    }

    /// Its two cases' rows (`Std.Omega.Fact.left`/`right`), if it has cases.
    pub(super) fn cases(&self, n: usize) -> Option<Option<(Vec<Row>, Vec<Row>)>> {
        if let Sides::Int(a, b) = &self.sides {
            return Some(match self.fact.kind {
                Kind::Ne => Some((
                    vec![ile_row(&a.succ(), b, n)?],
                    vec![ile_row(&b.succ(), a, n)?],
                )),
                _ => None,
            });
        }
        let (a, b) = self.nat();
        let (left, right) = match self.fact.kind {
            Kind::Le | Kind::Eq | Kind::NotLe | Kind::Lt | Kind::NotLt => return Some(None),
            Kind::Ne => (
                form_rows(&[Form::Lt(a, b)], n)?,
                form_rows(&[Form::Lt(b, a)], n)?,
            ),
            Kind::Op(OpKind::Sub) => {
                let t = self.t();
                let tb = NTerm::Add(Box::new(t.clone()), Box::new(b.clone()));
                let zero = NTerm::Lit(BigUint::default());
                (
                    form_rows(&[Form::Le(b, a), Form::Eq(&tb, a)], n)?,
                    form_rows(&[Form::Lt(a, b), Form::Eq(t, &zero)], n)?,
                )
            }
            Kind::Op(OpKind::Max) => (
                form_rows(&[Form::Le(a, b), Form::Eq(self.t(), b)], n)?,
                form_rows(&[Form::Lt(b, a), Form::Eq(self.t(), a)], n)?,
            ),
            Kind::Op(OpKind::Min) => (
                form_rows(&[Form::Le(a, b), Form::Eq(self.t(), a)], n)?,
                form_rows(&[Form::Lt(b, a), Form::Eq(self.t(), b)], n)?,
            ),
        };
        Some(Some((left, right)))
    }

    pub(super) fn atoms(&self, out: &mut BTreeSet<usize>) {
        if let Some(t) = &self.t {
            t.atoms(out);
        }
        self.sides.atoms(out);
    }

    pub(super) fn term(&self, lib: &Lib, map: &[Option<usize>]) -> Term {
        if let Sides::Int(a, b) = &self.sides {
            let which = match self.fact.kind {
                Kind::Le => lib.file,
                Kind::NotLe => lib.finotle,
                Kind::Lt => lib.filt,
                Kind::NotLt => lib.finotlt,
                Kind::Eq => lib.fieq,
                Kind::Ne => lib.fine,
                Kind::Op(_) => unreachable!("operation facts are about `Nat`s"),
            };
            let (a, b) = (a.renumber(map).term(lib), b.renumber(map).term(lib));
            return lib.ctor(which, vec![a, b]);
        }
        let (a, b) = self.nat();
        let (a, b) = (a.renumber(map).term(lib), b.renumber(map).term(lib));
        let which = match self.fact.kind {
            Kind::Le => lib.fle,
            Kind::Eq => lib.feq,
            Kind::NotLe => lib.fnotle,
            Kind::Lt | Kind::NotLt => unreachable!("only `Int` facts are `Lt`/`NotLt`"),
            Kind::Ne => lib.fne,
            Kind::Op(op) => {
                let which = match op {
                    OpKind::Sub => lib.fsub,
                    OpKind::Max => lib.fmax,
                    OpKind::Min => lib.fmin,
                };
                return lib.ctor(which, vec![self.t().renumber(map).term(lib), a, b]);
            }
        };
        lib.ctor(which, vec![a, b])
    }
}

/// The negated goal `Not (a <= b)`'s row (`Std.Omega.Goal.negRow` of `GLe a b`).
pub(super) fn neg_goal_row(a: &NTerm, b: &NTerm, n: usize) -> Option<Row> {
    le_row(&NTerm::Succ(Box::new(b.clone())), a, n)
}

/// The rows of the goals' negations (`Std.Omega.Goal.negRow`), one per
/// refutation: an equation has two, `Void` one with no row.
pub(super) fn negations(goal: &Goal, sides: Option<&Sides>, n: usize) -> Option<Vec<Option<Row>>> {
    Some(match (goal, sides) {
        (Goal::Eq(..), Some(Sides::Nat(a, b))) => {
            vec![Some(neg_goal_row(a, b, n)?), Some(neg_goal_row(b, a, n)?)]
        }
        (_, Some(Sides::Nat(a, b))) => vec![Some(neg_goal_row(a, b, n)?)],
        (Goal::IEq(..), Some(Sides::Int(a, b))) => {
            vec![
                Some(ile_row(&b.succ(), a, n)?),
                Some(ile_row(&a.succ(), b, n)?),
            ]
        }
        (Goal::ILt(..), Some(Sides::Int(a, b))) => vec![Some(ile_row(b, a, n)?)],
        (Goal::INotLe(..), Some(Sides::Int(a, b))) => vec![Some(ile_row(a, b, n)?)],
        (Goal::INotLt(..), Some(Sides::Int(a, b))) => vec![Some(ile_row(&a.succ(), b, n)?)],
        (_, Some(Sides::Int(a, b))) => vec![Some(ile_row(&b.succ(), a, n)?)],
        (_, None) => vec![None],
    })
}

/// A fact's sides, quoted as `Nat`s or `Int`s; `None` if one is unknown.
pub(super) fn quote_fact(
    cx: &mut Ctx,
    lib: &Lib,
    quoter: &mut Quoter,
    fact: &Fact,
    span: Span,
) -> Result<Option<Sides>> {
    Ok(if fact.int {
        let Ok(a) = quoter.quote_int(cx, lib, &fact.a, span)? else {
            return Ok(None);
        };
        let Ok(b) = quoter.quote_int(cx, lib, &fact.b, span)? else {
            return Ok(None);
        };
        Some(Sides::Int(a, b))
    } else {
        let Ok(a) = quoter.quote(cx, lib, &fact.a, span)? else {
            return Ok(None);
        };
        let Ok(b) = quoter.quote(cx, lib, &fact.b, span)? else {
            return Ok(None);
        };
        Some(Sides::Nat(a, b))
    })
}

/// Proves a linear goal (or `Void`) from the facts in scope and `extra`,
/// splitting the disjunctions among them if it must.
pub(super) fn linear(
    cx: &mut Ctx,
    lib: &Lib,
    goal: Goal,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let mut splits = lib.limits.splits;
    linear_split(cx, lib, &goal, expected, extra, span, &[], &mut splits)
}

/// [`linear_once`]; if that fails, one disjunction among the facts split
/// (`Or.elim`, `Bool.orElim`), each case proved the same way with its side
/// as a fact, as Lean's `arithmetic` does (`splitDisjunction`). `split` holds the
/// disjunctions already split, with the depth each proof was read at;
/// `splits` is how many more splits may be made.
#[allow(clippy::too_many_arguments)]
pub(super) fn linear_split(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    extra: &[Extra],
    span: Span,
    split: &[(Term, usize)],
    splits: &mut usize,
) -> Result<Term> {
    let (found, failure) = match linear_unsplit(cx, lib, goal, expected, extra, span)? {
        Unsplit::Proved(proof) => return Ok(proof),
        Unsplit::Again(extra) => {
            return linear_split(cx, lib, goal, expected, &extra, span, split, splits);
        }
        Unsplit::Failed(found, failure) => (found, failure),
    };
    let case = |cx: &mut Ctx, extra: &[Extra], split: &Split, splits: &mut usize| {
        linear_split(cx, lib, goal, expected, extra, span, split, splits)
    };
    split_first(
        cx, lib, expected, extra, found, split, splits, failure, span, case,
    )
}

/// What [`linear_unsplit`] found.
pub(super) enum Unsplit {
    Proved(Term),
    /// Not proved, but worth trying again with these facts.
    Again(Vec<Extra>),
    /// Not proved: the disjunctions among the facts, and why.
    Failed(Vec<Disjunction>, Diagnostic),
}

/// [`linear_split`] before any split: [`linear_once`] on the facts as
/// they are. Out of line, so that the frame each split's cases stand on
/// doesn't hold what reading the facts takes (SW-6782).
#[inline(never)]
pub(super) fn linear_unsplit(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Goal,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Unsplit> {
    let reader = read_context(cx, lib, extra)?;
    let found = reader.disjunctions.clone();
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut sizes = Vec::new();
    let failure = match linear_once(cx, lib, goal, expected, span, reader, &mut sizes) {
        Ok(proof) => return Ok(Unsplit::Proved(proof)),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(e) => e,
    };
    snapshot.restore(cx);
    // Atoms `Int.natAbs t` the facts don't say anything about yet: try again
    // with `Int.natAbsDichotomy t` among them, a disjunction split like any
    // other (costing nothing when one side contradicts the facts at once).
    let dichotomies = nat_abs_dichotomies(cx, lib, extra, &sizes)?;
    if !dichotomies.is_empty() {
        let mut extra = extra.to_vec();
        extra.extend(dichotomies);
        return Ok(Unsplit::Again(extra));
    }
    Ok(Unsplit::Failed(found, failure))
}

/// The disjunctions already split, each proof with the depth it was read
/// at.
pub(super) type Split = [(Term, usize)];

/// `expected` by splitting a disjunction of `found` that isn't in `split`
/// and whose sides both say something `arithmetic` reads, each case proved by
/// `case` with its side in scope; `failure` if there is none, or no splits
/// are left.
///
/// A disjunction one of whose sides contradicts the facts without any
/// splitting (a unit, as in DPLL) is taken first, and costs no split: its
/// other side is all that's left. Otherwise the first is split. So a fact
/// such as `(a <= b && c < d) = False` from a goal's other side, which only
/// one case of some other disjunction settles, waits until that case is
/// split rather than doubling every case before it.
#[allow(clippy::too_many_arguments)]
pub(super) fn split_first(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    found: Vec<Disjunction>,
    split: &Split,
    splits: &mut usize,
    failure: Diagnostic,
    span: Span,
    mut case: impl FnMut(&mut Ctx, &[Extra], &Split, &mut usize) -> Result<Term>,
) -> Result<Term> {
    let (d, closed, charged) = choose_split(
        cx, lib, expected, extra, found, split, splits, failure, span,
    )?;
    let mut split = split.to_vec();
    split.push((d.proof.clone(), cx.level()));
    let mut prove_case = |cx: &mut Ctx, side: &Value, splits: &mut usize| {
        assuming(cx, "case", side, extra, |cx, extra| {
            case(cx, extra, &split, splits).map_err(|e| {
                e.with_note(format!(
                    "in the case `{}` of the disjunction from {}",
                    cx.show(side),
                    d.origin
                ))
            })
        })
    };
    let (left, right) = match closed {
        Some((closed, true)) => (closed, prove_case(cx, &d.right, splits)?),
        Some((closed, false)) => (prove_case(cx, &d.left, splits)?, closed),
        None => {
            // A left case that closes with no split of its own makes the
            // split a step along a chain (`p ∨ (q ∨ (r ∨ …))`, as a
            // membership in a literal list unfolds), not a branching: it is
            // given back, so a chain costs what its right end costs. The
            // left case is tried first with no splits allowed, so splits
            // given back can't nest inside one another and every branching
            // is still counted. Only within `CHAIN` splits on one path: a
            // side can unfold to a new disjunction without end (a recursive
            // predicate), and the path's depth is what bounds the search
            // then.
            const CHAIN: usize = 64;
            let mut step = None;
            if charged && split.len() <= CHAIN {
                let snapshot = crate::undo::Snapshot::take(cx);
                match prove_case(cx, &d.left, &mut 0) {
                    Ok(left) => step = Some(left),
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => snapshot.restore(cx),
                }
            }
            let left = match step {
                Some(left) => {
                    *splits += 1;
                    left
                }
                None => prove_case(cx, &d.left, splits)?,
            };
            (left, prove_case(cx, &d.right, splits)?)
        }
    };
    or_elim(cx, lib, expected, d, left, right)
}

/// [`split_first`]'s choice: the disjunction to split, the proof of a side
/// that contradicts the facts if there is one, and whether the split is
/// charged to `splits`. Out of line, so that the frame the cases stand on
/// doesn't hold what choosing takes (SW-6782).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(super) fn choose_split(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    found: Vec<Disjunction>,
    split: &Split,
    splits: &mut usize,
    failure: Diagnostic,
    span: Span,
) -> Result<Chosen> {
    let mut open = Vec::new();
    for d in found {
        let mut done = false;
        for (proof, level) in split {
            if crate::matching::same(&proof.shift(&cx.g(), cx.level() - level, 0)?, &d.proof) {
                done = true;
            }
        }
        // A side that says nothing `arithmetic` reads leaves its case as hard as
        // before.
        if done || !says_something(cx, lib, &d.left)? || !says_something(cx, lib, &d.right)? {
            continue;
        }
        open.push(d);
    }
    let mut unit = None;
    if is_prop(cx, expected)?.is_some() {
        'units: for (i, d) in open.iter().enumerate() {
            for (side, left) in [(&d.left, true), (&d.right, false)] {
                if let Some(closed) = refuted_case(cx, lib, expected, side, extra, span)? {
                    unit = Some((i, Some((closed, left))));
                    break 'units;
                }
            }
        }
    }
    let mut charged = false;
    let (i, closed) = match unit {
        Some(unit) => unit,
        None => {
            let Some(d) = open.first() else {
                return Err(failure);
            };
            if *splits == 0 {
                return Err(failure.with_note(format!(
                    "`arithmetic` splits at most {} disjunctions among the facts, and more are left (the one from {}); split some by `match` first",
                    lib.limits.splits, d.origin
                )));
            }
            *splits -= 1;
            charged = true;
            (0, None)
        }
    };
    Ok((open.swap_remove(i), closed, charged))
}

/// What [`choose_split`] chose: the disjunction, the proof of the side
/// that contradicts the facts (`true` for the left) if there is one, and
/// whether the split is charged.
pub(super) type Chosen = (Disjunction, Option<(Term, bool)>, bool);

/// `d.proof` eliminated into `expected` by the proofs of its two cases.
#[inline(never)]
pub(super) fn or_elim(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    d: Disjunction,
    left: Term,
    right: Term,
) -> Result<Term> {
    let goal_term = cx.quote_folded(expected)?;
    Ok(match &d.bools {
        Some((p, q)) => {
            let elim = Term::Def(lib.or_elim);
            let elim = Term::app_icit(elim, cx.quote_folded(p)?, Icit::Implicit);
            let elim = Term::app_icit(elim, cx.quote_folded(q)?, Icit::Implicit);
            let elim = Term::app_icit(elim, goal_term, Icit::Implicit);
            apps(elim, vec![d.proof, left, right])
        }
        None => {
            let implicit = |t: Term, arg: Term| Term::app_icit(t, arg, Icit::Implicit);
            let elim = implicit(Term::Def(lib.prop_or_elim), cx.quote_folded(&d.left)?);
            let elim = implicit(elim, cx.quote_folded(&d.right)?);
            let elim = implicit(elim, goal_term);
            apps(elim, vec![d.proof, left, right])
        }
    })
}

/// `case => …` proving `expected` with `case: side` in scope, if the facts
/// with `side` contradict each other without splitting anything; `None`
/// (with nothing kept) if they don't.
pub(super) fn refuted_case(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    side: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Option<Term>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let void = Value::Data(lib.void, Vec::new().into());
    let made = assuming(cx, "case", side, extra, |cx, extra| {
        let reader = read_context(cx, lib, extra)?;
        let proof = linear_once(cx, lib, &Goal::Void, &void, span, reader, &mut Vec::new())?;
        let which = match is_prop(cx, expected)? {
            Some(false) => lib.absurd,
            _ => lib.exfalso,
        };
        Ok(lemma(cx, which, &[both(cx, expected)?, (proof, void.clone())])?.0)
    });
    match made {
        Ok(term) => Ok(Some(term)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}
