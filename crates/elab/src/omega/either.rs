//! A goal `p ∨ q` neither side of which one `Bool` decides (SW-8588).
//!
//! ```text
//! six < 26 ∨ (26 ≤ six ∧ six < 52) ∨ 52 ≤ six
//! ```
//!
//! [`prove_or`] takes a side by cases where it is a comparison: that side
//! where it holds, and the other with its negation as a fact. A side made of
//! several, `26 ≤ six ∧ six < 52`, it leaves out, and proves the other alone;
//! what the search then finds are values for which the other side fails, and
//! the side left out may well hold for them. So
//!
//! - a failure of one side proved alone never gives those values
//!   ([`Alone::Readable`], `explain::failed`), and
//! - the goal is then tried again with such a side taken apart: by cases on
//!   each comparison in it, and wherever one makes it fail, the other side is
//!   proved with that as a fact ([`by_prop`]). Whatever values that finds
//!   make both sides fail.
//!
//! The second is for `arithmetic` as written, and only where the definition
//! doesn't check without ([`crate::further`]), so whatever is proved without
//! it keeps its proof.

use super::*;

/// How `arithmetic` as written treats a goal `p ∨ q` neither side of which
/// one `Bool` decides.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Either {
    /// One side is proved alone, and none was met so far whose other side
    /// could be taken apart.
    Unmet,
    /// One side is proved alone, and one was met: worth another try.
    Met,
    /// A side is taken apart.
    Apart,
}

/// Whether what is being proved is one side of the goal, the other left out.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Alone {
    /// No: the other sides are facts, refuted.
    No,
    /// The other side is something `arithmetic` doesn't read.
    Unread,
    /// The other side is arithmetic, so it can hold for the values that make
    /// this one fail.
    Readable,
}

/// How much of a proposition `arithmetic` can take by cases.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Reads {
    Nothing,
    /// Some alternatives of it: where they fail it isn't refuted.
    Partly,
    All,
}

/// One comparison, by the `Bool` that decides it.
struct Comparison {
    test: Value,
    /// Which value of `test` makes it hold.
    when: bool,
    /// The decision whose test this is, for an equation of numbers; without
    /// one, the comparison is `test = when` itself.
    decision: Option<Value>,
}

/// Why a proposition taken by cases holds in the case reached: what its
/// proof is made of, by the levels of the cases' hypotheses.
#[derive(Clone)]
enum Holds {
    /// The hypothesis at this level.
    Hypothesis(usize),
    /// From the hypothesis at this level that the decision's test is `True`.
    Decided(Value, usize),
    Both(Rc<Holds>, Rc<Holds>),
    Side(usize, Rc<Holds>),
    /// The facts now in scope prove it.
    Facts(Value),
}

/// What to do in a case where the proposition holds.
type Yes<'a> = &'a dyn Fn(&mut Ctx, &[Extra], Holds) -> Result<Term>;
/// What to do in a case where it fails.
type No<'a> = &'a dyn Fn(&mut Ctx, &[Extra]) -> Result<Term>;

/// The goal [`by_prop`] proves, and what it is made with.
struct Goal<'a> {
    lib: &'a Lib,
    goal: &'a Value,
    span: Span,
}

/// `p`, forced, as a comparison of numbers or a test of some.
fn comparison(cx: &Ctx, lib: &Lib, p: &Value) -> Result<Option<Comparison>> {
    let Value::Eq(ty, l, r) = p else {
        return Ok(None);
    };
    if is_data(cx, ty, lib.bool)? {
        let when = if is_ctor(cx, r, lib.tru)? {
            true
        } else if is_ctor(cx, r, lib.fls)? {
            false
        } else {
            return Ok(None);
        };
        return Ok(bool_form(cx, lib, l)?.map(|_| Comparison {
            test: (**l).clone(),
            when,
            decision: None,
        }));
    }
    let decides = if is_data(cx, ty, lib.nat)? {
        lib.nat_dec_eq
    } else if is_data(cx, ty, lib.int)? {
        lib.int_dec_eq
    } else {
        return Ok(None);
    };
    let decision = apps(
        Term::Def(decides),
        vec![cx.quote_folded(l)?, cx.quote_folded(r)?],
    );
    let test = cx.eval(&Term::Proj(lib.decidable, 0, Rc::new(decision.clone())))?;
    Ok(Some(Comparison {
        test,
        when: true,
        decision: Some(cx.eval(&decision)?),
    }))
}

/// `p`, forced, as a proposition about numbers that `arithmetic` proves it
/// from, and that it proves: the bounds of a membership in a range, and the
/// numbers of an equation or an order between values of a type of one.
fn about_numbers(cx: &Ctx, lib: &Lib, p: &Value) -> Result<Option<Value>> {
    if let Some(ranges) = &lib.ranges
        && let Some((kind, args)) = ranges.parts(cx, p)?
        && !matches!(kind, RangeKind::Step)
    {
        let (_, ty) = lemma(cx, ranges.of(kind), &args)?;
        let Value::Pi(_, _, bounds, _, _) = force(&cx.g(), ty)? else {
            unreachable!("a range lemma takes the bounds")
        };
        return Ok(Some((*bounds).clone()));
    }
    if let Value::Eq(ty, l, r) = p
        && let Some((d, base)) = new_type_base(cx, lib, ty)?
    {
        let (l, r) = (new_type_value(cx, d, l)?, new_type_value(cx, d, r)?);
        return Ok(Some(values_equal(&base, &l, &r)));
    }
    let refuted = match negated(cx, lib, p)? {
        Some(q) => Some(force(&cx.g(), q)?),
        None => None,
    };
    Ok(field_order(cx, lib, p, refuted.as_ref())?.map(|order| order.numbers))
}

/// How much of `p` [`by_prop`] can take by cases.
///
/// Depth: the connectives of a goal as computed, which [`prove_goal`] goes
/// down the same way.
fn reads(cx: &Ctx, lib: &Lib, p: &Value) -> Result<Reads> {
    if let Some(numbers) = about_numbers(cx, lib, p)? {
        return reads(cx, lib, &numbers);
    }
    let p = force(&cx.g(), p.clone())?;
    if comparison(cx, lib, &p)?.is_some() {
        return Ok(Reads::All);
    }
    if let Value::Data(d, params) = &p {
        if *d == lib.void {
            return Ok(Reads::All);
        }
        if let [a, b] = &params[..]
            && (*d == lib.and || *d == lib.or)
        {
            let (a, b) = (reads(cx, lib, a)?, reads(cx, lib, b)?);
            return Ok(match (a.min(b), a.max(b)) {
                (Reads::Nothing, Reads::Nothing) => Reads::Nothing,
                (Reads::Nothing, _) if *d == lib.and => Reads::Nothing,
                (Reads::Nothing, _) => Reads::Partly,
                (least, _) => least,
            });
        }
        return Ok(Reads::Nothing);
    }
    // Where part of `q` isn't read, that the rest fails doesn't prove `¬q`.
    Ok(match negated(cx, lib, &p)? {
        Some(q) if reads(cx, lib, &q)? == Reads::All => Reads::All,
        _ => Reads::Nothing,
    })
}

/// Whether `p` is made of comparisons of numbers only.
pub(super) fn all_read(cx: &Ctx, lib: &Lib, p: &Value) -> Result<bool> {
    Ok(reads(cx, lib, p)? == Reads::All)
}

/// A decision of `p`, whose parts are comparisons. `None` where a part is a
/// membership in a range or about a type of one number.
///
/// Depth: as [`reads`].
pub(super) fn decision(cx: &Ctx, lib: &Lib, p: &Value) -> Result<Option<Term>> {
    let p = force(&cx.g(), p.clone())?;
    if let Value::Eq(ty, l, r) = &p {
        for (of, decides) in [lib.nat, lib.int, lib.bool].into_iter().zip(lib.dec_eq) {
            if is_data(cx, ty, of)? {
                let sides = vec![cx.quote_folded(l)?, cx.quote_folded(r)?];
                return Ok(Some(apps(Term::Def(decides), sides)));
            }
        }
        return Ok(None);
    }
    if let Value::Data(d, params) = &p
        && let [a, b] = &params[..]
        && (*d == lib.and || *d == lib.or)
    {
        let (Some(left), Some(right)) = (decision(cx, lib, a)?, decision(cx, lib, b)?) else {
            return Ok(None);
        };
        let which = match *d == lib.and {
            true => lib.decidable_and,
            false => lib.decidable_or,
        };
        let (left, right) = (
            (left.clone(), cx.eval(&left)?),
            (right.clone(), cx.eval(&right)?),
        );
        let args = [both(cx, a)?, both(cx, b)?, left, right];
        return Ok(Some(lemma(cx, which, &args)?.0));
    }
    if let Some(q) = negated(cx, lib, &p)?
        && let Some(decided) = decision(cx, lib, &q)?
    {
        let decided = (decided.clone(), cx.eval(&decided)?);
        let args = [both(cx, &q)?, decided];
        return Ok(Some(lemma(cx, lib.decidable_not, &args)?.0));
    }
    Ok(None)
}

/// How the side `q` of `p ∨ q` is proved alone.
pub(super) fn alone(cx: &Ctx, lib: &Lib, p: &Value) -> Result<Alone> {
    Ok(match reads(cx, lib, p)? {
        Reads::Nothing => Alone::Unread,
        Reads::Partly | Reads::All => Alone::Readable,
    })
}

/// The proof of a proposition that `holds`, in the case `cx` is in.
///
/// Depth: as [`reads`].
fn proof(cx: &mut Ctx, at: &Goal, extra: &[Extra], holds: &Holds) -> Result<Term> {
    let hypothesis = |cx: &Ctx, level: usize| Term::Var(cx.level() - 1 - level);
    Ok(match holds {
        Holds::Hypothesis(level) => hypothesis(cx, *level),
        Holds::Decided(decision, level) => {
            decision_field(cx, at.lib, 1, decision, hypothesis(cx, *level))?
        }
        Holds::Both(a, b) => {
            let fields = vec![proof(cx, at, extra, a)?, proof(cx, at, extra, b)?];
            Term::ctor(at.lib.and, 0, fields)
        }
        Holds::Side(side, a) => Term::ctor(at.lib.or, *side, vec![proof(cx, at, extra, a)?]),
        Holds::Facts(p) => prove_goal(cx, at.lib, p, extra, at.span)?,
    })
}

/// The goal by cases on `p`: `yes` in each case where it holds, `no` in each
/// where it fails, with what makes it so in scope. An alternative that isn't
/// read ([`reads`]) counts as failing, with no fact that says so.
///
/// Depth: as [`reads`].
fn by_prop(cx: &mut Ctx, at: &Goal, p: &Value, extra: &[Extra], yes: Yes, no: No) -> Result<Term> {
    if let Some(numbers) = about_numbers(cx, at.lib, p)? {
        let from_facts: Yes = &|cx, extra, _| yes(cx, extra, Holds::Facts(p.clone()));
        return by_prop(cx, at, &numbers, extra, from_facts, no);
    }
    let p = &force(&cx.g(), p.clone())?;
    if let Some(comparison) = comparison(cx, at.lib, p)? {
        let Comparison {
            test,
            when,
            decision,
        } = comparison;
        let case = |cx: &mut Ctx, extra: &[Extra], value: bool| {
            if value != when {
                return no(cx, extra);
            }
            let level = cx.level() - 1;
            let holds = match &decision {
                Some(decision) => Holds::Decided(decision.clone(), level),
                None => Holds::Hypothesis(level),
            };
            yes(cx, extra, holds)
        };
        return by_cases(
            cx,
            at.lib,
            &test,
            at.goal,
            extra,
            |cx, extra| case(cx, extra, true),
            |cx, extra| case(cx, extra, false),
        );
    }
    if let Value::Data(d, params) = p
        && let [a, b] = &params[..]
    {
        if *d == at.lib.and {
            let then: Yes = &|cx, extra, first| {
                let first = Rc::new(first);
                let both: Yes = &|cx, extra, second| {
                    yes(cx, extra, Holds::Both(first.clone(), Rc::new(second)))
                };
                by_prop(cx, at, b, extra, both, no)
            };
            return by_prop(cx, at, a, extra, then, no);
        }
        if *d == at.lib.or {
            let left: Yes = &|cx, extra, h| yes(cx, extra, Holds::Side(0, Rc::new(h)));
            let right: Yes = &|cx, extra, h| yes(cx, extra, Holds::Side(1, Rc::new(h)));
            let otherwise: No = &|cx, extra| by_prop(cx, at, b, extra, right, no);
            return by_prop(cx, at, a, extra, left, otherwise);
        }
    }
    if let Some(q) = negated(cx, at.lib, p)?
        && reads(cx, at.lib, &q)? == Reads::All
    {
        let fails: Yes = &|cx, extra, _| no(cx, extra);
        let holds: No = &|cx, extra| yes(cx, extra, Holds::Facts(p.clone()));
        return by_prop(cx, at, &q, extra, fails, holds);
    }
    no(cx, extra)
}

/// `goal`, `Or p q`, by cases on the parts of `p` if they are read and
/// otherwise of `q`; the other side is proved wherever that one fails. `None`
/// if one side isn't read at all, or the goal has had its splits.
///
/// A case that contradicts the facts at once costs no split, as for a
/// disjunction among the facts (`split.rs`), and one more is what there is to
/// prove anyway; any further one is charged to [`search::Limits::splits`],
/// for the whole goal.
pub(super) fn prove_apart(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Value,
    [p, q]: [&Value; 2],
    extra: &[Extra],
    span: Span,
) -> Result<Option<Term>> {
    if reads(cx, lib, q)? == Reads::Nothing || reads(cx, lib, p)? == Reads::Nothing {
        return Ok(None);
    }
    let at = Goal { lib, goal, span };
    let void = Value::Data(lib.void, Vec::new().into());
    let before = lib.goal_splits.get();
    let met = std::cell::Cell::new(false);
    let out = std::cell::Cell::new(false);
    let yes: Yes = &|cx, extra, holds| {
        let proof = proof(cx, &at, extra, &holds)?;
        Ok(Term::ctor(lib.or, 0, vec![proof]))
    };
    let no: No = &|cx, extra| {
        let refuted = crate::undo::attempt(cx, |cx| {
            linear(cx, lib, super::Goal::Void, &void, extra, span)
        })?;
        if let Some(refuted) = refuted {
            let args = [both(cx, goal)?, (refuted, void.clone())];
            return Ok(lemma(cx, lib.exfalso, &args)?.0);
        }
        if met.replace(true) {
            match lib.goal_splits.get().checked_sub(1) {
                Some(left) => lib.goal_splits.set(left),
                None => out.set(true),
            }
        }
        if out.get() {
            return Err(Diagnostic::error("E-ARITHMETIC", "out of splits"));
        }
        let proof = prove_goal(cx, lib, q, extra, span)?;
        Ok(Term::ctor(lib.or, 1, vec![proof]))
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    match by_prop(cx, &at, p, extra, yes, no) {
        Err(e) if !crate::undo::fatal(&e) && out.get() => {
            snapshot.restore(cx);
            lib.goal_splits.set(before);
            Ok(None)
        }
        settled => settled.map(Some),
    }
}

/// `prove`, and if it fails having left out a side that could be taken apart,
/// once more with those taken apart, in the second check of a body or a
/// statement ([`crate::further`]): the first only notes `at`. The second
/// failure is the one reported, so its values make the whole goal fail.
pub(super) fn taking_apart(
    cx: &mut Ctx,
    lib: &Lib,
    at: Span,
    prove: impl Fn(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    lib.either.set(Either::Unmet);
    let snapshot = crate::undo::Snapshot::take(cx);
    let first = match prove(cx) {
        Err(e) if !crate::undo::fatal(&e) && lib.either.get() == Either::Met => e,
        settled => return settled,
    };
    let total = crate::known_arms::steps(cx.e);
    let Some(work) = (cx.e.decl.further).allowed(at, total, HINT_TRY.work) else {
        return Err(first);
    };
    let before = cx.g().machine.budget.total_work();
    lib.either.set(Either::Apart);
    lib.goal_splits.set(lib.limits.splits);
    let tried = within_try(cx, Limits { work, ..HINT_TRY }, |cx| {
        snapshot.restore(cx);
        prove(cx)
    });
    let took = cx.g().machine.budget.total_work() - before;
    let found = matches!(tried, Some(Ok(_)));
    (cx.e.decl.further).tried(at, found, took);
    match tried {
        Some(Err(_)) => (cx.e.decl.further).says_more(at),
        None => cx.e.decl.further.ran_out(),
        Some(Ok(_)) => {}
    }
    tried.unwrap_or(Err(first))
}
