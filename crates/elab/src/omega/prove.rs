//! Proving a goal from the quoted facts: reading the goal, the `Bool` forms, and the cases a disjunctive or lexicographic goal splits into.

use super::*;

pub(super) fn nat_term(n: impl Into<BigUint>) -> Term {
    Term::Nat(Rc::new(n.into()))
}

pub(crate) fn internal(span: Span, message: String) -> Diagnostic {
    Diagnostic::error(
        "E-ARITHMETIC-INTERNAL",
        "`arithmetic` made a proof that doesn't check",
    )
    .with_kind(stitchwort_syntax::Kind::WrongProof)
    .with_label(span, message)
    .with_note("this is a bug in the compiler's `arithmetic`, not in the program")
}

/// What `arithmetic` was asked to prove, as far as it's linear: `a <= b`, `a = b`
/// on `Nat`, the same on `Int` with `a < b` and the two comparisons' `False`
/// (`Int.leq a b = False`, `Int.less a b = False`), or `Void`.
pub(super) enum Goal {
    Le(Value, Value),
    Eq(Value, Value),
    ILe(Value, Value),
    ILt(Value, Value),
    INotLe(Value, Value),
    INotLt(Value, Value),
    IEq(Value, Value),
    Void,
}

/// The data constructor `which` of `value`, if it is one.
pub(super) fn is_ctor(cx: &Ctx, value: &Value, which: (DataId, usize)) -> Result<bool> {
    Ok(matches!(force(&cx.g(), value.clone())?, Value::Ctor(d, c, _) if (d, c) == which))
}

pub(super) fn is_data(cx: &Ctx, value: &Value, which: DataId) -> Result<bool> {
    Ok(matches!(force(&cx.g(), value.clone())?, Value::Data(d, _) if d == which))
}

/// `def` applied to exactly these explicit and implicit arguments.
pub(super) fn call_args(value: &Value, def: DefId) -> Option<Vec<Value>> {
    match value {
        Value::Neutral(Head::Def(id), spine) if *id == def => spine
            .iter()
            .map(|e| match e {
                Elim::App(v, _) => Some(v.clone()),
                Elim::J { .. } | Elim::Proj(..) => None,
            })
            .collect(),
        _ => None,
    }
}

/// A `Bool` reading of `l`: `Nat.leq x y`, `Int.leq x y`, `Int.less x y`,
/// `p && q`, `p || q`, `not p`, or `Decidable.holds d` (with the
/// proposition it decides), `Nat.equal x y` among them as `Nat.decEq x y`'s.
pub(super) enum BoolForm {
    Leq(Value, Value),
    IntLeq(Value, Value),
    IntLess(Value, Value),
    And(Value, Value),
    Or(Value, Value),
    Not(Value),
    ToBool(Value, Value),
    /// `if h: p then yes h else False` whose branch uses its proof (`true`),
    /// or `if h: p then False else no h` (`false`): `p`, the decision, and
    /// the other branch.
    IfAnd(bool, Value, Value, Value),
    /// `if h: p then True else no h` whose branch uses the refutation: `p`,
    /// the decision, and `no`. Read only where it is `False`, which says
    /// that `p` is false, and then that the branch is.
    IfOr(Value, Value, Value),
}

/// `branch`, a function of a proof of `ty`, applied, if its body as written
/// doesn't use the proof; otherwise `None`. The stand-in proof it is applied
/// to (`Refl`) isn't one of `ty`, so it must not reach the term; a call
/// that only drops it once unfolded (`f n h`) counts as using it.
fn proof_free(cx: &Ctx, branch: &Value, ty: &Value) -> Result<Option<Value>> {
    let g = cx.g();
    let body = apply(&g, branch.clone(), cx.fresh_var(ty))?;
    if crate::check::quote_folded(&g, cx.level() + 1, &body)?.mentions(0) {
        return Ok(None);
    }
    Ok(Some(apply(&g, branch.clone(), Value::Refl)?))
}

pub(super) fn bool_form(cx: &Ctx, lib: &Lib, l: &Value) -> Result<Option<BoolForm>> {
    let l = force(&cx.g(), l.clone())?;
    // A comparison that has computed all the way: `True` is `Nat.leq 0 0`
    // and `False` is `Nat.leq 1 0`, so `h: 3 < 2` (`False = True`) is a fact.
    let number = |k: u32| Value::Nat(Rc::new(BigUint::from(k)));
    if is_ctor(cx, &l, lib.tru)? {
        return Ok(Some(BoolForm::Leq(number(0), number(0))));
    }
    if is_ctor(cx, &l, lib.fls)? {
        return Ok(Some(BoolForm::Leq(number(1), number(0))));
    }
    if let Some([x, y]) = call_args(&l, lib.leq).as_deref() {
        return Ok(Some(BoolForm::Leq(x.clone(), y.clone())));
    }
    if let Some([x, y]) = call_args(&l, lib.int_leq).as_deref() {
        return Ok(Some(BoolForm::IntLeq(x.clone(), y.clone())));
    }
    if let Some([x, y]) = call_args(&l, lib.int_less).as_deref() {
        return Ok(Some(BoolForm::IntLess(x.clone(), y.clone())));
    }
    if let Some([p, d]) = call_args(&l, lib.to_bool).as_deref() {
        return Ok(Some(BoolForm::ToBool(p.clone(), d.clone())));
    }
    // `m == n` on numbers: the test of `Nat.decEq m n`, which it computes to.
    if let Some([x, y]) = call_args(&l, lib.nat_equal).as_deref() {
        let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
        let p = Value::Eq(
            nat.into(),
            Rc::new(x.clone()).into(),
            Rc::new(y.clone()).into(),
        );
        let d = apps(
            Term::Def(lib.nat_dec_eq),
            vec![cx.quote_folded(x)?, cx.quote_folded(y)?],
        );
        return Ok(Some(BoolForm::ToBool(p, cx.eval(&d)?)));
    }
    // `x == y` on `Int`s: the test of `Int.decEq x y`, a field of that call.
    if let Value::Neutral(Head::Def(id), spine) = &l
        && *id == lib.int_dec_eq
        && let [Elim::App(x, _), Elim::App(y, _), Elim::Proj(_, 0)] = &spine[..]
    {
        let int = Rc::new(Value::Data(lib.int, Vec::new().into()));
        let p = Value::Eq(
            int.into(),
            Rc::new(x.clone()).into(),
            Rc::new(y.clone()).into(),
        );
        let d = Value::Neutral(Head::Def(*id), spine[..2].to_vec().into());
        return Ok(Some(BoolForm::ToBool(p, d)));
    }
    if let Some((p, d)) = field_order_test(cx, lib, &l)? {
        return Ok(Some(BoolForm::ToBool(p, d)));
    }
    if let Some([p]) = call_args(&l, lib.bool_not).as_deref() {
        return Ok(Some(BoolForm::Not(p.clone())));
    }
    // `p && q` is `Bool.ifThenElse p (u => q) (u => False)`, and `p || q` is
    // `Bool.ifThenElse p (u => True) (u => q)`.
    if let Some([_, p, t, e]) = call_args(&l, lib.ite).as_deref() {
        let trivial = cx.eval(&Term::ctor(lib.unit, 0, Vec::new()))?;
        let otherwise = apply(&cx.g(), e.clone(), trivial.clone())?;
        let then = apply(&cx.g(), t.clone(), trivial)?;
        if is_ctor(cx, &otherwise, lib.fls)? {
            return Ok(Some(BoolForm::And(p.clone(), then)));
        }
        if is_ctor(cx, &then, lib.tru)? {
            return Ok(Some(BoolForm::Or(p.clone(), otherwise)));
        }
    }
    // The same on a decided proposition, `Decidable.elim d (_ => q) (_ =>
    // False)` computed: the test, `d.holds`, for `p`. A branch that uses its
    // proof is read with the `Decidable.ifAnd…` lemmas instead, which give
    // it the proof from the test.
    if let Some(dite) = crate::carry::as_if(lib.elim_helper, &l) {
        let not_p = cx.eval(&Term::app(Term::Def(lib.not), cx.quote_folded(&dite.prop)?))?;
        let then = proof_free(cx, &dite.yes, &dite.prop)?;
        let otherwise = proof_free(cx, &dite.no, &not_p)?;
        let is = |cx: &Ctx, branch: &Option<Value>, which| match branch {
            Some(v) => is_ctor(cx, v, which),
            None => Ok(false),
        };
        if is(cx, &otherwise, lib.fls)? {
            return Ok(Some(match then {
                Some(then) => BoolForm::And(dite.test, then),
                None => BoolForm::IfAnd(true, dite.prop, dite.decision, dite.yes),
            }));
        }
        if is(cx, &then, lib.tru)? {
            return Ok(Some(match otherwise {
                Some(otherwise) => BoolForm::Or(dite.test, otherwise),
                None => BoolForm::IfOr(dite.prop, dite.decision, dite.no),
            }));
        }
        if is(cx, &then, lib.fls)? {
            return Ok(Some(BoolForm::IfAnd(
                false,
                dite.prop,
                dite.decision,
                dite.no,
            )));
        }
    }
    Ok(None)
}

/// `Not p` as a value (`p -> Void`, or the folded `Not p`): `p`.
pub(super) fn negated(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<Value>> {
    let value = force(&cx.g(), value.clone())?;
    if let Some([p]) = call_args(&value, lib.not).as_deref() {
        return Ok(Some(p.clone()));
    }
    if let Value::Pi(_, Icit::Explicit, dom, cod, _) = &value {
        let result = cod.apply(&cx.g(), cx.fresh_var(dom))?;
        if is_data(cx, &result, lib.void)? {
            return Ok(Some((**dom).clone()));
        }
    }
    Ok(None)
}

/// `which` applied to `args` (terms with their values), and its type.
pub(super) fn lemma(cx: &Ctx, which: DefId, args: &[(Term, Value)]) -> Result<(Term, Value)> {
    let g = cx.g();
    let mut term = Term::Def(which);
    let mut ty = g.def(which).ty_value().clone();
    for (arg, value) in args {
        let Value::Pi(_, icit, _, cod, _) = force(&g, ty)? else {
            return Err(internal(
                cx.span,
                "a bridge lemma has fewer parameters than expected".into(),
            ));
        };
        term = Term::app_icit(term, arg.clone(), icit);
        ty = cod.apply(&g, value.clone())?;
    }
    Ok((term, ty))
}

/// The field `k` (1 `sound`, 2 `complete`) of the decision `d`, applied to
/// `proof`.
pub(super) fn decision_field(
    cx: &Ctx,
    lib: &Lib,
    k: usize,
    d: &Value,
    proof: Term,
) -> Result<Term> {
    Ok(Term::app(
        Term::Proj(lib.decidable, k, Rc::new(cx.quote_folded(d)?)),
        proof,
    ))
}

/// A value with its term.
pub(super) fn both(cx: &Ctx, value: &Value) -> Result<(Term, Value)> {
    Ok((cx.quote_folded(value)?, value.clone()))
}

/// Proves `expected`, taking it apart where it's a logical form around
/// arithmetic.
pub(super) fn prove_goal(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    // A membership in a range, from its two bounds.
    if let Some(ranges) = &lib.ranges
        && let Some((kind, mut args)) = match ranges.parts(cx, expected)? {
            None => match ranges.named_parts(cx, expected)? {
                None => {
                    let short = lib.further.get() == Further::Read;
                    ranges.computed_parts(cx, lib, expected, short)?
                }
                found => found,
            },
            found => found,
        }
        && !matches!(kind, RangeKind::Step)
    {
        let which = ranges.of(kind);
        let (_, ty) = lemma(cx, which, &args)?;
        let Value::Pi(_, _, bounds, _, _) = force(&cx.g(), ty)? else {
            unreachable!("a range lemma takes the bounds")
        };
        let proof = prove_goal(cx, lib, &bounds, extra, span)?;
        args.push((proof, (*bounds).clone()));
        return Ok(lemma(cx, which, &args)?.0);
    }
    let goal = force(&cx.g(), expected.clone())?;
    // `l = r` between values of a `new` type over a number is `l.value =
    // r.value`, carried back by `Eq.cong T`: `T l.value` is `l` by eta.
    if let Value::Eq(ty, l, r) = &goal
        && let Some((d, base)) = new_type_base(cx, lib, ty)?
    {
        let (lv, rv) = (new_type_value(cx, d, l)?, new_type_value(cx, d, r)?);
        let values = values_equal(&base, &lv, &rv);
        let proof = prove_goal(cx, lib, &values, extra, span)?;
        let proof = (proof, values);
        return Ok(cong(cx, lib, &base, ty, new_type_ctor(d), &lv, &rv, proof)?.0);
    }
    // `l < r` in the order of a type of one number.
    if let Some(order) = field_order(cx, lib, &goal, None)? {
        let proof = prove_goal(cx, lib, &order.numbers, extra, span)?;
        return order.on_values(cx, proof);
    }
    match &goal {
        Value::Eq(ty, l, r) if is_data(cx, ty, lib.nat)? => {
            return linear(
                cx,
                lib,
                Goal::Eq((**l).clone(), (**r).clone()),
                expected,
                extra,
                span,
            );
        }
        Value::Eq(ty, l, r) if is_data(cx, ty, lib.int)? => {
            return linear(
                cx,
                lib,
                Goal::IEq((**l).clone(), (**r).clone()),
                expected,
                extra,
                span,
            );
        }
        Value::Eq(ty, ..) if is_data(cx, ty, lib.bool)? => {
            return prove_bool(cx, lib, expected, &goal, extra, span);
        }
        _ => {}
    }
    prove_other(cx, lib, expected, &goal, extra, span)
}

/// [`prove_goal`] of `goal`, which is `expected` computed: an equation of
/// `Bool`s. Out of line, as [`prove_other`] is: `prove_goal` calls itself, at
/// the deepest point of a proof by nested `cases`, and in one function every
/// level of that stood on the locals of every form of goal (SW-8492).
#[inline(never)]
fn prove_bool(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    goal: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    if let Value::Eq(_, l, r) = goal {
        let truth = if is_ctor(cx, r, lib.tru)? {
            Some(true)
        } else if is_ctor(cx, r, lib.fls)? {
            Some(false)
        } else {
            None
        };
        match (truth, bool_form(cx, lib, l)?) {
            (Some(true), Some(BoolForm::Leq(x, y))) => {
                return linear(cx, lib, Goal::Le(x, y), expected, extra, span);
            }
            (Some(truth), Some(BoolForm::IntLeq(x, y))) => {
                let goal = if truth {
                    Goal::ILe(x, y)
                } else {
                    Goal::INotLe(x, y)
                };
                return linear(cx, lib, goal, expected, extra, span);
            }
            (Some(truth), Some(BoolForm::IntLess(x, y))) => {
                let goal = if truth {
                    Goal::ILt(x, y)
                } else {
                    Goal::INotLt(x, y)
                };
                return linear(cx, lib, goal, expected, extra, span);
            }
            // `Nat.leq x y = False` from `y < x`.
            (Some(false), Some(BoolForm::Leq(x, y))) => {
                let less = Term::app(
                    Term::app(Term::Def(lib.less_than), cx.quote_folded(&y)?),
                    cx.quote_folded(&x)?,
                );
                let less = cx.eval(&less)?;
                let proof = prove_goal(cx, lib, &less, extra, span)?;
                let (y, x) = (both(cx, &y)?, both(cx, &x)?);
                let proof = (proof, less);
                return Ok(lemma(cx, lib.leq_false_of_less, &[y, x, proof])?.0);
            }
            (Some(true), Some(BoolForm::ToBool(p, d))) => {
                let proof = prove_goal(cx, lib, &p, extra, span)?;
                return decision_field(cx, lib, 2, &d, proof);
            }
            (Some(false), Some(BoolForm::ToBool(p, d))) => {
                let proof = refute_hypothesis(cx, lib, &p, extra, span)?;
                let not_p = cx.eval(&Term::app(Term::Def(lib.not), cx.quote_folded(&p)?))?;
                let args = [both(cx, &p)?, both(cx, &d)?, (proof, not_p)];
                return Ok(lemma(cx, lib.holds_false, &args)?.0);
            }
            (Some(true), Some(BoolForm::And(p, q))) => {
                let true_v = cx.eval(&Term::ctor(lib.tru.0, lib.tru.1, Vec::new()))?;
                let bool_ty = Rc::new(Value::Data(lib.bool, Vec::new().into()));
                let p_true = Value::Eq(
                    bool_ty.clone().into(),
                    Rc::new(p.clone()).into(),
                    Rc::new(true_v.clone()).into(),
                );
                let q_true = Value::Eq(
                    bool_ty.into(),
                    Rc::new(q.clone()).into(),
                    Rc::new(true_v).into(),
                );
                let hp = prove_goal(cx, lib, &p_true, extra, span)?;
                let hq = prove_goal(cx, lib, &q_true, extra, span)?;
                let args = [both(cx, &p)?, both(cx, &q)?, (hp, p_true), (hq, q_true)];
                return Ok(lemma(cx, lib.and_intro, &args)?.0);
            }
            // The test, then the branch given the proof (or refutation)
            // the test gives it.
            (Some(true), Some(BoolForm::IfAnd(then, p, d, branch))) => {
                let [_, _, intro] = lib.if_and_lemmas(then);
                let mut args = vec![both(cx, &p)?, both(cx, &d)?, both(cx, &branch)?];
                for _ in 0..2 {
                    let (_, ty) = lemma(cx, intro, &args)?;
                    let Value::Pi(_, _, premise, _, _) = force(&cx.g(), ty)? else {
                        return Err(internal(span, "an `if` lemma has too few premises".into()));
                    };
                    let proof = prove_goal(cx, lib, &premise, extra, span)?;
                    let value = cx.eval(&proof)?;
                    args.push((proof, value));
                }
                return Ok(lemma(cx, intro, &args)?.0);
            }
            // By cases on `p`: `True` is done, `False` leaves `q`.
            (Some(true), Some(BoolForm::Or(p, q))) => {
                let sides = |cx: &Ctx| -> Result<Vec<Term>> {
                    Ok(vec![cx.quote_folded(&p)?, cx.quote_folded(&q)?])
                };
                return by_cases(
                    cx,
                    lib,
                    &p,
                    goal,
                    extra,
                    |cx, _| Ok(or_intro(lib.or_left, sides(cx)?, Term::Var(0))),
                    |cx, extra| {
                        let q_true = bool_is(cx, lib, &q, true)?;
                        let side = prove_goal(cx, lib, &q_true, extra, span)?;
                        Ok(or_intro(lib.or_right, sides(cx)?, side))
                    },
                );
            }
            (Some(false), Some(BoolForm::Or(p, q))) => {
                let (p_false, q_false) =
                    (bool_is(cx, lib, &p, false)?, bool_is(cx, lib, &q, false)?);
                let hp = prove_goal(cx, lib, &p_false, extra, span)?;
                let hq = prove_goal(cx, lib, &q_false, extra, span)?;
                let args = [both(cx, &p)?, both(cx, &q)?, (hp, p_false), (hq, q_false)];
                return Ok(lemma(cx, lib.or_false_intro, &args)?.0);
            }
            // By cases on `p`: `False` is done, `True` leaves `q`.
            (Some(false), Some(BoolForm::And(p, q))) => {
                let sides = |cx: &Ctx| -> Result<Vec<Term>> {
                    Ok(vec![cx.quote_folded(&p)?, cx.quote_folded(&q)?])
                };
                return by_cases(
                    cx,
                    lib,
                    &p,
                    goal,
                    extra,
                    |cx, extra| {
                        let q_false = bool_is(cx, lib, &q, false)?;
                        let mut args = sides(cx)?;
                        args.push(prove_goal(cx, lib, &q_false, extra, span)?);
                        Ok(apps(Term::Def(lib.and_false_right), args))
                    },
                    |cx, _| {
                        let mut args = sides(cx)?;
                        args.push(Term::Var(0));
                        Ok(apps(Term::Def(lib.and_false_left), args))
                    },
                );
            }
            (Some(truth), Some(BoolForm::Not(p))) => {
                let other = bool_is(cx, lib, &p, !truth)?;
                let proof = prove_goal(cx, lib, &other, extra, span)?;
                let which = if truth {
                    lib.not_of_false
                } else {
                    lib.not_of_true
                };
                return Ok(lemma(cx, which, &[both(cx, &p)?, (proof, other)])?.0);
            }
            _ => {}
        }
        if truth.is_none()
            && let Some(proof) = prove_same_tests(cx, lib, goal, l, r, extra, span)?
        {
            return Ok(proof);
        }
    }
    prove_other(cx, lib, expected, goal, extra, span)
}

/// `goal`, an equation `l = r` of two tests, or of `True` or `False` with one
/// (SW-9429): the second turned round, the first by cases on `l`, as `r` is
/// what it is in each. `None` if it is of something else, and but in a further
/// try ([`knowing_products`]), which it asks for.
#[inline(never)]
fn prove_same_tests(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Value,
    l: &Value,
    r: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Option<Term>> {
    if bool_form(cx, lib, l)?.is_none() || bool_form(cx, lib, r)?.is_none() {
        return Ok(None);
    }
    if waits_for_a_further_try(lib) {
        return Ok(None);
    }
    for (which, truth) in [(lib.tru, true), (lib.fls, false)] {
        if is_ctor(cx, l, which)? {
            let proof = prove_goal(cx, lib, &bool_is(cx, lib, r, truth)?, extra, span)?;
            return Ok(Some(turned_round(cx, lib, r, l, proof)?));
        }
    }
    let side = |cx: &mut Ctx, extra: &[Extra], truth: bool| {
        let is = bool_is(cx, lib, r, truth)?;
        let proof = prove_goal(cx, lib, &is, extra, span).map_err(|e| {
            e.with_note(format!(
                "in the case where the left side, `{}`, is `{}`",
                cx.show(l),
                if truth { "True" } else { "False" }
            ))
        })?;
        let Value::Eq(ty, _, value) = &is else {
            unreachable!("`bool_is` gives an equation")
        };
        let back = turned_round(cx, lib, r, value, proof)?;
        let mut trans = Term::Def(builtin_def(cx, Builtin::EqTrans)?);
        for hidden in [&**ty, l, &**value, r] {
            trans = Term::app_icit(trans, cx.quote_folded(hidden)?, Icit::Implicit);
        }
        Ok(apps(trans, vec![Term::Var(0), back]))
    };
    let proof = by_cases(
        cx,
        lib,
        l,
        goal,
        extra,
        |cx, extra| side(cx, extra, true),
        |cx, extra| side(cx, extra, false),
    )?;
    Ok(Some(proof))
}

/// Whether this is the first try, which reads a goal that says that two things
/// are the same only for the facts to contradict each other. It is noted that
/// the goal is such a one, for a further try ([`knowing_products`]).
fn waits_for_a_further_try(lib: &Lib) -> bool {
    let first = lib.products.get() == Products::Atoms;
    if first {
        lib.met.set(Met {
            tests: true,
            ..lib.met.get()
        });
    }
    first
}

/// `goal`, `p ↔ q`: each side with the other as a fact (SW-9435). `None` if it
/// is of something else, and in the first try.
#[inline(never)]
fn prove_iff(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Option<Term>> {
    let Value::Data(iff, sides) = goal else {
        return Ok(None);
    };
    if !cx.g().env.registry().is_data(Builtin::Iff, *iff) || waits_for_a_further_try(lib) {
        return Ok(None);
    }
    let [p, q] = &sides[..] else {
        return Ok(None);
    };
    let mut ways = Vec::with_capacity(2);
    for (given, wanted) in [(p, q), (q, p)] {
        let way = assuming(cx, "h", given, extra, |cx, extra| {
            prove_goal(cx, lib, wanted, extra, span)
        });
        ways.push(way.map_err(|e| {
            e.with_note(format!(
                "this is the direction of the `↔` in which `{}` is given",
                cx.show(given)
            ))
        })?);
    }
    Ok(Some(Term::ctor(*iff, 0, ways)))
}

/// `proof` of `x = y`, two `Bool`s, turned round.
fn turned_round(cx: &Ctx, lib: &Lib, x: &Value, y: &Value, proof: Term) -> Result<Term> {
    let mut flipped = Term::Def(builtin_def(cx, Builtin::EqFlipped)?);
    for hidden in [&Value::Data(lib.bool, Vec::new().into()), x, y] {
        flipped = Term::app_icit(flipped, cx.quote_folded(hidden)?, Icit::Implicit);
    }
    Ok(Term::app(flipped, proof))
}

/// [`prove_goal`] of a `goal` that isn't an equation it reads.
#[inline(never)]
fn prove_other(
    cx: &mut Ctx,
    lib: &Lib,
    expected: &Value,
    goal: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    match goal {
        Value::Data(d, params) if *d == lib.or && params.len() == 2 => {
            let mut splits = lib.limits.splits;
            return prove_or(
                cx,
                lib,
                goal,
                &params[0],
                &params[1],
                extra,
                span,
                &[],
                &mut splits,
            );
        }
        Value::Data(d, _) if *d == lib.void => {
            return linear(cx, lib, Goal::Void, expected, extra, span);
        }
        Value::Data(d, params) if *d == lib.and && params.len() == 2 => {
            let p = prove_goal(cx, lib, &params[0], extra, span)?;
            let q = prove_goal(cx, lib, &params[1], extra, span)?;
            return Ok(Term::ctor(lib.and, 0, vec![p, q]));
        }
        Value::Data(d, params)
            if crate::decreasing::lex_parts_of(&cx.g(), *d, params.len()).is_some() =>
        {
            return lex_less(cx, lib, *d, params, extra, span);
        }
        _ => {}
    }
    if let Some(proof) = prove_iff(cx, lib, goal, extra, span)? {
        return Ok(proof);
    }
    if let Some(p) = negated(cx, lib, goal)? {
        // `l ≤ r` in the order of a type of one number.
        let compared = force(&cx.g(), p.clone())?;
        if let Some(order) = field_order(cx, lib, goal, Some(&compared))? {
            let proof = prove_goal(cx, lib, &order.numbers, extra, span)?;
            return order.on_values(cx, proof);
        }
        return refute_hypothesis(cx, lib, &p, extra, span);
    }
    // A goal that isn't arithmetic, from facts that contradict each other.
    // It may be a proposition whose sort isn't obvious from its head, such
    // as `x ∈ xs` stuck on a variable, so ask the kernel when `is_prop`
    // can't say.
    let unsupported = unsupported_goal(cx, goal, span);
    let prop = match is_prop(cx, goal)? {
        Some(prop) => prop,
        None => crate::cases::is_proposition(cx, goal)?,
    };
    let void = Value::Data(lib.void, Vec::new().into());
    let Ok(proof) = linear(cx, lib, Goal::Void, &void, extra, span) else {
        return Err(unsupported.with_generic_note(
            "for any other goal, `arithmetic` looks for facts that contradict each other, and found none",
        ));
    };
    let which = if prop { lib.exfalso } else { lib.absurd };
    let args = [both(cx, goal)?, (proof, void)];
    Ok(lemma(cx, which, &args)?.0)
}

/// `Nat.LexLess a1 a2 b1 b2`, a recursive call's obligation for `decreasing
/// (m1, m2)` (docs/proposals/well-founded-recursion.md, stage 3d): `a1 <
/// b1`, or else `a1 = b1` and `a2 < b2`.
pub(super) fn lex_less(
    cx: &mut Ctx,
    lib: &Lib,
    lex: DataId,
    params: &[Value],
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let less = |cx: &mut Ctx, a: &Value, b: &Value| -> Result<Value> {
        let term = Term::app(
            Term::app(Term::Def(lib.less_than), cx.quote_folded(a)?),
            cx.quote_folded(b)?,
        );
        cx.eval(&term)
    };
    if params.len() > 4 {
        return lex_less_long(cx, lib, lex, params, extra, span);
    }
    let first = less(cx, &params[0], &params[2])?;
    if let Some(proof) = crate::undo::attempt(cx, |cx| prove_goal(cx, lib, &first, extra, span))? {
        return Ok(Term::ctor(lex, 0, vec![proof]));
    }
    let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
    let same = Value::Eq(
        nat.into(),
        Rc::new(params[0].clone()).into(),
        Rc::new(params[2].clone()).into(),
    );
    let second = less(cx, &params[1], &params[3])?;
    let both = crate::undo::attempt(cx, |cx| {
        let same = prove_goal(cx, lib, &same, extra, span)?;
        let second = prove_goal(cx, lib, &second, extra, span)?;
        Ok((same, second))
    })?;
    if let Some((same, second)) = both {
        return Ok(Term::ctor(lex, 1, vec![same, second]));
    }
    let shown = |cx: &Ctx, v: &Value| cx.show(v);
    let (a1, a2, b1, b2) = (
        shown(cx, &params[0]),
        shown(cx, &params[1]),
        shown(cx, &params[2]),
        shown(cx, &params[3]),
    );
    Err(Diagnostic::error(
        "E-ARITHMETIC",
        format!("`arithmetic` can't show that `({a1}, {a2})` comes before `({b1}, {b2})`"),
    )
    .with_label(span, "this `arithmetic`")
    .with_note(format!(
        "it needs `{a1} < {b1}`, or `{a1} = {b1}` and `{a2} < {b2}`, from the facts in scope, and found neither"
    )))
}

/// [`lex_less`] for three or four parts, `Nat.LexLess3 a1 a2 a3 b1 b2 b3`
/// and `Nat.LexLess4`: constructor `i` from each earlier part the same and
/// part `i` smaller, trying each `i` in turn.
pub(super) fn lex_less_long(
    cx: &mut Ctx,
    lib: &Lib,
    lex: DataId,
    params: &[Value],
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let k = params.len() / 2;
    let nat = Rc::new(Value::Data(lib.nat, Vec::new().into()));
    for i in 0..k {
        let found = crate::undo::attempt(cx, |cx| {
            let mut fields = Vec::new();
            for j in 0..i {
                let same = Value::Eq(
                    nat.clone().into(),
                    Rc::new(params[j].clone()).into(),
                    Rc::new(params[k + j].clone()).into(),
                );
                fields.push(prove_goal(cx, lib, &same, extra, span)?);
            }
            let term = Term::app(
                Term::app(Term::Def(lib.less_than), cx.quote_folded(&params[i])?),
                cx.quote_folded(&params[k + i])?,
            );
            let smaller = cx.eval(&term)?;
            fields.push(prove_goal(cx, lib, &smaller, extra, span)?);
            Ok(fields)
        })?;
        if let Some(fields) = found {
            return Ok(Term::ctor(lex, i, fields));
        }
    }
    let new: Vec<String> = params[..k].iter().map(|v| cx.show(v)).collect();
    let old: Vec<String> = params[k..].iter().map(|v| cx.show(v)).collect();
    let ways: Vec<String> = (0..k)
        .map(|i| {
            let mut conditions: Vec<String> = (0..i)
                .map(|j| format!("`{} = {}`", new[j], old[j]))
                .collect();
            conditions.push(format!("`{} < {}`", new[i], old[i]));
            conditions.join(" and ")
        })
        .collect();
    Err(Diagnostic::error(
        "E-ARITHMETIC",
        format!(
            "`arithmetic` can't show that `({})` comes before `({})`",
            new.join(", "),
            old.join(", ")
        ),
    )
    .with_label(span, "this `arithmetic`")
    .with_note(format!(
        "it needs {}, from the facts in scope, and found none of them",
        ways.join(", or ")
    )))
}

/// Whether `goal`, a type, is a proposition (`Some(true)`) or a type of data
/// in `Type` (`Some(false)`), when that's easy to see.
pub(crate) fn is_prop(cx: &Ctx, goal: &Value) -> Result<Option<bool>> {
    use stitchwort_core::Sort;
    Ok(match force(&cx.g(), goal.clone())? {
        Value::Eq(..) => Some(true),
        Value::Data(d, _) => match cx.g().data(d).sort() {
            Sort::Prop => Some(true),
            Sort::Type(0) => Some(false),
            Sort::Type(_) => None,
        },
        _ => None,
    })
}

/// `Not p`, as `h => …` proving `Void` with `h: p` in scope.
pub(super) fn refute_hypothesis(
    cx: &mut Ctx,
    lib: &Lib,
    p: &Value,
    extra: &[Extra],
    span: Span,
) -> Result<Term> {
    let void = Value::Data(lib.void, Vec::new().into());
    assuming(cx, "h", p, extra, |cx, extra| {
        prove_goal(cx, lib, &void, extra, span)
    })
}

/// `goal` by cases on the `Bool` `b` (`Bool.inspect`): `on_true` with
/// `h: b = True` in scope, `on_false` with `h: b = False`.
#[allow(clippy::too_many_arguments)]
pub(super) fn by_cases(
    cx: &mut Ctx,
    lib: &Lib,
    b: &Value,
    goal: &Value,
    extra: &[Extra],
    on_true: impl FnOnce(&mut Ctx, &[Extra]) -> Result<Term>,
    on_false: impl FnOnce(&mut Ctx, &[Extra]) -> Result<Term>,
) -> Result<Term> {
    let (is_true, is_false) = (bool_is(cx, lib, b, true)?, bool_is(cx, lib, b, false)?);
    let when_true = assuming(cx, "case", &is_true, extra, on_true)?;
    let when_false = assuming(cx, "case", &is_false, extra, on_false)?;
    let motive = Term::Lam(
        "b".into(),
        Icit::Explicit,
        Rc::new(cx.quote_folded(goal)?.shift(&cx.g(), 1, 0)?),
        ProofMark::Unknown,
    );
    Ok(apps(
        Term::Def(lib.inspect),
        vec![cx.quote_folded(b)?, motive, when_true, when_false],
    ))
}

/// `Or p q`, by cases on the `Bool` that decides one side: where it's `True`
/// that side holds, and where it's `False` the other side is proved with
/// that as a fact. A side is decided by a `Bool` if it is `b = True` (as
/// `a <= b` computes to) or an equation on `Nat` (`Nat.equal`); if neither
/// is, one side is proved alone, splitting the disjunctions among the facts
/// first if it must; or, once that has failed, by cases on the comparisons it
/// is made of ([`prove_apart`]).
#[allow(clippy::too_many_arguments)]
pub(super) fn prove_or(
    cx: &mut Ctx,
    lib: &Lib,
    goal: &Value,
    p: &Value,
    q: &Value,
    extra: &[Extra],
    span: Span,
    split: &Split,
    splits: &mut usize,
) -> Result<Term> {
    for (side, decided, other) in [(0, p, q), (1, q, p)] {
        let (b, sides) = match force(&cx.g(), decided.clone())? {
            Value::Eq(ty, l, r) if is_data(cx, &ty, lib.bool)? && is_ctor(cx, &r, lib.tru)? => {
                ((*l).clone(), None)
            }
            Value::Eq(ty, x, y) if is_data(cx, &ty, lib.nat)? => {
                let equal = apps(
                    Term::Def(lib.nat_equal),
                    vec![cx.quote_folded(&x)?, cx.quote_folded(&y)?],
                );
                (cx.eval(&equal)?, Some((x, y)))
            }
            _ => continue,
        };
        return by_cases(
            cx,
            lib,
            &b,
            goal,
            extra,
            |cx, _| {
                let proof = match &sides {
                    None => Term::Var(0),
                    Some((x, y)) => apps(
                        Term::Def(lib.equal_sound),
                        vec![cx.quote_folded(x)?, cx.quote_folded(y)?, Term::Var(0)],
                    ),
                };
                Ok(Term::ctor(lib.or, side, vec![proof]))
            },
            |cx, extra| {
                let proof = prove_goal(cx, lib, other, extra, span)?;
                Ok(Term::ctor(lib.or, 1 - side, vec![proof]))
            },
        );
    }
    if lib.either.get() == Either::Apart
        && let Some(proof) = prove_apart(cx, lib, goal, [p, q], extra, span)?
    {
        return Ok(proof);
    }
    if let Some(proof) = crate::undo::attempt(cx, |cx| prove_goal(cx, lib, p, extra, span))? {
        return Ok(Term::ctor(lib.or, 0, vec![proof]));
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let without = alone(cx, lib, p)?;
    if without == Alone::Readable && lib.either.get() == Either::Unmet {
        lib.either.set(Either::Met);
    }
    let around = lib.alone.replace(lib.alone.get().max(without));
    let proved = prove_goal(cx, lib, q, extra, span);
    lib.alone.set(around);
    let failure = match proved {
        Ok(proof) => return Ok(Term::ctor(lib.or, 1, vec![proof])),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(e) => e,
    };
    snapshot.restore(cx);
    let found = read_context(cx, lib, extra)?.disjunctions;
    let case = |cx: &mut Ctx, extra: &[Extra], split: &Split, splits: &mut usize| {
        prove_or(cx, lib, goal, p, q, extra, span, split, splits)
    };
    split_first(
        cx, lib, goal, extra, found, split, splits, failure, span, case,
    )
}

pub(super) fn unsupported_goal(cx: &Ctx, goal: &Value, span: Span) -> Diagnostic {
    Diagnostic::error("E-ARITHMETIC", format!("`arithmetic` can't prove `{}`", cx.show(goal)))
        .with_label(span, "unsupported structure: this goal isn't linear arithmetic on `Nat` or `Int`")
        .with_note(
            "`arithmetic` proves `a <= b`, `a < b` and `a = b` between `Nat`s or `Int`s built from `+`, `-`, numbers, multiplication, division and remainder by a number, `Nat.toInt`, `Int.natAbs`, `Nat.max` and `Nat.min`, `Void`, and `Not`, `Or`, `&&`, `||`, `not` and `… = True`/`False` around comparisons",
        )
}
