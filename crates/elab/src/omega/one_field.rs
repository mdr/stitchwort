//! Types that hold one number, `type Date = { days: Int }`, read as that
//! number (SW-8311).
//!
//! Nothing marks such a type. An equation between two of its values is the
//! one between their numbers, as for a `new` type ([`new_type_base`]). Its
//! order is recognised by what it computes to: `a < b` in a library type's
//! derived order is `T.compare a b = Less`, and `a ≤ b` is `T.compare a b ≠
//! Greater` (a program's record of one field has the field's own order, as a
//! `new` type does, `derive_ord.rs`), and the
//! comparison of two records of one field converts to the comparison of the
//! fields. So `Int.lessOfCompare` and its partners (and `Nat`'s) prove one from
//! the other as they stand.
//!
//! Only the second try of `arithmetic` as written does this
//! ([`Lib::further`]), and only where the definition fails without
//! ([`reading_further`]), so whatever is proved without it keeps its proof.

use super::*;

/// How `arithmetic` as written treats what only its second try reads: types
/// of one number, some facts about ranges ([`Reader::read_range_further`]),
/// and `¬(p ∧ q)` ([`Reader::read_not_both`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Further {
    /// Not read, and none met so far.
    Unmet,
    /// Not read, but a fact or goal of these was met: worth another try.
    Met,
    /// Read.
    Read,
}

/// `Int`'s or `Nat`'s laws from a comparison to the relation, and back.
pub(super) struct Comparisons {
    /// `compare a b = Less` is `a < b`.
    pub(super) less: [DefId; 2],
    /// `compare a b ≠ Greater` is `a ≤ b`.
    pub(super) le: [DefId; 2],
    /// `compare a b = Greater`, what a failed test of `a ≤ b` says, is
    /// `b < a`.
    pub(super) more: [DefId; 2],
}

/// `a < b`, `a ≤ b` or `a > b` in the order of a type of one number.
pub(super) struct FieldOrder {
    /// The two numbers.
    sides: [(Term, Value); 2],
    /// The lemmas from the comparison to the relation, and back.
    lemmas: [DefId; 2],
    /// The relation between the numbers.
    pub(super) numbers: Value,
}

impl FieldOrder {
    /// The relation between the numbers, from `proof` of the one between the
    /// values, `prop`.
    pub(super) fn on_numbers(&self, cx: &Ctx, proof: Term, prop: &Value) -> Result<(Term, Value)> {
        let [x, y] = self.sides.clone();
        lemma(cx, self.lemmas[0], &[x, y, (proof, prop.clone())])
    }

    /// The relation between the values, from `proof` of the one between the
    /// numbers.
    pub(super) fn on_values(&self, cx: &Ctx, proof: Term) -> Result<Term> {
        let [x, y] = self.sides.clone();
        Ok(lemma(cx, self.lemmas[1], &[x, y, (proof, self.numbers.clone())])?.0)
    }

    /// `Not` of the relation between the numbers, from `refuted` of the one
    /// between the values: `e => refuted (Int.compareOfLess x y e)`.
    pub(super) fn refuted_on_numbers(
        &self,
        cx: &Ctx,
        lib: &Lib,
        refuted: &Term,
    ) -> Result<(Term, Value)> {
        let g = cx.g();
        let [(x, _), (y, _)] = &self.sides;
        let back = apps(
            Term::Def(self.lemmas[1]),
            vec![x.shift(&g, 1, 0)?, y.shift(&g, 1, 0)?, Term::Var(0)],
        );
        // A `refuted` made here, a lambda, takes its argument by
        // substitution: the kernel can't type a redex of one.
        let body = match refuted.strip_loc() {
            Term::Lam(_, Icit::Explicit, body, _) => {
                body.shift(&g, 1, 1)?.instantiate(&g, &back)?
            }
            _ => Term::app(refuted.shift(&g, 1, 0)?, back),
        };
        let proof = Term::Lam(
            "e".into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        );
        let not = Term::app(Term::Def(lib.not), cx.quote_folded(&self.numbers)?);
        Ok((proof, cx.eval(&not)?))
    }
}

/// The type of the one field of `d`, a type with these `args`, if it is a
/// `Nat` or an `Int` and `arithmetic` reads such types now; a type outside
/// whose home its field is private isn't read.
pub(super) fn one_field_base(
    cx: &Ctx,
    lib: &Lib,
    d: DataId,
    args: &[Value],
) -> Result<Option<Value>> {
    let g = cx.g();
    let data = g.data(d);
    let [ctor] = data.ctors() else {
        return Ok(None);
    };
    let [(_, field)] = &ctor.fields[..] else {
        return Ok(None);
    };
    if !data.new_type()
        && (!data.eta()
            || data.sort() == stitchwort_core::Sort::Prop
            || cx.e.abstract_outside(d).is_some())
    {
        return Ok(None);
    }
    let params: Vec<Value> = args[..data.params().len()].to_vec();
    let base = stitchwort_core::value::eval(&g, &params, field)?;
    if !is_data(cx, &base, lib.nat)? && !is_data(cx, &base, lib.int)? {
        return Ok(None);
    }
    if !data.new_type() && lib.further.get() != Further::Read {
        lib.further.set(Further::Met);
        return Ok(None);
    }
    Ok(Some(base))
}

/// `value`, forced, as `<`, `>` or `≤` in the order of a type of one number.
/// For `≤`, `value` is `Not refuted`, with `refuted` forced too; otherwise
/// `refuted` is `None`.
pub(super) fn field_order(
    cx: &Ctx,
    lib: &Lib,
    value: &Value,
    refuted: Option<&Value>,
) -> Result<Option<FieldOrder>> {
    let g = cx.g();
    let Value::Eq(ty, compared, outcome) = refuted.unwrap_or(value) else {
        return Ok(None);
    };
    if !is_data(cx, ty, lib.ordering)? {
        return Ok(None);
    }
    let greater = is_ctor(cx, outcome, lib.greater)?;
    if !greater && (refuted.is_some() || !is_ctor(cx, outcome, lib.less)?) {
        return Ok(None);
    }
    let compared = (**compared).clone();
    let (Value::Call(f, spine, _) | Value::Neutral(Head::Def(f), spine)) = &compared else {
        return Ok(None);
    };
    // The values compared are the call's last two arguments.
    let mut ty = g.def(*f).ty_value().clone();
    let mut args = Vec::new();
    for elim in spine.iter() {
        let (Elim::App(arg, _), Value::Pi(_, _, dom, cod, _)) = (elim, force(&g, ty)?) else {
            return Ok(None);
        };
        ty = cod.apply(&g, arg.clone())?;
        args.push((arg.clone(), (*dom).clone()));
    }
    let [.., (a, of_a), (b, _)] = &args[..] else {
        return Ok(None);
    };
    let Value::Data(d, params) = force(&g, of_a.clone())? else {
        return Ok(None);
    };
    // A test of the order (`(a < b) = True`) is stuck on the comparison of
    // the fields themselves.
    let (base, sides) = if d == lib.nat || d == lib.int {
        if lib.further.get() != Further::Read {
            lib.further.set(Further::Met);
            return Ok(None);
        }
        (of_a.clone(), [a.clone(), b.clone()])
    } else if let Some(base) = one_field_base(cx, lib, d, &params)? {
        let sides = [new_type_value(cx, d, a)?, new_type_value(cx, d, b)?];
        (base, sides)
    } else {
        return Ok(None);
    };
    let sides = [both(cx, &sides[0])?, both(cx, &sides[1])?];
    let comparisons = match is_data(cx, &base, lib.int)? {
        true => &lib.int_comparisons,
        false => &lib.nat_comparisons,
    };
    let lemmas = match (refuted, greater) {
        (Some(_), _) => comparisons.le,
        (None, true) => comparisons.more,
        (None, false) => comparisons.less,
    };
    // The lemma's premise is the comparison of the numbers: an order of the
    // type's own that isn't its number's (latest first) doesn't convert to it.
    let (_, ty) = lemma(cx, lemmas[0], &sides)?;
    let Value::Pi(_, _, premise, numbers, _) = force(&g, ty)? else {
        return Ok(None);
    };
    if !conv(&g, cx.level(), &premise, value)? {
        return Ok(None);
    }
    let numbers = numbers.apply(&g, Value::Refl)?;
    Ok(Some(FieldOrder {
        sides,
        lemmas,
        numbers,
    }))
}

/// `l`, forced, as the test of the comparison an order of a type of one
/// number asks: `(due < today).holds` is `(Ordering.decEq (T.compare due
/// today) Less).holds`, and `≤`'s test is the opposite of `Greater`'s. The
/// proposition tested, and its decision.
pub(super) fn field_order_test(cx: &Ctx, lib: &Lib, l: &Value) -> Result<Option<(Value, Value)>> {
    let Value::Neutral(Head::Def(id), spine) = l else {
        return Ok(None);
    };
    let [Elim::App(x, _), Elim::App(y, _), Elim::Proj(_, 0)] = &spine[..] else {
        return Ok(None);
    };
    if *id != lib.ordering_dec_eq {
        return Ok(None);
    }
    let asked = values_equal(&Value::Data(lib.ordering, Vec::new().into()), x, y);
    if field_order(cx, lib, &asked, None)?.is_none() {
        return Ok(None);
    }
    let decision = Value::Neutral(Head::Def(*id), spine[..2].to_vec().into());
    Ok(Some((asked, decision)))
}

/// `prove`, and if it fails having met something [`Further`] is about, once
/// more with that read, in the second check of a body or a statement
/// ([`crate::further`]): the first only notes `at`. The second failure is the
/// one reported, so its model is of numbers the facts about the values allow.
///
/// Where it met a long range ([`Lib::long_range_unread`]) there is a try at
/// once too, in no more steps than the first took, or [`RECORDS_TRY`]'s. What
/// `prove` proves without keeps its proof, as that is made first; and where
/// this one fails its steps are apart, so that a `cases` around it has as many
/// left as without it.
pub(super) fn reading_further(
    cx: &mut Ctx,
    lib: &Lib,
    at: Span,
    prove: impl Fn(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    let mut snapshot = crate::undo::Snapshot::take(cx);
    let began = cx.g().machine.budget.total_work();
    let first = match prove(cx) {
        Err(e) if !crate::undo::fatal(&e) && lib.further.get() == Further::Met => e,
        settled => return settled,
    };
    if lib.long_range_unread.get() {
        let g = cx.g();
        let budget = &g.machine.budget;
        let work = (budget.total_work() - began).max(RECORDS_TRY.work);
        let before = crate::known_arms::taken(cx.e);
        lib.further.set(Further::Read);
        snapshot.restore(cx);
        snapshot = crate::undo::Snapshot::take(cx);
        let (tried, steps) =
            budget.apart(|| within_try(cx, Limits { work, ..HINT_TRY }, |cx| prove(cx)));
        match tried {
            Some(Ok(proof)) => {
                budget.take_in(steps)?;
                return Ok(proof);
            }
            Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
            _ => crate::known_arms::leave_out_since(cx.e, before),
        }
        lib.further.set(Further::Met);
    }
    // What `allowed_alone` has to offer is only for a check that nothing else
    // was noted for, so a type that is met and doesn't help mustn't be noted:
    // the order of two dates in scope hid what `Int.toNat` is (SW-9428).
    if cx.e.decl.further.nothing_noted() {
        let before = crate::known_arms::taken(cx.e);
        lib.further.set(Further::Read);
        snapshot.restore(cx);
        snapshot = crate::undo::Snapshot::take(cx);
        let budget = &cx.g().machine.budget;
        let (tried, took) = budget.apart(|| within_try(cx, HINT_TRY, |cx| prove(cx)));
        lib.further.set(Further::Met);
        crate::known_arms::leave_out_since(cx.e, before);
        match tried {
            Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
            Some(Err(e)) => {
                cx.e.decl.further.tried_first(took);
                return Err(e);
            }
            // The second check's to take, or to give more steps.
            Some(Ok(_)) | None => {}
        }
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(work) = (cx.e.decl.further).allowed(at, total, HINT_TRY.work) else {
        return Err(first);
    };
    let before = cx.g().machine.budget.total_work();
    lib.further.set(Further::Read);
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
