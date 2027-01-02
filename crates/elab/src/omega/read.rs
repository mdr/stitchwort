//! Reading hypotheses as facts (the `Reader`), the syntax trees over atoms (`NTerm`, `ITerm`), and the quoter's own types.

use super::*;
use crate::unread::{Against, Named, read_fact};

/// A fact the search may use: `a <= b`, `a = b` or `Not (a <= b)`, with a
/// proof of exactly `prop`; or what an operation atom is (`Op`, from
/// quoting, proved by `byComputing`). On `Int`, `Le` and `NotLe` are `Int.leq a b =
/// True`/`False` and `Lt` and `NotLt` the same for `Int.less`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    Le,
    Eq,
    NotLe,
    Lt,
    NotLt,
    /// `Not (a = b)`: no rows, two cases (`a < b`, `b < a`).
    Ne,
    Op(OpKind),
}

/// An operation atom `t`: `a - b`, `Nat.max a b` or `Nat.min a b`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum OpKind {
    Sub,
    Max,
    Min,
}

#[derive(Clone)]
pub(super) struct Fact {
    pub(super) kind: Kind,
    /// Whether its sides are `Int`s.
    pub(super) int: bool,
    pub(super) a: Value,
    pub(super) b: Value,
    pub(super) proof: Term,
    pub(super) prop: Value,
    /// The hypothesis it comes from, for messages.
    pub(super) origin: String,
}

/// The hypothesis [`Reader::read`] is reading: its proof, what that proves,
/// the name messages give it, and how many readings it is inside.
#[derive(Clone, Copy)]
struct Reading<'a> {
    proof: &'a Term,
    prop: &'a Value,
    origin: &'a str,
    depth: usize,
}

impl Reading<'_> {
    fn fact(self, kind: Kind, int: bool, a: &Value, b: &Value) -> Fact {
        Fact {
            kind,
            int,
            a: a.clone(),
            b: b.clone(),
            proof: self.proof.clone(),
            prop: self.prop.clone(),
            origin: self.origin.to_string(),
        }
    }
}

/// A disjunction among the facts, which `arithmetic` may split on: `Or p q`, or
/// `(p || q) = True` (`bools`), whose sides are `p = True` and `q = True`.
#[derive(Clone)]
pub(super) struct Disjunction {
    pub(super) proof: Term,
    pub(super) left: Value,
    pub(super) right: Value,
    pub(super) bools: Option<(Value, Value)>,
    /// The hypothesis it comes from, for messages.
    pub(super) origin: String,
}

/// `b = True`, or `b = False`.
pub(super) fn bool_is(cx: &Ctx, lib: &Lib, b: &Value, truth: bool) -> Result<Value> {
    let which = if truth { lib.tru } else { lib.fls };
    let value = cx.eval(&Term::ctor(which.0, which.1, Vec::new()))?;
    let bool_ty = Rc::new(Value::Data(lib.bool, Vec::new().into()));
    Ok(Value::Eq(
        bool_ty.into(),
        Rc::new(b.clone()).into(),
        Rc::new(value).into(),
    ))
}

/// `Ord.lessThan [a] d x y` or `Ord.lessEq [a] d x y`, where `d` is a global
/// instance, as the relation the instance's field holds applied to `x` and
/// `y` (`Nat.LessEq x y`). The kernel sees the two as convertible, so a proof
/// of one is a proof of the other as it stands. A law about any `Ord` states
/// its result in this form (`Ord.lessOrLe a b`).
///
/// At a type other than `Nat` and `Int` only a second try unfolds it
/// ([`Further`]), and only to a comparison of numbers.
pub(super) fn native_relation(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<Value>> {
    let Value::Neutral(Head::Def(p), _) = value else {
        return Ok(None);
    };
    let Some(ord) = crate::interfaces::ord(cx.e) else {
        return Ok(None);
    };
    let Some(info) = cx.e.tables.interfaces.get(&ord) else {
        return Ok(None);
    };
    let Some(&(field, _)) = info
        .relations
        .iter()
        .find(|(r, _)| info.projections[*r] == *p)
    else {
        return Ok(None);
    };
    let args = call_args(value, *p);
    let Some([ty, dict, x, y]) = args.as_deref() else {
        return Ok(None);
    };
    let numbers = is_data(cx, ty, lib.nat)? || is_data(cx, ty, lib.int)?;
    let g = cx.g();
    let dict = force(&g, dict.clone())?;
    let dict = unfold_folded(&g, &dict)?.unwrap_or(dict);
    let Value::Ctor(_, 0, fields) = dict else {
        return Ok(None);
    };
    let relation = apply(&g, fields[field].clone(), x.clone())?;
    let relation = force(&g, apply(&g, relation, y.clone())?)?;
    if numbers {
        return Ok(Some(relation));
    }
    if !all_read(cx, lib, &relation)? {
        return Ok(None);
    }
    if lib.further.get() != Further::Read {
        lib.further.set(Further::Met);
        return Ok(None);
    }
    Ok(Some(relation))
}

/// The data type of `ty` and its field's type, when `ty` is a `new` type
/// whose field is a `Nat` or an `Int` (docs/proposals/microtypes-2.md,
/// stage 2), or another type with only such a field, where those are read
/// ([`one_field_base`]): `arithmetic` reads an equation between two of them
/// as one between their fields. A `new` type's order needs nothing here: the
/// derived instance is `Ord.byKey T.value T.ext`, which [`native_relation`]
/// sees through. For the others' it is [`field_order`].
pub(super) fn new_type_base(cx: &Ctx, lib: &Lib, ty: &Value) -> Result<Option<(DataId, Value)>> {
    let g = cx.g();
    let Value::Data(d, args) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    Ok(one_field_base(cx, lib, d, &args)?.map(|base| (d, base)))
}

/// `x.value` for `x` of the type `d` of one field.
pub(super) fn new_type_value(cx: &Ctx, d: DataId, x: &Value) -> Result<Value> {
    cx.eval(&Term::Proj(d, 0, Rc::new(cx.quote_folded(x)?)))
}

/// `Eq.cong f p: f x = f y` for `f: a → b` and `p: x = y`, with its type.
#[allow(clippy::too_many_arguments)]
pub(super) fn cong(
    cx: &Ctx,
    lib: &Lib,
    a: &Value,
    b: &Value,
    f: Term,
    x: &Value,
    y: &Value,
    p: (Term, Value),
) -> Result<(Term, Value)> {
    let f_value = cx.eval(&f)?;
    let args = [
        both(cx, a)?,
        both(cx, b)?,
        (f, f_value),
        both(cx, x)?,
        both(cx, y)?,
        p,
    ];
    lemma(cx, lib.cong, &args)
}

/// `n => T n`, the constructor of the `new` type `d` as a function.
pub(super) fn new_type_ctor(d: DataId) -> Term {
    Term::Lam(
        "n".into(),
        Icit::Explicit,
        Rc::new(Term::ctor(d, 0, vec![Term::Var(0)])),
        ProofMark::Unknown,
    )
}

/// `x => x.value` for the `new` type `d`.
pub(super) fn new_type_field(d: DataId) -> Term {
    Term::Lam(
        "x".into(),
        Icit::Explicit,
        Rc::new(Term::Proj(d, 0, Rc::new(Term::Var(0)))),
        ProofMark::Unknown,
    )
}

/// `l = r` at `base`.
pub(super) fn values_equal(base: &Value, l: &Value, r: &Value) -> Value {
    Value::Eq(
        Rc::new(base.clone()).into(),
        Rc::new(l.clone()).into(),
        Rc::new(r.clone()).into(),
    )
}

/// Reads hypotheses into facts.
pub(super) struct Reader<'l> {
    pub(super) lib: &'l Lib,
    pub(super) facts: Vec<Fact>,
    pub(super) disjunctions: Vec<Disjunction>,
    /// Hypotheses about `Nat` that aren't in the fragment, for messages.
    pub(super) skipped: Vec<String>,
    /// `let`s that are functions ending in a fact, so `arithmetic` can't use them,
    /// for messages.
    pub(super) waiting: Vec<String>,
    /// Which of `facts` `arithmetic` was given, by name or by another tactic.
    pub(super) given: std::ops::Range<usize>,
}

impl Reader<'_> {
    /// [`Reader::read`] of a fact in scope, which says nothing if it is too
    /// large to compute ([`crate::unread`]).
    pub(super) fn read_unless_too_large(
        &mut self,
        cx: &Ctx,
        proof: Term,
        prop: &Value,
        origin: &str,
    ) -> Result<()> {
        let (facts, disjunctions) = (self.facts.len(), self.disjunctions.len());
        let fact = (prop, Named::Text(origin));
        let read = read_fact(cx, fact, Against::Nothing, |cx| {
            self.read(cx, proof.clone(), prop, origin, 0)
        })?;
        if read.is_none() {
            self.facts.truncate(facts);
            self.disjunctions.truncate(disjunctions);
        }
        Ok(())
    }

    /// Reads the proof fields of `value: ty` when `ty` is a record that
    /// holds data: `weight.ok` for a `weight: Weight` in scope, with no
    /// `let ok := weight.ok` to name it. A field that is itself such a
    /// record is read too, to [`RECORD_DEPTH`]; `left` counts down the
    /// fields read, and reading stops at 0. An abstract type's fields are
    /// its home's alone, their propositions included, so outside it they
    /// aren't read, there or in a record holding one.
    ///
    /// The proof of a field is the projection `value.i`, which the kernel
    /// types only for a record with eta (one constructor, no indices, in
    /// `Type`), so those are the records read. A field's type may mention
    /// the earlier fields, which are the projections of `value`.
    pub(super) fn read_record(
        &mut self,
        cx: &Ctx,
        value: Term,
        ty: &Value,
        origin: &str,
        nesting: usize,
        left: &mut FieldsLeft,
    ) -> Result<()> {
        // Depth: `nesting` goes up by one a level and stops at
        // `RECORD_DEPTH`, whatever the records hold.
        let g = cx.g();
        let Value::Data(d, args) = force(&g, ty.clone())? else {
            return Ok(());
        };
        if left.cut || cx.e.abstract_outside(d).is_some() {
            return Ok(());
        }
        let data = g.data(d);
        let [ctor] = data.ctors() else {
            return Ok(());
        };
        if !data.eta()
            || data.sort() == stitchwort_core::Sort::Prop
            || !ctor.field_sorts.contains(&stitchwort_core::Sort::Prop)
                && nesting + 1 >= RECORD_DEPTH
        {
            return Ok(());
        }
        let value = Rc::new(value);
        let mut env: Vec<Value> = args[..data.params().len()].to_vec();
        for (i, (name, field_ty)) in ctor.fields.iter().enumerate() {
            let field = Term::Proj(d, i, value.clone());
            let ty = stitchwort_core::value::eval(&g, &env, field_ty)?;
            if ctor.field_sorts[i] == stitchwort_core::Sort::Prop {
                if left.fields == 0 {
                    left.cut = true;
                    return Ok(());
                }
                left.fields -= 1;
                self.read(cx, field.clone(), &ty, &format!("{origin}.{name}"), 0)?;
            } else if nesting + 1 < RECORD_DEPTH {
                self.read_record(
                    cx,
                    field.clone(),
                    &ty,
                    &format!("{origin}.{name}"),
                    nesting + 1,
                    left,
                )?;
            }
            env.push(cx.eval(&field)?);
        }
        Ok(())
    }

    pub(super) fn read(
        &mut self,
        cx: &Ctx,
        proof: Term,
        prop: &Value,
        origin: &str,
        depth: usize,
    ) -> Result<()> {
        if depth > 16 {
            return Ok(());
        }
        let lib = self.lib;
        // A membership in a range is its two bounds.
        if let Some(ranges) = &lib.ranges
            && let Some((kind, mut args)) = ranges.parts(cx, prop)?
        {
            let which = ranges.bounds(kind);
            args.push((proof.clone(), prop.clone()));
            let (bounds, ty) = lemma(cx, which, &args)?;
            return self.read(cx, bounds, &ty, origin, depth + 1);
        }
        let from = Reading {
            proof: &proof,
            prop,
            origin,
            depth,
        };
        if self.read_range_further(cx, from, prop, false)? {
            return Ok(());
        }
        let value = force(&cx.g(), prop.clone())?;
        // `x <= y` through `Ord`'s instance for `Nat` or `Int` is that
        // instance's relation, `Nat.LessEq x y`: the same proof has that type.
        if let Some(native) = native_relation(cx, lib, &value)? {
            return self.read(cx, proof, &native, origin, depth + 1);
        }
        // `a = b` between values of a `new` type over a number gives
        // `a.value = b.value` (`Eq.cong T.value`).
        if let Value::Eq(ty, a, b) = &value
            && let Some((d, base)) = new_type_base(cx, lib, ty)?
        {
            let hyp = (proof, prop.clone());
            let (values, ty) = cong(cx, lib, ty, &base, new_type_field(d), a, b, hyp)?;
            return self.read(cx, values, &ty, origin, depth + 1);
        }
        // `a < b` in the order of a type of one number.
        if let Some(order) = field_order(cx, lib, &value, None)? {
            let (numbers, ty) = order.on_numbers(cx, proof, prop)?;
            return self.read(cx, numbers, &ty, origin, depth + 1);
        }
        let from = Reading {
            proof: &proof,
            prop,
            origin,
            depth,
        };
        match &value {
            Value::Eq(ty, a, b) if is_data(cx, ty, lib.nat)? => {
                self.facts.push(from.fact(Kind::Eq, false, a, b));
            }
            Value::Eq(ty, a, b) if is_data(cx, ty, lib.int)? => {
                self.facts.push(from.fact(Kind::Eq, true, a, b));
            }
            Value::Eq(ty, l, r) if is_data(cx, ty, lib.bool)? => {
                self.read_bool(cx, l, r, from)?;
            }
            _ => {
                if !self.read_logic(cx, &value, from)? {
                    self.read_negated(cx, &value, from)?;
                }
            }
        }
        Ok(())
    }

    /// `¬(p ∧ q)`, for `p` and `q` made of comparisons, as `¬p ∨ ¬q`, by a
    /// decision of one of them: only in a second try ([`Further`]). The
    /// `else` of `if h: p && q` holds one.
    #[inline(never)]
    fn read_not_both(&mut self, cx: &Ctx, p: &Value, q: &Value, from: Reading) -> Result<()> {
        let lib = self.lib;
        if !all_read(cx, lib, p)? || !all_read(cx, lib, q)? {
            return Ok(());
        }
        if lib.further.get() != Further::Read {
            lib.further.set(Further::Met);
            return Ok(());
        }
        // The side decided: `¬` of it where it fails, and of the other, given
        // it, where it holds.
        let (side, decided) = match decision(cx, lib, p)? {
            Some(decided) => (0, decided),
            None => match decision(cx, lib, q)? {
                Some(decided) => (1, decided),
                None => return Ok(()),
            },
        };
        let g = cx.g();
        // Under `yes => no => …`, the two sides' proofs in order.
        let (yes, no) = (Term::Var(1), Term::Var(0));
        let pair = match side {
            0 => vec![yes, no],
            _ => vec![no, yes],
        };
        let pair = Term::ctor(lib.and, 0, pair);
        // A `proof` made here takes its argument by substitution, as for
        // `¬(p ∨ q)`.
        let refuted = match from.proof.strip_loc() {
            Term::Lam(_, Icit::Explicit, body, _) => {
                body.shift(&g, 2, 1)?.instantiate(&g, &pair)?
            }
            _ => Term::app(from.proof.shift(&g, 2, 0)?, pair),
        };
        let lam = |name: &str, body: Term| {
            Term::Lam(
                name.into(),
                Icit::Explicit,
                Rc::new(body),
                ProofMark::Unknown,
            )
        };
        let holds = lam(
            "yes",
            Term::ctor(lib.or, 1 - side, vec![lam("no", refuted)]),
        );
        let fails = lam("not", Term::ctor(lib.or, side, vec![Term::Var(0)]));
        let not = cx.eval(&Term::Def(lib.not))?;
        let not = |p: &Value| stitchwort_core::value::apply(&g, not.clone(), p.clone());
        let either = Value::Data(lib.or, vec![not(p)?, not(q)?].into());
        let proof = [cx.quote_folded([p, q][side])?, cx.quote_folded(&either)?]
            .into_iter()
            .fold(Term::Def(lib.elim_proof), |f, arg| {
                Term::app_icit(f, arg, Icit::Implicit)
            });
        let proof = apps(proof, vec![decided, holds, fails]);
        self.read(cx, proof, &either, from.origin, from.depth + 1)
    }

    /// What only a second try reads of a membership `member` in a range
    /// ([`Further`]), beside what its list says as computed:
    /// - `x ∉ a ..< b` (`refuted`: the fact is `Not member`) as `x < a ∨ b ≤
    ///   x`: as computed it is nothing where an end is a variable, and one
    ///   `≠` for each of the first few numbers otherwise;
    /// - `x ∈ digits`, with `digits` a name for `0 ..< 10`, as the bounds;
    /// - one computed, of a long range, as the bounds, and as nothing else:
    ///   then the answer is `true`.
    #[inline(never)]
    fn read_range_further(
        &mut self,
        cx: &Ctx,
        from: Reading,
        member: &Value,
        refuted: bool,
    ) -> Result<bool> {
        let lib = self.lib;
        let Reading {
            proof,
            prop,
            origin,
            depth,
        } = from;
        let Some(ranges) = &lib.ranges else {
            return Ok(false);
        };
        let found = match refuted {
            true => ranges.parts(cx, member)?,
            false => None,
        };
        let mut found = match found {
            None => ranges.named_parts(cx, member)?,
            found => found,
        };
        let computed = found.is_none() && !refuted;
        if computed {
            // The rest of it, once its first numbers are split off, is met
            // again in each case.
            if lib.further.get() != Further::Read && lib.long_range_unread.get() {
                return Ok(false);
            }
            found = ranges.computed_parts(cx, lib, member, false)?;
        }
        let Some((kind, mut args)) = found else {
            return Ok(false);
        };
        if refuted && matches!(kind, RangeKind::Step) {
            return Ok(false);
        }
        if lib.further.get() != Further::Read {
            lib.further.set(Further::Met);
            lib.range_unread.set(true);
            lib.long_range_unread
                .set(lib.long_range_unread.get() || computed);
            return Ok(false);
        }
        let which = if refuted {
            ranges.outside(kind)
        } else {
            ranges.bounds(kind)
        };
        args.push((proof.clone(), prop.clone()));
        let (proof, ty) = lemma(cx, which, &args)?;
        self.read(cx, proof, &ty, origin, depth + 1)?;
        Ok(computed)
    }

    /// [`Reader::read`] of `l = r` between `Bool`s. Out of line, as its other
    /// parts are: they call `read` again, at the deepest point of a proof by
    /// nested `cases`, and in one function every level of that stood on the
    /// locals of all of them, over 5 KiB (SW-8492).
    #[inline(never)]
    fn read_bool(&mut self, cx: &Ctx, l: &Value, r: &Value, from: Reading) -> Result<()> {
        let lib = self.lib;
        let Reading {
            proof,
            prop,
            origin,
            depth,
        } = from;
        let truth = if is_ctor(cx, r, lib.tru)? {
            true
        } else if is_ctor(cx, r, lib.fls)? {
            false
        } else {
            return Ok(());
        };
        let l_forced = force(&cx.g(), l.clone())?;
        if let Some([x, y]) = call_args(&l_forced, lib.nat_equal).as_deref() {
            let which = if truth {
                lib.equal_sound
            } else {
                lib.equal_false
            };
            let args = [both(cx, x)?, both(cx, y)?, (proof.clone(), prop.clone())];
            let (p, ty) = lemma(cx, which, &args)?;
            return self.read(cx, p, &ty, origin, depth + 1);
        }
        match (truth, bool_form(cx, lib, l)?) {
            (true, Some(BoolForm::Leq(x, y))) => {
                self.facts.push(from.fact(Kind::Le, false, &x, &y));
            }
            (truth, Some(BoolForm::IntLeq(x, y))) => {
                let kind = if truth { Kind::Le } else { Kind::NotLe };
                self.facts.push(from.fact(kind, true, &x, &y));
            }
            (truth, Some(BoolForm::IntLess(x, y))) => {
                let kind = if truth { Kind::Lt } else { Kind::NotLt };
                self.facts.push(from.fact(kind, true, &x, &y));
            }
            (false, Some(BoolForm::Leq(x, y))) => {
                let args = [both(cx, &x)?, both(cx, &y)?, (proof.clone(), prop.clone())];
                let (p, ty) = lemma(cx, lib.leq_false, &args)?;
                self.read(cx, p, &ty, origin, depth + 1)?;
            }
            (true, Some(BoolForm::And(p, q))) => {
                let args = [both(cx, &p)?, both(cx, &q)?, (proof.clone(), prop.clone())];
                let (left, ty) = lemma(cx, lib.and_left, &args)?;
                self.read(cx, left, &ty, origin, depth + 1)?;
                let (right, ty) = lemma(cx, lib.and_right, &args)?;
                self.read(cx, right, &ty, origin, depth + 1)?;
            }
            // The test, then the branch given the proof (or
            // refutation) the test gives it.
            (true, Some(BoolForm::IfAnd(then, p, d, branch))) => {
                let [test, of_branch, _] = lib.if_and_lemmas(then);
                let args = [
                    both(cx, &p)?,
                    both(cx, &d)?,
                    both(cx, &branch)?,
                    (proof.clone(), cx.eval(proof)?),
                ];
                let (t, ty) = lemma(cx, test, &args)?;
                self.read(cx, t, &ty, origin, depth + 1)?;
                let (b, ty) = lemma(cx, of_branch, &args)?;
                self.read(cx, b, &ty, origin, depth + 1)?;
            }
            // The test is `False`, then the branch is, given the
            // refutation the test gives it.
            (false, Some(BoolForm::IfOr(p, d, branch))) => {
                let [test, of_branch] = lib.if_or_false;
                let args = [
                    both(cx, &p)?,
                    both(cx, &d)?,
                    both(cx, &branch)?,
                    (proof.clone(), cx.eval(proof)?),
                ];
                let (t, ty) = lemma(cx, test, &args)?;
                self.read(cx, t, &ty, origin, depth + 1)?;
                let (b, ty) = lemma(cx, of_branch, &args)?;
                self.read(cx, b, &ty, origin, depth + 1)?;
            }
            (true, Some(BoolForm::ToBool(p, d))) => {
                let sound = decision_field(cx, lib, 1, &d, proof.clone())?;
                self.read(cx, sound, &p, origin, depth + 1)?;
            }
            (false, Some(BoolForm::ToBool(p, d))) => {
                let args = [both(cx, &p)?, both(cx, &d)?, (proof.clone(), prop.clone())];
                let (not_p, ty) = lemma(cx, lib.refute, &args)?;
                // `a != b` is the decision of `¬(a = b)`, so its
                // `False` is `¬¬(a = b)`: the decision of `a = b`
                // inside it is decided, and the double negation goes.
                let d_forced = force(&cx.g(), d.clone())?;
                if let Some([q, d0]) = call_args(&d_forced, lib.decidable_not).as_deref() {
                    let args = [both(cx, q)?, both(cx, d0)?, (not_p.clone(), ty.clone())];
                    let (q_holds, q_ty) = lemma(cx, lib.not_not_of, &args)?;
                    return self.read(cx, q_holds, &q_ty, origin, depth + 1);
                }
                self.read(cx, not_p, &ty, origin, depth + 1)?;
            }
            (true, Some(BoolForm::Or(p, q))) => {
                self.disjunctions.push(Disjunction {
                    proof: proof.clone(),
                    left: bool_is(cx, lib, &p, true)?,
                    right: bool_is(cx, lib, &q, true)?,
                    bools: Some((p, q)),
                    origin: origin.to_string(),
                });
            }
            (false, Some(BoolForm::Or(p, q))) => {
                let args = [both(cx, &p)?, both(cx, &q)?, (proof.clone(), prop.clone())];
                let (left, ty) = lemma(cx, lib.or_false_left, &args)?;
                self.read(cx, left, &ty, origin, depth + 1)?;
                let (right, ty) = lemma(cx, lib.or_false_right, &args)?;
                self.read(cx, right, &ty, origin, depth + 1)?;
            }
            // One side is `False`: a disjunction.
            (false, Some(BoolForm::And(p, q))) => {
                let args = [both(cx, &p)?, both(cx, &q)?, (proof.clone(), prop.clone())];
                let (either, ty) = lemma(cx, lib.and_false_elim, &args)?;
                self.read(cx, either, &ty, origin, depth + 1)?;
            }
            (truth, Some(BoolForm::Not(p))) => {
                let which = if truth { lib.not_true } else { lib.not_false };
                let args = [both(cx, &p)?, (proof.clone(), prop.clone())];
                let (other, ty) = lemma(cx, which, &args)?;
                self.read(cx, other, &ty, origin, depth + 1)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// [`Reader::read`] of a logical form, a record of proofs or `Void`:
    /// false if `value` is none of them. Out of line as
    /// [`Reader::read_bool`] is.
    #[inline(never)]
    fn read_logic(&mut self, cx: &Ctx, value: &Value, from: Reading) -> Result<bool> {
        let lib = self.lib;
        let Reading {
            proof,
            prop,
            origin,
            depth,
        } = from;
        match value {
            Value::Data(d, params) if *d == lib.and && params.len() == 2 => {
                let args = [
                    both(cx, &params[0])?,
                    both(cx, &params[1])?,
                    (proof.clone(), prop.clone()),
                ];
                let (left, ty) = lemma(cx, lib.and_fst, &args)?;
                self.read(cx, left, &ty, origin, depth + 1)?;
                let (right, ty) = lemma(cx, lib.and_snd, &args)?;
                self.read(cx, right, &ty, origin, depth + 1)?;
            }
            Value::Data(d, _) if crate::facts::is_record_of_proofs(cx, *d) => {
                for (_, part, ty) in
                    crate::facts::record_field_proofs(cx, proof, value)?.unwrap_or_default()
                {
                    self.read(cx, part, &ty, origin, depth + 1)?;
                }
            }
            // `Void`, such as the end of a membership in a literal list
            // (`Any p [] = Void`): read as `0 = 1`, which no model satisfies,
            // so a case or hypothesis that is `Void` closes like any other
            // contradiction.
            Value::Data(d, params) if *d == lib.void && params.is_empty() => {
                let zero = Value::Nat(Rc::new(BigUint::from(0u32)));
                let one = Value::Nat(Rc::new(BigUint::from(1u32)));
                let nat = Value::Data(lib.nat, Vec::new().into());
                let impossible = values_equal(&nat, &zero, &one);
                let args = [both(cx, &impossible)?, (proof.clone(), prop.clone())];
                let (proof, _) = lemma(cx, lib.exfalso, &args)?;
                self.facts.push(Fact {
                    kind: Kind::Eq,
                    int: false,
                    a: zero,
                    b: one,
                    proof,
                    prop: impossible,
                    origin: origin.to_string(),
                });
            }
            Value::Data(d, params) if *d == lib.or && params.len() == 2 => {
                self.disjunctions.push(Disjunction {
                    proof: proof.clone(),
                    left: params[0].clone(),
                    right: params[1].clone(),
                    bools: None,
                    origin: origin.to_string(),
                });
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// [`Reader::read`] of a negation, `Not p`; any other proposition says
    /// nothing. Out of line as [`Reader::read_bool`] is.
    #[inline(never)]
    fn read_negated(&mut self, cx: &Ctx, value: &Value, from: Reading) -> Result<()> {
        let lib = self.lib;
        let Reading {
            proof,
            prop,
            origin,
            depth,
        } = from;
        let Some(p) = negated(cx, lib, value)? else {
            return Ok(());
        };
        self.read_range_further(cx, from, &p, true)?;
        let p = force(&cx.g(), p)?;
        // `a ≤ b` in the order of a type of one number, and `¬(a < b)`.
        if let Some(order) = field_order(cx, lib, value, Some(&p))? {
            let (numbers, ty) = order.on_numbers(cx, proof.clone(), prop)?;
            return self.read(cx, numbers, &ty, origin, depth + 1);
        }
        if let Some(order) = field_order(cx, lib, &p, None)? {
            let (refuted, ty) = order.refuted_on_numbers(cx, lib, proof)?;
            return self.read(cx, refuted, &ty, origin, depth + 1);
        }
        // `¬¬q` for an equation `q` of numbers or of `Bool`s (which
        // `a ≤ b` and `a < b` are): `q`, since it is decided. So the
        // `else` of `if h: n != 0` gives `n = 0`.
        if let Some(q) = negated(cx, lib, &p)? {
            let q = force(&cx.g(), q)?;
            // `¬(a ≤ b)` in the order of a type of one number.
            if let Some(order) = field_order(cx, lib, &p, Some(&q))? {
                let (refuted, ty) = order.refuted_on_numbers(cx, lib, proof)?;
                return self.read(cx, refuted, &ty, origin, depth + 1);
            }
            let q = native_relation(cx, lib, &q)?.unwrap_or(q);
            let Value::Eq(ty, a, b) = &q else {
                return Ok(());
            };
            let [nat, int, bool] = lib.dec_eq;
            let decide = if is_data(cx, ty, lib.nat)? {
                nat
            } else if is_data(cx, ty, lib.int)? {
                int
            } else if is_data(cx, ty, lib.bool)? {
                bool
            } else {
                return Ok(());
            };
            let (decision, _) = lemma(cx, decide, &[both(cx, a)?, both(cx, b)?])?;
            let decided = cx.eval(&decision)?;
            let args = [
                both(cx, &q)?,
                (decision, decided),
                (proof.clone(), prop.clone()),
            ];
            let (holds, ty) = lemma(cx, lib.not_not_of, &args)?;
            return self.read(cx, holds, &ty, origin, depth + 1);
        }
        match &p {
            Value::Eq(ty, l, r) if is_data(cx, ty, lib.bool)? && is_ctor(cx, r, lib.tru)? => {
                match bool_form(cx, lib, l)? {
                    Some(BoolForm::Leq(x, y)) => {
                        self.facts.push(from.fact(Kind::NotLe, false, &x, &y));
                    }
                    // `Not (Decidable.holds d = True)`, and the
                    // same on `Int`: `= False` first.
                    Some(
                        BoolForm::ToBool(..)
                        | BoolForm::IntLeq(..)
                        | BoolForm::IntLess(..)
                        | BoolForm::And(..)
                        | BoolForm::Or(..)
                        | BoolForm::IfOr(..)
                        | BoolForm::Not(..),
                    ) => {
                        let args = [both(cx, l)?, (proof.clone(), prop.clone())];
                        let (f, ty) = lemma(cx, lib.false_of_not_true, &args)?;
                        self.read(cx, f, &ty, origin, depth + 1)?;
                    }
                    _ => {}
                }
            }
            // `Not (p ∨ q)`, as the `else` branch of `if h: p || q`
            // holds it: `Not p` and `Not q`, each `held => h (Inl
            // held)`.
            Value::Data(d, sides) if *d == lib.or && sides.len() == 2 => {
                let g = cx.g();
                let not = cx.eval(&Term::Def(lib.not))?;
                for (c, side) in sides.iter().enumerate() {
                    let held = Term::ctor(lib.or, c, vec![Term::Var(0)]);
                    // A `proof` made here, a lambda, takes its
                    // argument by substitution: the kernel can't
                    // type a redex of one.
                    let body = match proof.strip_loc() {
                        Term::Lam(_, Icit::Explicit, body, _) => {
                            body.shift(&g, 1, 1)?.instantiate(&g, &held)?
                        }
                        _ => Term::app(proof.shift(&g, 1, 0)?, held),
                    };
                    let part = Term::Lam(
                        "held".into(),
                        Icit::Explicit,
                        Rc::new(body),
                        ProofMark::Unknown,
                    );
                    let ty = stitchwort_core::value::apply(&g, not.clone(), side.clone())?;
                    self.read(cx, part, &ty, origin, depth + 1)?;
                }
            }
            Value::Data(d, sides) if *d == lib.and && sides.len() == 2 => {
                self.read_not_both(cx, &sides[0], &sides[1], from)?;
            }
            Value::Eq(ty, a, b) if is_data(cx, ty, lib.nat)? => {
                self.facts.push(from.fact(Kind::Ne, false, a, b));
            }
            Value::Eq(ty, a, b) if is_data(cx, ty, lib.int)? => {
                self.facts.push(from.fact(Kind::Ne, true, a, b));
            }
            // `Not (a = b)` between values of a `new` type over a
            // number gives `Not (a.value = b.value)`, as `e => h
            // (Eq.cong T e)`.
            Value::Eq(ty, a, b) => {
                let Some((d, base)) = new_type_base(cx, lib, ty)? else {
                    return Ok(());
                };
                let (av, bv) = (new_type_value(cx, d, a)?, new_type_value(cx, d, b)?);
                let values = values_equal(&base, &av, &bv);
                let args = [
                    both(cx, &base)?,
                    both(cx, ty)?,
                    (new_type_ctor(d), cx.eval(&new_type_ctor(d))?),
                    both(cx, &av)?,
                    both(cx, &bv)?,
                ];
                let (cong, _) = lemma(cx, lib.cong, &args)?;
                let g = cx.g();
                let body = Term::app(
                    proof.shift(&g, 1, 0)?,
                    Term::app(cong.shift(&g, 1, 0)?, Term::Var(0)),
                );
                let refute = Term::Lam(
                    "e".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                );
                let not = Term::app(Term::Def(lib.not), cx.quote_folded(&values)?);
                let not = cx.eval(&not)?;
                self.read(cx, refute, &not, origin, depth + 1)?;
            }
            _ => {}
        }
        Ok(())
    }
}

/// One part of a quoted term, an operand or an operation: the constructors
/// of `Std.Omega.NTerm`, then those of `Std.Omega.ITerm`.
#[derive(Clone, PartialEq, Debug)]
pub(super) enum Part {
    V(usize),
    Lit(BigUint),
    Add,
    Succ,
    MulLeft(BigUint),
    MulRight(BigUint),
    IntV(usize),
    OfNat,
    NegSucc,
    IntAdd,
    Neg,
    IntMulLeft(i128),
    IntMulRight(i128),
    /// `Int.subNatNat a b`
    SubNat,
}

/// A quoted `Nat` term over numbered atoms (`Std.Omega.NTerm`): its parts in
/// postfix order, each operation after its operands. A value that computes to
/// a sum can be a chain of thousands of links (`sumTo 5000`), so the term is
/// kept flat: as a tree, each walk over it and freeing it would take stack
/// for every link.
#[derive(Clone, PartialEq, Debug)]
pub(super) struct NTerm(pub(super) Vec<Part>);

/// A quoted `Int` term over numbered atoms (`Std.Omega.ITerm`), as
/// [`NTerm`]: an atom is an `Int` atom, and the `Nat` terms inside are over
/// `Nat` atoms.
#[derive(Clone, PartialEq, Debug)]
pub(super) struct ITerm(pub(super) Vec<Part>);

const OPERAND: &str = "an operation comes after its operands";
const ONE: &str = "a quoted term is one expression";

fn atoms_of(parts: &[Part], out: &mut BTreeSet<usize>) {
    out.extend(parts.iter().filter_map(|part| match part {
        Part::V(i) | Part::IntV(i) => Some(*i),
        _ => None,
    }));
}

fn renumbered(parts: &[Part], map: &[Option<usize>]) -> Vec<Part> {
    let to = |i: usize| map[i].expect("a used atom");
    (parts.iter())
        .map(|part| match part {
            Part::V(i) => Part::V(to(*i)),
            Part::IntV(i) => Part::IntV(to(*i)),
            other => other.clone(),
        })
        .collect()
}

/// The linear form: `Std.Omega.NTerm.lin` and `Std.Omega.ITerm.lin`.
fn lin_of(parts: &[Part], n: usize) -> Option<Row> {
    let constant = |c: i128| Row { c, a: vec![0; n] };
    let mut done: Vec<Row> = Vec::new();
    for part in parts {
        let row = match part {
            Part::V(i) | Part::IntV(i) => {
                let mut row = Row::zero(n);
                row.a[*i] = 1;
                row
            }
            Part::Lit(k) => constant(i128::try_from(k).ok()?),
            Part::OfNat => continue,
            Part::Add | Part::IntAdd | Part::SubNat => {
                let b = done.pop().expect(OPERAND);
                let a = done.pop().expect(OPERAND);
                add(&a, &b, if matches!(part, Part::SubNat) { -1 } else { 1 })?
            }
            Part::Succ => {
                let mut row = done.pop().expect(OPERAND);
                row.c = row.c.checked_add(1)?;
                row
            }
            Part::NegSucc => add(&constant(-1), &done.pop().expect(OPERAND), -1)?,
            Part::Neg => scale(&done.pop().expect(OPERAND), -1)?,
            Part::MulLeft(k) | Part::MulRight(k) => {
                scale(&done.pop().expect(OPERAND), i128::try_from(k).ok()?)?
            }
            Part::IntMulLeft(k) | Part::IntMulRight(k) => scale(&done.pop().expect(OPERAND), *k)?,
        };
        done.push(row);
    }
    Some(done.pop().expect(ONE))
}

fn term_of(parts: &[Part], lib: &Lib) -> Term {
    let mut done: Vec<Term> = Vec::new();
    for part in parts {
        // The literal argument's place is before the operand or after it.
        let (ctor, operands, before, after) = match part {
            Part::V(i) => (lib.nv, 0, Some(nat_term(*i as u64)), None),
            Part::Lit(k) => (lib.nlit, 0, Some(nat_term(k.clone())), None),
            Part::Add => (lib.nadd, 2, None, None),
            Part::Succ => (lib.nsucc, 1, None, None),
            Part::MulLeft(k) => (lib.mul_left, 1, Some(nat_term(k.clone())), None),
            Part::MulRight(k) => (lib.mul_right, 1, None, Some(nat_term(k.clone()))),
            Part::IntV(i) => (lib.iv, 0, Some(nat_term(*i as u64)), None),
            Part::OfNat => (lib.iof_nat, 1, None, None),
            Part::NegSucc => (lib.ineg_succ, 1, None, None),
            Part::IntAdd => (lib.iadd, 2, None, None),
            Part::Neg => (lib.ineg, 1, None, None),
            Part::IntMulLeft(k) => (lib.imul_left, 1, Some(lib.int(*k)), None),
            Part::IntMulRight(k) => (lib.imul_right, 1, None, Some(lib.int(*k))),
            Part::SubNat => (lib.isub_nat, 2, None, None),
        };
        let taken = done.split_off(done.len() - operands);
        let fields = before.into_iter().chain(taken).chain(after).collect();
        done.push(lib.ctor(ctor, fields));
    }
    done.pop().expect(ONE)
}

impl NTerm {
    pub(super) fn var(i: usize) -> NTerm {
        NTerm(vec![Part::V(i)])
    }

    pub(super) fn lit(k: BigUint) -> NTerm {
        NTerm(vec![Part::Lit(k)])
    }

    /// `self + other`.
    pub(super) fn plus(&self, other: &NTerm) -> NTerm {
        let mut parts = self.0.clone();
        parts.extend_from_slice(&other.0);
        parts.push(Part::Add);
        NTerm(parts)
    }

    /// `Succ self`.
    pub(super) fn succ(&self) -> NTerm {
        let mut parts = self.0.clone();
        parts.push(Part::Succ);
        NTerm(parts)
    }

    pub(super) fn atoms(&self, out: &mut BTreeSet<usize>) {
        atoms_of(&self.0, out);
    }

    pub(super) fn renumber(&self, map: &[Option<usize>]) -> NTerm {
        NTerm(renumbered(&self.0, map))
    }

    /// Its linear form: `Std.Omega.NTerm.lin`.
    pub(super) fn lin(&self, n: usize) -> Option<Row> {
        lin_of(&self.0, n)
    }

    pub(super) fn term(&self, lib: &Lib) -> Term {
        term_of(&self.0, lib)
    }
}

impl ITerm {
    pub(super) fn var(i: usize) -> ITerm {
        ITerm(vec![Part::IntV(i)])
    }

    /// `a + 1` (`Std.Omega.ITerm.succ`).
    pub(super) fn succ(&self) -> ITerm {
        let mut parts = self.0.clone();
        parts.extend([Part::Lit(BigUint::from(1u32)), Part::OfNat, Part::IntAdd]);
        ITerm(parts)
    }

    pub(super) fn atoms(&self, out: &mut BTreeSet<usize>) {
        atoms_of(&self.0, out);
    }

    pub(super) fn renumber(&self, map: &[Option<usize>]) -> ITerm {
        ITerm(renumbered(&self.0, map))
    }

    /// Its linear form: `Std.Omega.ITerm.lin`.
    pub(super) fn lin(&self, n: usize) -> Option<Row> {
        lin_of(&self.0, n)
    }

    pub(super) fn term(&self, lib: &Lib) -> Term {
        term_of(&self.0, lib)
    }
}

/// The two sides of a fact or goal, quoted.
#[derive(Clone, PartialEq, Debug)]
pub(super) enum Sides {
    Nat(NTerm, NTerm),
    Int(ITerm, ITerm),
}

impl Sides {
    pub(super) fn atoms(&self, out: &mut BTreeSet<usize>) {
        match self {
            Sides::Nat(a, b) => {
                a.atoms(out);
                b.atoms(out);
            }
            Sides::Int(a, b) => {
                a.atoms(out);
                b.atoms(out);
            }
        }
    }
}

/// `b - a`: the row `0 <= b - a` that `a <= b` gives on `Int`
/// (`Std.Omega.ileRow`).
pub(super) fn ile_row(a: &ITerm, b: &ITerm, n: usize) -> Option<Row> {
    add(&b.lin(n)?, &a.lin(n)?, -1)
}

/// `r + k * s`.
pub(super) fn add(r: &Row, s: &Row, k: i128) -> Option<Row> {
    let mut out = r.clone();
    out.c = out.c.checked_add(k.checked_mul(s.c)?)?;
    for (x, &y) in out.a.iter_mut().zip(&s.a) {
        *x = x.checked_add(k.checked_mul(y)?)?;
    }
    Some(out)
}

pub(super) fn scale(r: &Row, k: i128) -> Option<Row> {
    add(&Row::zero(r.a.len()), r, k)
}

/// `b - a`: the row `0 <= b - a` that `a <= b` gives (`Std.Omega.leRow`).
pub(super) fn le_row(a: &NTerm, b: &NTerm, n: usize) -> Option<Row> {
    add(&b.lin(n)?, &a.lin(n)?, -1)
}

/// A fact form as `Std.Omega.Fact` has it, for the cases of a fact.
pub(super) enum Form<'t> {
    Le(&'t NTerm, &'t NTerm),
    Lt(&'t NTerm, &'t NTerm),
    Eq(&'t NTerm, &'t NTerm),
}

/// The rows of `forms` (`Std.Omega.Facts.rows`).
pub(super) fn form_rows(forms: &[Form], n: usize) -> Option<Vec<Row>> {
    let mut rows = Vec::new();
    for f in forms {
        match f {
            Form::Le(a, b) => rows.push(le_row(a, b, n)?),
            Form::Lt(a, b) => rows.push(le_row(&a.succ(), b, n)?),
            Form::Eq(a, b) => {
                rows.push(le_row(a, b, n)?);
                rows.push(le_row(b, a, n)?);
            }
        }
    }
    Some(rows)
}

/// An operation atom found while quoting: atom `t` is `a op b`.
#[derive(Clone)]
pub(super) struct Op {
    pub(super) kind: OpKind,
    pub(super) t: usize,
    pub(super) a: NTerm,
    pub(super) b: NTerm,
}

/// An atom: a `Nat` or `Int` subterm `arithmetic` doesn't look inside.
pub(super) struct Atom {
    pub(super) value: Value,
    /// Read back in full, for finding the same atom again.
    pub(super) term: Term,
    /// Read back with its calls kept, for the certificate.
    pub(super) written: Term,
    /// Whether it's an `Int`.
    pub(super) int: bool,
    /// Why it's an atom, if that's because the fragment doesn't cover it.
    pub(super) unsupported: Option<&'static str>,
}

/// A division atom found while quoting: atom `q` is `numerator / divisor`
/// for a number `divisor` (0 only as `Nat.divFuel fuel numerator 0`).
#[derive(Clone)]
pub(super) struct Division {
    pub(super) q: usize,
    pub(super) numerator: Value,
    /// The fuel of the `Nat.divFuel` call the atom is: the numerator, or
    /// (after steps) a number at least as big.
    pub(super) fuel: Value,
    pub(super) quoted: NTerm,
    pub(super) divisor: BigUint,
}

/// An `Int` division or remainder by a nonzero number found while quoting:
/// `numerator / divisor` or `numerator % divisor`, with the proof `ok` that
/// the divisor isn't 0.
#[derive(Clone)]
pub(super) struct IntDivision {
    pub(super) numerator: Value,
    pub(super) divisor: Value,
}

#[derive(Default)]
pub(super) struct Quoter {
    pub(super) atoms: Vec<Atom>,
    /// What the operation atoms are, each atom at most once.
    pub(super) ops: Vec<Op>,
    /// The division atoms, each at most once.
    pub(super) divisions: Vec<Division>,
    /// The `Int` divisions and remainders, each numerator and divisor once.
    pub(super) int_divisions: Vec<IntDivision>,
    /// The atoms that are products of two unknowns, with their factors and
    /// whether they're `Int`s.
    pub(super) products: Vec<(usize, Value, Value, bool)>,
}

/// What [`recomputed`] made of a value.
pub(super) enum Recomputed {
    /// A stuck call that computed further once computed again.
    Further(Value),
    /// The value as it was, with its read-back for [`Quoter::atom`] if one
    /// was made.
    Same(Option<Term>),
}

/// Steps a folded call may take to unfold in [`Quoter::unfolded_arithmetic`]
/// before it stays an atom, as small as the comparisons that find an atom
/// again.
pub(super) const UNFOLD_WORK: u64 = 20_000;

/// Quoting stopped at an unsolved metavariable.
pub(super) struct Unknown;

/// What [`Quoter::quote_step`] made of a value: its term, or the part of it
/// still to quote, with what goes around that part's term once it is quoted.
pub(super) enum QuoteStep {
    Done(NTerm),
    Unknown,
    Within(Around, Value),
}

/// What [`Quoter::copies`] found a value to be.
pub(super) enum Copies {
    /// `k * t`, folded or computed.
    Product(BigUint, Value),
    /// No product: `t + (t + … + u)` with this many copies of `t` and another
    /// `u`, so that none of the sums in it is one either; 0 if it is no sum.
    Sums(u32),
}

/// What goes around the term of the part of a value still to quote.
pub(super) enum Around {
    /// Nothing: the part is the whole value, unfolded or recomputed.
    Nothing,
    /// `Succ t`, or `NLit k + t`.
    Plus(BigUint),
    /// `k * t`.
    MulLeft(BigUint),
    /// `t * k`.
    MulRight(BigUint),
    /// `a + t`.
    AddTo(NTerm),
    /// `a + (a + … + t)` with `n` copies of `a`.
    Copies(usize, NTerm),
}

impl Around {
    /// Puts what comes before the term it goes around in `parts`, and the
    /// operations that come after it in `after`, the last one first.
    pub(super) fn open(self, parts: &mut Vec<Part>, after: &mut Vec<Part>) {
        match self {
            Around::Nothing => {}
            Around::Plus(k) if k == BigUint::from(1u32) => after.push(Part::Succ),
            Around::Plus(k) => {
                parts.push(Part::Lit(k));
                after.push(Part::Add);
            }
            Around::MulLeft(k) => after.push(Part::MulLeft(k)),
            Around::MulRight(k) => after.push(Part::MulRight(k)),
            Around::AddTo(a) => {
                parts.extend(a.0);
                after.push(Part::Add);
            }
            Around::Copies(n, a) => {
                for _ in 0..n {
                    parts.extend_from_slice(&a.0);
                }
                after.extend(std::iter::repeat_n(Part::Add, n));
            }
        }
    }
}

/// What quoting an `Int` value still has to do, the next thing last.
pub(super) enum IntStep {
    Quote(Value),
    Put(Part),
}
