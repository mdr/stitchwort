//! Quoting a computed value as a syntax tree over numbered atoms (`Quoter`).

use super::*;

impl Quoter {
    /// The term of a `Nat` value, mirroring what it computes to.
    ///
    /// A sum's right operand, and the one operand of a `Succ`, a
    /// multiplication by a number or an unfolded call, is quoted in this
    /// loop rather than by a call of `quote`, so a long chain such as the
    /// `x + (x + … + 0)` that `853 * x` computes to takes no Rust stack per
    /// level (SW-5650: 2 KiB a level natively, and over the playground's
    /// guard at 850 levels). The parts are quoted in the same order as by
    /// recursion, so atoms are numbered the same.
    pub(super) fn quote(
        &mut self,
        cx: &mut Ctx,
        lib: &Lib,
        value: &Value,
        span: Span,
    ) -> Result<std::result::Result<NTerm, Unknown>> {
        let mut parts = Vec::new();
        // What comes after the part in hand, innermost last.
        let mut after = Vec::new();
        let mut value = value.clone();
        // How many of the sums to come are known to be no product.
        let mut sums = 0;
        loop {
            match self.quote_step(cx, lib, &value, span, &mut sums)? {
                QuoteStep::Done(t) => {
                    parts.extend(t.0);
                    break;
                }
                QuoteStep::Unknown => return Ok(Err(Unknown)),
                QuoteStep::Within(around, part) => {
                    around.open(&mut parts, &mut after);
                    value = part;
                }
            }
        }
        parts.extend(after.into_iter().rev());
        Ok(Ok(NTerm(parts)))
    }

    /// One level of [`Quoter::quote`]. `sums` says that `value` and the right
    /// operands in it, that many in all, are sums and no computed product.
    pub(super) fn quote_step(
        &mut self,
        cx: &mut Ctx,
        lib: &Lib,
        value: &Value,
        span: Span,
        sums: &mut u32,
    ) -> Result<QuoteStep> {
        let g = cx.g();
        let value = force(&g, value.clone())?;
        let (k, base) = stitchwort_core::native::view(&g, &value)?;
        let Some(base) = base else {
            return Ok(QuoteStep::Done(NTerm::lit(k)));
        };
        if k != BigUint::default() {
            return Ok(QuoteStep::Within(Around::Plus(k), base));
        }
        let base = force(&g, base)?;
        if let Value::Neutral(Head::Meta(_), _) = base {
            return Ok(QuoteStep::Unknown);
        }
        // Where `t + (t + … + u)` isn't a product because of its `u`, no sum
        // in it is one: counting the copies again for each is quadratic in
        // them (`(x + 10000) * y`, SW-9194).
        let copies = match *sums {
            0 => self.copies(cx, lib, &base)?,
            _ => Copies::Sums(*sums),
        };
        if let Copies::Sums(n) = copies {
            *sums = n.saturating_sub(1);
        }
        if let Copies::Product(k, t) = copies {
            let limit = BigUint::from(MUL_LEFT_LIMIT);
            lib.large_met.set(lib.large_met.get() || k > limit);
            // Past the limit, the copies of `t` past it are taken off as sums,
            // as a sum written out would be, and the rest is read as
            // `limit * t` (SW-5680). Not for a variable `t`: `k * x` is
            // refused, and read turned round (`multiples.rs`).
            // Each of those copies takes the proof's checker three frames, so
            // it would run out of them.
            let frames = BigUint::from(cx.e.options.limits.frames);
            let checked = k <= limit || (&k - &limit) * 3u32 <= frames;
            if k > limit
                && checked
                && !matches!(force(&g, t.clone())?, Value::Neutral(Head::Var(..), _))
                && let Some((extra, rest)) = self.after_copies(cx, lib, &base, &k - &limit)?
            {
                let t = match self.quote(cx, lib, &t, span)? {
                    Ok(t) => t,
                    Err(Unknown) => return Ok(QuoteStep::Unknown),
                };
                return Ok(QuoteStep::Within(Around::Copies(extra, t), rest));
            }
            if k > limit {
                lib.too_large.set(true);
                return Err(Diagnostic::error(
                    "E-ARITHMETIC",
                    format!("`arithmetic` doesn't take `{k} * …`: the number is too large"),
                )
                .with_label(span, format!("the goal or a fact multiplies by {k} on the left"))
                .with_note(format!(
                    "`k * x` computes to `x + (x + … + 0)` with `k` copies, which is slow to check for large `k`; `arithmetic` takes `k` up to {MUL_LEFT_LIMIT}"
                ))
                .with_note("write `x * k` instead, which stays as it is"));
            }
            return Ok(QuoteStep::Within(Around::MulLeft(k), t));
        }
        if let Some([a, b]) = call_args(&base, lib.add).as_deref() {
            // A sum's left operand is quoted by a call, so a left-nested sum
            // `a + b + c + …` still takes a level of the stack per `+`.
            cx.g().machine.budget.nesting("arithmetic tactic")?;
            let a = match self.quote(cx, lib, a, span)? {
                Ok(t) => t,
                Err(Unknown) => return Ok(QuoteStep::Unknown),
            };
            return Ok(QuoteStep::Within(Around::AddTo(a), b.clone()));
        }
        if let Some([a, b]) = call_args(&base, lib.mul).as_deref() {
            let (k, rest) = stitchwort_core::native::view(&g, b)?;
            if rest.is_none() {
                return Ok(QuoteStep::Within(Around::MulRight(k), a.clone()));
            }
            let (a, b) = (a.clone(), b.clone());
            let before = self.atoms.len();
            let i = self.atom(
                cx,
                base,
                Some("a product of two unknowns isn't linear"),
                false,
            )?;
            if i == before {
                self.products.push((i, a, b, false));
            }
            return Ok(QuoteStep::Done(NTerm::var(i)));
        }
        if let Some((kind, a, b)) = self.operation(cx, lib, &base)? {
            let t = self.atom(cx, base, None, false)?;
            if !self.ops.iter().any(|o| o.t == t)
                && let (Ok(a), Ok(b)) = (
                    self.quote(cx, lib, &a, span)?,
                    self.quote(cx, lib, &b, span)?,
                )
            {
                self.ops.push(Op { kind, t, a, b });
            }
            return Ok(QuoteStep::Done(NTerm::var(t)));
        }
        if let Some((numerator, fuel, divisor)) = self.division(cx, lib, &base)? {
            let q = self.atom(cx, base, None, false)?;
            if !self.divisions.iter().any(|d| d.q == q)
                && let Ok(quoted) = self.quote(cx, lib, &numerator, span)?
            {
                self.divisions.push(Division {
                    q,
                    numerator,
                    fuel,
                    quoted,
                    divisor,
                });
            }
            return Ok(QuoteStep::Done(NTerm::var(q)));
        }
        if let Some(unfolded) = self.unfolded_arithmetic(cx, lib, &base, false)? {
            return Ok(QuoteStep::Within(Around::Nothing, unfolded));
        }
        Ok(match self.stuck(cx, base, false)? {
            Ok(i) => QuoteStep::Done(NTerm::var(i)),
            Err(reduced) => QuoteStep::Within(Around::Nothing, reduced),
        })
    }

    /// An `Int` term, mirroring what it computes to as `quote` does for `Nat`.
    /// A value can be a sum as long as it computes to, nested on either side,
    /// so it is quoted with a work list, left operands first.
    pub(super) fn quote_int(
        &mut self,
        cx: &mut Ctx,
        lib: &Lib,
        value: &Value,
        span: Span,
    ) -> Result<std::result::Result<ITerm, Unknown>> {
        let mut parts = Vec::new();
        let mut todo = vec![IntStep::Quote(value.clone())];
        while let Some(next) = todo.pop() {
            match next {
                IntStep::Put(part) => parts.push(part),
                IntStep::Quote(value) => {
                    if let Err(u) =
                        self.quote_int_step(cx, lib, value, span, &mut parts, &mut todo)?
                    {
                        return Ok(Err(u));
                    }
                }
            }
        }
        Ok(Ok(ITerm(parts)))
    }

    /// One level of [`Quoter::quote_int`]: the parts that `value` starts
    /// with, and what is left to do for the rest of it.
    fn quote_int_step(
        &mut self,
        cx: &mut Ctx,
        lib: &Lib,
        value: Value,
        span: Span,
        parts: &mut Vec<Part>,
        todo: &mut Vec<IntStep>,
    ) -> Result<std::result::Result<(), Unknown>> {
        macro_rules! sub {
            ($e:expr) => {
                match $e? {
                    Ok(t) => t,
                    Err(u) => return Ok(Err(u)),
                }
            };
        }
        let value = force(&cx.g(), value)?;
        if let Value::Ctor(d, c, fields) = &value
            && fields.len() == 1
            && (*d == lib.of_nat.0 && (*c == lib.of_nat.1 || *c == lib.neg_succ.1))
        {
            let inner = sub!(self.quote(cx, lib, &fields[0], span));
            parts.extend(inner.0);
            parts.push(if *c == lib.of_nat.1 {
                Part::OfNat
            } else {
                Part::NegSucc
            });
            return Ok(Ok(()));
        }
        if let Value::Neutral(Head::Meta(_), _) = value {
            return Ok(Err(Unknown));
        }
        if let Some([a, b]) = call_args(&value, lib.int_add).as_deref() {
            todo.extend([
                IntStep::Put(Part::IntAdd),
                IntStep::Quote(b.clone()),
                IntStep::Quote(a.clone()),
            ]);
            return Ok(Ok(()));
        }
        if let Some([a]) = call_args(&value, lib.int_neg).as_deref() {
            todo.extend([IntStep::Put(Part::Neg), IntStep::Quote(a.clone())]);
            return Ok(Ok(()));
        }
        if let Some([a, b]) = call_args(&value, lib.int_mul).as_deref() {
            let (a, b) = (a.clone(), b.clone());
            if let Some(k) = int_literal(cx, lib, &a)? {
                todo.extend([IntStep::Put(Part::IntMulLeft(k)), IntStep::Quote(b)]);
                return Ok(Ok(()));
            }
            if let Some(k) = int_literal(cx, lib, &b)? {
                todo.extend([IntStep::Put(Part::IntMulRight(k)), IntStep::Quote(a)]);
                return Ok(Ok(()));
            }
            let before = self.atoms.len();
            let i = self.atom(
                cx,
                value,
                Some("a product of two unknowns isn't linear"),
                true,
            )?;
            if i == before {
                self.products.push((i, a, b, true));
            }
            parts.push(Part::IntV(i));
            return Ok(Ok(()));
        }
        if let Some((m, n)) = self.sub_nat_nat(cx, lib, &value)? {
            let m = sub!(self.quote(cx, lib, &m, span));
            let n = sub!(self.quote(cx, lib, &n, span));
            parts.extend(m.0);
            parts.extend(n.0);
            parts.push(Part::SubNat);
            return Ok(Ok(()));
        }
        let division = call_args(&value, lib.int_div).or_else(|| call_args(&value, lib.int_mod));
        if let Some([x, d]) = division.as_deref()
            && int_literal(cx, lib, d)?.is_some_and(|k| k != 0)
        {
            let (x, d) = (x.clone(), d.clone());
            let i = self.atom(cx, value, None, true)?;
            let x_term = cx.quote_or_written(&x)?;
            let d_term = cx.quote_or_written(&d)?;
            let mut known = false;
            for e in &self.int_divisions {
                if crate::matching::same(&cx.quote_or_written(&e.numerator)?, &x_term)
                    && crate::matching::same(&cx.quote_or_written(&e.divisor)?, &d_term)
                {
                    known = true;
                    break;
                }
            }
            if !known {
                self.int_divisions.push(IntDivision {
                    numerator: x,
                    divisor: d,
                });
            }
            parts.push(Part::IntV(i));
            return Ok(Ok(()));
        }
        if let Some(unfolded) = self.unfolded_arithmetic(cx, lib, &value, true)? {
            todo.push(IntStep::Quote(unfolded));
            return Ok(Ok(()));
        }
        match self.stuck(cx, value, true)? {
            Ok(i) => parts.push(Part::IntV(i)),
            Err(reduced) => todo.push(IntStep::Quote(reduced)),
        }
        Ok(Ok(()))
    }

    /// `Int.subNatNat m n`, or what it computes to when `n - m` is stuck:
    /// `Int.subNatNatFrom m n (n - m)`.
    pub(super) fn sub_nat_nat(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<(Value, Value)>> {
        if let Some([m, n]) = call_args(value, lib.sub_nat_nat).as_deref() {
            return Ok(Some((m.clone(), n.clone())));
        }
        let args = call_args(value, lib.sub_nat_nat_from);
        let Some([m, n, gap]) = args.as_deref() else {
            return Ok(None);
        };
        let gap = force(&cx.g(), gap.clone())?;
        let same = crate::matching::same;
        if let Some([n2, m2]) = call_args(&gap, lib.sub).as_deref()
            && same(&cx.quote_or_written(n2)?, &cx.quote_or_written(n)?)
            && same(&cx.quote_or_written(m2)?, &cx.quote_or_written(m)?)
        {
            return Ok(Some((m.clone(), n.clone())));
        }
        // `n - m` may have computed further: `(i + 1).toInt - 1` is
        // `Int.subNatNatFrom (i + 1) 1 (0 - i)`, since `1 - (i + 1)` takes a
        // step to `0 - i`. Compute `n - m` and compare.
        let gap_of = apps(
            Term::Def(lib.sub),
            vec![cx.quote_folded(n)?, cx.quote_folded(m)?],
        );
        let computed = force(&cx.g(), cx.eval(&gap_of)?)?;
        let matches = same(
            &cx.quote_or_written(&computed)?,
            &cx.quote_or_written(&gap)?,
        );
        Ok(matches.then(|| (m.clone(), n.clone())))
    }

    /// `x / k` for a number `k`: `Nat.div x k`, `Nat.divFuel f x k`
    /// (which it computes to, `f` being `x`), or `Nat.divStep b f x k`, which
    /// `Nat.divFuel (Succ f) x k` computes to once `x` has a number added:
    /// `(n + 1) / 2` is `Nat.divStep (1 <= n) n (n + 1) 2`, and `(n + 3) / 2`
    /// is one more than `Nat.divStep (1 <= n) (n + 1) (n + 1) 2`. Returns the
    /// numerator, the fuel and the divisor.
    pub(super) fn division(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<(Value, Value, BigUint)>> {
        let Some((numerator, fuel, divisor, step)) = self.quotient(cx, lib, value)? else {
            return Ok(None);
        };
        // A divisor of 0 only as `Nat.divFuel f x 0`, which is what
        // `Nat.divZero`'s fact is about: a `Nat.divStep` by 0 always computes
        // (its comparison `Nat.leq 0 x` is `True`), so it isn't stuck here.
        Ok(match force(&cx.g(), divisor)? {
            Value::Nat(k) if *k != BigUint::default() || !step => {
                Some((numerator, fuel, (*k).clone()))
            }
            _ => None,
        })
    }

    /// [`Quoter::division`] by anything, and whether it is a `Nat.divStep`.
    pub(super) fn quotient(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<(Value, Value, Value, bool)>> {
        Ok(Some(
            if let Some([fuel, n, d]) = call_args(value, lib.div_fuel).as_deref() {
                (n.clone(), fuel.clone(), d.clone(), false)
            } else if let Some([n, d]) = call_args(value, lib.div).as_deref() {
                (n.clone(), n.clone(), d.clone(), false)
            } else if let Some([_, fuel, n, d]) = call_args(value, lib.div_step).as_deref() {
                let fuel = Term::ctor(lib.succ.0, lib.succ.1, vec![cx.quote_folded(fuel)?]);
                // Only the step that `Nat.divFuel (Succ fuel) n d` takes, so
                // that the facts about that call are about this atom.
                let call = apps(
                    Term::Def(lib.div_fuel),
                    vec![fuel.clone(), cx.quote_folded(n)?, cx.quote_folded(d)?],
                );
                let computed = force(&cx.g(), cx.eval(&call)?)?;
                if !crate::matching::same(
                    &cx.quote_or_written(&computed)?,
                    &cx.quote_or_written(value)?,
                ) {
                    return Ok(None);
                }
                (n.clone(), cx.eval(&fuel)?, d.clone(), true)
            } else {
                return Ok(None);
            },
        ))
    }

    /// `a - b`, `Nat.max a b` or `Nat.min a b`, including `max` and `min`
    /// after they've computed to `if Nat.leq a b then … else …`.
    pub(super) fn operation(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<(OpKind, Value, Value)>> {
        if let Some([a, b]) = call_args(value, lib.sub).as_deref() {
            return Ok(Some((OpKind::Sub, a.clone(), b.clone())));
        }
        if let Some([a, b]) = call_args(value, lib.max).as_deref() {
            return Ok(Some((OpKind::Max, a.clone(), b.clone())));
        }
        if let Some([a, b]) = call_args(value, lib.min).as_deref() {
            return Ok(Some((OpKind::Min, a.clone(), b.clone())));
        }
        let ite = call_args(value, lib.ite);
        let Some([_, c, then, otherwise]) = ite.as_deref() else {
            return Ok(None);
        };
        let c = force(&cx.g(), c.clone())?;
        let leq = call_args(&c, lib.leq);
        let Some([a, b]) = leq.as_deref() else {
            return Ok(None);
        };
        let g = cx.g();
        let trivial = cx.eval(&Term::ctor(lib.unit, 0, Vec::new()))?;
        let then = apply(&g, then.clone(), trivial.clone())?;
        let otherwise = apply(&g, otherwise.clone(), trivial)?;
        // `max (k + a) (k + b)` computes to `if Nat.leq a b then k + b else
        // k + a`: `Nat.leq` takes off the `Succ`s both sides share, and the
        // branches keep them. (With `+` computing on both sides, `min (x +
        // 1) (y + 1)` is `if Nat.leq x y then Succ x else Succ y`.) So take
        // the same `k` off each branch before comparing them with `a` and `b`.
        use stitchwort_core::native::{from_view, view};
        let (k_then, base_then) = view(&g, &then)?;
        let (k_otherwise, base_otherwise) = view(&g, &otherwise)?;
        let (k, then, otherwise) = match (base_then, base_otherwise) {
            (Some(t), Some(o)) if k_then == k_otherwise => (k_then, t, o),
            _ => (BigUint::default(), then, otherwise),
        };
        let then = cx.quote_or_written(&then)?;
        let otherwise = cx.quote_or_written(&otherwise)?;
        let (ta, tb) = (cx.quote_or_written(a)?, cx.quote_or_written(b)?);
        let same = crate::matching::same;
        let (a, b) = (
            from_view(k.clone(), Some(a.clone())),
            from_view(k, Some(b.clone())),
        );
        Ok(if same(&then, &tb) && same(&otherwise, &ta) {
            Some((OpKind::Max, a, b))
        } else if same(&then, &ta) && same(&otherwise, &tb) {
            Some((OpKind::Min, a, b))
        } else {
            None
        })
    }

    /// What is left of the sum `t + (t + …)` after its first `n` copies of
    /// `t`, with `n` as a `usize`; `None` if it has fewer than `n` sums.
    pub(super) fn after_copies(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        n: BigUint,
    ) -> Result<Option<(usize, Value)>> {
        let g = cx.g();
        let Ok(n) = usize::try_from(n) else {
            return Ok(None);
        };
        // Left folded, `k * t` is `n` copies of `t` and `(k - n) * t`.
        if let Some([k, t]) = call_args(value, lib.mul).as_deref()
            && let Value::Nat(k) = k
            && **k >= BigUint::from(n)
            && stitchwort_core::value::is_folded(&g, value)
        {
            use stitchwort_core::value::{apply, eval};
            let less = Value::Nat(Rc::new(&**k - n));
            let mul = eval(&g, &[], &Term::Def(lib.mul))?;
            let rest = apply(&g, apply(&g, mul, less)?, t.clone())?;
            return Ok(Some((n, rest)));
        }
        let mut rest = value.clone();
        for _ in 0..n {
            let forced = force(&g, rest)?;
            match call_args(&forced, lib.add).as_deref() {
                Some([_, next]) => rest = next.clone(),
                _ => return Ok(None),
            }
        }
        Ok(Some((n, rest)))
    }

    /// The product that [`Quoter::copies`] finds.
    pub(super) fn mul_left(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
    ) -> Result<Option<(BigUint, Value)>> {
        Ok(match self.copies(cx, lib, value)? {
            Copies::Product(k, t) => Some((k, t)),
            Copies::Sums(_) => None,
        })
    }

    /// `k * t`: left folded as the call when `t` is stuck
    /// (`native::folds_mul`), and otherwise as it computes, or as written out,
    /// `t + (t + … + t)` with `k >= 2` copies (the innermost `t + 0` is `t`:
    /// `+` computes on its second argument too, `nat_add.rs`).
    fn copies(&self, cx: &Ctx, lib: &Lib, value: &Value) -> Result<Copies> {
        let g = cx.g();
        if let Some([k, t]) = call_args(value, lib.mul).as_deref()
            && let Value::Nat(k) = k
            && stitchwort_core::value::is_folded(&g, value)
        {
            return Ok(Copies::Product((**k).clone(), t.clone()));
        }
        let args = call_args(value, lib.add);
        let Some([t, _]) = args.as_deref() else {
            return Ok(Copies::Sums(0));
        };
        let t = t.clone();
        // The copies of `t` are the same value, so they read back the same
        // with their calls kept folded, which is cheap. Reading a copy back
        // unfolded costs the unfolding of every call in it:
        // `686 * ((m + 1) * Nat.log2 (m + 1))` took 360 million steps that
        // way (SW-5634). A part that differs folded isn't a copy, so it is
        // not read back unfolded: every sum `a + (b + …)` comes here, and
        // reading `a` and `b` back unfolded to find them different cost
        // std's `Set.foldInsertTimeAtMost` 221 million steps, with
        // `Nat.log2` of a fold's size in them (SW-5979). Two parts that are
        // equal only unfolded are still one atom when the sum is quoted
        // (`atom`'s conversion check). Unfolded read-back is only for a
        // part too large to read back folded.
        let level = cx.level();
        // `t` read back folded, once a part reads back as a term it could
        // equal. `t` is the first operand of the whole sum, so in a
        // left-nested sum it is the rest of the sum, and reading it back for
        // each of the sum's levels is quadratic (SW-7068). A term equals
        // another only at the same size, so `t` is read back to the size of
        // the part it is compared with, and a larger `t` is not the same.
        let t_folded: std::cell::OnceCell<Option<Term>> = std::cell::OnceCell::new();
        let t_unfolded = std::cell::OnceCell::new();
        let same_as_t = |x: &Value| -> Result<bool> {
            if let Some(x_folded) = cx.guess(|| crate::check::quote_folded(&g, level, x)) {
                let size = x_folded.subterms().count() as u64;
                // The cap is generous: it only has to be one an equal term
                // is under, whatever a node counts as in the read-back.
                let cap = size.saturating_mul(4).saturating_add(64);
                if let Some(t_folded) = t_folded.get() {
                    if let Some(t_folded) = t_folded {
                        return Ok(crate::matching::same(&x_folded, t_folded));
                    }
                } else {
                    match stitchwort_core::value::quote_folded_at_most(&g, level, &t, cap) {
                        Ok(Some(read)) => {
                            let same = crate::matching::same(&x_folded, &read);
                            let _ = t_folded.set(Some(read));
                            return Ok(same);
                        }
                        // Larger than a part that size, so not the same.
                        Ok(None) => return Ok(false),
                        // Too large to read back folded: compare unfolded.
                        Err(_) => {
                            let _ = t_folded.set(None);
                        }
                    }
                }
            }
            if t_unfolded.get().is_none() {
                let _ = t_unfolded.set(cx.quote_or_written(&t)?);
            }
            let t_term = t_unfolded.get().expect("set above");
            Ok(crate::matching::same(&cx.quote_or_written(x)?, t_term))
        };
        let product = |count: u32, t| match count {
            0 | 1 => Copies::Sums(count),
            _ => Copies::Product(BigUint::from(count), t),
        };
        let mut count: u32 = 0;
        let mut current = value.clone();
        loop {
            let current_forced = force(&g, current)?;
            match call_args(&current_forced, lib.add).as_deref() {
                Some([x, rest]) => {
                    // The first part is `t` itself.
                    if count == 0 || same_as_t(x)? {
                        count = count.saturating_add(1);
                        current = rest.clone();
                        continue;
                    }
                    // When `t` is itself a sum `a + b`, the last copy is
                    // one more `+`, whose first part is `a`, not `t`.
                    if count >= 1 && same_as_t(&current_forced)? {
                        count = count.saturating_add(1);
                        return Ok(Copies::Product(BigUint::from(count), t));
                    }
                    return Ok(Copies::Sums(count));
                }
                _ => {
                    let (k, base) = stitchwort_core::native::view(&g, &current_forced)?;
                    let zero = base.is_none() && k == BigUint::default();
                    // The last `t + 0` is `t` itself when `t` is stuck: `+`
                    // computes on its second argument too (`nat_add.rs`).
                    if !zero && same_as_t(&current_forced)? {
                        count = count.saturating_add(1);
                        return Ok(product(count, t));
                    }
                    return Ok(match zero {
                        true => product(count, t),
                        false => Copies::Sums(count),
                    });
                }
            }
        }
    }

    /// What a call folded by name (a `decreasing` definition's call) unfolds
    /// to, if that is arithmetic `quote` can read: a number, `k + x`, or a
    /// sum, product, subtraction, `max`/`min` or division. `None` when the
    /// call isn't folded, is stuck, unfolds to something else (a call stuck on
    /// a variable unfolds to the definition's internal form, which as an atom
    /// would read worse than the call as written), or takes more than
    /// [`UNFOLD_WORK`] steps: `arithmetic` quotes every fact in scope, so an
    /// expensive call in one the goal doesn't need must not fail it. In each
    /// case the caller keeps the folded call as it is.
    pub(super) fn unfolded_arithmetic(
        &self,
        cx: &Ctx,
        lib: &Lib,
        value: &Value,
        int: bool,
    ) -> Result<Option<Value>> {
        let g = cx.g();
        let attempt = g.machine.budget.aside(
            Limits {
                work: UNFOLD_WORK,
                stack: 128 * 1024,
                size: 10_000,
                frames: 10_000,
                native_frames: 10_000,
            },
            || -> Result<Option<Value>> {
                let Some(unfolded) = unfold_folded(&g, value)? else {
                    return Ok(None);
                };
                let unfolded = force(&g, unfolded)?;
                let reads = if int {
                    self.reads_as_int(cx, lib, &unfolded)?
                } else {
                    self.reads_as_nat(cx, lib, &unfolded)?
                };
                Ok(reads.then_some(unfolded))
            },
        );
        // Running out is "keep the call", as `atom`'s comparisons take it.
        Ok(attempt.unwrap_or(None))
    }

    /// Whether `quote` takes `value` apart as something other than an atom.
    pub(super) fn reads_as_nat(&self, cx: &Ctx, lib: &Lib, value: &Value) -> Result<bool> {
        let (k, base) = stitchwort_core::native::view(&cx.g(), value)?;
        Ok(base.is_none()
            || k != BigUint::default()
            || self.mul_left(cx, lib, value)?.is_some()
            || call_args(value, lib.add).is_some()
            || call_args(value, lib.mul).is_some()
            || self.operation(cx, lib, value)?.is_some()
            || self.division(cx, lib, value)?.is_some())
    }

    /// Whether `quote_int` takes `value` apart as something other than an atom.
    pub(super) fn reads_as_int(&self, cx: &Ctx, lib: &Lib, value: &Value) -> Result<bool> {
        if let Value::Ctor(d, c, fields) = value
            && fields.len() == 1
            && *d == lib.of_nat.0
            && (*c == lib.of_nat.1 || *c == lib.neg_succ.1)
        {
            return Ok(true);
        }
        Ok(call_args(value, lib.int_add).is_some()
            || call_args(value, lib.int_neg).is_some()
            || call_args(value, lib.int_mul).is_some()
            || self.sub_nat_nat(cx, lib, value)?.is_some())
    }

    /// The atom `value` is, adding it if it's new; `int` says it's an `Int`.
    pub(super) fn atom(
        &mut self,
        cx: &mut Ctx,
        value: Value,
        unsupported: Option<&'static str>,
        int: bool,
    ) -> Result<usize> {
        let written = cx.quote_folded(&value)?;
        self.atom_read(cx, value, written, None, unsupported, int)
    }

    /// The atom `written`, `value` read back with its calls kept, already is,
    /// if it has no unknown. A value read back the same way as an atom's
    /// value has the same normal form, so it is that atom, found without
    /// reading it back unfolded: a stuck call in a fact about a store built
    /// by inserting into a map reads back unfolded to a few hundred thousand
    /// nodes, and several facts in scope can share it (SW-6314).
    pub(super) fn known(&self, written: &Term, int: bool) -> Option<usize> {
        if has_meta(written) {
            return None;
        }
        (self.atoms.iter()).position(|a| a.int == int && crate::matching::same(&a.written, written))
    }

    /// The atom for a stuck call met at the end of [`Quoter::quote_step`]
    /// or [`Quoter::quote_int`]: one already [`Quoter::known`], or what
    /// [`recomputed`] makes of it, as an atom if nothing.
    pub(super) fn stuck(
        &mut self,
        cx: &mut Ctx,
        value: Value,
        int: bool,
    ) -> Result<std::result::Result<usize, Value>> {
        let written = cx.quote_folded(&value)?;
        if let Some(i) = self.known(&written, int) {
            return Ok(Ok(i));
        }
        Ok(match recomputed(cx, &value)? {
            Recomputed::Further(reduced) => Err(reduced),
            Recomputed::Same(read) => Ok(self.atom_read(cx, value, written, read, None, int)?),
        })
    }

    /// [`Quoter::atom`], with `value` read back with its calls kept, and
    /// unfolded as [`Ctx::quote_or_written`] reads it if `read` is given.
    pub(super) fn atom_read(
        &mut self,
        cx: &mut Ctx,
        value: Value,
        written: Term,
        read: Option<Term>,
        unsupported: Option<&'static str>,
        int: bool,
    ) -> Result<usize> {
        if let Some(i) = self.known(&written, int) {
            return Ok(i);
        }
        let term = match read {
            Some(term) => term,
            None => cx.quote_or_written(&value)?,
        };
        if let Some(i) = self
            .atoms
            .iter()
            .position(|a| a.int == int && crate::matching::same(&a.term, &term))
        {
            return Ok(i);
        }
        if let Some(i) = self
            .atoms
            .iter()
            .position(|a| a.int == int && same_atom(cx, &a.value, &value))
        {
            return Ok(i);
        }
        // An unknown (`_`) in either atom is solved by unifying it with the
        // first earlier atom of the same shape that it fits; the goal's atoms
        // come first.
        for i in 0..self.atoms.len() {
            let earlier = &self.atoms[i].term;
            if self.atoms[i].int != int
                || !(has_meta(&term) || has_meta(earlier))
                || !same_shape(earlier, &term)
            {
                continue;
            }
            let _op = cx.g().machine.budget.attempt(Limits {
                work: 1_000_000,
                stack: 128 * 1024,
                size: 10_000,
                frames: 10_000,
                native_frames: 10_000,
            });
            let snapshot = crate::undo::Snapshot::take(cx);
            if cx.unify(&self.atoms[i].value, &value) == Ok(true) {
                return Ok(i);
            }
            snapshot.restore(cx);
        }
        self.atoms.push(Atom {
            value,
            term,
            written,
            int,
            unsupported,
        });
        Ok(self.atoms.len() - 1)
    }
}

/// Whether two atoms' values are convertible, within a small budget;
/// running out only means "not found the same". `conv` reads an unknown
/// solved since a value was made as its solution, so an atom kept from
/// before (a lemma's implicit argument, `List.map.failTime [a := ?0 xs] …`)
/// is the same as its η-expanded form met later (`l => f.time l` against
/// `f.time`, SW-5622).
pub(crate) fn same_atom(cx: &Ctx, earlier: &Value, value: &Value) -> bool {
    let g = cx.g();
    let _op = g.machine.budget.attempt(Limits {
        work: 20_000,
        stack: 128 * 1024,
        size: 10_000,
        frames: 10_000,
        native_frames: 10_000,
    });
    conv(&g, cx.level(), earlier, value) == Ok(true)
}

/// A stuck call computed again, if that gets further: it was stuck on an
/// unknown solved since, as `r.row` is once `r` is known to be
/// `{ row = 1, column = 0 }`. [`Recomputed::Same`] if it's no different, or
/// if it is too large to read back unfolded: computed again it would be as
/// large, and an atom either way.
pub(super) fn recomputed(cx: &Ctx, value: &Value) -> Result<Recomputed> {
    if !matches!(value, Value::Neutral(Head::Def(_), _)) {
        return Ok(Recomputed::Same(None));
    }
    let (term, written) = crate::check::quote_or_written(&cx.g(), cx.level(), value)?;
    if written {
        return Ok(Recomputed::Same(Some(term)));
    }
    let again = force(&cx.g(), cx.eval(&term)?)?;
    if matches!(&again, Value::Neutral(Head::Def(_), _))
        && crate::matching::same(&cx.quote_or_written(&again)?, &term)
    {
        return Ok(Recomputed::Same(Some(term)));
    }
    Ok(Recomputed::Further(again))
}

/// `value` as an `Int` number, if it is one that fits in an `i128`.
pub(super) fn int_literal(cx: &Ctx, lib: &Lib, value: &Value) -> Result<Option<i128>> {
    let Value::Ctor(d, c, fields) = force(&cx.g(), value.clone())? else {
        return Ok(None);
    };
    if d != lib.of_nat.0 || fields.len() != 1 {
        return Ok(None);
    }
    let (k, base) = stitchwort_core::native::view(&cx.g(), &fields[0])?;
    let Some(k) = base.is_none().then(|| i128::try_from(&k).ok()).flatten() else {
        return Ok(None);
    };
    Ok(if c == lib.of_nat.1 {
        Some(k)
    } else if c == lib.neg_succ.1 {
        k.checked_add(1).map(|k| -k)
    } else {
        None
    })
}
