//! What further tries of `arithmetic` as written know: of products of two
//! unknowns, of `Int.toNat`, and of the arms of a long `match`.
//!
//! **What `x % y` is for a `y` that isn't a number** (SW-8015).
//!
//! `x % y` computes to `x - x / y * y`, so it is read as a subtraction, whose
//! product `x / y * y` is an atom as any product of two unknowns is. Nothing
//! says that this product is at most `x`, so the subtraction may stop at 0,
//! and not even `x = x / y * y + x % y` follows. `Nat.divFuelLe` says it.
//!
//! **Multiples of one product** (SW-9129). `q * (256 * p)` and `q * p` are two
//! atoms. The laws of multiplication say that the first is `256 * (q * p)`
//! ([`scaled_facts`]), a number of times what may be an atom already.
//!
//! **What `x.toNat` is** for an `Int` (SW-8172): `x`, or 0 where `x` is negative,
//! by `Int.toNatCases x` ([`size_cases`]).
//!
//! **That `x % y` is less than `y`** (SW-9152), unless `y` is 0, by
//! `Nat.modCases x y` ([`size_cases`]). It is a disjunction, which may be split
//! in every case, so it comes in a last try of its own.
//!
//! **That two tests are the same** (SW-9429), `(a < b && p) = (a + 1 <= b && p)`,
//! by cases on the first, and `False = (a < b)`.
//!
//! **What more than 64 arms above rule out** (SW-7885,
//! [`search::Limits::long_settling`]).
//!
//! Only a further try has those facts, and only where the definition fails
//! without and has nothing else to try
//! ([`crate::further::Checks::allowed_alone`]). The multiples come in a try of
//! their own, after the one with the quotients alone. So whatever is proved
//! without them keeps its proof.

use super::*;

/// What `arithmetic` as written knows of a product of two unknowns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Products {
    /// That it is `y * x` too.
    Atoms,
    /// That `x / y * y` is at most `x`.
    Quotients,
    /// That, and which number of times another product it is.
    Multiples,
    /// All that, and that `x % y` is less than `y` or `y` is 0.
    Remainders,
}

/// Which products and other things a failed search had, and so which tries are
/// worth making.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Met {
    /// `x / y * y`.
    pub(super) quotient: bool,
    /// One with a number in a factor, `x * (k * y)`.
    pub(super) number: bool,
    /// An `Int.toNat x`.
    pub(super) to_nat: bool,
    /// A catch-all arm below more arms than the search had steps for.
    pub(super) long_match: bool,
    /// A goal that is an equation of two tests, or has its truth value on the
    /// left, or an `↔` ([`waits_for_a_further_try`](super::prove)).
    pub(super) tests: bool,
}

/// `x` and `y` if `value` is `x / y` as written or computed, by the function
/// it calls and nothing more: `Nat.div x y`, `Nat.divFuel f x y` or
/// `Nat.divStep b f x y`.
pub(super) fn division_of(cx: &Ctx, value: &Value) -> Option<(Value, Value)> {
    let (Value::Call(def, spine, _) | Value::Neutral(Head::Def(def), spine)) = value else {
        return None;
    };
    let registry = cx.g().env.registry();
    let parameters = [
        (Builtin::Div, 2),
        (Builtin::DivFuel, 3),
        (Builtin::DivStep, 4),
    ]
    .into_iter()
    .find(|&(b, _)| registry.is_def(b, *def))?
    .1;
    let arguments: Vec<&Value> = (spine.iter())
        .map(|e| match e {
            Elim::App(v, _) => Some(v),
            Elim::J { .. } | Elim::Proj(..) => None,
        })
        .collect::<Option<_>>()?;
    match &arguments[..] {
        [.., x, y] if arguments.len() == parameters => Some(((*x).clone(), (*y).clone())),
        _ => None,
    }
}

/// Of the product `x * y`, a quotient among its factors with its divisor.
fn with_divisor<'v>(cx: &Ctx, x: &'v Value, y: &'v Value) -> Option<(&'v Value, &'v Value)> {
    if division_of(cx, x).is_some() {
        Some((x, y))
    } else if division_of(cx, y).is_some() {
        Some((y, x))
    } else {
        None
    }
}

/// Notes in `lib` what the products of `quoter`, whose search failed, are, and
/// whether it had an `Int.toNat x`.
/// Computes nothing, since every failed search asks.
pub(super) fn note_products(cx: &Ctx, lib: &Lib, quoter: &Quoter) {
    let mut met = lib.met.get();
    for (_, x, y, int) in &quoter.products {
        met.quotient |= !int && with_divisor(cx, x, y).is_some();
        met.number |= has_number(lib, x, *int) || has_number(lib, y, *int);
    }
    met.to_nat |= (quoter.atoms.iter()).any(|atom| call_args(&atom.value, lib.to_nat).is_some());
    lib.met.set(met);
}

/// Whether `factor` is a product with a number, or what `k * t` computes to
/// for a `t` that is a sum or a product: `t + (t + …)`, copies of one value.
fn has_number(lib: &Lib, factor: &Value, int: bool) -> bool {
    let (Value::Call(def, spine, _) | Value::Neutral(Head::Def(def), spine)) = factor else {
        return false;
    };
    if *def == if int { lib.int_mul } else { lib.mul } {
        return spine.iter().any(|e| match e {
            Elim::App(Value::Nat(_), _) => true,
            Elim::App(Value::Ctor(d, ..), _) => int && *d == lib.of_nat.0,
            _ => false,
        });
    }
    let Some((t, rest)) = operands(lib, factor) else {
        return false;
    };
    let next = operands(lib, rest).map_or(rest, |(next, _)| next);
    !int && (stitchwort_core::value::alike_values(t, rest)
        || stitchwort_core::value::alike_values(t, next))
}

/// `a` and `b` of a value `a + b` of `Nat`s that didn't compute further.
fn operands<'v>(lib: &Lib, value: &'v Value) -> Option<(&'v Value, &'v Value)> {
    let (Value::Call(def, spine, _) | Value::Neutral(Head::Def(def), spine)) = value else {
        return None;
    };
    let mut args = spine.iter().filter_map(|e| match e {
        Elim::App(arg, _) => Some(arg),
        _ => None,
    });
    let (a, b) = (args.next()?, args.next()?);
    (*def == lib.add && args.next().is_none()).then_some((a, b))
}

/// A factor with a number in it.
enum Scaled {
    /// `k * z`, `k` first.
    Left(Value, Value),
    /// `z * k`, `z` first.
    Right(Value, Value),
}

fn scaled(
    cx: &Ctx,
    lib: &Lib,
    quoter: &Quoter,
    factor: &Value,
    int: bool,
) -> Result<Option<Scaled>> {
    let factor = force(&cx.g(), factor.clone())?;
    if int {
        let args = call_args(&factor, lib.int_mul);
        let Some([a, b]) = args.as_deref() else {
            return Ok(None);
        };
        return Ok(if int_literal(cx, lib, a)?.is_some() {
            Some(Scaled::Left(a.clone(), b.clone()))
        } else if int_literal(cx, lib, b)?.is_some() {
            Some(Scaled::Right(a.clone(), b.clone()))
        } else {
            None
        });
    }
    if let Some((k, z)) = quoter.mul_left(cx, lib, &factor)? {
        // More is refused as a fact, and not only here.
        let taken = k <= BigUint::from(MUL_LEFT_LIMIT);
        return Ok(taken.then(|| Scaled::Left(Value::Nat(Rc::new(k)), z)));
    }
    let args = call_args(&factor, lib.mul);
    let Some([z, k]) = args.as_deref() else {
        return Ok(None);
    };
    let (_, rest) = stitchwort_core::native::view(&cx.g(), k)?;
    Ok((rest.is_none()).then(|| Scaled::Right(z.clone(), k.clone())))
}

/// For the product `x * y`: `(k * z) * y = k * (z * y)` and `(x * z) * k = x *
/// (z * k)`, by whether `x` or `y` has a number in it. Where the number is on
/// the side that these don't take out, `x * y = y * x`, whose other product is
/// then met itself.
pub(super) fn scaled_facts(
    cx: &Ctx,
    lib: &Lib,
    quoter: &Quoter,
    x: &Value,
    y: &Value,
    int: bool,
) -> Result<Vec<Fact>> {
    let (assoc, comm) = match int {
        true => (lib.int_mul_assoc, lib.int_mul_comm),
        false => (lib.mul_assoc, lib.mul_comm),
    };
    let (in_x, in_y) = (
        scaled(cx, lib, quoter, x, int)?,
        scaled(cx, lib, quoter, y, int)?,
    );
    let mut laws = Vec::new();
    if let Some(Scaled::Left(k, z)) = &in_x {
        laws.push((assoc, vec![k, z, y]));
    }
    if let Some(Scaled::Right(z, k)) = &in_y {
        laws.push((assoc, vec![x, z, k]));
    }
    if matches!(in_x, Some(Scaled::Right(..))) || matches!(in_y, Some(Scaled::Left(..))) {
        laws.push((comm, vec![x, y]));
    }
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
        given: 0..0,
    };
    for (law, args) in laws {
        let origin = format!(
            "what `{} * {}` is",
            in_brackets(cx.show(x)),
            in_brackets(cx.show(y))
        );
        let args = (args.into_iter())
            .map(|arg| both(cx, arg))
            .collect::<Result<Vec<_>>>()?;
        let (proof, prop) = lemma(cx, law, &args)?;
        reader.read(cx, proof, &prop, &origin, 0)?;
    }
    Ok(reader.facts)
}

/// `n`, the fuel and `y` if the product `x * y` is the quotient `n / y` times `y`.
fn quotient_times(
    cx: &Ctx,
    lib: &Lib,
    quoter: &Quoter,
    x: &Value,
    y: &Value,
) -> Result<Option<(Value, Value, Value)>> {
    let Some((quotient, by)) = with_divisor(cx, x, y) else {
        return Ok(None);
    };
    let quotient = force(&cx.g(), quotient.clone())?;
    let Some((numerator, fuel, divisor, _)) = quoter.quotient(cx, lib, &quotient)? else {
        return Ok(None);
    };
    let same = crate::matching::same(&cx.quote_or_written(&divisor)?, &cx.quote_or_written(by)?);
    Ok(same.then_some((numerator, fuel, divisor)))
}

/// `n` and `y`, for `Nat.modCases n y`, of each product of `quoter` that is
/// `n / y * y`.
pub(super) fn remainders(cx: &Ctx, lib: &Lib, quoter: &Quoter) -> Result<Vec<Vec<Value>>> {
    let mut found = Vec::new();
    for (_, x, y, int) in &quoter.products {
        if !int && let Some((n, _, by)) = quotient_times(cx, lib, quoter, x, y)? {
            found.push(vec![n, by]);
        }
    }
    Ok(found)
}

/// For the product `x * y` with `x` a quotient `n / y`, or the other way
/// round: `n / y * y ≤ n`.
pub(super) fn quotient_facts(
    cx: &Ctx,
    lib: &Lib,
    quoter: &Quoter,
    x: &Value,
    y: &Value,
) -> Result<Vec<Fact>> {
    let mut reader = Reader {
        lib,
        facts: Vec::new(),
        disjunctions: Vec::new(),
        skipped: Vec::new(),
        waiting: Vec::new(),
        given: 0..0,
    };
    let Some((numerator, fuel, divisor)) = quotient_times(cx, lib, quoter, x, y)? else {
        return Ok(reader.facts);
    };
    let origin = format!(
        "what `{} / {}` is",
        in_brackets(cx.show(&numerator)),
        in_brackets(cx.show(&divisor))
    );
    let args = [both(cx, &fuel)?, both(cx, &numerator)?, both(cx, &divisor)?];
    let (proof, prop) = lemma(cx, lib.div_fuel_le, &args)?;
    reader.read(cx, proof, &prop, &origin, 0)?;
    Ok(reader.facts)
}

pub(super) fn in_brackets(shown: String) -> String {
    if shown.contains(' ') {
        format!("({shown})")
    } else {
        shown
    }
}

/// `prove`, and if it fails after a search that met a quotient times its
/// divisor, a product with a number in a factor or another thing that [`Met`]
/// lists, `again` with what is known of those, where the definition has no
/// other way left. The last failure is the one reported, so its model is of
/// remainders that add up.
pub(super) fn knowing_products(
    cx: &mut Ctx,
    lib: &Lib,
    at: Span,
    prove: impl FnOnce(&mut Ctx) -> Result<Term>,
    again: impl Fn(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let first = match prove(cx) {
        Err(e) if !crate::undo::fatal(&e) => e,
        settled => return settled,
    };
    let met = lib.met.get();
    if met == Met::default() {
        return Err(first);
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(work) = (cx.e.decl.further).allowed_alone(at, total, HINT_TRY.work) else {
        return Err(first);
    };
    let before = cx.g().machine.budget.total_work();
    // What the last try says that may be reported.
    let mut failed = None;
    let tried = within_try(cx, Limits { work, ..HINT_TRY }, |cx| {
        snapshot.restore(cx);
        for products in [
            Products::Quotients,
            Products::Multiples,
            Products::Remainders,
        ] {
            let worth = match products {
                Products::Quotients | Products::Remainders => met.quotient,
                _ => !met.quotient || lib.met.get().number,
            };
            if !worth {
                continue;
            }
            let snapshot = crate::undo::Snapshot::take(cx);
            lib.products.set(products);
            lib.goal_splits.set(lib.limits.splits);
            match again(cx) {
                Err(e) if !crate::undo::fatal(&e) => {
                    // The error of the one with the remainders is about a
                    // case of a disjunction that nobody wrote.
                    if products != Products::Remainders {
                        failed = Some(e);
                    }
                    snapshot.restore(cx);
                }
                settled => return settled.map(Some),
            }
        }
        Ok(None)
    });
    let took = cx.g().machine.budget.total_work() - before;
    let found = matches!(tried, Some(Ok(Some(_))));
    (cx.e.decl.further).tried(at, found, took);
    match tried {
        Some(Ok(Some(proof))) => return Ok(proof),
        Some(Err(e)) => {
            (cx.e.decl.further).says_more(at);
            return Err(e);
        }
        Some(Ok(None)) => {}
        None => cx.e.decl.further.ran_out(),
    }
    match failed {
        Some(e) => {
            (cx.e.decl.further).says_more(at);
            Err(e)
        }
        None => Err(first),
    }
}
