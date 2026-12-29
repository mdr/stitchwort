//! What `x % y` is for a `y` that isn't a number (SW-8015).
//!
//! `x % y` computes to `x - x / y * y`, so it is read as a subtraction, whose
//! product `x / y * y` is an atom as any product of two unknowns is. Nothing
//! says that this product is at most `x`, so the subtraction may stop at 0,
//! and not even `x = x / y * y + x % y` follows. `Nat.divFuelLe` says it.
//!
//! Only a second try of `arithmetic` as written has that fact, and only where
//! the definition fails without and has nothing else to try
//! ([`crate::further::Checks::allowed_alone`]), so whatever is proved without
//! it keeps its proof.

use super::*;

/// How `arithmetic` as written treats a product `x / y * y` of two unknowns.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Quotients {
    /// No failed search had one.
    Unmet,
    /// A failed search had one: worth another try.
    Met,
    /// Each comes with the fact that it is at most `x`.
    Bounded,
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

/// Whether one of the products of `quoter` may be a quotient by its divisor.
/// Computes nothing, since every failed search asks.
pub(super) fn met(cx: &Ctx, quoter: &Quoter) -> bool {
    (quoter.products.iter()).any(|(_, x, y, int)| !int && with_divisor(cx, x, y).is_some())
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
    };
    let Some((quotient, by)) = with_divisor(cx, x, y) else {
        return Ok(reader.facts);
    };
    let quotient = force(&cx.g(), quotient.clone())?;
    let Some((numerator, fuel, divisor, _)) = quoter.quotient(cx, lib, &quotient)? else {
        return Ok(reader.facts);
    };
    if !crate::matching::same(&cx.quote_or_written(&divisor)?, &cx.quote_or_written(by)?) {
        return Ok(reader.facts);
    }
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
/// divisor, `again` with what is known of those, where the definition has no
/// other way left. The second failure is the one reported, so its model is of
/// remainders that add up.
pub(super) fn bounding_quotients(
    cx: &mut Ctx,
    lib: &Lib,
    at: Span,
    prove: impl FnOnce(&mut Ctx) -> Result<Term>,
    again: impl FnOnce(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let first = match prove(cx) {
        Err(e) if !crate::undo::fatal(&e) && lib.quotients.get() == Quotients::Met => e,
        settled => return settled,
    };
    let total = crate::known_arms::steps(cx.e);
    let Some(work) = (cx.e.decl.further).allowed_alone(at, total, HINT_TRY.work) else {
        return Err(first);
    };
    let before = cx.g().machine.budget.total_work();
    lib.quotients.set(Quotients::Bounded);
    lib.goal_splits.set(lib.limits.splits);
    let tried = within_try(cx, Limits { work, ..HINT_TRY }, |cx| {
        snapshot.restore(cx);
        again(cx)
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
