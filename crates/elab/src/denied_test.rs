//! A test that says no, of what holds: `(x == x) = False`, or `(x == y) =
//! False` beside `x = y`; or yes, of what a hypothesis denies: `(x == y) =
//! True` beside `x ≠ y` (SW-9415).
//!
//! Splitting `if x = y` leaves such a fact in the case for `else`. For a type
//! whose equality computes, `x == x` is `True` and the fact is `True = False`.
//! For one that is only known to have an equality test, nothing computes. But
//! the test's reading says what the fact denies ([`crate::reading`]), for a
//! decision by the proofs it carries, so this asks for no law about the test.
//!
//! What is denied is proved by its shape alone ([`crate::denied`]), or is a
//! hypothesis.

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{conv, force};
use stitchwort_core::{DataId, Icit, Term, Value};

use crate::check::{Ctx, Result};
use crate::reading::{Read, read, test_fact};

/// The most steps one call takes: as in [`crate::denied`], a search asks at
/// each case it would leave open.
const STEPS: u64 = 20_000;

/// `P`, if `prop` is `P → Void`.
fn denied_by(cx: &Ctx, prop: &Value, void: DataId) -> Result<Option<Value>> {
    let g = cx.g();
    let Value::Pi(_, Icit::Explicit, denied, result, _) = force(&g, prop.clone())? else {
        return Ok(None);
    };
    let result = force(&g, result.apply(&g, cx.fresh_var(&denied))?)?;
    Ok(matches!(result, Value::Data(d, _) if d == void).then(|| (*denied).clone()))
}

/// A proof of `Void` from a test fact at one of `levels`, if what it reads as
/// denies something that holds, or is what a hypothesis denies.
pub(crate) fn void(cx: &Ctx, levels: impl Iterator<Item = usize>) -> Result<Option<Term>> {
    let g = cx.g();
    let Some(void) = g.env.registry().data(Builtin::Void) else {
        return Ok(None);
    };
    let mut levels = levels;
    let found = g.machine.budget.limited_work(STEPS, || -> Result<_> {
        for level in &mut levels {
            let Some((test, says)) = test_fact(cx, &cx.types[level])? else {
                continue;
            };
            let Read::Found(reading) = read(cx, &test, says)? else {
                continue;
            };
            let fact = Term::Var(cx.level() - 1 - level);
            if let Some(denied) = denied_by(cx, &reading.prop, void)? {
                let holds = match crate::denied::by_shape(cx, &denied, 0)? {
                    Some(proof) => Some(proof),
                    None => crate::cases::by_hypothesis(cx, &denied)?,
                };
                if let Some(proof) = holds {
                    return Ok(Some(Term::app(reading.forward(cx, fact)?, proof)));
                }
                continue;
            }
            for other in crate::cases::visible(cx) {
                if let Some(denied) = denied_by(cx, &cx.types[other], void)?
                    && conv(&g, cx.level(), &denied, &reading.prop)?
                {
                    let denies = Term::Var(cx.level() - 1 - other);
                    return Ok(Some(Term::app(denies, reading.forward(cx, fact)?)));
                }
            }
        }
        Ok(None)
    })?;
    Ok(found.flatten())
}
