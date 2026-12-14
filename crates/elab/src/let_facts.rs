//! What an effectful `let` tells the lines below it
//! (docs/proposals/effectful-let-facts.md, option (b)).
//!
//! A function `f` may state what every result of a call satisfies, as a
//! theorem `fSpec` beside it: `Option.orFailSpec ∀ (option: Option a)
//! (msg: Text): Effect.Always (x => option = Some x) (option.orFail msg)`.
//! When a `let` or a statement line runs a call of `f`, the lines below get
//! the fact about its result, bound unnamed (`_`) where `auto`, `arithmetic`
//! and `cases` read it, and the line is sequenced with `Effect.bindAlways`
//! instead of `Effect.bind`. Where nothing below uses the fact, the plain
//! `bind` is built, so such programs keep their terms and hashes.

use stitchwort_core::{DefId, Icit, Term, Value};

use crate::Global;
use crate::check::{Ctx, Result};
use crate::effects::Row;

/// A call's spec, instantiated at the call: `holds` proves
/// `Effect.Always property c`.
pub(crate) struct SpecFact {
    pub holds: Term,
    pub property: Value,
}

/// `f`'s spec, the theorem `fSpec` declared beside `f`.
fn spec_of(cx: &Ctx, f: DefId) -> Option<DefId> {
    let name = cx.g().def(f).name().to_string();
    let scope = &cx.e.scope;
    [format!("Std.{name}"), name]
        .into_iter()
        .find(|k| matches!(scope.get(k), Some((Global::Def(id), _)) if id == f))
        .and_then(|k| match scope.get(&format!("{k}Spec")) {
            Some((Global::Def(id), _)) => Some(id),
            _ => None,
        })
}

/// The spec of `c`, a computation in `row` returning a `ty`, when `c` is a
/// call of a function with a spec whose statement is about that call:
/// `Effect.Always P (f args)`, with its parameters found by unifying its
/// call with `c`. Only in a row `bind` sequences (not a bare `{e}` or a
/// partial one, which have no `bindAlways` twin yet). `None`, with nothing
/// changed, otherwise: a spec that doesn't fit gives no fact.
pub(crate) fn spec_fact(cx: &mut Ctx, row: &Row, c: &Term, ty: &Value) -> Result<Option<SpecFact>> {
    if row.div.is_some() || row.tail.is_some() || row.partial || row.labels.is_empty() {
        return Ok(None);
    }
    let Term::Def(f) = c.spine().0 else {
        return Ok(None);
    };
    let Some(spec) = spec_of(cx, *f) else {
        return Ok(None);
    };
    let Some((Global::Def(always), _)) = cx.e.scope.get("Std.Effect.Always") else {
        return Ok(None);
    };
    let ops = cx.quote_folded(&crate::effects::ops(cx, row)?)?;
    let res = cx.quote_folded(&crate::effects::res(cx, row)?)?;
    let a = cx.quote_folded(ty)?;
    crate::undo::transaction(cx, |cx| {
        // The spec with each of its parameters an unknown.
        let g = cx.g();
        let mut holds = Term::Def(spec);
        let mut stated = crate::kernel::def_ty(&g, spec)?;
        while let Value::Pi(_, icit, dom, body, _) =
            stitchwort_core::value::force(&g, stated.clone())?
        {
            let unknown = cx.fresh_meta_of(&dom);
            let value = cx.eval(&unknown)?;
            holds = Term::app_icit(holds, unknown, icit);
            stated = body.apply(&g, value)?;
        }
        // `Effect.Always [ops] [res] [a] ?property c`.
        let property = cx.fresh_meta();
        let mut wanted = Term::Def(always);
        for implicit in [ops, res, a] {
            wanted = Term::app_icit(wanted, implicit, Icit::Implicit);
        }
        let wanted = Term::app(Term::app(wanted, property.clone()), c.clone());
        let wanted = cx.eval(&wanted)?;
        if !crate::unify::unify(&cx.u(), cx.level(), &wanted, &stated)? {
            return Ok(None);
        }
        // Every parameter of the spec must be fixed by the call.
        let (Some(holds), Some(property)) = (solved(cx, &holds)?, solved(cx, &property)?) else {
            return Ok(None);
        };
        let property = cx.eval(&property)?;
        Ok(Some(SpecFact { holds, property }))
    })
}

/// `term` with its unknowns' solutions put in; `None` if one is unsolved.
fn solved(cx: &Ctx, term: &Term) -> Result<Option<Term>> {
    match crate::unify::zonk_in(&cx.u(), cx.level(), term, &|_| false, &[]) {
        Ok(term) => Ok(Some(term)),
        Err(crate::unify::ZonkError::Unsolved(_)) => Ok(None),
        Err(crate::unify::ZonkError::Resource(e)) => Err(e.into()),
    }
}

/// Whether `body`, checked with `level` variables in scope, the last being
/// a `let`'s fact, uses the fact once what is solved is put in.
pub(crate) fn uses_fact(cx: &Ctx, level: usize, body: &Term) -> Result<bool> {
    let zonked =
        crate::unify::zonk_in(&cx.u(), level, body, &|_| true, &[]).map_err(|e| match e {
            crate::unify::ZonkError::Resource(e) => stitchwort_syntax::Diagnostic::from(e),
            crate::unify::ZonkError::Unsolved(_) => {
                unreachable!("every unsolved metavariable is kept")
            }
        })?;
    Ok(zonked.mentions(0))
}
