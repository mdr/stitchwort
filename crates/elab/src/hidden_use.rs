//! The note on a use of a short name whose type is another than the one
//! expected, where the name hides another definition that has it (SW-4037):
//! after `import Lexer (..)` and `import Parse (stop)`, `stop` is
//! `Parse.stop`, and the one meant may be `Lexer.stop`.
//!
//! An argument of the wrong type says so without a look at the types
//! ([`Elaborator::hidden_by`]): what the other takes isn't asked there.
//!
//! [`Elaborator::hidden_by`]: crate::Elaborator::hidden_by

use stitchwort_core::value::force;
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::{Diagnostic, Span, recorded_sources};

use crate::Global;
use crate::check::Ctx;
use crate::scope::{hides_text, short};

/// `error`, that `term` hasn't the type `expected`, with the note if `term` is
/// a definition, or a call of one, whose short name hides definitions that
/// would give one of that type: the note names only those.
#[inline(never)]
pub(crate) fn noted(cx: &mut Ctx, term: &Term, expected: &Value, error: Diagnostic) -> Diagnostic {
    let (Term::Def(id), args) = term.spine_icit() else {
        return error;
    };
    let explicit = (args.iter())
        .filter(|(_, icit)| *icit == Icit::Explicit)
        .count();
    let e = cx.e;
    let own = e.def_key(*id);
    let written = short(&own);
    let Some((key, mut hidden)) = e.hidden_definitions(written) else {
        return error;
    };
    if !matches!(e.scope.get(key), Some((Global::Def(found), _)) if found == *id) {
        return error;
    }
    if !starts_with(cx.span, written) {
        return error;
    }
    hidden.retain(|(_, other)| would_fit(cx, other, explicit, expected));
    match hidden.is_empty() {
        true => error,
        false => error.with_note(hides_text(written, key, &hidden)),
    }
}

/// Whether the program has the name `written` at the start of `at`, and not
/// `Parse.stop` for `stop`. No if the program's text isn't kept
/// (`stitchwort_syntax::record_sources`): the note would be wrong of a name
/// written in full.
fn starts_with(at: Span, written: &str) -> bool {
    let sources = recorded_sources();
    let Some(file) = sources.file(at.file) else {
        return false;
    };
    (file.text.get(at.start as usize..))
        .map(|text| text.trim_start_matches('('))
        .and_then(|text| text.strip_prefix(written))
        .is_some_and(|rest| {
            !rest.starts_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.'))
        })
}

/// Whether the definition with the key `other`, given `explicit` arguments of
/// the types it takes, has the type `expected`. Running out is a no.
fn would_fit(cx: &mut Ctx, other: &str, explicit: usize, expected: &Value) -> bool {
    let Some((Global::Def(id), _)) = cx.e.scope.get(other) else {
        return false;
    };
    let fits = crate::undo::for_a_hint(cx, |cx| {
        let before = crate::undo::Snapshot::take(cx);
        let fits = result_fits(cx, id, explicit, expected);
        before.restore(cx);
        fits
    });
    matches!(fits, Ok(Some(true)))
}

/// [`would_fit`], leaving the unknowns it made and what they were found to be.
fn result_fits(
    cx: &mut Ctx,
    id: stitchwort_core::DefId,
    explicit: usize,
    expected: &Value,
) -> crate::Result<bool> {
    let mut ty = crate::kernel::def_ty(&cx.g(), id)?;
    let mut left = explicit;
    while let Value::Pi(_, icit, dom, cod, _) = force(&cx.g(), ty.clone())?
        && (icit.is_implicit() || left > 0)
    {
        left -= usize::from(!icit.is_implicit());
        let argument = cx.fresh_meta_of(&dom);
        ty = cod.apply(&cx.g(), cx.eval(&argument)?)?;
    }
    Ok(left == 0 && cx.unify(&ty, expected)?)
}
