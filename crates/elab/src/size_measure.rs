//! A member of a list inside a value is smaller than the value, whatever has
//! been computed of the value's size: what `auto` (`auto.rs`, `from_facts`)
//! gives `arithmetic` for a goal such as `T.size y < measure` under
//! `decreasing T.size x`, where `y` is in a list `ys` of `x`'s.
//!
//! A pattern takes the measure apart as far as the pattern goes. For `type
//! Node = { next: Option Node, kids: List Node }` the size of `{ next, kids }`
//! is `Succ (size of next + size of kids)`, of `{ next = None, kids }` it is
//! `Succ (1 + size of kids)`, and where a list is inside something else
//! (`Some parts`, an array's `toList`) there is a `Succ` for that too. What
//! stays the same is that the list's own size, `T.%m{m}%size ys`, is one of the
//! terms added up. So the fact that does for all of them is
//! `T.%m{m}%sizeMem` (`derive_induct.rs`): the member is smaller than the list.

use stitchwort_core::value::{Head, force};
use stitchwort_core::{DataId, DefId, Term, Value};
use stitchwort_syntax::Diagnostic;

use crate::check::Ctx;
use crate::undo::transaction;
use crate::{Elaborator, Global};

type Result<T> = std::result::Result<T, Diagnostic>;

/// The facts `T.size y < T.%m{m}%size ys`, each a proof with its type, for a
/// proof `member` that `y` is in the list `ys` of `t`s, whose type is
/// `member_ty`.
pub(crate) fn facts(
    cx: &mut Ctx,
    t: DataId,
    member: &Term,
    member_ty: &Value,
) -> Result<Vec<(Term, Value)>> {
    let mut facts = Vec::new();
    for lemma in member_lemmas(cx.e, t) {
        facts.extend(transaction(cx, |cx| applied(cx, lemma, member, member_ty))?);
    }
    Ok(facts)
}

/// The lemmas `T.%m{m}%sizeMem` of `t`: one for each container in it that is
/// a list of `t` itself. Without one there is no measure for a recursion on
/// the members.
pub(crate) fn member_lemmas(e: &Elaborator, t: DataId) -> Vec<DefId> {
    let key = e.data_key(t);
    let generated = |member: String| match e.scope.get(&Elaborator::member_key(&key, &member)) {
        Some((Global::Def(id), _)) => Some(id),
        _ => None,
    };
    (1..)
        .take_while(|m| {
            // A container that needs no size still has its induction.
            let made = |what: &str| generated(format!("%m{m}%{what}")).is_some();
            made("size") || made("induct")
        })
        .filter_map(|m| generated(format!("%m{m}%sizeMem")))
        .collect()
}

/// `lemma` applied to unknowns and, last, to `member`, with what that proves,
/// if the membership's type says what the unknowns are.
fn applied(
    cx: &mut Ctx,
    lemma: DefId,
    member: &Term,
    member_ty: &Value,
) -> Result<Option<(Term, Value)>> {
    let g = cx.g();
    let mut icits = Vec::new();
    let mut declared = g.def(lemma).ty().strip_loc();
    while let Term::Pi(_, icit, _, cod, _) = declared {
        icits.push(*icit);
        declared = cod.strip_loc();
    }
    let Some(last) = icits.pop() else {
        return Ok(None);
    };
    let mut unknowns = Vec::new();
    let mut term = Term::Def(lemma);
    let mut ty = g.def(lemma).ty_value().clone();
    for icit in icits {
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
            return Ok(None);
        };
        let unknown = cx.fresh_meta_of(&dom);
        let value = cx.eval(&unknown)?;
        unknowns.push(value.clone());
        ty = cod.apply(&g, value)?;
        term = Term::app_icit(term, unknown, icit);
    }
    let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
        return Ok(None);
    };
    if !cx.unify(&dom, member_ty)? {
        return Ok(None);
    }
    for unknown in unknowns {
        if matches!(force(&g, unknown)?, Value::Neutral(Head::Meta(_), _)) {
            return Ok(None);
        }
    }
    let term = Term::app_icit(term, member.clone(), last);
    Ok(Some((term, cod.apply(&g, cx.eval(member)?)?)))
}
