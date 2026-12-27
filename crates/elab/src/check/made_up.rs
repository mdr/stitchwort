//! Expected types that nobody wrote. A `match` or an `if` of which no type is
//! expected takes the type of one of its branches, and the others are checked
//! against it. An error in one of those is about that type, but a note that
//! says how to prove it would take a type for wanted that the other branch may
//! have got wrong (SW-8794).
//!
//! An element of a list literal is checked in the same way against the type of
//! one before it, but no such note is about one: a proof isn't an element.

use super::*;

/// While this lives, the type it was made for is one of the made-up ones.
pub(crate) struct MadeUp<'e>(&'e Elaborator);

impl Drop for MadeUp<'_> {
    fn drop(&mut self) {
        self.0.decl.made_up_types.borrow_mut().pop();
    }
}

/// Until what is given back is dropped, `ty` is a made-up type.
#[inline(never)]
pub(crate) fn begin<'e>(cx: &Ctx<'e>, ty: &Value) -> MadeUp<'e> {
    cx.e.decl.made_up_types.borrow_mut().push(ty.clone());
    MadeUp(cx.e)
}

/// [`begin`], if nothing is known of `ty` yet, so that a branch will say it.
#[inline(never)]
pub(crate) fn where_open<'e>(cx: &Ctx<'e>, ty: &Value) -> Option<MadeUp<'e>> {
    matches!(crate::type_open(cx, ty), Ok(true)).then(|| begin(cx, ty))
}

/// Whether `expected` is a made-up type. For an error's notes: it compares the
/// two within steps of its own, and leaves nothing solved.
#[inline(never)]
pub(super) fn is(cx: &mut Ctx, expected: &Value) -> bool {
    let types = cx.e.decl.made_up_types.borrow().clone();
    if types.is_empty() {
        return false;
    }
    let elaborator = cx.e;
    let snapshot = crate::undo::Snapshot::take(cx);
    let budget = &elaborator.kernel.machine.budget;
    let found = budget.aside(crate::assume::side_limits(), || {
        (types.iter().rev()).any(|ty| matches!(crate::undo::unify(cx, ty, expected), Ok(true)))
    });
    snapshot.restore(cx);
    crate::undo::recovered(cx);
    found
}
