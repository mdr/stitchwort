//! The row eliminators at the pure row, computed without their case trees
//! (SW-7230).
//!
//! A pure use of an effect-polymorphic definition (`xs.map f` with a pure
//! `f`) sequences through `Effect.bindDv Total Empty c k`, which unfolds to
//! `bindIn Empty c k`, which unfolds to `k c`; and it ends each step in
//! `doneD Total Empty v`, which unfolds to `doneIn Empty v`, which is `v`.
//! Run by their case trees, that is four definitions unfolded per step
//! where hand-written recursion unfolds none. At the pure row the evaluator
//! takes each of these calls straight to what its case tree computes there
//! (`value::row_shortcut`, where the case tree would run): `bindDv Total Empty c k` and `bindIn Empty c k` to `k c`,
//! `doneD Total Empty v` and `doneIn Empty v` to `v`. Nothing else changes:
//! the value is the one the case tree gives, a call kept folded while
//! gluing stays folded, and a call at any other row, or whose row or
//! divergence isn't yet a constructor, runs its case tree as before.
//!
//! The shortcut is only right for the definitions it was written for, so
//! each is pinned by its content hash ([`crate::pins`]), which covers its
//! body and the case trees it reaches (`bindDv`'s covers `bindIn`'s), and
//! registered only once its pin and its arity check ([`register`]).

use stitchwort_syntax::{Diagnostic, Span};

use crate::globals::Kernel;
use crate::machine::in_kernel_modes;
use crate::registry::Builtin;
use crate::term::{DataId, DefId};

/// The built-in definitions with a shortcut, by [`Builtin`].
pub const DEFS: [Builtin; 4] = [
    Builtin::BindIn,
    Builtin::BindDv,
    Builtin::DoneIn,
    Builtin::DoneD,
];

/// Where a row eliminator's arguments are, and the constructors that make
/// a call of it pure: its arguments' positions from its registry shape
/// (checked when it is bound, `registry::check_shape`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowShortcut {
    /// Its arity: the shape's binders, and its body's lambdas.
    pub arity: usize,
    /// The divergence argument, which must be `Total`, if it takes one.
    pub div: Option<(usize, (DataId, usize))>,
    /// The row argument, which must be `Empty`.
    pub row: (usize, (DataId, usize)),
    /// The computation (`bindIn`, `bindDv`) or value (`doneIn`, `doneD`).
    pub value: usize,
    /// The continuation, applied to `value`, for a bind.
    pub next: Option<usize>,
}

/// The argument positions of `b`'s shortcut: arity, divergence, row,
/// value, continuation.
fn positions(b: Builtin) -> (usize, Option<usize>, usize, usize, Option<usize>) {
    match b {
        // `[a] [b] row comp next`
        Builtin::BindIn => (5, None, 2, 3, Some(4)),
        // `[a] [b] d row comp next`
        Builtin::BindDv => (6, Some(2), 3, 4, Some(5)),
        // `[a] row x`
        Builtin::DoneIn => (3, None, 1, 2, None),
        // `[a] d row x`
        Builtin::DoneD => (4, Some(1), 2, 3, None),
        _ => unreachable!("only the row eliminators in DEFS"),
    }
}

/// Gives definition `id`, bound as `b`, its shortcut, after checking its
/// content hash against the pinned one and its arity against the shape.
/// Does nothing for a `b` not in [`DEFS`]. `Effects` and `Divergence` (for
/// the ones that take a divergence) must be bound first, as they are: the
/// definitions' types mention them.
pub fn register(g: &mut Kernel, id: DefId, b: Builtin) -> Result<(), Diagnostic> {
    if !DEFS.contains(&b) {
        return Ok(());
    }
    in_kernel_modes(g, |g| {
        let span = g.def(id).span;
        if g.def(id).assumption().is_some() || g.def(id).stated() {
            return Err(refused(span, b, "it has no body to compute"));
        }
        crate::pins::check_def(&g.ev(), id, b)?;
        let (arity, div, row, value, next) = positions(b);
        if g.def(id).arity != arity {
            return Err(refused(span, b, "its arity isn't its shape's"));
        }
        let registry = g.env.registry();
        let Some(empty) = registry.ctor(Builtin::RowEmpty) else {
            return Err(refused(span, b, "`Effects` isn't bound"));
        };
        let div = match div {
            None => None,
            Some(at) => match registry.ctor(Builtin::DivTotal) {
                Some(total) => Some((at, total)),
                None => return Err(refused(span, b, "`Divergence` isn't bound")),
            },
        };
        let shortcut = RowShortcut {
            arity,
            div,
            row: (row, empty),
            value,
            next,
        };
        g.env.builtins_mut().row_shortcuts.push((id, shortcut));
        Ok(())
    })
}

fn refused(span: Span, b: Builtin, why: &str) -> Diagnostic {
    Diagnostic::error(
        "E-BUILTIN",
        format!(
            "the library's `{}` can't have the evaluator's pure-row shortcut: {why}",
            b.name()
        ),
    )
    .with_label(span, "declared here")
}
