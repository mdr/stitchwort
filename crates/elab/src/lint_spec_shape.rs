//! `L-SPEC-SHAPE`: a theorem named `fSpec`, for a function `f` with effects,
//! whose statement isn't `Effect.Always … (f …)`. A `let` running a call of
//! `f` looks up `fSpec` for its fact (`let_facts.rs`, `spec_of`) and skips
//! one that doesn't fit, so the author would see an unrelated error where
//! the fact was expected; this says so at the theorem instead.
//!
//! The statement is read as the checker holds it: past its parameters, an
//! `Effect.Always` or `Effect.AlwaysIn` whose last argument, the
//! computation, is a call of `f`. Only a function whose result is a
//! computation with abilities counts, since only a `let` in such a row
//! looks for a spec. Libraries are not linted unless asked (`lints_on`).

use stitchwort_core::value::force;
use stitchwort_core::{DefId, Term, Value};
use stitchwort_syntax::Diagnostic;

use crate::check::Ctx;
use crate::lint::{SPEC_SHAPE, Site};
use crate::{Elaborator, Global};

impl Elaborator {
    pub(crate) fn spec_shape(&self, site: &Site) -> Vec<Diagnostic> {
        let (true, Some(name), Some(span)) = (site.theorem, site.name, site.name_span) else {
            return Vec::new();
        };
        let Some(base) = name.strip_suffix("Spec").filter(|b| !b.is_empty()) else {
            return Vec::new();
        };
        let (Some((Global::Def(spec), _)), Some((Global::Def(f), _))) =
            (self.named(name), self.named(base))
        else {
            return Vec::new();
        };
        let (spec, f) = (*spec, *f);
        let cx = Ctx::new(self, span);
        if !has_abilities(&cx, f) || states_call(&cx, spec, f) {
            return Vec::new();
        }
        vec![
            Diagnostic::warning(
                SPEC_SHAPE,
                format!(
                    "`{name}` is named like a spec for `{base}`, but its statement isn't \
                     `Effect.Always … ({base} …)`"
                ),
            )
            .with_label(span, format!("no `let` running `{base}` will use this"))
            .with_note(format!(
                "a `let` running `{base}` uses a theorem named `{name}` for a fact, but only \
                 one that states `Effect.Always P ({base} …)`; rename it or restate it"
            )),
        ]
    }
}

/// Whether `f`'s type, past its parameters, is a computation whose row has an
/// ability.
fn has_abilities(cx: &Ctx, f: DefId) -> bool {
    let Ok(mut ty) = crate::kernel::def_ty(&cx.g(), f) else {
        return false;
    };
    let mut level = cx.level();
    loop {
        if let Ok(Some((row, _))) = crate::effects::comp_parts_at(cx, level, &ty) {
            return !row.labels.is_empty();
        }
        let Ok(Value::Pi(_, _, _, cod, binder)) = force(&cx.g(), ty) else {
            return false;
        };
        let Ok(next) = cod.open(&cx.g(), level, binder) else {
            return false;
        };
        ty = next;
        level += 1;
    }
}

/// Whether `spec`'s statement is `Always`/`AlwaysIn` of a call of `f`.
fn states_call(cx: &Ctx, spec: DefId, f: DefId) -> bool {
    let g = cx.g();
    let mut ty = g.def(spec).ty().strip_loc();
    while let Term::Pi(_, _, _, cod, _) = ty {
        ty = cod.strip_loc();
    }
    let (head, args) = ty.spine();
    let is_always = match head {
        Term::Def(id) => ["Std.Effect.Always", "Std.Effect.AlwaysIn"]
            .iter()
            .any(|n| matches!(cx.e.scope.get(n), Some((Global::Def(d), _)) if d == *id)),
        _ => false,
    };
    is_always
        && args
            .last()
            .is_some_and(|c| matches!(c.spine().0, Term::Def(d) if *d == f))
}
