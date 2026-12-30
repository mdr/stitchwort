//! A clearer `E-UNIVERSE` for a proposition filled in as an implicit
//! argument of type `Type` (SW-5594): `myId h`, with `myId [a: Type] (x:
//! a): a` and `h: 1 = 1`, makes `a` the proposition `1 = 1`; so does
//! `Some h` for `Option`'s parameter, and `[h]` for `List`'s.
//!
//! Unification solves an unknown without checking its solution's sort, and
//! there is no cumulativity (docs/core.md, "Universes"): a proposition is in
//! `Prop`, never in `Type`. So the kernel refuses the term, at the nearest
//! location it has, with only the general note about `Type: Type`.
//! [`Elaborator::explain_type_argument`] runs on that refusal only, so it
//! refuses nothing the kernel accepts and costs nothing when the declaration
//! checks. It looks for the unknown that caused it and reports it where the
//! unknown was made, naming the call's parameter and the proposition.
//!
//! Checking the sort when the unknown is solved would report it earlier,
//! but an unknown's recorded type isn't always what the kernel will check
//! it against: a binder's type written `_` is recorded as a `Type` by
//! default, and `((x: _) => x) h` with a proof `h` is accepted.

use stitchwort_core::value::{apply, force, quote_as_written_shown};
use stitchwort_core::{Sort, Value, pretty};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Elaborator;

/// What [`Elaborator::explain_type_argument`] found: an unknown of type
/// `Type i`, solved with a proposition.
struct Culprit {
    unknown: usize,
    span: Span,
    /// The parameter it stands for, and its call's name with `'s` (the
    /// first word of [`stitchwort_core::globals::Meta::origin`]), where
    /// that was recorded.
    param: Option<(String, String)>,
    /// The proposition, printed, when it mentions no local variable.
    shown: Option<String>,
}

impl Elaborator {
    /// `d`, the kernel's refusal of the declaration just elaborated, as an
    /// `E-UNIVERSE` at the unknown it comes from: when `d` is a universe
    /// mismatch, and an unknown of type `Type i` made inside its location
    /// was solved with a proposition. Otherwise `d` unchanged.
    pub(crate) fn explain_type_argument(&self, d: Diagnostic) -> Diagnostic {
        if d.code != "E-UNIVERSE" {
            return d;
        }
        let Some(at) = d.labels.first().map(|l| l.span) else {
            return d;
        };
        let _op = self.kernel.machine.budget.operation(self.options.limits);
        let count = self.attempt.store.metas.borrow().len();
        // A call's own implicit first: it can name the parameter.
        let found = (0..count)
            .filter_map(|m| self.proposition_for_type(m, at).ok().flatten())
            .min_by_key(|c| c.param.is_none());
        let Some(culprit) = found else {
            return d;
        };
        // The proposition is only what an automatic proof guessed for the type
        // of a variable: what is wrong is that nothing says the type.
        let guessed = self.attempt.guessed_types.borrow();
        let guess = |m: &&usize| {
            (self.proposition_for_type(**m, at).ok().flatten())
                .is_some_and(|c| c.shown == culprit.shown)
        };
        if guessed.iter().any(|m| guess(&m)) {
            return self.unsolved_error(culprit.unknown);
        }
        let what = match &culprit.shown {
            Some(p) => format!("`{p}`, a proposition"),
            None => "a proposition".to_string(),
        };
        let label = match &culprit.param {
            Some((param, owner)) => {
                format!("{owner} implicit `{param}` must be a `Type`, but here it is {what}")
            }
            None => format!("an implicit type here must be a `Type`, but it is {what}"),
        };
        Diagnostic::error("E-UNIVERSE", "universe mismatch")
            .with_label(culprit.span, label)
            .with_note(
                "a proposition is in `Prop`, not `Type`, and the two are separate universes: \
                 a parameter declared `[a: Type]` takes types of data only, so a proof can't \
                 be passed where it wants a value of `a`",
            )
    }

    /// Unknown `m`, if its type is `Type i`, it was made inside `within`,
    /// and it is solved with a proposition.
    fn proposition_for_type(
        &self,
        m: usize,
        within: Span,
    ) -> stitchwort_core::budget::Result<Option<Culprit>> {
        let (solution, (ty, arity), param, span) = {
            let metas = self.attempt.store.metas.borrow();
            let meta = &metas[m];
            match (&meta.solution, &meta.ty) {
                (Some(s), Some(ty)) if inside(meta.span, within) => {
                    let param = meta.param.as_ref().zip(meta.origin.as_ref()).map(|(p, o)| {
                        let owner = o.split_once(' ').map_or("this call's", |(owner, _)| owner);
                        (p.to_string(), owner.to_string())
                    });
                    (s.clone(), ty.clone(), param, meta.span)
                }
                _ => return Ok(None),
            }
        };
        let g = self.ev();
        if !matches!(force(&g, ty)?, Value::Sort(Sort::Type(_))) {
            return Ok(None);
        }
        // The solution is a function of the variables in scope where the
        // unknown was made, its first `arity` arguments.
        let mut value = solution;
        for level in 0..arity {
            value = apply(&g, value, Value::var_unmarked(level))?;
        }
        if !plainly_proposition(&g, &value)? {
            return Ok(None);
        }
        // Printed as written, and only if it is closed: the names of the
        // variables in scope where the unknown was made aren't kept.
        let shown = quote_as_written_shown(&g, arity, &value)
            .ok()
            .filter(|term| !(0..arity).any(|ix| term.mentions(ix)))
            .map(|term| pretty::term(&g, &[], &term));
        Ok(Some(Culprit {
            unknown: m,
            span,
            param,
            shown,
        }))
    }
}

/// Whether `inner` lies within `outer`, in the same file.
fn inside(inner: Span, outer: Span) -> bool {
    inner.file == outer.file && outer.start <= inner.start && inner.end <= outer.end
}

/// Whether `ty` is a proposition by its form: an equation, a data type in
/// `Prop`, or a function type into one. A type variable or an unknown isn't
/// looked into.
fn plainly_proposition(
    g: &stitchwort_core::Ev,
    ty: &Value,
) -> stitchwort_core::budget::Result<bool> {
    let mut ty = ty.clone();
    loop {
        match force(g, ty)? {
            Value::Eq(..) => return Ok(true),
            Value::Data(d, _) => return Ok(g.data(d).sort() == Sort::Prop),
            Value::Pi(_, _, _, cod, _) => ty = cod.apply(g, Value::dummy_var())?,
            _ => return Ok(false),
        }
    }
}
