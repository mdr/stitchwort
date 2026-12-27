//! Errors that running a computation can't avoid (SW-8704).
//!
//! In a declaration's second check, a call that can't be judged before it is
//! elaborated is tried as plain code and, where that fails, run
//! ([`crate::effects::unsure`]). Its parts are tried both ways too, so an
//! error under `n` such calls was found at least 2ⁿ times: `xs.nope` with six
//! more calls after it, or in the arguments of three. The run is of no use
//! where the error is the same whatever runs, and then it isn't tried.
//!
//! **Which errors.** Those about the receiver of a dot call. A receiver is
//! inferred with nothing expected of it, in the plain way and in the run, so
//! what it gives depends on itself and on the variables it mentions. If it
//! performs nothing, it is elaborated as written in both, and so gives in both
//! - the error it fails with, or
//! - its type, and with it the error that the type has no such member.
//!
//! The second holds of a receiver that performs only by calls in bare rows
//! too (`xs.map f`), when they turned out plain: what a run of it gives is of
//! the type it has, unless a computation left as written is in there.
//!
//! **Where.** The two ways of an expression start in one context and one state
//! of the unknowns. A variable bound inside the expression may have another
//! type in the run (`y` in `let y := f x`, where `f x` can't be judged), and so
//! may one of outside whose type held an unknown that the expression solved. So
//! an error is kept with how much of the context it depends on, and with how
//! many of the solutions ([`Unavoidable`]): it can't be avoided at an expression
//! which has all that before it.
//!
//! Some errors are kept and given again in a later try
//! ([`crate::known_arms`]), where the solutions counted may be others. So the
//! receivers are numbered as they are looked at, and an expression heeds only
//! an error about one looked at since it began: until it ends, nothing undoes
//! the solutions made before it.
//!
//! A queued check ([`crate::queue`]) runs in the context it was made in, and
//! its error goes out through whatever is elaborated then, whose variables
//! aren't those. So its error counts as avoidable everywhere
//! ([`Unavoidable::NOWHERE`]).
//!
//! **Not one with a helper to come.** A `match` or a local definition is a
//! constant that doesn't compute until its helper is admitted, after the
//! attempt at the body has failed (`Elaborator::local_retries`). A receiver
//! that holds one can fail for that alone, and be right in the next attempt.
//! There is a next one only if the helper's draft is still there, and undoing
//! the plain way drops it: the run is what drafts it again. So the error of
//! such a receiver isn't marked.
//!
//! Only in the second check. In the first nothing is run for a call that can't
//! be judged, and an error found outside both is reported as it is, where the
//! run's may be the one to report.

use stitchwort_core::{Term, Value};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Unavoidable};

use crate::check::{Ctx, Result};
use crate::effects;
use crate::further::Check;

/// What there was before the receiver of a dot call was elaborated.
pub(crate) struct Receiver {
    /// Whether it performs nothing.
    plain: bool,
    /// Whether it performs nothing but by calls in bare rows.
    bare: bool,
    metas: usize,
    drafts: usize,
    all: Unavoidable,
}

/// Looks at the receiver `recv` before it is elaborated. `None` where its
/// errors aren't to be marked.
pub(crate) fn receiver(cx: &Ctx, recv: &Expr) -> Result<Option<Receiver>> {
    if cx.e.decl.further.check() != Check::Second {
        return Ok(None);
    }
    let plain = !effects::may_perform(cx, recv)?;
    let mark = cx.e.attempt.mark();
    let number = &cx.e.decl.further.receivers;
    number.set(number.get() + 1);
    Ok(Some(Receiver {
        plain,
        bare: plain || effects::performs_in_bare_rows_alone(cx, recv)?,
        metas: mark.metas(),
        drafts: mark.drafts(),
        all: Unavoidable {
            levels: cx.level(),
            solutions: mark.trail(),
            receiver: number.get(),
        },
    }))
}

impl Receiver {
    /// Whether no helper is to come of the receiver, `recv`: neither of
    /// what is written there, nor of a proof found for it.
    fn whole(&self, cx: &Ctx, recv: &Expr) -> bool {
        cx.e.attempt.drafts.borrow().len() == self.drafts
            && !crate::numbers::contains(recv, |e| !drafts_nothing(e))
    }

    /// `e`, the error the receiver, `recv`, failed with.
    pub(crate) fn failed(&self, cx: &Ctx, recv: &Expr, e: Diagnostic) -> Diagnostic {
        if self.plain && e.unavoidable().is_none() && self.whole(cx, recv) {
            e.with_unavoidable(self.all)
        } else {
            e
        }
    }

    /// `e`, the error that the receiver, `recv`, elaborated to `term` of type
    /// `ty`, has no such member.
    pub(crate) fn lacks_member(
        &self,
        cx: &Ctx,
        recv: &Expr,
        term: &Term,
        ty: &Value,
        e: Diagnostic,
    ) -> Result<Diagnostic> {
        let same = self.plain || (self.bare && !effects::holds_computation(cx, ty)?);
        // `term` is of the context the receiver was elaborated in.
        if !same
            || e.unavoidable().is_some()
            || cx.level() != self.all.levels
            || !self.whole(cx, recv)
        {
            return Ok(e);
        }
        let needs = self.needs(cx, term).unwrap_or(self.all);
        Ok(e.with_unavoidable(needs))
    }

    /// What `term` depends on: the variables it mentions, and the solutions
    /// their types and values hold. `None` if an unknown among those has no
    /// solution yet.
    fn needs(&self, cx: &Ctx, term: &Term) -> Option<Unavoidable> {
        let level = cx.level();
        let mut mentioned = Vec::new();
        for (t, binders) in term.subterms() {
            match t {
                Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) if *i >= binders => {
                    mentioned.push(level.checked_sub(1 + *i - binders)?);
                }
                Term::Meta(m) if *m < self.metas => return None,
                _ => {}
            }
        }
        mentioned.sort_unstable();
        mentioned.dedup();
        let mut unknowns = Vec::new();
        for &at in &mentioned {
            for value in [&cx.types[at], &cx.env[at]] {
                for (m, solution) in crate::check::unknowns_in(cx, value)? {
                    solution?;
                    unknowns.push(m);
                }
            }
        }
        let trail = cx.metas().meta_trail.borrow();
        let last = trail.iter().rposition(|(m, _)| unknowns.contains(m));
        Some(Unavoidable {
            levels: mentioned.last().map_or(0, |at| at + 1),
            solutions: last.map_or(0, |at| at + 1),
            receiver: self.all.receiver,
        })
    }
}

/// Whether no helper is drafted for `e` itself, by its form alone: not for a
/// `match`, a local definition, a handler or a tactic, nor one not listed.
fn drafts_nothing(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Num(..)
            | Expr::Float(..)
            | Expr::Var(_)
            | Expr::Str(..)
            | Expr::Char(..)
            | Expr::Unit(_)
            | Expr::App(..)
            | Expr::Binary(..)
            | Expr::Pipe(..)
            | Expr::Tuple(..)
            | Expr::Neg(..)
            | Expr::Bracketed(..)
            | Expr::Interpolated(..)
            | Expr::NamedArg(..)
            | Expr::Field(..)
            | Expr::Lam(..)
            | Expr::TypedLam(..)
            | Expr::If { .. }
            | Expr::Ann(..)
            | Expr::List(..)
            | Expr::Spread(..)
            | Expr::Record { .. }
            | Expr::CtorFields { .. }
            | Expr::Let { .. }
    )
}

/// Whether `e`, which the plain way of an expression gave, is what its run
/// would give too. The plain way began at `began`, and `cx` is as it was then.
pub(crate) fn unavoidable(cx: &Ctx, began: Began, e: &Diagnostic) -> bool {
    e.unavoidable().is_some_and(|needs| {
        needs.receiver > began.receivers
            && needs.levels <= cx.level()
            && needs.solutions <= began.solutions
    })
}

/// How many solutions there were, and receivers looked at, when a way of an
/// expression began.
#[derive(Clone, Copy)]
pub(crate) struct Began {
    solutions: usize,
    receivers: usize,
}

impl Began {
    pub(crate) fn now(cx: &Ctx) -> Began {
        Began {
            solutions: cx.e.attempt.mark().trail(),
            receivers: cx.e.decl.further.receivers.get(),
        }
    }
}
