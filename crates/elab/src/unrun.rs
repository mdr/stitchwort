//! The calls that a checked body makes and leaves unrun.
//!
//! Where a computation isn't expected, a call that performs is an error in most
//! places, but not where whether it performs shows only once it is elaborated
//! (`(if quick then f else g) 4`): the value of a `let`, or of a line, is then
//! the computation, which nothing runs. In a function that may perform the same,
//! the call runs. So what has no written type to say what it may perform is
//! looked over for these: the body of a `test` ([`crate::test_body`]), and an
//! expression typed in ([`Elaborator::runs_what_it_calls`]).

use stitchwort_core::globals::KernelMark;
use stitchwort_core::value::eval;
use stitchwort_core::{Name, Term, Value};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Span};

use crate::cases_followed::Ways;
use crate::check::{Ctx, Result};
use crate::effects::{self, Label, Row};
use crate::{Elaborator, trace};

/// A `let`, or a line, whose value is a computation that nothing there runs.
pub(crate) struct Unrun {
    name: Name,
    at: Option<Span>,
    /// What running it performs.
    pub(crate) row: Row,
    /// How many variables it is in the scope of.
    depth: usize,
}

impl Unrun {
    /// The abilities it performs whose arguments use none of the variables
    /// around it.
    fn closed_labels(&self, cx: &Ctx) -> Result<Vec<Label>> {
        let mut closed = Vec::new();
        for label in &self.row.labels {
            let mut uses_scope = false;
            for arg in &label.args {
                let arg = crate::check::quote_internal(&cx.g(), self.depth, arg)?;
                uses_scope |= (arg.subterms())
                    .any(|(part, depth)| matches!(part, Term::Var(ix) if *ix >= depth));
            }
            if !uses_scope {
                closed.push(label.clone());
            }
        }
        Ok(closed)
    }
}

/// Whether a check that leaves `after` unrun runs one of `before`, which another
/// check left.
pub(crate) fn runs_more(after: &[Unrun], before: &[Unrun]) -> bool {
    before.iter().any(|unrun| left_out_of(after, unrun))
}

fn left_out_of(after: &[Unrun], unrun: &Unrun) -> bool {
    !(after.iter()).any(|here| (&here.name, here.at) == (&unrun.name, unrun.at))
}

/// The computations bound by a `let`, or on a line, in `body` and in the
/// `match`es lifted from it, which were declared since `start`. Not those in a
/// proof lifted from it, as nothing runs a proof.
pub(crate) fn unrun(
    e: &Elaborator,
    body: &Term,
    start: &KernelMark,
    span: Span,
) -> Result<Vec<Unrun>> {
    let lifted: Vec<_> = (e.kernel.env.defs()[start.defs()..].iter())
        .filter_map(|def| def.computing_body().cloned())
        .collect();
    let cx = Ctx::new(e, span);
    let mut found = Vec::new();
    for term in std::iter::once(body).chain(lifted.iter().map(|body| &**body)) {
        for (term, depth) in term.subterms() {
            let Term::Let(name, ty, value, ..) = term else {
                continue;
            };
            let scope: Vec<Value> = (0..depth).map(Value::var_unmarked).collect();
            let ty = eval(&cx.g(), &scope, ty)?;
            let Some((row, _)) = effects::comp_parts_at(&cx, depth, &ty)? else {
                continue;
            };
            found.push(Unrun {
                name: name.clone(),
                at: match &**value {
                    Term::Loc(at, _) => Some(*at),
                    _ => None,
                },
                row,
                depth,
            });
        }
    }
    Ok(found)
}

impl Elaborator {
    /// Refuses the expression `expr` typed in, whose term is `term`, if it leaves
    /// a call unrun that a function which may perform the same runs (SW-9317).
    /// The error is that of a call which shows from the start that it performs:
    /// nothing runs what an expression typed in performs.
    ///
    /// It costs a walk over the term, and where that finds a computation, a
    /// second check of `expr`, of which nothing is kept.
    pub(crate) fn runs_what_it_calls(
        &mut self,
        expr: &Expr,
        term: &Term,
        key: &str,
        start: &KernelMark,
    ) -> Result<()> {
        let span = expr.span();
        let unrun_here = unrun(self, term, start, span)?;
        let mut row = Row {
            labels: Vec::new(),
            tail: None,
            partial: unrun_here.iter().any(|u| u.row.partial),
            div: None,
        };
        for found in &unrun_here {
            for label in found.closed_labels(&Ctx::new(self, span))? {
                if row.position(label.ability).is_none() {
                    row.labels.push(label);
                }
            }
        }
        if row.labels.is_empty() && !row.partial {
            return Ok(());
        }
        let before = self.before_body(Ways::default());
        let again = self.kernel.mark();
        let checked = self
            .input_term(expr, &format!("{key} run"), Some(&row))
            .and_then(|term| unrun(self, &term, &again, span));
        self.forget_check(&before.before);
        self.keep_nothing_since(again);
        self.forget_failed_run();
        self.clear_metas();
        let left = match checked {
            Ok(left) => left,
            // That a call isn't run isn't known then.
            Err(e) => {
                trace::error_dropped(&e, "an expression checked as one that performs");
                return Ok(());
            }
        };
        let ran = unrun_here.iter().find(|unrun| {
            left_out_of(&left, unrun) && (unrun.row.partial || !unrun.row.labels.is_empty())
        });
        match ran {
            Some(ran) => Err(self.performs_where_typed(ran, ran.at.unwrap_or(span))?),
            None => Ok(()),
        }
    }

    fn performs_where_typed(&self, ran: &Unrun, at: Span) -> Result<Diagnostic> {
        let cx = Ctx::new(self, at);
        Ok(match ran.closed_labels(&cx)?.first() {
            Some(label) => effects::performs_in_pure(&cx, label),
            None => effects::partial_in_pure(&cx),
        })
    }
}
