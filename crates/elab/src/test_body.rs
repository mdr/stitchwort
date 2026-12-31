//! How the body of a `test` is checked.
//!
//! A test is a `Bool`, or a decided proposition. It may also fail or give up
//! (D4044, D4045), or run partial code (D1183), with nothing written to say so.
//! So there are up to four ways to check it ([`Way`]):
//!
//! - as a `Bool`, so that a test that performs nothing keeps its term and hash;
//! - as `Std.Fail.testOutcome (u => body)`, a `Result Bool Text` whose `Err` is
//!   why it stopped: data every runner computes as it computes a `Bool`;
//! - as a partial computation of either, a `Delay`: a runtime check, which only
//!   `stitchwort test` runs, stepping it as `stitchwort run` steps a partial
//!   `main`.
//!
//! **A call runs where it does in a function of type `{Fail} Bool`**
//! (SW-9309). Checked as a `Bool`, a call that performs is an error in most
//! places, but not where whether it performs shows only once it is elaborated
//! (`(if quick then f else g) 4`): the value of a `let`, or a line, is then the
//! computation, which nothing runs. So the first way that is accepted is taken
//! only if it leaves nothing unrun ([`Checked::unrun`]) that another way runs.
//! And whatever the error of a way is, the next is tried: that the call wasn't
//! run may show as an error of another kind, such as a mismatch with the type
//! that a `let` is given.
//!
//! In each way the body has the checks that a definition's has, with the last
//! check of one that failed for good ([`crate::last_check`]).
//!
//! **What it costs.** Nothing for a test accepted as a `Bool` with nothing
//! unrun. A test that fails is checked in two ways, unless its error is one that
//! no other way avoids.

use stitchwort_core::globals::KernelMark;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::eval;
use stitchwort_core::{Name, Term, Value};
use stitchwort_syntax::ast::{self, Expr};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::cases_followed::{BodyBefore, Ways};
use crate::check::{self, Ctx, Result};
use crate::{
    Elaborator, Probe, SidesCapture, effects, logic, probe, retries, test_outcome_call, undo,
};

/// What a test's body is checked as performing.
#[derive(Clone, Copy, Default)]
struct Way {
    /// `Fail` and `Abort`.
    fallible: bool,
    partial: bool,
}

/// A test to check.
struct Body<'a> {
    expr: &'a Expr,
    span: Span,
    label: &'a str,
    shown: ast::Name,
}

/// A test's body, checked.
pub(crate) struct Checked {
    pub(crate) body: Term,
    pub(crate) probe: Probe,
    pub(crate) ty: Term,
    unrun: Vec<Unrun>,
}

/// A `let`, or a line, whose value is a computation that nothing there runs.
struct Unrun {
    name: Name,
    at: Option<Span>,
    /// What running it performs.
    way: Way,
}

impl Way {
    /// This way with what running `unrun` performs, if that is more.
    fn running(self, unrun: &[Unrun]) -> Option<Way> {
        let fallible = self.fallible || unrun.iter().any(|u| u.way.fallible);
        let partial = self.partial || unrun.iter().any(|u| u.way.partial);
        (fallible != self.fallible || partial != self.partial).then_some(Way { fallible, partial })
    }

    /// Whether `error` says that the body performs what this way doesn't allow
    /// and another does.
    fn is_short_of(self, error: &Diagnostic) -> bool {
        (error.kind == Kind::Partial && !self.partial)
            || (error.kind == Kind::Ability && !self.fallible)
    }

    /// The way to try after this one failed with `error`.
    fn after(self, error: &Diagnostic) -> Option<Way> {
        if error.kind == Kind::Partial && !self.partial {
            return Some(Way {
                partial: true,
                ..self
            });
        }
        (!self.fallible).then_some(Way {
            fallible: true,
            ..self
        })
    }
}

impl Checked {
    /// Whether this runs something that `before` leaves unrun.
    fn runs_more(&self, before: &Checked) -> bool {
        (before.unrun.iter())
            .any(|u| !(self.unrun.iter()).any(|here| (&here.name, here.at) == (&u.name, u.at)))
    }
}

/// Whether `second`, the error of another way to check a test, is to be told,
/// and not `first`: that something performs what no test may, or an error
/// somewhere else, so that `first` was only that a call wasn't run.
fn says_more(first: &Diagnostic, second: &Diagnostic) -> bool {
    !second.is_resource()
        && (second.kind == Kind::Ability
            || first.told_if_run()
            || first.primary_span() != second.primary_span())
}

impl Elaborator {
    /// Checks the body `expr` of the test at `span`, whose declaration is
    /// called `label` ([the module](self)).
    pub(crate) fn test_body(&mut self, label: &str, expr: &Expr, span: Span) -> Result<Checked> {
        let shown = ast::Name {
            text: label.to_string(),
            span,
        };
        let body = Body {
            expr,
            span,
            label,
            shown,
        };
        let checked = self.test_checked(&body, Way::default());
        self.decl.cases_followed.no_more_looks();
        self.decl.last_check.begin(true);
        checked.map_err(retries::told_alone)
    }

    // Depth: each call inside another allows more than it, and there are two
    // things to allow.
    fn test_checked(&mut self, body: &Body, way: Way) -> Result<Checked> {
        self.decl.local_helpers.clear();
        self.decl.preadmitted.borrow_mut().clear();
        let start = self.kernel.mark();
        let before = self.before_body(Ways::default());
        let first = match self.test_in_way(body, way, &before, &start) {
            Ok(checked) => match way.running(&checked.unrun) {
                Some(more) => {
                    return self.test_running_more(body, way, more, checked, before, start);
                }
                None => return Ok(checked),
            },
            Err(e) => e,
        };
        self.keep_nothing_since(start.clone());
        if undo::fatal(&first) {
            return Err(first);
        }
        let Some(next) = way.after(&first) else {
            return Err(match first.kind {
                Kind::Ability => effects::not_allowed_in_test(retries::told_alone(first)),
                _ => first,
            });
        };
        if way.is_short_of(&first) {
            self.forget_check(&before.before);
            self.forget_failed_run();
            self.load_for_test(next)?;
            return self.test_checked(body, next);
        }
        // A `?` in it is told as it is; and nothing else is to be tried where
        // the error is one that no way avoids.
        if first.is_certain() || first.kind == Kind::OpenGoal || self.pending_goals() > 0 {
            return Err(first);
        }
        let limits = self.kernel.machine.budget.limits();
        let mut second = None;
        let site = retries::Site::TestPerforms;
        let again = self.check_again(first, &before, start, limits, site, |e| {
            e.load_for_test(next)?;
            let checked = e.test_checked(body, next);
            second = checked.as_ref().err().cloned();
            checked
        });
        again.map_err(|first| match second {
            Some(second) if says_more(&first, &second) => second,
            _ => first,
        })
    }

    /// `checked`, the test in a `way` that leaves something unrun, or the test in
    /// the way `more` if that runs some of it.
    fn test_running_more(
        &mut self,
        body: &Body,
        way: Way,
        more: Way,
        checked: Checked,
        before: BodyBefore,
        start: KernelMark,
    ) -> Result<Checked> {
        self.start_test_again(&before, start);
        self.load_for_test(more)?;
        let start = self.kernel.mark();
        match self.test_checked(body, more) {
            Ok(ran) if ran.runs_more(&checked) => return Ok(ran),
            // Its declaration's time or stack ended.
            Err(e) if undo::fatal(&e) && self.kernel.machine.budget.exhausted().is_some() => {
                return Err(e);
            }
            _ => {}
        }
        // What it admitted and noted is gone, so it is made once more.
        self.start_test_again(&before, start);
        let start = self.kernel.mark();
        let before = self.before_body(Ways::default());
        self.test_in_way(body, way, &before, &start)
    }

    /// Forgets the check of a test's body since `before` and `start`.
    fn start_test_again(&mut self, before: &BodyBefore, start: KernelMark) {
        self.forget_check(&before.before);
        self.keep_nothing_since(start);
        self.forget_failed_run();
        self.decl.local_helpers.clear();
    }

    /// Loads what another way to check a test needs, also to explain its
    /// failure: each side is then computed through `testOutcome`.
    /// A partial test of the library's own is explained without.
    fn load_for_test(&mut self, way: Way) -> Result<()> {
        match way.fallible || !self.unit.loading_prelude {
            true => self.load_test_outcome(),
            false => Ok(()),
        }
    }

    /// The test in one way, to its last check.
    fn test_in_way(
        &mut self,
        body: &Body,
        way: Way,
        before: &BodyBefore,
        start: &KernelMark,
    ) -> Result<Checked> {
        let attempt = |e: &mut Self| e.test_attempt(body, way, start);
        let checked = attempt(self).or_else(|first| {
            if way.is_short_of(&first) {
                return Err(first);
            }
            match self.has_last_check(&first) {
                true => self.checked_last(first, before, start.clone(), attempt),
                false => self.cases_followed(first, before, start.clone(), attempt),
            }
        });
        checked.map_err(|first| self.decl.last_check.told_for(first))
    }

    fn test_attempt(&mut self, test: &Body, way: Way, start: &KernelMark) -> Result<Checked> {
        let Body { expr, span, .. } = *test;
        self.with_local_retries(test.label, &test.shown, |e| {
            *e.decl.sides_capture.borrow_mut() = SidesCapture {
                wanted: probe::wanted(expr),
                arm_bodies: probe::arm_bodies(expr),
                ..SidesCapture::default()
            };
            let (term, ty) = test_term(&mut Ctx::new(e, span), expr, way)?;
            // A test that may fail has its sides computed on their own,
            // since the ones noted while checking it are variables its
            // computations' results were bound to.
            if way.fallible || way.partial {
                // Checking a side again must not note the test's `?`s
                // again, at another type.
                let goals = e.pending_goals();
                probe::fallible_sides(e, expr, span, way.partial);
                e.drop_goals_since(goals);
            }
            // Nothing refers to the test, so its helpers are admitted first.
            e.lift(test.label, false)?;
            let body = e.finish(&term, 0)?;
            // The probe is only for showing a failure: what can't be
            // finished is left out.
            let probe = probe::build(e, &e.decl.sides_capture.borrow(), expr);
            let unrun = unrun(e, &body, start, span)?;
            Ok(Checked {
                body,
                probe,
                ty,
                unrun,
            })
        })
    }
}

/// The test `expr` and its type, checked in one way.
fn test_term(cx: &mut Ctx, expr: &Expr, way: Way) -> Result<(Term, Term)> {
    let bool_data = check::builtin_data(cx, Builtin::Bool)?;
    if !way.fallible && !way.partial {
        // A condition, as `if` takes: a `Bool`, or a decided proposition.
        let term = logic::bool_operand(cx, expr, "test")?;
        return Ok((term, Term::Data(bool_data, Vec::new())));
    }
    let bool_ty = Value::Data(bool_data, Vec::new().into());
    let result = match way.fallible {
        true => {
            let result = check::builtin_data(cx, Builtin::ResultData)?;
            let text = check::builtin_data(cx, Builtin::Text)?;
            let text_ty = Value::Data(text, Vec::new().into());
            Value::Data(result, vec![bool_ty, text_ty].into())
        }
        false => bool_ty,
    };
    let ty = match way.partial {
        true => {
            let row = effects::Row {
                labels: Vec::new(),
                tail: None,
                partial: true,
                div: None,
            };
            effects::comp_type(cx, &row, result)?
        }
        false => result,
    };
    let term = match way.fallible {
        true => check::check(cx, &test_outcome_call(expr, way.partial, None), &ty)?,
        false => check::check(cx, expr, &ty)?,
    };
    Ok((term, cx.quote_folded(&ty)?))
}

/// The computations bound by a `let`, or on a line, in `body` and in the
/// `match`es lifted from it, which were declared since `start`.
fn unrun(e: &mut Elaborator, body: &Term, start: &KernelMark, span: Span) -> Result<Vec<Unrun>> {
    let lifted: Vec<_> = (e.kernel.env.defs()[start.defs()..].iter())
        .filter_map(|def| def.body().cloned())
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
                way: Way {
                    fallible: !row.labels.is_empty(),
                    partial: row.partial,
                },
            });
        }
    }
    Ok(found)
}
