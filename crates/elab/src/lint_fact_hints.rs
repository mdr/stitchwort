//! `L-MATCH-OR-FAIL` and `L-REQUIRE-ENSURE`: the two hints of
//! docs/proposals/effectful-let-facts.md §6.5. A `let` running `orFail` or
//! `ensure` gives the lines below it the fact unnamed, so the named
//! `match h: o with | None => Fail.fail m | Some x => …` and the
//! `let { proof = h } := Fail.require c m` are only needed where the program
//! writes `h` itself.
//!
//! The shapes are syntactic (here); that the rewritten program checks is
//! tried by the checker: [`note_fact_hints`] elaborates the rewritten form
//! against the same goal, and undoes it, once the written form has checked.
//! A name `h` that the rest mentions, an `[isHead := h]` argument or a
//! `{ …, isHead = h }` field included, leaves the rewritten form with an
//! unbound name, so the hint doesn't fire there: it never asks for a proof
//! field the program gives by name to be left out.

use stitchwort_core::Term;
use stitchwort_core::registry::Builtin;
use stitchwort_syntax::ast::{Alt, Expr, MatchKind, Name, NodeId, Pattern};

use crate::Elaborator;
use crate::check::{Ctx, Result};

/// A `match h: o with | None => Fail.fail m | Some x => rest` in either arm
/// order, as the pieces the rewrite uses.
struct OrFail<'a> {
    option: &'a Expr,
    x: &'a Name,
    message: &'a Expr,
    rest: &'a Expr,
}

impl Elaborator {
    fn or_fail_shape<'a>(&self, expr: &'a Expr) -> Option<OrFail<'a>> {
        let Expr::Match {
            scrutinees,
            alts,
            kind: MatchKind::Match,
            ..
        } = expr
        else {
            return None;
        };
        let ([scrutinee], [first, second]) = (&scrutinees[..], &alts[..]) else {
            return None;
        };
        scrutinee.name.as_ref()?;
        // The constructor an arm matches, with its binder if it has one.
        let head = |a: &'a Alt| -> Option<(&'a Name, Option<&'a Name>)> {
            if a.guard.is_some() {
                return None;
            }
            match &a.patterns[..] {
                [Pattern::Ctor(n, args, _)] => match &args[..] {
                    [] => Some((n, None)),
                    [Pattern::Var(x)] if x.text != "_" && !x.text.starts_with('%') => {
                        Some((n, Some(x)))
                    }
                    _ => None,
                },
                [Pattern::Var(n)] => Some((n, None)),
                _ => None,
            }
        };
        let (a, b) = (head(first)?, head(second)?);
        let ((value, value_alt), (fail, fail_alt)) =
            if self.names_builtin_ctor(&a.0.text, Builtin::Some) {
                ((a, first), (b, second))
            } else if self.names_builtin_ctor(&b.0.text, Builtin::Some) {
                ((b, second), (a, first))
            } else {
                return None;
            };
        if !self.names_builtin_ctor(&fail.0.text, Builtin::None) || fail.1.is_some() {
            return None;
        }
        let Expr::App(f, message) = fail_alt.body.as_ref()? else {
            return None;
        };
        if !matches!(&**f, Expr::Var(n) if self.names_library_def(&n.text, "Fail.fail"))
            || matches!(&**message, Expr::NamedArg(..))
        {
            return None;
        }
        Some(OrFail {
            option: &scrutinees[0].expr,
            x: value.1?,
            message,
            rest: value_alt.body.as_ref()?,
        })
    }

    /// `let { proof = h } := Fail.require c m` followed by `rest`: the
    /// function's name as written, `c`, `m` and `rest`.
    fn require_shape<'a>(
        &self,
        expr: &'a Expr,
    ) -> Option<(&'a Name, &'a Expr, &'a Expr, &'a Expr)> {
        let Expr::Match {
            scrutinees,
            alts,
            kind: MatchKind::Let,
            ..
        } = expr
        else {
            return None;
        };
        let ([scrutinee], [alt]) = (&scrutinees[..], &alts[..]) else {
            return None;
        };
        if scrutinee.name.is_some() || alt.guard.is_some() {
            return None;
        }
        let [
            Pattern::Record {
                fields,
                rest: false,
                ..
            },
        ] = &alt.patterns[..]
        else {
            return None;
        };
        let [(field, bound)] = &fields[..] else {
            return None;
        };
        let named = match bound {
            Pattern::Var(h) => !h.text.starts_with('%'),
            Pattern::Wildcard(_) => true,
            _ => false,
        };
        if field.text != "proof" || !named {
            return None;
        }
        let Expr::App(call, message) = &scrutinee.expr else {
            return None;
        };
        let Expr::App(f, condition) = &**call else {
            return None;
        };
        let Expr::Var(f) = &**f else {
            return None;
        };
        if !self.names_library_def(&f.text, "Fail.require")
            || matches!(&**message, Expr::NamedArg(..))
        {
            return None;
        }
        Some((f, condition, message, alt.body.as_ref()?))
    }
}

/// What the checker found for a `match` or `let` that checked.
pub(crate) enum FactHint {
    MatchOrFail,
    RequireEnsure,
}

fn app(f: Expr, arg: &Expr) -> Expr {
    Expr::App(Box::new(f), Box::new(arg.clone()))
}

/// What a trial of the rewritten form may take.
const TRIAL: stitchwort_core::budget::Limits = stitchwort_core::budget::Limits {
    work: 1_000_000,
    stack: 0,
    size: 1_000_000,
    frames: 100_000,
    native_frames: 100_000,
};

/// [`TRIAL`], or in a test build with `STITCHWORT_TEST_TRIAL_WORK` set, with
/// that many steps: a trial that runs out is otherwise hard to build.
fn trial_limits() -> stitchwort_core::budget::Limits {
    #[cfg(feature = "test-bypass")]
    if let Some(work) = std::env::var("STITCHWORT_TEST_TRIAL_WORK")
        .ok()
        .and_then(|w| w.parse().ok())
    {
        return stitchwort_core::budget::Limits { work, ..TRIAL };
    }
    TRIAL
}

/// Runs `f`, work done for a hint only, in the limits of a trial and apart
/// from the steps of the declaration, which are those it takes without the
/// lint.
pub(crate) fn apart<T>(cx: &mut Ctx, f: impl FnOnce(&mut Ctx) -> T) -> T {
    let e = cx.e;
    let budget = &e.kernel.machine.budget;
    budget.uncounted(|| budget.aside(trial_limits(), || f(cx)))
}

/// Notes the hints `expr` earns, if it has one of the two shapes and the
/// rewritten form checks against the same goal too. Leaves the checker's state
/// as it found it.
pub(crate) fn note_fact_hints(
    cx: &mut Ctx,
    expr: &Expr,
    check: impl FnOnce(&mut Ctx, &Expr) -> Result<Term>,
) -> Result<()> {
    // A trial inside a trial would double the work at each level of nesting;
    // the outer trial already checks the inner shapes as written.
    if !cx.e.records_lint_facts() || cx.e.decl.in_hint_trial.get() {
        return Ok(());
    }
    let (rewritten, hint) = if let Some(m) = cx.e.or_fail_shape(expr) {
        let name = |text: &str, like: &Name| Name {
            text: text.to_string(),
            span: like.span,
        };
        let method = name("orFail", m.x);
        let call = app(
            Expr::Field(Box::new(m.option.clone()), method, NodeId::fresh()),
            m.message,
        );
        (
            Expr::Let {
                name: m.x.clone(),
                ty: None,
                value: Box::new(call),
                body: Box::new(m.rest.clone()),
                span: expr.span(),
            },
            FactHint::MatchOrFail,
        )
    } else if let Some((f, condition, message, rest)) = cx.e.require_shape(expr) {
        let ensure = Name {
            text: f.text.replacen("require", "ensure", 1),
            span: f.span,
        };
        let call = app(app(Expr::Var(ensure), condition), message);
        (
            Expr::Seq(Box::new(call), Box::new(rest.clone())),
            FactHint::RequireEnsure,
        )
    } else {
        return Ok(());
    };
    cx.e.decl.in_hint_trial.set(true);
    // As an attempt with its own counters: running out inside it leaves the
    // declaration's own budget as it was.
    let budget = &cx.e.kernel.machine.budget;
    let fits = budget.aside(trial_limits(), || {
        crate::undo::only_to_say(cx, |cx| {
            crate::undo::attempt(cx, |cx| check(cx, &rewritten))
        })
    });
    cx.e.decl.in_hint_trial.set(false);
    // Any error, resource errors included, means no hint: the declaration
    // checked without the trial, so it must not fail because of it.
    if matches!(fits, Ok(Some(_))) {
        match hint {
            FactHint::MatchOrFail => cx.e.note_lint_match_or_fail(expr.span()),
            FactHint::RequireEnsure => cx.e.note_lint_require_ensure(expr.span()),
        }
    }
    Ok(())
}
