//! `byComputing` for two sides that differ in how a program that performs
//! nothing was moved to other abilities (SW-9364).
//!
//! The law of a handler's clause that hands `resume` to a loop, `options.flatMap
//! resume`, says that the program handled is the same under the loop. What is
//! handled performs nothing any more, and one side has it moved to other
//! abilities, `translate m (handle rest y with …)`, where the other runs it as it
//! is. For a `rest` that isn't known the two are equal by cases and not by
//! computing.
//!
//! The library proves that such a program, moved, is its result, and marks the
//! equation `@[moved.pure]`. Where `byComputing` fails for that, the goal is
//! rewritten with the equation, in every place it fits, and compared once more,
//! as `rewrite Effect.translateNoOp` would do it. The equation is found by its
//! mark.
//!
//! **When.** Only for a `byComputing`, written or the one that ends a `rewrite`
//! without `then` (not one that a tactic only tries), and where the declaration
//! doesn't check without ([`crate::further`]): a failure can tell what is around
//! it something. Only where the first place that the sides differ in is such a
//! move, as the error's note finds it ([`Ctx::moves_apart`]), and nothing in
//! them is unknown, which the rewrite might settle.
//!
//! **Which modules.** Those that need the equation's file, as every module with a
//! handler does, and those that use one (`module::HANDLER_MARKER`): the file isn't
//! loaded in the middle of a check.
//!
//! **If that fails too**, the error is that of the comparison as written, with
//! what still differs.

use stitchwort_core::value::force;
use stitchwort_core::{DefId, Term, Value};
use stitchwort_syntax::ast::{self, Expr};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{BY_COMPUTING, Ctx, Result};
use crate::further::Check;
use crate::moved_loop::MOVED;
use crate::{Elaborator, Global};

/// The most steps the second comparison may take: those of one try of a `cases`.
const TRY_STEPS: u64 = 20_000_000;

/// `byComputing`, written `name`, after it failed on `expected`, the equation `a
/// = b`: its proof by the equation, if there is one.
/// `Err` is the error to report instead of the failure's own.
#[cold]
#[inline(never)]
pub(crate) fn by_result(
    cx: &mut Ctx,
    name: &ast::Name,
    (a, b): (&Value, &Value),
    expected: &Value,
) -> Result<Option<Term>> {
    // The name is in scope in the comparison that a retry ends with.
    if cx.lookup(MOVED).is_some()
        || cx.e.unit.loading_prelude
        || cx.e.decl.further.check() == Check::Outside
    {
        return Ok(None);
    }
    let Some(equation) = equation(cx.e) else {
        return Ok(None);
    };
    if !differ_so(cx, (a, b), expected) {
        return Ok(None);
    }
    let span = name.span;
    let total = crate::known_arms::steps(cx.e);
    let Some(mut allowed) = (cx.e.decl.further).allowed_alone(span, total, TRY_STEPS) else {
        return Ok(None);
    };
    let first = crate::check::refl_error(cx, a, b);
    let before = crate::undo::Snapshot::take(cx);
    let _noted = crate::progress::retrying(cx.e, &first);
    let fired = crate::retries::fire(crate::retries::Site::MovedPure, Some(span), &first);
    let g = cx.g();
    let budget = &g.machine.budget;
    let start = budget.total_work();
    let close = Expr::Var(ast::Name {
        text: BY_COMPUTING.to_string(),
        span,
    });
    let result = budget.limited(&mut allowed, || {
        crate::moved_loop::moved_then(cx, equation, &close, expected)
    });
    let took = budget.total_work() - start;
    let result = match result {
        Ok(Some(term)) => Ok(term),
        Err(e) if crate::undo::fatal(&e) && !crate::undo::recoverable(cx, &e) => Err(e),
        failed => {
            crate::undo::recovered(cx);
            before.restore(cx);
            let again = match failed {
                Err(again) if !again.is_resource() => Some(again),
                Err(_) => None,
                Ok(_) => {
                    cx.e.decl.further.ran_out();
                    None
                }
            };
            cx.e.decl.further.says_more(span);
            Err(with_what_differs(first, again.as_ref()))
        }
    };
    let result = fired.finish(result);
    (cx.e.decl.further).tried(span, result.is_ok(), took);
    result.map(Some)
}

/// The proof that `byComputing` at `span` has of `goal` by the equation, for a
/// `cases` there that has taken long or has failed: what the program does next is
/// any operation to it, so it takes such a law apart until its steps run out
/// (SW-9374). `None`, with nothing changed, if there is none.
#[cold]
#[inline(never)]
pub(crate) fn for_cases(cx: &mut Ctx, span: Span, goal: &Value) -> Result<Option<Term>> {
    let Some(equation) = equation(cx.e) else {
        return Ok(None);
    };
    let g = cx.g();
    let Value::Eq(_, a, b) = force(&g, goal.clone())? else {
        return Ok(None);
    };
    if cx.lookup(MOVED).is_some() || !differ_so(cx, (&a, &b), goal) {
        return Ok(None);
    }
    let close = Expr::Var(ast::Name {
        text: BY_COMPUTING.to_string(),
        span,
    });
    let mut allowed = TRY_STEPS;
    let found = crate::undo::attempt(cx, |cx| {
        let budget = &g.machine.budget;
        budget.limited(&mut allowed, || {
            crate::moved_loop::moved_then(cx, equation, &close, goal)
        })
    })?;
    Ok(found.flatten())
}

/// `first`, with what is wrong once every such program is its result, `again`, or
/// that it took too many steps to say.
fn with_what_differs(first: Diagnostic, again: Option<&Diagnostic>) -> Diagnostic {
    let tried = "how it is moved isn't all that is wrong: this was tried again with its result in \
                 its place";
    let differs = again.and_then(|again| again.labels.first());
    first.with_note(match (differs, again) {
        (Some(label), _) => format!("{tried}, and then {}", label.message),
        (None, Some(again)) => format!("{tried}, and that fails too: {}", again.message),
        (None, None) => format!("{tried}, and that took too many steps"),
    })
}

/// Whether the first place where `a` and `b` differ, the sides of `expected`, is
/// in how one program that performs nothing is moved. On the side: a look that
/// runs out finds nothing.
fn differ_so(cx: &Ctx, (a, b): (&Value, &Value), expected: &Value) -> bool {
    crate::known_arms::uncounted_note(cx.e, || {
        let pure = cx.moves_apart(a, b).is_some_and(|moves| moves.is_pure());
        pure && matches!(crate::cases::holds_unknown(cx, expected), Ok(false))
    })
}

/// The library's equation, if the module being checked needs its file.
fn equation(e: &Elaborator) -> Option<DefId> {
    let index = e.library_index()?;
    let (name, file) = index.moved_pure()?;
    let reach = e.unit.module.library_reach.as_ref();
    if *file != 0 && reach.is_some_and(|reach| !reach.contains(file)) {
        return None;
    }
    match e.scope.get(name) {
        Some((Global::Def(id), _)) => Some(id),
        _ => None,
    }
}
