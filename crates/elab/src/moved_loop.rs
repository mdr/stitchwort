//! A law about a loop, for a loop that was moved whole into a larger row of
//! abilities (SW-8873).
//!
//! `rows.map .view` in a program of `{Sql Office, Fail}`, where `view` performs
//! `Fail` alone, is a loop of `{Fail}` moved to the program's row, `translate m
//! (List.map rows view)`. A law about loops (`Sql.Steps.map`) is about a loop of
//! the program's own row, which is what `rows.map (room => room.view)` is. For
//! a list that isn't known the two are equal by induction and not by computing,
//! so the law doesn't fit the first, though what it asks of an item is the same.
//!
//! The library proves of each loop that it may be moved so,
//!
//! ```text
//! translate m (xs.map f) = xs.map (x => translate m (f x))
//! ```
//!
//! and marks the equation `@[loop.moved]`. Where a law fails against a goal that
//! waits for such a loop, the goal is rewritten with the equation and the law
//! tried once more, as `rewrite moved then law` would be. No function is known by
//! name here: an equation is found by its mark, and by the loop on its left side.
//!
//! **When.** Only where the declaration doesn't check without
//! ([`crate::further`]): a failure can tell what is around a law something (a
//! `cases` goes on splitting where its `then` fails), so a law that now fitted
//! there would change what is accepted, or its term. The first check only notes
//! that there is more to try.
//!
//! **What is moved.** The loop that the goal waits for, the first there is, and
//! by one move: no other is looked for. Where the law fails against that goal
//! too, and the loop has another move around it, the same is done again there,
//! each time with a move less. A law inside the law has a goal of its own. Only
//! for a proposition, and one with no unknown in it, which the rewrite might
//! settle.
//!
//! **Which equations.** Those of library files that the module's own needs reach,
//! so that a proof doesn't depend on what else is loaded. A library file with
//! laws about loops imports them ([`Elaborator::is_moved_loop`]), which makes it
//! need their file.
//!
//! **If that fails too**, the error is the law's own, with where it fails once
//! the loop is moved: the move isn't what is wrong ([`with_what_fails`]).

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, eval, force, is_folded, unfold_folded};
use stitchwort_core::{DefId, Term, Value};
use stitchwort_syntax::ast::{self, Expr};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, Result};
use crate::further::Check;
use crate::{Elaborator, Global};

/// The most values looked at in one goal, from what it is a call of to the
/// loop.
const VISITS: usize = 200;

/// The most evaluation steps that a look may take. The law's own comparison
/// has computed the goal this far.
const LOOK_STEPS: u64 = 200_000;

/// The most steps a second try may take: those of one try of a `cases`.
const TRY_STEPS: u64 = 20_000_000;

/// The name of the hypothesis that is the equation: not one a program can
/// write.
const MOVED: &str = "%moved";

/// Whether `expr` may be a law given its arguments.
fn may_be_law(expr: &Expr) -> bool {
    matches!(expr, Expr::App(..) | Expr::Var(_) | Expr::Field(..))
}

/// Whether a law that fails now is tried once more: not in the first check of a
/// body, which only notes it ([`note`]).
pub(crate) fn tries(cx: &Ctx, expr: &Expr) -> bool {
    // Noted where there is more to try ([`again_or`], [`note`]).
    may_be_law(expr) && !cx.e.unit.loading_prelude && cx.e.decl.further.compared() != Check::First
}

/// Whether a law that fails against `goal` is tried with a loop moved, where
/// its error is being worded.
#[cold]
pub(crate) fn tried_moved(cx: &Ctx, goal: &Value) -> bool {
    waits_for_moved(cx, goal).is_some() && cx.e.decl.further.check() == Check::Second
}

/// Notes, in the first check of a body, that `expr` failed against `goal` with
/// `failed` and that there is more to try.
#[cold]
#[inline(never)]
pub(crate) fn note(cx: &Ctx, expr: &Expr, goal: &Value, failed: &Diagnostic) {
    if may_be_law(expr)
        && !cx.e.unit.loading_prelude
        && cx.e.decl.further.compared() == Check::First
        && !crate::undo::fatal(failed)
        && waits_for_moved(cx, goal).is_some()
    {
        cx.e.decl.further.allowed(expr.span(), 0, 0);
    }
}

/// `first`, the failure of the law `expr` against `goal`, from where `before`
/// was taken, with `warned` warnings and `errors` errors of other arms noted; or
/// its proof, if it fits once the loop that the goal waits for is moved.
#[cold]
#[inline(never)]
pub(crate) fn again_or(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    before: crate::undo::Snapshot,
    (warned, errors): (usize, usize),
    first: Diagnostic,
) -> Result<Term> {
    if crate::undo::fatal(&first) {
        return Err(first);
    }
    let Some(equation) = waits_for_moved(cx, goal) else {
        return Err(first);
    };
    let span = expr.span();
    let total = crate::known_arms::steps(cx.e);
    let Some(mut allowed) = cx.e.decl.further.allowed(span, total, TRY_STEPS) else {
        return Err(first);
    };
    let split = |kept: &std::cell::RefCell<Vec<Diagnostic>>, from: usize| {
        let mut kept = kept.borrow_mut();
        let from = from.min(kept.len());
        kept.split_off(from)
    };
    // The first try's, which stand only if this one fails.
    let warnings = split(&cx.e.attempt.lambda_warnings, warned);
    let others = split(&cx.e.attempt.branch_errors, errors);
    before.restore(cx);
    let again = crate::undo::Snapshot::take(cx);
    let _noted = crate::progress::retrying(cx.e, &first);
    let fired = crate::retries::fire(crate::retries::Site::LoopMoved, Some(span), &first);
    let g = cx.g();
    let budget = &g.machine.budget;
    let start = budget.total_work();
    let result = budget.limited(&mut allowed, || moved_then(cx, equation, expr, goal));
    let took = budget.total_work() - start;
    let result = match result {
        Ok(Some(term)) => Ok(term),
        Err(e) if crate::undo::fatal(&e) && !crate::undo::recoverable(cx, &e) => Err(e),
        failed => {
            crate::undo::recovered(cx);
            let why = match &failed {
                Err(again) if !again.is_resource() => Some(again),
                Err(_) => None,
                Ok(_) => {
                    cx.e.decl.further.ran_out();
                    None
                }
            };
            cx.e.decl.further.says_more(span);
            let first = with_what_fails(cx, first, equation, why);
            again.restore(cx);
            split(&cx.e.attempt.lambda_warnings, warned);
            split(&cx.e.attempt.branch_errors, errors);
            (cx.e.attempt.lambda_warnings.borrow_mut()).extend(warnings);
            (cx.e.attempt.branch_errors.borrow_mut()).extend(others);
            Err(first)
        }
    };
    let result = fired.finish(result);
    (cx.e.decl.further).tried(span, result.is_ok(), took);
    result
}

/// `first` with what fails once the loop is moved by `equation`, `again`, or that
/// it ran out: the move isn't what is in the way, so the first alone would have
/// the reader mend the wrong thing.
fn with_what_fails(
    cx: &Ctx,
    first: Diagnostic,
    equation: DefId,
    again: Option<&Diagnostic>,
) -> Diagnostic {
    let law = cx.g().def(equation).path().to_string();
    let law = law.strip_prefix("Std.").unwrap_or(&law);
    let tried = format!(
        "that the loop is moved isn't what is wrong: this was tried again with what the loop does \
         for each item moved instead, which is the same by `{law}`"
    );
    let Some(again) = again else {
        return first.with_note(format!(
            "{tried}, and that took too many steps. Prove what is asked of one item as a theorem \
             of its own, and give that here"
        ));
    };
    // The two types of a mismatch, where they are short enough for the label.
    let types = again.labels.first().map(|l| l.message.as_str());
    let types = types.filter(|label| label.starts_with("expected `"));
    let fails = match types {
        Some(types) => format!("{}, {types}", again.message),
        None => again.message.clone(),
    };
    match again.primary_span() {
        Some(at) if Some(at) != first.primary_span() => first
            .with_label(at, format!("this fails: {fails}"))
            .with_note(format!(
                "{tried}, and then what is marked \"this fails\" does"
            )),
        _ => first.with_note(format!("{tried}, and that fails too: {fails}")),
    }
}

/// `rewrite equation then law` against `goal`.
fn moved_then(cx: &mut Ctx, equation: DefId, law: &Expr, goal: &Value) -> Result<Term> {
    let g = cx.g();
    let span = law.span();
    let mark = cx.mark();
    let name = stitchwort_core::Name::from(MOVED);
    let proof = Term::Def(equation);
    let ty = eval(&g, &[], g.def(equation).ty())?;
    let ty_term = cx.quote_folded(&ty)?;
    cx.define(
        Some(&name),
        name.clone(),
        ty,
        ty_term.clone(),
        proof.clone(),
    )?;
    let rule = ast::RewriteRule {
        reverse: false,
        proof: Expr::Var(ast::Name {
            text: MOVED.to_string(),
            span,
        }),
        unfold: false,
        // Empty: not a step that the proof wrote.
        span: Span {
            end: span.start,
            ..span
        },
    };
    let rewrite = Expr::Rewrite {
        rules: vec![rule],
        target: None,
        body: Some(Box::new(law.clone())),
        keyword: span,
        repeatedly: None,
        at: None,
        end: ast::RewriteEnd::Then {
            keyword: span,
            bracketed: false,
        },
        span,
    };
    let result = crate::rewrite::rewrite_goal_once_only(cx, &rewrite, goal);
    cx.reset(mark);
    Ok(Term::let_(name, ty_term, proof, result?))
}

/// The library's equation for the moved loop that `goal` waits for, if there is
/// one. On the side: a look that runs out finds none, and its steps count for
/// nothing.
fn waits_for_moved(cx: &Ctx, goal: &Value) -> Option<DefId> {
    let equations = equations(cx.e);
    if equations.is_empty() {
        return None;
    }
    let g = cx.g();
    let budget = &g.machine.budget;
    let limits = stitchwort_core::Limits {
        work: LOOK_STEPS,
        ..budget.limits()
    };
    crate::known_arms::uncounted_note(cx.e, || {
        let mut look = Look {
            cx,
            left: VISITS,
            equations: &equations,
        };
        let found = budget.aside(limits, || {
            let Some(equation) = look.follow(goal, 0)? else {
                return Ok(None);
            };
            let known =
                crate::cases::is_proposition(cx, goal)? && !crate::cases::holds_unknown(cx, goal)?;
            Ok(known.then_some(equation))
        });
        found.unwrap_or_else(|_: Diagnostic| {
            crate::undo::recovered(cx);
            None
        })
    })
}

struct Look<'a, 'e> {
    cx: &'a Ctx<'e>,
    /// How many more values may be looked at.
    left: usize,
    /// Each loop that has an equation, with it.
    equations: &'a [(DefId, DefId)],
}

impl Look<'_, '_> {
    /// The equation for the first moved loop that `value` waits for, under
    /// `under` variables that it binds. Of a proposition that doesn't compute,
    /// the first that an argument waits for.
    ///
    /// Depth: at most [`VISITS`], one for each value.
    fn follow(&mut self, value: &Value, under: usize) -> Result<Option<DefId>> {
        let cx = self.cx;
        let g = cx.g();
        g.machine.budget.nesting(crate::check::PASS)?;
        let level = cx.level() + under;
        // As it is written first, which is less to compute.
        if let Value::Call(_, spine, _) = value {
            for elim in spine.iter() {
                if let Elim::App(argument @ Value::Lam(..), _) = elim
                    && let Some(found) = self.follow(argument, under)?
                {
                    return Ok(Some(found));
                }
            }
        }
        let start = force(&g, value.clone())?;
        let mut value = start.clone();
        let mut moved = false;
        while self.left > 0 {
            self.left -= 1;
            if is_folded(&g, &value)
                && let Some(unfolded) = unfold_folded(&g, &value)?
            {
                value = force(&g, unfolded)?;
            }
            match &value {
                Value::Lam(_, _, body, mark) | Value::Pi(_, _, _, body, mark) => {
                    return self.follow(&body.open(&g, level, *mark)?, under + 1);
                }
                Value::Neutral(Head::Def(id), _) => {
                    if moved && let Some(equation) = self.equation_of(*id) {
                        return Ok(Some(equation));
                    }
                    moved = g.env.registry().def(Builtin::Translate) == Some(*id);
                    match crate::cases::waits_for(cx, &value)? {
                        Some(on) => value = force(&g, on)?,
                        None => break,
                    }
                }
                _ => break,
            }
        }
        let arguments: Vec<Value> = match &start {
            Value::Data(_, args) => args.iter().cloned().collect(),
            Value::Neutral(Head::Var(..), spine) => (spine.iter())
                .filter_map(|elim| match elim {
                    Elim::App(arg, _) => Some(arg.clone()),
                    _ => None,
                })
                .collect(),
            _ => return Ok(None),
        };
        for argument in &arguments {
            if self.left == 0 {
                break;
            }
            if let Some(found) = self.follow(argument, under)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// The library's equation for the loop `of`, if the module being checked
    /// reaches one.
    fn equation_of(&self, of: DefId) -> Option<DefId> {
        (self.equations.iter()).find_map(|(about, equation)| (*about == of).then_some(*equation))
    }
}

/// The equations in the library files that the module being checked reaches,
/// each after the loop it is about.
fn equations(e: &Elaborator) -> Vec<(DefId, DefId)> {
    let Some(index) = e.library_index() else {
        return Vec::new();
    };
    let reach = e.unit.module.library_reach.as_ref();
    (index.moved_loops().iter())
        .filter(|(_, file)| *file == 0 || reach.is_none_or(|r| r.contains(file)))
        .filter_map(|(name, _)| match e.scope.get(name) {
            Some((Global::Def(id), _)) => Some((loop_of(e, id)?, id)),
            _ => None,
        })
        .collect()
}

/// What the equation `id` is about: the call on its left side, inside the move.
fn loop_of(e: &Elaborator, id: DefId) -> Option<DefId> {
    let g = e.ev();
    let mut statement = g.def(id).ty().strip_loc();
    while let Term::Pi(_, _, _, rest, _) = statement {
        statement = rest.strip_loc();
    }
    let Term::Eq(_, left, _) = statement else {
        return None;
    };
    let (head, args) = left.spine();
    if !matches!(head.strip_loc(), Term::Def(id) if g.env.registry().def(Builtin::Translate) == Some(*id))
    {
        return None;
    }
    match args.last()?.spine().0.strip_loc() {
        Term::Def(of) => Some(*of),
        _ => None,
    }
}

impl Elaborator {
    /// Whether the library marks `key` as such an equation: one that a library
    /// file imports for the compiler, not for a proof of its own.
    pub(crate) fn is_moved_loop(&self, key: &str) -> bool {
        self.unit.loading_prelude
            && (self.library_index())
                .is_some_and(|index| index.moved_loops().iter().any(|(name, _)| name == key))
    }
}
