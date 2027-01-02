//! `rewrite` (docs/syntax.md, "rewrite"; docs/proposals/calc-rewrite.md §6).
//!
//! ```text
//! rewrite p in t        -- t proves the goal with p's left side replaced
//! rewrite p             -- the same as `rewrite p then byComputing`
//! rewrite p, <- q in t  -- p, then q right to left, then t
//! rewrite p at h in t   -- in t, h has its type with p's left side replaced
//! rewrite p at h        -- the rewritten h itself
//! ```
//!
//! Given `p: a = b` and the goal `G`, the occurrences of `a` in `G` are
//! found (below), abstracted into a motive `M x := G[x]`, and the result is
//! `J M t (Eq.flipped p)`, with `t` checked against `G[b]`. Elaboration only: the
//! kernel re-checks the `J`.
//!
//! The search runs first over the goal and `a` as written (calls kept), and
//! over the unfolded goal only if that finds nothing or isn't complete
//! ([`as_written`]).
//!
//! **The search** walks the goal term in pre-order (a term before its parts,
//! an application's arguments left to right) and never looks inside a
//! selected occurrence, so matches don't overlap. Each candidate goes through
//! these tests in order, and the first failure moves on:
//!
//! 1. *key*: the same head (definition, constructor, variable, …) and number
//!    of arguments as `a`;
//! 2. it mentions no variable bound inside the goal (`J` can't rewrite under
//!    a binder without function extensionality, so those are skipped);
//! 3. *syntax*: it is the same term as `a`, which is a match;
//! 4. *carrier type*: its type unifies with the equation's type;
//! 5. *conversion*: it unifies with `a`.
//!
//! Tests 4 and 5 are one transaction ([`crate::undo`]): only the rule's own
//! metavariables (those made while elaborating `p`) may be solved, and
//! whatever failed is undone, so a candidate that fails leaves nothing
//! behind. They draw on one evaluation budget for the whole `rewrite`; the
//! budget isn't refunded when a candidate fails. Running out is never read
//! as "no match": it's `E-REWRITE-BUDGET`.
//!
//! After abstracting, the motive must be a well-formed proposition
//! (`E-REWRITE-MOTIVE`: an `auto` proof about the replaced term is the usual
//! cause) and applied to `a` it must compute back to the goal ([`round_trip`]).
//!
//! **`at h`** (docs/proposals/rewrite-hypothesis.md) runs the same search
//! and checks over the type `H` of `h` instead of the goal. The motive is
//! `M x := H[x]` with its proof binder over `a = x`, and the result is
//! `J M h p : H[b]`, the `J`s nesting the other way from the goal's. With
//! `in t`, `h` is a `let` of that term for `t`.
//!
//! Set `STITCHWORT_REWRITE_METRICS` to print, per `rewrite`, how much the
//! search did (candidates visited, conversions, evaluation steps).

use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::kernel;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, apply, eval, force, is_call_field, unfold_once};
use stitchwort_core::{DataId, DefId, Icit, Term, Value};
use stitchwort_syntax::ast::{Expr, Name as AstName, RewriteEnd, RewriteRule};
use stitchwort_syntax::{Diagnostic, DidNotApply, Kind, Span};

use crate::calc::lemma;
use crate::check::{
    Ctx, NE_AS_PROP_NOTE, PipeOrigin, Piped, Result, check, infer, insert, ne_read_as_prop,
};
use crate::lift::replace_with;
use crate::matching::same;
use crate::undo::{Snapshot, fatal};
pub(crate) use not_found::NotFound;

mod as_written;
mod behind_names;
mod in_calls;
mod not_found;
mod repeatedly;
pub use repeatedly::{Closer, ExpandedRule, Expansion, RuleSource, expand_call, expand_file};
pub(crate) use repeatedly::{NO_RULES, RuleSet, UNUSED_RULE};
mod under;

/// Evaluation steps all the comparisons of one `rewrite` may use between
/// them (docs/proposals/calc-rewrite.md §6.2). Cheap comparisons use a few
/// hundred; this is what an expensive candidate runs out of.
const SEARCH_BUDGET: u64 = 1_000_000;

/// Evaluation steps for checking a result found as written where the usual
/// search ran out (`as_written`, goal-as-written.md stage 4): the goal is
/// one too large to read back, and comparing it can be as slow, so the check
/// gives up early and the `rewrite` or `match` fails as it did before. A
/// tenth of [`SEARCH_BUDGET`], about a second at worst.
pub(crate) const UNCONFIRMED_BUDGET: u64 = 100_000;

/// The budget for one `rewrite`: a test's setting applies to its program,
/// not to the library's own rewrites, which always get the default (the
/// library checks the same whatever program needed it).
pub(crate) fn search_budget(cx: &Ctx) -> u64 {
    match cx.e.unit.loading_prelude {
        true => SEARCH_BUDGET,
        false => cx.e.options.rewrite_budget.unwrap_or(SEARCH_BUDGET),
    }
}

/// Where the rules of a `rewrite` look: the goal, or the type of the term
/// after `at`.
#[derive(Clone, Copy)]
enum Place<'a> {
    Goal,
    /// The target's name, if it is one.
    Target(Option<&'a str>),
    /// The body of a function passed to a call, rewritten under its binders
    /// (`under.rs`): what is proved is `body = body'`, as for a target.
    Inside,
}

impl Place<'_> {
    /// For messages: "the goal", "the type of `h`".
    fn the(self) -> String {
        match self {
            Place::Goal => "the goal".into(),
            Place::Target(Some(name)) => format!("the type of `{name}`"),
            Place::Target(None) => "the type of the term after `at`".into(),
            Place::Inside => "a function argument".into(),
        }
    }
}

/// `rewrite` where nothing says what to prove.
/// Retried without the partial unfold as a goal `rewrite` is
/// ([`rewrite_goal`]): a later rule can fail on the type a rule left partly
/// folded.
pub(crate) fn infer_rewrite(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let _scope = stitchwort_core::open_counts::scope("rewrite");
    shown_only_retried(
        cx,
        expr,
        None,
        |cx| {
            crate::unfold_path::retried(
                cx,
                |cx| infer_rewrite_inner(cx, expr),
                || report_retried(expr.span()),
            )
        },
        |cx| infer_rewrite_inner(cx, expr),
    )
    .map_err(|d| resource_in_rewrite(d, expr))
}

/// An `E-RESOURCE` that has no place of its own (a value too large to show
/// comes from the kernel, which has no span) gets the `rewrite` it ran out in.
fn resource_in_rewrite(d: Diagnostic, expr: &Expr) -> Diagnostic {
    if crate::undo::fatal(&d) && d.labels.is_empty() {
        d.with_label(expr.span(), "ran out of resources in this `rewrite`")
    } else {
        d
    }
}

fn infer_rewrite_inner(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let Expr::Rewrite { rules, target, .. } = expr else {
        unreachable!("only called on a rewrite");
    };
    if target.is_some() {
        if matches!(
            expr,
            Expr::Rewrite {
                repeatedly: Some(_),
                ..
            }
        ) {
            return repeatedly::rewrite_repeatedly(cx, expr, None);
        }
        return rewrite_at(cx, expr, None);
    }
    Err(Diagnostic::error(
        "E-REWRITE-NO-GOAL",
        "`rewrite` needs to know what it has to prove",
    )
    .with_label(
        rules[0].span,
        "there is no expected type here to look for this rule's left side in",
    )
    .with_note("write the type with an ascription: `(rewrite p then t: a = b)`")
    .with_note(
        "the goal is known where a proof is checked against a type: an argument, a definition's \
         body, a `calc` step",
    )
    .with_note("to rewrite the type of a fact `t` instead of a goal, write `rewrite p at t`"))
}

/// `rewrite p` on a line of its own above the block's result: the line is a
/// statement, which has no goal, so a rewrite there is `E-REWRITE-NO-GOAL`.
/// Says how to write it as the rewrite that proves the result.
pub(crate) fn note_statement(d: Diagnostic, line: &Expr) -> Diagnostic {
    let Expr::Rewrite {
        target: None,
        body: None,
        ..
    } = line
    else {
        return d;
    };
    if d.code != "E-REWRITE-NO-GOAL" {
        return d;
    }
    d.with_note(
        "this `rewrite` is a line of its own above the block's result, so it has no goal: \
         chain the result onto it, `rewrite p then result`",
    )
}

/// The note for `rewrite … at w` with a bare word `w`: `at` is the keyword
/// that rewrites a hypothesis, so an argument named `at` written there is read
/// as that keyword and `w`, the following argument, as the hypothesis. `None`
/// when the target isn't a bare word, where the reading is the author's.
///
/// The source text of the rule isn't kept here, so the note names the bracketed
/// words by the word after `at` rather than quoting the rule.
pub(super) fn at_is_keyword_note(target: &Expr) -> Option<String> {
    let Expr::Var(word) = target else {
        return None;
    };
    Some(format!(
        "`at` is the rewrite keyword, so `{}` after it is read as the hypothesis to rewrite, \
         not as an argument of the rule. To pass an argument named `at`, bracket the rule together \
         with `at {}`, or rename the argument",
        word.text, word.text
    ))
}

/// `d` with [`at_is_keyword_note`]'s note when the target is a bare word.
fn with_at_keyword_note(target: &Expr, d: Diagnostic) -> Diagnostic {
    match at_is_keyword_note(target) {
        Some(note) => d.with_note(note),
        None => d,
    }
}

/// `E-REWRITE-TARGET` for `rewrite … at h then t`, or `rewrite repeatedly …`,
/// where `h` isn't a local name; `rewrite` names the form ("rewrite" or
/// "rewrite repeatedly"). The last note is the `let` that gives the rewritten
/// fact a name, `let right := rewrite e at h.right`.
pub(super) fn target_not_a_name(rewrite: &str, rules: &[RewriteRule], target: &Expr) -> Diagnostic {
    let named = match target {
        // `at` was more likely meant as an argument, which has its own note.
        Expr::Var(_) => None,
        Expr::Field(_, field, _) => Some(field.text.as_str()),
        _ => Some("fact"),
    };
    let advice = match named.zip(plain_call(target)) {
        Some((name, target)) => {
            let rule = match rules {
                [rule] => plain_call(&rule.proof).map(|p| match rule.reverse {
                    true => format!("<- {p}"),
                    false => p,
                }),
                _ => None,
            };
            let rule = match rule {
                Some(rule) if rewrite == "rewrite repeatedly" => format!("[{rule}]"),
                Some(rule) => rule,
                None => "…".to_string(),
            };
            format!(
                "only a name can be given a new type for the rest of the proof. Drop `then …` and \
                 give the rewritten fact a name on a line above: `let {name} := {rewrite} {rule} \
                 at {target}`"
            )
        }
        None => "only a name can be given a new type for the rest of the proof; drop `then …` to \
                 use the rewritten term directly, or name it first with `let`"
            .to_string(),
    };
    let d = Diagnostic::error(
        "E-REWRITE-TARGET",
        format!("`{rewrite} … at … then` needs a local name after `at`"),
    )
    .with_label(
        target.span(),
        "this isn't a local name, so there is nothing to give the new type for the rest of the proof",
    );
    with_at_keyword_note(target, d).with_note(advice)
}

/// `e` as it was written, if it is a name, fields of one, or a call of such
/// on such and numbers without brackets; `None` for anything else.
///
/// Depth: one frame for each argument and field, as deep as `e` nests.
fn plain_call(e: &Expr) -> Option<String> {
    let argument = |e: &Expr| match e {
        Expr::Num(n, _) => Some(n.to_string()),
        Expr::App(..) => None,
        _ => plain_call(e),
    };
    match e {
        Expr::Var(name) => Some(name.text.to_string()),
        Expr::Field(inner, field, _) => match **inner {
            Expr::App(..) => None,
            _ => Some(format!("{}.{}", plain_call(inner)?, field.text)),
        },
        Expr::App(function, arg) => Some(format!("{} {}", plain_call(function)?, argument(arg)?)),
        _ => None,
    }
}

/// [`with_at_keyword_note`] for an error from inferring the target: only
/// an unknown name says the word itself didn't resolve, where the note
/// explains why.
pub(super) fn noting_at_keyword(target: &Expr, d: Diagnostic) -> Diagnostic {
    match d.kind == stitchwort_syntax::Kind::UnknownName {
        true => with_at_keyword_note(target, d),
        false => d,
    }
}

/// The note for a `rewrite R at h` that found nothing to rewrite in `h`, when
/// the author may have meant `at` as an argument of `R`: a variable named `at`
/// is in scope, and `R` is still a function whose next
/// argument is of `at`'s type. `None` otherwise, where the reading as the
/// keyword is the only one that fits. `rewrite repeatedly` shares it: a rule
/// that finds nothing is skipped there, so the note goes on the error the
/// unchanged target gives when it doesn't fit the goal.
pub(super) fn at_argument_note(cx: &mut Ctx, rule: &RewriteRule, target: &Expr) -> Option<String> {
    let written = match target {
        Expr::Num(n, _) => Some(n.to_string()),
        _ => plain_call(target),
    };
    let at = Expr::Var(AstName {
        text: "at".into(),
        span: target.span(),
    });
    let fits = crate::undo::only_to_say(cx, |cx| {
        let Ok((_, at_ty)) = infer(cx, &at) else {
            return false;
        };
        let next = infer(cx, &rule.proof)
            .and_then(|(proof, ty)| insert(cx, proof, ty))
            .and_then(|(_, ty)| Ok(force(&cx.g(), ty)?));
        match next {
            Ok(Value::Pi(_, Icit::Explicit, domain, _, _)) => {
                crate::undo::unify(cx, &domain, &at_ty).unwrap_or(false)
            }
            _ => false,
        }
    });
    let (is_read, with) = match written {
        Some(target) => (format!("`{target}` after it is"), format!("`at {target}`")),
        None => ("what follows it is".into(), "`at` and what follows".into()),
    };
    fits.then(|| {
        format!(
            "`at` is the rewrite keyword, so {is_read} read as the hypothesis to rewrite, \
             not as an argument of the rule, which could take the variable `at` as its next \
             argument. To pass it, bracket the rule together with {with}, or rename the variable"
        )
    })
}

/// `rewrite p at h then t` and `rewrite p at h`: the rules rewrite the type
/// of `h`, and `t` (if any) is checked with `h` rebound to the result.
fn rewrite_at(cx: &mut Ctx, expr: &Expr, expected: Option<&Value>) -> Result<(Term, Value)> {
    let Expr::Rewrite {
        rules,
        target: Some(target),
        body,
        keyword,
        at,
        end,
        span,
        ..
    } = expr
    else {
        unreachable!("only called on a rewrite with a target");
    };
    let extra = [Some(*keyword), *at, end.then()]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    let name = match &**target {
        Expr::Var(n) if cx.lookup(&n.text).is_some() || cx.local(&n.text)?.is_some() => Some(n),
        _ => None,
    };
    if body.is_some() && name.is_none() {
        return Err(target_not_a_name("rewrite", rules, target));
    }
    let place = Place::Target(name.map(|n| n.text.as_str()));
    let (fact, ty) = infer(cx, target).map_err(|d| noting_at_keyword(target, d))?;
    let (fact, ty) = insert(cx, fact, ty)?;
    let budget = search_budget(cx);
    let mut remaining = budget;
    let mut stats = Stats::default();
    let mut ty = match cx.e.tables.interfaces.is_empty() {
        true => ty,
        false => crate::interfaces::find_ready_dictionaries(cx, &ty, None)?.unwrap_or(ty),
    };
    let mut term = fact;
    let mut outcome = Ok(());
    // As in a goal `rewrite`: rules a guard's refinement left nothing to
    // find, skipped if the proof checks without them.
    let mut pointless: Vec<(usize, Diagnostic)> = Vec::new();
    let mut order: Vec<usize> = (0..rules.len()).collect();
    let mut at_rule = 0;
    while let Some(&index) = order.get(at_rule) {
        if put_off(cx, rules, &mut order, at_rule, place, &ty, &mut remaining)? {
            continue;
        }
        at_rule += 1;
        let rule = &rules[index];
        let before = cx.e.records_steps(rule.span).then(|| ty.clone());
        match rewrite_once(
            cx,
            rule,
            index,
            place,
            &ty,
            None,
            None,
            &mut remaining,
            &mut stats,
            None,
        ) {
            Err(e)
                if e.did_not_apply == Some(DidNotApply::RewriteNothing)
                    && refined_by_guard(cx, rule, place)? =>
            {
                pointless.push((index, e));
            }
            Ok(steps) => {
                note_made(cx, rule);
                let used = cx.e.take_rule();
                let mut shown_ty = None;
                for step in steps {
                    ty = step.goal;
                    shown_ty = step.shown_goal;
                    term = Term::transport(
                        Rc::new(step.motive),
                        Rc::new(term),
                        Rc::new(step.proof),
                        ProofMark::Unknown,
                    );
                }
                if before.is_some() {
                    let note = rule_step(
                        rule.span,
                        (index, rules.len()),
                        before,
                        shown_ty.as_ref().unwrap_or(&ty),
                        used,
                        extra.clone(),
                    );
                    cx.e.note_step(
                        cx,
                        crate::goals::StepNote {
                            target: Some(
                                name.map_or_else(|| "the term".into(), |n| n.text.clone()),
                            ),
                            ..note
                        },
                    );
                }
            }
            Err(e) => {
                // `at` follows the last rule, whichever found nothing.
                let unknown_head = e.kind == Kind::RewriteUnknownHead;
                let note = match rules.last() {
                    Some(last)
                        if unknown_head || e.did_not_apply == Some(DidNotApply::RewriteNothing) =>
                    {
                        at_argument_note(cx, last, target)
                    }
                    _ => None,
                };
                outcome = Err(match note {
                    Some(note) => {
                        let mut e = e;
                        // The arguments it says to write may be those that are
                        // there, after the `at`.
                        if unknown_head {
                            e.notes.clear();
                        }
                        e.with_note(note)
                    }
                    None => e,
                });
                break;
            }
        }
    }
    report(*span, rules.len(), &stats, budget - remaining);
    outcome?;
    if !pointless.is_empty() {
        let skipped = Snapshot::take(cx);
        let goals = cx.e.pending_goals();
        return match close_at(cx, body.as_deref(), name, expected, term, ty) {
            Ok(done) => {
                let finished = cx.e.pending_goals() == goals;
                let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
                for (index, _) in &pointless {
                    let warning = guard_refined_warning(expr, *index, pointless.len(), finished);
                    let at = warning.labels.first().map(|l| l.span);
                    if !(warnings.iter())
                        .any(|w| w.code == warning.code && w.labels.first().map(|l| l.span) == at)
                    {
                        warnings.push(warning);
                    }
                }
                Ok(done)
            }
            Err(e) if fatal(&e) => Err(e),
            // Without them it fails too: the rule's own error is the one to
            // report.
            Err(_) => {
                skipped.restore(cx);
                Err(pointless.swap_remove(0).1)
            }
        };
    }
    close_at(cx, body.as_deref(), name, expected, term, ty)
}

/// The rest of a `rewrite … at`, once its rules have run: `term`, of type
/// `ty`, compared with the goal, or `body` checked with the target rebound.
fn close_at(
    cx: &mut Ctx,
    body: Option<&Expr>,
    name: Option<&AstName>,
    expected: Option<&Value>,
    term: Term,
    ty: Value,
) -> Result<(Term, Value)> {
    let Some(body) = body else {
        let Some(expected) = expected else {
            return Ok((term, ty));
        };
        return match crate::check::compare(cx, term, &ty, expected) {
            Err(e) if e.code == "E-TYPE-MISMATCH" => Err(e.with_note(format!(
                "after `rewrite … at`, {} is `{}`",
                match name {
                    Some(n) => format!("`{}`", n.text),
                    None => "the term".into(),
                },
                cx.show(&ty)
            ))),
            result => Ok((result?, expected.clone())),
        };
    };
    let name = name.expect("checked above");
    let ty_term = cx.quote_folded(&ty)?;
    let mark = cx.mark();
    let x: stitchwort_core::Name = name.text.as_str().into();
    let result = cx
        .define(
            Some(&name.text),
            x.clone(),
            ty,
            ty_term.clone(),
            term.clone(),
        )
        .and_then(|()| match expected {
            Some(t) => check(cx, body, t).map(|b| (b, t.clone())),
            None => infer(cx, body),
        });
    cx.reset(mark);
    let (body, block_ty) = result?;
    Ok((Term::let_(x, ty_term, term, body), block_ty))
}

/// `rewrite` against a goal. One that fails while the goal holds an unknown
/// the declaration will still settle waits for it, whole, and tries again
/// (`queue::tactic_or_wait`; docs/proposals/postponement.md, step 4.2).
pub(crate) fn check_rewrite(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let _scope = stitchwort_core::open_counts::scope("rewrite");
    crate::queue::tactic_or_wait(cx, expr, expected, rewrite_goal)
        .map_err(|d| note_tuple_part(resource_in_rewrite(d, expr), expr))
}

/// `(rewrite fact, ())` where the `()` was meant as the tuple's next part:
/// after a `rewrite` the comma starts another rule. Said where such a rule
/// can't be one, because it proves no equation or nothing says what it
/// proves (`byComputing`).
fn note_tuple_part(d: Diagnostic, expr: &Expr) -> Diagnostic {
    let Expr::Rewrite {
        rules,
        target: None,
        body: None,
        repeatedly: None,
        end: RewriteEnd::WithoutThen { bracketed: true },
        ..
    } = expr
    else {
        return d;
    };
    let at_later_rule = d.labels.first().is_some_and(|label| {
        rules
            .iter()
            .skip(1)
            .any(|rule| rule.proof.span() == label.span)
    });
    if !at_later_rule || !matches!(d.kind, Kind::RewriteNotEquation | Kind::CannotInfer) {
        return d;
    }
    d.with_note(
        "in `(rewrite p, q)`, `q` is another rule of the `rewrite`: if it is meant as a part of \
         a tuple, put the `rewrite` in brackets of its own, `((rewrite p), q)`",
    )
}

/// [`check_rewrite`]'s rewrite itself, retried without the partial unfold
/// if it fails after one of its rules kept a result of it
/// ([`crate::unfold_path::retried`]): a partly folded goal can make a later
/// rule, or the term after `then`, fail where the goal unfolded didn't
/// (SW-4419: `staleBlocks` in `tools/fmt`'s `PrintHangProofs.stepColumn`,
/// after `Bool.andFalse glue` had left `past` folded). Failing that, once
/// more with the calls a rule isn't about left alone ([`shown_only_retried`]).
fn rewrite_goal(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    shown_only_retried(
        cx,
        expr,
        Some(expected),
        |cx| {
            crate::unfold_path::retried(
                cx,
                |cx| rewrite_goal_once(cx, expr, expected),
                || report_retried(expr.span()),
            )
        },
        |cx| rewrite_goal_noted(cx, expr, expected),
    )
}

/// The most steps [`shown_only_retried`]'s further try may take, or half of
/// what the declaration has left: it may check the proof after `then` for the
/// first time.
const SHOWN_ONLY_STEPS: u64 = 1_000_000_000;

/// The rules of `expr`, by their spans, in order: with those of the goal
/// `rewrite`s that its `then`s come to directly, since `rewrite p then
/// rewrite q` is `rewrite p, q`.
fn chained_rules(expr: &Expr) -> Vec<Span> {
    let mut spans = Vec::new();
    let mut next = Some(expr);
    while let Some(Expr::Rewrite {
        rules,
        target,
        repeatedly: None,
        body,
        ..
    }) = next
    {
        if target.is_some() && !spans.is_empty() {
            break;
        }
        spans.extend(rules.iter().map(|rule| rule.span));
        next = match target {
            Some(_) => None,
            None => body.as_deref(),
        };
    }
    spans
}

/// `usual`, every way there is of making the `rewrite` `expr`; and where that
/// fails because a rule found nothing after a rule before it opened a call,
/// `again` from where it started, with the rules before it replacing only what
/// the goal shows ([`as_shown`]).
///
/// A rule replaces the copies of its left side hidden in calls too, by opening
/// the calls (`as_written`), and proofs count on that. But a later rule may be
/// about such a call: `rewrite rows, columns`, by `a / width = b / width` and
/// `a % width = b % width`, had `a % width` opened by `rows`, since a
/// remainder is defined by the quotient, and `columns` then found nothing
/// (SW-5243). Which of the two is meant shows only when the later rule is
/// looked for, so the hidden copies are replaced first, as they always were,
/// and a `rewrite` that checks that way is unchanged.
///
/// Not where a failure tells the caller something a proof would hide:
/// `rewrite repeatedly` skips the rule, `cases` splits on, and a goal with an
/// unknown is waited for. The rules after the one that found nothing, and the
/// proof after them, were never come to, so nested `rewrite`s don't multiply
/// the tries; and the chain that [`chained_rules`] gives is tried again once,
/// by its first `rewrite`. If this fails too, `usual`'s error stands, unless
/// this found the rule that `usual` didn't: then that error would blame a rule
/// that is right.
///
/// Where the goal shows the left side of a rule before it nowhere, only inside
/// calls, that rule still opens all of them, and the one that found nothing is
/// not found this time either. Then `again` is run a last time with such rules
/// put off until after it ([`put_off`]), as `rewrite q, p` would make them; that
/// was added later, so only where the definition fails without
/// ([`crate::further::Checks::allowed_alone`], SW-8955).
fn shown_only_retried<T>(
    cx: &mut Ctx,
    expr: &Expr,
    goal: Option<&Value>,
    usual: impl FnOnce(&mut Ctx) -> Result<T>,
    again: impl Fn(&mut Ctx) -> Result<T>,
) -> Result<T> {
    let rules = chained_rules(expr);
    let heard = |cx: &Ctx| {
        let places = cx.e.decl.rewrite_places.borrow();
        rules.iter().any(|rule| places.chained.contains(rule))
    };
    if rules.len() < 2 || heard(cx) {
        return usual(cx);
    }
    let before = Box::new((Snapshot::take(cx), cx.written_goal.clone()));
    (cx.e.decl.rewrite_places.borrow_mut().chained).extend(&rules);
    let first = usual(cx);
    let opened_before = cx.e.decl.rewrite_places.borrow_mut().take_opened(&rules);
    let (error, missed) = match (first, opened_before) {
        (Err(error), Some(missed))
            if !fatal(&error)
                && (error.labels.first()).is_some_and(|label| label.span == rules[missed]) =>
        {
            (error, missed)
        }
        (first, _) => return first,
    };
    let told = cx.failure_skips_rule
        || if_step_barred(cx)
        || match goal {
            Some(goal) => crate::queue::search_pending_in(cx, goal)?.is_some(),
            None => false,
        }
        || crate::cases::left_to_last_try(cx);
    if told {
        return Err(error);
    }
    let (snapshot, written) = *before;
    let said = snapshot.restore_saying(cx);
    cx.written_goal = written;
    let before = Snapshot::take(cx);
    let fired = crate::retries::fire(crate::retries::Site::RewriteShown, None, &error);
    let (second, mut found) = shown_only(cx, &rules, missed, false, SHOWN_ONLY_STEPS, &again);
    let second = match second {
        Ok(Some(done)) => {
            fired.outcome(&Ok(()));
            return Ok(done);
        }
        Err(e) if fatal(&e) && !crate::undo::recoverable(cx, &e) => return fired.finish(Err(e)),
        Ok(None) => None,
        Err(e) => Some(e),
    };
    fired.outcome::<()>(&Err(second.as_ref().unwrap_or(&error).clone()));
    crate::undo::recovered(cx);
    let mut undone = before.restore_saying(cx);
    let mut second = second;
    let same_rewrite = matches!(expr, Expr::Rewrite { rules, .. } if missed < rules.len());
    if !found && same_rewrite && !second.as_ref().is_some_and(fatal) {
        let (at, total) = (expr.span(), crate::known_arms::steps(cx.e));
        if let Some(steps) = (cx.e.decl.further).allowed_alone(at, total, SHOWN_ONLY_STEPS) {
            let before = Snapshot::take(cx);
            let (third, third_found) = shown_only(cx, &rules, missed, true, steps, &again);
            let took = crate::known_arms::steps(cx.e).saturating_sub(total);
            (cx.e.decl.further).tried(at, third_found, took);
            if third_found {
                // What was tried for them before, in their written order, failed
                // for that order only: they aren't what is wrong.
                for rule in &rules[..=missed] {
                    (cx.e.decl.further).tried(*rule, true, 0);
                }
            }
            match third {
                Ok(Some(done)) => return Ok(done),
                Err(e) if fatal(&e) && !crate::undo::recoverable(cx, &e) => return Err(e),
                Ok(None) => {
                    cx.e.decl.further.ran_out();
                    before.restore(cx);
                }
                Err(e) => {
                    crate::undo::recovered(cx);
                    undone = before.restore_saying(cx);
                    if third_found {
                        (second, found) = (Some(e), true);
                    }
                }
            }
        }
    }
    Err(match second {
        // The rule that found nothing is right, and the mistake is what this
        // try came to.
        Some(second) if found && !fatal(&second) => undone.again_with(cx, second),
        Some(second) => said.again_after(cx, error, &undone.with(second)),
        None => said.again_with(cx, error),
    })
}

/// `again`, within `steps`, with the rules before the one at `missed`
/// replacing only what the goal shows, and with `late` those that it doesn't
/// show put off until after that one; and whether that one found something
/// (with `late`, and those before it).
fn shown_only<T>(
    cx: &mut Ctx,
    rules: &[Span],
    missed: usize,
    late: bool,
    steps: u64,
    again: impl Fn(&mut Ctx) -> Result<T>,
) -> (Result<Option<T>>, bool) {
    {
        let mut places = cx.e.decl.rewrite_places.borrow_mut();
        places.chained.extend(rules);
        places.shown_only.extend(&rules[..missed]);
        if late {
            places.late.push(rules[missed]);
        }
    }
    let g = cx.g();
    let done = g.machine.budget.tentative(|| {
        g.machine.budget.tighten(steps);
        again(cx)
    });
    let mut places = cx.e.decl.rewrite_places.borrow_mut();
    let made = |rule: &Span| places.made.contains(rule);
    // One put off that finds nothing after the later one either isn't right.
    let found = made(&rules[missed]) && (!late || rules[..missed].iter().all(made));
    places.take_opened(rules);
    places.shown_only.retain(|rule| !rules.contains(rule));
    places.late.retain(|rule| !rules.contains(rule));
    (done, found)
}

/// Whether the rule at `at` in `order`, the order in which `rules` are made,
/// was moved behind a later one: it is to be put off, since that one found
/// nothing after it ([`shown_only`]), and the goal doesn't show its left side.
/// Those put off keep their order.
fn put_off(
    cx: &mut Ctx,
    rules: &[RewriteRule],
    order: &mut Vec<usize>,
    at: usize,
    place: Place,
    goal: &Value,
    remaining: &mut u64,
) -> Result<bool> {
    let index = order[at];
    let behind = {
        let places = cx.e.decl.rewrite_places.borrow();
        if !places.shown_only.contains(&rules[index].span) {
            return Ok(false);
        }
        (order.iter().skip(at + 1)).position(|&i| places.late.contains(&rules[i].span))
    };
    let Some(behind) = behind else {
        return Ok(false);
    };
    let snapshot = Snapshot::take(cx);
    let mut stats = Stats::default();
    let shown = as_shown(cx, &rules[index], place, goal, remaining, &mut stats)?.is_some();
    snapshot.restore(cx);
    if shown {
        return Ok(false);
    }
    let missed = order[at + 1 + behind];
    order.remove(at);
    let after = at + behind + 1;
    let others = order[after..].iter().take_while(|&&i| i < missed).count();
    order.insert(after + others, index);
    Ok(true)
}

/// Notes that `rule` didn't leave every call of the goal as it was: it opened
/// one, or took the goal as it computes.
fn note_opened(cx: &Ctx, rule: &RewriteRule) {
    let mut places = cx.e.decl.rewrite_places.borrow_mut();
    if places.chained.contains(&rule.span) {
        places.opened.push(rule.span);
    }
}

/// Notes that `rule` found something.
fn note_made(cx: &Ctx, rule: &RewriteRule) {
    let mut places = cx.e.decl.rewrite_places.borrow_mut();
    if places.chained.contains(&rule.span) {
        places.made.push(rule.span);
    }
}

/// `rule`'s rewrite where the goal shows its left side, with every call it is
/// hidden in left as it is, for a rule that [`shown_only_retried`] says is to
/// be made so. `None`, with everything undone, for any other rule, and where
/// the goal doesn't show it: then a call has to be opened.
fn as_shown(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    goal: &Value,
    remaining: &mut u64,
    stats: &mut Stats,
) -> Result<Option<Step>> {
    if !(cx.e.decl.rewrite_places.borrow().shown_only).contains(&rule.span) {
        return Ok(None);
    }
    let snapshot = Snapshot::take(cx);
    let equation = elaborate_rule(cx, rule, place)?;
    let readings = [Reading::AsWritten, Reading::Folded];
    let shown = as_written::shown(cx, rule, place, &equation, goal, readings, remaining)?;
    if let Some(replaced) = shown
        && let Some(step) = replaced.step
    {
        stats.add(&replaced.stats);
        return Ok(Some(step));
    }
    snapshot.restore(cx);
    Ok(None)
}

/// Prints that the `rewrite` at `span` is made again without the partial
/// unfold, when `STITCHWORT_REWRITE_METRICS` is set.
fn report_retried(span: Span) {
    crate::metrics::emit(
        "STITCHWORT_REWRITE_METRICS",
        "rewrite-retried: without-partial-unfold",
        format_args!("{}..{}", span.start, span.end),
    );
}

/// [`rewrite_goal_inner`], with the `W-REWRITE-UNCONFIRMED` its rules left
/// attached to the error as a note when it fails: the failed attempt's
/// warnings are dropped, and the unchecked copy may be why it failed.
fn rewrite_goal_once(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    as_written_first(cx, expr, |cx| rewrite_goal_noted(cx, expr, expected))
}

/// A goal `rewrite` that a tactic wrote (`cases` at a sealed call), once: with
/// none of the second ways of one that a proof wrote, which would each make
/// the tactic's work after its `then` again.
pub(crate) fn rewrite_goal_once_only(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    // The goal as written is the proof's, not this one.
    let written = cx.written_goal.take();
    let result = rewrite_goal_inner(cx, expr, goal);
    cx.written_goal = written;
    result
}

/// What the `rewrite`s being checked noted of the places their rules took
/// ([`as_written_first`]), each by its rule's span.
#[derive(Default)]
pub(crate) struct Places {
    /// The rules of the `rewrite`s that are listening: only theirs are noted.
    watched: Vec<Span>,
    /// The rules being tried again, which take a place that fits as written
    /// before one that fits only by computing.
    as_written: Vec<Span>,
    /// The rules whose unknowns a place that fits only by computing solved,
    /// while another place fits as written.
    alternatives: Vec<Span>,
    /// The rules whose unknowns were solved with a value the goal doesn't
    /// write, with that place and the left side it was taken as, shown.
    invented: Vec<(Span, String, String)>,
    /// The rules of the chains of `rewrite`s being made
    /// ([`shown_only_retried`]): of the next four, only theirs are noted.
    chained: Vec<Span>,
    /// The rules that opened a call of the goal, or took it as it computes.
    opened: Vec<Span>,
    /// The rules that found something.
    made: Vec<Span>,
    /// The last rule that found nothing.
    missed: Option<Span>,
    /// The rules being made again, that replace only what the goal shows.
    shown_only: Vec<Span>,
    /// Of the rules after those, the ones that such a rule is put off until
    /// after where the goal doesn't show it ([`put_off`]).
    late: Vec<Span>,
    /// How many `rewrite`s inside one another are listening.
    depth: usize,
    /// How many second tries the outermost of them and those inside it have
    /// made.
    tries: usize,
    /// Whether a second try is running.
    trying: bool,
    /// Whether one of them has said of its failure what a rule took a place
    /// as: said once, by the innermost.
    said: bool,
}

/// The part of [`Places`] that the `rewrite`s inside one another share.
#[derive(Clone, Copy)]
pub(crate) struct SecondTries {
    tries: usize,
    said: bool,
}

impl Places {
    pub(crate) fn is_empty(&self) -> bool {
        self.watched.is_empty()
            && self.as_written.is_empty()
            && self.alternatives.is_empty()
            && self.invented.is_empty()
            && self.chained.is_empty()
            && self.opened.is_empty()
            && self.made.is_empty()
            && self.missed.is_none()
            && self.shown_only.is_empty()
            && self.late.is_empty()
            && self.depth == 0
            && self.tries == 0
            && !self.trying
            && !self.said
    }

    /// Ends the watch on `rules`, a chain's: which of them found nothing last,
    /// if one before it opened a call.
    fn take_opened(&mut self, rules: &[Span]) -> Option<usize> {
        let missed = (self.missed).and_then(|m| rules.iter().position(|rule| *rule == m));
        let found = missed.filter(|&m| rules[..m].iter().any(|rule| self.opened.contains(rule)));
        if missed.is_some() {
            self.missed = None;
        }
        self.opened.retain(|rule| !rules.contains(rule));
        self.made.retain(|rule| !rules.contains(rule));
        self.chained.retain(|rule| !rules.contains(rule));
        found
    }

    /// How many second tries a `rewrite` checked now would find left.
    pub(crate) fn second_tries_left(&self) -> usize {
        if self.trying {
            0
        } else {
            SECOND_TRIES.saturating_sub(self.tries)
        }
    }

    /// What a search for a message is to leave as it was.
    pub(crate) fn second_tries(&self) -> SecondTries {
        SecondTries {
            tries: self.tries,
            said: self.said,
        }
    }

    pub(crate) fn put_back_second_tries(&mut self, before: SecondTries) {
        self.tries = before.tries;
        self.said = before.said;
    }

    /// Counts `used` second tries made by a check that isn't made again
    /// ([`crate::known_arms`]).
    pub(crate) fn use_second_tries(&mut self, used: usize) {
        if self.depth > 0 {
            self.tries += used.min(self.second_tries_left());
        }
    }
}

/// The steps a second try gets beyond what the first took: enough to find
/// the other place where the first failed early, and for a proof after `then`
/// that the first try didn't come to.
const SECOND_TRY_STEPS: u64 = 1_100_000;

/// The second tries one `rewrite` and those in the proof after its `then`
/// get between them. With none made inside another, a failing chain of
/// `rewrite`s costs at most this many times more than it did, however long.
const SECOND_TRIES: usize = 3;

/// `run`, a goal `rewrite` (`expr`), and where it fails after a rule with
/// unknowns took a place that fits only by computing while another fits as
/// written, once more with such rules taking the place as written first:
/// `rewrite List.sumCons, List.sumCons` on `x + xs.sum + 1 = [1, ..xs].sum +
/// x` has `xs.sum` computing to the same as `[0, ..xs].sum`, before the
/// place that was meant. Only then, and kept only if it checks: a `rewrite`
/// that checks as it always has is unchanged, and one that fails either way
/// fails with the first try's error, with nothing run a third time. A
/// failure after a rule made up a value the goal doesn't write says so.
///
/// A `rewrite` checked inside a second try gets none of its own, and the
/// outermost one and those after its `then` share [`SECOND_TRIES`], so a
/// failing chain costs a constant times what it did, not a power of its
/// length.
fn as_written_first(
    cx: &mut Ctx,
    expr: &Expr,
    run: impl Fn(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    let Expr::Rewrite {
        rules,
        repeatedly: None,
        ..
    } = expr
    else {
        return run(cx);
    };
    let mine = |span: &Span| rules.iter().any(|rule| rule.span == *span);
    let forget = |cx: &Ctx, watched: bool| {
        let mut places = cx.e.decl.rewrite_places.borrow_mut();
        places.alternatives.retain(|span| !mine(span));
        places.invented.retain(|(span, ..)| !mine(span));
        places.as_written.retain(|span| !mine(span));
        if !watched {
            places.watched.retain(|span| !mine(span));
        }
    };
    // Checked again inside its own check (a retry further out is not: it
    // has returned): left as it is.
    if cx.e.decl.rewrite_places.borrow().watched.iter().any(mine) {
        return run(cx);
    }
    {
        let mut places = cx.e.decl.rewrite_places.borrow_mut();
        places.watched.extend(rules.iter().map(|rule| rule.span));
        places.depth += 1;
    }
    let forget = |cx: &Ctx, watched: bool| {
        forget(cx, watched);
        if !watched {
            let mut places = cx.e.decl.rewrite_places.borrow_mut();
            places.depth -= 1;
            if places.depth == 0 {
                places.tries = 0;
                places.said = false;
            }
        }
    };
    let before = Snapshot::take(cx);
    let budget = &cx.e.kernel.machine.budget;
    let (left, saved) = (budget.work_left(), crate::known_arms::saved(cx.e));
    let first = run(cx);
    let mut error = match first {
        Err(error) if !fatal(&error) => error,
        done => {
            forget(cx, false);
            return done;
        }
    };
    let (alternative, invented) = {
        let places = cx.e.decl.rewrite_places.borrow();
        (
            places.alternatives.iter().any(mine),
            (places.invented.iter().find(|(span, ..)| mine(span))).cloned(),
        )
    };
    let noted = |cx: &Ctx, error: Diagnostic| match &invented {
        Some((span, place, taken))
            if !std::mem::replace(&mut cx.e.decl.rewrite_places.borrow_mut().said, true) =>
        {
            error
                .with_label(
                    *span,
                    format!("this took `{place}` as `{taken}`, which it is only by computing"),
                )
                .with_note(
                    "a rule with nothing after its name takes the first place that fits, \
                     computing if it must; to rewrite another place, give the rule its arguments",
                )
        }
        _ => error,
    };
    let allowed = {
        let places = cx.e.decl.rewrite_places.borrow();
        !places.trying && places.tries < SECOND_TRIES
    };
    if !alternative || !allowed {
        let error = noted(cx, error);
        forget(cx, false);
        return Err(error);
    }
    crate::metrics::emit(
        "STITCHWORT_REWRITE_METRICS",
        "rewrite-as-written-first: tried",
        format_args!("{}..{}", expr.span().start, expr.span().end),
    );
    let said = before.restore_saying(cx);
    let before = Snapshot::take(cx);
    forget(cx, true);
    {
        let mut places = cx.e.decl.rewrite_places.borrow_mut();
        places.as_written.extend(rules.iter().map(|rule| rule.span));
        places.tries += 1;
        places.trying = true;
    }
    // What the first took of the steps that `limited` counts, and those of the
    // arms it didn't check again. Not what was done aside, as a message's
    // comparisons are: how an error is worded would then decide whether the
    // second try succeeds.
    let g = cx.g();
    let arms = crate::known_arms::saved(cx.e).saturating_sub(saved);
    let spent = left.saturating_sub(g.machine.budget.work_left());
    let mut steps = (spent.saturating_add(arms)).saturating_add(SECOND_TRY_STEPS);
    let allowed = steps;
    let second = g.machine.budget.limited(&mut steps, || run(cx));
    crate::metrics::emit(
        "STITCHWORT_REWRITE_METRICS",
        "rewrite-as-written-first: took",
        format_args!(
            "{}..{} steps={} of={allowed} first={spent}",
            expr.span().start,
            expr.span().end,
            allowed - steps
        ),
    );
    cx.e.decl.rewrite_places.borrow_mut().trying = false;
    forget(cx, true);
    match second {
        Ok(Some(term)) => {
            forget(cx, false);
            crate::metrics::emit(
                "STITCHWORT_REWRITE_METRICS",
                "rewrite-as-written-first: kept",
                format_args!("{}..{}", expr.span().start, expr.span().end),
            );
            return Ok(term);
        }
        Err(e) if fatal(&e) && cx.g().machine.budget.exhausted().is_some() => {
            forget(cx, false);
            return Err(e);
        }
        Ok(None) => {
            before.restore(cx);
            said.again(cx);
        }
        Err(e) => {
            let second = before.restore_saying(cx).with(e);
            error = said.again_after(cx, error, &second);
        }
    }
    let error = noted(cx, error);
    forget(cx, false);
    Err(error)
}

/// Whether `t` fits `pattern`, a rule's left side with unknowns of its own
/// (those from `rule_metas` on), as both are written: the same heads down
/// to each unknown, with nothing unfolded or computed. Parts of the pattern
/// that hold no unknown are not compared: the unifier's to judge.
fn fits_as_written(pattern: &Term, t: &Term, rule_metas: usize) -> bool {
    // Depth: the pattern's, a rule's left side as read back. A rule's type
    // can compute it to a long list; the attempt that comes before unifies
    // it, and stops at the stack guard first.
    let (pattern, t) = (pattern.strip_loc(), t.strip_loc());
    let open = |p: &Term| {
        p.subterms()
            .any(|(p, _)| matches!(p, Term::Meta(m) if *m >= rule_metas))
    };
    if matches!(pattern, Term::Meta(_)) || !open(pattern) {
        return true;
    }
    let Some(head) = key(pattern, 0) else {
        return true;
    };
    if key(t, 0) != Some(head) {
        return false;
    }
    fn parts(t: &Term) -> Vec<&Term> {
        match t {
            Term::Ctor(_, _, parts) | Term::Data(_, parts) => {
                parts.iter().map(|part| &**part).collect()
            }
            _ => t.spine().1,
        }
    }
    let (wanted, given) = (parts(pattern), parts(t));
    wanted.len() == given.len()
        && (wanted.iter().zip(&given)).all(|(p, t)| fits_as_written(p, t, rule_metas))
}

/// [`rewrite_goal_inner`], with the `W-REWRITE-UNCONFIRMED` its rules left
/// attached to the error as a note when it fails.
fn rewrite_goal_noted(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let result = rewrite_goal_inner(cx, expr, expected);
    let Err(error) = result else {
        return result;
    };
    let span = expr.span();
    let warnings = cx.e.attempt.lambda_warnings.borrow();
    let unconfirmed = warnings.iter().find(|w| {
        w.code == as_written::UNCONFIRMED
            && (w.labels.first())
                .is_some_and(|l| span.start <= l.span.start && l.span.end <= span.end)
    });
    match unconfirmed {
        Some(w) => Err(error.with_note(format!(
            "{} ({}): {}",
            w.message,
            w.code,
            w.notes.get(1).map_or("", String::as_str)
        ))),
        None => Err(error),
    }
}

fn rewrite_goal_inner(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let Expr::Rewrite {
        rules,
        target,
        body,
        keyword,
        at,
        end,
        span,
        ..
    } = expr
    else {
        unreachable!("only called on a rewrite");
    };
    if matches!(
        expr,
        Expr::Rewrite {
            repeatedly: Some(_),
            ..
        }
    ) {
        return Ok(repeatedly::rewrite_repeatedly(cx, expr, Some(expected))?.0);
    }
    if target.is_some() {
        return Ok(rewrite_at(cx, expr, Some(expected))?.0);
    }
    let extra = [Some(*keyword), *at, end.then()]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    let budget = search_budget(cx);
    let mut remaining = budget;
    let mut stats = Stats::default();
    let mut written = cx.written_goal.take();
    // A dictionary the goal mentions whose type is known is found first, so
    // what it adds or compares computes (`xs.sumBy f`'s `+`).
    let mut goal = match cx.e.tables.interfaces.is_empty() {
        true => expected.clone(),
        false => crate::interfaces::find_ready_dictionaries(cx, expected, None)?
            .unwrap_or_else(|| expected.clone()),
    };
    let mut steps: Vec<Step> = Vec::new();
    let mut outcome = Ok(());
    // The rules that found nothing because a guard's refinement already
    // replaced what they rewrite: skipped, if the proof checks without them.
    let mut pointless: Vec<(usize, Diagnostic)> = Vec::new();
    let mut order: Vec<usize> = (0..rules.len()).collect();
    let mut at_rule = 0;
    while let Some(&index) = order.get(at_rule) {
        if put_off(
            cx,
            rules,
            &mut order,
            at_rule,
            Place::Goal,
            &goal,
            &mut remaining,
        )? {
            continue;
        }
        at_rule += 1;
        let rule = &rules[index];
        match rewrite_once(
            cx,
            rule,
            index,
            Place::Goal,
            &goal,
            written.take(),
            body.as_deref(),
            &mut remaining,
            &mut stats,
            None,
        ) {
            Err(e)
                if e.did_not_apply == Some(DidNotApply::RewriteNothing)
                    && refined_by_guard(cx, rule, Place::Goal)? =>
            {
                pointless.push((index, e));
            }
            Ok(found) => {
                note_made(cx, rule);
                let used = cx.e.take_rule();
                let before = cx.e.records_steps(rule.span).then(|| goal.clone());
                let mut shown_goal = None;
                for step in found {
                    goal = step.goal.clone();
                    shown_goal = step.shown_goal.clone();
                    steps.push(step);
                }
                if before.is_some() {
                    let note = rule_step(
                        rule.span,
                        (index, rules.len()),
                        before,
                        shown_goal.as_ref().unwrap_or(&goal),
                        used,
                        extra.clone(),
                    );
                    cx.e.note_step(cx, note);
                }
            }
            Err(e) => {
                outcome = Err(e);
                break;
            }
        }
    }
    report(*span, rules.len(), &stats, budget - remaining);
    outcome?;
    if !pointless.is_empty() {
        let skipped = Snapshot::take(cx);
        let goals = cx.e.pending_goals();
        return match close_rewrite(cx, body.as_deref(), rules, &goal, steps) {
            Ok(term) => {
                let finished = cx.e.pending_goals() == goals;
                let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
                for (index, _) in &pointless {
                    let warning = guard_refined_warning(expr, *index, pointless.len(), finished);
                    let at = warning.labels.first().map(|l| l.span);
                    if !(warnings.iter())
                        .any(|w| w.code == warning.code && w.labels.first().map(|l| l.span) == at)
                    {
                        warnings.push(warning);
                    }
                }
                Ok(term)
            }
            Err(e) if fatal(&e) => Err(e),
            // Without them it fails too: the rule's own error is the one to
            // report.
            Err(_) => {
                skipped.restore(cx);
                Err(pointless.swap_remove(0).1)
            }
        };
    }
    if !steps.last().is_some_and(|step| step.kept_if) {
        return close_rewrite(cx, body.as_deref(), rules, &goal, steps);
    }
    // The last rule took an `if` to its branch, and the branch may hold an
    // `if` on the same test (`if a: p then (if b: p then … else …) else …`),
    // which the step left as it was. Where the rest fails on that, the rule
    // is applied to each such `if` in turn, as writing it again would, so
    // that one `rewrite` reaches what one `match` or `cases` does. Only
    // then: a proof that checks without it is unchanged.
    let before = Snapshot::take(cx);
    let failed = match close_rewrite(cx, body.as_deref(), rules, &goal, steps.clone()) {
        Err(e) if !fatal(&e) => e,
        closed => return closed,
    };
    // With no `if` left on the rule's test, the failure and what it noted
    // stand: nothing is run again, so a chain of such steps that fails costs
    // what it did.
    let test = &steps.last().expect("a step").sides.0;
    if !holds_if_on(cx, &goal, test)? {
        return Err(failed);
    }
    before.restore(cx);
    let rule = &rules[*order.last().expect("a step's rule")];
    let taken = steps.len();
    while steps.len() < taken + NESTED_IFS {
        let attempt = Snapshot::take(cx);
        let found = rewrite_once(
            cx,
            rule,
            rules.len(),
            Place::Goal,
            &goal,
            None,
            body.as_deref(),
            &mut remaining,
            &mut stats,
            None,
        );
        match found {
            Ok(found) if !found.is_empty() && found.iter().all(|step| step.kept_if) => {
                cx.e.take_rule();
                goal = found.last().expect("not empty").goal.clone();
                steps.extend(found);
            }
            Err(e) if fatal(&e) => return Err(e),
            Ok(_) | Err(_) => {
                attempt.restore(cx);
                break;
            }
        }
    }
    if steps.len() == taken {
        return Err(failed);
    }
    close_rewrite(cx, body.as_deref(), rules, &goal, steps)
}

/// Whether `goal`, as it computes, holds an `if` on a decision
/// ([`crate::carry::elim_helper`]) whose test is `test`.
fn holds_if_on(cx: &Ctx, goal: &Value, test: &Value) -> Result<bool> {
    let g = cx.g();
    let Some(helper) = crate::carry::elim_helper(&g) else {
        return Ok(false);
    };
    let test = cx.quote_unfolded(test)?;
    let goal = cx.quote_unfolded(goal)?;
    Ok(goal.subterms().any(|(t, under)| {
        let (head, args) = t.spine_icit();
        matches!(head.strip_loc(), Term::Def(id) if *id == helper)
            && args.len() == 7
            && crate::matching::same_shifted(&test, args[5].0, under, 0)
    }))
}

/// How many `if`s inside one another, on one test, a rule of `rewrite` takes
/// to their branches after the first.
const NESTED_IFS: usize = 8;

/// The rest of a goal `rewrite` once its rules have run: `body` (or
/// `byComputing` without one) checked against the goal they left, carried
/// back through `steps`.
fn close_rewrite(
    cx: &mut Ctx,
    body: Option<&Expr>,
    rules: &[RewriteRule],
    goal: &Value,
    steps: Vec<Step>,
) -> Result<Term> {
    let goal = goal.clone();
    let base = match body {
        Some(body) => match check(cx, body, &goal) {
            Err(e) if e.code == "E-TYPE-MISMATCH" || e.code == "E-REFL" => {
                return Err(with_occurrence_notes(cx, e, &steps, &goal));
            }
            result => result?,
        },
        None => {
            let rfl = Expr::Var(AstName {
                text: crate::check::BY_COMPUTING.into(),
                span: rules.last().expect("a rule").span,
            });
            // The `byComputing` is the compiler's, at the last rule's span: noting it
            // would replace that rule's own reference.
            match crate::Elaborator::unnoted_in(cx, |cx| check(cx, &rfl, &goal)) {
                Err(e) if e.code == "E-REFL" => {
                    let e = e.with_note(format!(
                        "this is the goal after rewriting; `rewrite p` without `then` closes it with `byComputing`: `{}`",
                        cx.show_opened(&goal).0
                    ));
                    return Err(with_occurrence_notes(cx, e, &steps, &goal));
                }
                result => result?,
            }
        }
    };
    let mut term = base;
    for step in steps.into_iter().rev() {
        term = Term::transport(
            Rc::new(step.motive),
            Rc::new(term),
            Rc::new(step.proof),
            ProofMark::Unknown,
        );
    }
    Ok(term)
}

/// `e`, a failure after a goal `rewrite`, with a note for each way the
/// rewrite plausibly caused it (docs/proposals/rewrite-occurrence.md §6.4):
/// a rule that replaced several occurrences, and a rule with unknowns that
/// left another instance of its left side in the goal. The search of the
/// new goal for leftovers runs only here, on the error path.
fn with_occurrence_notes(cx: &Ctx, e: Diagnostic, steps: &[Step], goal: &Value) -> Diagnostic {
    let mut e = e;
    if let Some(step) = steps.iter().find(|s| s.occurrences >= 2) {
        let lhs = cx.show(&step.sides.0);
        let rule = match &step.rule_text {
            Some(name) => format!("`rewrite {name}`"),
            None => "the rule".into(),
        };
        e = e.with_note(format!(
            "{rule} replaced {} occurrences of `{lhs}`; to rewrite only some of them, state \
             the equation for that part and rewrite by it",
            step.occurrences
        ));
    }
    for step in steps.iter().filter(|s| s.open) {
        let Ok(Some(left)) = leftover_instance(cx, &step.sides.0, goal) else {
            continue;
        };
        let (fixed, again) = match &step.rule_text {
            Some(name) => (
                format!("`rewrite {name}`"),
                format!(" (`rewrite {name}, {name}`)"),
            ),
            None => ("the rule".into(), String::new()),
        };
        return e.with_note(format!(
            "{fixed} fixed its unknowns at its first match, `{}`; `{left}` is another instance \
             it left: write the rule again for it{again}",
            cx.show(&step.sides.0)
        ));
    }
    e
}

/// The first subterm of `goal`, outside any binder, with the head and
/// number of arguments of `lhs` (a rule's left side as matched) that isn't
/// `lhs` itself, shown.
fn leftover_instance(cx: &Ctx, lhs: &Value, goal: &Value) -> Result<Option<String>> {
    let lhs_term = cx.quote_unfolded(lhs)?;
    let Some(wanted) = key(&lhs_term, 0) else {
        return Ok(None);
    };
    let goal_term = cx.quote_unfolded(goal)?;
    for (t, under) in goal_term.subterms() {
        if under == 0 && key(t, 0).as_ref() == Some(&wanted) && !same(t, &lhs_term) {
            return Ok(Some(cx.show(&cx.eval(t)?)));
        }
    }
    Ok(None)
}

/// Whether `rule`, which found nothing in the goal, is about the condition
/// of a guard that refined the goal (`matching::refined_guard`): its left
/// side, computed, contains the condition, which the refinement replaced
/// with `True` or `False` (`rewrite g` with the guard's own fact, or a
/// guarded definition's equation, `rewrite clamp.eq1 limit n g`). Whatever
/// elaborating the rule did is undone.
fn refined_by_guard(cx: &mut Ctx, rule: &RewriteRule, place: Place) -> Result<bool> {
    let guards: Vec<(usize, Term)> = {
        let refined = cx.e.decl.guard_refined.borrow();
        (cx.scrutinees.iter())
            .filter(|(_, _, span, _, _)| refined.contains(span))
            .map(|(base, normal, ..)| (*base, normal.clone()))
            .collect()
    };
    if guards.is_empty() {
        return Ok(false);
    }
    let g = cx.g();
    let snapshot = Snapshot::take(cx);
    let outcome = (|| -> Result<bool> {
        let equation = elaborate_rule(cx, rule, place)?;
        let lhs = cx.quote_unfolded(&equation.lhs)?;
        let depth = cx.level();
        for (base, normal) in guards {
            let normal = normal.shift(&g, depth - base, 0)?;
            if crate::matching::occurs(&normal, &lhs) {
                return Ok(true);
            }
        }
        Ok(false)
    })();
    snapshot.restore(cx);
    match outcome {
        Err(e) if fatal(&e) => Err(e),
        Err(_) => Ok(false),
        found => found,
    }
}

/// `L-REWRITE-UNNEEDED` for rule `index` of the goal rewrite `expr`,
/// one of `pointless` such rules (D3701). Its label covers what the quick
/// fix drops: the whole `rewrite … then` when every rule is pointless (or
/// the `rewrite` itself, which the fix replaces with `byComputing`, when
/// it has no `then`; for `at h` the fix leaves `h`), else the rule and the comma beside it.
/// `finished` if what follows checked with no goal left open.
fn guard_refined_warning(
    expr: &Expr,
    index: usize,
    pointless: usize,
    finished: bool,
) -> Diagnostic {
    let Expr::Rewrite {
        rules,
        keyword,
        end: ending,
        target,
        ..
    } = expr
    else {
        unreachable!("only called on a rewrite");
    };
    let rule = rules[index].span;
    let (start, end) = if pointless == rules.len() {
        let last = rules.last().expect("a rule").span;
        let bare = target.as_ref().map_or(last.end, |t| t.span().end);
        (keyword.start, ending.then().map_or(bare, |t| t.end))
    } else if let Some(next) = rules.get(index + 1) {
        (rule.start, next.span.start)
    } else {
        (rules[index - 1].span.end, rule.end)
    };
    Diagnostic::warning(
        crate::rewrite_then::GUARD_REFINED,
        match target {
            Some(_) => "this rule finds nothing: the guard above already replaced its condition in the fact",
            None => "this rule finds nothing: the guard above already replaced its condition in the goal",
        },
    )
    .with_label(
        Span {
            file: rule.file,
            start,
            end,
        },
        "nothing to rewrite here: drop this",
    )
    .with_note(format!(
        "a guard in a proof's `match` refines the goal as `match` on its condition does, so a \
         rewrite by the guard's fact, or by an equation that has the condition, is no longer \
         needed{}",
        // An open goal checks with it or without.
        if finished {
            "; the proof checks without it"
        } else {
            ""
        }
    ))
    .with_note("the quick fix \"Drop the rewrite\" does it (docs/syntax.md, pattern guards)")
}

/// A rule's step, for a probe: the goal before and after it.
fn rule_step(
    head: Span,
    index: (usize, usize),
    before: Option<Value>,
    after: &Value,
    rule: Option<Value>,
    extra: Vec<Span>,
) -> crate::goals::StepNote {
    crate::goals::StepNote {
        form: crate::goals::StepForm::RewriteRule,
        head,
        index: Some(index),
        before,
        after: after.clone(),
        after_term: None,
        adds: Vec::new(),
        rule,
        parts: Vec::new(),
        target: None,
        extra,
    }
}

/// The unknowns in `term`: the `auto` proofs still to be found.
fn pending_metas(term: &Term) -> Vec<usize> {
    term.subterms()
        .filter_map(|(t, _)| {
            if let Term::Meta(m) = t {
                Some(*m)
            } else {
                None
            }
        })
        .collect()
}

/// One rule's rewrite of the goal (or of a target's type).
#[derive(Clone)]
struct Step {
    /// `x _ => G[x]`.
    motive: Term,
    /// For the goal, proves `rhs = lhs`, which `J` takes the base `G[rhs]`
    /// along. For a target, proves `lhs = rhs`, which `J` takes the target
    /// `G[lhs]` along.
    proof: Term,
    /// `G[rhs]`: what the rest of the `rewrite` proves (or the target's new
    /// type).
    goal: Value,
    /// [`shown_after`] of this step's goal, for the steps view only: it
    /// keeps a sum the motive read back as `Succ` printed `base + k`
    /// (SW-2924). `goal`, which elaboration uses, is unchanged.
    shown_goal: Option<Value>,
    /// The rule's two sides as used, its unknowns solved: what
    /// `rewrite repeatedly` replaces in the goal as written.
    sides: Box<(Value, Value)>,
    /// How many occurrences of the left side this step replaced, and
    /// whether the rule had unknowns of its own that matching solved; for
    /// the notes of a failure after the rewrite ([`leftover_notes`]).
    occurrences: u64,
    open: bool,
    /// The rule as written after `rewrite` (`<- h`), when it is a name.
    rule_text: Option<String>,
    /// Whether the step took an `if` to its branch ([`Carrying::KeepingIf`]).
    kept_if: bool,
}

/// What the searches did, for [`report`].
#[derive(Default)]
struct Stats {
    /// Subterms the search looked at.
    visited: u64,
    /// ...with the right head and number of arguments.
    keyed: u64,
    /// ...that mention a variable bound inside the goal.
    bound: u64,
    /// Matches found by syntax alone.
    syntactic: u64,
    /// Comparisons by type and conversion.
    conversions: u64,
    /// Candidates the same as one already found not to be an occurrence,
    /// and so not compared again ([`Search::rejected`]).
    cache_hits: u64,
    /// Occurrences replaced.
    matched: u64,
}

impl Stats {
    fn add(&mut self, other: &Stats) {
        self.visited += other.visited;
        self.keyed += other.keyed;
        self.bound += other.bound;
        self.syntactic += other.syntactic;
        self.conversions += other.conversions;
        self.cache_hits += other.cache_hits;
        self.matched += other.matched;
    }
}

fn report(span: Span, rules: usize, stats: &Stats, steps: u64) {
    if !crate::metrics::env_on("STITCHWORT_REWRITE_METRICS") {
        return;
    }
    eprintln!(
        "rewrite-metrics: at={}..{} rules={rules} visited={} keyed={} bound={} syntactic={} \
         conversions={} matched={} steps={steps} cache_hits={}",
        span.start,
        span.end,
        stats.visited,
        stats.keyed,
        stats.bound,
        stats.syntactic,
        stats.conversions,
        stats.matched,
        stats.cache_hits
    );
}

/// A rule as an equation `lhs = rhs`, and a proof of it the way `J` takes
/// it: for the goal `rhs = lhs`; for a target, or inside a function
/// argument, `lhs = rhs`.
#[derive(Clone)]
struct Equation {
    carrier: Value,
    lhs: Value,
    rhs: Value,
    to_lhs: Term,
    /// Metavariables from this index on were made for the rule, and only
    /// they may be solved by matching.
    rule_metas: usize,
    /// The rule's unknowns that may stand for proofs of its premises, in
    /// order: once it has matched, those still unknown are proved
    /// ([`discharge`]).
    premises: Vec<Premise>,
}

/// An unknown of a rule that may stand for a proof: a `_` written in it, or
/// an explicit argument left off its end.
#[derive(Clone)]
struct Premise {
    /// The metavariable, applied to the variables in scope.
    meta: Term,
    ty: Value,
    /// The parameter's name, for a trailing argument.
    name: Option<stitchwort_core::Name>,
}

impl Equation {
    /// Whether the left side, read back as `lhs`, has unknowns of the
    /// rule's own (its `_`s) for matching to find. Only then can it match an
    /// occurrence that uses a variable bound inside the goal: one without
    /// would have to compute that variable away, which is never worth the
    /// search ([`under`]).
    fn open(&self, lhs: &Term) -> bool {
        lhs.subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if *m >= self.rule_metas))
    }

    /// The equation with its left side opened one step, where that is a call
    /// again: `Json.valueOf data` at the type `Reason` calls the reader in
    /// `Reason`'s instance, and that is what a goal shows once a definition
    /// around it has been computed with the instance in hand (SW-9266). Only
    /// the outermost call: what is inside is compared by computing.
    fn opened(&self, cx: &mut Ctx) -> Result<Option<Equation>> {
        let Value::Call(id, spine, _) = &self.lhs else {
            return Ok(None);
        };
        if is_call_field(spine) {
            return Ok(None);
        }
        let mut budget = UNCONFIRMED_BUDGET;
        let step = crate::hidden_copies::tried(cx, &mut budget, |cx| {
            Ok(unfold_once(&cx.g(), *id, spine.clone())?)
        })?;
        Ok(match step {
            Some(lhs @ Value::Call(..)) => Some(Equation {
                carrier: self.carrier.clone(),
                lhs,
                rhs: self.rhs.clone(),
                to_lhs: self.to_lhs.clone(),
                rule_metas: self.rule_metas,
                premises: self.premises.clone(),
            }),
            _ => None,
        })
    }

    /// The equation with what has been solved since it was made computed
    /// in its sides and carrier.
    fn refreshed(&self, cx: &Ctx) -> Result<Equation> {
        let refresh = |v: &Value| crate::interfaces::refresh(cx, v);
        Ok(Equation {
            carrier: refresh(&self.carrier)?,
            lhs: refresh(&self.lhs)?,
            rhs: refresh(&self.rhs)?,
            to_lhs: self.to_lhs.clone(),
            rule_metas: self.rule_metas,
            premises: self.premises.clone(),
        })
    }
}

/// The mismatch flipping the rule's proof for a rewrite of the goal (the
/// parameter `dom` is `EqFlipped`'s proof argument). The flip is the
/// compiler's own call, never written in the source. It fails to fit when
/// the proof's type has an unknown applied to arguments (a function the
/// lemma takes, as `Map.getAlter`'s `f`) that nothing in the rule fixes.
pub(super) fn flip_mismatch(cx: &Ctx, proof: &Piped, dom: &Value) -> Diagnostic {
    let unknown_function = |v: &Value| {
        cx.quote_folded(v).is_ok_and(|t| {
            t.subterms()
                .any(|(t, _)| matches!(t, Term::App(..)) && matches!(t.spine().0, Term::Meta(_)))
        })
    };
    if unknown_function(&proof.ty) || unknown_function(dom) {
        return Diagnostic::error(
            "E-TYPE-MISMATCH",
            "`rewrite` couldn't work out a function this rule takes",
        )
        .with_label(
            proof.span,
            "this rule's equation has a function argument that is left to be inferred, and the \
             goal doesn't determine it",
        )
        .with_note(
            "write that argument out: in a proof about a program's lambda, write the program's \
             lambda again (docs/syntax.md, \"Clause lambdas\")",
        );
    }
    crate::check::made_mismatch(
        cx,
        proof,
        dom,
        "`rewrite` turning the rule's equation around",
    )
}

/// Elaborates the rule into an [`Equation`], in `cx`'s context: under a
/// binder, its `_`s may stand for terms that mention the bound variables.
/// Explicit arguments left off the end are unknowns, as if written `_`
/// (`rewrite Nat.addComm` is `rewrite Nat.addComm _ _`).
fn elaborate_rule(cx: &mut Ctx, rule: &RewriteRule, place: Place) -> Result<Equation> {
    // A `rewrite` inside the rule's own proof (`e (rewrite ok)`) is no rule
    // of the `rewrite repeatedly` this one may be listed in: it is inside a
    // rule's proof instead, where the list says whether it takes an `if` to
    // its branch ([`if_step_barred`]).
    let skips = std::mem::replace(&mut cx.failure_skips_rule, false);
    let inside = cx.in_rule_proof;
    cx.in_rule_proof = inside || skips;
    let equation = elaborate_rule_proof(cx, rule, place);
    cx.failure_skips_rule = skips;
    cx.in_rule_proof = inside;
    equation
}

/// Whether `hole` is a premise in `cx`, its rule's context: made with as
/// many variables in scope, those that it and its type mention being the
/// same in both. The `_` of `let gives := e => e.snd.lemma _` is made when
/// the rule `gives x` resumes the `e.snd` that the `let` left waiting, with
/// `e` at the level where the rule's context has `gives`: read there, its
/// type would be about `gives`.
///
/// A context that isn't the rule's or under it is one that a `let` of the
/// rule's was adopted from, so the first `let` they don't share is where
/// they part.
fn means_the_same_in(cx: &Ctx, hole: &crate::state::LoggedHole) -> Result<bool> {
    let level = cx.level();
    if hole.lets.len() != level {
        return Ok(false);
    }
    let parts = hole
        .lets
        .iter()
        .zip(cx.lets.iter())
        .position(|pair| !match pair {
            (None, None) => true,
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        });
    let Some(shared) = parts else {
        return Ok(true);
    };
    let ty = cx.quote_or_written(&hole.ty)?;
    Ok(!(0..level - shared).any(|ix| hole.hole.mentions(ix) || ty.mentions(ix)))
}

/// `d`, a rule's own error, with a note where it is that nothing is called
/// `repeatedly` and the rule is a call of it: `rewrite repeatedly rule`, whose
/// rules need brackets. A rule that is called `repeatedly` has no such error.
fn without_brackets_note(rule: &RewriteRule, d: Diagnostic) -> Diagnostic {
    let mut head = &rule.proof;
    let mut argument = None;
    while let Expr::App(f, x) = head {
        (head, argument) = (f, Some(x));
    }
    let Expr::Var(name) = head else {
        return d;
    };
    if name.text != "repeatedly"
        || d.kind != stitchwort_syntax::Kind::UnknownName
        || d.primary_span() != Some(name.span)
    {
        return d;
    }
    // A rule with arguments, `repeatedly (f x)` or `repeatedly f x`, is
    // left for the writer to put in.
    let one = matches!(&rule.proof, Expr::App(f, _) if matches!(**f, Expr::Var(_)));
    let shown = (argument.filter(|_| one))
        .and_then(|x| plain_call(x))
        .unwrap_or_else(|| "rule, …".to_string());
    d.with_note(format!(
        "the rules of `rewrite repeatedly` go in brackets: `rewrite repeatedly [{shown}]`"
    ))
}

/// Proves the `[auto]` proofs in `ty`, a rule's type, that were made before
/// the rule's own unknowns (from `rule_metas` on) and wait for the end of the
/// declaration; whether any was. In `let whole := List.toNonEmptyToList xs`
/// the left side `xs.toNonEmpty.toList` has such a proof, that `xs` isn't
/// empty. Only the rule's own unknowns may be solved by matching, so with this
/// one still open the left side was no term of the goal, whose own proofs are
/// known (SW-9427).
fn prove_waiting(cx: &mut Ctx, ty: &Value, rule_metas: usize) -> Result<bool> {
    let waiting = cx.e.proofs_waiting_before(rule_metas);
    if waiting.is_empty() || cx.written_without_unknowns(ty)? {
        return Ok(false);
    }
    let mentioned = pending_metas(&cx.quote_folded(ty)?);
    cx.e.prove_now(&|m| waiting.contains(&m) && mentioned.contains(&m))
}

/// [`elaborate_rule`]'s work.
fn elaborate_rule_proof(cx: &mut Ctx, rule: &RewriteRule, place: Place) -> Result<Equation> {
    if rule.unfold {
        return repeatedly::unfold_equation(cx, rule);
    }
    let g = cx.g();
    let rule_metas = cx.metas().metas.borrow().len();
    let outer = cx.e.decl.hole_log.replace(Some(Vec::new()));
    let queued = cx.e.attempt.queue.len();
    let inferred = infer(cx, &rule.proof).and_then(|(proof, ty)| insert(cx, proof, ty));
    let logged = cx.e.decl.hole_log.replace(outer).unwrap_or_default();
    let (mut proof, mut ty) = inferred.map_err(|d| without_brackets_note(rule, d))?;
    // What the rule itself left waiting (a record literal whose type only
    // its field names say) is settled first, defaults included, scoped to
    // the rule: the search can't wait for its own pattern (invariant 7,
    // D2087; `queue.rs`). Computed again if anything was: what was stuck on
    // the rule's checks computes now.
    if crate::Elaborator::settle_rule(cx, queued, rule_metas, cx.level())? {
        ty = cx.eval(&cx.quote_folded(&ty)?)?;
    }
    if prove_waiting(cx, &ty, rule_metas)? {
        ty = cx.eval(&cx.quote_folded(&ty)?)?;
    }
    let mut premises = Vec::new();
    for hole in logged {
        if means_the_same_in(cx, &hole)? {
            premises.push(Premise {
                meta: hole.hole,
                ty: hole.ty,
                name: None,
            });
        }
    }
    let written_ty = ty.clone();
    while let Value::Pi(name, Icit::Explicit, domain, rest, _) = force(&g, ty.clone())? {
        // `¬P`, where `P` is that a test is `True`, is the rule that it is
        // `False` (`x ∉ s`, as `x ∈ s` is the rule that it is `True`).
        if let Some((says_false, equation, _)) = crate::facts::other_value(cx, proof.clone(), &ty)?
        {
            (proof, ty) = (says_false, equation);
            break;
        }
        let meta = cx.fresh_meta_of(&domain);
        let value = cx.eval(&meta)?;
        premises.push(Premise {
            meta: meta.clone(),
            ty: (*domain).clone(),
            name: Some(name.clone()),
        });
        (proof, ty) = insert(cx, Term::app(proof, meta), rest.apply(&g, value)?)?;
    }
    let forced = force(&g, ty.clone())?;
    let Value::Eq(carrier, left, right) = forced.clone() else {
        if matches!(forced, Value::Neutral(Head::Meta(_), _)) {
            return Err(Diagnostic::error(
                "E-REWRITE-RULE",
                "this rule's type isn't known yet",
            )
            .with_label(rule.proof.span(), "nothing here fixes its type")
            .with_note(
                "give the rule's type: write the proof with one, `(h: a = b)`, or bind it in a \
                 `let` with a stated type",
            ));
        }
        let mut diagnostic =
            Diagnostic::error("E-REWRITE-RULE", "`rewrite` needs a proof of an equation")
                .with_kind(Kind::RewriteNotEquation)
                .with_label(
                    rule.proof.span(),
                    format!(
                        "this has type `{}`, which isn't an equation",
                        cx.show(&written_ty)
                    ),
                )
                .with_note(
                    "a rule may leave off arguments at its end, but what it proves then must \
                     be an equation",
                );
        if matches!(
            forced,
            Value::Data(d, _) if g.env.registry().is_data(Builtin::Iff, d)
        ) {
            diagnostic = diagnostic.with_note(
                "an `↔` isn't an equation: rewrite with one direction's proof, or use \
                 `.forward` / `.backward` to move a fact across it",
            );
        }
        return Err(diagnostic);
    };
    let carrier = (*carrier).clone();
    let (lhs, rhs) = if rule.reverse {
        ((*right).clone(), (*left).clone())
    } else {
        ((*left).clone(), (*right).clone())
    };
    // For the goal, `J` carries the base `G[rhs]` along a proof of
    // `rhs = lhs`; for a target, the target `G[lhs]` along `lhs = rhs`.
    let to_lhs = if rule.reverse == matches!(place, Place::Goal) {
        proof
    } else {
        let piped = Piped {
            term: proof,
            ty: ty.clone(),
            span: rule.proof.span(),
            origin: PipeOrigin::Made(flip_mismatch),
        };
        lemma(cx, Builtin::EqFlipped, &[piped])?
    };
    Ok(Equation {
        carrier,
        lhs,
        rhs,
        to_lhs,
        rule_metas,
        premises,
    })
}

/// Proves the premises of a rule that has matched which matching left
/// unknown, in order: each by a hypothesis in scope of its type (the facts
/// a congruence lemma gives among them), or else by `arithmetic`, or else by
/// computing it ([`crate::denied::holds`]). The last
/// `recent` variables are those bound by the functions the rule is inside,
/// for the message.
fn discharge(
    cx: &mut Ctx,
    rule: &RewriteRule,
    equation: &Equation,
    recent: usize,
    remaining: &mut u64,
) -> Result<()> {
    let g = cx.g();
    for premise in &equation.premises {
        let value = cx.eval(&premise.meta)?;
        if !matches!(force(&g, value.clone())?, Value::Neutral(Head::Meta(_), _)) {
            continue;
        }
        // Read again, so what matching solved is in it (and computes).
        let ty = force(&g, cx.eval(&cx.quote_unfolded(&premise.ty)?)?)?;
        // An unknown type is nothing to look for.
        if matches!(ty, Value::Neutral(Head::Meta(_), _)) || !is_proof_type(cx, &ty)? {
            continue;
        }
        if by_hypothesis(cx, &value, &ty, equation.rule_metas, remaining)? {
            continue;
        }
        // `rewrite repeatedly` skips a rule whose premise isn't proved.
        let chains = !cx.failure_skips_rule;
        if let Some(proof) = crate::omega::prove_rule_premise(cx, &ty, rule.span, false, chains)? {
            let proof = cx.eval(&proof)?;
            if cx.unify(&value, &proof)? {
                continue;
            }
        }
        if let Some(proof) = premise_from_arms(cx, &ty, rule.span)? {
            let proof = cx.eval(&proof)?;
            if cx.unify(&value, &proof)? {
                continue;
            }
        }
        // Last, so that only a rule that would be refused pays for it.
        if chains && let Some(proof) = crate::denied::holds(cx, &ty)? {
            let proof = cx.eval(&proof)?;
            if cx.unify(&value, &proof)? {
                continue;
            }
        }
        return Err(unproved_premise(
            cx,
            rule,
            premise,
            equation.rule_metas,
            recent,
        ));
    }
    Ok(())
}

/// The most steps [`premise_from_arms`] may take.
const ARMS_STEPS: u64 = 2_000_000;

/// The premise `ty` of the rule at `at` by `arithmetic` with what the arms
/// above a catch-all say, which it is first tried without: only where the
/// definition fails without ([`crate::further::Checks::allowed_alone`],
/// SW-8253), and not where a failure makes the caller skip the rule, as
/// `rewrite repeatedly` does.
fn premise_from_arms(cx: &mut Ctx, ty: &Value, at: Span) -> Result<Option<Term>> {
    if cx.failure_skips_rule || crate::cases::left_to_last_try(cx) || !below_other_arms(cx)? {
        return Ok(None);
    }
    let total = crate::known_arms::steps(cx.e);
    let Some(steps) = (cx.e.decl.further).allowed_alone(at, total, ARMS_STEPS) else {
        return Ok(None);
    };
    let snapshot = Snapshot::take(cx);
    let before = cx.g().machine.budget.total_work();
    let tried = crate::omega::within_try(cx, crate::omega::try_limits(steps), |cx| {
        crate::omega::prove_rule_premise(cx, ty, at, true, false)
    });
    let took = cx.g().machine.budget.total_work() - before;
    let found = matches!(tried, Some(Ok(Some(_))));
    (cx.e.decl.further).tried(at, found, took);
    tried.unwrap_or_else(|| {
        snapshot.restore(cx);
        cx.e.decl.further.ran_out();
        Ok(None)
    })
}

/// Whether a number in scope is known not to be what arms above are for.
fn below_other_arms(cx: &Ctx) -> Result<bool> {
    let g = cx.g();
    for value in cx.env.iter() {
        let apart = stitchwort_core::value::apart_of(&force(&g, value.clone())?);
        if !apart.numbers(&g).is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `ty` is the type of proofs: an equation, a proposition, or a
/// call of a definition whose result is one (`List.Mem x xs`), or of a
/// local variable (a hypothesis or a lambda's parameter) whose type ends in
/// `Prop` (`p x` for `p: Nat → Prop`).
pub(crate) fn is_proof_type(cx: &Ctx, ty: &Value) -> Result<bool> {
    if crate::patlet::proposition(cx, ty)? {
        return Ok(true);
    }
    let g = cx.g();
    Ok(match force(&g, ty.clone())? {
        Value::Neutral(Head::Def(d), spine) => {
            let (params, result) = crate::decreasing::split_pis(g.def(d).ty(), None);
            params.len() == spine.len()
                && matches!(result.strip_loc(), Term::Sort(stitchwort_core::Sort::Prop))
        }
        Value::Neutral(Head::Var(level, _, _), spine) => {
            // A variable's own type, applied to the spine's arguments.
            let Some(mut var_ty) = cx.types.get(level).cloned() else {
                return Ok(false);
            };
            for elim in spine.iter() {
                let Elim::App(arg, _) = elim else {
                    return Ok(false);
                };
                let Value::Pi(_, _, _, cod, _) = force(&g, var_ty)? else {
                    return Ok(false);
                };
                var_ty = cod.apply(&g, arg.clone())?;
            }
            matches!(force(&g, var_ty)?, Value::Sort(stitchwort_core::Sort::Prop))
        }
        _ => false,
    })
}

/// Solves the unknown `value` of type `ty` with a hypothesis in scope of
/// that type, the latest first; whether one was found.
fn by_hypothesis(
    cx: &mut Ctx,
    value: &Value,
    ty: &Value,
    rule_metas: usize,
    remaining: &mut u64,
) -> Result<bool> {
    let g = cx.g();
    for level in (0..cx.level()).rev() {
        let hypothesis = cx.types[level].clone();
        let proof = cx.env[level].clone();
        let snapshot = Snapshot::take(cx);
        let outcome = g.machine.budget.limited(remaining, || -> Result<bool> {
            Ok(cx.unify(ty, &hypothesis)? && cx.unify(value, &proof)?)
        });
        match outcome {
            Ok(Some(true))
                if snapshot
                    .solved_since(cx)
                    .into_iter()
                    .all(|m| m >= rule_metas) =>
            {
                return Ok(true);
            }
            Err(e) if fatal(&e) => return Err(e),
            _ => snapshot.restore(cx),
        }
    }
    Ok(false)
}

/// `E-REWRITE-PREMISE`: a premise of a rule that matched, which nothing in
/// scope proves.
fn unproved_premise(
    cx: &Ctx,
    rule: &RewriteRule,
    premise: &Premise,
    rule_metas: usize,
    recent: usize,
) -> Diagnostic {
    let shown_ty = shown(cx, &premise.ty);
    let what = match &premise.name {
        Some(name) if !matches!(name.as_ref(), "_" | "") => format!("`{name}: {shown_ty}`"),
        _ => format!("`{shown_ty}`"),
    };
    let mut error =
        Diagnostic::rewrite_premise(format!("`rewrite` can't prove the rule's premise {what}"))
            .with_label(
                rule.proof.span(),
                format!("this rule matched, but nothing proves its premise {what}"),
            )
            .with_note(
                "a premise left as `_`, or left off the end, is proved by a hypothesis in scope of \
         exactly its type, or else by `arithmetic` or by computing it; none of them did",
            );
    let level = cx.level();
    let facts: Vec<String> = (level - recent..level)
        .filter(|&l| is_proof_type(cx, &cx.types[l]).unwrap_or(false))
        .map(|l| format!("`{}: {}`", cx.names[l], shown(cx, &cx.types[l])))
        .collect();
    error = if facts.is_empty() && recent > 0 {
        error.with_note(
            "the congruence lemma used to rewrite inside this function gives no facts about its \
             variables",
        )
    } else if !facts.is_empty() {
        error.with_note(format!(
            "the facts the congruence lemma gives inside this function: {}",
            facts.join(", ")
        ))
    } else {
        error
    };
    let unknown = cx.quote_unfolded(&premise.ty).is_ok_and(|t| {
        t.subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if *m >= rule_metas))
    });
    if unknown {
        error = error.with_note(
            "matching the rule didn't determine all of this premise: give the arguments it              mentions",
        );
    }
    error.with_note("give the proof in the rule instead, in that argument's place")
}

/// How `rewrite repeatedly` asks [`rewrite_once`] to search.
pub(super) struct Repeated<'a> {
    /// Only the goal as written ([`as_written::first`]): no comparison by
    /// computing, no calls opened on the path to an occurrence
    /// ([`crate::unfold_path`]), and nothing inside functions passed to calls.
    pub(super) written_only: bool,
    /// The goal, forced and read back, when the caller has it already.
    pub(super) computed: Option<&'a Term>,
    /// Set where that read-back is too much big-number work to do unless a
    /// search needs it: where the one that does leaves it for the others.
    pub(super) unread: Option<&'a OnceCell<Term>>,
}

/// What the search as written gives for a rule with no unknowns in a goal
/// with none ([`closed_as_written`]).
enum AsWritten {
    Found(Vec<Step>),
    /// The left side isn't there as written, or a copy of it is hidden.
    Absent,
    /// It couldn't say, or has nothing to look for.
    Unsettled,
}

/// [`rewrite_once`] for a hypothesis that is an equation (`same: x = y`,
/// `rewrite <- same`), in a goal with no unknowns, where the search as
/// written keeps its result ([`as_written::first`]): what the usual path
/// gives then, without first reading the goal back unfolded, which the
/// search as written uses only to find today's instance of a rule with
/// unknowns of its own, and a hypothesis has none. In a goal about a large
/// program (two runs' values made equal, in a two-run walk) that read-back
/// is most of the rewrite's cost (SW-4469), and so it is in a goal about
/// `Float.Model.roundRatio` on a variable (`Float.Theory.roundGrid`'s
/// `rewrite n0` and `rewrite r`, 1.22 M nodes each, SW-4600). `None`
/// otherwise, with everything undone, so that the usual path runs from where
/// this started.
fn hypothesis_as_written(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    goal: &Value,
    remaining: &mut u64,
    stats: &mut Stats,
) -> Result<Option<Vec<Step>>> {
    let Expr::Var(name) = &rule.proof else {
        return Ok(None);
    };
    if rule.unfold || cx.local(&name.text)?.is_some() {
        return Ok(None);
    }
    let Some(level) = cx.lookup(&name.text) else {
        return Ok(None);
    };
    let Value::Eq(..) = force(&cx.g(), cx.types[level].clone())? else {
        return Ok(None);
    };
    match cx.within_words(|| cx.quote_folded(goal))? {
        Some(goal) if !pending_metas(&goal).is_empty() => return Ok(None),
        Some(_) => {}
        None if cx.written_without_unknowns(goal)? => {}
        None => {
            if !pending_metas(&cx.quote_folded(goal)?).is_empty() {
                return Ok(None);
            }
        }
    }
    match closed_as_written(cx, rule, place, goal, true, remaining, stats)? {
        AsWritten::Found(steps) => Ok(Some(steps)),
        AsWritten::Absent | AsWritten::Unsettled => Ok(None),
    }
}

/// [`hypothesis_as_written`] for any rule, where reading the goal or the left
/// side back unfolded is too much big-number work to do unless it must be
/// (`Nat.bitLengthWhen False n + 1`, whose call heads for 2^(2^64), SW-7616):
/// for a rule with no unknowns of its own, in a goal with none, the usual
/// path too keeps what the search as written finds, whatever those reads
/// give. `None` for any other rule. `written_only` is
/// [`Repeated::written_only`], where a left side that isn't there as written
/// is the usual path's `E-REWRITE-NOTHING`.
fn huge_as_written(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    goal: &Value,
    written_only: bool,
    remaining: &mut u64,
    stats: &mut Stats,
) -> Result<Option<Vec<Step>>> {
    if rule.unfold || !cx.written_without_unknowns(goal)? {
        return Ok(None);
    }
    let snapshot = Snapshot::take(cx);
    let equation = elaborate_rule(cx, rule, place)?;
    let closed = cx.written_without_unknowns(&equation.lhs)?
        && cx.written_without_unknowns(&equation.rhs)?
        && cx.written_without_unknowns(&equation.carrier)?;
    // A generated arm equation may have nothing to replace, as in
    // [`rewrite_once`].
    let closed = closed && !computing_arm_equation(cx, rule, &equation)?;
    snapshot.restore(cx);
    if !closed {
        return Ok(None);
    }
    match closed_as_written(cx, rule, place, goal, !written_only, remaining, stats)? {
        AsWritten::Found(steps) => Ok(Some(steps)),
        AsWritten::Absent if written_only => Err(not_as_written()),
        AsWritten::Absent | AsWritten::Unsettled => Ok(None),
    }
}

/// `E-REWRITE-NOTHING` for a rule looked for only as written.
fn not_as_written() -> Diagnostic {
    Diagnostic::rewrite_nothing("the rule's left side isn't in the goal as written")
}

/// The rewrite by `rule`, which has no unknowns, in a goal with none, where
/// the search as written keeps its result; otherwise everything is undone
/// ([`hypothesis_as_written`]). `on_path` as for [`as_written::first`].
fn closed_as_written(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    goal: &Value,
    on_path: bool,
    remaining: &mut u64,
    stats: &mut Stats,
) -> Result<AsWritten> {
    let snapshot = Snapshot::take(cx);
    let budget = *remaining;
    // A side too large to read back unfolded (`settles: settle x k 3000 =
    // Some y`) falls back as well, with what the run had noted about where
    // it ran out kept for the usual path's report.
    let ran_out_in = cx.g().machine.budget.take_ran_out_in();
    cx.g().machine.budget.set_ran_out_in(ran_out_in);
    let mut found = Stats::default();
    let mut absent = false;
    let outcome = (|| -> Result<Option<Step>> {
        let equation = elaborate_rule(cx, rule, place)?;
        let lhs_term = match cx.within_words(|| cx.quote_unfolded(&equation.lhs))? {
            Some(lhs_term) => Some(lhs_term),
            // Only an unknown would settle it below.
            None if cx.written_without_unknowns(&equation.lhs)? => None,
            None => Some(cx.quote_unfolded(&equation.lhs)?),
        };
        if lhs_term.is_some_and(|t| key(&t, 0).is_none() || equation.open(&t)) {
            return Ok(None);
        }
        match as_written::first(cx, rule, place, &equation, goal, None, remaining, on_path)? {
            as_written::First::Kept(replaced) => {
                found = replaced.stats;
                Ok(replaced.step)
            }
            as_written::First::Not { settled } => {
                absent = settled;
                Ok(None)
            }
            as_written::First::RanOut | as_written::First::PathRanOut => Ok(None),
        }
    })();
    match outcome {
        Ok(Some(step)) => {
            stats.add(&found);
            Ok(AsWritten::Found(vec![step]))
        }
        Err(e) if fatal(&e) && !crate::undo::recoverable(cx, &e) => Err(e),
        failed => {
            if let Err(e) = &failed
                && fatal(e)
            {
                crate::undo::recovered(cx);
                cx.g().machine.budget.set_ran_out_in(ran_out_in);
            }
            snapshot.restore(cx);
            *remaining = budget;
            Ok(match absent {
                true => AsWritten::Absent,
                false => AsWritten::Unsettled,
            })
        }
    }
}

/// One rule's rewrite of the goal (or of a target's type): the occurrences
/// that mention no variable bound inside it, in one step, then those inside
/// functions passed to calls, one step per call ([`under`]).
#[allow(clippy::too_many_arguments)]
fn rewrite_once(
    cx: &mut Ctx,
    rule: &RewriteRule,
    // How many rules of the same `rewrite` came before this one.
    index: usize,
    place: Place,
    goal: &Value,
    written: Option<Term>,
    // The term after `then`, if there is one: a rule that finds nothing can
    // check whether it already proves the goal.
    body: Option<&Expr>,
    remaining: &mut u64,
    stats: &mut Stats,
    // For `rewrite repeatedly`, where a rule that finds nothing is skipped:
    // its error is a bare `E-REWRITE-NOTHING`, without the searches that
    // explain it.
    repeated: Option<&Repeated>,
) -> Result<Vec<Step>> {
    if repeated.is_none()
        && let Some(step) = as_shown(cx, rule, place, goal, remaining, stats)?
    {
        return Ok(vec![step]);
    }
    if repeated.is_none()
        && let Some(steps) = hypothesis_as_written(cx, rule, place, goal, remaining, stats)?
    {
        return Ok(steps);
    }
    let g = cx.g();
    let goal_value = force(&g, goal.clone())?;
    let unread = repeated.and_then(|r| r.unread);
    let known = match repeated.and_then(|r| r.computed) {
        Some(term) => Some(term),
        None => unread.and_then(OnceCell::get),
    };
    let within_words = match (known, unread) {
        (Some(term), _) => Ok(Some(term.clone())),
        (None, Some(_)) => Ok(None),
        (None, None) => cx.within_words(|| cx.quote_unfolded(&goal_value)),
    };
    let read_back = match within_words {
        Ok(Some(term)) => Ok(term),
        Ok(None) => {
            let written_only = repeated.is_some_and(|r| r.written_only);
            let found = huge_as_written(cx, rule, place, goal, written_only, remaining, stats)?;
            if let Some(steps) = found {
                return Ok(steps);
            }
            let read = cx.quote_unfolded(&goal_value);
            if let (Some(unread), Ok(term)) = (unread, &read) {
                let _ = unread.set(term.clone());
            }
            read
        }
        Err(e) => Err(e),
    };
    let mut goal_term = match read_back {
        Ok(term) => term,
        // Too large to read back unfolded, so the usual search can't run:
        // the goal as written, if a rewrite is found there.
        Err(e) if crate::undo::recoverable(cx, &e) => {
            let equation = elaborate_rule(cx, rule, place)?;
            let budget = *remaining;
            // Looked for inside the goal's calls too, unless the caller goes
            // by this rule's failure, as for [`as_written::on_path`].
            let on_path = repeated.is_none()
                && !cx.failure_skips_rule
                && !cx.in_rule_proof
                && !crate::cases::left_to_last_try(cx);
            return unconfirmed(
                cx, rule, place, &equation, goal, on_path, budget, remaining, stats, e,
            );
        }
        Err(e) => return Err(e),
    };
    // An `auto` proof still to be found inside the goal could depend on what
    // is replaced, which only shows once it is found.
    let pending = pending_metas(&goal_term);
    if !pending.is_empty() && cx.e.prove_now(&|m| pending.contains(&m))? {
        goal_term = cx.quote_unfolded(&goal_value)?;
    }
    let before = Snapshot::take(cx);
    let mut equation = elaborate_rule(cx, rule, place)?;
    let lhs_term = cx.quote_unfolded(&equation.lhs)?;
    let Some(key) = key(&lhs_term, 0) else {
        return Err(waiting_head(cx, &lhs_term)?
            .unwrap_or_else(|| unknown_head(cx, rule, place, &equation)));
    };
    // First the calls with occurrences inside the functions passed to them
    // that use the functions' variables, each rewritten by its congruence
    // lemma, a step each; then the occurrences that use no variable bound
    // inside the goal, in one step.
    let mut skipped = under::Skipped::default();
    let level = cx.level();
    let open = equation.open(&lhs_term);
    let search = match open || repeated.is_some() {
        true => None,
        false => not_found::Start::take(cx, rule, index, place, &written, *remaining),
    };
    if let Some(search) = &search
        && let Some(error) = search.known(cx, &equation, goal, remaining)?
    {
        note_missed(cx, rule);
        return Err(error);
    }
    let written_only = repeated.is_some_and(|r| r.written_only);
    let mut again = None;
    let passed_key = key.clone();
    let sites = if open && !written_only {
        let keys = under::Keys {
            computed: key,
            written: under::written_key(cx, &equation.lhs),
        };
        // Inside each function the rule is elaborated again; this one's
        // unknowns (and the `auto` proofs it waits for) would be left
        // unsolved if only those match, so it is made afresh after them.
        before.restore(cx);
        under::sites(cx, rule, &keys, &goal_term, level, remaining, &mut skipped)?
    } else {
        Vec::new()
    };
    let mut steps = Vec::new();
    let mut current = goal_value.clone();
    let mut current_term = goal_term;
    at_sites(
        cx,
        rule,
        place,
        sites,
        (&mut current, &mut current_term),
        &mut steps,
        remaining,
        stats,
    )?;
    if open && !written_only {
        again = Some(Snapshot::take(cx));
        equation = elaborate_rule(cx, rule, place)?;
    }
    let shape = Shape::Whole(&current_term);
    let (replaced, discharged) = if steps.is_empty() {
        let budget = *remaining;
        // A generated arm equation whose left side computes has nothing to
        // replace (function-equations.md §7.3): the call is already its
        // computed form, even where a lazy native keeps it written in the
        // goal (`size [] + n`).
        let arm_computes = computing_arm_equation(cx, rule, &equation)?;
        let first = if arm_computes {
            as_written::First::Not { settled: false }
        } else {
            as_written::first(
                cx,
                rule,
                place,
                &equation,
                goal,
                Some((&current, &current_term)),
                remaining,
                !written_only,
            )?
        };
        match first {
            as_written::First::Kept(replaced) => (*replaced, true),
            _ if written_only => return Err(not_as_written()),
            first => {
                let before = Snapshot::take(cx);
                let replaced = match replace_solving_instances(
                    cx, rule, place, &equation, &current, shape, 0, remaining,
                ) {
                    // The as-written result's check ran out, and so did the
                    // usual search: today this `rewrite` fails, so the
                    // result as written is used (as_written.rs). Not for
                    // the budget while the goal holds an unknown still to be
                    // settled: then the `rewrite` waits and tries again
                    // (`queue::tactic_or_wait`).
                    Err(e)
                        if matches!(first, as_written::First::RanOut)
                            && (crate::undo::recoverable(cx, &e)
                                || (e.kind == Kind::RewriteBudget
                                    && crate::queue::search_pending_in(cx, goal)?.is_none())) =>
                    {
                        before.restore(cx);
                        return unconfirmed(
                            cx, rule, place, &equation, goal, false, budget, remaining, stats, e,
                        );
                    }
                    // The same with the calls on the path to it unfolded,
                    // also where that search found nothing: it may have run
                    // out of calls to open.
                    // Not where a failure tells the caller something a proof
                    // would hide: `rewrite repeatedly` skips the rule, `cases`
                    // splits on, and a goal with an unknown may be waited for.
                    Err(e)
                        if !matches!(first, as_written::First::RanOut)
                            && !arm_computes
                            && e.kind == Kind::RewriteBudget
                            && repeated.is_none()
                            && !cx.failure_skips_rule
                            && !cx.in_rule_proof
                            && !has_unknowns(shape)
                            && crate::queue::search_pending_in(cx, goal)?.is_none()
                            && !crate::cases::left_to_last_try(cx) =>
                    {
                        before.restore(cx);
                        let mut spare = budget;
                        let mut found = as_written::on_path(
                            cx,
                            rule,
                            place,
                            &equation,
                            goal,
                            &current_term,
                            &mut spare,
                        );
                        if matches!(found, Ok(None)) {
                            spare = budget;
                            found = opened_a_step(cx, rule, place, &equation, goal, &mut spare);
                        }
                        let (replaced, warn) = match found {
                            Ok(Some(found)) => found,
                            Err(e) if fatal(&e) && !crate::undo::recoverable(cx, &e) => {
                                return Err(e);
                            }
                            Ok(None) => return Err(e),
                            Err(_) => {
                                crate::undo::recovered(cx);
                                return Err(e);
                            }
                        };
                        *remaining = spare;
                        if warn {
                            warn_unconfirmed(cx, rule, place, &e);
                        }
                        stats.add(&replaced.stats);
                        return Ok(replaced.step.into_iter().collect());
                    }
                    replaced => replaced?,
                };
                // Nothing in the goal's unfolding either: a left side found
                // only in the goal as written (hidden copies and all) is
                // still better than none.
                match replaced.step {
                    None if arm_computes => (replaced, false),
                    None => {
                        match as_written::rescue(cx, rule, place, &equation, goal, remaining)? {
                            Some(rescued) => (rescued, true),
                            None => (replaced, false),
                        }
                    }
                    Some(_) => (replaced, false),
                }
            }
        }
    } else {
        let replaced = replace_occurrences(
            cx, rule, place, &equation, &current, shape, 0, false, remaining,
        )?;
        (replaced, false)
    };
    let found = replaced.stats;
    stats.add(&found);
    match replaced.step {
        Some(step) => {
            if !discharged {
                discharge(cx, rule, &equation, 0, remaining)?;
                note_opened(cx, rule);
            }
            steps.push(step);
        }
        // The rule matched only inside functions: what was made for it
        // here goes.
        None if !steps.is_empty() => {
            note_opened(cx, rule);
            if let Some(again) = again.take() {
                again.restore(cx);
            }
        }
        None => {}
    }
    if !steps.is_empty() {
        return Ok(steps);
    }
    // The calls it passed over ([`under::Skipped::passed`]), only where the
    // definition fails without (SW-8354).
    if skipped.passed
        && repeated.is_none()
        && !cx.failure_skips_rule
        && !crate::cases::left_to_last_try(cx)
    {
        let total = crate::known_arms::steps(cx.e);
        let further = &cx.e.decl.further;
        if let Some(most) = further.allowed_alone(rule.span, total, *remaining) {
            let snapshot = Snapshot::take(cx);
            if let Some(again) = again {
                again.restore(cx);
            }
            let mut left = most;
            let tried = (|| {
                let keys = under::Keys {
                    computed: passed_key,
                    written: under::written_key(cx, &equation.lhs),
                };
                let mut wide = under::Skipped {
                    wide: true,
                    ..Default::default()
                };
                let sites =
                    under::sites(cx, rule, &keys, &current_term, level, &mut left, &mut wide)?;
                let state = (&mut current, &mut current_term);
                at_sites(cx, rule, place, sites, state, &mut steps, &mut left, stats)
            })();
            let took = crate::known_arms::steps(cx.e).saturating_sub(total);
            (cx.e.decl.further).tried(rule.span, tried.is_ok() && !steps.is_empty(), took);
            match tried {
                Ok(()) if !steps.is_empty() => return Ok(steps),
                Err(e) if fatal(&e) => return Err(e),
                _ => {
                    steps.clear();
                    snapshot.restore(cx);
                }
            }
        }
    }
    if open
        && repeated.is_none()
        && !cx.failure_skips_rule
        && !cx.in_rule_proof
        && !crate::cases::left_to_last_try(cx)
    {
        let total = crate::known_arms::steps(cx.e);
        let shown = in_calls::shown(cx, &equation.lhs, goal)?;
        if !shown.is_empty()
            && let Some(most) = (cx.e.decl.further).allowed_alone(rule.span, total, *remaining)
        {
            let mut left = most;
            let state = (&current, &current_term);
            let found = in_calls::solved_by(cx, rule, place, &shown, state, &mut left, stats);
            let took = crate::known_arms::steps(cx.e).saturating_sub(total);
            (cx.e.decl.further).tried(rule.span, matches!(found, Ok(Some(_))), took);
            if let Some(step) = found? {
                note_opened(cx, rule);
                return Ok(vec![step]);
            }
        }
    }
    if repeated.is_none()
        && !cx.failure_skips_rule
        && !cx.in_rule_proof
        && !crate::cases::left_to_last_try(cx)
        && crate::queue::search_pending_in(cx, goal)?.is_none()
        && let Some(step) = behind_names::found(cx, rule, place, &equation, goal, remaining, stats)?
    {
        note_opened(cx, rule);
        return Ok(vec![step]);
    }
    if let Some(e) = skipped.premise {
        return Err(e);
    }
    if let Some(e) = under::missing_lemma(cx, rule, place, &equation.lhs, &skipped.missing) {
        return Err(e);
    }
    if repeated.is_some() {
        return Err(Diagnostic::rewrite_nothing(
            "the rule's left side isn't in the goal",
        ));
    }
    let as_written = match place {
        Place::Goal => goal_as_written(cx, written, &goal_value)?,
        Place::Target(_) | Place::Inside => None,
    };
    let done = match place {
        Place::Goal => holds_by_computing(cx, &goal_value, remaining)?,
        Place::Target(_) | Place::Inside => false,
    };
    let other_direction = other_direction_rewrites(cx, rule, place, &goal_value)?;
    // Only the first rule is checked, and only in the goal: the body would
    // prove the goal as it was before any rule, so dropping the whole
    // `rewrite` works. Against a target the goal has a different type.
    let without_rewrite = match (index, place, body) {
        (0, Place::Goal, Some(body)) => checks_without_rewrite(cx, body, &goal_value, remaining)?,
        _ => false,
    };
    let computed_past = match place {
        Place::Goal if !open && !other_direction => {
            equal_in_folded_goal(cx, &equation.lhs, &goal_value, remaining)?
        }
        _ => None,
    };
    let error = nothing_found(
        cx,
        rule,
        Searched {
            index,
            place,
            as_written,
            done,
            open,
            other_direction,
            without_rewrite,
            computed_past,
        },
        &equation.lhs,
        &goal_value,
        &found,
    );
    note_missed(cx, rule);
    let error = replaced_by_match(cx, &equation.lhs, place, error);
    if let Some(search) = search {
        search.keep(cx, &equation, goal, &error, *remaining)?;
    }
    Err(error)
}

/// Notes that `rule` found nothing, if it is one of several.
fn note_missed(cx: &Ctx, rule: &RewriteRule) {
    let mut places = cx.e.decl.rewrite_places.borrow_mut();
    if places.chained.contains(&rule.span) {
        places.missed = Some(rule.span);
    }
}

/// Rewrites the goal `current`, whose term is beside it, at each of `sites`, a
/// step each.
#[allow(clippy::too_many_arguments)]
fn at_sites(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    sites: Vec<under::Site>,
    (current, current_term): (&mut Value, &mut Term),
    steps: &mut Vec<Step>,
    remaining: &mut u64,
    stats: &mut Stats,
) -> Result<()> {
    for site in sites {
        let equation = site.equation(cx, rule, place)?;
        let replaced = replace_occurrences(
            cx,
            rule,
            place,
            &equation,
            current,
            Shape::Whole(current_term),
            0,
            false,
            remaining,
        )?;
        stats.add(&replaced.stats);
        if let Some(step) = replaced.step {
            *current = step.goal.clone();
            *current_term = cx.quote_unfolded(current)?;
            steps.push(step);
        }
    }
    Ok(())
}

/// The rewrite as written ([`as_written::unconfirmed`]), for when the
/// usual search ran out with `cause` and so fails: its step, with
/// `W-REWRITE-UNCONFIRMED` if a check couldn't be made, or `cause` if
/// nothing is found as written or a hidden copy is. With `on_path`, for a
/// goal too large to read back, the calls on the way to the left side are
/// opened if it isn't shown ([`as_written::too_large_on_path`]). `budget` is
/// what the search had before the usual search spent it.
#[allow(clippy::too_many_arguments)]
fn unconfirmed(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    on_path: bool,
    budget: u64,
    remaining: &mut u64,
    stats: &mut Stats,
    cause: Diagnostic,
) -> Result<Vec<Step>> {
    // What `cause` noted as too large, and the definition it was unfolding,
    // for its report if it is returned: reading back on this path can note
    // others.
    let noted = cx.g().machine.budget.take_too_large();
    let ran_out_in = cx.g().machine.budget.take_ran_out_in();
    let mut spare = budget;
    let mut found = as_written::unconfirmed(cx, rule, place, equation, goal, &mut spare);
    if on_path && matches!(found, Ok(None)) {
        spare = budget;
        found = as_written::too_large_on_path(cx, rule, place, equation, goal, &mut spare);
        if matches!(found, Ok(None)) {
            spare = budget;
            found = opened_a_step(cx, rule, place, equation, goal, &mut spare);
        }
    }
    let (replaced, warn) = match found {
        Ok(Some(found)) => found,
        Err(e) if crate::undo::fatal(&e) && !crate::undo::recoverable(cx, &e) => {
            return Err(e);
        }
        Ok(None) | Err(_) => {
            cx.g().machine.budget.set_too_large(noted);
            cx.g().machine.budget.set_ran_out_in(ran_out_in);
            return Err(cause);
        }
    };
    *remaining = spare;
    crate::undo::recovered(cx);
    if warn {
        warn_unconfirmed(cx, rule, place, &cause);
    }
    stats.add(&replaced.stats);
    Ok(replaced.step.into_iter().collect())
}

/// [`as_written::unconfirmed`], and then [`as_written::too_large_on_path`],
/// with the rule's left side opened one step ([`Equation::opened`]), for when
/// neither found it as written. Only where the definition fails without
/// ([`crate::further::Checks::allowed_alone`]).
fn opened_a_step(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    remaining: &mut u64,
) -> Result<Option<(Replaced, bool)>> {
    let Some(opened) = equation.opened(cx)? else {
        return Ok(None);
    };
    let total = crate::known_arms::steps(cx.e);
    let Some(most) = (cx.e.decl.further).allowed_alone(rule.span, total, *remaining) else {
        return Ok(None);
    };
    let mut left = most;
    let mut found = as_written::unconfirmed(cx, rule, place, &opened, goal, &mut left);
    if matches!(found, Ok(None)) {
        left = most;
        found = as_written::too_large_on_path(cx, rule, place, &opened, goal, &mut left);
    }
    *remaining = remaining.saturating_sub(most - left);
    let took = crate::known_arms::steps(cx.e).saturating_sub(total);
    (cx.e.decl.further).tried(rule.span, matches!(found, Ok(Some(_))), took);
    found
}

/// Notes `W-REWRITE-UNCONFIRMED` for `rule`, once, where the usual search
/// failed with `cause`.
fn warn_unconfirmed(cx: &Ctx, rule: &RewriteRule, place: Place, cause: &Diagnostic) {
    let warning = as_written::unconfirmed_warning(rule, place, cause);
    let mut warnings = cx.e.attempt.lambda_warnings.borrow_mut();
    let span = Some(rule.span);
    if !(warnings.iter())
        .any(|w| w.code == warning.code && w.labels.first().map(|l| l.span) == span)
    {
        warnings.push(warning);
    }
}

/// `error` with a label and a note when the rule's left side is the
/// scrutinee of an enclosing `match`, which already replaced it in the goal
/// and in every hypothesis that mentioned it.
fn replaced_by_match(cx: &Ctx, lhs: &Value, place: Place, error: Diagnostic) -> Diagnostic {
    let g = cx.g();
    let level = cx.level();
    let Ok(lhs_term) = cx.quote_unfolded(lhs) else {
        return error;
    };
    for (base, needle, span, var, _) in cx.scrutinees.iter().rev() {
        let Ok(needle) = needle.shift(&g, level - base, 0) else {
            continue;
        };
        // A generated equation's left side (`classify xs`) is a call that
        // computes to a term with the scrutinee inside (`match first xs
        // with …`): the equation fits what the fact said before the `match`
        // replaced it (SW-6257).
        let inside = !crate::matching::same(&needle, &lhs_term)
            && crate::matching::occurs(&needle, &lhs_term);
        if !inside && !crate::matching::same(&needle, &lhs_term) {
            continue;
        }
        if inside {
            let needle = written(cx, &needle);
            let shown_lhs = shown(cx, lhs);
            let with = match cx.refined_value(*var) {
                Some(value) => format!("`{value}`"),
                None => "a variable".to_string(),
            };
            let mut error = error.with_label(
                *span,
                format!("this `match` replaced `{needle}` with {with}"),
            );
            error.add_note_at(
                0,
                format!(
                    "`{shown_lhs}` computes to a term with `{needle}` in it, which the `match` \
                     replaced with {with} in the goal and in the hypotheses: the equation fits \
                     what they said before the `match`, so a hypothesis it would have rewritten \
                     is already refined: use it as it is"
                ),
            );
            return error;
        }
        let with = match cx.refined_value(*var) {
            Some(value) => format!("`{value}`"),
            None => "a variable".to_string(),
        };
        let shown_lhs = shown(cx, lhs);
        let rest = match place {
            Place::Target(Some(name)) => {
                format!(", so `{name}` is already refined: use it as it is")
            }
            _ => String::new(),
        };
        let mut error = error.with_label(
            *span,
            format!("this `match` replaced `{shown_lhs}` with {with}"),
        );
        // This note says what to do, so it comes before the notes about how
        // the search compares terms (aoc/NOTES-2020.md, Day 1 item 6).
        error.add_note_at(
            0,
            format!(
                "inside the `match`, `{shown_lhs}` is replaced with {with} in the goal, in the \
                 hypotheses and in the `let`-bound lemmas from before the `match`{rest}"
            ),
        );
        return error;
    }
    error
}

/// Where [`replace_occurrences`] searches: the whole of the goal (or a
/// target's type), or the right side of `left = right` at `ty`, the left
/// side kept (inside a function argument, `body = body'` as it grows).
#[derive(Clone, Copy)]
enum Shape<'a> {
    Whole(&'a Term),
    /// The whole of a goal too large to read back unfolded, with the calls
    /// on the path to the left side opened ([`as_written::too_large_on_path`]).
    Opened(&'a Term),
    Right {
        ty: &'a Term,
        left: &'a Term,
        right: &'a Term,
    },
}

/// What [`replace_occurrences`] did: a step, if anything matched, and what
/// the search saw.
struct Replaced {
    step: Option<Step>,
    stats: Stats,
}

/// Replaces the occurrences of `equation`'s left side that mention no
/// variable bound inside `goal` (whose term `shape` gives), and checks the
/// motive: the step, or none if nothing matched. With `recent` above 0,
/// only occurrences that mention one of the last `recent` variables of
/// `cx` (those bound by the functions it is inside, [`under`]).
#[allow(clippy::too_many_arguments)]
fn replace_occurrences(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    shape: Shape,
    recent: usize,
    by_instances: bool,
    remaining: &mut u64,
) -> Result<Replaced> {
    replace_occurrences_as(
        cx,
        rule,
        place,
        equation,
        goal,
        shape,
        recent,
        by_instances,
        Reading::Unfolded,
        Compare::Converting,
        remaining,
    )
}

/// [`after`], the goal a rewrite leaves, with the surface form of its sums
/// kept, for the steps view only: a `Succ b` the rewrite made from a
/// `b + 1` would otherwise print as `Succ b` while the goal before the step
/// prints `b + 1` (SW-2924).
///
/// The kernel motive reads the goal back with `Succ` for `k + 1`
/// ([`stitchwort_core::value::quote`]), so applying it loses the sum. Read
/// the goal as it prints instead ([`stitchwort_core::value::quote_shown`]):
/// a stuck sum stays `base + k`, and a `Succ` written as one stays `Succ`.
/// Replace the rule's left side there, evaluate, and use the result only if
/// it is convertible with `after`. The result is printed, never elaborated
/// against, so what later rules match and the hashes don't change.
fn shown_after(cx: &Ctx, before: &Value, equation: &Equation, after: &Value) -> Option<Value> {
    cx.guess(|| shown_after_reading(cx, before, equation, after).ok_or(()))
}

/// [`shown_after`] itself.
fn shown_after_reading(
    cx: &Ctx,
    before: &Value,
    equation: &Equation,
    after: &Value,
) -> Option<Value> {
    let g = cx.g();
    let shown = stitchwort_core::value::quote_shown_within_words(&g, cx.level(), before)?;
    let lhs = cx.quote_unfolded(&equation.lhs).ok()?;
    let rhs = cx.quote_unfolded(&equation.rhs).ok()?;
    let replaced = replace_with(
        &g,
        &shown,
        cx.level(),
        &|l| Ok(Term::Var(cx.level() - 1 - l)),
        &|t, under| {
            crate::matching::same_shifted_but_proofs(&g, &lhs, t, under, 0)
                .then(|| rhs.shift(&g, under, 0).ok())
                .flatten()
        },
    )
    .ok()?;
    let value = cx.eval(&replaced).ok()?;
    stitchwort_core::value::conv(&g, cx.level(), &value, after)
        .ok()?
        .then_some(value)
}

/// How a search reads the goal and the rule's left side back.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Reading {
    /// Every call as what it computes to: the usual search.
    Unfolded,
    /// Calls as calls, except one that steps at once ([`Ctx::quote_folded`]):
    /// `isSafe xs` stays, `if True then a else b` is `a`.
    Folded,
    /// Every call as the call, as the goal is printed: a call whose argument
    /// is known stays a call, though it computes (`write printer " "`).
    AsWritten,
}

impl Reading {
    fn quote(self, cx: &Ctx, value: &Value) -> Result<Term> {
        match self {
            Reading::Unfolded => cx.quote_unfolded(value),
            Reading::Folded => cx.quote_folded(value),
            Reading::AsWritten => Ok(stitchwort_core::value::quote_as_written(
                &cx.g(),
                cx.level(),
                value,
            )?),
        }
    }
}

/// How a search compares a candidate with the rule's left side.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Compare {
    /// The same term, or failing that equal once computed (unified), with
    /// what is left of the search's budget.
    Converting,
    /// As [`Compare::Converting`], but a candidate whose comparison takes
    /// more than [`BOUNDED_COMPARISON`] steps is taken as not an occurrence,
    /// rather than ending the search: for a goal whose calls are too large
    /// to compute ([`as_written::unconfirmed`]), where a near miss written
    /// as a call (`at 2 mirror * at 2 k` for `at 3 mirror * at 1 k`, `at`
    /// reading a transform) is told apart only by computing both.
    Bounded,
}

/// The steps one comparison may take under [`Compare::Bounded`]: a tenth
/// of [`UNCONFIRMED_BUDGET`], so that a few near misses leave room for the
/// occurrence and the checks after it.
const BOUNDED_COMPARISON: u64 = UNCONFIRMED_BUDGET / 10;

/// [`replace_occurrences`], over the goal and the left side read back as
/// `reading` says, comparing candidates as `compare` says.
#[allow(clippy::too_many_arguments)]
fn replace_occurrences_as(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    shape: Shape,
    recent: usize,
    by_instances: bool,
    reading: Reading,
    compare: Compare,
    remaining: &mut u64,
) -> Result<Replaced> {
    // A decision's test, replaced where the decision is, takes the
    // decision's proofs with it (`crate::carry`): only when the usual motive
    // fails, so nothing that checks the usual way changes, and first only
    // where the decision is known to need it, then everywhere. A motive that
    // holds unknowns is checked only at the end of the declaration part,
    // once they are solved ([`KeptMotive`]), so the usual one can't fail
    // here: carrying where needed comes first.
    let decided = has_decision(cx, equation, shape, false)?;
    let projections: &[Carrying] = if !decided {
        &[Carrying::No]
    } else if has_unknowns(shape) {
        &[Carrying::WhereOther, Carrying::Everywhere]
    } else {
        &[Carrying::No, Carrying::WhereOther, Carrying::Everywhere]
    };
    // Then with `d.complete a` and `d.sound a` met as calls of the accessors
    // too, as a goal read back holds them (SW-6421): last, so that what
    // checked with the projections alone is unchanged, as for a `match`
    // (SW-2708).
    let calls: &[Carrying] = if has_decision(cx, equation, shape, true)? {
        &[Carrying::WhereOther, Carrying::Everywhere]
    } else {
        &[]
    };
    let passes: Vec<(Carrying, bool)> = (projections.iter().map(|&c| (c, false)))
        .chain(calls.iter().map(|&c| (c, true)))
        .collect();
    let before = *remaining;
    let (&first, rest) = passes.split_first().expect("at least one pass");
    let e = match replace_occurrences_carrying(
        cx,
        rule,
        place,
        equation,
        goal,
        shape,
        recent,
        by_instances,
        reading,
        compare,
        (first.0, first.1, None),
        remaining,
    ) {
        Err(e) if e.did_not_apply == Some(DidNotApply::RewriteMotive) => e,
        other => return other,
    };
    // Last, with the proofs written in the goal whose places the rewrite
    // changes carried along the rule (docs/proposals/match-generalise-proofs.md
    // §7, [`Search::proofs_carried`]). Only in the usual search, over the
    // goal unfolded: a motive the search as written finds ill-formed falls
    // back to it today (`as_written`), and that must not change. Then with
    // decisions' proofs carried too: a rule that rewrites a decided `if`'s
    // test (`DecEq.trueOfNe h`) changes both the decision and the proof
    // its helper is passed (`d.holds = t`); these leave the proofs that
    // mention the goal's own binders as they are ([`Search::proofs_carried`]).
    // With no decision in the term, those would repeat the search before
    // them. Not [`has_decision`]: a carrier still unknown here may yet be
    // solved to `Bool` by these passes.
    let proofs: &[(Carrying, bool, Option<bool>)] = match reading {
        Reading::Unfolded if holds_decision(cx, shape)? => &[
            (Carrying::No, false, Some(true)),
            (Carrying::No, false, Some(false)),
            (Carrying::WhereOther, false, Some(false)),
            (Carrying::Everywhere, false, Some(false)),
        ],
        Reading::Unfolded => &[
            (Carrying::No, false, Some(true)),
            (Carrying::No, false, Some(false)),
        ],
        Reading::Folded | Reading::AsWritten => &[],
    };
    for carrying in (rest.iter().map(|&(c, calls)| (c, calls, None))).chain(proofs.iter().copied())
    {
        let mut again = before;
        match replace_occurrences_carrying(
            cx,
            rule,
            place,
            equation,
            goal,
            shape,
            recent,
            by_instances,
            reading,
            compare,
            carrying,
            &mut again,
        ) {
            Ok(found) => {
                *remaining = again;
                return Ok(found);
            }
            Err(again) if fatal(&again) => return Err(again),
            Err(_) => {}
        }
    }
    // Last, the `if`s kept but for their tests. Not where a failure tells the
    // caller something a proof would hide: `rewrite repeatedly` skips the
    // rule, `cases` splits on, and a goal or rule with an unknown may be
    // waited for.
    if reading == Reading::Unfolded
        && is_bool(cx, &equation.carrier)?
        && holds_if(cx, shape)
        && !cx.failure_skips_rule
        && !has_unknowns(shape)
        && !equation.open(&reading.quote(cx, &equation.lhs)?)
        && !if_step_barred(cx)
    {
        let attempt = Snapshot::take(cx);
        let mut again = before;
        match replace_occurrences_carrying(
            cx,
            rule,
            place,
            equation,
            goal,
            shape,
            recent,
            by_instances,
            reading,
            compare,
            (Carrying::KeepingIf, false, None),
            &mut again,
        ) {
            Ok(found) if found.step.is_some() && !crate::cases::left_to_last_try(cx) => {
                *remaining = again;
                return Ok(found);
            }
            Err(again) if fatal(&again) => return Err(again),
            Ok(_) | Err(_) => attempt.restore(cx),
        }
    }
    match data_blocking_note(cx, place, equation, shape, reading)? {
        Some(note) => Err(e.with_note(note)),
        None => Err(e),
    }
}

/// Why the motive is still ill-formed with the proofs carried
/// ([`Search::proofs_carried`]), as a note: the first argument of a
/// definition's call in the searched terms that the rewrite leaves as it is
/// while changing the type its place expects, when it is data. Data is
/// never carried along the rule, since the rewritten goal would no longer
/// be about it. `None` if there is none, or if the terms read back are not
/// in `cx`'s context.
fn data_blocking_note(
    cx: &Ctx,
    place: Place,
    equation: &Equation,
    shape: Shape,
    reading: Reading,
) -> Result<Option<String>> {
    let lhs = reading.quote(cx, &equation.lhs)?;
    let changes = |a: &Term| crate::matching::occurs(&lhs, a);
    let targets: Vec<&Term> = match shape {
        Shape::Whole(term) | Shape::Opened(term) => vec![term],
        Shape::Right { ty, left, right } => vec![ty, left, right],
    };
    let found = crate::matching::ill_typed_argument(cx, targets, &changes, false)?;
    Ok(match found {
        Some(crate::matching::IllTypedArgument::Data {
            argument,
            function,
            ty,
        }) => Some(format!(
            "`{argument}`, an argument of `{function}`, has type `{ty}`, which rewriting \
             changes, but it is data, not a proof, so it isn't carried along the rule: what \
             {} would say would no longer be about it. Rewrite in a lemma that takes \
             `{argument}` as a parameter, or rewrite a larger term that contains both",
            place.the()
        )),
        _ => None,
    })
}

/// Where [`replace_occurrences_carrying`] carries decisions' proofs along
/// the motive's equation (`crate::carry`).
#[derive(Clone, Copy, PartialEq)]
enum Carrying {
    No,
    /// Where the decision is known to decide a proposition that isn't about
    /// the left side ([`Search::decides_other`]).
    WhereOther,
    Everywhere,
    /// As [`Carrying::Everywhere`], but in an `if h: p` on a decision only
    /// the test is replaced ([`Search::kept_if`]).
    KeepingIf,
}

/// Whether `equation` is about a `Bool` and the term `shape` searches holds
/// a decision whose proofs could be carried along it: with `calls`, one
/// only a carrier that meets accessor calls finds ([`Carry::with_calls`]).
///
/// [`Carry::with_calls`]: crate::carry::Carry::with_calls
fn has_decision(cx: &Ctx, equation: &Equation, shape: Shape, calls: bool) -> Result<bool> {
    if !is_bool(cx, &equation.carrier)? {
        return Ok(false);
    }
    if !calls {
        return holds_decision(cx, shape);
    }
    let carry = crate::carry::Carry::new(cx)?;
    let searched = match shape {
        Shape::Whole(term) | Shape::Opened(term) => term,
        Shape::Right { right, .. } => right,
    };
    let with_calls = crate::carry::Carry::with_calls(cx)?;
    Ok(searched
        .subterms()
        .any(|(t, _)| carry.met(t).is_none() && with_calls.met(t).is_some()))
}

/// Whether the searched term holds a decision met as its projections,
/// whatever the rule's carrier: where it holds none, carrying decisions
/// can't change a search.
fn holds_decision(cx: &Ctx, shape: Shape) -> Result<bool> {
    let carry = crate::carry::Carry::new(cx)?;
    let searched = match shape {
        Shape::Whole(term) | Shape::Opened(term) => term,
        Shape::Right { right, .. } => right,
    };
    Ok(searched.subterms().any(|(t, _)| carry.met(t).is_some()))
}

/// Whether the searched term holds an `if` on a decision
/// ([`crate::carry::elim_helper`]).
fn holds_if(cx: &Ctx, shape: Shape) -> bool {
    let searched = match shape {
        Shape::Whole(term) | Shape::Opened(term) => term,
        Shape::Right { right, .. } => right,
    };
    crate::carry::elim_helper(&cx.g())
        .is_some_and(|helper| crate::lift::defs(searched).any(|id| id == helper))
}

/// Whether a `rewrite` that could take an `if` to its branch here must not,
/// because it is inside the proof of a rule of a `rewrite repeatedly` run
/// for the first time: a rule whose proof fails is skipped, and a list that
/// checks that way must go on checking that way. It notes that it was held,
/// so that a list that fails is run again with the step.
fn if_step_barred(cx: &Ctx) -> bool {
    let barred = cx.in_rule_proof && !cx.rule_proofs_take_ifs;
    if barred {
        cx.e.attempt.held_if_step.set(true);
    }
    barred
}

/// Whether the terms `shape` keeps in the motive hold an unknown.
fn has_unknowns(shape: Shape) -> bool {
    let terms = match shape {
        Shape::Whole(term) | Shape::Opened(term) => vec![term],
        Shape::Right { ty, left, right } => vec![ty, left, right],
    };
    terms
        .iter()
        .any(|t| t.subterms().any(|(t, _)| matches!(t, Term::Meta(_))))
}

/// Whether `ty` is `Bool`.
fn is_bool(cx: &Ctx, ty: &Value) -> Result<bool> {
    let bool_data = crate::check::builtin_data(cx, stitchwort_core::registry::Builtin::Bool)?;
    Ok(matches!(force(&cx.g(), ty.clone())?, Value::Data(d, _) if d == bool_data))
}

/// [`replace_occurrences_as`], carrying decisions' proofs along as
/// `carrying` says, meeting accessor calls too if `calls` is set, and
/// carrying the proofs written in the goal whose places it changes if
/// `proofs` is ([`Search::proofs_carried`]).
#[allow(clippy::too_many_arguments)]
fn replace_occurrences_carrying(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    shape: Shape,
    recent: usize,
    by_instances: bool,
    reading: Reading,
    compare: Compare,
    (carrying, calls, proofs): (Carrying, bool, Option<bool>),
    remaining: &mut u64,
) -> Result<Replaced> {
    let g = cx.g();
    let lhs_term = reading.quote(cx, &equation.lhs)?;
    let Some(key) = key(&lhs_term, 0) else {
        return Err(
            waiting_head(cx, &lhs_term)?.unwrap_or_else(|| unknown_head(cx, rule, place, equation))
        );
    };
    let tracing = crate::trace::rewrite_on();
    if tracing {
        trace_attempt(
            cx,
            place,
            equation,
            &lhs_term,
            (reading, compare, carrying, calls, proofs),
            by_instances,
        );
    }
    let open = equation.open(&lhs_term);
    let watched = open && (cx.e.decl.rewrite_places.borrow().watched).contains(&rule.span);
    let pattern = watched.then(|| lhs_term.clone());
    let level = cx.level();
    let carried = match carrying {
        Carrying::No => None,
        _ => Some(carried_equation(cx, place, equation, &lhs_term, calls)?),
    };
    let proofs = match proofs {
        Some(bound) => Some((proofs_equation(cx, place, equation, &lhs_term)?, bound)),
        None => None,
    };
    let mut search = Search::new(
        cx,
        rule,
        place,
        equation,
        lhs_term,
        key,
        recent,
        by_instances,
        reading,
        compare,
        *remaining,
    )?;
    search.carry = carried.map(|(carry, equation)| (carry, level, equation, carrying));
    search.proofs = proofs.map(|(equation, bound)| (level, equation, bound));
    // The goal with the occurrences replaced by `x`, under `x _ =>`.
    let moved = |l| Ok(Term::Var(level + 2 - 1 - l));
    let searched_term = match shape {
        Shape::Whole(term) | Shape::Opened(term) => term,
        Shape::Right { right, .. } => right,
    };
    let searched = replace_with(&g, searched_term, level, &moved, &|t, under| {
        search.visit(t, under)
    });
    *remaining = search.remaining.get();
    let found = search.stats.take();
    if let Some(e) = search.error.take() {
        if tracing {
            crate::trace::rewrite_line(&format!("  search failed: {}: {}", e.code, e.message));
        }
        return Err(e);
    }
    let first = search.first.take();
    let search_carried = search.carried.get();
    drop(search);
    let searched = searched?;
    if tracing {
        crate::trace::rewrite_line(&format!(
            "  found {} occurrence(s), {} by conversion{}",
            found.matched,
            found.conversions,
            if by_instances {
                " (searching by instances: solves the rule's unknowns only)"
            } else {
                ""
            }
        ));
    }
    // Searching by instances only solves the rule's unknowns: the equation
    // is then computed again and searched for as usual.
    if found.matched == 0 || by_instances {
        return Ok(Replaced {
            step: None,
            stats: found,
        });
    }
    let body = match shape {
        Shape::Whole(_) | Shape::Opened(_) => searched,
        Shape::Right { ty, left, .. } => {
            let keep = |t: &Term| replace_with(&g, t, level, &moved, &|_, _| None);
            Term::Eq(
                Some(Rc::new(keep(ty)?)),
                Rc::new(keep(left)?),
                Rc::new(searched),
            )
        }
    };
    let motive = Term::Lam(
        "x'".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "_".into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    // The motive's proof binder is over `from = x`, where `J` starts.
    let (from, proof_value) = match place {
        Place::Goal => (&equation.rhs, cx.eval(&equation.to_lhs)?),
        Place::Target(_) | Place::Inside => (&equation.lhs, Value::Refl),
    };
    let lhs = &equation.lhs;
    if tracing {
        let motive = crate::trace::text_aside(cx, || written(cx, &motive));
        crate::trace::rewrite_line(&format!("  motive: {motive}"));
    }
    let checked = check_motive(
        cx,
        rule.span,
        place,
        goal,
        &motive,
        &equation.carrier,
        from,
        lhs,
    );
    if tracing {
        trace_checked("  check_motive", &checked);
    }
    let checked = checked?;
    let any_carried = search_carried;
    let trip = round_trip(cx, &motive, lhs, &proof_value, goal, any_carried, remaining)?;
    if tracing {
        crate::trace::rewrite_line(&format!(
            "  round trip: {}",
            match trip {
                Some(true) => "the motive gives the goal back",
                Some(false) => "the motive doesn't give the goal back (retried if helpers wait)",
                None => "out of budget",
            }
        ));
    }
    match trip {
        Some(true) => {}
        Some(false) if round_trip_awaiting_helpers(cx, &motive, lhs, &proof_value, goal)? => {}
        Some(false) => {
            return Err(round_trip_error(cx, rule, place, lhs, first.as_ref()));
        }
        None => {
            let candidate = first.as_ref().unwrap_or(searched_term);
            return Err(budget_error(cx, rule, place, candidate, lhs));
        }
    }
    if cx.e.records_steps(rule.span) {
        cx.e.note_rule(Value::Eq(
            Rc::new(equation.carrier.clone()).into(),
            Rc::new(equation.lhs.clone()).into(),
            Rc::new(equation.rhs.clone()).into(),
        ));
    }
    let motive_value = cx.eval(&motive)?;
    // A left side with unknowns of the rule's own (an argument left open)
    // that a match by conversion solved: the right side was computed with
    // them unsolved, so it is computed again with their solutions, and the
    // new goal holds them as the values they are. Left as solved unknowns,
    // nothing the body is compared with is ever identical to them, so a
    // comparison `byComputing`-close to the goal unfolds both sides in full
    // (SW-917: `rewrite lcg.unfold then …`, whose `% 2147483648` unfolds a
    // `Nat.divFuel` step per `Succ` of the `+ 12345`, took 24 s).
    // Only when the new goal reads back the same either way: one that
    // computes further now would change what the body (and a later rule)
    // is elaborated against, and so the hashes. A goal too large to read
    // back takes the solutions without asking: no `rewrite` of it checked
    // before it could be opened, so there is none to change.
    // The type of a hypothesis rewritten with an `if`'s branch kept holds the
    // proof the branch is given, made from the rule's own: `byComputing`
    // isn't one of `lhs = rhs`.
    let along = match (carrying, place) {
        (Carrying::KeepingIf, Place::Target(_) | Place::Inside) => cx.eval(&equation.to_lhs)?,
        _ => Value::Refl,
    };
    let goal_with = |rhs: Value| apply(&g, apply(&g, motive_value.clone(), rhs)?, along.clone());
    let mut next = goal_with(equation.rhs.clone())?;
    if open && found.conversions > 0 {
        let refreshed = goal_with(crate::interfaces::refresh(cx, &equation.rhs)?)?;
        if matches!(shape, Shape::Opened(_))
            || same(&cx.quote_folded(&refreshed)?, &cx.quote_folded(&next)?)
                && same(&cx.quote_unfolded(&refreshed)?, &cx.quote_unfolded(&next)?)
        {
            next = refreshed;
        }
    }
    let shown_goal =
        cx.e.records_steps(rule.span)
            .then(|| shown_after(cx, goal, equation, &next))
            .flatten();
    if let Motive::Unsolved = checked {
        if tracing {
            crate::trace::rewrite_line(
                "  motive kept for later (checked once its unknowns are solved)",
            );
        }
        cx.e.attempt.kept_motives.borrow_mut().push(KeptMotive {
            saved: cx.save(),
            rule_span: rule.span,
            place: KeptPlace::of(place),
            goal: goal.clone(),
            motive: motive.clone(),
            carrier: equation.carrier.clone(),
            from: from.clone(),
            lhs: lhs.clone(),
            checked: Cell::new(false),
        });
    }
    if let (Some(pattern), Some(first)) = (&pattern, &first) {
        note_place(cx, rule, equation, pattern, first, searched_term)?;
    }
    Ok(Replaced {
        step: Some(Step {
            motive,
            proof: equation.to_lhs.clone(),
            goal: next,
            shown_goal,
            sides: Box::new((equation.lhs.clone(), equation.rhs.clone())),
            occurrences: found.matched,
            open,
            kept_if: matches!(carrying, Carrying::KeepingIf),
            rule_text: match &rule.proof {
                Expr::Var(name) => Some(format!(
                    "{}{}",
                    if rule.reverse { "<- " } else { "" },
                    name.text
                )),
                _ => None,
            },
        }),
        stats: found,
    })
}

/// Notes for [`as_written_first`] what `rule`, whose left side `pattern`
/// has unknowns, did by taking `first` in `searched`: that the place fits
/// only by computing while another fits as written, and that an unknown
/// was solved with a value `searched` doesn't write.
fn note_place(
    cx: &Ctx,
    rule: &RewriteRule,
    equation: &Equation,
    pattern: &Term,
    first: &Term,
    searched: &Term,
) -> Result<()> {
    let metas = equation.rule_metas;
    if fits_as_written(pattern, first, metas) {
        return Ok(());
    }
    let Some(head) = key(pattern, 0) else {
        return Ok(());
    };
    let alternative = searched.subterms().any(|(t, under)| {
        key(t, under).as_ref() == Some(&head)
            && !mentions_bound(t, under)
            && fits_as_written(pattern, t, metas)
    });
    let mut unknowns: Vec<usize> = (pattern.subterms())
        .filter_map(|(t, _)| match t {
            Term::Meta(m) if *m >= metas => Some(*m),
            _ => None,
        })
        .collect();
    unknowns.sort_unstable();
    unknowns.dedup();
    let mut invented = false;
    for m in unknowns {
        let solution = cx.quote_folded(&cx.eval(&Term::Meta(m))?)?;
        if matches!(solution.strip_loc(), Term::Meta(_)) {
            continue;
        }
        if !searched.subterms().any(|(t, _)| same(t, &solution)) {
            invented = true;
            break;
        }
    }
    let mut places = cx.e.decl.rewrite_places.borrow_mut();
    if alternative {
        places.alternatives.push(rule.span);
    }
    if invented {
        let place = written(cx, first);
        let taken = shown(cx, &crate::interfaces::refresh(cx, &equation.lhs)?);
        places.invented.push((rule.span, place, taken));
    }
    Ok(())
}

/// [`replace_occurrences`], and if nothing matched, once more after the
/// rule's instances are found: a left side stuck on an instance its unknown
/// type leaves open, as `List.sumBy xs (x => ?f x + ?g x)` is on its `Add`,
/// matches nothing, but an occurrence's type fixes the instance, and the
/// rule, computed again with it, is searched for as usual.
#[allow(clippy::too_many_arguments)]
fn replace_solving_instances(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    shape: Shape,
    recent: usize,
    remaining: &mut u64,
) -> Result<Replaced> {
    let replaced = replace_occurrences(
        cx, rule, place, equation, goal, shape, recent, false, remaining,
    )?;
    if replaced.step.is_some() || !equation.open(&cx.quote_unfolded(&equation.lhs)?) {
        return Ok(replaced);
    }
    let attempt = Snapshot::take(cx);
    let solved = replace_occurrences(
        cx, rule, place, equation, goal, shape, recent, true, remaining,
    )?;
    if solved.stats.matched > 0 {
        let refreshed = equation.refreshed(cx)?;
        let again = replace_occurrences(
            cx, rule, place, &refreshed, goal, shape, recent, false, remaining,
        )?;
        if again.step.is_some() {
            return Ok(again);
        }
    }
    attempt.restore(cx);
    Ok(replaced)
}

/// The occurrence search over one goal term.
struct Search<'a, 'e> {
    cx: RefCell<&'a mut Ctx<'e>>,
    /// The kernel's view of the same context, for the types of candidates.
    kcx: RefCell<kernel::Ctx<'e>>,
    rule: &'a RewriteRule,
    place: Place<'a>,
    carrier: &'a Value,
    lhs: &'a Value,
    /// The left side as a term. Read back again after each match, so the
    /// metavariables it solved show, and later copies match by syntax.
    lhs_term: RefCell<Term>,
    /// The left side as first read back, its unknowns open, where the rule
    /// takes a place that fits it as written before any other
    /// ([`as_written_first`]).
    as_written: Option<Term>,
    key: Key,
    /// Above 0, only occurrences that mention one of the last `recent`
    /// variables of `cx` are selected.
    recent: usize,
    /// Whether candidates are compared with the left side as it computes
    /// once the instances the candidate's type fixes are found, and also by
    /// the arguments of calls of the same definition
    /// ([`crate::unify::unify_solving_arguments`]).
    by_instances: bool,
    /// How the goal and the left side are read back. Read with their calls
    /// ([`as_written`]), a candidate is also compared by the arguments of
    /// calls of the same definition, which solves the rule's unknowns.
    reading: Reading,
    /// How a candidate not the same as the left side is compared.
    compare: Compare,
    /// Metavariables from this index on were made for the rule.
    rule_metas: usize,
    /// The rule's unknowns that stand for proofs of its premises
    /// ([`Equation::premises`] of a proof type): [`discharge`] proves them
    /// after a match.
    premise_metas: Vec<usize>,
    remaining: Cell<u64>,
    stats: RefCell<Stats>,
    /// Why the search stopped, if it did.
    error: RefCell<Option<Diagnostic>>,
    /// The first occurrence selected, in the goal's own context.
    first: RefCell<Option<Term>>,
    /// Set only when occurrences are replaced with carrying
    /// ([`Carrying::WhereOther`] or [`Carrying::Everywhere`]), to carry
    /// decisions' proofs along the motive's equation (`crate::carry`) when
    /// the search meets a decision whose proof the motive would otherwise
    /// generalise: the carrier, the goal's level, the equation `lhs = x'`
    /// in the motive's context, and where.
    carry: Option<(crate::carry::Carry, usize, Term, Carrying)>,
    /// Set only for the last attempt, to carry the proofs written in the
    /// goal whose places the rewrite changes along the motive's equation
    /// ([`Search::proofs_carried`]): the goal's level, the
    /// [`ProofsEquation`], and whether a proof that mentions the goal's own
    /// binders is carried too.
    proofs: Option<(usize, ProofsEquation, bool)>,
    /// Whether a decision's proofs, or a proof written in the goal, were
    /// carried along.
    carried: Cell<bool>,
    /// The left side refreshed ([`crate::interfaces::refresh`]) for a
    /// candidate that solved nothing on the way, when `by_instances`. The
    /// meta store is then as it was when the search started (a candidate
    /// that doesn't match is undone), so it is the same for every such
    /// candidate until one matches; reading back a large left side for each
    /// was most of the time this search took.
    refreshed: RefCell<Option<Value>>,
    /// For a left side that is a lambda: the lambdas met in the goal as an
    /// equation's side or a call's argument, with the type that position
    /// gives them ([`Search::note_positions`]). Held, not pointed to, so an
    /// entry can't be taken for a later term at the same address.
    positions: RefCell<Vec<(Rc<Term>, Value)>>,
    /// Candidates found not to be an occurrence since the last match, each
    /// in the goal's own context. A goal read back unfolded repeats a
    /// definition's body wherever it is called, and so the same near miss
    /// (`codes.getOr j 0`, in each `(powers codes size e).getOr j Mod.zero`
    /// unfolded) thousands of times: compared once, it would otherwise
    /// spend the search's budget on the same comparison (SW-5997). The
    /// comparison depends only on the candidate, the left side and the
    /// unknowns, which a rejection leaves as they were and a match may
    /// change, so a match empties the list. At most
    /// [`REJECTED_REMEMBERED`] are kept.
    rejected: RefCell<Vec<Term>>,
}

/// The most candidates [`Search::rejected`] remembers: each new candidate
/// is compared with all of them, by syntax.
const REJECTED_REMEMBERED: usize = 64;

impl<'a, 'e> Search<'a, 'e> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        cx: &'a mut Ctx<'e>,
        rule: &'a RewriteRule,
        place: Place<'a>,
        equation: &'a Equation,
        lhs_term: Term,
        key: Key,
        recent: usize,
        by_instances: bool,
        reading: Reading,
        compare: Compare,
        remaining: u64,
    ) -> Result<Self> {
        let kcx = kernel_context(cx)?;
        let mut premise_metas = Vec::new();
        for premise in &equation.premises {
            if let Term::Meta(m) = premise.meta.spine().0
                && is_proof_type(cx, &premise.ty)?
            {
                premise_metas.push(*m);
            }
        }
        let as_written = (cx.e.decl.rewrite_places.borrow().as_written)
            .contains(&rule.span)
            .then(|| lhs_term.clone());
        Ok(Search {
            kcx: RefCell::new(kcx),
            cx: RefCell::new(cx),
            rule,
            place,
            carrier: &equation.carrier,
            lhs: &equation.lhs,
            as_written,
            lhs_term: RefCell::new(lhs_term),
            key,
            recent,
            by_instances,
            reading,
            compare,
            rule_metas: equation.rule_metas,
            premise_metas,
            remaining: Cell::new(remaining),
            stats: RefCell::new(Stats::default()),
            error: RefCell::new(None),
            first: RefCell::new(None),
            carry: None,
            proofs: None,
            carried: Cell::new(false),
            refreshed: RefCell::new(None),
            positions: RefCell::new(Vec::new()),
            rejected: RefCell::new(Vec::new()),
        })
    }
}

/// What a decision's proofs are carried along in a rewrite's motive `x' q
/// => …`: `q` itself where `J` starts from the left side, and otherwise
/// (`q: rhs = x'`) `lhs = x'` through the rule, with the carrier that meets
/// accessor calls too if `calls` is set.
fn carried_equation(
    cx: &Ctx,
    place: Place,
    equation: &Equation,
    lhs: &Term,
    calls: bool,
) -> Result<(crate::carry::Carry, Term)> {
    let carry = if calls {
        crate::carry::Carry::with_calls(cx)?
    } else {
        crate::carry::Carry::new(cx)?
    };
    let g = cx.g();
    let q = Term::Var(0);
    let equation = match place {
        Place::Target(_) | Place::Inside => q,
        Place::Goal => {
            let rhs = cx.quote_unfolded(&equation.rhs)?;
            let to_rhs = carry.sym(&g, &rhs, equation.to_lhs.clone())?;
            carry.then(&g, &lhs.shift(&g, 2, 0)?, to_rhs.shift(&g, 2, 0)?, q)?
        }
    };
    Ok((carry, equation))
}

/// The equations [`Search::proofs_carried`] carries proofs along. Each is a
/// term under two binders beyond the goal's context.
struct ProofsEquation {
    /// `lhs = x'`, in the motive `x' _ => …`.
    to_x: Term,
    /// What the motive's `_` (`from = x'`, where `J` starts) becomes in a
    /// `J` motive `y q => …` (`q: lhs = y`) that a carried proof's type is
    /// written in, with `x'` read as `y`: `from = y`. A proof carried inside
    /// an earlier argument holds `_` in its equation, so its type there
    /// would still say `x'` where the rest of that type says `y`, and the
    /// kernel would refuse the `J` (SW-7018).
    from_to_y: Term,
}

/// [`carried_equation`] for proofs written in the goal, whose equation is
/// between terms of the rule's own type: see [`ProofsEquation`].
fn proofs_equation(
    cx: &Ctx,
    place: Place,
    equation: &Equation,
    lhs: &Term,
) -> Result<ProofsEquation> {
    let q = Term::Var(0);
    Ok(match place {
        Place::Target(_) | Place::Inside => ProofsEquation {
            to_x: q.clone(),
            from_to_y: q,
        },
        Place::Goal => {
            let g = cx.g();
            let ty = cx.quote_unfolded(&equation.carrier)?;
            let rhs = cx.quote_unfolded(&equation.rhs)?;
            let to_rhs = crate::carry::sym_of(&g, &ty, &rhs, equation.to_lhs.clone())?;
            let ty = ty.shift(&g, 2, 0)?;
            ProofsEquation {
                to_x: crate::carry::then_of(
                    &g,
                    &ty,
                    &lhs.shift(&g, 2, 0)?,
                    to_rhs.shift(&g, 2, 0)?,
                    q.clone(),
                )?,
                from_to_y: crate::carry::then_of(
                    &g,
                    &ty,
                    &rhs.shift(&g, 2, 0)?,
                    equation.to_lhs.shift(&g, 2, 0)?,
                    q,
                )?,
            }
        }
    })
}

impl Search<'_, '_> {
    /// The hook of [`replace_with`]: replaces `t`, a subterm under `under`
    /// binders of the goal, by the motive's variable if it's an occurrence.
    fn visit(&self, t: &Term, under: usize) -> Option<Term> {
        if self.error.borrow().is_some() {
            return Some(t.clone());
        }
        // A location wraps the term that is the candidate.
        if matches!(t, Term::Loc(..)) {
            return None;
        }
        self.stats.borrow_mut().visited += 1;
        if self.key == Key::Other("function")
            && let Err(e) = self.note_positions(t, under)
        {
            *self.error.borrow_mut() = Some(e);
            return Some(t.clone());
        }
        if let Some(found) = self.kept_if(t, under) {
            return Some(found);
        }
        if let Some(found) = self.carried(t, under) {
            return Some(found);
        }
        self.occurrence(t, under)
            .or_else(|| self.proofs_carried(t, under))
    }

    /// [`Search::visit`] for `t` as a candidate: the motive's variable if
    /// it's an occurrence.
    fn occurrence(&self, t: &Term, under: usize) -> Option<Term> {
        if key(t, under).as_ref() != Some(&self.key) {
            return None;
        }
        self.stats.borrow_mut().keyed += 1;
        if mentions_bound(t, under) {
            self.stats.borrow_mut().bound += 1;
            return None;
        }
        if self.recent > 0 && !mentions_recent(t, under, self.recent) {
            return None;
        }
        if let Some(pattern) = &self.as_written
            && self.first.borrow().is_none()
            && !fits_as_written(pattern, t, self.rule_metas)
        {
            return None;
        }
        match self.decide(t, under) {
            Ok(Some(candidate)) => {
                self.stats.borrow_mut().matched += 1;
                let mut first = self.first.borrow_mut();
                if first.is_none() {
                    *first = Some(candidate);
                }
                // Under the motive's `x` and `_`, and the goal's own binders.
                Some(Term::Var(under + 1))
            }
            Ok(None) => None,
            Err(e) => {
                *self.error.borrow_mut() = Some(e);
                Some(t.clone())
            }
        }
    }

    /// Under [`Carrying::KeepingIf`], `t` if it is an `if` computed to
    /// `elim.%match1 p a d y n t e` (`crate::carry::elim_helper`) whose test
    /// `t` holds an occurrence: with the test replaced, and for `d` the
    /// record of that test with `d`'s proofs, as they are, carried along
    /// `t = t[x']`. The proposition `p` and the branches stay, so a branch
    /// that uses its proof of `p` still type-checks, as a `cases` split on
    /// the test leaves it (`Generalise::kept_if`, `matching.rs`). Once the
    /// test is `True` or `False` the `if` is that branch, with the proof the
    /// decision gives.
    fn kept_if(&self, t: &Term, under: usize) -> Option<Term> {
        let (carry, level, equation, Carrying::KeepingIf) = self.carry.as_ref()? else {
            return None;
        };
        let level = *level;
        let (head, args) = t.spine_icit();
        let [
            (prop, _),
            (ty, _),
            (d, _),
            (yes, _),
            (no, _),
            (test, _),
            (e, _),
        ] = args[..]
        else {
            return None;
        };
        let g = self.cx.borrow().g();
        if !matches!(head.strip_loc(), Term::Def(id) if Some(*id) == crate::carry::elim_helper(&g))
            || !matches!(e.strip_loc(), Term::Refl)
        {
            return None;
        }
        let found = (|| -> Result<Option<Term>> {
            let moved = |l| Ok(Term::Var(level + 2 - 1 - l));
            let as_it_is = |p: &Term| {
                crate::lift::replace_with_under(&g, p, level, under, &moved, &|_, _| None)
            };
            let matched = self.stats.borrow().matched;
            let x =
                crate::lift::replace_with_under(&g, test, level, under, &moved, &|t, under| {
                    self.visit(t, under)
                })?;
            if self.stats.borrow().matched == matched || self.error.borrow().is_some() {
                return Ok(None);
            }
            self.carried.set(true);
            let s = as_it_is(test)?;
            // `t = t[y]`, under the two binders of a `J`'s motive: `x'` is
            // `y` there. The test's own proofs may mention the equation.
            let depth = level + 2 + under;
            let uses_equation = std::cell::Cell::new(false);
            let of_y = crate::lift::replace(&g, &x, depth, &|l| {
                uses_equation.set(uses_equation.get() || l == level + 1);
                Ok(Term::Var(if l == level { 1 } else { depth + 1 - l }))
            })?;
            if uses_equation.get() {
                return Ok(None);
            }
            let c = carry.along(&g, &s, of_y, &equation.shift(&g, under, 0)?)?;
            let field = |k| Term::Proj(carry.decidable, k, Rc::new(d.clone()));
            let (sound, complete) = match d.strip_loc() {
                Term::Ctor(_, 0, fields) if fields.len() == 3 => {
                    ((*fields[1]).clone(), (*fields[2]).clone())
                }
                _ => (field(1), field(2)),
            };
            let met = crate::carry::Met::Record(&sound, &complete);
            let decision = carry.carried(&g, met, &s, &c, x.clone(), &as_it_is)?;
            let parts = [
                as_it_is(prop)?,
                as_it_is(ty)?,
                decision,
                as_it_is(yes)?,
                as_it_is(no)?,
                x,
                Term::Refl,
            ];
            let call = (parts.into_iter().zip(&args)).fold(head.clone(), |f, (a, (_, icit))| {
                Term::App(Rc::new(f), Rc::new(a), *icit)
            });
            Ok(Some(call))
        })();
        match found {
            Ok(found) => found,
            Err(e) => {
                *self.error.borrow_mut() = Some(e);
                Some(t.clone())
            }
        }
    }

    /// `t` with a decision's proofs carried along the motive's equation, if
    /// it is one of the forms that need it (`crate::carry`) and its test is
    /// an occurrence.
    fn carried(&self, t: &Term, under: usize) -> Option<Term> {
        let (carry, level, equation, carrying) = self.carry.as_ref()?;
        let (met, holds) = carry.met(t)?;
        if key(&holds, under).as_ref() != Some(&self.key) || mentions_bound(&holds, under) {
            return None;
        }
        let found = (|| -> Result<Option<Term>> {
            if *carrying == Carrying::WhereOther
                && !self.decides_other(&met.sound(carry.decidable), under)?
            {
                return Ok(None);
            }
            if self.decide(&holds, under)?.is_none() {
                return Ok(None);
            }
            self.stats.borrow_mut().matched += 1;
            self.carried.set(true);
            let g = self.cx.borrow().g();
            let lhs = self.lhs_term.borrow().shift(&g, under + 2, 0)?;
            let moved = |l| Ok(Term::Var(level + 2 - 1 - l));
            let part = |p: &Term| {
                crate::lift::replace_with_under(&g, p, *level, under, &moved, &|t, under| {
                    self.visit(t, under)
                })
            };
            let c = equation.shift(&g, under, 0)?;
            let x = Term::Var(under + 1);
            Ok(Some(carry.carried(&g, met, &lhs, &c, x, &part)?))
        })();
        match found {
            Ok(found) => found,
            Err(e) => {
                *self.error.borrow_mut() = Some(e);
                Some(t.clone())
            }
        }
    }

    /// `t`, a call of a definition with a proof parameter, rebuilt with each
    /// proof argument whose earlier arguments the rewrite changes carried
    /// along the motive's equation `c: lhs = x'`, so that it has the type
    /// its place then expects: `J (y _ => T[y]) p c`, where `T[x']` is the
    /// parameter's type with the earlier arguments as rewritten
    /// (docs/proposals/match-generalise-proofs.md §7). Proofs only: data in
    /// such a place stays, and the motive is ill-formed as before, since
    /// what the rewritten goal says would no longer be about it. Any two
    /// proofs of a proposition are the same to the kernel (docs/core.md,
    /// rule I), so putting the left side back gives the goal. The places
    /// are those stage 1's `match` takes proofs out of
    /// ([`crate::matching::proof_parameter`]); a proof under the goal's
    /// binders is carried where it is, so it needs no closing over them.
    /// After the first attempt, one that mentions those binders is left as
    /// it is, as there it can be wrong to carry: a lambda's variable
    /// has no type of its own, so it takes its type from the goal as
    /// rewritten (the `h` of a decision's `sound = h => …` is about `x'`
    /// already), and carrying it would ask it to be about the left side
    /// (SW-7018). Only in the last attempts (`proofs` set), and `None` for
    /// anything else, whose parts the search then visits as usual.
    fn proofs_carried(&self, t: &Term, under: usize) -> Option<Term> {
        let (level, equations, bound) = self.proofs.as_ref()?;
        if !matches!(t.strip_loc(), Term::App(..)) {
            return None;
        }
        let (head, args) = crate::matching::spine(t);
        let Term::Def(f) = head else { return None };
        let g = self.cx.borrow().g();
        let def = g.env.get_def(*f)?;
        if !(1..args.len()).any(|k| crate::matching::proof_parameter(def, k)) {
            return None;
        }
        let found = (|| -> Result<Term> {
            let level = *level;
            let moved = |l| Ok(Term::Var(level + 2 - 1 - l));
            let part = |p: &Term| {
                crate::lift::replace_with_under(&g, p, level, under, &moved, &|t, under| {
                    self.visit(t, under)
                })
            };
            // The rebuilt call's context: the goal's, `x'`, `_`, and the
            // binders `t` is under. A `J` motive's body adds `y` and `q`.
            let depth = level + 2 + under;
            let from_to_y = equations.from_to_y.shift(&g, 2 + under, 2)?;
            let in_motive = |a: &Term| {
                crate::lift::replace(&g, a, depth, &|l| match l {
                    _ if l == level => Ok(Term::Var(1)),
                    _ if l == level + 1 => Ok(from_to_y.clone()),
                    _ => Ok(Term::Var(depth + 1 - l)),
                })
            };
            let c = equations.to_x.shift(&g, under, 0)?;
            let mut call = head.clone();
            // The head's type with the arguments so far, as the motive's
            // body would see them: `None` past its function types.
            let mut ty = Some(def.ty().clone());
            let mut changed = false;
            for (k, (a, icit)) in args.iter().enumerate() {
                let parts = match ty.as_ref().map(Term::strip_loc) {
                    Some(Term::Pi(_, _, dom, cod, _)) => Some((dom.clone(), cod.clone())),
                    _ => None,
                };
                let (rebuilt, seen) = match &parts {
                    Some((dom, _))
                        if changed
                            && crate::matching::proof_parameter(def, k)
                            && (*bound || !mentions_bound(a, under)) =>
                    {
                        let motive = crate::carry::motive((**dom).clone());
                        let p = a.shift(&g, 2, under)?;
                        let carried = Term::transport(
                            Rc::new(motive.clone()),
                            Rc::new(p.clone()),
                            Rc::new(c.clone()),
                            ProofMark::Proof,
                        );
                        self.carried.set(true);
                        // In a later motive's body the proof is carried
                        // along its own `q: lhs = y`.
                        let seen = Term::transport(
                            Rc::new(motive.shift(&g, 2, 0)?),
                            Rc::new(p.shift(&g, 2, 0)?),
                            Rc::new(Term::Var(0)),
                            ProofMark::Proof,
                        );
                        (carried, seen)
                    }
                    _ => {
                        let matched = self.stats.borrow().matched;
                        let rebuilt = part(a)?;
                        changed |= self.stats.borrow().matched > matched;
                        let seen = in_motive(&rebuilt)?;
                        (rebuilt, seen)
                    }
                };
                ty = match parts {
                    Some((_, cod)) => Some(cod.instantiate(&g, &seen)?),
                    None => None,
                };
                call = Term::App(Rc::new(call), Rc::new(rebuilt), *icit);
            }
            Ok(call)
        })();
        match found {
            Ok(found) => Some(found),
            Err(e) => {
                *self.error.borrow_mut() = Some(e);
                Some(t.clone())
            }
        }
    }

    /// Whether the decision whose `sound` is `sound` is known to decide a
    /// proposition that isn't about the left side (`a ∧ b` for an `if` on
    /// `a && b`): its type, inferred, doesn't mention it. Replacing the test
    /// alone would then leave the proofs typed by the old one. A proposition
    /// that mentions it (`m ≤ n` for `Nat.leq m n`) is replaced with the
    /// test, and the proofs, often `h => h`, type as they are.
    fn decides_other(&self, sound: &Term, under: usize) -> Result<bool> {
        if mentions_bound(sound, under) {
            return Ok(false);
        }
        let g = self.cx.borrow().g();
        let level = self.cx.borrow().level();
        let sound = match under {
            0 => sound.clone(),
            _ => crate::lift::replace_with(
                &g,
                sound,
                level + under,
                &|l| Ok(Term::Var(level - 1 - l)),
                &|_, _| None,
            )?,
        };
        let mut kcx = self.kcx.borrow_mut();
        let ty = match kernel::without_glue(&g, || kernel::infer(&mut kcx, &sound)) {
            Ok((_, ty)) => ty,
            Err(e) if fatal(&e) => return Err(e),
            Err(_) => return Ok(false),
        };
        let Value::Pi(_, _, _, cod, binder) = force(&g, ty)? else {
            return Ok(false);
        };
        let p = cod.open(&g, level, binder)?;
        let p = crate::check::quote_unfolded(&g, level + 1, &p)?;
        Ok(!crate::matching::occurs(
            &self.lhs_term.borrow().shift(&g, 1, 0)?,
            &p,
        ))
    }

    /// Notes the type of each lambda that `t`, under `under` binders of the
    /// goal, holds as an equation's side or as an argument of a call whose
    /// function's type is known, for [`Search::decide`]: a lambda carries no
    /// type for its variables, so its own type can't be inferred when it
    /// ignores one (`c => False`). Only positions whose type mentions no
    /// variable bound inside the goal are noted, as only such candidates
    /// are compared.
    fn note_positions(&self, t: &Term, under: usize) -> Result<()> {
        let is_lam = |a: &Rc<Term>| matches!(a.strip_loc(), Term::Lam(..));
        match t {
            Term::Eq(Some(ty), l, r) if is_lam(l) || is_lam(r) => {
                if mentions_bound(ty, under) {
                    return Ok(());
                }
                let cx = self.cx.borrow();
                let ty = cx.eval(&self.in_goal(ty, under)?)?;
                let mut positions = self.positions.borrow_mut();
                for side in [l, r].into_iter().filter(|a| is_lam(a)) {
                    positions.push((side.clone(), ty.clone()));
                }
            }
            Term::App(..) => {
                let mut args = Vec::new();
                let mut head = t;
                while let Term::App(f, a, _) = head {
                    args.push(a);
                    head = f;
                }
                if !args.iter().any(|a| is_lam(a)) || mentions_bound(head, under) {
                    return Ok(());
                }
                let head = self.in_goal(head, under)?;
                let cx = self.cx.borrow();
                let g = cx.g();
                let mut ty = match kernel::without_glue(&g, || {
                    kernel::infer(&mut self.kcx.borrow_mut(), &head)
                }) {
                    Ok((_, ty)) => ty,
                    Err(e) if fatal(&e) => return Err(e),
                    Err(_) => return Ok(()),
                };
                for a in args.into_iter().rev() {
                    let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
                        return Ok(());
                    };
                    if is_lam(a) {
                        self.positions
                            .borrow_mut()
                            .push((a.clone(), (*dom).clone()));
                    }
                    if mentions_bound(a, under) {
                        return Ok(());
                    }
                    ty = cod.apply(&g, cx.eval(&self.in_goal(a, under)?)?)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// `t`, a subterm under `under` binders of the goal that mentions none
    /// of them, in the goal's own context.
    fn in_goal(&self, t: &Term, under: usize) -> Result<Term> {
        if under == 0 {
            return Ok(t.clone());
        }
        let cx = self.cx.borrow();
        let level = cx.level();
        replace_with(
            &cx.g(),
            t,
            level + under,
            &|l| Ok(Term::Var(level - 1 - l)),
            &|_, _| None,
        )
    }

    /// The type [`Search::note_positions`] noted for `t`'s position.
    fn position_type(&self, t: &Term) -> Option<Value> {
        let at = |p: &Term| std::ptr::eq(p, t);
        self.positions
            .borrow()
            .iter()
            .find(|(p, _)| at(p) || at(p.strip_loc()))
            .map(|(_, ty)| ty.clone())
    }

    /// Whether the left side still holds one of the rule's own unknowns
    /// that stands for data. A proof's unknown (a premise, an `auto`
    /// argument) is left to [`discharge`] or `auto`, as it always was: a
    /// call shown with its proof argument (folded, `pick n h`) would
    /// otherwise take the goal's proof for it, and change the term of a
    /// rewrite that checked.
    fn leaves_open(&self, cx: &Ctx) -> Result<bool> {
        let lhs = self.reading.quote(cx, self.lhs)?;
        let mut open: Vec<usize> = lhs
            .subterms()
            .filter_map(|(t, _)| match t {
                Term::Meta(m) if *m >= self.rule_metas && !self.premise_metas.contains(m) => {
                    Some(*m)
                }
                _ => None,
            })
            .collect();
        open.dedup();
        for m in open {
            let (ty, auto) = {
                let metas = cx.metas().metas.borrow();
                let meta = &metas[m];
                (meta.ty.clone(), meta.ignorable.is_some())
            };
            if auto {
                continue;
            }
            match ty {
                Some((ty, at)) if at <= cx.level() && is_proof_type(cx, &ty)? => {}
                _ => return Ok(true),
            }
        }
        Ok(false)
    }

    /// Whether `t` is an occurrence of the left side, solving the rule's
    /// metavariables if it is and nothing if it isn't. An occurrence comes
    /// back as a term in the goal's own context.
    fn decide(&self, t: &Term, under: usize) -> Result<Option<Term>> {
        let mut cx = self.cx.borrow_mut();
        let cx: &mut Ctx = &mut cx;
        let g = cx.g();
        let level = cx.level();
        // The candidate in the goal's own context, where it mentions no
        // variable bound inside the goal.
        let candidate = if under == 0 {
            t.clone()
        } else {
            replace_with(
                &g,
                t,
                level + under,
                &|l| Ok(Term::Var(level - 1 - l)),
                &|_, _| None,
            )?
        };
        if crate::matching::same_shifted_but_proofs(&g, &candidate, &self.lhs_term.borrow(), 0, 0) {
            self.stats.borrow_mut().syntactic += 1;
            return Ok(Some(candidate));
        }
        let position = self.position_type(t);
        // A lambda's comparison also depends on the type of its position.
        let remembered = position.is_none();
        if remembered
            && (self.rejected.borrow().iter()).any(|r| crate::matching::same(r, &candidate))
        {
            self.stats.borrow_mut().cache_hits += 1;
            return Ok(None);
        }
        self.stats.borrow_mut().conversions += 1;
        let snapshot = Snapshot::take(cx);
        let before = self.remaining.get();
        // Bounded, a comparison gets at most its share; the rest stays.
        let (mut remaining, kept) = match self.compare {
            Compare::Converting => (before, 0),
            Compare::Bounded => (
                before.min(BOUNDED_COMPARISON),
                before.saturating_sub(BOUNDED_COMPARISON),
            ),
        };
        let bounded = kept > 0;
        let outcome = g
            .machine
            .budget
            .limited(&mut remaining, || -> Result<bool> {
                let value = eval(&g, &cx.env, &candidate)?;
                // A lambda's type, where it was found, settles the carrier's
                // unknowns that its own variables can't (one it ignores).
                if let Some(ty) = &position
                    && !cx.unify(ty, self.carrier)?
                {
                    return Ok(false);
                }
                if !has_carrier(cx, &mut self.kcx.borrow_mut(), &candidate, self.carrier)? {
                    return Ok(false);
                }
                if self.by_instances {
                    // The candidate's type has fixed the carrier: the rule's
                    // instances whose types are now known are found, and the
                    // projections stuck on them compute.
                    let only: Vec<usize> =
                        (self.rule_metas..cx.metas().metas.borrow().len()).collect();
                    cx.e.solve_ready_instances_keeping(&[], Some(&only))?;
                    let lhs = match snapshot.solved_since(cx).is_empty() {
                        true => {
                            let cached = self.refreshed.borrow().clone();
                            match cached {
                                Some(lhs) => lhs,
                                None => {
                                    let lhs = crate::interfaces::refresh(cx, self.lhs)?;
                                    *self.refreshed.borrow_mut() = Some(lhs.clone());
                                    lhs
                                }
                            }
                        }
                        false => crate::interfaces::refresh(cx, self.lhs)?,
                    };
                    return Ok(crate::undo::unify(cx, &value, &lhs)?
                        || crate::undo::unify_solving_arguments(cx, &value, &lhs)?);
                }
                let before = (self.reading != Reading::Unfolded).then(|| Snapshot::take(cx));
                if crate::undo::unify(cx, &value, self.lhs)? {
                    let Some(before) = before else {
                        return Ok(true);
                    };

                    if !self.leaves_open(cx)? {
                        return Ok(true);
                    }
                    // Matched by unfolding, with one of the rule's unknowns
                    // left open: `(?p.newline ?i).words` against
                    // `(printer.newline indent).words`, whose words don't
                    // depend on the indent. The call's arguments, as shown,
                    // say what it is; if they can't, the match stands.
                    before.restore(cx);
                    let again = Snapshot::take(cx);
                    if crate::undo::unify_solving_arguments(cx, &value, self.lhs)?
                        && !self.leaves_open(cx)?
                    {
                        return Ok(true);
                    }
                    again.restore(cx);
                    return crate::undo::unify(cx, &value, self.lhs);
                }
                if self.reading != Reading::Unfolded
                    && crate::undo::unify_solving_arguments(cx, &value, self.lhs)?
                {
                    return Ok(true);
                }
                // A `match` in the rule not lifted yet: an occurrence if it turns
                // out to be the same as the one here.
                Ok(crate::lift::mentions_draft(cx, &self.lhs_term.borrow())
                    && crate::lift::await_helpers(
                        cx,
                        &value,
                        self.lhs,
                        crate::lift::Failure::Mismatch,
                    )?)
            });
        self.remaining.set(remaining + kept);
        // A comparison past its share is a candidate left unreplaced: as a
        // copy hidden in a call is, for the completeness check to find.
        let outcome = match outcome {
            Ok(None) if bounded => Ok(Some(false)),
            outcome => outcome,
        };
        match outcome {
            Ok(Some(true)) => {
                // One way: nothing but the rule's own metavariables.
                let foreign = snapshot
                    .solved_since(cx)
                    .into_iter()
                    .any(|m| m < self.rule_metas);
                if foreign {
                    snapshot.restore(cx);
                    return Ok(None);
                }
                let solved = self.reading.quote(cx, self.lhs)?;
                *self.lhs_term.borrow_mut() = solved;
                self.refreshed.take();
                self.rejected.borrow_mut().clear();
                Ok(Some(candidate))
            }
            Ok(Some(false)) => {
                snapshot.restore(cx);
                let mut rejected = self.rejected.borrow_mut();
                if remembered && rejected.len() < REJECTED_REMEMBERED {
                    rejected.push(candidate);
                }
                Ok(None)
            }
            Ok(None) => {
                snapshot.restore(cx);
                Err(budget_error(
                    cx, self.rule, self.place, &candidate, self.lhs,
                ))
            }
            Err(e) => {
                if !fatal(&e) {
                    snapshot.restore(cx);
                }
                Err(e)
            }
        }
    }
}

/// The kernel's context for `cx`'s variables. The kernel never sees a
/// metavariable (it compares a solved one's head as it is), so what the
/// variables' types and values mention is read back with them replaced.
/// Read back folded, calls as calls (convertible with their unfoldings):
/// read back unfolded, every call in the context's types and values was
/// written out as what it computes to, for each `rewrite`, and AoC 2021 day
/// 16's `readPacketsSound` (a `rewrite` deep in nested `match`es, in a large
/// context) took 3 GB and 8 s to check; folded, 0.3 GB and 0.3 s (SW-1052).
/// A value with no unknown in it is taken as it is: read back and evaluated
/// again it would be the same value, and each `rewrite` read back every
/// hypothesis (about 10K nodes each in `Syntax.ReadBackHungAtoms`, SW-4635).
pub(crate) fn kernel_context<'e>(cx: &Ctx<'e>) -> Result<kernel::Ctx<'e>> {
    let zonked = |v: &Value| match crate::matching::holds_unknown(v) {
        true => cx.eval(&cx.quote_folded(v)?),
        false => Ok(v.clone()),
    };
    let plain = |v: &Value| matches!(v, Value::Neutral(Head::Var(_, _, _), s) if s.is_empty());
    let env = cx
        .env
        .iter()
        .map(|v| if plain(v) { Ok(v.clone()) } else { zonked(v) })
        .collect::<Result<Vec<_>>>()?;
    let types = cx.types.iter().map(zonked).collect::<Result<Vec<_>>>()?;
    Ok(kernel::Ctx::with_variables(
        &cx.g(),
        &env,
        &types,
        &cx.names,
        cx.span,
    ))
}

/// Whether `term`, a term in `cx`'s context, has type `carrier` (solving the
/// rule's metavariables in `carrier` if its type can be found).
///
/// The kernel infers the type of most terms, but a constructor or a
/// function is only checked against a type. Those are checked against the
/// carrier, if it has no unsolved metavariable to solve. If it has, or the
/// term has one the goal hasn't solved yet, nothing can be said and the
/// comparison is left to decide. That comparison is unification, not
/// conversion (`conv_now`, which needs one type for both, SW-4496): a
/// function against a constructor under eta is simply unequal there
/// (`unify::applicable`), and a match at another type than the goal's is
/// refused when the motive is checked (`E-REWRITE-MOTIVE`).
fn has_carrier(cx: &mut Ctx, kcx: &mut kernel::Ctx, term: &Term, carrier: &Value) -> Result<bool> {
    if let Some(ty) = kernel::without_glue(&cx.g(), || read_off_type(cx, term))? {
        return cx.unify(&ty, carrier);
    }
    match kernel::without_glue(&cx.g(), || kernel::infer(kcx, term)) {
        Ok((_, ty)) => return cx.unify(&ty, carrier),
        Err(e) if fatal(&e) => return Err(e),
        Err(_) => {}
    }
    let unsolved = |t: &Term| t.subterms().any(|(t, _)| matches!(t, Term::Meta(_)));
    let carrier_term = cx.quote_unfolded(carrier)?;
    if unsolved(&carrier_term)
        && !unsolved(term)
        && matches!(term.strip_loc(), Term::Lam(..))
        && let Some(fits) = lambda_carrier(cx, kcx, term, carrier)?
    {
        return Ok(fits);
    }
    if unsolved(term) || unsolved(&carrier_term) {
        return Ok(true);
    }
    let carrier = cx.eval(&carrier_term)?;
    match kernel::without_glue(&cx.g(), || kernel::check(kcx, term, &carrier)) {
        Ok(_) => Ok(true),
        Err(e) if fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// The type of `term`, a candidate taken from a well-typed goal, read off
/// its head without checking its arguments: a variable's or a
/// definition's type with each argument applied, or a constructor's type
/// when its data type has no parameters or indices. `None` for any other
/// form, or a term with an unknown in it, which [`has_carrier`] leaves to
/// the kernel as before.
///
/// What the kernel's `infer` would give, without its cost: it checks every
/// argument, and a candidate in a goal read back unfolded can be a large
/// term, the body of a step function computed on a variable (2021 day 11's
/// `cavern.step`, 70,000 nodes), whose check took nearly all of a
/// `rewrite`'s search budget for each copy of it (SW-5010). The arguments
/// were checked with the goal they come from.
pub(crate) fn read_off_type(cx: &Ctx, term: &Term) -> Result<Option<Value>> {
    if term.subterms().any(|(t, _)| matches!(t, Term::Meta(_))) {
        return Ok(None);
    }
    let mut head = term.strip_loc();
    while let Term::App(f, ..) = head {
        head = f.strip_loc();
    }
    match head {
        Term::Proj(..) => Ok(None),
        _ => type_off_head(cx, term),
    }
}

/// The type of `term`, a well-typed stuck term of `cx`'s context, read off
/// its head as [`read_off_type`] does, fields of records too. It may hold
/// unknowns, which the kernel refuses: `decode text` while its `[auto]`
/// argument is still to be found. `None` for a term headed by an unknown, or
/// of any other form.
pub(crate) fn type_off_head(cx: &Ctx, term: &Term) -> Result<Option<Value>> {
    let g = cx.g();
    let mut outer = Vec::new();
    let mut head = term.strip_loc();
    while let Term::App(inner, ..) | Term::Proj(_, _, inner) = head {
        outer.push(head);
        head = inner.strip_loc();
    }
    let mut ty = match head {
        Term::Var(ix) if *ix < cx.level() => cx.types[cx.level() - 1 - ix].clone(),
        Term::Def(id) => kernel::def_ty(&g, *id)?,
        Term::Ctor(d, _, _)
            if outer.is_empty()
                && g.env
                    .get_data(*d)
                    .is_some_and(|d| d.params().is_empty() && d.indices().is_empty()) =>
        {
            Value::Data(*d, Default::default())
        }
        _ => return Ok(None),
    };
    for around in outer.into_iter().rev() {
        ty = match (around, force(&g, ty)?) {
            (Term::App(_, a, icit), Value::Pi(_, pi_icit, _, cod, _)) if pi_icit == *icit => {
                cod.apply(&g, cx.eval(a)?)?
            }
            (Term::Proj(d, i, record), Value::Data(of, params)) if of == *d => {
                let data = g.data(*d);
                let Some((_, field)) = data.ctors().first().and_then(|c| c.fields.get(*i)) else {
                    return Ok(None);
                };
                let mut env = params.into_vec();
                env.truncate(data.params().len());
                for j in 0..*i {
                    env.push(cx.eval(&Term::Proj(*d, j, record.clone()))?);
                }
                eval(&g, &env, field)?
            }
            _ => return Ok(None),
        };
    }
    Ok(Some(ty))
}

/// Whether `term`, a lambda in `cx`'s context, has type `carrier`, whose
/// unknowns (the rule's: `?a → ?a → ?b` for `x y => ?f x y`) are solved on
/// the way. A lambda carries no type for its variables, so the kernel can't
/// infer one; here each variable takes the carrier's argument type, and the
/// body's type, inferred, must be the carrier's result. The argument types
/// are solved where the body passes a variable to a function, and the
/// result where the body's type is compared, so a candidate at another type
/// than the carrier's is refused here. `None`, with nothing solved, if the
/// body is beyond this simple inference (a constructor, a `match`) or the
/// carrier isn't a function type yet: the comparison is then left to
/// unification, as for any other term.
fn lambda_carrier(
    cx: &mut Ctx,
    kcx: &mut kernel::Ctx,
    term: &Term,
    carrier: &Value,
) -> Result<Option<bool>> {
    let snapshot = Snapshot::take(cx);
    let mark = cx.mark();
    let goal = cx.level();
    let fits = checks_against(cx, kcx, goal, term, carrier);
    match fits {
        Ok(Some(fits)) => {
            cx.reset(mark);
            if !fits {
                snapshot.restore(cx);
            }
            Ok(Some(fits))
        }
        Ok(None) => {
            snapshot.restore(cx);
            Ok(None)
        }
        Err(e) => {
            if !fatal(&e) {
                snapshot.restore(cx);
                return Ok(None);
            }
            Err(e)
        }
    }
}

/// [`lambda_carrier`]'s check of `term`, in `cx`'s context (the goal's
/// `goal` variables, then the variables of the lambdas around it), against
/// `ty`. Leaves those lambdas' variables bound in `cx`.
fn checks_against(
    cx: &mut Ctx,
    kcx: &mut kernel::Ctx,
    goal: usize,
    term: &Term,
    ty: &Value,
) -> Result<Option<bool>> {
    if let Term::Lam(name, _, body, _) = term.strip_loc() {
        let g = cx.g();
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty.clone())? else {
            return Ok(None);
        };
        cx.bind_hidden(name.clone(), (*dom).clone());
        let x = cx.last_var();
        let cod = cod.apply(&g, x)?;
        return checks_against(cx, kcx, goal, body, &cod);
    }
    let Some(found) = infers(cx, kcx, goal, term)? else {
        return Ok(None);
    };
    Ok(Some(cx.unify(&found, ty)?))
}

/// [`lambda_carrier`]'s type of `term`, in the context of
/// [`checks_against`]: a lambda's variable, a part that mentions none of
/// them (by the kernel, in the goal's context), or an application of one of
/// those to arguments, each checked against the function's argument type.
fn infers(cx: &mut Ctx, kcx: &mut kernel::Ctx, goal: usize, term: &Term) -> Result<Option<Value>> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let term = term.strip_loc();
    let inner = cx.level() - goal;
    if !mentions_bound(term, inner) {
        let g = cx.g();
        let outer = replace_with(
            &g,
            term,
            goal + inner,
            &|l| Ok(Term::Var(goal - 1 - l)),
            &|_, _| None,
        )?;
        return match kernel::without_glue(&g, || kernel::infer(kcx, &outer)) {
            Ok((_, ty)) => Ok(Some(ty)),
            Err(e) if fatal(&e) => Err(e),
            Err(_) => Ok(None),
        };
    }
    match term {
        Term::Var(ix) => Ok(Some(cx.types[cx.level() - 1 - ix].clone())),
        Term::App(f, a, _) => {
            let Some(fty) = infers(cx, kcx, goal, f)? else {
                return Ok(None);
            };
            let g = cx.g();
            let Value::Pi(_, _, dom, cod, _) = force(&g, fty)? else {
                return Ok(None);
            };
            let mark = cx.mark();
            let fits = checks_against(cx, kcx, goal, a, &dom)?;
            cx.reset(mark);
            if fits != Some(true) {
                return Ok(None);
            }
            let a = cx.eval(a)?;
            Ok(Some(cod.apply(&g, a)?))
        }
        _ => Ok(None),
    }
}

/// The part of a term that decides which candidates are worth comparing.
#[derive(Clone, PartialEq)]
pub(crate) enum Key {
    Def(DefId, usize),
    Ctor(DataId, usize, usize),
    Data(DataId, usize),
    /// A variable, by its index in the goal's own context, and its number of
    /// arguments.
    Var(usize, usize),
    Nat(Rc<num_bigint::BigUint>),
    /// Anything else, by what kind of term it is.
    Other(&'static str),
}

/// The key of `term`, a subterm under `under` binders; `None` if it can't be
/// an occurrence: a metavariable, or a bound variable, at its head.
pub(crate) fn key(term: &Term, under: usize) -> Option<Key> {
    let mut args = 0;
    let mut head = term.strip_loc();
    while let Term::App(f, _, _) = head {
        args += 1;
        head = f.strip_loc();
    }
    Some(match head {
        Term::Def(id) => Key::Def(*id, args),
        Term::Var(ix) if *ix >= under => Key::Var(ix - under, args),
        Term::Var(_) | Term::Meta(_) => return None,
        Term::Ctor(d, c, fields) if args == 0 => Key::Ctor(*d, *c, fields.len()),
        Term::Data(d, params) if args == 0 => Key::Data(*d, params.len()),
        Term::Nat(n) if args == 0 => Key::Nat(n.clone()),
        Term::Ctor(..) | Term::Data(..) | Term::Nat(_) => Key::Other("applied"),
        Term::Chars(_) => Key::Other("text"),
        Term::Sort(_) => Key::Other("sort"),
        Term::Pi(..) => Key::Other("function type"),
        Term::Lam(..) => Key::Other("function"),
        Term::Eq(..) => Key::Other("equation"),
        Term::Refl => Key::Other("byComputing"),
        Term::J(..) => Key::Other("J"),
        Term::Proj(..) => Key::Other("projection"),
        Term::Quot(form, ..) => Key::Other(form.name()),
        Term::Ann(..) => Key::Other("annotation"),
        Term::Let(..) => Key::Other("let"),
        Term::Case(..) | Term::NumCase(..) => Key::Other("case"),
        Term::App(..) | Term::Loc(..) => unreachable!("stripped above"),
    })
}

/// The [`key`] of a forced value read back unfolded, where its head is a
/// stuck call: known without the read, which computes its arguments.
fn forced_key(value: &Value) -> Option<Key> {
    let Value::Neutral(Head::Def(id), spine) = value else {
        return None;
    };
    let applied = spine.iter().all(|e| matches!(e, Elim::App(..)));
    applied.then(|| Key::Def(*id, spine.len()))
}

/// Whether `term`, under `under` binders of the goal, mentions one of them.
pub(crate) fn mentions_bound(term: &Term, under: usize) -> bool {
    under > 0
        && term.subterms().any(|(t, binders)| match t {
            Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) => {
                *ix >= binders && *ix - binders < under
            }
            _ => false,
        })
}

/// Whether `term`, under `under` binders of the goal, mentions one of the
/// last `recent` variables of the goal's context.
fn mentions_recent(term: &Term, under: usize, recent: usize) -> bool {
    term.subterms().any(|(t, binders)| match t {
        Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) => {
            *ix >= binders + under && *ix - binders - under < recent
        }
        _ => false,
    })
}

/// Whether the occurrences replaced in a motive's `body` (its variable `x'`)
/// are all inside proofs the compiler made of a decision's
/// (`crate::carry::without_made_proofs`): what an `if` taken to its branch
/// by an earlier step leaves of its test.
fn only_in_made_proofs(cx: &Ctx, body: &Term) -> bool {
    crate::carry::without_made_proofs(&cx.g(), body, cx.level() + 2)
        .is_ok_and(|shown| !shown.mentions(1))
}

/// The refusal of a rule whose left side is only left where
/// [`only_in_made_proofs`] says: there is nothing for it to rewrite, and
/// replacing it inside those proofs would not type-check.
fn nothing_left(cx: &Ctx, rule_span: Span, place: Place, lhs: &Value) -> Diagnostic {
    // After a `match` or `cases` on the test, the rule's own left side is
    // the constructor the arm is about (`ok: True = True`).
    let decided = matches!(
        force(&cx.g(), lhs.clone()),
        Ok(Value::Ctor(..) | Value::Nat(_))
    );
    let lhs = shown(cx, lhs);
    let (message, label, note) = match decided {
        true => (
            format!(
                "`rewrite` has nothing to replace in {}: the rule's left side is `{lhs}` here",
                place.the()
            ),
            "the test this rule is about is already decided here".to_string(),
            format!(
                "a `match` or `cases` above put `{lhs}` for the test and took the `if` on it to \
                 its branch, so no test is left for a rule to replace"
            ),
        ),
        false => (
            format!(
                "`rewrite` has no `{lhs}` left to replace in {}",
                place.the()
            ),
            format!("the `if` on `{lhs}` is already at its branch"),
            format!(
                "an earlier step replaced `{lhs}` and took the `if` on it to its branch; what is \
                 left of it is inside the proof that branch was given, which changes nothing {} \
                 says",
                place.the()
            ),
        ),
    };
    Diagnostic::rewrite_motive(message)
        .with_label(rule_span, label)
        .with_note(note)
        .with_note("drop this rule")
}

/// Checks that `x _ => body` is a motive: the body is a type with `x` of
/// the equation's type and `_ : rhs = x` in scope (`rhs` is the side `J`
/// starts from). The kernel would reject a `J` whose motive isn't, but here
/// the message can say why. [`Motive::Unsolved`] if the body holds an
/// unknown not solved yet, which the kernel can't check: the caller keeps
/// the motive for [`Elaborator::check_kept_motives`].
#[allow(clippy::too_many_arguments)]
fn check_motive(
    cx: &Ctx,
    rule_span: Span,
    place: Place,
    goal: &Value,
    motive: &Term,
    carrier: &Value,
    rhs: &Value,
    lhs: &Value,
) -> Result<Motive> {
    let Term::Lam(_, _, inner, _) = motive else {
        unreachable!("a motive is a function");
    };
    let Term::Lam(_, _, body, _) = &**inner else {
        unreachable!("a motive takes two arguments");
    };
    // Solved unknowns are put in first: a proof carried along the rule
    // holds the rule's proof, whose implicit arguments (`Eq.flipped`'s) are
    // solved by now, and left as unknowns they would let an ill-formed
    // motive through to the kernel (SW-7018).
    let has_meta = |t: &Term| t.subterms().any(|(t, _)| matches!(t, Term::Meta(_)));
    let solved;
    let body = match has_meta(body) {
        false => &**body,
        true => match cx.e.zonk_keeping(body, cx.level() + 2, &|_| true) {
            Ok(zonked) if !has_meta(&zonked) => {
                solved = zonked;
                &solved
            }
            _ => return Ok(Motive::Unsolved),
        },
    };
    let zonked = |v: &Value| cx.eval(&cx.quote_folded(v)?);
    let (carrier, rhs) = (zonked(carrier)?, zonked(rhs)?);
    let mut kcx = kernel_context(cx)?;
    kcx.bind("x'".into(), carrier.clone(), cx.mark_of_type(&carrier));
    let x = kcx.last_var();
    kcx.bind(
        "_".into(),
        Value::Eq(
            Rc::new(carrier).into(),
            Rc::new(rhs).into(),
            Rc::new(x).into(),
        ),
        ProofMark::Proof,
    );
    // Glued, as the check only accepts or rejects: unglued, the type of a
    // variable the body uses (`w: Wrap (slow x)`) is evaluated with its
    // calls computed.
    match kernel::check_type(&mut kcx, body) {
        Ok(_) => Ok(Motive::Checked),
        Err(e) if fatal(&e) => Err(e),
        Err(_) if only_in_made_proofs(cx, body) => Err(nothing_left(cx, rule_span, place, lhs)),
        Err(e) => Err(Diagnostic::rewrite_motive(format!(
            "replacing `{}` everywhere in {} doesn't give a valid proposition",
            shown(cx, lhs),
            place.the()
        ))
        .with_label(
            rule_span,
            format!(
                "{} with this replaced by a variable doesn't type-check",
                place.the()
            ),
        )
        .with_note(format!(
            "the checker says: {}",
            e.labels.first().map_or(e.message.clone(), |l| format!(
                "{} ({})",
                e.message, l.message
            ))
        ))
        .with_note(format!(
            "something in {} can depend on the term being replaced, such as the proof an \
                 `auto` argument carries (the `d != 0` in `x % d`)",
            place.the()
        ))
        .with_note(
            "rewrite a larger term that contains it (such as `x % d`), or state the step with \
             `calc`",
        ))
        .map_err(|d| {
            ne_note(
                cx,
                d,
                place,
                goal,
                &written_under(cx, body, &["x'", "_"]),
                &shown(cx, lhs),
            )
        })
        .map_err(
            |d| match crate::equation_notes::branch_note(cx.e, &[body]) {
                Some(note) => d.with_note(note),
                None => d,
            },
        ),
    }
}

/// `STITCHWORT_TRACE_REWRITE`: a search's header, with the rule's two
/// sides, how the goal and left side are read, and what is carried.
#[cold]
fn trace_attempt(
    cx: &Ctx,
    place: Place,
    equation: &Equation,
    lhs_term: &Term,
    (reading, compare, carrying, calls, proofs): (Reading, Compare, Carrying, bool, Option<bool>),
    by_instances: bool,
) {
    let reading = match reading {
        Reading::Unfolded => "unfolded",
        Reading::Folded => "folded",
        Reading::AsWritten => "as written",
    };
    let compare = match compare {
        Compare::Converting => "converting",
        Compare::Bounded => "bounded",
    };
    let carrying = match carrying {
        Carrying::No => "no decision proofs carried",
        Carrying::WhereOther => "decision proofs carried where other",
        Carrying::Everywhere => "decision proofs carried everywhere",
        Carrying::KeepingIf => "only the tests of `if`s replaced",
    };
    let calls = if calls { ", accessor calls met" } else { "" };
    let proofs = match proofs {
        None => String::new(),
        Some(bound) => format!(", goal's proofs carried (bound: {bound})"),
    };
    let instances = if by_instances { ", by instances" } else { "" };
    crate::trace::rewrite_line(&format!(
        "attempt ({reading}, {compare}; {carrying}{calls}{proofs}{instances}) in {}",
        place.the()
    ));
    let (lhs, rhs) =
        crate::trace::text_aside(cx, || (written(cx, lhs_term), shown(cx, &equation.rhs)));
    crate::trace::rewrite_line(&format!("  rule: {lhs} = {rhs}"));
}

/// `STITCHWORT_TRACE_REWRITE`: what [`check_motive`] said.
#[cold]
fn trace_checked(what: &str, checked: &Result<Motive>) {
    let text = match checked {
        Ok(Motive::Checked) => "checked, well-formed".to_string(),
        Ok(Motive::Unsolved) => "skipped: the motive holds an unsolved unknown".to_string(),
        Err(e) if e.did_not_apply == Some(DidNotApply::RewriteMotive) => format!(
            "ill-formed: {}",
            e.notes
                .iter()
                .find_map(|n| n.strip_prefix("the checker says: "))
                .unwrap_or(&e.message)
        ),
        Err(e) => format!("error {}: {}", e.code, e.message),
    };
    crate::trace::rewrite_line(&format!("{what}: {text}"));
}

/// What [`check_motive`] could say of a motive it didn't refuse.
enum Motive {
    Checked,
    /// Its body holds an unknown not solved yet.
    Unsolved,
}

/// A motive [`check_motive`] couldn't check when its `rewrite` was
/// elaborated, as its body held an unknown solved only later (an implicit
/// argument that a later line fixes). Nothing else looks at it before the
/// kernel, which would refuse an ill-formed one with a bare type mismatch
/// inside the `J`, so it is checked once the declaration part is settled
/// ([`Elaborator::check_kept_motives`]). Kept in the attempt
/// (`Attempt::kept_motives`) only for a step the rewrite returns, so that
/// an attempt undone takes it back with the step.
pub(crate) struct KeptMotive {
    saved: crate::check::Saved,
    rule_span: Span,
    place: KeptPlace,
    goal: Value,
    motive: Term,
    carrier: Value,
    from: Value,
    lhs: Value,
    /// Whether it has been checked and found well-formed.
    checked: Cell<bool>,
}

/// A [`Place`] that owns its target's name.
#[derive(PartialEq, Eq)]
enum KeptPlace {
    Goal,
    Target(Option<String>),
    Inside,
}

impl KeptPlace {
    fn of(place: Place) -> Self {
        match place {
            Place::Goal => KeptPlace::Goal,
            Place::Target(name) => KeptPlace::Target(name.map(str::to_string)),
            Place::Inside => KeptPlace::Inside,
        }
    }

    fn place(&self) -> Place<'_> {
        match self {
            KeptPlace::Goal => Place::Goal,
            KeptPlace::Target(name) => Place::Target(name.as_deref()),
            KeptPlace::Inside => Place::Inside,
        }
    }
}

impl crate::Elaborator {
    /// Checks the motives kept by [`check_motive`] ([`KeptMotive`]) whose
    /// unknowns are solved now, before a term goes to the kernel: a group
    /// of helpers about to be admitted (`lift.rs`), and the end of a
    /// declaration part ([`crate::Elaborator::finish`]). An ill-formed one
    /// is `E-REWRITE-MOTIVE`, as it would have been with the unknowns
    /// solved when it was made. Only a check, the same one [`check_motive`]
    /// makes of a motive with no unknowns: it solves nothing, and refuses
    /// only a motive the kernel would refuse in the `J`. A motive whose
    /// body, sides or context still hold an unknown, or that mentions a
    /// definition not defined yet (a helper admitted with its owner), stays
    /// kept: [`crate::Elaborator::finish`] drops what is left, for the
    /// kernel to check as before.
    ///
    /// Any other error on the way (a resource limit reading a type back,
    /// say) leaves the motive to the kernel too, rather than refusing a
    /// program the kernel might accept.
    pub(crate) fn check_kept_motives(&self) -> Result<()> {
        // Marked rather than removed, so the list's length stays what an
        // attempt's mark counted, and an error caught by an alternative
        // leaves the others kept.
        let kept = self.attempt.kept_motives.borrow();
        for k in kept.iter().filter(|k| !k.checked.get()) {
            let cx = k.saved.ctx(self);
            let checked = match settled_motive(&cx, k) {
                Some(true) => check_motive(
                    &cx,
                    k.rule_span,
                    k.place.place(),
                    &k.goal,
                    &k.motive,
                    &k.carrier,
                    &k.from,
                    &k.lhs,
                ),
                _ => Ok(Motive::Unsolved),
            };
            if crate::trace::rewrite_on() {
                trace_checked("[deferred] check_kept_motives", &checked);
            }
            match checked {
                Ok(Motive::Checked) => k.checked.set(true),
                Err(d) if d.did_not_apply == Some(DidNotApply::RewriteMotive) => return Err(d),
                Ok(Motive::Unsolved) | Err(_) => {}
            }
        }
        Ok(())
    }
}

/// Whether the kept motive `k`, its sides and the types of its context
/// (`cx`, restored from it) hold no unknown left unsolved and mention no
/// definition not defined yet; `None` if that can't be read.
fn settled_motive(cx: &Ctx, k: &KeptMotive) -> Option<bool> {
    let e = cx.e;
    let settled = |term: &Term, level: usize| {
        let zonked = e.zonk_keeping(term, level, &|_| true).ok()?;
        Some(!zonked.subterms().any(|(t, _)| match t {
            Term::Meta(_) => true,
            Term::Def(d) => e.kernel.def(*d).state() == stitchwort_core::globals::State::Pending,
            _ => false,
        }))
    };
    // The context's types are read back in the whole context, as
    // `kernel_context` reads them: after a case split, a variable's type
    // can mention the pattern's variables, bound after it.
    let level = cx.level();
    let mut all = settled(&k.motive, level)?;
    for side in [&k.carrier, &k.from].into_iter().chain(cx.types.iter()) {
        all &= settled(&cx.quote_folded(side).ok()?, level)?;
    }
    Some(all)
}

/// Whether `x _ => body`, which holds unknowns, is a motive whatever they
/// turn out to be: [`check_motive`]'s check, with each unknown taken as a
/// variable of its type bound before `x`. A term that type-checks with a
/// variable `y: T` in place of the unknown does with anything of type `T`
/// there, so `true` means the `J` checks once they are solved. `false`
/// where that can't be said: an unknown with no recorded type or scope, one
/// applied to anything but the variables in scope where it was made (its
/// type is a value in that context), a type that itself holds an unknown,
/// or a body that only checks for some values of them.
///
/// For the search as written ([`as_written`]), which otherwise can't keep a
/// motive with an unknown: `(_, rewrite h)` proving an `∃`, whose goal
/// holds the witness's unknown. The usual search's motive is the goal read
/// back unfolded, where a `1000 * c` is a sum a thousand deep (SW-6774).
pub(super) fn motive_checks_for_any_unknowns(
    cx: &Ctx,
    motive: &Term,
    carrier: &Value,
    rhs: &Value,
) -> Result<bool> {
    let Term::Lam(_, _, inner, _) = motive else {
        return Ok(false);
    };
    let Term::Lam(_, _, body, _) = &**inner else {
        return Ok(false);
    };
    let g = cx.g();
    let level = cx.level();
    // Each unknown in the body, with its type and the levels it is applied to.
    let mut unknowns: Vec<(usize, Value, Rc<[usize]>)> = Vec::new();
    for (t, _) in body.subterms() {
        let Term::Meta(m) = t else {
            continue;
        };
        if unknowns.iter().any(|(n, ..)| n == m) {
            continue;
        }
        let (Some((ty, arity)), Some(scope)) =
            (cx.metas().meta_type(*m), cx.metas().meta_scope(*m))
        else {
            return Ok(false);
        };
        if arity != scope.len() || scope.iter().any(|&l| l >= level) {
            return Ok(false);
        }
        let ty = cx.eval(&cx.quote_folded(&ty)?)?;
        if crate::matching::holds_unknown(&ty) {
            return Ok(false);
        }
        unknowns.push((*m, ty, scope));
    }
    if unknowns.is_empty() {
        return Ok(false);
    }
    let count = unknowns.len();
    // The body's context, `level` variables then `x` and `_`, becomes the
    // context, the unknowns' variables, then `x` and `_`.
    let depth = level + 2;
    let new_depth = depth + count;
    let at = |l: usize| Term::Var(new_depth - 1 - l);
    let failed = Cell::new(false);
    let generalised = replace_with(
        &g,
        body,
        depth,
        &|l| Ok(at(if l < level { l } else { l + count })),
        &|t, under| {
            let (Term::Meta(m), args) = t.spine() else {
                return None;
            };
            let (k, (_, _, scope)) = unknowns.iter().enumerate().find(|(_, (n, ..))| n == m)?;
            let applied_to_scope = args.len() == scope.len()
                && args.iter().zip(scope.iter()).all(|(a, &l)| {
                    matches!(a.strip_loc(), Term::Var(ix)
                        if *ix >= under && depth - 1 - (ix - under) == l)
                });
            if !applied_to_scope {
                failed.set(true);
                return Some(t.clone());
            }
            Some(Term::Var(under + new_depth - 1 - (level + k)))
        },
    )?;
    if failed.get()
        || generalised
            .subterms()
            .any(|(t, _)| matches!(t, Term::Meta(_)))
    {
        return Ok(false);
    }
    let zonked = |v: &Value| cx.eval(&cx.quote_folded(v)?);
    let (carrier, rhs) = (zonked(carrier)?, zonked(rhs)?);
    if crate::matching::holds_unknown(&carrier) || crate::matching::holds_unknown(&rhs) {
        return Ok(false);
    }
    let mut kcx = kernel_context(cx)?;
    for (_, ty, _) in &unknowns {
        kcx.bind("y'".into(), ty.clone(), cx.mark_of_type(ty));
    }
    kcx.bind("x'".into(), carrier.clone(), cx.mark_of_type(&carrier));
    let x = kcx.last_var();
    kcx.bind(
        "_".into(),
        Value::Eq(
            Rc::new(carrier).into(),
            Rc::new(rhs).into(),
            Rc::new(x).into(),
        ),
        ProofMark::Proof,
    );
    match kernel::check_type(&mut kcx, &generalised) {
        Ok(_) => Ok(true),
        Err(e) if fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// Whether the motive applied to the left side and the proof computes back to
/// the goal. The result of the `J` is what the motive gives there, so this is
/// what makes it prove the goal. `None`: out of search budget.
///
/// It follows from a match when comparison is congruent. It need not once
/// comparison ignores some parts (calc-rewrite.md §6.2, the round-trip check).
fn round_trip(
    cx: &Ctx,
    motive: &Term,
    lhs: &Value,
    proof: &Value,
    goal: &Value,
    carried: bool,
    remaining: &mut u64,
) -> Result<Option<bool>> {
    let g = cx.g();
    g.machine.budget.limited(remaining, || -> Result<bool> {
        let motive = cx.eval(motive)?;
        let back = apply(&g, apply(&g, motive, lhs.clone())?, proof.clone())?;
        // Carried decisions differ from the goal's only in their proofs,
        // which unification compares where two calls of a `match`'s helper
        // are compared by their arguments; the kernel's comparison, which
        // goes on to unfold them, decides.
        Ok(cx.unify(&back, goal)?
            || (carried && stitchwort_core::value::conv(&g, cx.level(), &back, goal)?))
    })
}

/// [`round_trip`] for a left side with a `match` not lifted yet: whether the
/// motive gives the goal back if that `match` is the same as the one it
/// replaced, which is checked once it is lifted (`lift::await_helpers`).
fn round_trip_awaiting_helpers(
    cx: &mut Ctx,
    motive: &Term,
    lhs: &Value,
    proof: &Value,
    goal: &Value,
) -> Result<bool> {
    if !crate::lift::mentions_draft(cx, &cx.quote_unfolded(lhs)?) {
        return Ok(false);
    }
    let g = cx.g();
    let back = apply(&g, apply(&g, cx.eval(motive)?, lhs.clone())?, proof.clone())?;
    crate::lift::await_helpers(cx, &back, goal, crate::lift::Failure::Mismatch)
}

/// A term for a message. An unknown the rule left open is shown by its
/// parameter's name (`_f`), not applied to every variable in scope as it is
/// made, but to those the rule's own functions bind (`x y => _f x y`).
fn written(cx: &Ctx, term: &Term) -> String {
    written_under(cx, term, &[])
}

/// [`written`] for a term under `binders` of its own beyond `cx`'s context,
/// named in order from the outermost.
fn written_under(cx: &Ctx, term: &Term, binders: &[&str]) -> String {
    let mut names = cx.shown_names(false);
    names.extend(binders.iter().map(|&b| stitchwort_core::Name::from(b)));
    stitchwort_core::pretty::term_for_message_in(
        &cx.g(),
        cx.e,
        &names,
        &tidy(cx, term, binders.len()),
    )
}

/// Whether [`written`] shortens `term` (to `…` inside).
fn shortened(cx: &Ctx, term: &Term) -> bool {
    let tidy = tidy(cx, term, 0);
    let short =
        stitchwort_core::pretty::term_for_message_in(&cx.g(), cx.e, &cx.shown_names(false), &tidy);
    short != stitchwort_core::pretty::term_in(&cx.g(), cx.e, &cx.shown_names(false), &tidy)
}

/// `term`, under `under` binders of its own beyond `cx`'s context, with
/// each unknown the rule left open as [`written`] shows it.
fn tidy(cx: &Ctx, term: &Term, under: usize) -> Term {
    let level = cx.level() + under;
    let names = rule_names(cx, term);
    let bare = |t: &Term, _: usize| {
        let (head, args) = t.spine();
        let Term::Meta(m) = head else { return None };
        if args.is_empty() || !(args.iter()).all(|a| matches!(a.strip_loc(), Term::Var(_))) {
            return None;
        }
        let shown = (names.iter().find(|(of, _)| of == m)).map_or(*m, |(_, shown)| *shown);
        let scope = cx.metas().meta_context(*m).unwrap_or(args.len());
        if args.len() <= scope {
            return Some(Term::Meta(shown));
        }
        // The printer leaves out the context it was made in.
        let mut call = Term::Meta(shown);
        for arg in args {
            call = Term::app(call, arg.clone());
        }
        Some(call)
    };
    replace_with(
        &cx.g(),
        term,
        level,
        &|l| Ok(Term::Var(level - 1 - l)),
        &bare,
    )
    .unwrap_or_else(|_| term.clone())
}

/// For each open unknown of `term` that stands for a parameter of the rule,
/// that parameter's own: turning the equation round solves `etaTwo _`'s `_f`
/// with the unknown `y` of the lemma that does it (`_x = _y`), and a reader
/// knows only `f`. Not where two would then be shown alike.
fn rule_names(cx: &Ctx, term: &Term) -> Vec<(usize, usize)> {
    let metas = cx.metas();
    let mut open: Vec<usize> = Vec::new();
    for (t, _) in term.subterms() {
        if let Term::Meta(m) = t
            && !open.contains(m)
        {
            open.push(*m);
        }
    }
    let label = |m: usize| metas.meta_param_label(m);
    let mut shown: Vec<(usize, usize)> = Vec::new();
    for &m in &open {
        let Some(own) = (0..m).find(|&o| label(o).is_some() && stands_for(cx, o, m)) else {
            continue;
        };
        let taken = (open.iter().filter(|&&o| o != m))
            .chain(shown.iter().map(|(_, shown)| shown))
            .any(|&o| label(o) == label(own));
        if !taken {
            shown.push((m, own));
        }
    }
    shown
}

/// Whether unknown `solved` was solved with unknown `open`, both applied to
/// the variables they were made in and what those are followed by.
fn stands_for(cx: &Ctx, solved: usize, open: usize) -> bool {
    let metas = cx.metas();
    let Some(mut value) = metas.meta_solution(solved) else {
        return false;
    };
    if metas.meta_context(solved) != metas.meta_context(open) {
        return false;
    }
    let g = cx.g();
    let mut level = 0;
    loop {
        match force(&g, value) {
            Ok(lambda @ Value::Lam(..)) => match apply(&g, lambda, Value::var_unmarked(level)) {
                Ok(body) => value = body,
                Err(_) => return false,
            },
            Ok(Value::Neutral(Head::Meta(m), spine)) => {
                return m == open
                    && spine.len() == level
                    && (spine.iter().enumerate()).all(|(l, elim)| {
                        matches!(elim, Elim::App(arg, _) if crate::lift::is_var(arg, l))
                    });
            }
            _ => return false,
        }
        level += 1;
    }
}

/// A value for a message, as [`written`], with calls as calls (`n / 1`),
/// as other messages show them (docs/proposals/folded-calls.md, stage 3).
fn shown(cx: &Ctx, value: &Value) -> String {
    match folded(cx, value) {
        Some(term) => written(cx, &term),
        None => "…".into(),
    }
}

/// The rule's left side as [`shown`], but as a program writes it: a call of
/// a function that only a marked definition stands for in programs
/// ([`Elaborator::whole_over`]) under that definition's name, and an
/// optional argument the rule left open left out.
fn sought(cx: &Ctx, lhs: &Value) -> String {
    let Some(term) = folded(cx, lhs) else {
        return "…".into();
    };
    let term = tidy(cx, &term, 0);
    let (Term::Def(id), args) = term.spine_icit() else {
        return written(cx, &term);
    };
    let id = cx.e.whole_over(*id).unwrap_or(*id);
    let g = cx.g();
    let defaults = g.shown.param_defaults(id);
    // The printer leaves out an argument that is its default's own call.
    let left_out = |k: usize| {
        let default = defaults.as_ref()?.params.get(k)?.as_ref()?;
        default
            .captures
            .iter()
            .try_fold(Term::Def(default.helper), |call, &p| {
                let (arg, icit) = args.get(p)?;
                Some(Term::App(Rc::new(call), Rc::new((*arg).clone()), *icit))
            })
    };
    let mut call = Term::Def(id);
    for (k, (arg, icit)) in args.iter().enumerate() {
        let open = matches!(arg.strip_loc(), Term::Meta(_));
        let arg = (open.then(|| left_out(k)).flatten()).unwrap_or_else(|| (*arg).clone());
        call = Term::App(Rc::new(call), Rc::new(arg), *icit);
    }
    written(cx, &call)
}

/// `value` read back with calls as calls, if it can be.
fn folded(cx: &Ctx, value: &Value) -> Option<Term> {
    cx.guess(|| cx.quote_folded(value))
}

/// A value for a message, as [`written`], as it computes: what the search
/// compares (D484).
fn shown_computed(cx: &Ctx, value: &Value) -> String {
    match cx.quote_unfolded(value) {
        Ok(term) => written(cx, &term),
        Err(_) => "…".into(),
    }
}

/// Whether the rule is a generated arm equation whose left side, a call,
/// computes rather than stays stuck.
fn computing_arm_equation(cx: &mut Ctx, rule: &RewriteRule, equation: &Equation) -> Result<bool> {
    if crate::equation_notes::rule_equation(&rule.proof).is_none() {
        return Ok(false);
    }
    let Value::Call(id, ..) = &equation.lhs else {
        return Ok(false);
    };
    let g = cx.g();
    let forced = force(&g, equation.lhs.clone())?;
    Ok(!matches!(
        &forced,
        Value::Call(other, ..) | Value::Neutral(Head::Def(other), _) if other == id
    ))
}

/// Whether the goal, an equation, already holds by computing (`byComputing`):
/// within what is left of the search budget, and solving nothing.
fn holds_by_computing(cx: &mut Ctx, goal: &Value, remaining: &mut u64) -> Result<bool> {
    let g = cx.g();
    let Value::Eq(_, left, right) = force(&g, goal.clone())? else {
        return Ok(false);
    };
    let snapshot = Snapshot::take(cx);
    match g
        .machine
        .budget
        .limited(remaining, || cx.unify(&left, &right))
    {
        Err(e) if fatal(&e) => Err(e),
        outcome => {
            let solved_nothing = snapshot.solved_since(cx).is_empty();
            snapshot.restore(cx);
            Ok(matches!(outcome, Ok(Some(true))) && solved_nothing)
        }
    }
}

/// The error of the waiting check whose placeholder heads `side`, a rule's
/// side with no head to look for, if one does.
fn waiting_head(cx: &Ctx, side: &Term) -> Result<Option<Diagnostic>> {
    match side.strip_loc().spine().0.strip_loc() {
        Term::Meta(m) => cx.e.waiting_error_for(*m),
        _ => Ok(None),
    }
}

fn unknown_head(cx: &Ctx, rule: &RewriteRule, place: Place, equation: &Equation) -> Diagnostic {
    let side = if rule.reverse { "right" } else { "left" };
    let premises = &equation.premises;
    // Explicit arguments left off the rule's end become unknowns, and a side
    // that is just one of them (`Nat.oneMul`'s `1 * n` computes to `n`) has
    // no head: the fix is to write the argument, not an implicit one. A side
    // headed by something else unknown (an implicit `f`) is not helped by
    // naming them.
    let g = cx.g();
    let head_meta = |value: &Value| match force(&g, value.clone()) {
        Ok(Value::Neutral(Head::Meta(m), _)) => Some(m),
        _ => None,
    };
    let head_is_left_off = head_meta(&equation.lhs).is_some_and(|m| {
        premises
            .iter()
            .any(|p| cx.eval(&p.meta).ok().and_then(|v| head_meta(&v)) == Some(m))
    });
    let left_off: Vec<String> = premises
        .iter()
        .filter(|_| head_is_left_off)
        .filter_map(|p| p.name.as_ref().map(|n| format!("`{n}`")))
        .collect();
    let note = if left_off.is_empty() {
        "give the implicit arguments explicitly, such as `[f := …]`".to_string()
    } else {
        format!(
            "the rule's explicit argument{} {} {} left off, and the {side} side computes to {}: \
             write {} after the rule, such as `rule value`",
            if left_off.len() == 1 { "" } else { "s" },
            left_off.join(", "),
            if left_off.len() == 1 { "is" } else { "are" },
            if left_off.len() == 1 {
                "it"
            } else {
                "one of them"
            },
            if left_off.len() == 1 { "it" } else { "them" },
        )
    };
    Diagnostic::error(
        "E-REWRITE-RULE",
        format!("this equation's {side} side starts with an unknown function"),
    )
    .with_kind(Kind::RewriteUnknownHead)
    .with_label(
        rule.proof.span(),
        format!(
            "there is no function or constructor of its {side} side to look for in {}",
            place.the()
        ),
    )
    .with_note(note)
}

/// The goal as it was written (a `calc` step's line, or the type of the
/// definition being checked), if that is what `goal` computes from: for
/// messages, since `rewrite` searches the goal as it computes.
fn goal_as_written(cx: &mut Ctx, written: Option<Term>, goal: &Value) -> Result<Option<Term>> {
    let own = match cx.arm_goal_as_written(goal) {
        Some(term) => Some(term),
        None => cx
            .goal
            .as_ref()
            .and_then(|(level, term)| (*level == cx.level()).then(|| Term::clone(term))),
    };
    for term in written.into_iter().chain(own) {
        let Ok(value) = cx.eval(&term) else { continue };
        if crate::undo::unify(cx, &value, goal)? {
            return Ok(Some(term));
        }
    }
    Ok(None)
}

/// What a search that found nothing looked through, for [`nothing_found`].
struct Searched<'a> {
    /// How many rules of the same `rewrite` came before.
    index: usize,
    place: Place<'a>,
    /// The goal as it was written, if that is what it computes from.
    as_written: Option<Term>,
    /// The goal already holds by computing.
    done: bool,
    /// The rule's left side has unknowns of its own, so it was looked for
    /// inside function arguments too.
    open: bool,
    /// The rule written the other way round would rewrite something in the
    /// goal: the direction is the mistake, not the search.
    other_direction: bool,
    /// The term after `then` proves the goal as it is, without this rule.
    without_rewrite: bool,
    /// A part of the goal as it is shown (calls as calls) that computes to
    /// the rule's left side, though the goal as it computes holds no copy of
    /// it: see [`equal_in_folded_goal`].
    computed_past: Option<Term>,
}

/// The smallest part of `goal`, read back with calls as calls, that is equal
/// to `lhs` by computing, for a search that found no copy of `lhs` in the
/// goal as it computes. Such a part is the left side seen before the calls
/// around it were computed (`pred2 (acc + Succ steps) 0` computes to `acc +
/// steps`, which has no `Succ (acc + steps)` in it, though its argument is
/// one), so the note that says so is a fact about this goal and rule, not a
/// guess. Only parts outside any binder, and at most [`FOLDED_CANDIDATES`] of
/// them, are compared; the comparison is within the search budget, and a
/// comparison that fails or runs out is a part that isn't it.
fn equal_in_folded_goal(
    cx: &Ctx,
    lhs: &Value,
    goal: &Value,
    remaining: &mut u64,
) -> Result<Option<Term>> {
    let g = cx.g();
    let Some(shown) = stitchwort_core::value::quote_shown_within_words(&g, cx.level(), goal) else {
        return Ok(None);
    };
    let found = g
        .machine
        .budget
        .limited(remaining, || -> Result<Option<Term>> {
            let mut best: Option<(usize, Term)> = None;
            for (part, _) in shown
                .subterms()
                .filter(|&(t, under)| under == 0 && !t.spine().1.is_empty())
                .take(FOLDED_CANDIDATES)
            {
                let size = part.subterms().count();
                if best.as_ref().is_some_and(|(s, _)| *s <= size) {
                    continue;
                }
                let Ok(value) = cx.eval(part) else { continue };
                if crate::guess::conv(&g, cx.level(), &value, lhs) {
                    best = Some((size, part.clone()));
                }
            }
            Ok(best.map(|(_, t)| t))
        });
    match found {
        Ok(found) => Ok(found.flatten()),
        Err(e) if fatal(&e) => Err(e),
        Err(_) => Ok(None),
    }
}

/// How many parts of a shown goal [`equal_in_folded_goal`] compares.
const FOLDED_CANDIDATES: usize = 400;

/// Whether `body`, the term after `then`, already checks against `goal` as it
/// stands: the goal may already have computed past the rule (`depth + Succ
/// more` is `Succ (depth + more)`). Tried within what is left of the search
/// budget, and undone either way; a failed attempt reports nothing. Not where
/// it leaves a goal open: a `?` checks against anything.
fn checks_without_rewrite(
    cx: &mut Ctx,
    body: &Expr,
    goal: &Value,
    remaining: &mut u64,
) -> Result<bool> {
    crate::undo::only_to_say(cx, |cx| {
        let before = Snapshot::take(cx);
        let goals = cx.e.pending_goals();
        let g = cx.g();
        let outcome = g
            .machine
            .budget
            .limited(remaining, || check(cx, body, goal));
        match outcome {
            // Solving an unknown is not evidence: the body may check only
            // because the attempt fixed something the failed rewrite left open.
            Ok(Some(_)) => Ok(before.solved_since(cx).is_empty() && cx.e.pending_goals() == goals),
            Err(e) if fatal(&e) => Err(e),
            _ => Ok(false),
        }
    })
}

/// Whether the rule written the other way round would rewrite something in
/// `goal`: the side `rewrite` would then look for occurs in it. Tried after a
/// search found nothing, with the rule elaborated again; whatever it did is
/// undone.
fn other_direction_rewrites(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    goal: &Value,
) -> Result<bool> {
    let flipped = RewriteRule {
        reverse: !rule.reverse,
        unfold: rule.unfold,
        proof: rule.proof.clone(),
        span: rule.span,
    };
    let mut remaining = search_budget(cx);
    let outcome = crate::undo::only_to_say(cx, |cx| -> Result<bool> {
        let equation = elaborate_rule(cx, &flipped, place)?;
        let term = cx.quote_unfolded(goal)?;
        let lhs_term = cx.quote_unfolded(&equation.lhs)?;
        let Some(computed) = key(&lhs_term, 0) else {
            return Ok(false);
        };
        // A bare variable occurs in almost any goal that mentions it, so it
        // says nothing about the rule's direction (SW-1400: a rule `n * 1 =
        // n` flipped looks for `n`, which is not a mistake to point at).
        // Only a side with an outer function of its own counts.
        if matches!(&computed, Key::Var(_, 0)) {
            return Ok(false);
        }
        // Nothing with the side's outer function and number of arguments:
        // no search can find it, by computing or otherwise.
        let candidate = term.subterms().any(|(t, under)| {
            !matches!(t, Term::Loc(..)) && key(t, under).as_ref() == Some(&computed)
        });
        if !candidate {
            return Ok(false);
        }
        // First the occurrences that use no variable bound inside the goal,
        // as most mistakes have.
        let before_replace = Snapshot::take(cx);
        let replaced = replace_solving_instances(
            cx,
            &flipped,
            place,
            &equation,
            goal,
            Shape::Whole(&term),
            0,
            &mut remaining,
        )?;
        if replaced.step.is_some() {
            return Ok(true);
        }
        before_replace.restore(cx);
        if equation.open(&lhs_term) {
            // The side may occur only inside functions passed to calls, which
            // the rule's congruence lemmas rewrite, as in `rewrite_once`.
            let keys = under::Keys {
                computed,
                written: under::written_key(cx, &equation.lhs),
            };
            let mut skipped = under::Skipped::default();
            match under::sites(
                cx,
                &flipped,
                &keys,
                &term,
                cx.level(),
                &mut remaining,
                &mut skipped,
            ) {
                Ok(sites) if !sites.is_empty() => return Ok(true),
                Err(e) if fatal(&e) => return Err(e),
                _ => {}
            }
        }
        Ok(false)
    });
    match outcome {
        Ok(found) => Ok(found),
        Err(e) if fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

fn nothing_found(
    cx: &Ctx,
    rule: &RewriteRule,
    searched: Searched,
    lhs: &Value,
    goal: &Value,
    found: &Stats,
) -> Diagnostic {
    let Searched {
        index,
        place,
        as_written,
        done,
        open,
        other_direction,
        without_rewrite,
        computed_past,
    } = searched;
    let shown_lhs = sought(cx, lhs);
    let computed_lhs = shown_computed(cx, lhs);
    // Compared before the names are a program's, which change no term.
    let computes = computed_lhs != shown(cx, lhs);
    let goal_text = cx.show(goal);
    let mut error = Diagnostic::rewrite_nothing(format!(
        "`rewrite` found no `{shown_lhs}` in {}",
        place.the()
    ))
    .with_label(rule.span, format!("looking for `{shown_lhs}`"));
    let what = match place {
        Place::Goal => "goal".to_string(),
        Place::Target(Some(name)) => format!("`{name}`"),
        Place::Target(None) | Place::Inside => "its type".to_string(),
    };
    let after = match index {
        0 => String::new(),
        1 => " after the rule before this one".to_string(),
        _ => format!(" after the {index} rules before this one"),
    };
    if ne_read_as_prop(&goal_text, &shown_lhs) && crate::check::goal_wrote_ne(cx, goal) {
        error = error.with_note(NE_AS_PROP_NOTE);
    }
    if let Value::Neutral(Head::Def(inner), _) = lhs
        && let Some(whole) = cx.e.whole_over(*inner)
    {
        let whole = cx.g().def(whole).name().to_string();
        error = error.with_note(format!(
            "the code this goal is about has no `{whole}` at this point: either it is missing \
             from the code, or this proof is for other code"
        ));
    }
    match as_written.map(|t| written(cx, &t)) {
        Some(text) if text != goal_text => {
            error = error
                .with_note(format!("{what} as written: `{text}`"))
                .with_note(format!("{what} as it computes{after}: `{goal_text}`"));
        }
        _ => error = error.with_note(format!("{what}{after}: `{goal_text}`")),
    }
    if without_rewrite {
        error = error.with_note(
            "the proof checks without this rewrite: the goal already computed past it; drop the \
             `rewrite`",
        );
    }
    if let Some(part) = computed_past {
        error = error.with_note(format!(
            "the goal has `{}`, which computes to the rule's left side, but the goal as it \
             computes has gone past it, so the search can't see it: state the step as a chain \
             (`calc`, or `Eq.trans` with `Eq.cong`), which works from the goal as written",
            written(cx, &part)
        ));
    }
    if matches!(place, Place::Goal)
        && let Some(name) = hypothesis_holding(cx, rule, lhs)
    {
        error = error.with_note(format!(
            "`{name}` has `{shown_lhs}`: to rewrite a hypothesis rather than the goal, name it \
             with `at`, as `rewrite … at {name} then …`"
        ));
    }
    if let Some(equation) = crate::equation_notes::rule_equation(&rule.proof) {
        error = error.with_note(crate::equation_notes::computed_equation_note(&equation));
    }
    if computes && computed_lhs != shown_lhs {
        error = error.with_note(format!(
            "the search compares what terms compute to: it looked for `{computed_lhs}`, what \
             `{shown_lhs}` computes to, in what {} computes to",
            place.the()
        ));
    }
    if done && !without_rewrite {
        // Only a goal is tested (an equation `byComputing` would prove). When the
        // proof already checks without the rewrite, the note above says so
        // more specifically, and this one would say nearly the same.
        error = error.with_note(match index {
            0 => "the goal already holds by computing, so `byComputing` proves it without a `rewrite`"
                .to_string(),
            _ => format!(
                "the goal already holds by computing{after}, so `byComputing` proves it: this rule and \
                 what follows it aren't needed"
            ),
        });
    }
    let direction = if rule.reverse {
        "to replace the left side by the right, write the rule without `<-`"
    } else {
        "to replace the right side by the left, write `rewrite <- …`"
    };
    if other_direction {
        // The rule's other side occurs, so the direction is the mistake: say
        // so first, and leave out the notes about how the search compares
        // terms, which have nothing to do with it.
        error.add_note_at(0, direction.to_string());
    } else {
        error = error.with_generic_note(
            "occurrences are looked for by their outer function and compared by computing; one \
             that uses a variable bound inside a function argument is rewritten through the \
             congruence lemma of the call the function is passed to",
        );
        error = error.with_generic_note(direction);
        if found.bound > 0 {
            error = error.with_note(if open {
                "some had the right outer function but use a variable bound inside the goal \
                 other than by a function argument (such as `(x: A) -> …`), where `rewrite` \
                 can't go: introduce the variable first (`x => rewrite …`)"
            } else {
                "some had the right outer function but use a variable bound inside the goal, and \
                 didn't match there: inside a function argument the rule is elaborated again, \
                 once for each function, so write `_` for its arguments that use the function's \
                 variable (`rewrite Nat.mulSucc k _`)"
            });
        }
    }
    if let Some(note) = crate::matching::unsplit_match_note(&goal_text) {
        error = error.with_note(note);
    }
    // A goal shown with `…` may hide the part that nearly matched.
    if goal_text.contains('…')
        && let Some(near) = nearest_call(cx, lhs, goal)
    {
        error = error.with_note(format!(
            "the goal is shortened above; the nearest call to `{}` in it is `{near}`",
            shown_computed(cx, lhs)
        ));
    }
    // The pattern may be inside the body of an opaque definition in the goal.
    if !cx.e.only_tested()
        && let (Some(pattern), Ok(goal_term)) = (folded(cx, lhs), cx.quote_unfolded(goal))
    {
        let ids = crate::opaque::declined_holding(&cx.g(), &[goal_term], &pattern);
        for note in crate::opaque::opaque_notes(cx.e, &ids) {
            error = error.with_note(note);
        }
    }
    error
}

/// The call in `goal`, as it computes, that has the same function and
/// number of arguments as `lhs` and the most arguments in common with it
/// (the smallest such call if they tie), written for a message. Only calls
/// outside any binder of the goal, whose variables a message can name; an
/// argument of `lhs` that is an unknown the rule left open matches anything.
fn nearest_call(cx: &Ctx, lhs: &Value, goal: &Value) -> Option<String> {
    let needle = cx.quote_unfolded(lhs).ok()?;
    let hay = cx.quote_unfolded(goal).ok()?;
    let (head, wanted) = needle.spine();
    if wanted.is_empty() {
        return None;
    }
    let open = |t: &Term| matches!(t.spine().0, Term::Meta(_));
    hay.subterms()
        .filter(|&(_, under)| under == 0)
        .filter_map(|(t, _)| {
            let (h, args) = t.spine();
            if args.len() != wanted.len() || !crate::matching::same(head, h) {
                return None;
            }
            let differing = args
                .iter()
                .zip(&wanted)
                .filter(|(a, w)| !open(w) && !crate::matching::same(w, a))
                .count();
            Some((differing, t.subterms().count(), t))
        })
        .min_by_key(|&(differing, size, _)| (differing, size))
        .map(|(_, _, t)| written(cx, t))
}

/// The name of the latest variable in scope whose type has `lhs` in it, as
/// it computes, other than the variable the rule applies.
fn hypothesis_holding(cx: &Ctx, rule: &RewriteRule, lhs: &Value) -> Option<String> {
    let needle = cx.quote_unfolded(lhs).ok()?;
    let mut head = &rule.proof;
    while let Expr::App(function, _) = head {
        head = function;
    }
    let applied = match head {
        Expr::Var(name) => cx.lookup(&name.text),
        _ => None,
    };
    (0..cx.types.len()).rev().find_map(|level| {
        if Some(level) == applied {
            return None;
        }
        let name = cx.name_of_level(level)?;
        let ty = cx.quote_unfolded(&cx.types[level]).ok()?;
        crate::matching::occurs(&needle, &ty).then(|| name.to_string())
    })
}

/// `candidate` is a term of the goal (or the target's type) in `cx`'s
/// context, as the search saw it: computed, so it can be long. Both terms
/// are put in notes, shortened.
fn budget_error(
    cx: &Ctx,
    rule: &RewriteRule,
    place: Place,
    candidate: &Term,
    lhs: &Value,
) -> Diagnostic {
    let side = if rule.reverse { "right" } else { "left" };
    let long = shortened(cx, candidate) || folded(cx, lhs).is_some_and(|term| shortened(cx, &term));
    let mut error = Diagnostic::rewrite_budget(format!(
        "`rewrite` couldn't decide whether a part of {} is the rule's {side} side",
        place.the()
    ))
    .with_label(
        rule.span,
        "comparing them by computing ran out of budget, so the rewrite can't tell which \
         occurrences to replace",
    );
    let (part, other) = (written(cx, candidate), shown(cx, lhs));
    error = match part == other {
        true => error.with_note(format!(
            "both are written `{part}`; what ran out is comparing what they, and what is \
             around them, compute to"
        )),
        false => error
            .with_note(format!(
                "the part of {}, as it computes: `{part}`",
                place.the()
            ))
            .with_note(format!("the rule's {side} side: `{other}`")),
    }
    .with_note("this is about cost, not truth: the two may well be equal");
    if long {
        error = error.with_note(
            "the terms are shortened (`…`); set `STITCHWORT_FULL_TERMS=1` to see them whole",
        );
    }
    error.with_note("state the step with `calc`, or rewrite with a more specific equation")
}

/// `d` with the `!=` note when a `Bool` `!=` (`lhs`) was read as `≠` in the
/// goal as written. Only a rewrite of the goal itself gets it: a target's
/// type may be written `≠` even where the goal says `!=`.
fn ne_note(
    cx: &Ctx,
    d: Diagnostic,
    place: Place,
    goal: &Value,
    goal_text: &str,
    lhs: &str,
) -> Diagnostic {
    if matches!(place, Place::Goal)
        && ne_read_as_prop(goal_text, lhs)
        && crate::check::goal_wrote_ne(cx, goal)
    {
        d.with_note(NE_AS_PROP_NOTE)
    } else {
        d
    }
}

fn round_trip_error(
    cx: &Ctx,
    rule: &RewriteRule,
    place: Place,
    lhs: &Value,
    first: Option<&Term>,
) -> Diagnostic {
    let lhs = shown(cx, lhs);
    let message = match first {
        Some(first) => format!(
            "`{}` matched `{lhs}` only up to a detail that comparison ignores",
            written(cx, first)
        ),
        None => format!(
            "replacing `{lhs}` changes {} in a way that can't be undone",
            place.the()
        ),
    };
    Diagnostic::rewrite_motive(message)
        .with_label(
            rule.span,
            format!(
                "after replacing it, {} no longer computes to what it was",
                place.the()
            ),
        )
        .with_note("rewrite a larger term that contains it, or state the step with `calc`")
}

#[cfg(test)]
mod tests {
    use stitchwort_core::Sort;
    use stitchwort_syntax::SourceMap;

    use super::*;

    fn span() -> Span {
        let mut sources = SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    fn ty(n: u32) -> Term {
        Term::Sort(Sort::Type(n))
    }

    #[test]
    fn a_motive_that_does_not_give_the_goal_back_fails_the_round_trip() {
        let e = crate::Elaborator::test_elaborator();
        let cx = Ctx::new(&e, span());
        // The goal is `Type0 = Type0`. The motive for replacing `Type0` by `Type1`
        // is `x _ => x = Type0`: applied to `Type0` it gives the goal...
        let goal = Value::Eq(
            Rc::new(Value::Sort(Sort::Type(1))).into(),
            Rc::new(Value::Sort(Sort::Type(0))).into(),
            Rc::new(Value::Sort(Sort::Type(0))).into(),
        );
        let lam = |body: Term| {
            Term::Lam(
                "x".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "_".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            )
        };
        let eq = |a: Term, b: Term| Term::Eq(Some(Rc::new(ty(1))), Rc::new(a), Rc::new(b));
        let right = lam(eq(Term::Var(1), ty(0)));
        let lhs = Value::Sort(Sort::Type(0));
        let mut remaining = 1_000_000;
        assert_eq!(
            round_trip(
                &cx,
                &right,
                &lhs,
                &Value::Refl,
                &goal,
                false,
                &mut remaining
            )
            .unwrap(),
            Some(true)
        );
        // ...and one that dropped an occurrence, `x _ => x = x`, gives
        // `Type0 = Type0` too, but `x _ => Type1 = x` doesn't.
        let wrong = lam(eq(ty(1), Term::Var(1)));
        assert_eq!(
            round_trip(
                &cx,
                &wrong,
                &lhs,
                &Value::Refl,
                &goal,
                false,
                &mut remaining
            )
            .unwrap(),
            Some(false)
        );
        // Out of budget is neither.
        let mut none = 0;
        assert_eq!(
            round_trip(&cx, &right, &lhs, &Value::Refl, &goal, false, &mut none).unwrap(),
            None
        );
    }

    #[test]
    fn a_motive_body_is_written_with_its_binders_named() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        cx.bind_hidden("a".into(), Value::Sort(Sort::Type(0)));
        // `a = x'` under the motive's `x'` and `_`: `a`, the outermost
        // variable, is past the context's own depth there.
        let body = Term::Eq(
            Some(Rc::new(ty(0))),
            Rc::new(Term::Var(2)),
            Rc::new(Term::Var(1)),
        );
        assert_eq!(written_under(&cx, &body, &["x'", "_"]), "a = x'");
    }

    #[test]
    fn a_candidate_of_another_type_is_not_of_the_carrier() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        // `x: Type0` and `p: x`: the variable `p` has type `x`.
        cx.bind_hidden("x".into(), Value::Sort(Sort::Type(0)));
        cx.bind_hidden("p".into(), Value::var_unmarked(0));
        let p = Term::Var(0);
        let mut kcx = kernel_context(&cx).unwrap();
        assert!(has_carrier(&mut cx, &mut kcx, &p, &Value::var_unmarked(0)).unwrap());
        assert!(!has_carrier(&mut cx, &mut kcx, &p, &Value::Sort(Sort::Type(0))).unwrap());
        // A type with an unsolved metavariable in it is solved by the check.
        let m = cx.metas().new_meta(span());
        let spine = vec![stitchwort_core::value::Elim::App(
            Value::var_unmarked(0),
            Icit::Explicit,
        )];
        let unknown = Value::Neutral(stitchwort_core::value::Head::Meta(m), spine.into());
        assert!(has_carrier(&mut cx, &mut kcx, &p, &unknown).unwrap());
        assert!(cx.g().meta_solution(m).is_some());
    }

    #[test]
    fn keys_compare_the_head_and_the_number_of_arguments() {
        let app = |f: Term, a: Term| Term::app(f, a);
        let f = Term::Def(DefId(3));
        assert!(key(&app(f.clone(), Term::Var(0)), 0) == key(&app(f.clone(), Term::Var(5)), 0));
        assert!(key(&app(f.clone(), Term::Var(0)), 0) != key(&f, 0));
        // A variable's key is its index in the goal's context.
        assert!(key(&Term::Var(2), 1) == Some(Key::Var(1, 0)));
        // A bound variable or a metavariable at the head can't be an occurrence.
        assert!(key(&app(Term::Var(0), Term::Var(1)), 1).is_none());
        assert!(key(&Term::Meta(0), 0).is_none());
    }

    #[test]
    fn a_term_mentions_a_bound_variable_only_below_its_own_binders() {
        let app = |f: Term, a: Term| Term::app(f, a);
        let f = Term::Def(DefId(0));
        // Under one binder of the goal: `f #0` mentions it, `f #1` doesn't.
        assert!(mentions_bound(&app(f.clone(), Term::Var(0)), 1));
        assert!(!mentions_bound(&app(f.clone(), Term::Var(1)), 1));
        // A binder of its own shifts: `f (y => #1)` mentions the goal's `#0`.
        let lam = |b: Term| Term::Lam("y".into(), Icit::Explicit, Rc::new(b), ProofMark::Unknown);
        assert!(mentions_bound(&app(f.clone(), lam(Term::Var(1))), 1));
        assert!(!mentions_bound(&app(f, lam(Term::Var(0))), 1));
        assert!(!mentions_bound(&Term::Var(0), 0));
    }
}
