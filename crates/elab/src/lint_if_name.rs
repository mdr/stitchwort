//! `L-IF-NAME-UNUSED`: the name `h` of an `if h: cond then … else …` that
//! the branches don't need. The bare `if cond` puts the condition's proof in
//! scope for the branches too, unnamed, and `arithmetic` (like `cases`)
//! reads every hypothesis in scope; so `h` is needless where nothing
//! mentions it, or where it is only an item of an `arithmetic [...]` list.
//! Where a branch still has a `?`, the name may yet be wanted.
//! A use as an argument (`f x h`) is not this lint's: `auto` could fill it,
//! but that is another term, and the lint doesn't look.
//!
//! The syntactic rule is here ([`if_name_uses`]); the checker notes, while
//! elaborating, whether the branches do without the name (`check::check_if`).
//! On a plain `Bool` test in a definition the bare `if` gives them its fact
//! only for some of the proofs that want it (an `auto` or an `arithmetic`,
//! not a `byFacts` or a `cases`), so there it is tried ([`bare_if_checks`]).

use stitchwort_core::term::Term;
use stitchwort_syntax::Span;
use stitchwort_syntax::ast::{Expr, Name};

use crate::check::{Ctx, Result};
use crate::module::{Ref, free_names_of};
use crate::proof_chain::sub_expressions;

/// One `arithmetic [...]` written in an `if h:`'s branches, with the items
/// of its list that are `h`.
pub struct ArithmeticUse {
    /// The whole `arithmetic [...]`.
    pub omega: Span,
    /// Each item of the list, in order.
    pub facts: Vec<Span>,
    /// Which of the items are `h`.
    pub names: Vec<usize>,
}

/// Whether the bare `if`, which `check` checks, does without the name that
/// `lists` hold, each proof in it found now. A trial: the checker's state and
/// the declaration's budget are left as they were, and any failure, of
/// resources too, is "no".
pub(crate) fn bare_if_checks(
    cx: &mut Ctx,
    lists: &[ArithmeticUse],
    check: impl FnOnce(&mut Ctx) -> Result<Term>,
) -> bool {
    let items = lists
        .iter()
        .flat_map(|l| l.names.iter().map(|&i| l.facts[i]))
        .collect();
    let retries = cx.e.decl.if_retry_failed.take();
    let unlisted = cx.e.decl.unlisted.replace(items);
    cx.e.decl.in_hint_trial.set(true);
    let checks = crate::undo::only_to_say(cx, |cx| {
        let before = crate::undo::Snapshot::take(cx);
        crate::lint_fact_hints::apart(cx, |cx| {
            crate::undo::attempt(cx, |cx| {
                let queued = crate::queue::queued(cx);
                let obligations = cx.e.obligations_queued();
                check(cx)?;
                let outside = before.metas();
                if !cx.e.settles_from(queued, outside)? || !cx.e.provable_since(obligations)? {
                    return Ok(false);
                }
                // An unknown from outside was solved, by a default perhaps:
                // what comes after the `if` may say otherwise.
                Ok(before.solved_since(cx).iter().all(|&m| m >= outside))
            })
        })
    });
    cx.e.decl.in_hint_trial.set(false);
    cx.e.decl.unlisted.replace(unlisted);
    cx.e.decl.if_retry_failed.replace(retries);
    matches!(checks, Ok(Some(true)))
}

/// How `then` and `otherwise` use `h`: `None` if any use is not an item of an
/// `arithmetic [...]` list (or a `cases h`), or if a `?` is left in them,
/// else the lists that name it, which is none if nothing does.
pub fn if_name_uses(h: &Name, then: &Expr, otherwise: &Expr) -> Option<Vec<ArithmeticUse>> {
    let dotted = format!("{}.", h.text);
    let mut used: Vec<Span> = Vec::new();
    for branch in [then, otherwise] {
        for r in free_names_of(branch) {
            let name = match r {
                Ref::Name(n) | Ref::Dot(n, ..) => n,
            };
            if name.text == h.text || name.text.starts_with(&dotted) {
                used.push(name.span);
            }
        }
    }
    let mut lists: Vec<ArithmeticUse> = Vec::new();
    let mut stack = vec![then, otherwise];
    while let Some(e) = stack.pop() {
        match e {
            Expr::Cases { targets, .. } if targets.iter().any(|t| t.text == h.text) => {
                return None;
            }
            Expr::Goal(_) => return None,
            Expr::Omega { facts, span } => {
                let names: Vec<usize> = (facts.iter().enumerate())
                    .filter(|(_, f)| {
                        matches!(f, Expr::Var(n) if n.text == h.text && used.contains(&n.span))
                    })
                    .map(|(i, _)| i)
                    .collect();
                if !names.is_empty() {
                    lists.push(ArithmeticUse {
                        omega: *span,
                        facts: facts.iter().map(Expr::span).collect(),
                        names,
                    });
                }
            }
            _ => {}
        }
        sub_expressions(e, &mut stack);
    }
    let listed: usize = lists.iter().map(|l| l.names.len()).sum();
    // Every use is an item of a list; a name used twice at one place counts
    // twice in `used` only if the pre-pass reports it twice.
    let mut distinct = used.clone();
    distinct.sort_by_key(|s| (s.start, s.end));
    distinct.dedup();
    (distinct.len() == listed).then(|| {
        lists.sort_by_key(|l| l.omega.start);
        lists
    })
}
