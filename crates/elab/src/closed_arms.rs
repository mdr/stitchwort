//! The right-hand side of an arm that a `match` leaves out, where
//! `arithmetic` proves it (SW-9285).
//!
//! An arm may be left out only where computing alone rules its case out, not
//! by a search (D3534), so with `corner ≤ at` in scope a `match at < corner`
//! needs its `True` arm. `arithmetic` proves such a case, whatever the goal
//! is, and the error says so in place of leaving a `?`.
//!
//! **When.** Once the declaration has failed for good, with an error that
//! lists missing cases: the body is checked once more, as far as that `match`
//! ([`Elaborator::closed_arms`]), as [`crate::said_where`] does for another
//! message. There each of the first cases listed is tried as the user would
//! write it: the `match` with that arm, `arithmetic` on its right, is checked,
//! the other arms left out of it. Nothing is kept of that but whether it
//! checked.
//!
//! **Where.** The `match`es in the bodies of definitions and theorems, in a
//! file that has `arithmetic`'s library. Not in a body with a `?`, whose goals
//! are those of the first check.

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::ast::{Alt, Expr, MatchKind};
use stitchwort_syntax::{Diagnostic, FileId, MissingCases, Span};

use crate::Elaborator;
use crate::cases_followed::BodyBefore;
use crate::check::{Ctx, Result};
use crate::matching::near;
use crate::{matching, queue, retries, undo};
use stitchwort_core::Value;

/// The steps the second check may take however few the first did, and the most
/// it may take: about a quarter of a second, and five.
const LEAST: u64 = 5_000_000;
const MOST: u64 = 100_000_000;

/// How often a case is tried: a `match` may be checked first where less is
/// known, before what is around it is tried another way.
const LOOKS: usize = 2;

/// A case to try, of the `match` at `at`.
struct Wanted {
    at: Span,
    /// Which of the cases its error lists.
    case: usize,
    pattern: String,
    looks: usize,
}

/// `state::Decl::closed_arms`.
#[derive(Default)]
pub(crate) struct ClosedArms {
    wanted: RefCell<Vec<Wanted>>,
    /// The cases that `arithmetic` proves: of which `match`, and which.
    found: RefCell<Vec<(Span, usize)>>,
    looking: Cell<bool>,
}

impl ClosedArms {
    pub(crate) fn is_empty(&self) -> bool {
        !self.looking.get() && self.wanted.borrow().is_empty() && self.found.borrow().is_empty()
    }
}

/// How a `match` is checked: as a definition of its own
/// ([`matching::check_match`]), or in the case tree of the definition it is
/// the right-hand side of ([`matching::in_tree`]).
#[derive(Clone, Copy)]
pub(crate) enum Way {
    Lifted,
    InTree,
}

/// Where the body is being checked only for the cases its `match`es leave out:
/// tries those of the `match` `expr`, which is being checked `way`, and stops
/// the check once there are no more to try.
#[inline]
pub(crate) fn looked_at(cx: &mut Ctx, expr: &Expr, goal: &Value, way: Way) -> Result<()> {
    match cx.e.decl.closed_arms.looking.get() {
        true => look(cx, expr, goal, way),
        false => Ok(()),
    }
}

#[cold]
#[inline(never)]
fn look(cx: &mut Ctx, expr: &Expr, goal: &Value, way: Way) -> Result<()> {
    let at = expr.span();
    // Taken out while they are tried, which checks a `match` at the same place.
    let (here, others) =
        (cx.e.decl.closed_arms.wanted.take().into_iter()).partition::<Vec<_>, _>(|w| w.at == at);
    if here.is_empty() {
        cx.e.decl.closed_arms.wanted.replace(others);
        return Ok(());
    }
    let mut left = others;
    for mut wanted in here {
        let proved = with_arm(expr, &wanted.pattern).is_some_and(|with_arm| {
            near::unnoticed(cx, |cx| {
                near::aside(cx, |cx| {
                    let queued = cx.e.attempt.queue.len();
                    let in_tree = match way {
                        Way::InTree => matching::in_tree(cx, &with_arm, goal),
                        Way::Lifted => None,
                    };
                    in_tree.unwrap_or_else(|| matching::check_match(cx, &with_arm, goal))?;
                    // An arm put aside for an unknown isn't checked yet.
                    Ok((!queue::waiting_since(cx, queued)).then_some(()))
                })
            })
            .is_some()
        });
        wanted.looks -= 1;
        if proved {
            (cx.e.decl.closed_arms.found.borrow_mut()).push((at, wanted.case));
        } else if wanted.looks > 0 {
            left.push(wanted);
        }
    }
    let done = left.is_empty();
    cx.e.decl.closed_arms.wanted.replace(left);
    match done {
        true => Err(crate::said_where::done(at)),
        false => Ok(()),
    }
}

/// The `match` `expr` with the arm `| pattern => arithmetic` in place of its
/// own, and an unknown for every other case. `None` if `pattern` can't be read
/// back.
fn with_arm(expr: &Expr, pattern: &str) -> Option<Expr> {
    let Expr::Match {
        scrutinees,
        span,
        kind: kind @ MatchKind::Match,
        ..
    } = expr
    else {
        return None;
    };
    let others = vec!["_"; scrutinees.len()].join(", ");
    let written = format!(
        "match {others} with\n  | {pattern}{}\n  | {others} => _",
        MissingCases::ARITHMETIC
    );
    let read = stitchwort_syntax::parse_expression(FileId::SCRATCH, &written).ok()?;
    let Expr::Match { alts, .. } = &read else {
        return None;
    };
    let fits = |alt: &Alt| alt.patterns.len() == scrutinees.len();
    (alts.len() == 2 && alts.iter().all(fits)).then(|| Expr::Match {
        scrutinees: scrutinees.clone(),
        alts: alts.clone(),
        span: *span,
        kind: *kind,
    })
}

impl Elaborator {
    /// `first`, the error a body has failed with for good, and those beside
    /// it, with `arithmetic` for the missing cases that it proves ([the
    /// module](self)). `attempt` checks the body once more; `start` is where
    /// the kernel was before the first check.
    pub(crate) fn closed_arms<T>(
        &mut self,
        mut first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Diagnostic {
        if undo::stops_arms(&first) || !self.goals.borrow().pending.is_empty() {
            return first;
        }
        let mut wanted: Vec<Wanted> = Vec::new();
        for e in self.attempt.branch_errors.borrow().iter().chain([&first]) {
            let (Some(at), Some(missing)) = (e.primary_span(), listed(e)) else {
                continue;
            };
            let cases = missing.patterns.iter().take(MissingCases::NAMED);
            wanted.extend(cases.enumerate().map(|(case, pattern)| Wanted {
                at,
                case,
                pattern: pattern.clone(),
                looks: LOOKS,
            }));
        }
        wanted.truncate(MissingCases::NAMED);
        if wanted.is_empty() {
            return first;
        }
        let took = (self.kernel.machine.budget.total_work()).saturating_sub(at_start.work);
        let most = (took.clamp(LEAST, MOST), retries::Site::ClosedArms);
        self.decl.closed_arms.wanted.replace(wanted);
        self.decl.closed_arms.looking.set(true);
        self.look_again(&first, at_start, start, most, attempt, |_, _| ());
        self.decl.closed_arms.looking.set(false);
        self.decl.closed_arms.wanted.take();
        let mut found = self.decl.closed_arms.found.take();
        found.sort_unstable_by_key(|&(at, case)| (at.start, case));
        let mut branches = self.attempt.branch_errors.borrow_mut();
        for e in branches.iter_mut().chain([&mut first]) {
            if let (Some(at), Some(_)) = (e.primary_span(), listed(e)) {
                let cases: Vec<usize> = (found.iter())
                    .filter(|(of, _)| *of == at)
                    .map(|&(_, case)| case)
                    .collect();
                say(e, &cases);
            }
        }
        drop(branches);
        first
    }
}

/// The cases that `e` lists, unless they may be impossible for all it knows.
fn listed(e: &Diagnostic) -> Option<&MissingCases> {
    e.missing_data().filter(|_| !e.is_missing_unrefined())
}

/// Says in `e` that `arithmetic` proves `cases` of those it lists.
fn say(e: &mut Diagnostic, cases: &[usize]) {
    let Some(missing) = e
        .detail_mut()
        .missing
        .as_mut()
        .filter(|_| !cases.is_empty())
    else {
        return;
    };
    let all = missing.patterns.len();
    let named: Vec<String> = (cases.iter())
        .map(|&case| format!("`{}`", missing.patterns[case]))
        .collect();
    for &case in cases {
        missing.fills[case].push_str(MissingCases::ARITHMETIC);
    }
    let which = match (all, named.len()) {
        (1, _) => "this case".to_string(),
        (all, proved) if all == proved => "each of these cases".to_string(),
        (_, 1) => format!("the case {}", named[0]),
        _ => format!(
            "the cases {}",
            crate::scope::or_list(&named).replacen(" or ", " and ", 1)
        ),
    };
    e.add_note_at(
        0,
        format!(
            "`arithmetic` proves {which} from what is in scope, but the arm has to be written: \
             one may be left out only where computing alone rules it out"
        ),
    );
}
