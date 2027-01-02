//! `rewrite` looks at the goal as written first (docs/proposals/goal-as-written.md,
//! stage 1).
//!
//! The usual search ([`super::replace_occurrences`]) reads the goal and the
//! rule's left side back unfolded, every call as what it computes to, so a
//! rule about `isSafe` is looked for as `List.all …` and the next goal has no
//! calls left in it. Here the same search runs over both read back folded
//! (calls as calls, [`Ctx::quote_folded`]), starting from the goal value as
//! it was bound, not forced: forcing unfolds an outer call. A candidate is
//! compared with the left side as usual, and also by the arguments of calls
//! of the same definition, which solves the rule's unknowns:
//! `rewrite isSafeCorrect _` finds `isSafe { levels = xs.reverse }`.
//!
//! The result is kept only if
//!
//! 1. nothing on this path failed: the folded motive is type-correct and
//!    computes back to the goal (a folded `x / d` carries its hidden proof
//!    `d ≠ 0`, which a motive abstracting `d` must abstract in the proof's
//!    type too, and which the unfolded goal never had), the premises are
//!    proved, and nothing ran out of resources; and
//! 2. no occurrence of the left side is left hidden ([`hidden_copy`]).
//!
//! Otherwise the caller does exactly what it did before. Lean's rule (rewrite
//! what is visible, leave hidden copies) was not taken: it breaks proofs that
//! rewrite a copy inside a definition (goal-as-written.md, option B).
//!
//! **When the checks run out** (stage 4, D2479). The completeness check, and
//! today's choice of instance for a rule with unknowns, read the goal back
//! unfolded, which can be too large to build (a call with a large literal,
//! `settle x 1000`, unfolds a thousand stuck `if`s) or use up the search
//! budget. Only when the usual search then fails the same way, so the
//! `rewrite` would end in `E-RESOURCE` (or `E-REWRITE-BUDGET`), is the
//! result as written used without the check that ran out
//! ([`unconfirmed`]), with `W-REWRITE-UNCONFIRMED` saying so. A rewrite
//! that checks today is never changed by this path.
//!
//! That is safe because nothing about soundness rests on the check: the
//! motive is type-checked here and the `J` it makes is checked by the kernel
//! like any other. What can go wrong is only that the result is not the one
//! today's search would have given if it could finish: a copy of the left
//! side left hidden inside a call, or a rule's unknowns solved at a
//! different instance. Either leaves a goal that a later step may fail to
//! prove, with that step's own error; neither can make a false goal check.

use stitchwort_core::value::{Head, conv, eval, force, quote_at_most};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::RewriteRule;

use super::{
    Compare, Equation, Key, Place, Reading, Replaced, Search, Shape, discharge, elaborate_rule,
    key, pending_metas, replace_occurrences, replace_occurrences_as,
};
use crate::check::{Ctx, Result};
use crate::hidden_copies::{Sought, tried};
use crate::lift::replace_with;
use crate::matching::same;
use crate::undo::{Snapshot, fatal, recoverable, recovered};
use crate::unfold_path::Answers;

/// What [`first`] came to.
pub(super) enum First {
    Kept(Box<Replaced>),
    /// Found as written, but a check ran out of resources before it could
    /// say whether a copy is hidden: [`unconfirmed`] may use it if the usual
    /// search runs out too.
    RanOut,
    /// The same of the goal with the calls on the path to an occurrence
    /// unfolded: [`on_path`] may use it.
    PathRanOut,
    /// `settled` if every search ran to its end: the left side isn't there
    /// as written, or a copy of it is hidden.
    Not {
        settled: bool,
    },
}

/// The rewrite as written, if it found something and left no hidden copy;
/// failing that, with `on_path`, the same with the calls on the path to an
/// occurrence hidden inside them unfolded ([`crate::unfold_path`]). `goal`
/// is the unforced goal (or type of the target), and `unfolded` the goal
/// forced and read back unfolded, which only a rule with unknowns needs
/// (to find today's instance). `rewrite repeatedly`'s
/// cheap pass, over the goal as written only, passes `on_path` false: there
/// a set's rules are only ever looked for, and opening calls would let them
/// fire where they didn't, and in a different order.
#[allow(clippy::too_many_arguments)]
pub(super) fn first(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    unfolded: Option<(&Value, &Term)>,
    remaining: &mut u64,
    on_path: bool,
) -> Result<First> {
    // Read back folded, a call that steps at once is written as what it
    // steps to, and so the result would be: `grow 2 (Leaf x)` comes back as
    // the tree it builds, where the source wrote the call (SW-5989). So
    // where the goal reads differently with every call as written, that
    // reading is tried first, and kept on the same terms: found, and no
    // copy of the left side left hidden. Something later in the `rewrite`
    // may need the call stepped (a lemma's type that unifies only with what
    // it steps to), so the result counts as the partial unfold's does, and a
    // `rewrite` that then fails is made again without it
    // ([`crate::unfold_path::retried`]).
    let ended = |outcome: &Outcome| matches!(outcome, Outcome::Nothing | Outcome::Incomplete);
    let mut settled = true;
    let steps = crate::unfold_path::enabled() && steps_at_once(cx, goal)?;
    if steps {
        let (found, outcome) = attempt(
            cx,
            rule,
            place,
            equation,
            goal,
            unfolded,
            remaining,
            Mode::Complete,
            Reading::AsWritten,
            Compare::Converting,
            None,
        )?;
        if let Some(replaced) = found {
            crate::unfold_path::note_kept();
            report(&outcome, Mode::Complete, Reading::AsWritten, rule);
            return Ok(First::Kept(Box::new(replaced)));
        }
        settled = ended(&outcome);
    }
    let (found, outcome) = attempt(
        cx,
        rule,
        place,
        equation,
        goal,
        unfolded,
        remaining,
        Mode::Complete,
        Reading::Folded,
        Compare::Converting,
        None,
    )?;
    if let Some(replaced) = found {
        if steps {
            super::note_opened(cx, rule);
        }
        report(&outcome, Mode::Complete, Reading::Folded, rule);
        return Ok(First::Kept(Box::new(replaced)));
    }
    // Not shown, or shown with a copy hidden: perhaps on a path through
    // calls, which the middle step unfolds ([`crate::unfold_path`]).
    let mut path_ran_out = false;
    if on_path
        && crate::unfold_path::enabled()
        && matches!(outcome, Outcome::Nothing | Outcome::Incomplete)
    {
        let (found, on_path) = attempt(
            cx,
            rule,
            place,
            equation,
            goal,
            unfolded,
            remaining,
            Mode::Complete,
            Reading::Folded,
            Compare::Converting,
            Some(&Answers::default()),
        )?;
        settled &= ended(&on_path);
        path_ran_out = matches!(on_path, Outcome::RanOut);
        if let Some(replaced) = found {
            crate::unfold_path::note_kept();
            super::note_opened(cx, rule);
            report(&Outcome::Partial, Mode::Complete, Reading::Folded, rule);
            return Ok(First::Kept(Box::new(replaced)));
        }
    }
    report(&outcome, Mode::Complete, Reading::Folded, rule);
    Ok(match outcome {
        Outcome::RanOut => First::RanOut,
        _ if path_ran_out => First::PathRanOut,
        _ => First::Not {
            settled: settled && ended(&outcome),
        },
    })
}

/// The rewrite as written even if copies stay hidden, for when the usual
/// search found nothing at all: over the goal read back folded, and then,
/// if that finds nothing either, with every call kept as the goal is
/// printed (SW-3529). A call that computes at once, because an argument is
/// known (`printer.write indent " " 1`, whose `if` on `" "` decides), is
/// read back folded as what it steps to, so only the second reading finds
/// a rule about the call.
pub(super) fn rescue(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    remaining: &mut u64,
) -> Result<Option<Replaced>> {
    let readings = [Reading::Folded, Reading::AsWritten];
    shown(cx, rule, place, equation, goal, readings, remaining)
}

/// The rewrite where the first of `readings` that shows the left side shows
/// it, whatever copies stay hidden in calls: [`rescue`], and a rule made to
/// leave the calls it isn't about as they are
/// ([`super::shown_only_retried`]).
pub(super) fn shown(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    readings: [Reading; 2],
    remaining: &mut u64,
) -> Result<Option<Replaced>> {
    for reading in readings {
        let (found, _) = attempt(
            cx,
            rule,
            place,
            equation,
            goal,
            None,
            remaining,
            Mode::Rescue,
            reading,
            Compare::Converting,
            None,
        )?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

/// The rewrite where the fewest names of `goal` opened show the left side,
/// whatever copies stay hidden in calls ([`super::behind_names`]); with
/// `opened`, where the rule's own side has been opened, also where the goal
/// shows it as it is.
pub(super) fn by_name(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    opened: bool,
    remaining: &mut u64,
) -> Result<Option<Replaced>> {
    if opened {
        let readings = [Reading::Folded, Reading::AsWritten];
        let found = shown(cx, rule, place, equation, goal, readings, remaining)?;
        if found.is_some() {
            return Ok(found);
        }
    }
    let answers = Answers::default();
    let (found, _) = attempt(
        cx,
        rule,
        place,
        equation,
        goal,
        None,
        remaining,
        Mode::Rescue,
        Reading::Folded,
        Compare::Converting,
        Some(&answers),
    )?;
    Ok(found)
}

/// The rewrite as written, for when the usual search ran out of resources
/// (`E-RESOURCE` reading the goal back unfolded, or the search budget) and
/// would fail: the completeness check is made if it can be, and the result
/// is used unless it finds a hidden copy. `Some(true)` with it if the check
/// ran out, or the rule has unknowns whose instance today's search would
/// have chosen (it can't be asked): then the caller warns
/// ([`unconfirmed_warning`]). Why that is sound: the module's doc.
pub(super) fn unconfirmed(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    remaining: &mut u64,
) -> Result<Option<(Replaced, bool)>> {
    // As written: the unknowns are the call's arguments, and the left side
    // unfolded may be what is too large.
    let open = equation.open(&cx.quote_folded(&equation.lhs)?);
    // As written first, as in [`first`]: here also because reading a side
    // back folded computes the calls that step at once, which for one too
    // large to write out (`depthAt k (grow 30 (Leaf x))`) spends the whole
    // budget before falling back to the call (SW-5989). Retried without, as
    // there.
    let readings: &[Reading] = match crate::unfold_path::enabled() {
        true => &[Reading::AsWritten, Reading::Folded],
        false => &[Reading::Folded],
    };
    // Each reading with every comparison bounded first: telling a near miss
    // (`at 2 mirror * at 2 k` for `at 3 mirror * at 1 k`, where `at` reads
    // a transform) from the left side can take computing both, which spent
    // the whole budget before the occurrence shown was kept (SW-5996). A
    // candidate that ran past its bound and so stays unreplaced is a copy
    // like any other: the completeness check finds it if it can (and the
    // unbounded search follows), and the warning covers it if it can't.
    for &reading in readings {
        for compare in [Compare::Bounded, Compare::Converting] {
            let (kept, outcome) = attempt(
                cx,
                rule,
                place,
                equation,
                goal,
                None,
                remaining,
                Mode::Unconfirmed,
                reading,
                compare,
                None,
            )?;
            if let Some(replaced) = kept {
                if reading == Reading::AsWritten {
                    crate::unfold_path::note_kept();
                }
                let ran_out = matches!(outcome, Outcome::Unconfirmed);
                return Ok(Some((replaced, ran_out || open)));
            }
        }
    }
    Ok(None)
}

/// [`unconfirmed`] with the calls on the path to an occurrence unfolded, for
/// a goal too large to read back unfolded that doesn't show the left side:
/// `Sql.Closed.around` in a handler that hashes a token it doesn't know is
/// inside `Sql.transaction` (SW-8468). `true` with the result if the caller
/// should warn ([`unconfirmed_warning`]): a copy may still be hidden, or a
/// rule with unknowns might have found another place ([`none_left`]).
///
/// Not counted as one of the step's results, as in [`on_path`].
pub(super) fn too_large_on_path(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    remaining: &mut u64,
) -> Result<Option<(Replaced, bool)>> {
    if !crate::unfold_path::enabled() {
        return Ok(None);
    }
    let answers = Answers::default();
    for compare in [Compare::Bounded, Compare::Converting] {
        let (kept, _) = attempt(
            cx,
            rule,
            place,
            equation,
            goal,
            None,
            remaining,
            Mode::TooLarge,
            Reading::Folded,
            compare,
            Some(&answers),
        )?;
        if let Some(replaced) = kept {
            let motive = replaced.step.as_ref().map(|step| step.motive.clone());
            let none_left = match motive {
                Some(motive) => none_left(cx, equation, &motive)?,
                None => false,
            };
            return Ok(Some((replaced, !none_left)));
        }
    }
    Ok(None)
}

/// Whether nothing in `motive`, however far its calls are unfolded, has the
/// left side's head ([`crate::hidden_copies`]): then no copy of it is left,
/// and for a rule with unknowns every place there was is one replaced, so
/// the usual search couldn't have solved them otherwise. `false` where that
/// can't be told.
fn none_left(cx: &mut Ctx, equation: &Equation, motive: &Term) -> Result<bool> {
    let mut budget = super::search_budget(cx);
    let found = tried(cx, &mut budget, |cx| {
        let level = cx.level();
        let Some(sought) = Sought::of(cx, std::slice::from_ref(&equation.lhs), level)? else {
            return Ok(true);
        };
        let lhs = sought.read(cx, level, &equation.lhs)?;
        let Some(head) = key(&lhs, 0) else {
            return Ok(true);
        };
        let motive = sought.read(cx, level, &cx.eval(motive)?)?;
        Ok((motive.subterms())
            .any(|(t, under)| matches!(t, Term::Meta(_)) || key(t, under).as_ref() == Some(&head)))
    })?;
    Ok(found == Some(false))
}

/// The rewrite of the goal with the calls on the path to an occurrence
/// unfolded, for when both that search ([`First::PathRanOut`]) and the usual
/// one ran out of the budget, so that the `rewrite` would fail. What runs out
/// is comparing the left side with a place in the unfolded goal `unfolded`:
/// for a rule about any `body`, the whole body written out, and a handler
/// that saves a row holds its table there several times (SW-8297).
///
/// `true` with the result if the caller should warn
/// ([`unconfirmed_warning`]): the check for hidden copies ran out, or the
/// rule has unknowns and today's search might have solved them at another
/// place. It could not if the unfolded goal has no other place with the left
/// side's head ([`only_place`]), which takes no comparing by computing.
///
/// The result isn't counted as one of the step's ([`crate::unfold_path::note_kept`]):
/// without the step this `rewrite` runs out, so if the proof after it fails,
/// that failure is the one to report.
pub(super) fn on_path(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    unfolded: &Term,
    remaining: &mut u64,
) -> Result<Option<(Replaced, bool)>> {
    let open = equation.open(&cx.quote_folded(&equation.lhs)?);
    let head = key(&cx.quote_unfolded(&equation.lhs)?, 0);
    // Bounded first, as in [`unconfirmed`]: telling the place from another
    // whose function is as large would spend the budget the usual search
    // ran out of.
    let answers = Answers::default();
    for compare in [Compare::Bounded, Compare::Converting] {
        let (kept, outcome) = attempt(
            cx,
            rule,
            place,
            equation,
            goal,
            None,
            remaining,
            Mode::Unconfirmed,
            Reading::Folded,
            compare,
            Some(&answers),
        )?;
        if let Some(replaced) = kept {
            let warn = matches!(outcome, Outcome::Unconfirmed)
                || (open && !only_place(cx, &equation.lhs, head, unfolded)?);
            return Ok(Some((replaced, warn)));
        }
    }
    Ok(None)
}

/// Whether every place of `unfolded`, the goal read back unfolded, that the
/// usual search would compare with the left side `lhs`, its unknowns solved,
/// is that left side as it stands: then that search can't have solved them
/// otherwise. `open_head` is the left side's head before they were solved,
/// which is what that search looks for: a `match` on an unknown, solved with
/// a constructor, computes to its arm, and the places still stuck on the
/// `match` have another head than the arm's.
fn only_place(cx: &Ctx, lhs: &Value, open_head: Option<Key>, unfolded: &Term) -> Result<bool> {
    let g = cx.g();
    let level = cx.level();
    let lhs = cx.quote_unfolded(lhs)?;
    let Some(head) = key(&lhs, 0) else {
        return Ok(false);
    };
    if has_meta(&lhs) || open_head.as_ref() != Some(&head) {
        return Ok(false);
    }
    for (t, under) in unfolded.subterms() {
        if key(t, under).as_ref() != Some(&head) || super::mentions_bound(t, under) {
            continue;
        }
        let candidate = replace_with(
            &g,
            t,
            level + under,
            &|l| Ok(Term::Var(level - 1 - l)),
            &|_, _| None,
        )?;
        if !crate::matching::same_shifted_but_proofs(&g, &candidate, &lhs, 0, 0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `goal` reads back differently folded than with every call as
/// written: whether it holds a call that steps at once. A read-back that
/// runs out counts as no: [`first`]'s folded attempt then decides.
fn steps_at_once(cx: &mut Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    let written = stitchwort_core::value::quote_as_written(&g, cx.level(), goal);
    let snapshot = Snapshot::take(cx);
    let folded = match cx.within_words(|| cx.quote_folded(goal)) {
        // A call was computed, to a huge number: the readings differ.
        Ok(None) => {
            return match written {
                Ok(written) if !deeper_than(&written, DEEPEST_WRITTEN) => Ok(true),
                _ => Ok(false),
            };
        }
        Ok(Some(folded)) => Ok(folded),
        Err(e) => Err(e),
    };
    match (written, folded) {
        // Too deep to compare on the stack: as [`search_with`] does, such a
        // goal is left to the usual search.
        (Ok(written), Ok(folded)) => Ok(!deeper_than(&folded, DEEPEST_WRITTEN)
            && !deeper_than(&written, DEEPEST_WRITTEN)
            && !same(&written, &folded)),
        (_, Err(e)) if fatal(&e) && !recoverable(cx, &e) => Err(e),
        (_, Err(e)) => {
            if fatal(&e) {
                recovered(cx);
            }
            snapshot.restore(cx);
            Ok(false)
        }
        (Err(_), Ok(_)) => Ok(false),
    }
}

/// The code of `W-REWRITE-UNCONFIRMED`.
pub(crate) const UNCONFIRMED: &str = "W-REWRITE-UNCONFIRMED";

/// `W-REWRITE-UNCONFIRMED`, for a rule used by [`unconfirmed`].
pub(super) fn unconfirmed_warning(
    rule: &RewriteRule,
    place: Place,
    cause: &Diagnostic,
) -> Diagnostic {
    let the = place.the();
    let why = match cause.code {
        "E-REWRITE-BUDGET" => {
            format!("the usual search, over what {the} computes to, ran out of its budget")
        }
        _ => format!(
            "{the} is too large once its calls are computed, so the usual search, over what it \
             computes to, couldn't run"
        ),
    };
    let warning = Diagnostic::warning(
        UNCONFIRMED,
        "`rewrite` rewrote where the rule's left side is shown, without checking for copies of \
         it hidden inside calls",
    )
    .with_label(rule.span, "rewritten where it is shown")
    .with_note(why)
    .with_note(
        "a copy left inside a call (or an unknown of the rule solved differently) shows up as \
         an error in a later step; the proof itself is checked in full",
    );
    match cause.code {
        "E-REWRITE-BUDGET" => warning,
        _ => warning.with_note(
            "to let the full search run, make the large argument a variable: state a lemma for \
             any `n`",
        ),
    }
}

/// Whether `e` is a check running out: of resources ([`recoverable`]) or of
/// the `rewrite`'s search budget.
fn ran_out(cx: &Ctx, e: &Diagnostic) -> bool {
    e.kind == stitchwort_syntax::Kind::RewriteBudget || recoverable(cx, e)
}

/// How much [`search`] checks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// The completeness check, and today's instance for an open rule.
    Complete,
    /// Neither ([`rescue`]).
    Rescue,
    /// The completeness check if it can finish ([`unconfirmed`]).
    Unconfirmed,
    /// Neither: the goal is known to be too large for the completeness check
    /// ([`too_large_on_path`]).
    TooLarge,
}

/// What an attempt came to, counted under `STITCHWORT_REWRITE_METRICS`.
enum Outcome {
    Kept,
    /// Found, but a copy of the left side is hidden in a call.
    Incomplete,
    /// Found, but a check ran out of resources.
    RanOut,
    /// Kept by [`unconfirmed`] though a check ran out.
    Unconfirmed,
    /// Kept, found with the calls on the path to it unfolded
    /// ([`crate::unfold_path`]).
    Partial,
    /// Found nothing as written.
    Nothing,
    /// Something on the folded path failed.
    Failed,
    /// The motive has an unknown in it, so it could not be checked.
    Unchecked,
}

#[allow(clippy::too_many_arguments)]
fn attempt(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    unfolded: Option<(&Value, &Term)>,
    remaining: &mut u64,
    mode: Mode,
    reading: Reading,
    compare: Compare,
    on_path: Option<&Answers>,
) -> Result<(Option<Replaced>, Outcome)> {
    let snapshot = Snapshot::take(cx);
    // A failed attempt costs the usual search nothing. Its errors are
    // thrown away below (a resource error has no notes), so they skip them.
    let mut spare = *remaining;
    let tried = crate::check::only_tested(cx, |cx| {
        search(
            cx, rule, place, equation, goal, unfolded, mode, reading, compare, on_path, &mut spare,
        )
    });
    let (outcome, kept) = match tried {
        Ok((outcome @ (Outcome::Kept | Outcome::Unconfirmed), replaced)) => {
            *remaining = spare;
            (outcome, replaced)
        }
        Ok((outcome, _)) => {
            snapshot.restore(cx);
            (outcome, None)
        }
        Err(e) if mode == Mode::Complete && ran_out(cx, &e) => {
            snapshot.restore(cx);
            recovered(cx);
            (Outcome::RanOut, None)
        }
        // A rescue that runs out reading the goal back found nothing: the
        // error stays the `E-REWRITE-NOTHING` it was before the rescue.
        Err(e) if matches!(mode, Mode::Rescue | Mode::TooLarge) && recoverable(cx, &e) => {
            snapshot.restore(cx);
            recovered(cx);
            (Outcome::Failed, None)
        }
        Err(e) if fatal(&e) => return Err(e),
        Err(_) => {
            snapshot.restore(cx);
            (Outcome::Failed, None)
        }
    };
    // [`first`] counts its attempts together.
    if mode != Mode::Complete {
        report(&outcome, mode, reading, rule);
    }
    Ok((kept, outcome))
}

/// Prints `outcome` for `rule` when `STITCHWORT_REWRITE_METRICS` is set.
fn report(outcome: &Outcome, mode: Mode, reading: Reading, rule: &RewriteRule) {
    if !crate::metrics::wanted("STITCHWORT_REWRITE_METRICS") {
        return;
    }
    let name = match (outcome, mode) {
        (Outcome::Kept, Mode::Rescue) if reading == Reading::AsWritten => "rescued-as-written",
        (Outcome::Kept, Mode::Rescue) => "rescued",
        (Outcome::Kept, _) => "folded",
        (Outcome::Partial, _) => "partial",
        (Outcome::Unconfirmed, _) => "unconfirmed",
        (Outcome::RanOut, _) => "ran-out",
        (Outcome::Incomplete, _) => "incomplete",
        (Outcome::Nothing, _) => "nothing",
        (Outcome::Failed, _) => "failed",
        (Outcome::Unchecked, _) => "unchecked",
    };
    crate::metrics::emit(
        "STITCHWORT_REWRITE_METRICS",
        &format!("rewrite-as-written: {name}"),
        rule.proof.span().start,
    );
}

/// When [`search`] finds today's instance ([`todays_instance`]).
enum Todays<'a> {
    /// Found already, before anything was solved.
    Before(Option<Term>),
    /// Found after the search as written has found something, with the
    /// rule elaborated afresh, so that a try finding nothing as written
    /// (most of `rewrite repeatedly`'s) skips the search of the unfolded
    /// goal. Undecided where either instance keeps an unknown, since a
    /// fresh copy's unknown is never the same as the original's: then
    /// [`search`] starts again the first way.
    After(&'a Value, &'a Term),
}

#[allow(clippy::too_many_arguments)]
fn search(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    unfolded: Option<(&Value, &Term)>,
    mode: Mode,
    reading: Reading,
    compare: Compare,
    on_path: Option<&Answers>,
    remaining: &mut u64,
) -> Result<(Outcome, Option<Replaced>)> {
    // Today's choice of instance, for a rule with unknowns, found before
    // anything is solved ([`todays_instance`]): unless the unfolded goal
    // has an unknown the search as written could solve, after it.
    let unfolded = match unfolded {
        Some(found)
            if mode == Mode::Complete && equation.open(&cx.quote_unfolded(&equation.lhs)?) =>
        {
            Some(found)
        }
        _ => None,
    };
    if let Some((value, term)) = unfolded
        && !has_meta(term)
    {
        let snapshot = Snapshot::take(cx);
        let budget = *remaining;
        let decided = search_with(
            cx,
            rule,
            place,
            equation,
            goal,
            Todays::After(value, term),
            mode,
            reading,
            compare,
            on_path,
            remaining,
        )?;
        if let Some(decided) = decided {
            return Ok(decided);
        }
        snapshot.restore(cx);
        *remaining = budget;
    }
    let todays = match unfolded {
        Some((value, term)) => todays_instance(cx, rule, place, equation, value, term, remaining)?,
        None => None,
    };
    let decided = search_with(
        cx,
        rule,
        place,
        equation,
        goal,
        Todays::Before(todays),
        mode,
        reading,
        compare,
        on_path,
        remaining,
    )?;
    Ok(decided.expect("decided with today's instance found first"))
}

/// The goal `written` with the calls on the path to an occurrence of the
/// left side hidden inside them unfolded ([`crate::unfold_path`]); `None`
/// if there are none. An occurrence is a candidate the search would take:
/// the same as the left side read back as `reading` says, or one that
/// unifies with it (perhaps by the arguments of calls of the same
/// definition), whatever that solves undone.
///
/// In the modes for where the usual search has run out already, the tries
/// aren't all spent on what is deepest inside the calls' arguments: a handler
/// that reads the clock and then runs its transaction shows the transaction
/// once the clock's handler is opened round it, and before that its rest is
/// opened again in each call it is passed through (SW-8811). [`Mode::Rescue`]
/// opens as few names as will do ([`crate::unfold_path::opened_by_name`]).
fn opened(
    cx: &mut Ctx,
    equation: &Equation,
    written: &Term,
    reading: Reading,
    answers: &Answers,
    mode: Mode,
) -> Result<Option<Term>> {
    let lhs = reading.quote(cx, &equation.lhs)?;
    let Some(lhs_key) = key(&lhs, 0) else {
        return Ok(None);
    };
    let level = cx.level();
    let relevant = crate::matching::free_levels(&lhs, level);
    let oracle = |cx: &mut Ctx, t: &Term, under: usize| -> Result<bool> {
        let g = cx.g();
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
        if same(&candidate, &lhs) {
            return Ok(true);
        }
        let snapshot = Snapshot::take(cx);
        let found = cx.eval(&candidate).and_then(|value| {
            Ok(crate::undo::unify(cx, &value, &equation.lhs)?
                || crate::undo::unify_solving_arguments(cx, &value, &equation.lhs)?)
        });
        snapshot.restore(cx);
        match found {
            Ok(found) => Ok(found),
            Err(e) if fatal(&e) => Err(e),
            Err(_) => Ok(false),
        }
    };
    let keys = &[lhs_key];
    use crate::unfold_path;
    match mode {
        Mode::Complete => unfold_path::opened(cx, written, keys, &relevant, &oracle, answers),
        Mode::Rescue => {
            unfold_path::opened_by_name(cx, written, &lhs, keys, &relevant, &oracle, answers)
        }
        Mode::Unconfirmed | Mode::TooLarge => {
            let found =
                unfold_path::opened_nearest(cx, written, keys, &relevant, &oracle, answers, true)?;
            Ok(found.map(|(opened, _)| opened))
        }
    }
}

fn has_meta(term: &Term) -> bool {
    term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// The most levels of nesting a goal read back here may have: well below
/// the depth at which a search over it ran out of stack (between 20,000
/// and 50,000 levels, SW-1691), and a fixed number, like the read-back's
/// size limit, so that whether the search runs doesn't depend on how much
/// stack is left.
const DEEPEST_WRITTEN: usize = 10_000;

/// Whether `term` nests more than `limit` levels, walked without recursion.
fn deeper_than(term: &Term, limit: usize) -> bool {
    let mut pending = vec![(term, 0)];
    while let Some((t, depth)) = pending.pop() {
        if depth > limit {
            return true;
        }
        t.for_each_child(|child, _| pending.push((child, depth + 1)));
    }
    false
}

/// [`search`], with today's instance found as `todays` says; `None` if
/// that can't decide.
#[allow(clippy::too_many_arguments)]
fn search_with(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    todays: Todays,
    mode: Mode,
    reading: Reading,
    compare: Compare,
    on_path: Option<&Answers>,
    remaining: &mut u64,
) -> Result<Option<(Outcome, Option<Replaced>)>> {
    let mut written = reading.quote(cx, goal)?;
    // A goal whose calls step at once can read back folded far deeper than
    // unfolded: `(grow 200000).length = a` folds to a list 200,000 cells
    // deep, unfolded to `200000 = a`. The passes below recurse on the
    // stack, and running out of it there ends the declaration, so such a
    // goal is left to the usual search (SW-1691).
    if deeper_than(&written, DEEPEST_WRITTEN) {
        return Ok(Some((Outcome::Nothing, None)));
    }
    // The `auto` proofs a call carries are not in the unfolded goal, where
    // `rewrite_once` proves the pending ones first; here they show, and a
    // motive holding one cannot be checked.
    let pending = pending_metas(&written);
    if !pending.is_empty() && cx.e.prove_now(&|m| pending.contains(&m))? {
        written = reading.quote(cx, goal)?;
    }
    if let Some(answers) = on_path {
        match opened(cx, equation, &written, reading, answers, mode)? {
            Some(opened) => written = opened,
            None => return Ok(Some((Outcome::Nothing, None))),
        }
    }
    let replace = |cx: &mut Ctx, remaining: &mut u64| {
        replace_occurrences_as(
            cx,
            rule,
            place,
            equation,
            goal,
            match mode {
                Mode::TooLarge => Shape::Opened(&written),
                _ => Shape::Whole(&written),
            },
            0,
            false,
            reading,
            compare,
            remaining,
        )
    };
    let replaced = match mode {
        // Only where the usual search ran out, so that today this fails at
        // once: the motive's check and round trip compare a goal too large
        // to read back, which can be as slow, and the comparisons' budget
        // doesn't cover them. The completeness check after this is bounded
        // by the size of what it reads back. Not for a place on a path
        // ([`on_path`]), where the usual search could read the goal back.
        Mode::TooLarge | Mode::Unconfirmed if mode == Mode::TooLarge || on_path.is_none() => {
            let g = cx.g();
            // A goal with its calls opened holds the program that was
            // inside them, so its motive takes more to check.
            let mut cap = match mode {
                Mode::TooLarge => super::search_budget(cx),
                _ => super::UNCONFIRMED_BUDGET,
            };
            match g
                .machine
                .budget
                .limited(&mut cap, || replace(cx, remaining))?
            {
                Some(replaced) => replaced,
                None => return Ok(Some((Outcome::Failed, None))),
            }
        }
        _ => replace(cx, remaining)?,
    };
    let Some(step) = &replaced.step else {
        return Ok(Some((Outcome::Nothing, None)));
    };
    // `check_motive` cannot check a motive with an unknown in it (it is
    // checked at the end of the declaration part, `KeptMotive`, after this
    // choice is made), and a folded motive can be ill-typed where the
    // unfolded one is not: the hidden proof of a division is `d ≠ 0`, not
    // `x' ≠ 0`. Unless it checks whatever the unknowns are.
    if step
        .motive
        .subterms()
        .any(|(t, _)| matches!(t, Term::Meta(_)))
    {
        let from = match place {
            Place::Goal => &equation.rhs,
            Place::Target(_) | Place::Inside => &equation.lhs,
        };
        if !super::motive_checks_for_any_unknowns(cx, &step.motive, &equation.carrier, from)? {
            return Ok(Some((Outcome::Unchecked, None)));
        }
    }
    let todays = match todays {
        Todays::Before(todays) => todays,
        Todays::After(value, term) => {
            let lhs = cx.quote_unfolded(&equation.lhs)?;
            if has_meta(&lhs) {
                return Ok(None);
            }
            let snapshot = Snapshot::take(cx);
            let found = elaborate_rule(cx, rule, place)
                .and_then(|fresh| todays_instance(cx, rule, place, &fresh, value, term, remaining));
            snapshot.restore(cx);
            match found? {
                Some(todays) if has_meta(&todays) => return Ok(None),
                todays => todays,
            }
        }
    };
    if let Some(todays) = &todays
        && !same(todays, &cx.quote_unfolded(&equation.lhs)?)
    {
        return Ok(Some((Outcome::Incomplete, None)));
    }
    let mut outcome = Outcome::Kept;
    match mode {
        Mode::Complete => {
            if hidden_copy(cx, rule, place, equation, &step.motive, remaining)? {
                return Ok(Some((Outcome::Incomplete, None)));
            }
        }
        Mode::Rescue => {}
        Mode::TooLarge => outcome = Outcome::Unconfirmed,
        Mode::Unconfirmed => {
            // The check is cut short by its own budget, so the rest stays
            // for the premises.
            let mut check = *remaining;
            match hidden_copy(cx, rule, place, equation, &step.motive, &mut check) {
                Ok(true) => return Ok(Some((Outcome::Incomplete, None))),
                Ok(false) => *remaining = check,
                Err(e) if ran_out(cx, &e) => outcome = Outcome::Unconfirmed,
                Err(e) => return Err(e),
            }
        }
    }
    discharge(cx, rule, equation, 0, remaining)?;
    Ok(Some((outcome, Some(replaced))))
}

/// The completeness check: whether the left side still occurs in `motive`
/// (`x' _ => body`, the occurrences found as written replaced by `x'`) once
/// it is read back unfolded. One that does was inside a call the goal shows
/// as a call: replacing only the visible ones would leave the new goal with
/// a copy of the old left side, where today's search replaces all of them.
///
/// The occurrences are looked for as the usual search does, over the
/// unfolded term and the unfolded left side, so what counts as a copy is
/// exactly what that search would have replaced. Occurrences that mention
/// `x'` or a variable bound inside the goal are not candidates, here as
/// there. Whatever the check solves is undone.
fn hidden_copy(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    motive: &Term,
    remaining: &mut u64,
) -> Result<bool> {
    let snapshot = Snapshot::take(cx);
    let found = hidden_copy_in(cx, rule, place, equation, motive, remaining);
    snapshot.restore(cx);
    found
}

fn hidden_copy_in(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    motive: &Term,
    remaining: &mut u64,
) -> Result<bool> {
    let g = cx.g();
    // The left side first: where it is too large to read back, the check
    // can't be made, and the goal's unfolding, often as large, isn't built.
    let lhs_term = match cx.within_words(|| cx.quote_unfolded(&equation.lhs))? {
        Some(lhs_term) => lhs_term,
        None if no_candidate_for_huge(cx, &equation.lhs, motive)? => return Ok(false),
        None => cx.quote_unfolded(&equation.lhs)?,
    };
    // A left side that is a native's call kept as written (`0 * xs.size +
    // start`, over the glued call `xs.size`, docs/proposals/lazy-natives.md)
    // and computes to the right side (`start`) changes nothing in a copy the
    // usual search would replace, so what it leaves differs from that
    // search's result only in how it is written: a visible `start`
    // elsewhere in the goal is no hidden copy. The native used to run at
    // once, so the left side *was* `start`, and the search as written
    // replaced every `start` (SW-6136). The right side is read back no
    // larger than the left side, which costs about as much.
    if let Value::Call(id, ..) = &equation.lhs
        && g.env.builtins().native(*id).is_some()
    {
        let cap = (lhs_term.subterms().count() as u64).max(1000);
        if let Some(rhs_term) = quote_at_most(&g, cx.level(), &equation.rhs, cap)?
            && same(&lhs_term, &rhs_term)
        {
            return Ok(false);
        }
    }
    // A variable can't be hidden inside a call: a definition is closed, so
    // its unfolding mentions a variable of the goal's only through the
    // arguments the call shows, where the search replaced it. So a motive
    // that doesn't mention the variable has no copy unfolded either, and
    // isn't read back unfolded: in a goal about a large program (the
    // equation of two runs' values, in a two-run walk) that read-back is
    // most of what the `rewrite` costs (SW-4469).
    if let Term::Var(ix) = lhs_term
        && key(&lhs_term, 0).is_some()
        && let Term::Lam(_, _, inner, _) = motive
        && let Term::Lam(_, _, body, _) = &**inner
        && !body.mentions(ix + 2)
    {
        return Ok(false);
    }
    let motive_value = cx.eval(motive)?;
    let unmentioned = match motive {
        Term::Lam(_, _, inner, _) => match &**inner {
            Term::Lam(_, _, body, _) => unmentioned(cx, &lhs_term, body),
            _ => Vec::new(),
        },
        _ => Vec::new(),
    };
    // A motive no larger unfolded than the left side is read back, as that
    // costs about what [`left_needs_any`] would.
    let small = match unmentioned.is_empty() {
        true => None,
        false => {
            let cap = (lhs_term.subterms().count() as u64).max(1000);
            quote_at_most(&g, cx.level(), &motive_value, cap)?
        }
    };
    let unfolded = match small {
        Some(unfolded) => unfolded,
        None if !unmentioned.is_empty()
            && left_needs_any(cx, equation, &lhs_term, &unmentioned)? =>
        {
            return Ok(false);
        }
        None => cx.quote_unfolded(&motive_value)?,
    };
    let Some(key) = key(&lhs_term, 0) else {
        // Nothing to compare by: don't trust the as-written result.
        return Ok(true);
    };
    let level = cx.level();
    let search = Search::new(
        cx,
        rule,
        place,
        equation,
        lhs_term,
        key,
        0,
        false,
        Reading::Unfolded,
        Compare::Converting,
        *remaining,
    )?;
    let moved = |l| Ok(Term::Var(level + 2 - 1 - l));
    let outcome = replace_with(&g, &unfolded, level, &moved, &|t, under| {
        search.visit(t, under)
    });
    *remaining = search.remaining.get();
    if let Some(e) = search.error.take() {
        return Err(e);
    }
    let matched = search.stats.take().matched;
    drop(search);
    outcome?;
    Ok(matched > 0)
}

/// Whether the unfolded `motive` plainly has no copy of the left side `lhs`,
/// whose own unfolding is too much big-number work to read back: neither
/// mentions an unknown, and nothing in the motive has the left side's head,
/// which the search compares before anything else ([`key`]). `false` where
/// that can't be told cheaply.
fn no_candidate_for_huge(cx: &Ctx, lhs: &Value, motive: &Term) -> Result<bool> {
    let g = cx.g();
    let motive = cx.eval(motive)?;
    if !cx.written_without_unknowns(lhs)? || !cx.written_without_unknowns(&motive)? {
        return Ok(false);
    }
    let Some(lhs) = cx.within_words(|| Ok(force(&g, lhs.clone())?))? else {
        return Ok(false);
    };
    let Some(head) = super::forced_key(&lhs) else {
        return Ok(false);
    };
    let unfolded = cx.within_words(|| cx.quote_unfolded(&motive))?;
    Ok(unfolded.is_some_and(|t| {
        !(t.subterms()).any(|(t, binders)| key(t, binders).as_ref() == Some(&head))
    }))
}

/// The variables of the context that the left side `lhs_term` (read back
/// unfolded) mentions and `body`, the motive's body under its `x'` and `_`,
/// doesn't, for [`left_needs_any`]; none where the left side has an unknown
/// or a `match` not lifted yet, since the search then compares by more than
/// conversion.
fn unmentioned(cx: &Ctx, lhs_term: &Term, body: &Term) -> Vec<usize> {
    if has_meta(lhs_term) || crate::lift::mentions_draft(cx, lhs_term) {
        return Vec::new();
    }
    let mut free: Vec<usize> = lhs_term
        .subterms()
        .filter_map(|(t, binders)| match t {
            Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) if *ix >= binders => {
                Some(ix - binders)
            }
            _ => None,
        })
        .collect();
    free.sort_unstable();
    free.dedup();
    free.retain(|ix| *ix < cx.level() && !body.mentions(ix + 2));
    free
}

/// Whether the left side `lhs_term` depends on one of `unmentioned`, the
/// variables the motive doesn't mention ([`unmentioned`]): then the motive
/// has no copy hidden, and isn't read back unfolded (in
/// `Float.Theory.roundGrid`, `rewrite n0` by `q * Nat.pow 2 e = 0` leaves a
/// motive about `roundRatio (Int.signed s x')`, 806k nodes unfolded,
/// SW-4606).
///
/// A copy is a part of the unfolded motive convertible with the left side,
/// and computing mentions no variable the term didn't, so a copy doesn't
/// mention `v` either. Mentioning `v` isn't enough for depending on it: a
/// proof, an inert argument, a field of a type with record eta, or an
/// argument a stuck call's case tree never reads can hold `v` and still be
/// equal to one without it. So the test is conversion itself: the left side
/// against itself with `v` renamed to a fresh variable. If those differ, a
/// copy `c` can't exist: renaming `v` leaves `c` as it is, so `c` would be
/// equal to both, and conversion is an equivalence (docs/core.md, G6) that
/// renaming a variable preserves. The two sides have one type, as
/// conversion needs, only if the left side's type doesn't mention `v`, so
/// such a `v` isn't tried.
fn left_needs_any(
    cx: &Ctx,
    equation: &Equation,
    lhs_term: &Term,
    unmentioned: &[usize],
) -> Result<bool> {
    let g = cx.g();
    let level = cx.level();
    let carrier = cx.quote_unfolded(&equation.carrier)?;
    let lhs = cx.eval(lhs_term)?;
    // A few tries: each costs a comparison of the left side with itself.
    for &ix in unmentioned.iter().take(4) {
        let slot = level - 1 - ix;
        let plain = matches!(&cx.env[slot],
            Value::Neutral(Head::Var(l, _, _), spine) if *l == slot && spine.is_empty());
        if !plain || carrier.mentions(ix) {
            continue;
        }
        let mut env = cx.env.clone();
        env[slot] = Value::var_unmarked(level);
        let renamed = eval(&g, &env, lhs_term)?;
        if !conv(&g, level + 1, &lhs, &renamed)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The left side as today's search, over the unfolded goal, solves a rule's
/// unknowns: by the first occurrence in pre-order. `None` if it finds no
/// occurrence. Whatever it solves is undone.
///
/// The as-written search can pick a different instance (`comm _ _` finds
/// `add a b` where it is shown, but the unfolded goal has `add c (add a b)`
/// first), and the completeness check, which looks for further copies of
/// the instance already chosen, can't see that. A rewrite with a different
/// instance is not what the rule did before, so it is treated as incomplete.
///
/// The first occurrence has solved the unknowns before the result is checked,
/// and only they are asked for here. So where the budget ran out on what comes
/// after, comparing the unfolded goal with itself put back together (the run of
/// a parser on `xs ++ []`), they are the answer, and the search as written,
/// whose own result is checked, goes on with the budget it had (SW-9342).
fn todays_instance(
    cx: &mut Ctx,
    rule: &RewriteRule,
    place: Place,
    equation: &Equation,
    goal: &Value,
    term: &Term,
    remaining: &mut u64,
) -> Result<Option<Term>> {
    let budget = *remaining;
    let snapshot = Snapshot::take(cx);
    let found = replace_occurrences(
        cx,
        rule,
        place,
        equation,
        goal,
        Shape::Whole(term),
        0,
        false,
        remaining,
    )
    .and_then(|replaced| {
        if replaced.step.is_some() {
            cx.quote_unfolded(&equation.lhs).map(Some)
        } else {
            Ok(None)
        }
    });
    let found = match found {
        Err(e) if e.kind == stitchwort_syntax::Kind::RewriteBudget => {
            match cx.quote_unfolded(&equation.lhs) {
                Ok(lhs) if !has_meta(&lhs) => {
                    *remaining = budget;
                    Ok(Some(lhs))
                }
                _ => Err(e),
            }
        }
        found => found,
    };
    snapshot.restore(cx);
    found
}
