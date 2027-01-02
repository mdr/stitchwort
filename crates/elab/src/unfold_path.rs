//! The middle step of the searches of `match`, `cases`, `rewrite` and the
//! transport along a `match`'s equation (docs/proposals/partial-unfold.md):
//! the target as written, with only the calls on the path to an occurrence
//! hidden inside them unfolded.
//!
//! The search as written ([`crate::matching`]'s and [`crate::rewrite`]'s
//! `as_written`) finds nothing where the term is only inside a call kept
//! folded, and the search after it reads the whole target back unfolded, so
//! the arms (or the next goal) have every definition unfolded: a
//! `Parse.Follows` around two parsers becomes the runs of both, already
//! applied to a state. [`opened`] reads the target back folded and walks it,
//! arguments before bodies:
//!
//! 1. A subterm the site's own test accepts ([`Oracle`]) is an occurrence,
//!    and is kept as it is.
//! 2. A call `f a₁ … aₙ` has its arguments walked first. If none of them,
//!    outside the occurrences found in them, mentions a variable the term
//!    looked for mentions, its unfolding can't hold a further occurrence
//!    (definitions are closed), and it is kept. Otherwise it is unfolded one
//!    step ([`unfold_once`]), read back folded and walked; if that finds an
//!    occurrence, the call is on the path and the unfolding replaces it,
//!    and otherwise the call is kept, its unfolding thrown away.
//! 3. Anything else is walked part by part.
//!
//! In step 2, where every term looked for is a call (or a definition), a
//! call is opened only if one of their definitions can be reached from it:
//! from its own definition's body, or from a definition its arguments
//! mention (a function passed in), following the definitions each body
//! mentions. Otherwise its unfolding, at any depth, never calls them, so it
//! can't hold an occurrence. Without this, a call whose arguments mention
//! the variable but which builds something unrelated (`Board.ofGrid grid`,
//! looking for `(Board.ofGrid grid).asConstraintProblem.deduce`) spent the
//! walk's [`MAX_TRIES`] opening its own calls before the one on the path
//! was reached, and the search fell back to reading the whole target back
//! unfolded (SW-6765).
//!
//! So `Follows (() => rowStart … lower second) …`, looking for `lower &&
//! isSome Colon second`, opens `rowStart` (its arguments mention `lower`),
//! finds the scrutinee as its `if`'s condition, and keeps `Follows` folded:
//! its arguments then mention `lower` only inside the occurrence.
//!
//! The result is a term convertible with the target, which the caller hands
//! to the search as written in place of the target read back folded: every
//! check that search makes (agreement with the usual search, no copy left
//! hidden, today's instance, the motive's type) is made on it unchanged, and
//! any failure falls back to the usual search. A call already being opened
//! further out is not opened again inside itself, so a recursive definition
//! is opened once on each path, and at most [`MAX_TRIES`] calls are opened
//! in all.
//!
//! Arguments first can use up all the tries where the target is a program
//! part run: its rest is an argument, with every step still to come written
//! in it, and the step it has come to is in the call around that. So a
//! very large goal, or one the usual search can't look in, is walked nearest
//! first ([`opened_nearest`], SW-8550).

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::value::{eval, unfold_once};
use stitchwort_core::{DefId, Ev, Icit, Term, Value};
use stitchwort_syntax::Diagnostic;

use crate::check::{Ctx, Result, quote_folded};
use crate::known_arms::{Fate, undone_if_failed};
use crate::lift::{replace_with, replace_with_under};
use crate::matching::same_shifted;
use crate::rewrite::{Key, key, mentions_bound};

thread_local! {
    /// Set while a `rewrite` or `match` is elaborated again without the
    /// step ([`without`], [`retried`]).
    static OFF: Cell<bool> = const { Cell::new(false) };
    /// How many results of the step have been kept on this thread.
    static KEPT: Cell<u64> = const { Cell::new(0) };
    /// How many results of the late search have been.
    static KEPT_LATE: Cell<u64> = const { Cell::new(0) };
    /// Set while a `match` is made again without the late search.
    static AGAIN: Cell<bool> = const { Cell::new(false) };
    /// What the `match` being elaborated has done of the late search.
    static LATE: Cell<Late> = const { Cell::new(Late::Off) };
}

/// The late search: a `match`'s further tries at finding its scrutinee,
/// where the searches there were before SW-8550 leave every arm the goal
/// unchanged ([`opened_nearest`], a scrutinee computed for longer). What it
/// finds can leave an arm a goal that fails, or runs out, where the goal
/// unchanged didn't, so the `match` is then made again without it
/// ([`late_retried`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Late {
    /// Not allowed: outside a `match`, or in one being made again.
    Off,
    /// Allowed, and not used yet by this `match`.
    Allowed,
    /// This `match`, or one it is in an arm of, kept a result of it. A
    /// `match` in an arm of this one isn't made again for its own: this one
    /// is, and then they do without it too.
    Used,
}

/// The steps the arms of a `match` may take on what the late search found,
/// before it is made again without: about 30 seconds. A handler's proof with
/// a write to a table of ten columns takes a fifth of that (SW-8550).
const LATE_STEPS: u64 = 1_000_000_000;

/// Whether the late search may run.
pub(crate) fn late_enabled() -> bool {
    enabled() && LATE.get() != Late::Off
}

/// Which of the searches may run, for telling whether two attempts are the
/// same.
pub(crate) fn searches() -> (bool, bool) {
    (enabled(), late_enabled())
}

/// How many results of the late search have been kept on this thread so far.
pub(crate) fn kept_late() -> u64 {
    KEPT_LATE.with(Cell::get)
}

/// Puts [`kept_late`] back to `before`, after a search for a message.
pub(crate) fn put_back_kept_late(before: u64) {
    KEPT_LATE.with(|k| k.set(before));
}

/// Counts `results` of the late search in [`kept_late`] alone: one that
/// couldn't be used.
pub(crate) fn count_late(results: u64) {
    KEPT_LATE.with(|k| k.set(k.get() + results));
}

/// Counts the `results` of the late search that an arm not checked again kept:
/// the `match` around it is made again without them too, as if it were.
pub(crate) fn repeat_late(results: u64) {
    count_late(results);
    if results > 0 && LATE.get() == Late::Allowed {
        LATE.set(Late::Used);
    }
}

/// Counts a result of the late search that the `match` kept.
pub(crate) fn note_late(cx: &Ctx) {
    count_late(1);
    if LATE.get() == Late::Allowed {
        LATE.set(Late::Used);
        cx.g().machine.budget.tighten(LATE_STEPS);
    }
}

/// `once`, a `match`, and if it fails or runs out after it kept a result of
/// the late search, `once` again from where it started without that search:
/// a `match` that checked before there was one still checks. One more try
/// however many `match`es are nested, by the outermost that used it. If
/// both fail the first error stands, about the goal that shows more, unless
/// the first ran out.
pub(crate) fn late_retried<'e, T>(
    cx: &mut Ctx<'e>,
    mut once: impl FnMut(&mut Ctx<'e>) -> Result<T>,
    retrying: impl FnOnce(),
) -> Result<T> {
    if LATE.get() == Late::Used || !enabled() || AGAIN.get() {
        return once(cx);
    }
    let start = start(cx);
    let g = cx.g();
    let (first, used) = {
        let _outer = Restore(&LATE, LATE.replace(Late::Allowed));
        let first = g.machine.budget.tentative(|| once(cx));
        (first, LATE.get() == Late::Used)
    };
    match first {
        Ok(Some(done)) => Ok(done),
        first => late_again(cx, once, retrying, start, used, first),
    }
}

/// Where a `match` or `rewrite` began: `Ctx::written_goal` beside the rest.
pub(crate) type Start = (crate::undo::Snapshot, Option<Term>);

/// Where `cx` is now, for a `match` or `rewrite` that may be tried again: out
/// of line, as it is made on the stack before it is moved to the heap.
#[inline(never)]
pub(crate) fn start(cx: &Ctx) -> Box<Start> {
    Box::new((crate::undo::Snapshot::take(cx), cx.written_goal.clone()))
}

/// [`late_retried`] once `once` hasn't given a result: out of line, as
/// nested `match`es stand on its frame.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn late_again<'e, T>(
    cx: &mut Ctx<'e>,
    mut once: impl FnMut(&mut Ctx<'e>) -> Result<T>,
    retrying: impl FnOnce(),
    start: Box<Start>,
    used: bool,
    first: Result<Option<T>>,
) -> Result<T> {
    let g = cx.g();
    let failed = match first {
        Ok(Some(done)) => return Ok(done),
        Ok(None) => None,
        Err(e) if !used || g.machine.budget.exhausted().is_some() => return Err(e),
        Err(e) => Some(e),
    };
    crate::undo::recovered(cx);
    let (snapshot, written) = *start;
    let said = snapshot.restore_saying(cx);
    cx.written_goal = written;
    retrying();
    let _noted = (failed.as_ref()).map(|e| crate::progress::retrying(cx.e, e));
    let again = {
        let _outer = Restore(&LATE, LATE.replace(Late::Off));
        let _again = Restore(&AGAIN, AGAIN.replace(true));
        once(cx)
    };
    match (again, failed) {
        (Err(second), Some(first))
            if !crate::undo::fatal(&second)
                && !matches!(first.kind, stitchwort_syntax::Kind::Resource(_)) =>
        {
            said.again(cx);
            Err(first)
        }
        (again, Some(first)) => crate::retries::ran_out_after(&first, again),
        (again, None) => again,
    }
}

/// Puts a switch back, also where a panic passes ([`without`]).
struct Restore<T: Copy + 'static>(&'static std::thread::LocalKey<Cell<T>>, T);

impl<T: Copy> Drop for Restore<T> {
    fn drop(&mut self) {
        self.0.set(self.1);
    }
}

/// Whether the step may run: not inside [`without`].
pub(crate) fn enabled() -> bool {
    !OFF.with(Cell::get)
}

/// How many of the step's results have been kept on this thread so far, to
/// tell whether an attempt used it.
pub(crate) fn kept() -> u64 {
    KEPT.with(Cell::get)
}

/// Puts [`kept`] back to `before`, after a search for a message.
pub(crate) fn put_back_kept(before: u64) {
    KEPT.with(|k| k.set(before));
}

/// Counts a result of the step that its caller kept.
pub(crate) fn note_kept() {
    KEPT.with(|k| k.set(k.get() + 1));
}

/// `f` with the step off, as before it existed. The switch is put back even
/// if `f` panics: a test sweep or the command line catches the panic and
/// goes on checking other files on the same thread, which must not find the
/// step still off.
pub(crate) fn without<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            OFF.with(|o| o.set(self.0));
        }
    }
    let _restore = Restore(OFF.with(|o| o.replace(true)));
    f()
}

/// `once`, and if it fails after a result of the step was kept during it,
/// `once` again from where it started with the step off, as before the step
/// existed; that second outcome stands, success or error. `retrying` runs
/// just before the second attempt (it prints the metrics line). Of two
/// errors, though, the one told is the first's where that attempt got past
/// what the second failed at ([`crate::further::WayTried`]): a `rewrite` may
/// find its rule only in the goal partly folded (SW-9354).
///
/// A site's checks see only its own step, but what it leaves is partly
/// folded, and something later in the same `rewrite` or `match` (a later
/// rule, an arm, the term after `then`) can fail on it where it passed on
/// the computed goal (SW-4419, docs/proposals/partial-unfold.md §3). So a
/// `rewrite` or `match` that checked before the step still checks. Running
/// out of resources is passed on, not retried. A retry inside a retry has
/// the step off already, so nesting costs at most one extra attempt per
/// level.
pub(crate) fn retried<T>(
    cx: &mut Ctx,
    mut once: impl FnMut(&mut Ctx) -> Result<T>,
    retrying: impl FnOnce(),
) -> Result<T> {
    if !enabled() {
        return once(cx);
    }
    let start = start(cx);
    let before = kept();
    let first = undone_if_failed(cx, Fate::UndoneIfUnfolded(before), &mut once);
    match first {
        Err(e) if !crate::undo::fatal(&e) && kept() > before => {
            again_without(cx, once, retrying, start, e)
        }
        done => done,
    }
}

/// [`retried`]'s second attempt, after the first failed with `e`: out of
/// line, as nested `match`es stand on its frame.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn again_without<T>(
    cx: &mut Ctx,
    mut once: impl FnMut(&mut Ctx) -> Result<T>,
    retrying: impl FnOnce(),
    start: Box<Start>,
    e: stitchwort_syntax::Diagnostic,
) -> Result<T> {
    let (snapshot, written) = *start;
    let first = crate::further::WayTried::new(&e, snapshot.others(cx));
    snapshot.restore(cx);
    cx.written_goal = written;
    retrying();
    let _noted = crate::progress::retrying(cx.e, &e);
    let fired = crate::retries::fire(crate::retries::Site::UnfoldPath, None, &e);
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let result = without(|| once(cx));
    fired
        .finish(result)
        .map_err(|second| first.told_where_further(cx, second, noted))
}

/// Whether a candidate, under the given number of binders of the target, is
/// an occurrence: the site's own comparison, which leaves the context as it
/// found it. In the context's own lifetime, so that it can keep what it
/// builds from the context between calls (a kernel context).
pub(crate) type Oracle<'o, 'e> = dyn Fn(&mut Ctx<'e>, &Term, usize) -> Result<bool> + 'o;

/// What an [`Oracle`] has answered, each by its candidate. The calls opened
/// on the way hold the same call many times over: each of the parts that
/// `Date.firstOfMonth` computes to holds the `date.civil` it began with, and
/// telling that from a rule's left side computes both (SW-9273). An oracle
/// leaves the context as it found it, so asked again it would say the same.
///
/// To be shared only between walks with one oracle, begun with the same
/// unknowns solved.
#[derive(Default)]
pub(crate) struct Answers(RefCell<Vec<Answer>>);

struct Answer {
    /// The candidate, which mentions none of the `under` binders it is under.
    candidate: Term,
    under: usize,
    found: bool,
    /// The steps it took.
    took: u64,
}

/// The fewest steps an answer takes to be kept: finding it again costs a
/// comparison with those kept.
const WORTH_KEEPING: u64 = 1_000;

/// The most answers kept.
const MOST_KEPT: usize = 64;

impl Answers {
    /// What `oracle` says of `t`, under `under` binders. An answer it gave
    /// before counts the steps it took then again, for the limits set by them
    /// ([`crate::known_arms::steps`]).
    fn ask<'e>(
        &self,
        cx: &mut Ctx<'e>,
        oracle: &Oracle<'_, 'e>,
        t: &Term,
        under: usize,
    ) -> Result<bool> {
        let known = (self.0.borrow().iter())
            .find(|kept| match under.checked_sub(kept.under) {
                Some(more) => same_shifted(&kept.candidate, t, more, 0),
                None => same_shifted(t, &kept.candidate, kept.under - under, 0),
            })
            .map(|kept| (kept.found, kept.took));
        if let Some((found, took)) = known {
            crate::known_arms::count_saved(cx.e, took);
            return Ok(found);
        }
        let before = crate::known_arms::steps(cx.e);
        let found = oracle(cx, t, under)?;
        let took = crate::known_arms::steps(cx.e).saturating_sub(before);
        let mut kept = self.0.borrow_mut();
        if took >= WORTH_KEEPING && kept.len() < MOST_KEPT {
            kept.push(Answer {
                candidate: t.clone(),
                under,
                found,
                took,
            });
        }
        Ok(found)
    }
}

/// The calls one walk may unfold, whether or not they turn out to be on the
/// path: each costs an unfolding, a read-back and a walk of it.
pub(crate) const MAX_TRIES: usize = 64;

/// How many calls [`opened_nearest`] opens one inside another, at most.
const NEAREST: usize = 4;

/// The type of the annotation that marks an occurrence during the walk:
/// never a real unknown, and stripped before the term is returned.
const OCCURRENCE: usize = usize::MAX - 1;

/// `target` (read back folded, in `cx`'s context) with the calls on the path
/// to an occurrence unfolded, as the module describes; `None` if there are
/// none, so that the result would be `target` itself. `keys` are the heads
/// worth asking `oracle` about, and `relevant` the levels of the variables
/// that the terms looked for mention.
pub(crate) fn opened<'e>(
    cx: &mut Ctx<'e>,
    target: &Term,
    keys: &[Key],
    relevant: &[usize],
    oracle: &Oracle<'_, 'e>,
    answers: &Answers,
) -> Result<Option<Term>> {
    Ok(opened_within(
        cx,
        target,
        keys,
        relevant,
        oracle,
        (answers, &[]),
        usize::MAX,
    )?
    .0)
}

/// [`opened`], and whether it stopped at [`MAX_TRIES`] calls, so that there may
/// be more to find.
pub(crate) fn opened_or_stopped<'e>(
    cx: &mut Ctx<'e>,
    target: &Term,
    keys: &[Key],
    relevant: &[usize],
    oracle: &Oracle<'_, 'e>,
) -> Result<(Option<Term>, bool)> {
    let answers = Answers::default();
    opened_within(
        cx,
        target,
        keys,
        relevant,
        oracle,
        (&answers, &[]),
        usize::MAX,
    )
}

/// [`opened`] with calls opened at most one inside another, then two, up to
/// [`NEAREST`], each with tries of its own, before any number: the occurrence
/// in the fewest calls. Without a usual search to agree with, opening more
/// can leave an arm to compare what a large call computes to. With one,
/// `checked`, any number comes first, and the rest if that runs out of tries.
/// Whether it was found by those, which are the late search, is given too.
pub(crate) fn opened_nearest<'e>(
    cx: &mut Ctx<'e>,
    target: &Term,
    keys: &[Key],
    relevant: &[usize],
    oracle: &Oracle<'_, 'e>,
    answers: &Answers,
    checked: bool,
) -> Result<Option<(Term, bool)>> {
    if checked {
        let (found, ran_out) = opened_within(
            cx,
            target,
            keys,
            relevant,
            oracle,
            (answers, &[]),
            usize::MAX,
        )?;
        if found.is_some() || !ran_out {
            return Ok(found.map(|t| (t, false)));
        }
    }
    for deepest in (1..=NEAREST).chain([usize::MAX]) {
        let (found, ran_out) =
            opened_within(cx, target, keys, relevant, oracle, (answers, &[]), deepest)?;
        // Deeper would run out too, before it came to more.
        if found.is_some() || ran_out {
            return Ok(found.map(|t| (t, true)));
        }
    }
    Ok(None)
}

/// [`opened`] for `sought`, a call, with as few calls opened one inside another
/// as will do, up to [`NEAREST`], and the calls that `sought` is given left as
/// they are wherever they are met: an argument that computes part of the way
/// opens into many calls more, each with the argument's own in it, and can take
/// all the tries before the call around it is come to (SW-9414).
#[allow(clippy::too_many_arguments)]
pub(crate) fn opened_by_name<'e>(
    cx: &mut Ctx<'e>,
    target: &Term,
    sought: &Term,
    keys: &[Key],
    relevant: &[usize],
    oracle: &Oracle<'_, 'e>,
    answers: &Answers,
) -> Result<Option<Term>> {
    let given: Vec<Term> = (sought.subterms().skip(1))
        .filter(|(t, under)| *under == 0 && matches!(t, Term::App(..)))
        .filter(|(t, _)| matches!(t.spine().0, Term::Def(_)))
        .map(|(t, _)| t.clone())
        .take(MAX_TRIES)
        .collect();
    for deepest in 1..=NEAREST {
        let kept = (answers, &given[..]);
        let (found, ran_out) = opened_within(cx, target, keys, relevant, oracle, kept, deepest)?;
        if found.is_some() || ran_out {
            return Ok(found);
        }
    }
    Ok(None)
}

/// [`opened`] with calls opened at most `deepest` inside one another and the
/// calls `given` not at all, and whether the tries ran out.
fn opened_within<'e>(
    cx: &mut Ctx<'e>,
    target: &Term,
    keys: &[Key],
    relevant: &[usize],
    oracle: &Oracle<'_, 'e>,
    (answers, given): (&Answers, &[Term]),
    deepest: usize,
) -> Result<(Option<Term>, bool)> {
    let level = cx.level();
    let mut is_relevant = vec![false; level];
    for &l in relevant {
        if l < level {
            is_relevant[l] = true;
        }
    }
    if !is_relevant.iter().any(|&r| r) {
        return Ok((None, false));
    }
    let g = cx.g();
    let heads = keys
        .iter()
        .map(|k| match k {
            Key::Def(id, _) => Some(*id),
            _ => None,
        })
        .collect::<Option<Vec<_>>>();
    let walk = Walk {
        cx: RefCell::new(cx),
        keys,
        heads,
        reaches: RefCell::new(Default::default()),
        relevant: is_relevant,
        oracle,
        answers,
        given,
        level,
        deepest,
        opening: RefCell::new(Vec::new()),
        opened: Cell::new(0),
        tries: Cell::new(0),
        error: RefCell::new(None),
    };
    let walked = walk.walk(target, 0)?;
    let ran_out = walk.tries.get() >= MAX_TRIES;
    if walk.opened.get() == 0 {
        return Ok((None, ran_out));
    }
    let stripped = replace_with(
        &g,
        &walked,
        level,
        &|l| Ok(Term::Var(level - 1 - l)),
        &|t, _| marked(t).cloned(),
    )?;
    debug_assert!(
        !stripped
            .subterms()
            .any(|(t, _)| matches!(t, Term::Meta(OCCURRENCE))),
        "an occurrence's mark survived the walk"
    );
    Ok((Some(stripped), ran_out))
}

struct Walk<'c, 'e, 'k, 'o> {
    cx: RefCell<&'c mut Ctx<'e>>,
    keys: &'k [Key],
    /// The definitions heading the terms looked for, when every one is a
    /// definition's call: only a call that can reach one is opened.
    heads: Option<Vec<DefId>>,
    /// Whether each definition met so far can reach one of [`Walk::heads`].
    reaches: RefCell<Reach>,
    /// By level, below `level`.
    relevant: Vec<bool>,
    oracle: &'o Oracle<'o, 'e>,
    answers: &'o Answers,
    /// Calls kept as they are, with what is in them.
    given: &'o [Term],
    level: usize,
    /// How many calls may be open one inside another.
    deepest: usize,
    /// The definitions whose calls are being opened, outermost first, two
    /// for each call.
    opening: RefCell<Vec<DefId>>,
    /// Calls opened and kept open: on the path.
    opened: Cell<usize>,
    tries: Cell<usize>,
    error: RefCell<Option<Diagnostic>>,
}

impl Walk<'_, '_, '_, '_> {
    /// `term`, under `under` binders of the target, walked: its occurrences
    /// marked ([`OCCURRENCE`]), the calls on the path to one unfolded.
    fn walk(&self, term: &Term, under: usize) -> Result<Term> {
        self.cx
            .borrow()
            .g()
            .machine
            .budget
            .nesting(crate::check::PASS)?;
        let g = self.cx.borrow().g();
        let level = self.level;
        let walked = replace_with_under(
            &g,
            term,
            level,
            under,
            &|l| Ok(Term::Var(level - 1 - l)),
            &|t, under| self.visit(t, under),
        );
        if let Some(e) = self.error.take() {
            return Err(e);
        }
        walked
    }

    fn visit(&self, t: &Term, under: usize) -> Option<Term> {
        if self.error.borrow().is_some() {
            return Some(t.clone());
        }
        let found = (|| -> Result<Option<Term>> {
            if let Some(k) = key(t, under)
                && self.keys.contains(&k)
                && !mentions_bound(t, under)
            {
                let mut cx = self.cx.borrow_mut();
                if self.answers.ask(&mut cx, self.oracle, t, under)? {
                    return Ok(Some(mark(t)));
                }
            }
            if let (Term::Def(id), _) = t.spine()
                && matches!(t.strip_loc(), Term::App(..))
            {
                if (self.given.iter()).any(|given| same_shifted(given, t, under, 0)) {
                    return Ok(Some(t.clone()));
                }
                return self.call(*id, t, under).map(Some);
            }
            Ok(None)
        })();
        match found {
            Ok(found) => found,
            Err(e) => {
                *self.error.borrow_mut() = Some(e);
                Some(t.clone())
            }
        }
    }

    /// The call `t` of `id`, under `under` binders: its arguments walked,
    /// then opened if it is on the path.
    fn call(&self, id: DefId, t: &Term, under: usize) -> Result<Term> {
        let mut args: Vec<(&Term, Icit)> = Vec::new();
        let mut node = t.strip_loc();
        while let Term::App(f, a, i) = node {
            args.push((a, *i));
            node = f.strip_loc();
        }
        args.reverse();
        let mut walked = Vec::with_capacity(args.len());
        for (a, i) in args {
            walked.push((self.walk(a, under)?, i));
        }
        let mentions = walked.iter().any(|(a, _)| self.mentions(a, under));
        let mut call = Term::Def(id);
        for (a, i) in walked {
            call = Term::App(Rc::new(call), Rc::new(a), i);
        }
        if !mentions
            || self.tries.get() >= MAX_TRIES
            || self.opening.borrow().len() / 2 >= self.deepest
            || self.opening.borrow().contains(&id)
            || !self.may_reach(id, &call)
        {
            return Ok(call);
        }
        self.tries.set(self.tries.get() + 1);
        let (opened_id, body) = {
            let cx = self.cx.borrow();
            let g = cx.g();
            let mut env = cx.env.clone();
            env.extend((0..under).map(|k| Value::var_unmarked(self.level + k)));
            let Value::Call(opened_id, spine, _) = eval(&g, &env, &call)? else {
                return Ok(call);
            };
            let step = unfold_once(&g, opened_id, spine)?;
            (opened_id, quote_folded(&g, self.level + under, &step)?)
        };
        // Both the call as written and the one it evaluated to: they differ
        // for a definition that is another's call.
        self.opening.borrow_mut().extend([id, opened_id]);
        let inside = self.walk(&body, under);
        {
            let mut opening = self.opening.borrow_mut();
            let kept = opening.len() - 2;
            opening.truncate(kept);
        }
        let inside = inside?;
        if !inside.subterms().any(|(t, _)| marked(t).is_some()) {
            return Ok(call);
        }
        self.opened.set(self.opened.get() + 1);
        Ok(inside)
    }

    /// Whether the call `call` of `id` may unfold to a call of one of
    /// [`Walk::heads`]: one of them is reachable from `id` or from a
    /// definition the arguments mention. Always, when the terms looked for
    /// aren't all calls.
    fn may_reach(&self, id: DefId, call: &Term) -> bool {
        let Some(heads) = &self.heads else {
            return true;
        };
        let mut starts = vec![id];
        starts.extend(call.subterms().filter_map(|(t, _)| match t {
            Term::Def(d) => Some(*d),
            _ => None,
        }));
        let g = self.cx.borrow().g();
        let mut reach = self.reaches.borrow_mut();
        starts
            .into_iter()
            .any(|start| reach.reaches(&g, start, heads))
    }

    /// Whether `t`, under `under` binders of the target, mentions a relevant
    /// variable outside the occurrences marked in it.
    fn mentions(&self, t: &Term, under: usize) -> bool {
        // A work list: a term read back can nest too deeply to recurse.
        let mut pending = vec![(t, under)];
        while let Some((t, under)) = pending.pop() {
            if marked(t).is_some() {
                continue;
            }
            if let Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) = t
                && *ix >= under
                && *ix - under < self.level
                && self.relevant[self.level - 1 - (ix - under)]
            {
                return true;
            }
            t.for_each_child(|child, binders| pending.push((child, under + binders)));
        }
        false
    }
}

/// Whether each definition met so far can reach one of some definitions,
/// `heads`, the same ones each time it is asked.
#[derive(Default)]
pub(crate) struct Reach(HashMap<DefId, bool>);

impl Reach {
    /// Whether one of `heads` is `start` or mentioned in the body of a
    /// definition reachable from it through the bodies' mentions.
    fn reaches(&mut self, g: &Ev, start: DefId, heads: &[DefId]) -> bool {
        if let Some(&known) = self.0.get(&start) {
            return known;
        }
        let mut seen = HashSet::default();
        let mut pending = vec![start];
        let mut found = false;
        while let Some(d) = pending.pop() {
            if heads.contains(&d) || self.0.get(&d) == Some(&true) {
                found = true;
                break;
            }
            if !seen.insert(d) {
                continue;
            }
            if let Some(body) = g.def(d).computing_body() {
                pending.extend(body.subterms().filter_map(|(t, _)| match t {
                    Term::Def(other) => Some(*other),
                    _ => None,
                }));
            }
        }
        self.0.insert(start, found);
        found
    }

    /// Whether `target` may unfold, at any depth, to a term with a call of
    /// one of `heads` in it: always where it holds an unknown, whose
    /// solution may.
    pub(crate) fn may_hold(&mut self, g: &Ev, target: &Term, heads: &[DefId]) -> bool {
        target.subterms().any(|(t, _)| match t {
            Term::Def(d) => self.reaches(g, *d, heads),
            Term::Meta(_) => true,
            _ => false,
        })
    }
}

fn mark(t: &Term) -> Term {
    Term::Ann(Rc::new(t.clone()), Rc::new(Term::Meta(OCCURRENCE)))
}

/// The occurrence `t` marks, if it is a mark.
fn marked(t: &Term) -> Option<&Term> {
    match t {
        Term::Ann(e, ty) if matches!(**ty, Term::Meta(OCCURRENCE)) => Some(e),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{enabled, without};

    /// A panic inside [`without`] leaves the step on for whatever the thread
    /// checks next (SW-6103).
    #[test]
    fn the_step_is_back_on_after_a_panic_inside_without() {
        let caught = std::panic::catch_unwind(|| without(|| panic!("inside")));
        assert!(caught.is_err());
        assert!(enabled());
    }
}
