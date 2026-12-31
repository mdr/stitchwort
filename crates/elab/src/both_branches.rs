//! The mistakes that a failed branch, condition or line hid: the other branch
//! of an `if` (SW-8899), and the lines below.
//!
//! A `match` goes on to its other arms when one fails, so all their mistakes
//! are told at once. An `if` stops at its first wrong branch: most failures
//! of a branch are of one way of checking the code around it that another
//! gets past, and a look at the other branch would take steps in programs
//! that are right, and could leave notes that change which ways are tried.
//!
//! So a failed `if` only notes which branch it didn't come to
//! ([`BothBranches::left`]). Where the declaration has failed for good, and an
//! error it is about to report is in the branch before one of those, or isn't
//! reported as it awaited a run that the search ended before, the body
//! is checked once more, and each `if` goes on to its other branch as a
//! `match` does ([`Elaborator::both_branches`]). Of that check only the errors
//! in the branches not come to before are kept, as the errors of other arms
//! that an undone try found ([`Detail::beside`]): what is reported of the
//! first check stays as it is. The arms below a guarded arm of a `match`, the
//! `else` of its guard, are such a branch too.
//!
//! **An argument with a wrong first arm** (SW-8929). In `f (match n with …)`
//! with an arm that performs, the `match` is run before the call and nothing
//! is expected of it, so its type is the one its first arm gives. If that arm
//! is the wrong one, the right ones are blamed. The terms of programs that
//! check follow from this, so it stays. A failed argument is noted
//! ([`note_untyped`]), and in the last check it is checked against the
//! parameter's type, where that is known. The mistakes in it are then those of
//! the last check, if that found any there. Where it ended before it ran what
//! an arm waits for, the first check's stay.
//!
//! **A branch that is right isn't told.** It is checked in all the ways the
//! first was, by the same rules as the other arms of a `match`, and
//! - what the wrong one did is undone before the other is checked. Where a
//!   type around the `if` isn't worked out, the wrong one might have said what
//!   it is, so the other's error isn't told if it is that something isn't known;
//! - where a proof in it lacks the fact of a plain `Bool` test, the way that
//!   gives the branches that fact decides (`check::check_if_in`).
//!
//! **A wrong test** (SW-8920) hides both branches, as neither is come to. The
//! last look checks them all the same, on a test nothing is known of
//! ([`behind_test`]). A branch may be right only for what the test says, so not
//! told are:
//! - the errors of a proof search there. It has a false fact to use besides, so
//!   it finds what it would by the right test's;
//! - anything of a branch that mentions the test's proof, `h` in `if h: P`;
//! - an error that a run of a computation might mend;
//! - in a proof, whose goal the test may change, all but certain errors.
//!
//! An `if` line's branch, and the lines below, are such branches: what the line
//! is read as is worked out on that test.
//!
//! **A wrong line** (SW-8932) hides the lines below it: a `let` whose value or
//! type fails, a line run for its effects, the branch of an `if` line. The
//! last look checks those below all the same ([`behind_line`]). A `let`'s name
//! has the type written for it, or the one that the function its value calls
//! gives ([`crate::bound_names::type_of_failed`]), and an unknown for its
//! value. Where neither says what the type is, a use of the name is an error
//! that isn't told ([`known_name`]), so what is around it is checked as beside
//! any other mistake. Not told are:
//! - all but certain errors, where something below said what the value is:
//!   another line may then be wrong only for what that one said;
//! - that something isn't known, where the name is used below;
//! - what is left out behind a wrong test, for the same reasons;
//! - that something may perform an ability, but where the block is known to be
//!   run with the abilities it has. It may have been taken for a plain value
//!   only as the line failed.
//!
//! **A wrong value that is taken apart** (SW-8949, SW-8950), by a `let` with a
//! pattern or a `match`, hides the lines below and the arms
//! ([`behind_match`]). Where a type is written for the value, `(value: T)`,
//! the whole `match` is checked on an unknown of that type. Else each arm is
//! checked by itself, and its names have no type, but for those of a tuple
//! written out, `let (a, b) := (x, y)`, whose part is right. What the function
//! that a wrong value calls gives isn't taken for its type: a guard or an arm
//! may be right for what was meant. Not told is
//! what isn't told below a wrong line, and all but certain errors where the
//! right value might have said more of a type that an arm is checked with
//! ([`refined_by`]). In a proof that is so of all, so the look is taken only
//! where the code behind has a name that nothing binds. A guard is checked only in the first way, as are the
//! patterns.
//!
//! **What it costs** a declaration that fails so: at most the steps it took to
//! fail, or [`LEAST`] if that is more, and never over [`MOST`]. Nothing
//! elsewhere.
//!
//! **Where.** The bodies of definitions and theorems, as
//! [`crate::said_where`]. Not one with a `?`: its goals are those of the first
//! check.
//!
//! [`Detail::beside`]: stitchwort_syntax::Detail::beside

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{DataId, Sort, Term, Value};
use stitchwort_syntax::ast::{Alt, Expr, MatchKind, Name as AstName, Pattern, Scrutinee};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::Elaborator;
use crate::cases_followed::BodyBefore;
use crate::check::{Ctx, IfBranch, Result};
use crate::module::Ref;
use crate::undo::{self, Snapshot};
use crate::{effects, lift, retries};

/// The steps the last check may take however few the first did: about a
/// quarter of a second.
const LEAST: u64 = 5_000_000;

/// The most steps it may take however many the first did: some ten seconds. The
/// error that is known waits for it, and what it would find is told once that
/// one is mended.
const MOST: u64 = 100_000_000;

/// An `if` whose first branch failed, or whose test did.
#[derive(PartialEq)]
struct Left {
    /// Where what failed is written.
    failed: Vec<Span>,
    /// Where the branches are that weren't checked.
    unchecked: Vec<Span>,
    /// Whether a run of a computation might mend what failed: if the search
    /// ends before anything is run, that isn't told.
    awaits_run: bool,
}

/// `state::Decl::both_branches`.
#[derive(Default)]
pub(crate) struct BothBranches {
    left: RefCell<Vec<Left>>,
    /// The arguments that failed with the type one of their arms gave, where
    /// the parameter's was not asked ([`note_untyped`]).
    untyped: RefCell<Vec<Span>>,
    /// How many times an arm or a branch failed that was checked against the
    /// type another gave.
    by_another: Cell<usize>,
    /// Where the last check left something for a run that it didn't come to
    /// ([`Self::not_run`]).
    not_run: RefCell<Vec<Span>>,
    /// Whether this is the last check, for the other branches.
    looking: Cell<bool>,
}

impl BothBranches {
    pub(crate) fn is_empty(&self) -> bool {
        self.left.borrow().is_empty()
            && self.untyped.borrow().is_empty()
            && self.by_another.get() == 0
            && self.not_run.borrow().is_empty()
            && !self.looking.get()
    }

    pub(crate) fn forget(&self) {
        self.left.borrow_mut().clear();
        self.untyped.borrow_mut().clear();
        self.by_another.set(0);
        self.not_run.borrow_mut().clear();
    }

    /// How many arms and branches failed against the type another gave
    /// ([`note_by_another`]), for [`note_untyped`].
    pub(crate) fn times_by_another(&self) -> usize {
        self.by_another.get()
    }

    /// Notes where the last check left something for a run that it ended
    /// before.
    pub(crate) fn not_run<'d>(&self, errors: impl Iterator<Item = &'d Diagnostic>) {
        if self.looking() {
            let spans = errors.filter_map(Diagnostic::primary_span);
            self.not_run.borrow_mut().extend(spans);
        }
    }

    pub(crate) fn looking(&self) -> bool {
        self.looking.get()
    }
}

/// Runs `look`, a look at code only for its mistakes, in which an `if` goes on
/// to its other branch as in the last check. What it notes for that check is
/// dropped.
pub(crate) fn each_told<'e, T>(cx: &mut Ctx<'e>, look: impl FnOnce(&mut Ctx<'e>) -> T) -> T {
    let both = &cx.e.decl.both_branches;
    let was_looking = both.looking.replace(true);
    let not_run = both.not_run.borrow().len();
    let looked = look(cx);
    let both = &cx.e.decl.both_branches;
    both.looking.set(was_looking);
    both.not_run.borrow_mut().truncate(not_run);
    looked
}

/// The two branches of an `if` whose type is `goal`, each checked by `branch`,
/// which is told whether it is the first.
pub(crate) fn check(
    cx: &mut Ctx,
    goal: &Value,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    branch: &mut dyn FnMut(&mut Ctx, bool, &mut dyn IfBranch) -> Result<Term>,
) -> Result<(Term, Term)> {
    let before = before(cx, goal);
    match branch(cx, true, then) {
        Ok(then) => match (branch(cx, false, otherwise), before) {
            (Err(mut e), Some((_, true))) => {
                e.mark_type_from_arm();
                Err(e)
            }
            (Err(e), None) => {
                note_by_another(cx, goal);
                Err(e)
            }
            (otherwise, _) => Ok((then, otherwise?)),
        },
        Err(e) => {
            let mut other = |cx: &mut Ctx| branch(cx, false, otherwise);
            if undo::stops_arms(&e) {
                return Err(after_stop(cx, e, goal, &mut other));
            }
            if !cx.e.decl.both_branches.looking() {
                note(cx, &e, then.spans(), otherwise.spans());
                return Err(e);
            }
            Err(with_other(cx, e, before, &mut other))
        }
    }
}

/// What there was before an `if`, and whether a type around it isn't worked
/// out: its own, or a variable's.
pub(crate) type Before = (Box<Snapshot>, bool);

/// [`Before`] an `if` whose type is `goal`, in the last look.
pub(crate) fn before(cx: &Ctx, goal: &Value) -> Option<Before> {
    (cx.e.decl.both_branches.looking()).then(|| before_first(cx, goal))
}

#[cold]
#[inline(never)]
fn before_first(cx: &Ctx, goal: &Value) -> Before {
    let open = open_around(cx, goal);
    (Box::new(Snapshot::take(cx)), open)
}

#[cold]
#[inline(never)]
fn note(cx: &Ctx, e: &Diagnostic, failed: Vec<Span>, unchecked: Vec<Span>) {
    if undo::stops_arms(e) {
        return;
    }
    let new = Left {
        failed,
        unchecked,
        awaits_run: e.told_if_run(),
    };
    let mut left = cx.e.decl.both_branches.left.borrow_mut();
    if !left.contains(&new) {
        left.push(new);
    }
}

/// Notes that an arm or a branch failed against `goal`, if that, or what it
/// is a computation of, was an unknown when the `match` or the `if` began:
/// `goal` is as it was then.
#[cold]
#[inline(never)]
pub(crate) fn note_by_another(cx: &Ctx, goal: &Value) {
    let unknown = |ty: &Value| matches!(ty, Value::Neutral(Head::Meta(_), _));
    if unknown(goal) || effects::comp_parts_aside(cx, goal).is_some_and(|(_, ty)| unknown(&ty)) {
        let times = &cx.e.decl.both_branches.by_another;
        times.set(times.get() + 1);
    }
}

/// Notes that `argument` was inferred and failed with `e`, though what it is
/// given to may say its type: if an arm in it failed against the type another
/// gave since there were `before` ([`BothBranches::times_by_another`]).
#[cold]
#[inline(never)]
pub(crate) fn note_untyped(cx: &Ctx, argument: &Expr, before: usize, e: &Diagnostic) {
    let both = &cx.e.decl.both_branches;
    if both.looking() || undo::stops_arms(e) || both.times_by_another() == before {
        return;
    }
    let mut untyped = both.untyped.borrow_mut();
    if !untyped.contains(&argument.span()) {
        untyped.push(argument.span());
    }
}

/// `e`, the error of an `if`'s first branch, with that of the `other` noted
/// beside it, if that fails too; or the other's, if it is the certain one.
#[cold]
#[inline(never)]
fn with_other(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<Before>,
    other: &mut dyn FnMut(&mut Ctx) -> Result<Term>,
) -> Diagnostic {
    let ran_out = |cx: &Ctx| cx.g().machine.budget.exhausted().is_some();
    if undo::stops_arms(&e) || ran_out(cx) {
        return e;
    }
    // What the first left in scope, too, isn't the other's.
    let (e, open) = match before {
        Some((before, open)) => (before.restore_with(cx, e), open),
        None => (e, false),
    };
    // The `if` has failed, so what a right other branch leaves goes too.
    let after_first = Snapshot::take(cx);
    let second = match other(cx) {
        Ok(_) => {
            after_first.restore(cx);
            return e;
        }
        Err(second) => after_first.restore_with(cx, second),
    };
    if undo::stops_arms(&second) || ran_out(cx) {
        return retries::stopped_beside(cx, second, vec![e]);
    }
    if open && not_known(&second) {
        return e;
    }
    let (first, others) = undo::first_failed(vec![e, second]).expect("two errors");
    cx.e.attempt.branch_errors.borrow_mut().extend(others);
    first
}

/// `stop`, the error that ended the check at the first branch of an `if` whose
/// type is `goal`, with the mistake of the `other` beside it, looked for as in
/// the arms of a `match` ([`crate::arms_after_stop`]). Not told are one that
/// something isn't known, where the first branch might have said it, and one
/// that a plain `Bool` test's fact might mend, which only another way of
/// checking the `if` gives.
#[cold]
#[inline(never)]
fn after_stop(
    cx: &mut Ctx,
    stop: Diagnostic,
    goal: &Value,
    other: &mut dyn FnMut(&mut Ctx) -> Result<Term>,
) -> Diagnostic {
    let open = open_around(cx, goal);
    crate::arms_after_stop::looked_at(cx, stop, 0..1, &mut |cx, _| match other(cx) {
        Err(e) if (open && not_known(&e)) || crate::check::wants_test_fact(&e) => Ok(()),
        checked => checked.map(|_| ()),
    })
}

/// Whether a type around an `if` whose type is `goal` isn't worked out: its
/// own, or a variable's.
fn open_around(cx: &Ctx, goal: &Value) -> bool {
    let known = |ty: &Value| {
        crate::check::unknowns_in(cx, ty)
            .is_some_and(|unknowns| unknowns.iter().all(|(_, solution)| solution.is_some()))
    };
    !(known(goal) && cx.types.iter().all(known))
}

/// Whether `e` is that something isn't known, or shows that.
fn not_known(e: &Diagnostic) -> bool {
    e.kind == Kind::CannotInfer || e.shows_unknown() || e.has_parameters_unknown()
}

/// What stands in for a test that failed, in the last look, and the false fact
/// beside it. Not names of the reader's: no error that is told may show them.
const TESTED: &str = "%tested";
const NEVER: &str = "%never";
/// The type of a name whose `let` failed, where nothing says what it is.
const NO_TYPE: &str = "%unknown";

/// `e`, the error of an `if` whose type is `goal`. If that is at its test,
/// which is written at `test`, the branches, at `branches`, weren't checked: so
/// the last look has `check` do that, given a test to put there, and `e` is
/// given back with their errors beside it ([the module](self)).
#[cold]
#[inline(never)]
pub(crate) fn behind_test(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<Before>,
    test: Span,
    branches: Vec<Span>,
    goal: &Value,
    check: &mut dyn FnMut(&mut Ctx, &Expr) -> Result<Term>,
) -> Diagnostic {
    if !e.primary_span().is_some_and(|at| lift::within(test, at)) {
        return e;
    }
    if before.is_none() {
        note(cx, &e, vec![test], branches);
        return e;
    }
    with_other(cx, e, before, &mut |cx| {
        let proof = crate::check::proof_expected(cx, goal).unwrap_or(true);
        let told = |e: &Diagnostic| match proof || e.cases_failure().is_some() {
            true => e.is_certain(),
            // Where the test's own error ends the search, nothing in the
            // branches has been run.
            false => !e.told_if_run() && !crate::check::wants_test_fact(e),
        };
        let noted = cx.e.attempt.branch_errors.borrow().len();
        let mark = cx.mark();
        let checked = on_any_test(cx, test, check);
        cx.reset(mark);
        only(cx, noted, checked, told)
    })
}

/// `checked`, what a check of code behind a mistake gave, with only the errors
/// that are to be `told`: its own, and those noted since there were `noted`.
/// If none is, it counts as checked.
fn only(
    cx: &Ctx,
    noted: usize,
    checked: Result<Term>,
    told: impl Fn(&Diagnostic) -> bool,
) -> Result<Term> {
    let e = match checked {
        Err(e) if !undo::stops_arms(&e) => e,
        checked => return checked,
    };
    let mut errors = cx.e.attempt.branch_errors.borrow_mut();
    let mut found = vec![e];
    found.extend(errors.split_off(noted));
    let beside: Vec<Diagnostic> = found.iter_mut().flat_map(|e| e.take_beside()).collect();
    found.extend(beside);
    found.retain(|e| !e.is_untold() && told(e));
    match undo::first_failed(found) {
        Some((first, others)) => {
            errors.extend(others);
            Err(first)
        }
        None => Ok(Term::Var(0)),
    }
}

/// `check` given a `Bool` nothing is known of, where a false fact is in scope.
fn on_any_test(
    cx: &mut Ctx,
    test: Span,
    check: &mut dyn FnMut(&mut Ctx, &Expr) -> Result<Term>,
) -> Result<Term> {
    let (bool_data, no) = crate::check::builtin_ctor(cx, Builtin::False)?;
    cx.bind(TESTED, Value::Data(bool_data, Vec::new().into()));
    bind_false_fact(cx, (bool_data, no))?;
    check(
        cx,
        &Expr::Var(AstName {
            text: TESTED.to_string(),
            span: test,
        }),
    )
}

/// Puts a false fact in scope, `no = True`, by which every proof search
/// succeeds. One is enough.
fn bind_false_fact(cx: &mut Ctx, (bool_data, no): (DataId, usize)) -> Result<()> {
    if cx.lookup(NEVER).is_some() {
        return Ok(());
    }
    let never = crate::logic::true_prop(cx, Term::Ctor(bool_data, no, Vec::new()))?;
    let never = cx.eval(&never)?;
    // Not `_`, which `cases` doesn't see behind the branch's own.
    cx.bind(NEVER, never);
    Ok(())
}

/// A line of a block, with the lines below it.
pub(crate) struct Line<'a> {
    /// Whether the block is code that performs the abilities it is known to.
    /// Elsewhere it may have been taken for a plain value only as the line
    /// failed, and then what performs in the lines below is no mistake.
    performs: bool,
    /// What may fail: a `let`'s type and value, or what a line runs.
    parts: [Option<&'a Expr>; 2],
    /// The name a `let` binds.
    name: Option<&'a AstName>,
    below: &'a Expr,
}

impl<'a> Line<'a> {
    pub(crate) fn of_let(
        name: &'a AstName,
        ann: Option<&'a Expr>,
        value: &'a Expr,
        below: &'a Expr,
        performs: bool,
    ) -> Self {
        Line {
            performs,
            parts: [ann, Some(value)],
            name: Some(name),
            below,
        }
    }

    /// A line that binds nothing.
    pub(crate) fn of_effect(first: &'a Expr, below: &'a Expr, performs: bool) -> Self {
        Line {
            performs,
            parts: [None, Some(first)],
            name: None,
            below,
        }
    }
}

/// [`Before`] a line of a block whose type is `goal`, in the last look.
#[inline]
pub(crate) fn before_line(cx: &Ctx, goal: Option<&Value>) -> Option<Before> {
    (cx.e.decl.both_branches.looking()).then(|| match goal {
        Some(goal) => before_first(cx, goal),
        None => (Box::new(Snapshot::take(cx)), true),
    })
}

/// `e`, the error of `line` in a block whose type is `goal`. If the line
/// itself is what failed, those below it weren't checked: so the last look has
/// `check` do that, and `e` is given back with their errors beside it
/// ([the module](self)).
#[cold]
#[inline(never)]
pub(crate) fn behind_line(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<Before>,
    line: &Line,
    goal: Option<&Value>,
    check: &mut dyn FnMut(&mut Ctx) -> Result<Term>,
) -> Diagnostic {
    let failed: Vec<Span> = line.parts.iter().flatten().map(|e| e.span()).collect();
    if !e.primary_span().is_some_and(|at| within(&failed, at)) {
        return e;
    }
    // One the compiler made, of a pipe: no error may show it.
    if line.name.is_some_and(|name| name.text.starts_with('%')) {
        return e;
    }
    if before.is_none() {
        note(cx, &e, failed, vec![line.below.span()]);
        return e;
    }
    with_other(cx, e, before, &mut |cx| {
        let proof = goal.is_some_and(|goal| crate::check::proof_expected(cx, goal).unwrap_or(true));
        let uses = (line.name).map_or_else(Vec::new, |x| uses(line.below, &x.text));
        let noted = cx.e.attempt.branch_errors.borrow().len();
        let mark = cx.mark();
        let no = crate::check::builtin_ctor(cx, Builtin::False)?;
        bind_false_fact(cx, no)?;
        let (unknown, typed) = match line.name {
            Some(name) => bind_failed(cx, name, line.parts[0], line.parts[1])?,
            None => (None, true),
        };
        let watched = cx.metas().watch(unknown.into_iter());
        let checked = check(cx);
        let hangs = cx.metas().unwatch_solved(watched);
        cx.reset(mark);
        let behind = Behind {
            only_certain: proof || hangs,
            uses,
            typed,
            performs: line.performs,
        };
        only(cx, noted, checked, |e| behind.told(e))
    })
}

/// What code behind a mistake is checked with, which decides what of its
/// errors is told.
struct Behind {
    /// Whether another error may be there only for what the wrong code should
    /// have been.
    only_certain: bool,
    /// Where the names are used that the wrong code gives a value.
    uses: Vec<Span>,
    /// Whether the types of all those are known.
    typed: bool,
    /// [`Line::performs`].
    performs: bool,
}

impl Behind {
    fn told(&self, e: &Diagnostic) -> bool {
        if self.only_certain || e.cases_failure().is_some() {
            return e.is_certain();
        }
        !e.told_if_run()
            && !crate::check::wants_test_fact(e)
            && (self.uses.is_empty() || !not_known(e))
            && (self.typed || !e.primary_span().is_some_and(|at| of_a_use(&self.uses, at)))
            && (self.performs || e.kind != Kind::Ability)
    }
}

/// What stands in for the value of a `match` that failed, where its type is
/// known. Not a name of the reader's, as [`TESTED`].
const MATCHED: &str = "%matched";

/// `check`, the check of `expr`, a `match` or a `let` with a pattern, whose
/// type is `goal`; with the errors of the code behind what it takes apart, if
/// that is what fails ([the module](self)). `again` checks another expression
/// in its place, and `performs` is [`Line::performs`].
#[inline]
pub(crate) fn match_told<T>(
    cx: &mut Ctx,
    (expr, goal, performs): (&Expr, Option<&Value>, bool),
    check: impl FnOnce(&mut Ctx) -> Result<T>,
    again: &mut dyn FnMut(&mut Ctx, &Expr) -> Result<Term>,
) -> Result<T> {
    let before = before_line(cx, goal);
    check(cx).map_err(|e| behind_match(cx, e, before, (expr, goal, performs), again))
}

#[cold]
#[inline(never)]
fn behind_match(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<Before>,
    (expr, goal, performs): (&Expr, Option<&Value>, bool),
    again: &mut dyn FnMut(&mut Ctx, &Expr) -> Result<Term>,
) -> Diagnostic {
    let Expr::Match {
        scrutinees,
        alts,
        span,
        kind,
    } = expr
    else {
        return e;
    };
    // The others take a variable of the compiler's apart.
    if !matches!(kind, MatchKind::Match | MatchKind::Let | MatchKind::LetElse) {
        return e;
    }
    let made_up = |s: &Scrutinee| matches!(&s.expr, Expr::Var(name) if name.text.starts_with('%'));
    let failed: Vec<Span> = scrutinees.iter().map(|s| s.expr.span()).collect();
    if scrutinees.iter().any(made_up) || !e.primary_span().is_some_and(|at| within(&failed, at)) {
        return e;
    }
    if before.is_none() {
        // Only a certain error is told in a proof, and to look for one costs
        // what the proof took to fail.
        let proof = |goal| crate::check::proof_expected(cx, goal).unwrap_or(true);
        if goal.is_some_and(proof) && !alts.iter().any(|alt| uses_unknown_name(cx, alt)) {
            return e;
        }
        let arms = alts.iter().filter_map(|alt| match kind {
            MatchKind::Match => Some(alt.span),
            // The value is inside a `let`'s.
            _ => alt.body.as_ref().map(Expr::span),
        });
        note(cx, &e, failed, arms.collect());
        return e;
    }
    let wrong = e.primary_span();
    with_other(cx, e, before, &mut |cx| {
        let proof = goal.is_some_and(|goal| crate::check::proof_expected(cx, goal).unwrap_or(true));
        let mut behind = Behind {
            only_certain: proof || refined_by(cx, goal, alts)?,
            uses: Vec::new(),
            typed: true,
            performs,
        };
        if let [scrutinee] = &scrutinees[..]
            && let Some(ty) = written_type(&scrutinee.expr)
            && let Some(known) = type_of_failed(cx, Some(ty), None)?
        {
            let name = AstName {
                text: MATCHED.to_string(),
                span: scrutinee.expr.span(),
            };
            let on_any = Expr::Match {
                scrutinees: vec![Scrutinee {
                    name: scrutinee.name.clone(),
                    expr: Expr::Var(name),
                }],
                alts: alts.clone(),
                span: *span,
                kind: *kind,
            };
            behind.uses.push(scrutinee.expr.span());
            let names = vec![(MATCHED.to_string(), Some(known))];
            return checked_behind(cx, names, behind, &mut |cx| again(cx, &on_any));
        }
        let mut found = Vec::new();
        for alt in alts {
            let Some(body) = &alt.body else {
                continue;
            };
            let mut names = Vec::new();
            for (scrutinee, pattern) in scrutinees.iter().zip(&alt.patterns) {
                names_in(cx, pattern, &scrutinee.expr, wrong, &mut names)?;
                names.extend((scrutinee.name.iter()).map(|h| (h.text.clone(), None)));
            }
            let behind = Behind {
                uses: (names.iter()).flat_map(|(x, _)| uses(body, x)).collect(),
                typed: names.iter().all(|(_, known)| known.is_some()),
                ..behind
            };
            // What one arm says of a type around the `match` may be wrong for
            // the next.
            let before = Snapshot::take(cx);
            match checked_behind(cx, names, behind, &mut |cx| again(cx, body)) {
                Ok(_) => before.restore(cx),
                Err(e) if undo::stops_arms(&e) => return Err(e),
                Err(e) => found.push(before.restore_with(cx, e)),
            }
        }
        match undo::first_failed(found) {
            Some((first, others)) => {
                cx.e.attempt.branch_errors.borrow_mut().extend(others);
                Err(first)
            }
            None => Ok(Term::Var(0)),
        }
    })
}

/// Whether the body of `alt` has a name that nothing binds or declares.
fn uses_unknown_name(cx: &Ctx, alt: &Alt) -> bool {
    alt.body.as_ref().is_some_and(|body| {
        crate::module::free_names_of(body)
            .iter()
            .any(|used| matches!(used, Ref::Name(name) if cx.e.is_unknown(name)))
    })
}

/// `check`, of code behind a mistake, with `names` in scope, each with its
/// type if that is known, and only those of its errors that `behind` tells.
fn checked_behind(
    cx: &mut Ctx,
    names: Vec<(String, Option<Typed>)>,
    mut behind: Behind,
    check: &mut dyn FnMut(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let mark = cx.mark();
    let no = crate::check::builtin_ctor(cx, Builtin::False)?;
    bind_false_fact(cx, no)?;
    let mut unknowns = Vec::new();
    for (name, known) in names {
        unknowns.extend(bind_unknown(cx, &name, known, false)?);
    }
    let watched = cx.metas().watch(unknowns.into_iter());
    let checked = check(cx);
    behind.only_certain |= cx.metas().unwatch_solved(watched);
    cx.reset(mark);
    only(cx, noted, checked, |e| behind.told(e))
}

/// The type written for `value` in it, `(value: ty)`.
fn written_type(mut value: &Expr) -> Option<&Expr> {
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    match value {
        Expr::Ann(_, ty, _) => Some(ty),
        _ => None,
    }
}

/// The names that `pattern` binds, with the type of each that is a part of the
/// tuple that `value` is written as, if that part is right: not the one with
/// the mistake, at `wrong`. What that one calls may be the mistake, so its type
/// may be another.
///
/// Depth: one frame for each tuple inside another, as written.
fn names_in(
    cx: &mut Ctx,
    pattern: &Pattern,
    mut value: &Expr,
    wrong: Option<Span>,
    names: &mut Vec<(String, Option<Typed>)>,
) -> Result<()> {
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    match (pattern, value) {
        (Pattern::Tuple(a, b, _), Expr::Tuple(x, y, _)) => {
            names_in(cx, a, x, wrong, names)?;
            names_in(cx, b, y, wrong, names)?;
        }
        (Pattern::Var(name), _) => {
            let known = match wrong.is_some_and(|at| lift::within(value.span(), at)) {
                true => None,
                false => type_of_right(cx, value)?,
            };
            names.push((name.text.clone(), known));
        }
        _ => {
            let mut bound = Vec::new();
            crate::autobind::pattern_vars(pattern, &mut bound);
            names.extend(bound.into_iter().map(|name| (name, None)));
        }
    }
    Ok(())
}

/// The type that `value` says it has ([`type_of_failed`]), if it checks.
fn type_of_right(cx: &mut Ctx, value: &Expr) -> Result<Option<Typed>> {
    let before = Snapshot::take(cx);
    let checked = crate::check::infer(cx, value);
    before.restore(cx);
    match checked {
        Ok(_) => type_of_failed(cx, None, Some(value)),
        Err(e) if undo::stops_arms(&e) && !e.is_certain() => Err(e),
        Err(_) => Ok(None),
    }
}

/// Whether what a `match` with these `alts` is on may say more of a type that
/// its arms are checked with: of its own, `goal`, or a variable's. An arm that
/// isn't right for the type as it stands may be right for that one. A
/// `match` can say what a value in a type is, and what type a variable stands
/// for only by a constructor of a type with indices.
fn refined_by(cx: &Ctx, goal: Option<&Value>, alts: &[Alt]) -> Result<bool> {
    let mut patterns: Vec<&Pattern> = alts.iter().flat_map(|alt| &alt.patterns).collect();
    let mut says_types = false;
    while let Some(pattern) = patterns.pop() {
        if let Pattern::Ctor(name, ..) | Pattern::CtorFields { ctor: name, .. } = pattern {
            says_types |= match cx.e.named(&name.text) {
                Some((crate::Global::Ctor(d, _), _)) => !cx.g().data(*d).indices().is_empty(),
                _ => true,
            };
        }
        match pattern {
            Pattern::Ctor(_, args, _) | Pattern::Or(args, _) => patterns.extend(args),
            Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => patterns.extend([&**a, &**b]),
            Pattern::Named(_, p, _) | Pattern::Prefix { rest: p, .. } => patterns.push(p),
            Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
                patterns.extend(fields.iter().map(|(_, p)| p));
            }
            Pattern::Var(_)
            | Pattern::Wildcard(_)
            | Pattern::Absurd(_)
            | Pattern::Num(..)
            | Pattern::NegNum(..)
            | Pattern::Char(..)
            | Pattern::Text(..)
            | Pattern::TextRest(_)
            | Pattern::Nil(_) => {}
        }
    }
    let level = cx.level();
    for ty in goal.into_iter().chain(cx.types.iter()) {
        let term = cx.quote_folded(ty)?;
        for of in crate::matching::known_levels(&term, level) {
            if says_types || !is_type(cx, &cx.types[of])? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether something of type `ty` is a type, or a function that gives one.
fn is_type(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    while let Value::Pi(_, _, _, codomain, _) = &ty {
        ty = force(&g, codomain.apply(&g, Value::dummy_var())?)?;
    }
    Ok(matches!(ty, Value::Sort(_)))
}

/// Whether `at` is at one of the `uses` of a name, or around one.
fn of_a_use(uses: &[Span], at: Span) -> bool {
    uses.iter()
        .any(|&of| lift::within(at, of) || lift::within(of, at))
}

/// A type, and how it is written.
type Typed = (Value, Term);

/// Puts `name` in scope for the lines below a `let` that failed, its value an
/// unknown, whose number it gives, and whether its type is known.
fn bind_failed(
    cx: &mut Ctx,
    name: &AstName,
    ann: Option<&Expr>,
    value: Option<&Expr>,
) -> Result<(Option<usize>, bool)> {
    let known = type_of_failed(cx, ann, value)?;
    let typed = known.is_some();
    let unknown = bind_unknown(cx, &name.text, known, ann.is_some())?;
    Ok((unknown, typed))
}

/// The type of what `value` was to give: what is written for it, `ann`, or
/// what `value` says by itself.
fn type_of_failed(cx: &mut Ctx, ann: Option<&Expr>, value: Option<&Expr>) -> Result<Option<Typed>> {
    let before = Snapshot::take(cx);
    Ok(match (ann, value) {
        (Some(ann), _) => match Elaborator::settled_annotation(cx, ann) {
            Ok(ty) => Some((cx.eval(&ty)?, ty)),
            Err(e) if undo::stops_arms(&e) => return Err(e),
            Err(_) => {
                before.restore(cx);
                None
            }
        },
        (None, Some(value)) => match crate::bound_names::type_of_failed(cx, value)? {
            Some(ty) => Some((ty.clone(), cx.quote_folded(&ty)?)),
            None => None,
        },
        (None, None) => None,
    })
}

/// Puts `name` in scope, its value an unknown, whose number it gives. If its
/// type isn't `known`, that is a variable of its own, and then the name can't
/// be used ([`known_name`]). Not an unknown: a `match` with one in its context
/// waits for it.
fn bind_unknown(
    cx: &mut Ctx,
    name: &str,
    known: Option<Typed>,
    written: bool,
) -> Result<Option<usize>> {
    let (ty, ty_term) = match known {
        Some(known) => known,
        None => {
            cx.bind_hidden(NO_TYPE.into(), Value::Sort(Sort::Type(0)));
            (cx.last_var(), Term::Var(0))
        }
    };
    let value = cx.fresh_meta_of(&ty);
    let unknown = match value.spine().0 {
        Term::Meta(m) => Some(*m),
        _ => None,
    };
    let shown = name.into();
    let written =
        written.then(|| crate::dot::Written::With(ty_term.clone().into(), cx.env.clone()));
    cx.define(Some(name), shown, ty, ty_term, value)?;
    if let Some(written) = written {
        cx.set_written(written);
    }
    Ok(unknown)
}

/// Refuses a use of `name`, the variable at `level`, below a `let` that failed
/// where nothing says what type it has. The error is never told.
#[inline]
pub(crate) fn known_name(cx: &Ctx, name: &AstName, level: usize) -> Result<()> {
    if !cx.e.decl.both_branches.looking() {
        return Ok(());
    }
    let unknown = matches!(&cx.types[level], Value::Neutral(Head::Var(ty, ..), _)
        if cx.names.get(*ty).is_some_and(|name| &**name == NO_TYPE));
    if !unknown {
        return Ok(());
    }
    let mut e = crate::module::failed_name(name).with_certain();
    e.mark_untold();
    Err(e)
}

/// [`known_name`] for the names that `expr`, a `match` or a `let` with a
/// pattern, takes apart: those are read as they are.
#[inline]
pub(crate) fn known_scrutinees(cx: &Ctx, expr: &Expr) -> Result<()> {
    if !cx.e.decl.both_branches.looking() {
        return Ok(());
    }
    let Expr::Match { scrutinees, .. } = expr else {
        return Ok(());
    };
    for scrutinee in scrutinees {
        if let Expr::Var(name) = &scrutinee.expr
            && let Some(level) = cx.lookup(&name.text)
        {
            known_name(cx, name, level)?;
        }
    }
    Ok(())
}

/// Where `code` uses `name`.
#[cold]
fn uses(code: &Expr, name: &str) -> Vec<Span> {
    let mut found = Vec::new();
    let mut left = vec![code];
    while let Some(e) = left.pop() {
        if let Expr::Var(v) = e
            && crate::lint::mentions_variable(e, name)
        {
            found.push(v.span);
        }
        crate::proof_chain::sub_expressions(e, &mut left);
    }
    found
}

/// `first`, the error a body failed with, unless it is about an ability, may be
/// only that something wasn't run, and one of the `others` or of those `beside`
/// them is certain. That one is then the error to report, and `first` isn't told
/// (SW-8933): beside a certain error none is that a run might mend. Not so of
/// other errors than an ability's: most are mistakes in the result too.
pub(crate) fn one_that_ended_it(
    first: Diagnostic,
    others: &mut Vec<Diagnostic>,
    beside: &mut Vec<Diagnostic>,
) -> Diagnostic {
    if first.kind != Kind::Ability || !first.told_if_run() || first.is_certain() {
        return first;
    }
    for found in [others, beside] {
        let ended = |e: &Diagnostic| e.is_certain() && !e.is_untold();
        if let Some(at) = found.iter().position(ended) {
            return found.remove(at);
        }
    }
    first
}

/// Whether one of the errors noted since there were `noted`, in the branches
/// of an `if` on a plain test that failed with `e`, may be for want of the
/// test's fact. Where `e` ends the search, so that this isn't tried, such an
/// error is dropped.
#[cold]
pub(crate) fn wants_fact_too(cx: &Ctx, noted: usize, e: &Diagnostic) -> bool {
    if !cx.e.decl.both_branches.looking() {
        return false;
    }
    if undo::fatal(e) {
        keep_noted(cx, noted, |other| !crate::check::wants_test_fact(other));
        return false;
    }
    (cx.e.attempt.branch_errors.borrow().iter().skip(noted)).any(crate::check::wants_test_fact)
}

/// Of the errors noted since there were `noted`, drops those that may be for
/// want of the test's fact where the way that has it, which failed with
/// `with_fact`, found none.
#[cold]
pub(crate) fn wrong_with_fact_too(cx: &Ctx, noted: usize, with_fact: Option<&Diagnostic>) {
    if cx.e.decl.both_branches.looking() {
        let found = |other: &Diagnostic| {
            (with_fact.iter())
                .flat_map(|e| std::iter::once(*e).chain(e.beside()))
                .any(|e| undo::same_place(e, other))
        };
        keep_noted(cx, noted, |other| {
            !crate::check::wants_test_fact(other) || found(other)
        });
    }
}

fn keep_noted(cx: &Ctx, noted: usize, kept: impl Fn(&Diagnostic) -> bool) {
    let mut errors = cx.e.attempt.branch_errors.borrow_mut();
    let later = errors.split_off(noted);
    errors.extend(later.into_iter().filter(kept));
}

/// `e`, with the errors noted since there were `noted` beside it.
#[cold]
pub(crate) fn with_others(cx: &Ctx, noted: usize, e: Diagnostic) -> Diagnostic {
    if !cx.e.decl.both_branches.looking() {
        return e;
    }
    let errors = cx.e.attempt.branch_errors.borrow();
    e.with_beside(errors.get(noted..).unwrap_or_default().to_vec())
}

impl Elaborator {
    /// `first`, the error a body has failed with for good, with those of the
    /// branches beside it that no `if` came to ([the module](self)). `attempt`
    /// checks the body once more; `start` is where the kernel was before the
    /// first check.
    pub(crate) fn both_branches<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Diagnostic {
        let left = self.decl.both_branches.left.take();
        let untyped = self.decl.both_branches.untyped.take();
        if left.is_empty() && untyped.is_empty()
            || undo::stops_arms(&first)
            || !self.goals.borrow().pending.is_empty()
        {
            return first;
        }
        let (unchecked, untyped) = {
            let others = self.attempt.branch_errors.borrow();
            let told: Vec<Span> = (others.iter().chain([&first]))
                .flat_map(|e| std::iter::once(e).chain(e.beside()))
                .filter(|e| !e.is_untold())
                .filter_map(Diagnostic::primary_span)
                .collect();
            // Then nothing that awaited a run was run.
            let ended_early = first.is_certain() || first.unavoidable().is_some();
            let unchecked: Vec<Span> = (left.into_iter())
                .filter(|l| {
                    (ended_early && l.awaits_run) || told.iter().any(|&at| within(&l.failed, at))
                })
                .flat_map(|l| l.unchecked)
                .collect();
            let untyped: Vec<Span> = (untyped.into_iter())
                .filter(|&argument| told.iter().any(|&at| within(&[argument], at)))
                .collect();
            (unchecked, untyped)
        };
        if unchecked.is_empty() && untyped.is_empty() {
            return first;
        }
        let took = (self.kernel.machine.budget.total_work()).saturating_sub(at_start.work);
        self.decl.both_branches.looking.set(true);
        let found = self.look_again(
            &first,
            at_start,
            start,
            (took.clamp(LEAST, MOST), retries::Site::BothBranches),
            attempt,
            |e, second| {
                let Err(second) = second else {
                    return Vec::new();
                };
                let mut found = e.attempt.branch_errors.take();
                found.push(second);
                let beside: Vec<Diagnostic> = (found.iter_mut())
                    .flat_map(Diagnostic::take_told_beside)
                    .collect();
                found.extend(beside);
                // A `?` in such a branch.
                e.drop_goals_since(0);
                found
            },
        );
        self.decl.both_branches.looking.set(false);
        let not_run = self.decl.both_branches.not_run.take();
        self.decl.both_branches.forget();
        let ended = found.iter().any(undo::fatal);
        let stopped = found.iter().any(undo::stops_arms);
        let at =
            |e: &Diagnostic, code: &[Span]| e.primary_span().is_some_and(|at| within(code, at));
        let mut found: Vec<Diagnostic> = (found.into_iter())
            .filter(|e| !undo::stops_arms(e) && e.kind != Kind::OpenGoal && !e.is_untold())
            .filter(|e| !(ended && e.told_if_run()))
            .collect();
        // Of an argument whose type is known now, the mistakes are those of
        // this check, if it found any, but where it didn't look.
        let untyped: Vec<Span> = (untyped.into_iter())
            .filter(|&argument| !stopped && found.iter().any(|e| at(e, &[argument])))
            .collect();
        let replaced = |e: &Diagnostic| at(e, &untyped) && !at(e, &not_run);
        found.retain(|e| at(e, &unchecked) || replaced(e));
        if untyped.is_empty() {
            return first.with_beside(found);
        }
        let mut others = self.attempt.branch_errors.borrow_mut();
        crate::further::drop_errors(&mut others, replaced, replaced);
        let mut first = first.keep_beside(|e| !replaced(e));
        if replaced(&first) {
            first.mark_untold();
        }
        first.with_beside(found)
    }
}

fn within(code: &[Span], at: Span) -> bool {
    code.iter().any(|&around| lift::within(around, at))
}
