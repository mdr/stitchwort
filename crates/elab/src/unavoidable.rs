//! Errors that running a computation can't avoid (SW-8704).
//!
//! In a declaration's second check, a call that can't be judged before it is
//! elaborated is tried as plain code and, where that fails, run
//! ([`crate::effects::unsure`]). Its parts are tried both ways too, so an
//! error under `n` such calls was found at least 2ⁿ times: `xs.nope` with six
//! more calls after it, or in the arguments of three. The run is of no use
//! where the error is the same whatever runs, and then it isn't tried.
//!
//! **Which errors.** Those about the receiver of a dot call. A receiver is
//! inferred with nothing expected of it, in the plain way and in the run, so
//! what it gives depends on itself and on the variables it mentions. If it
//! performs nothing, it is elaborated as written in both, and so gives in both
//! - the error it fails with, or
//! - its type, and with it the error that the type has no such member.
//!
//! The second holds of a receiver that performs only by calls in bare rows
//! too (`xs.map f`), when they turned out plain: what a run of it gives is of
//! the type it has, unless a computation left as written is in there.
//!
//! And those about an argument of another type than its parameter's
//! ([`argument`], SW-8725): `xs.take "a"`. The argument performs nothing, so
//! it is elaborated as written in both ways, and the parameter's type has no
//! unknown in it, so it is what the function's own type says. Both are data
//! types, two different ones, with no computation in either
//! ([`note_another_type`]). A run gives an expression that isn't a computation
//! the type it has; no solution, fact or helper makes two data types one; and
//! where the place is, as the argument of that function, is the same in the
//! run. Two of one data type (`List Nat`, `List Text`), a function, a
//! proposition and a type still stuck aren't marked, nor is a number, which is
//! what its place makes it.
//!
//! **Where.** The two ways of an expression start in one context and one state
//! of the unknowns. A variable bound inside the expression may have another
//! type in the run (`y` in `let y := f x`, where `f x` can't be judged), and so
//! may one of outside whose type held an unknown that the expression solved. So
//! an error is kept with how much of the context it depends on, and with how
//! many of the solutions ([`Unavoidable`]): it can't be avoided at an expression
//! which has all that before it.
//!
//! Some errors are kept and given again in a later try
//! ([`crate::known_arms`]), where the solutions counted may be others. So the
//! receivers are numbered as they are looked at, and an expression heeds only
//! an error about one looked at since it began: until it ends, nothing undoes
//! the solutions made before it.
//!
//! A queued check ([`crate::queue`]) runs in the context it was made in, and
//! its error goes out through whatever is elaborated then, whose variables
//! aren't those. So its error counts as avoidable everywhere
//! ([`Unavoidable::NOWHERE`]).
//!
//! **Not one with a helper to come.** A `match` or a local definition is a
//! constant that doesn't compute until its helper is admitted, after the
//! attempt at the body has failed (`Elaborator::local_retries`). A receiver
//! that holds one can fail for that alone, and be right in the next attempt.
//! There is a next one only if the helper's draft is still there, and undoing
//! the plain way drops it: the run is what drafts it again. So the error of
//! such a receiver isn't marked.
//!
//! **In a lambda** (SW-8725). `x` in `xs.map (x => x.nope)` isn't there before
//! the call, so an error about it is avoidable at everything around the
//! lambda. But the call is inferred, as a receiver is, with nothing expected
//! of it: what `x` is comes from the call's own parts, and so from the
//! variables it names ([`inferred`]). The call performs by calls in bare rows
//! alone, each of which gives in a run the type it has, so `x` is of the same
//! type there, unless that holds a computation left as written
//! ([`Unavoidable::of_values`]): `x` in `[f y].map (x => x.max 1)`. Not so
//! where something is expected of the call: that can be what says what `x` is,
//! and in the run nothing may be. Nor of any other error in a lambda: a
//! proof's can be mended by a fact that the run has in the context.
//!
//! **In the first check** nothing is run for a call that can't be judged, but
//! one in a bare row is, wherever its plain way fails, and an argument's `if`
//! with one in it: the same doubling. There the two kinds above that are about
//! types with no computation in them are marked, and no other: an error of a
//! receiver's own is reported as it is, where the run's may be the one to
//! report. If the declaration has a call that can't be judged there is a
//! second check all the same ([`needs_no_run`]).
//!
//! **In a block** (SW-8796). Each function here was elaborated three times by
//! the block it starts, so a mistake under `n` of them was found 3ⁿ⁻¹ times:
//!
//! ```text
//! let f0 := () =>
//!   let f1 := () => 1 + "text"
//!   f1 ()
//! f0 ()
//! ```
//!
//! A lambda's body that may perform is elaborated as plain code to see whether
//! it is to be run, which tries it plainly and then in the empty row, and then
//! as a computation in a row of its own. The first can't be left out, since it
//! says whether the function performs, nor can the others where only the call
//! after the `let` failed: a row may be all it lacked. But the value of the
//! `let` comes before that call. A lambda performs nothing, so in all three it
//! is elaborated by itself, as written, with what is expected of it (nothing,
//! or the type written), after the same things. So an error in it, whatever it
//! is about, is the same in the other two ([`BeforeLet::value_failed`]).
//!
//! It depends on the whole context, as any proof in the lambda may use what is
//! there, with two differences between the ways:
//!
//! - The type of an untyped parameter around it. While a body is only asked
//!   about, its parameters aren't known to be a lambda's (`parameter_metas`),
//!   and a `match` can fail for that. So with such a type not worked out the
//!   error isn't marked. One worked out since the way began is a later
//!   solution, which makes it avoidable there.
//! - The parameter of `() => …`, whose type is worked out as `()` in each, and
//!   of which there is only one value. It doesn't count.
//!
//! What else a lambda could see of the way its block is taken:
//!
//! - *A computation around it, and its row.* A lambda's body is run in a row
//!   of its own, made for it (`check::with_own_row`), or in the one its written
//!   type says, never in the one around: an ability that only the code around
//!   may perform is refused in all three, or makes the lambda one that performs
//!   it. How deep in a computation it is (`Ctx::fn_depth`) is for a lint, and
//!   for whether an arm kept from another try is taken again.
//! - *A row not known yet* of a function in scope: it is in the type of an
//!   untyped parameter, as above. One of a `let` before it is a solution or an
//!   unknown that the same `let` made in each.
//! - *The rows of an earlier attempt* (`Decl::row_seeds`, `OuterRows::Run`):
//!   these are given out by counting the rows made, and the third way has made
//!   one more. Nothing is marked in such an attempt.
//! - *The goal.* The block's is another in each, but the lambda is given its
//!   own type or none. The declaration's (`Ctx::goal`) is one for all three, and
//!   `Ctx::written_goal` is set only for a proof that is a `rewrite` itself, so
//!   never for a block.
//! - *A pipe* whose `let` this is (`Ctx::pipe_began`), which only a run takes
//!   away before the value: not marked.
//! - *What a retry around it forbids or puts off* (`Decl::no_propagation`,
//!   `Decl::checked_again` and the like): set by calls around the block, for as
//!   long as all three.
//! - *How deep the checker is, and the steps left*: an error for want of these
//!   isn't marked.
//! - *Which check it is*: the three are made in one, and a mark is only heeded
//!   by what began before it.
//!
//! The errors of other arms in the lambda are the same in each too, so they
//! are marked with it, and kept where it isn't run. Those of arms elsewhere in
//! the block aren't: a run might have mended them.
//!
//! A `let` before the lambda in the same block isn't looked through: the
//! variable counts as something that may be another in the run.
//!
//! **Which of two mistakes is named.** What is refused is refused with or
//! without the run, and the error named is one the program has. But where an
//! expression has two mistakes it may be the other one, even the later one in
//! the line, since the run could stop at another first: `(idl
//! (xs.nope)).foldLeft … + (w.nope).grown …` names `w.nope`. That isn't a fault
//! of a mark.

use std::cell::RefCell;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Kind, Unavoidable};

use crate::check::{Ctx, Result};
use crate::effects;
use crate::further::Check;

/// What there was before the receiver of a dot call was elaborated.
pub(crate) struct Receiver {
    /// Whether this is the first check, where the next two aren't known.
    first: bool,
    /// Whether it performs nothing.
    plain: bool,
    /// Whether it performs nothing but by calls in bare rows.
    bare: bool,
    metas: usize,
    drafts: usize,
    all: Unavoidable,
}

/// Looks at the receiver `recv` before it is elaborated. `None` where its
/// errors aren't to be marked.
pub(crate) fn receiver(cx: &Ctx, recv: &Expr) -> Result<Option<Receiver>> {
    // Noted where an error is marked by it.
    let first = match cx.e.decl.further.compared() {
        Check::Outside => return Ok(None),
        Check::First => true,
        Check::Second => false,
    };
    // In the first check only a receiver whose member is missing is asked
    // about, once it is known to be (`lacks_member`): most are right.
    let plain = !first && !effects::may_perform(cx, recv)?;
    let mark = cx.e.attempt.mark();
    let number = &cx.e.decl.further.receivers;
    number.set(number.get() + 1);
    Ok(Some(Receiver {
        first,
        plain,
        bare: plain || !first && effects::performs_in_bare_rows_alone(cx, recv)?,
        metas: mark.metas(),
        drafts: mark.drafts(),
        all: Unavoidable {
            levels: cx.level(),
            solutions: mark.trail(),
            receiver: number.get(),
            of_values: false,
        },
    }))
}

impl Receiver {
    /// Whether no helper is to come of the receiver, `recv`: neither of
    /// what is written there, nor of a proof found for it.
    fn whole(&self, cx: &Ctx, recv: &Expr) -> bool {
        cx.e.attempt.drafts.borrow().len() == self.drafts
            && !crate::numbers::contains(recv, |e| !drafts_nothing(e))
    }

    /// `e`, the error the receiver, `recv`, failed with.
    pub(crate) fn failed(&self, cx: &Ctx, recv: &Expr, e: Diagnostic) -> Diagnostic {
        cx.e.decl.further.check();
        if self.plain && e.unavoidable().is_none() && self.whole(cx, recv) {
            e.with_unavoidable(self.all)
        } else {
            e
        }
    }

    /// `e`, the error that the receiver, `recv`, elaborated to `term` of type
    /// `ty`, has no such member.
    pub(crate) fn lacks_member(
        &self,
        cx: &Ctx,
        recv: &Expr,
        term: &Term,
        ty: &Value,
        e: Diagnostic,
    ) -> Result<Diagnostic> {
        cx.e.decl.further.check();
        let of_values = !effects::holds_computation(cx, ty)?;
        let same = if self.first {
            of_values && effects::performs_in_bare_rows_alone(cx, recv)?
        } else {
            self.plain || (self.bare && of_values)
        };
        // `term` is of the context the receiver was elaborated in.
        if !same
            || e.unavoidable().is_some()
            || cx.level() != self.all.levels
            || !self.whole(cx, recv)
        {
            return Ok(e);
        }
        let rests = mentioned(cx, term, self.metas).and_then(|on| rests_on(cx, on));
        let (levels, solutions) = rests.unwrap_or((self.all.levels, self.all.solutions));
        Ok(e.with_unavoidable(Unavoidable {
            levels,
            solutions,
            receiver: self.all.receiver,
            of_values,
        }))
    }
}

/// What there was before a `let` ("In a block" in the module's docs).
pub(crate) struct BeforeLet {
    drafts: usize,
    /// How many errors of other arms there were.
    reported: usize,
    all: Unavoidable,
}

/// Looks at a `let` before it is elaborated. `None` where nothing is to be
/// marked.
pub(crate) fn before_let(cx: &Ctx) -> Option<BeforeLet> {
    if cx.e.decl.further.outside() || cx.pipe_began.is_some() || effects::rows_given(cx.e) {
        return None;
    }
    let mark = cx.e.attempt.mark();
    let number = &cx.e.decl.further.receivers;
    number.set(number.get() + 1);
    Some(BeforeLet {
        drafts: mark.drafts(),
        reported: mark.branch_errors(),
        all: Unavoidable {
            levels: cx.level(),
            solutions: mark.trail(),
            receiver: number.get(),
            of_values: false,
        },
    })
}

impl BeforeLet {
    fn drafted(&self, cx: &Ctx) -> bool {
        cx.e.attempt.drafts.borrow().len() != self.drafts
    }

    /// How many solutions there were, but for the last ones where they say
    /// that a parameter in scope is of type `()`: it is in every way.
    fn solutions(&self, cx: &Ctx) -> Result<usize> {
        let mut units = Vec::new();
        for level in 0..self.all.levels {
            if is_parameter(cx, level) && is_unit(cx, level)? {
                let unknowns = crate::check::unknowns_in(cx, &cx.types[level]);
                units.extend(unknowns.into_iter().flatten().map(|(m, _)| m));
            }
        }
        let trail = cx.metas().meta_trail.borrow();
        let before = trail.get(..self.all.solutions).unwrap_or_default();
        let last = before.iter().rposition(|(m, _)| !units.contains(m));
        Ok(last.map_or(0, |at| at + 1))
    }

    /// `e`, the error that the `let`'s value, `value`, failed with. In the
    /// context it was elaborated in.
    #[cold]
    #[inline(never)]
    pub(crate) fn value_failed(&self, cx: &Ctx, value: &Expr, e: Diagnostic) -> Result<Diagnostic> {
        if crate::undo::fatal(&e)
            || matches!(e.kind, Kind::Resource(_))
            || !matches!(value, Expr::Lam(..) | Expr::TypedLam(..))
        {
            return Ok(e);
        }
        if let Some(needs) = e.unavoidable() {
            // Of another context, or found to depend on nothing in the value.
            let before = needs.receiver > self.all.receiver
                && needs.levels <= self.all.levels
                && needs.solutions <= self.all.solutions;
            if needs.levels == usize::MAX || before {
                return Ok(e);
            }
        }
        if self.drafted(cx) {
            return Ok(e);
        }
        let mut on = Vec::new();
        for level in 0..self.all.levels {
            if !is_parameter(cx, level) {
                on.push(level);
            } else if !solved(cx, &cx.types[level]) {
                return Ok(e);
            } else if !is_unit(cx, level)? {
                on.push(level);
            }
        }
        // A variable of a `let` may have a type not known yet, which any of
        // the solutions up to here could have said.
        let (levels, solutions) = match rests_on(cx, on) {
            Some(found) => found,
            None => (self.all.levels, self.solutions(cx)?),
        };
        let needs = Unavoidable {
            levels,
            solutions,
            ..self.all
        };
        let mark = |other: &mut Diagnostic| {
            let nowhere = (other.unavoidable()).is_some_and(|n| n.levels == usize::MAX);
            if !nowhere && !matches!(other.kind, Kind::Resource(_)) {
                *other = other.clone().with_unavoidable(needs);
            }
        };
        for other in (cx.e.attempt.branch_errors.borrow_mut().iter_mut()).skip(self.reported) {
            mark(other);
        }
        let mut e = e.with_unavoidable(needs);
        e.beside_mut().iter_mut().for_each(mark);
        Ok(e)
    }
}

/// Whether the variable at `level` has no value: a parameter or a part of
/// what was matched.
fn is_parameter(cx: &Ctx, level: usize) -> bool {
    matches!(
        &cx.env[level],
        Value::Neutral(Head::Var(at, ..), spine) if *at == level && spine.is_empty()
    )
}

/// Whether every unknown that `ty` holds has a solution.
fn solved(cx: &Ctx, ty: &Value) -> bool {
    crate::check::unknowns_in(cx, ty)
        .is_some_and(|unknowns| unknowns.iter().all(|(_, solution)| solution.is_some()))
}

/// Whether the variable at `level` is of type `()`.
fn is_unit(cx: &Ctx, level: usize) -> Result<bool> {
    let g = cx.g();
    Ok(matches!(
        force(&g, cx.types[level].clone())?,
        Value::Data(d, _) if g.env.registry().is_data(Builtin::UnitType, d)
    ))
}

/// Notes whether `expr`, whose type `found` isn't the one wanted, `expected`,
/// is of another data type, and neither has a computation in it: for
/// [`argument`].
pub(crate) fn note_another_type(cx: &Ctx, expr: &Expr, found: &Value, expected: &Value) {
    if !cx.e.decl.further.outside() {
        let another = another_type(cx, found, expected).unwrap_or(false);
        cx.e.decl
            .further
            .another_type
            .set(another.then(|| expr.span()));
    }
}

fn another_type(cx: &Ctx, found: &Value, expected: &Value) -> Result<bool> {
    let g = cx.g();
    let (Value::Data(a, _), Value::Data(b, _)) =
        (force(&g, found.clone())?, force(&g, expected.clone())?)
    else {
        return Ok(false);
    };
    Ok(a != b
        && !effects::holds_computation(cx, found)?
        && !effects::holds_computation(cx, expected)?)
}

/// `e`, the error of the argument `value`, which the function `applied`, with
/// the arguments before it, takes at the type `dom`.
#[cold]
#[inline(never)]
pub(crate) fn argument(
    cx: &Ctx,
    applied: &Term,
    value: &Expr,
    dom: &Value,
    e: Diagnostic,
) -> Result<Diagnostic> {
    let further = &cx.e.decl.further;
    // Taken by the innermost argument around it: it is of no other.
    if further.another_type.take() != Some(value.span())
        || e.unavoidable().is_some()
        || !matches!(applied.spine().0, Term::Def(_) | Term::Var(_))
        || crate::numbers::contains(value, |e| !drafts_nothing(e))
        || !crate::check::unknowns_in(cx, dom).is_some_and(|unknowns| unknowns.is_empty())
        || effects::may_perform(cx, value)?
    {
        return Ok(e);
    }
    let on = mentioned(cx, applied, 0).zip(named(cx, value)?);
    let Some((levels, solutions)) = on.and_then(|(mut on, more)| {
        on.extend(more);
        rests_on(cx, on)
    }) else {
        return Ok(e);
    };
    let number = &further.receivers;
    number.set(number.get() + 1);
    Ok(e.with_unavoidable(Unavoidable {
        levels,
        solutions,
        receiver: number.get(),
        of_values: true,
    }))
}

/// `e`, the error that `expr`, inferred with nothing expected of it, gave in
/// the plain way, which began at `began` and drafted no helper: with what
/// `expr` depends on, where `e` was found to depend on something inside it.
/// Once the plain way is undone.
#[cold]
#[inline(never)]
pub(crate) fn inferred(cx: &Ctx, expr: &Expr, began: Began, e: Diagnostic) -> Result<Diagnostic> {
    let Some(needs) = e.unavoidable() else {
        return Ok(e);
    };
    if !needs.of_values
        || needs.receiver <= began.receivers
        || unavoidable(began, &e)
        || crate::numbers::contains(expr, |e| !drafts_nothing(e))
        || !effects::performs_in_bare_rows_alone(cx, expr)?
    {
        return Ok(e);
    }
    let Some((levels, solutions)) = named(cx, expr)?.and_then(|on| rests_on(cx, on)) else {
        return Ok(e);
    };
    Ok(e.with_unavoidable(Unavoidable {
        levels,
        solutions,
        ..needs
    }))
}

/// The variables of the context that `term` mentions, by level. `None` if it
/// mentions an unknown made before there were `metas` of them.
fn mentioned(cx: &Ctx, term: &Term, metas: usize) -> Option<Vec<usize>> {
    let level = cx.level();
    let mut mentioned = Vec::new();
    for (t, binders) in term.subterms() {
        match t {
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) if *i >= binders => {
                mentioned.push(level.checked_sub(1 + *i - binders)?);
            }
            Term::Meta(m) if *m < metas => return None,
            _ => {}
        }
    }
    Some(mentioned)
}

/// The variables of the context that `expr`, of the forms of
/// [`drafts_nothing`], has the names of: those it mentions, and any that one
/// it binds itself hides. `None` if it names a local definition.
fn named(cx: &Ctx, expr: &Expr) -> Result<Option<Vec<usize>>> {
    let names = RefCell::new(Vec::new());
    crate::numbers::contains(expr, |e| {
        if let Expr::Var(name) = e {
            // `xs.length` may be written as one name.
            let first = name.text.split('.').next().unwrap_or_default();
            names.borrow_mut().extend([name.text.clone(), first.into()]);
        }
        false
    });
    let mut levels = Vec::new();
    for name in names.into_inner() {
        if let Some(level) = cx.lookup(&name) {
            levels.push(level);
        } else if cx.local(&name)?.is_some() {
            return Ok(None);
        }
    }
    Ok(Some(levels))
}

/// How much of the context, and how many of the solutions, the variables `on`
/// rest on: themselves, and the solutions their types and values hold. `None`
/// if an unknown among those has no solution yet.
fn rests_on(cx: &Ctx, mut on: Vec<usize>) -> Option<(usize, usize)> {
    on.sort_unstable();
    on.dedup();
    let mut unknowns = Vec::new();
    for &at in &on {
        for value in [&cx.types[at], &cx.env[at]] {
            for (m, solution) in crate::check::unknowns_in(cx, value)? {
                solution?;
                unknowns.push(m);
            }
        }
    }
    let trail = cx.metas().meta_trail.borrow();
    let last = trail.iter().rposition(|(m, _)| unknowns.contains(m));
    Some((
        on.last().map_or(0, |at| at + 1),
        last.map_or(0, |at| at + 1),
    ))
}

/// Whether no helper is drafted for `e` itself, by its form alone: not for a
/// `match`, a local definition, a handler or a tactic, nor one not listed.
fn drafts_nothing(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Num(..)
            | Expr::Float(..)
            | Expr::Var(_)
            | Expr::Str(..)
            | Expr::Char(..)
            | Expr::Unit(_)
            | Expr::App(..)
            | Expr::Binary(..)
            | Expr::Pipe(..)
            | Expr::Tuple(..)
            | Expr::Neg(..)
            | Expr::Bracketed(..)
            | Expr::Interpolated(..)
            | Expr::NamedArg(..)
            | Expr::Field(..)
            | Expr::Lam(..)
            | Expr::TypedLam(..)
            | Expr::If { .. }
            | Expr::Ann(..)
            | Expr::List(..)
            | Expr::Spread(..)
            | Expr::Record { .. }
            | Expr::CtorFields { .. }
            | Expr::Let { .. }
    )
}

/// Whether `e`, which the plain way of an expression gave, is what its run
/// would give too. The plain way began at `began`.
pub(crate) fn unavoidable(began: Began, e: &Diagnostic) -> bool {
    e.unavoidable().is_some_and(|needs| {
        needs.receiver > began.receivers
            && needs.levels <= began.levels
            && needs.solutions <= began.solutions
    })
}

/// `e`, which is reported with no run, and the errors of `others`, noted with
/// it, beside it, but for those that a run might have mended.
pub(crate) fn beside(began: Began, e: Diagnostic, others: Vec<Diagnostic>) -> Diagnostic {
    (e.with_beside(others)).keep_beside_for(
        |other| unavoidable(began, other) || !other.awaits_run(),
        |other| unavoidable(began, other) || !other.told_if_run(),
    )
}

/// [`unavoidable`], for `expr`, which isn't run then. In the first check the
/// run would have met the calls in it that can't be judged, for which there
/// is a second: there still is.
pub(crate) fn needs_no_run(cx: &Ctx, expr: &Expr, began: Began, e: &Diagnostic) -> Result<bool> {
    if !unavoidable(began, e) {
        return Ok(false);
    }
    if cx.e.decl.further.compared() == Check::First {
        effects::performs_in_bare_rows_alone(cx, expr)?;
    }
    Ok(true)
}

/// How many variables and solutions there were, receivers looked at, and
/// helpers drafted, when a way of an expression began. An error found under a
/// binder leaves the context with it.
#[derive(Clone, Copy)]
pub(crate) struct Began {
    levels: usize,
    solutions: usize,
    receivers: usize,
    drafts: usize,
}

impl Began {
    pub(crate) fn now(cx: &Ctx) -> Began {
        let mark = cx.e.attempt.mark();
        Began {
            levels: cx.level(),
            solutions: mark.trail(),
            receivers: cx.e.decl.further.receivers.get(),
            drafts: mark.drafts(),
        }
    }

    /// Whether a helper was drafted since.
    pub(crate) fn drafted(&self, cx: &Ctx) -> bool {
        cx.e.attempt.drafts.borrow().len() != self.drafts
    }
}
