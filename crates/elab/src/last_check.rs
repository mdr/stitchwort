//! The last check of a body: once a declaration has failed for good, once more
//! with what the checks before only noted. What is accepted without never gets
//! to it, and keeps its term.
//!
//! **A type left unchecked** (SW-8922). How a `match` or a split of `cases`
//! generalises its scrutinee is chosen by checking the type each way gives. A
//! type that mentions something still to be lifted can't be checked while the
//! body is elaborated: a `match`, or the proof a call is given (`t.getLt 0`
//! under an `if h:`), in one field of a record, met by a law in another. So none
//! of the ways is seen to work: a split takes one of them anyway, and a `match`
//! is checked only once it is lifted, when it is too late for another way. Most
//! hold. If one doesn't, the declaration is refused, though a theorem about the
//! same function as a `def` of its own is proved.
//!
//! A failed body has its finished `match`es admitted and is elaborated again
//! ([`crate::Elaborator::preadmit`]), and a type that mentions those can be
//! checked. So in the last check such a type is an error where it is met
//! ([`LastCheck::stops`]): what it needs is admitted, lifted proofs too, and the
//! next attempt chooses with that finished. A proof that is a variable in scope
//! is given as that from the start.
//!
//! **A scrutinee that only its equation reaches** (SW-8921). The goal in an arm
//! can hold `f { from = p, to = p }.from.y` where the `match` found `f p.y` only
//! in a hypothesis. With the fields taken (`matching/fields.rs`) the goal has the
//! scrutinee, and the arm's proof is carried across its equation
//! ([`crate::check::Ctx::refined_again`]). Used in an earlier check, that would
//! be found before what proves some theorems now (nested `match`es, say), and
//! change their terms.
//!
//! **A lambda whose type was fixed later** (SW-3901, SW-3437, SW-3309,
//! SW-3673). The arguments of a call are checked in order, so a lambda is
//! checked before what only a later argument says of its type, or only the
//! abilities of the place the call is in. What in it needs that waits in the
//! queue, but not all can: a proof search in it, or a record pattern, fails. In
//! the last check:
//!
//! - a lambda that failed so, or has one in it that did, waits for the arguments
//!   after it ([`LastCheck::waits`]);
//! - a call of a function that performs abilities, given a lambda, takes their
//!   arguments from its place's row first ([`LastCheck::rows_first`]);
//! - a lambda without parameter types that is applied where it is written takes
//!   them from all its arguments ([`LastCheck::arguments_first`]). If its body
//!   performs something to give a function, it takes those of its own
//!   parameters, and what it gives is run and given the rest (SW-9128);
//! - a call whose row isn't known yet but for its lambda, `box.with (n => small
//!   n)`, is one that performs, so it is run before it is given what follows it
//!   (SW-9128). In an earlier check such a call is taken for one that performs
//!   nothing, which most are. So is what a lambda or section gives with the
//!   arguments after its parameters, `(b => b.checked) box 4` (SW-9143);
//! - a call in a computation whose first arguments are in brackets, `(compose
//!   double) parse t`, is one call with all of them (SW-9316). In an earlier
//!   check the part in brackets is finished first, and a row that only a later
//!   argument says is then the empty one;
//! - a method section applied where it is written takes its receiver first, as
//!   the lambda it stands for does (SW-9143);
//! - a tuple pattern on a proof whose proposition isn't known fails, also where
//!   that unknown is one that pruning made ([`LastCheck::takes_pruned`]), and
//!   its lambda waits. In an earlier check it is taken for a pair, which no
//!   proof is;
//! - a tuple with a lambda in it, given to a call, waits as a lambda does, and
//!   so does what stands to the left of `++`, for the type expected of the
//!   whole (SW-9006). In an earlier check such a lambda is inferred, and says
//!   what its type is: a function that performs nothing, say, where one that
//!   may fail is expected. For a tuple only where the error is about that, not
//!   where it is in the lambda. For `++` there too: in `[p => p.x] ++ fs` the
//!   body waits for `fs` to say what `p` is, and then finds that it was to
//!   perform something (SW-9072). Where the last check fails in that tuple's
//!   part or that `++`, its error is the one told: it knew what is expected.
//!
//! In an earlier check each would change the order in which unknowns are solved,
//! and with it terms, or refuse what goes by such a lambda's failure
//! (docs/proposals/postpone-fixed-point.md, §3). None is done beside the first
//! two notes above, whose last check is as it was without.
//!
//! None of the first three is tried again without at the place where it is
//! done, and a lambda noted is checked only once in its call. With more known,
//! though, such a check can come to what fails twice at every level elsewhere
//! (the lines after a `let`, say). So one made for lambdas may take
//! the steps that the check before took, or [`LEAST`] if that is more: where it
//! runs out the first error is reported, with a note that says so.
//!
//! **A `match` that waited to the end** (SW-929). A `match` whose scrutinee, or
//! a variable in scope, has an unknown in its type waits for it
//! (`matching.rs`, `WaitingMatch`), and where only its own alternatives say
//! what it is, it waits for ever: `acc` in `let g := acc => match List.length
//! [acc] with | Zero => 0 | Succ k => plus acc k`, `g` never applied. In the
//! last check, once nothing else is left to say what a lambda parameter's type
//! is, the alternatives are asked ([`LastCheck::asks_alternatives`]). Only
//! their answer is kept: the `match` is then checked as if it had been written.
//! Not beside any note above, whose last check is as it was without; like one
//! made for lambdas, it has no more steps than the check before took, or
//! [`LEAST`].
//!
//! **An unknown applied on both sides** (SW-9270). `Nat → ?r n` and `(x: Nat) →
//! ?r x` differ in what `?r` is applied to, which is a mismatch until something
//! says that `?r` ignores it (`_ => Nat`). For a lambda in `State.modify`'s that
//! is the row of the place the call is in, which comes after. Where all else has
//! failed, the last check too, such a comparison waits in one more check
//! ([`LastCheck::waits_for_shared`]), whose other ways are those of the checks
//! before the last: so nothing accepted without is compared another way. The
//! steps are those of one made for lambdas. It is a check of its own, not
//! `further.rs`'s second: `g n`, `g` a lambda's parameter, is a call that can't
//! be judged, which that check is made for already.
//!
//! **An unknown solved by what two calls compute to** (SW-9289, SW-9290).
//! `(?xs.filter p).sumBy f` against `weigh [x, ..rest]` is compared as computed,
//! where `?xs` is met by `rest` in a fold that has already taken `x`, and the
//! rest of the comparison waits and then fails; and `?xs.all ?p` against `(0 ..<
//! 5).all (< 9)`, which computes to `True`, says nothing of either unknown. As
//! written, the arguments of the two calls say what the unknowns are. That is
//! one solution of several, and in an earlier check it would be found before
//! what is found now. So a comparison that fails, or that waits, with an argument
//! written `_` in it is noted, and if that is what the error is about, there is one
//! more check, after all others, in which such a comparison is made by the calls'
//! arguments before it waits or fails ([`LastCheck::by_arguments`]); and where
//! a call has an argument written `_`, its conclusion is compared with the goal
//! before the others are checked, with an unknown for each of them. The steps are
//! those of a check made for lambdas.
//!
//! **What it costs.** A whole check, with all its steps but where it is made for
//! lambdas, for a declaration that fails with something noted. It isn't made
//! beside the check for a `cases` that ran out ([`crate::cases_followed`]), so a
//! failing body has no more whole checks than before.

use std::cell::{Cell, RefCell};

use stitchwort_core::collections::HashSet;
use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::cases_followed::BodyBefore;
use crate::check::Result;
use crate::lift::within;
use crate::pass_rules::{Rule, could, note_as};
use crate::{Elaborator, retries, undo};

/// The steps that a last check made for lambdas, or for `match`es that
/// waited, may take however few the check
/// before did, having failed early: about a quarter of a second.
const LEAST: u64 = 5_000_000;

/// `state::Decl::last_check`.
#[derive(Default)]
pub(crate) struct LastCheck {
    /// The `match`es and `cases` with a type left unchecked.
    unchecked: RefCell<Vec<Span>>,
    /// Whether the type of one of them was refused.
    refused: Cell<bool>,
    /// Whether a scrutinee was found with fields taken that only its equation
    /// reaches.
    fields: Cell<bool>,
    /// The lambdas that failed while something in their type was unknown, the
    /// applied ones that didn't have all their arguments' types, and the
    /// lambdas and patterns that met an unknown that only pruning made in the
    /// place of a proposition.
    lambdas: RefCell<HashSet<Span>>,
    /// Those that said themselves what their type is, in a tuple or to the left
    /// of `++`. They count as `lambdas` only if the error may come of that
    /// ([`Inferred::explains`]): others are no reason for a whole check.
    inferred: RefCell<HashSet<Inferred>>,
    /// The lambdas applied where they are written, each with its arguments,
    /// that failed with the arguments' types known, and how: the lambda was
    /// then inferred alone.
    given: RefCell<Vec<(Span, Diagnostic)>>,
    /// Whether a `match` still waited, when nothing was left to say what for.
    waited: Cell<bool>,
    /// Whether this is the last check, made only for such `match`es.
    for_waiting: Cell<bool>,
    /// Whether a `match`'s alternatives are being asked.
    asking: Cell<bool>,
    /// Whether two types differed only in what an unknown is applied to.
    shared: Cell<bool>,
    /// Whether this is the check made for such types, after the last.
    for_shared: Cell<bool>,
    /// Where a comparison with an argument written `_` in it failed, or waits
    /// for more.
    compared: RefCell<HashSet<Span>>,
    /// Whether this is the check made for such a one, after the others.
    for_compared: Cell<bool>,
    /// Whether this is the last check.
    on: Cell<bool>,
}

/// Something with a lambda in it whose type was taken from itself.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Inferred {
    /// The tuple's part, or the `++`, whose type was taken from it.
    whole: Span,
    /// The lambda, or what it is in.
    lambda: Span,
    /// Whether an error in `lambda` may come of it too: what is to the right of
    /// `++` had said by then what the lambda is given, and gives.
    inside: bool,
}

impl Inferred {
    /// Whether `error` may come of the type taken: it is about the whole, or
    /// something around it or in it. Not if it is about the lambda alone or
    /// something in that, unless `inside`: a mistake in its body is one whatever
    /// its type is.
    fn explains(self, error: &Diagnostic) -> bool {
        (error.labels.iter()).any(|label| {
            (within(label.span, self.whole) || within(self.whole, label.span))
                && (self.inside || !within(self.lambda, label.span))
        })
    }
}

impl LastCheck {
    pub(crate) fn is_empty(&self) -> bool {
        self.unchecked.borrow().is_empty()
            && !self.refused.get()
            && !self.fields.get()
            && self.lambdas.borrow().is_empty()
            && self.inferred.borrow().is_empty()
            && self.given.borrow().is_empty()
            && !self.waited.get()
            && !self.for_waiting.get()
            && !self.asking.get()
            && !self.shared.get()
            && !self.for_shared.get()
            && self.compared.borrow().is_empty()
            && !self.for_compared.get()
            && !self.on.get()
    }

    /// A body's check begins, in which a `match` may take fields or not. If
    /// not, it may be one started over without
    /// ([`Elaborator::starts_over`]), and what the check with them noted of
    /// fields stands.
    pub(crate) fn begin(&self, fields: bool) {
        self.unchecked.borrow_mut().clear();
        self.refused.set(false);
        self.lambdas.borrow_mut().clear();
        self.inferred.borrow_mut().clear();
        self.given.borrow_mut().clear();
        self.waited.set(false);
        self.shared.set(false);
        self.compared.borrow_mut().clear();
        self.end();
        if fields {
            self.fields.set(false);
        }
    }

    /// The last check begins, for what was noted, after `first`.
    fn start(&self, first: &Diagnostic) {
        let inferred = self.inferred.borrow();
        let explain = inferred.iter().filter(|noted| noted.explains(first));
        (self.lambdas.borrow_mut()).extend(explain.map(|noted| noted.lambda));
        self.on.set(true);
        let others = self.refused.get() || self.fields.get() || !self.lambdas.borrow().is_empty();
        self.for_waiting.set(!others);
    }

    /// The last check, if there was one, is over.
    fn end(&self) {
        self.on.set(false);
        self.for_waiting.set(false);
        self.for_shared.set(false);
        self.for_compared.set(false);
        self.asking.set(false);
    }

    /// Whether no type is to be left unchecked.
    pub(crate) fn finishes(&self) -> bool {
        note_as(Rule::LastFinishes, self.on.get());
        self.on.get() && self.refused.get()
    }

    /// The values of [`Rule::LastLambdas`] to [`Rule::LastCompared`].
    pub(crate) fn as_rules(&self) -> [u64; 6] {
        let on = self.on.get();
        let lambdas = match self.is_for_lambdas() {
            true => 1 + self.lambdas.borrow().len() as u64,
            false => 0,
        };
        [
            lambdas,
            (on && self.refused.get()).into(),
            u64::from(on) * 2 + u64::from(self.fields.get()),
            u64::from(self.for_waiting.get()) * 2 + u64::from(self.asking.get()),
            self.for_shared.get().into(),
            self.for_compared.get().into(),
        ]
    }

    /// Whether the `match` or `cases` at `at`, whose type can't be checked yet
    /// for something unfinished, is to fail for it; else that is noted.
    pub(crate) fn stops(&self, at: Span) -> bool {
        note_as(Rule::LastFinishes, self.on.get());
        if self.on.get() {
            return self.refused.get();
        }
        let mut unchecked = self.unchecked.borrow_mut();
        if !unchecked.contains(&at) {
            unchecked.push(at);
        }
        false
    }

    /// Notes that the type of the `match` or `cases` at `at` was refused once
    /// it was lifted.
    pub(crate) fn note_refused(&self, at: Span) {
        if !self.on.get() && self.unchecked.borrow().contains(&at) {
            self.refused.set(true);
        }
    }

    /// Whether a scrutinee found with fields taken, which only its equation
    /// reaches, is to be used; else that is noted.
    pub(crate) fn uses_fields(&self) -> bool {
        note_as(Rule::LastFields, self.on.get());
        if !self.on.get() {
            self.fields.set(true);
        }
        self.on.get()
    }

    /// Notes a lambda that is to have more of its type known in the last check.
    pub(crate) fn note_lambda(&self, at: Span) {
        self.lambdas.borrow_mut().insert(at);
    }

    /// Notes a tuple's part with a lambda in it, whose type was taken from
    /// itself.
    pub(crate) fn note_part(&self, part: Span) {
        self.inferred.borrow_mut().insert(Inferred {
            whole: part,
            lambda: part,
            inside: false,
        });
    }

    /// The same for `left`, the left side of the `++` at `whole`.
    pub(crate) fn note_left(&self, whole: Span, left: Span) {
        self.inferred.borrow_mut().insert(Inferred {
            whole,
            lambda: left,
            inside: true,
        });
    }

    /// Notes that the applied lambda at `at`, its arguments included, failed
    /// with `error` where their types were known.
    pub(crate) fn note_given(&self, at: Span, error: &Diagnostic) {
        let mut given = self.given.borrow_mut();
        given.retain(|(noted, _)| *noted != at);
        given.push((at, error.clone()));
    }

    /// The error to tell for `error`, which ended the check: where that is in
    /// an applied lambda and shows that a type isn't known, the one that the
    /// lambda gave with its arguments' types known. Only the words: the kind
    /// stays.
    pub(crate) fn told_for(&self, error: Diagnostic) -> Diagnostic {
        let unknown = error.shows_unknown() || error.has_type_unknown();
        let Some(at) = error.primary_span().filter(|_| unknown) else {
            return error;
        };
        let given = self.given.borrow();
        let inner = (given.iter().filter(|(applied, _)| within(*applied, at)))
            .min_by_key(|(applied, _)| applied.end - applied.start);
        match inner {
            Some((_, telling)) => {
                crate::trace::error_replaced(telling, &error);
                telling.clone().with_kind(error.kind)
            }
            None => error,
        }
    }

    /// Whether `second`, the last check's error, is in a tuple's part, or a
    /// `++`, whose type, taken from a lambda in it, may have given `first`, the
    /// error before: the last check knew the type expected of it.
    fn says_better(&self, first: &Diagnostic, second: &Diagnostic) -> bool {
        !undo::fatal(second)
            && second.primary_span().is_some_and(|at| {
                (self.inferred.borrow().iter())
                    .any(|noted| noted.explains(first) && within(noted.whole, at))
            })
    }

    /// Whether something was noted for the last check of a body that failed
    /// with `first`, not only for the one after it.
    fn notes_for_last(&self, first: &Diagnostic) -> bool {
        self.refused.get()
            || self.fields.get()
            || !self.lambdas.borrow().is_empty()
            || (self.inferred.borrow().iter()).any(|noted| noted.explains(first))
            || self.waited.get()
    }

    /// Whether this is the last check, made only for lambdas.
    fn for_lambdas(&self) -> bool {
        note_as(Rule::LastLambdas, self.is_for_lambdas());
        self.is_for_lambdas()
    }

    fn is_for_lambdas(&self) -> bool {
        self.on.get()
            && !self.refused.get()
            && !self.fields.get()
            && !self.for_waiting.get()
            && !self.for_shared.get()
            && !self.for_compared.get()
    }

    /// Whether a `match` that still waits, with nothing left to say what for,
    /// asks its alternatives; else that is noted.
    pub(crate) fn asks_alternatives(&self) -> bool {
        note_as(Rule::LastWaiting, self.for_waiting.get());
        if !self.on.get() {
            self.waited.set(true);
        }
        self.for_waiting.get()
    }

    /// Whether two types that differ only in what an unknown is applied to are
    /// compared once it is known; else that is noted.
    pub(crate) fn waits_for_shared(&self) -> bool {
        note_as(Rule::LastShared, self.for_shared.get());
        if !self.for_shared.get() {
            self.shared.set(true);
        }
        self.for_shared.get()
    }

    /// Whether a comparison that would fail, or wait, is made by the arguments of
    /// the two calls as they are written.
    #[track_caller]
    pub(crate) fn by_arguments(&self) -> bool {
        // Noted for sure where a comparison made so says something.
        could(Rule::LastCompared);
        self.for_compared.get()
    }

    /// Notes that the comparison at `at`, with an argument written `_` in it,
    /// failed or waits.
    pub(crate) fn note_compared(&self, at: Span) {
        if !self.on.get() {
            self.compared.borrow_mut().insert(at);
        }
    }

    /// Whether `error` is that such a comparison failed.
    fn explains_compared(&self, error: &Diagnostic) -> bool {
        let compared = self.compared.borrow();
        (error.primary_span()).is_some_and(|at| compared.contains(&at))
    }

    /// `ask`, which asks a `match`'s alternatives.
    pub(crate) fn asking<T>(&self, ask: impl FnOnce() -> T) -> T {
        let around = self.asking.replace(true);
        let said = ask();
        self.asking.set(around);
        said
    }

    /// Whether a `match`'s alternatives are being asked, so that its choices
    /// are made with an unknown in them, and undone.
    pub(crate) fn is_asking(&self) -> bool {
        note_as(Rule::LastWaiting, self.asking.get());
        self.asking.get()
    }

    /// Whether an unknown that pruning made in the place of a proposition, met by
    /// the lambda or the pattern at `at`, is taken for one; else that is noted.
    pub(crate) fn takes_pruned(&self, at: Span) -> bool {
        if !self.on.get() {
            self.note_lambda(at);
        }
        self.for_lambdas()
    }

    /// Whether the lambda at `at`, an argument whose type has unknowns, waits
    /// for the arguments after it: what was noted is it or in it. The outermost
    /// waits first, so that one after another they have their types at once.
    pub(crate) fn waits(&self, at: Span) -> bool {
        self.for_lambdas()
            && (self.lambdas.borrow().iter()).any(|noted| crate::lift::within(at, *noted))
    }

    /// Whether a lambda that failed in place, not noted before, is to wait
    /// after all: an earlier check may have ended before it came to it.
    pub(crate) fn may_wait(&self) -> bool {
        self.for_lambdas()
    }

    /// Whether a call takes the arguments of its abilities from the row of its
    /// place before its own arguments are checked.
    pub(crate) fn rows_first(&self) -> bool {
        self.for_lambdas()
    }

    /// Whether a lambda applied where it is written takes its parameters' types
    /// from all its arguments.
    pub(crate) fn arguments_first(&self) -> bool {
        self.for_lambdas()
    }

    /// Whether that is noted, and not to be used in this check.
    pub(crate) fn noted_fields(&self) -> bool {
        note_as(Rule::LastFields, self.on.get());
        self.fields.get() && !self.on.get()
    }
}

impl Elaborator {
    /// Whether the body that failed with `first` for good is to be checked once
    /// more ([the module](self)).
    pub(crate) fn has_last_check(&self, first: &Diagnostic) -> bool {
        let noted = &self.decl.last_check;
        (noted.notes_for_last(first) || noted.shared.get() || noted.explains_compared(first))
            && !undo::fatal(first)
            && !first.is_certain()
            && !self.only_waits(first)
            // [`Elaborator::cases_followed`]'s.
            && first.kind != Kind::CasesBudget
            && self.goals.borrow().pending.is_empty()
    }

    /// What `attempt`, the check of a body once more, gives with what was only
    /// noted; `first`, the error of the check before, if that fails too.
    pub(crate) fn checked_last<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl Fn(&mut Self) -> Result<T>,
    ) -> Result<T> {
        // The check before may have ended somewhere else.
        let compared = self.decl.last_check.explains_compared(&first);
        let mut first = first;
        if self.decl.last_check.notes_for_last(&first) {
            match self.checked_as_noted(first, at_start, start.clone(), &attempt) {
                Err(e) if !undo::fatal(&e) => first = e,
                checked => return checked,
            }
        }
        if self.decl.last_check.shared.get() {
            self.decl.last_check.for_shared.set(true);
            match self.checked_for(first, at_start, start.clone(), &attempt) {
                Err(e) if !undo::fatal(&e) => first = e,
                checked => return checked,
            }
        }
        if compared {
            self.decl.last_check.for_compared.set(true);
            return self.checked_for(first, at_start, start, attempt);
        }
        Err(first)
    }

    /// A check after the last, for the one thing whose flag has been set.
    fn checked_for<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.decl.last_check.on.set(true);
        let limits = self.last_check_limits(at_start);
        let site = retries::Site::LastCheck;
        let again = self.check_again(first, at_start, start, limits, site, attempt);
        self.decl.last_check.end();
        again
    }

    /// The limits of a last check that has no more steps than the check before
    /// took, or [`LEAST`].
    fn last_check_limits(&self, at_start: &BodyBefore) -> stitchwort_core::Limits {
        let budget = &self.kernel.machine.budget;
        let mut limits = budget.limits();
        let took = budget.total_work().saturating_sub(at_start.work);
        limits.work = limits.work.min(took.max(LEAST));
        limits
    }

    /// The last check, with all but what [`LastCheck::waits_for_shared`] and
    /// [`LastCheck::note_compared`] note.
    fn checked_as_noted<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.decl.last_check.start(&first);
        let limited = self.decl.last_check.for_lambdas() || self.decl.last_check.for_waiting.get();
        let limits = match limited {
            true => self.last_check_limits(at_start),
            false => self.kernel.machine.budget.limits(),
        };
        let site = retries::Site::LastCheck;
        let mut second = None;
        let again = self.check_again(first, at_start, start, limits, site, |e| {
            if e.decl.last_check.fields.get() {
                e.decl.cases_followed.take_fields_again();
            }
            let checked = attempt(e);
            second = checked.as_ref().err().cloned();
            checked
        });
        let again = again.map_err(|mut first| match second {
            // Only the words: what comes next goes by the first's kind.
            Some(mut second) if self.decl.last_check.says_better(&first, &second) => {
                second.take_beside();
                (second.with_kind(first.kind)).with_beside(first.take_beside())
            }
            _ => first,
        });
        self.no_more_fields();
        // Nor for the checks made for the first error's message.
        self.decl.last_check.end();
        again
    }
}
