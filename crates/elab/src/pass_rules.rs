//! The rules that two checks of one body may differ in, and which of them a
//! part of it went by (SW-9353, docs/proposals/refusal-cost-design.md §7).
//!
//! A body that fails is checked again, whole, under other rules
//! (`Elaborator::with_local_retries`, [`crate::retries`], "How many whole
//! checks"). A part that failed fails again in such a check if nothing it read
//! is another: what it is asked and what is around it ([`crate::known_arms`]),
//! and of these rules those it read. What can be one way or the other and
//! came out the same for it, a call with no type argument to settle say, isn't
//! read.
//!
//! The functions that read a rule note it ([`note`]), on this thread, and it
//! isn't undone with the part. For the count of [`crate::known_parts`] only:
//! that no other code reads one hasn't been shown.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use crate::check::Ctx;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Rule {
    /// `Decl::settling`.
    Settling,
    /// `Decl::variable_propagation`.
    Variables,
    /// `Decl::settle_propositions`.
    Propositions,
    /// Which of the two checks it is ([`crate::further`]).
    Further,
    /// Whether it is a second check made for
    /// [`crate::further::Checks::allowed_alone`] only.
    Alone,
    /// Whether a call that can't be judged was met ([`crate::further`]).
    Unjudged,
    /// What the last checks do ([`crate::last_check`]).
    LastLambdas,
    LastFinishes,
    LastFields,
    LastWaiting,
    LastShared,
    LastCompared,
    /// Which `cases` follow the program, and without which facts
    /// ([`crate::cases_followed`]).
    Follows,
    Looks,
    Fields,
    /// The helpers admitted early, and how they are used (`Decl::preadmitted`).
    Helpers,
    /// The facts that may be built (`Decl::builds`).
    Builds,
}

pub(crate) const RULES: usize = 17;

pub(crate) const NAMES: [&str; RULES] = [
    "settling",
    "variables",
    "propositions",
    "further",
    "alone",
    "unjudged",
    "last_lambdas",
    "last_finishes",
    "last_fields",
    "last_waiting",
    "last_shared",
    "last_compared",
    "follows",
    "looks",
    "fields",
    "helpers",
    "builds",
];

/// A set of [`Rule`]s.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct Read(u32);

impl Read {
    pub(crate) fn has(self, rule: usize) -> bool {
        self.0 & (1 << rule) != 0
    }

    /// What either read.
    pub(crate) fn with(self, other: Read) -> Read {
        Read(self.0 | other.0)
    }

    /// Without the rules whose notes don't say whether they made a difference.
    pub(crate) fn decided(self) -> Read {
        let not = [Rule::Helpers, Rule::Builds, Rule::Unjudged];
        Read(
            not.iter()
                .fold(self.0, |read, &rule| read & !(1 << rule as u32)),
        )
    }
}

/// A moment, for [`since`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct Mark(u64);

thread_local! {
    static CLOCK: Cell<u64> = const { Cell::new(0) };
    /// When each rule was last read.
    static LAST: [Cell<u64>; RULES] = const { [const { Cell::new(0) }; RULES] };
    static SURE: [Cell<u64>; RULES] = const { [const { Cell::new(0) }; RULES] };
    static SITES: RefCell<BTreeMap<(usize, &'static std::panic::Location<'static>), u64>> =
        const { RefCell::new(BTreeMap::new()) };
    /// How many attempts at a body began.
    static PASS: Cell<u64> = const { Cell::new(0) };
}

/// Notes that what is checked now went by `rule`.
#[inline]
#[track_caller]
pub(crate) fn note(rule: Rule) {
    SURE.with(|sure| sure[rule as usize].set(CLOCK.get()));
    could(rule);
}

/// [`note`] where `sure`, else [`could`].
#[track_caller]
pub(crate) fn note_as(rule: Rule, sure: bool) {
    match sure {
        true => note(rule),
        false => could(rule),
    }
}

/// What was read since `mark` and made a difference.
pub(crate) fn sure_since(mark: Mark) -> Read {
    SURE.with(|sure| read_since(sure, mark))
}

/// Notes that what is checked now read `rule`, which changed nothing as it is,
/// but may where it is another: whether it does isn't known, for the count.
#[track_caller]
pub(crate) fn could(rule: Rule) {
    LAST.with(|last| last[rule as usize].set(CLOCK.get()));
    if crate::known_parts::on() {
        let at = (rule as usize, std::panic::Location::caller());
        SITES.with_borrow_mut(|sites| sites.insert(at, CLOCK.get()));
    }
}

/// Where in this compiler each rule was noted since `mark`, for the count.
pub(crate) fn sites_since(mark: Mark) -> Vec<String> {
    SITES.with_borrow(|sites| {
        (sites.iter().filter(|(_, at)| **at >= mark.0))
            .map(|((rule, place), _)| format!("{}@{}:{}", NAMES[*rule], place.file(), place.line()))
            .collect()
    })
}

/// Notes all of `read`: what something known, and so not checked, went by.
pub(crate) fn note_all(read: Read) {
    LAST.with(|last| {
        for (rule, at) in last.iter().enumerate() {
            if read.has(rule) {
                at.set(CLOCK.get());
            }
        }
    });
}

pub(crate) fn mark() -> Mark {
    CLOCK.set(CLOCK.get() + 1);
    Mark(CLOCK.get())
}

/// What was read since `mark`.
pub(crate) fn since(mark: Mark) -> Read {
    LAST.with(|last| read_since(last, mark))
}

fn read_since(last: &[Cell<u64>; RULES], mark: Mark) -> Read {
    let read = |(rule, at): (usize, &Cell<u64>)| u32::from(at.get() >= mark.0) << rule;
    Read(last.iter().enumerate().map(read).sum())
}

/// An attempt at a body begins.
pub(crate) fn begin_pass() {
    PASS.set(PASS.get() + 1);
}

/// What each rule is in this check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Rules([u64; RULES]);

impl Rules {
    pub(crate) fn now(cx: &Ctx) -> Rules {
        let decl = &cx.e.decl;
        let mut rules = [0; RULES];
        rules[Rule::Settling as usize] = decl.settling.get().into();
        rules[Rule::Variables as usize] = decl.variable_propagation.get().into();
        rules[Rule::Propositions as usize] = decl.settle_propositions.get().into();
        let further = decl.further.as_rules();
        rules[Rule::Further as usize..][..further.len()].copy_from_slice(&further);
        let last = decl.last_check.as_rules();
        rules[Rule::LastLambdas as usize..][..last.len()].copy_from_slice(&last);
        let followed = decl.cases_followed.as_rules();
        rules[Rule::Follows as usize..][..followed.len()].copy_from_slice(&followed);
        // Two attempts with helpers are taken to have others.
        rules[Rule::Helpers as usize] = match decl.preadmitted.borrow().changes_nothing() {
            true => 0,
            false => PASS.get(),
        };
        rules[Rule::Builds as usize] = match decl.builds.borrow().allowed.is_empty() {
            true => 0,
            false => PASS.get(),
        };
        Rules(rules)
    }

    /// The names of those `read` that `now` has another value of.
    pub(crate) fn differing(&self, read: Read, now: &Rules) -> Vec<&'static str> {
        (0..RULES)
            .filter(|&r| read.has(r) && self.0[r] != now.0[r])
            .map(|r| NAMES[r])
            .collect()
    }

    /// Whether a part that `read` these, `but` aside, goes the same way by
    /// `now`.
    pub(crate) fn same_for(&self, read: Read, but: Option<usize>, now: &Rules) -> bool {
        (0..RULES).all(|r| Some(r) == but || !read.has(r) || self.0[r] == now.0[r])
    }
}
