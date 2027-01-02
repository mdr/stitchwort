//! `cases` and `cases then t` (docs/syntax.md, "cases"; docs/proposals/simp.md
//! §5): a proof by case splitting on what the goal, and the hypotheses that
//! say "this is a constructor", are stuck on.
//!
//! ```text
//! cases             -- split until each case is closed automatically
//! cases then t      -- and try `t` in each case
//! cases x, y then t -- split only `x` and `y` (and their fields)
//! ```
//!
//! At each case (a *node*), the closers are tried, cheapest first (§5.4):
//!
//! 1. **computation**: the goal is an equation whose sides compute to the
//!    same thing (`byComputing`);
//! 2. **contradiction**: a hypothesis is an equation between different
//!    constructors (`False = True`), refuted by `J` along it into a family
//!    that is `Unit` at one constructor and `Void` at the other; or `e =
//!    True` beside `e = False` for the same Bool `e`, stuck or not
//!    ([`bool_clash`]);
//! 3. **taking an equation apart**: a hypothesis `C a = C b` adds `a = b`
//!    (by `J` along it with a projection), and the node starts again;
//! 4. **a hypothesis** of exactly the goal's type, or a part of one: a
//!    side of a conjunction, or what a test fact reads as
//!    (docs/proposals/bool-as-proposition.md §9: `(a && b) = True` as `a ∧
//!    b`), taken apart in turn; past the bounds of taking them apart, a
//!    side of a `&&` reached through `&&`s only ([`auto::AndSides`], SW-4485);
//! 5. **`t`**, for `cases then t`, elaborated in the case;
//! 6. **a conjunction or a record of proofs** whose parts each close by 1
//!    or 4, or are such conjunctions or records in turn: the pair (or
//!    record) of their proofs ([`by_parts`], SW-4472, SW-4485);
//! 7. **`arithmetic`**, only where nothing is left to split (D1319).
//!
//! A `cases` that fails with a variable in scope whose type is data with
//! no constructors makes a last try ([`cases_start`]), in which such a
//! variable closes a case whose goal is a proposition, after the closers
//! above ([`no_values`], SW-7740). One that took a stuck call of
//! computation type apart as data (`Done` and `Call`) then makes another,
//! which also splits what the call tests inside first ([`Finder::chain`],
//! SW-7731). One that split inside a value that a program in the goal tests
//! then makes one that splits such a value whole ([`Reads`], SW-8396). Where
//! all of these fail on a goal that waits for a call of a function sealed
//! here, such as a transaction, and the function's home says what every such
//! call is, they are made again, and go past such calls by that
//! ([`through_seal`], SW-8487). Where they fail and a case was too large to
//! write out in full, as every case is of a handler that hashes a token, a
//! last one splits such cases too ([`large_try`], SW-8535).
//!
//! Between 5 and the splits, an equation 3 added with a variable side, `x =
//! t`, puts `t` in place of `x` in the goal and the hypotheses, and the node
//! starts again ([`substitute`], SW-3344).
//!
//! If none closes it, a hypothesis `h: P → Q` whose premise holds in the
//! case (an equation whose sides compute to the same thing, such as `b =
//! True → fact` once `b` is split, or a hypothesis of type `P`) adds `Q`,
//! and the case starts again (SW-948, [`apply_guarded`]).
//!
//! Where a case would go on to split, a hypothesis that equates two
//! different numbers once it computes (`made: 200 = 201`) closes it by
//! `arithmetic` first ([`false_number_equation`], SW-7981): the splits
//! follow what is stuck, which such a case may have no end of.
//!
//! There too, a hypothesis that equates two different literals, texts or
//! constructors of them, closes it ([`by_different_literals`], SW-8178).
//!
//! There too, a hypothesis that says what constructor a stuck value is
//! closes the case beside an equation that mentions the value and, with the
//! constructor put in, equates different constructors (`x = Some v` beside
//! `x.isNone = True`; [`by_known_value`], SW-8050).
//!
//! In the first try ([`Run::or_first`], SW-4472), a hypothesis `A ∨ B`,
//! neither side known, is then split into a case with `A` and one with `B`,
//! each a fact [`substitute`] may use ([`split_disjunction`]). A first try
//! that split one and failed is followed by the same try without it, which
//! is `cases` as it was before, so what that proved still checks.
//!
//! If nothing is added, `cases` finds an *atom* (§5.2): following what the
//! goal is stuck on inwards (a definition's case tree, run on its arguments,
//! stops at a `case` on a stuck value; that value may itself be a stuck call,
//! and so on), the innermost value whose type is *splittable* (data with two
//! or more constructors, not recursive, not an indexed family, not a
//! proposition). A one-constructor type (a record) is split only when
//! nothing else is stuck. The goal is searched first, then the hypotheses
//! that are an equation between a constructor and a stuck term (D1318),
//! latest first; only if none of them has an atom, what a fact waits for:
//! a hypothesis whose own type is a stuck proposition (`Connects shape
//! d`), or an equation with no constructor side (`d.opposite = d`, which
//! splits `d`) ([`Finder::waited_for`], SW-6708). Unfolding doesn't make a new atom: the atom is the value
//! the case tree tested, so `Float.isNaN x`, not its body.
//!
//! Before that, a survey of the same chains (SW-939): when two or more of
//! them, each with an atom on it, end at the same value of a recursive type
//! other than `Nat`, with nothing but recursive types between their last
//! atom and it (`List.get t 0 = List.head t`, both waiting for `t`), that
//! value is split first, so they compute together; splitting their atoms
//! one by one would make cases that can't happen (one `None`, the other
//! `Some`). Only once: a field of an earlier split of its type (`xs` after
//! `t = Cons x xs`) isn't split again, so `cases` never does induction by
//! itself ([`Finder::shared`]).
//!
//! An `Int` `==` that something outside tests (`if x + 1 == y then …`) is
//! split as the `Bool` it is, not through `Int.decEq` into the `Int`'s
//! constructors ([`number_equality`]).
//!
//! `Int`'s own arithmetic (`-x`, `+`, `-`, `*`, `/`, `%`, `<=`, `<`, and
//! `Int.subNatNat`, which they compute through) is as far in as the search
//! goes (SW-937): what its case trees test (`OfNat`/`NegSucc` of an
//! operand, `Int.subNatNatFrom …`) is never an atom, and a call of it is one
//! only when a definition outside it tests the call (a program's own `match`
//! on `a + b`). `arithmetic` and `algebra` reason about the arithmetic instead. An
//! `Int` variable is still split as a fallback (below), which
//! `aimedDepthAfter` in AoC 2021 day 2 needs.
//!
//! The split is the generated `match` that `match e: atom with` writes
//! (`matching::generalised_split`, lifted as `owner.%matchN`), one
//! alternative per constructor, the equation bound as `%caseN`, and each
//! alternative's body is this `cases` again: so the proof is ordinary
//! `match`es and the closers' terms, and the kernel checks it as such.
//!
//! A case still open then is tried by its goal's decision procedure, as
//! `auto` finds and runs one (docs/proposals/decide.md §6.1.2): a test that
//! computes to `True` closes it with `auto`'s term, `d.sound byComputing`; `False` doesn't fail
//! it, since its hypotheses may still contradict each other.
//!
//! A case still open then, whose goal is a `Π`, has the goal's leading
//! binders introduced, and starts again under them (docs/proposals/decide.md
//! §6.1.1): `theorem t: (x: Bool) → P x := cases` is the proof `x => cases`.
//! This comes after the closers, so a `Π` goal they prove whole (a
//! hypothesis of that type, `arithmetic` on `P → Void`, `t`) keeps that proof.
//! A try that ran out having met such a goal is followed by one that goes
//! under its binders before it splits anything ([`binders_try`], SW-8601).
//!
//! A case still open then, not a `Π`, is closed if applying an implication
//! once to a hypothesis, or a part of one, that is its premise (a plain
//! proposition too, and each premise in turn while they hold) lets a closer
//! that doesn't split close it ([`apply_to_part`], SW-4472, SW-4485);
//! otherwise nothing is added.
//!
//! A case still open then, not a `Π`, has the *last resort* split, if any
//! ([`Finder::last_resort_atom`], SW-3752): on the first chain that has one,
//! the goal's before the hypotheses', the innermost value that `cases`
//! doesn't otherwise split: a number a `NumCase` compares with numbers,
//! split into those numbers and the rest (where the number is apart from
//! them, docs/core.md, so the `NumCase` takes its default); or a value of a
//! recursive type other than `Nat`, split into its constructors, unless it
//! is a field of an earlier split of its type, or what a program does after
//! answers that there can't be ([`Finder::runs_on_from_nothing`], SW-7901). Or an atom split already
//! that a later split exposed again, split once more.
//!
//! A case still open then, not a `Π`, is split anyway, as a *fallback*
//! (§6.1.3): of the variables the goal mentions, as computed, that are
//! splittable and not known in this case, the one with the fewest
//! constructors (a record's 1, `Bool`'s 2), ties to the latest bound. That
//! is what proves `key ∈ keys`, a disjunction of equations not stuck on
//! `key`. Its splits are marked "(fallback)" in the diagnostics.
//!
//! A `cases` that fails tries once more ([`Run::thrifty`]): the
//! hypotheses and their parts first (records and the last resort's splits
//! too), then the last resort's splits of the goal, then its atoms; with
//! `arithmetic` tried before every split, and [`THRIFTY_CASES`] cases. In a
//! case still open after its fallback, it splits what an earlier split's
//! own equation is still stuck on ([`Finder::under_split`], SW-4226): the
//! search takes a native comparison (`5 <= level tok`) whole, so once it is
//! split, `tok` under it is split too. The first try's proofs are
//! unchanged.
//!
//! A first try that takes long, or runs out, stops for a *near try*, which
//! splits what the goal waits for and then only what the facts about the
//! goal's own variables do ([`near`], SW-9357,
//! docs/proposals/cases-order.md). It too has few steps, and where it fails the
//! tries are made as if it had not been.
//!
//! Where the first try would split what is left of an unknown program as data
//! a second time on the way to one case, the last try that looks inside calls
//! is made at once, in few steps; if it fails, the tries are made as if it had
//! not been, the first from the start ([`inside_early`], SW-8870).
//!
//! `cases x, y then t` (SW-4474, D3709) takes the choice of splits from
//! the search and gives it to the proof ([`named_target`], [`named_rest`]):
//! in each case, after closers 1 to 4, the first named value not yet split
//! is split (data into its constructors, an `∨` into its sides, and a side
//! that is an `∨` in turn); once all are, `t` and the steps that don't split
//! run as above, and where the case is still open a field of a named split
//! is split, the one the goal is stuck on first, then the others the case
//! mentions (not a field of a recursive type). Nothing else is split: no
//! atom, last resort or fallback, and there is one try, not three.
//!
//! A named value is classified when its turn comes, not before the first
//! split: `cases shape, connects` splits `shape`, and `connects: Connects
//! shape d`, now an `∨`, after it ([`named_kind`], [`stranded_target`]). One
//! whose type mentions no other named value, and isn't splittable, is
//! refused at once; one that mentions one and never becomes splittable gives
//! that error in the case nothing else closes.
//!
//! In `t`, each named value split on the way is a local definition of what
//! the case says it is ([`named_aliases`]), as the goal has it. There, a
//! hypothesis as written that equates a variable with a
//! constructor form (`kind = Minus`) is used by [`substitute`] as a fact
//! `cases` added would be.
//!
//! A case nothing closes, with nothing left to split, is closed if a
//! hypothesis with no variables is one its decision procedure says is false
//! ([`decided_false`], SW-6748); only there, so no proof `cases` gave before
//! changes, and a proof that splits a lot pays nothing for it. Then, there
//! too, a hypothesis `∃ x => P x`, or one inside a hypothesis's `∧`, is
//! opened: a witness, `P x` and its `∧`'s sides as facts, which
//! [`substitute`] may use, and the case starts again ([`open_exists`]).
//! Then, there too, the goal's shape
//! ([`goal_sides`], SW-6760): an `∨` is proved by a side that a closer
//! that doesn't split proves, left first; an `↔` by its two directions,
//! each this `cases` again under its premise, sharing the budget.
//!
//! A case nothing closes, with nothing left to split, is `E-CASES`, showing
//! the path of choices to it and the hypotheses in scope (only the latest
//! copy of each, as generalising copies them). More than [`CASES`] cases, or
//! more than [`STEPS`] evaluation steps, is `E-CASES-BUDGET`. A `cases`
//! that failed is asked again by whatever elaborates the proof around it
//! another way; asked the same, it gives what it gave ([`cases_failed`]). Which
//! of its tries' errors is reported is [`crate::cases_says`]'s choice.

use num_bigint::BigUint;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use stitchwort_core::Ev;
use stitchwort_core::ProofMark;

use stitchwort_core::collections::HashMap;
use stitchwort_core::globals::State;
use stitchwort_core::registry::Builtin;
use stitchwort_core::term::Branch;
use stitchwort_core::value::{
    Elim, Head, alike_values, body_seen, conv, eval, force, force_solved, is_folded, quote_at_most,
    quote_folded_at_most, quote_or_proofs_as_written_at_most, same_value, unfold_folded,
    unfold_once,
};
use stitchwort_core::{DataId, DefId, Icit, Name, Sort, Term, Value};
use stitchwort_syntax::ast::{self, Alt, Expr, Pattern};
use stitchwort_syntax::{CasesFailure, Diagnostic, Kind, Span};

use crate::auto::Marks;
use crate::case_path::CasePath;
use crate::cases_failed::{self, Asked, Found};
use crate::cases_says::{ByVariable, Failures, Proof, settled};
use crate::check::{Ctx, Result, builtin_ctor, builtin_data, builtin_def};
use crate::guess;
use crate::matching::ToSplit;
use crate::met::Met;
use crate::seals::{Bound, Law, Said};
use crate::spared_facts::Spares;
use crate::trace::case_phase;
use crate::unread::{Against, Named, read_fact, same_fact, says};

mod near;
mod refuted;

/// The most cases one `cases` makes (§5.8): the largest tree the motivating
/// proofs need has 12.
pub(crate) const CASES: usize = 64;

/// The most cases the second try makes ([`Run::thrifty`]), which only a
/// `cases` that ran out of [`CASES`] gets to: inverting a hypothesis about a
/// function of nine guarded arms over character ranges (`lexemeStart … =
/// Some WordLexeme`) takes about a hundred, every one of them needed.
const THRIFTY_CASES: usize = 4 * CASES;

/// The most evaluation steps one try of a `cases` takes, its closers and
/// splits together; past them there is no second try. A case whose goal
/// holds a large computation stuck on a variable (a level's whole 20 by 66
/// terrain, each cell waiting for the level) costs millions of steps to
/// search and to split, so the [`CASES`]-case budget alone let a wrong
/// proof run for over 15 minutes (SW-3846). The most any `cases` in the
/// toy formatter's proofs, the roguelike's and the `cases` examples took
/// was 5.6 million (17 Nov 2026). Most of a search's time isn't counted
/// as steps (reading values back, comparing them), so these 20 million
/// take a few seconds.
const STEPS: u64 = 20_000_000;

/// [`STEPS`], or the part of them that a run in fewer or more has
/// ([`crate::cases_says::of_one_try`]).
fn most_steps() -> u64 {
    crate::cases_says::of_one_try(STEPS)
}

/// The prefix of the names the split equations are bound to: not one a
/// program can write.
const EQUATION: &str = "%case";

/// The last tries of a `cases` ([`cases_start`]), each made only after
/// those before it failed, so that what they prove they prove as before.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Last {
    /// One of the usual tries.
    No,
    /// A case with a variable of an empty type in scope is closed by it
    /// ([`no_values`], SW-7740).
    Closing,
    /// That, and a stuck call of computation type is split as data only
    /// when nothing it is stuck on inside can be, records and the last
    /// resort's splits included ([`Finder::chain`], SW-7731). Not the only
    /// last try: a long text pattern inside takes more cases than the call.
    Inside,
    /// A hypothesis as the proof has it, `h: n = 1`, eliminates its variable,
    /// as one that a split added does ([`substitute`], SW-9259). The usual
    /// tries leave it to the closers that read it.
    Written,
}

/// How a try splits what a running program waits for (SW-8396): the value a
/// `match` in the program tests, such as what a read of a database gave.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// As everything else is, by what it is stuck on inside.
    Inside,
    /// The value itself, once, as the program tests it.
    Whole,
}

/// What a try does of its own accord, and a `cases` inside its `t` too.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Manner {
    reads: Reads,
    seals: Seals,
    /// Whether a case whose goal and hypotheses are too large to write out in
    /// full is split all the same, in what they compute to but for the calls
    /// that can't hold what is split ([`split_large`], SW-8535).
    large: bool,
    /// Whether a case whose goal is a `Π` goes under its binders before
    /// anything is split ([`binders_try`], SW-8601), and not only once
    /// nothing is left to split.
    binders: bool,
    /// Whether a value that a fact has in a long range is split before the
    /// range's numbers are ([`ranges_try`], SW-8772).
    ranges: bool,
    /// Whether only what is near the goal is split ([`near`], SW-9357).
    near: Near,
    /// Which facts that cost too much to read or to write out are left out
    /// ([`crate::spared_facts`], SW-7939).
    spares: Spares,
}

/// Whether a try follows only what is near the goal ([`near`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Near {
    /// It follows every fact.
    No,
    /// It follows every fact, and stops after [`near::CUT`] steps for a near
    /// try to be made.
    Cut,
    /// It is the near try.
    Only,
}

/// What a try does in a case that waits for a call of a definition sealed
/// here, where the definition's home says of every such call what it is
/// (SW-8487).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Seals {
    /// Takes the call apart as it does any other, but stops [`BRIEFLY`] after
    /// it first takes the program that waits for one apart as data: from
    /// outside, a transaction may do anything, so its cases have no end.
    Briefly,
    /// Takes it apart for as long as any other.
    InFull,
    /// Rewrites the case with what the call is ([`through_seal`]).
    Past,
}

/// The evaluation steps of [`Seals::Briefly`].
const BRIEFLY: u64 = 1_000_000;

impl Manner {
    /// Whether the steps of such a try that fails are taken from those that
    /// an attempt at a body has for them, not from the declaration's
    /// ([`crate::known_arms::KnownArms::whole_left`]).
    fn apart(self) -> bool {
        self.reads == Reads::Whole
            || self.seals == Seals::Past
            || self.binders
            || self.ranges
            || self.near == Near::Only
    }
}

/// The part a try has in looking inside a program's calls early
/// ([`inside_early`], SW-8870).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Early {
    /// None.
    No,
    /// It stops where it would split what is left of an unknown program as
    /// data a second time on the way to one case ([`Run::rests`]).
    Stops,
    /// It is the look inside, with so many steps, few ([`EARLY`]).
    Looks(u64),
}

/// The evaluation steps of [`Early::Looks`]: three times what the proof about
/// a request's reads that it was made for takes.
const EARLY: u64 = 5_000_000;

/// Which way a try of `cases` goes about it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Way {
    /// [`Run::thrifty`].
    thrifty: bool,
    /// [`Run::or_first`].
    or_first: bool,
    last: Last,
    manner: Manner,
    early: Early,
}

impl Way {
    /// A usual try, for tests.
    #[cfg(test)]
    pub(crate) fn usual() -> Way {
        Way {
            thrifty: false,
            or_first: false,
            last: Last::No,
            manner: Manner {
                reads: Reads::Inside,
                seals: Seals::Briefly,
                large: false,
                binders: false,
                ranges: false,
                near: Near::No,
                spares: Spares::None,
            },
            early: Early::No,
        }
    }

    /// Whether a try that fails takes its steps from a pool of so many for
    /// each attempt at a body ([`crate::known_arms::KnownArms::whole_left`]).
    fn pooled(self) -> bool {
        self.manner.apart() || matches!(self.early, Early::Looks(_))
    }

    /// The most steps such a try has.
    fn steps(self) -> u64 {
        match (self.early, self.manner.near) {
            (Early::Looks(steps), _) => steps,
            (_, Near::Cut) => near::CUT,
            (_, Near::Only) => near::STEPS.min(most_steps()),
            (Early::No | Early::Stops, Near::No) => most_steps(),
        }
    }
}

/// What a try that failed met: which others are worth making.
#[derive(Clone, Default)]
pub(crate) struct Wants {
    /// [`Last::Closing`]: a case had a variable of an empty type in scope,
    /// or a step in `t` was left to it ([`left_to_last_try`]).
    closing: Cell<bool>,
    /// [`Last::Inside`]: a stuck call of computation type was split.
    inside: Cell<bool>,
    /// [`Last::Written`]: a case had a hypothesis that eliminates a variable.
    written: Cell<bool>,
    /// [`Reads::Whole`]: a split was made inside a value that a running
    /// program tests.
    whole: Cell<bool>,
    /// [`Seals::Past`]: the definitions sealed here whose calls the first
    /// open case waited for.
    sealed: RefCell<Vec<DefId>>,
    /// [`Seals::InFull`]: a try stopped after [`BRIEFLY`].
    brief: Cell<bool>,
    /// [`Manner::large`]: a case was too large to split, or to decide.
    large: Cell<bool>,
    /// [`Manner::binders`]: a try that ran out had met a case, still open,
    /// whose goal is a `Π`.
    binders: Cell<bool>,
    /// The try stopped for a look inside ([`Early::Stops`]).
    early: Cell<bool>,
    /// [`Manner::ranges`]: a case had a value to split in a long range.
    ranges: Cell<bool>,
    /// The try stopped for a near one ([`Near::Cut`]).
    cut: Cell<bool>,
    /// A case it left open shows that the goal is false ([`refuted`]): no other
    /// try is worth making.
    refuted: Cell<bool>,
    /// The first try left a case open to which no hypothesis that
    /// [`Last::Written`] uses led: that one leaves it open too.
    open_without_written: Cell<bool>,
}

impl Wants {
    fn add(&self, other: &Wants) {
        self.add_later(other);
        for (mine, others) in [
            (&self.closing, &other.closing),
            (&self.inside, &other.inside),
            (&self.written, &other.written),
            (&self.whole, &other.whole),
            (&self.early, &other.early),
            (&self.ranges, &other.ranges),
            (&self.cut, &other.cut),
            (&self.refuted, &other.refuted),
            (&self.open_without_written, &other.open_without_written),
        ] {
            mine.set(mine.get() || others.get());
        }
    }

    /// What `other` met that [`cases_start`]'s later rounds are for: sealed
    /// calls, and cases too large.
    fn add_later(&self, other: &Wants) {
        self.add_sealed(&other.sealed.borrow());
        self.brief.set(self.brief.get() || other.brief.get());
        self.large.set(self.large.get() || other.large.get());
        self.binders.set(self.binders.get() || other.binders.get());
    }

    fn add_sealed(&self, ids: &[DefId]) {
        let mut sealed = self.sealed.borrow_mut();
        for id in ids {
            if !sealed.contains(id) {
                sealed.push(*id);
            }
        }
    }
}

/// What a try of `cases` is doing, for its steps to be counted by.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Doing {
    /// Reading a case's goal and facts: the closers, and the search for
    /// what to split.
    Reading,
    /// Trying `t` in a case.
    Term,
    /// Writing a split's `match`.
    Splitting,
}

/// A case that a `cases` inside another's `t` couldn't close, as an error
/// of the outer one says it.
#[derive(Clone)]
struct OpenPart {
    /// The inner `cases`.
    span: Span,
    /// What it was asked to prove ([`asked_note`]), once the outer one has it.
    asked: Option<String>,
    goal: CasePath,
    /// [`ByVariable::note`], and whether that holds however the case is
    /// split ([`settled`]).
    why: Option<(String, bool)>,
    /// The inner one's splits on the way there.
    path: CasePath,
    /// The outer one's case that `t` was tried in.
    outer: CasePath,
    /// Whether it was closed after all: by another try of the inner one, or in
    /// each case that the outer one split its case into.
    closed: Rc<Cell<bool>>,
}

/// A case's context, kept to show its path once there are steps again.
struct KeptCase {
    env: Vec<Value>,
    types: Vec<Value>,
    names: Vec<Name>,
    goal: Option<(usize, Rc<Term>)>,
}

/// One `cases`, while its cases are checked.
pub(crate) struct Run {
    /// The `cases` whose `t` this one is in, if any.
    outer: Option<Rc<Run>>,
    /// How it splits what a running program tests, and whether it goes on
    /// past a sealed call.
    manner: Manner,
    /// The facts it leaves out, if [`Manner::spares`].
    spared: crate::spared_facts::SparedFacts,
    /// What the home of each sealed definition met says of it, if this try
    /// goes by that ([`through_seal`]): `None` for one it can't go past.
    laws: RefCell<Vec<(DefId, Option<Law>)>>,
    /// The hypotheses that say so in this case, by theorem, where one serves
    /// every call: its `∃`s are opened once.
    laws_open: RefCell<Vec<(DefId, Name)>>,
    /// How many sealed calls it went past on the way to this case.
    past_seals: Cell<usize>,
    /// Whether a case was reached since this was last unset.
    reached: Cell<bool>,
    /// Whether [`note_sealed`] has looked at a case this try left open.
    looked_for_seals: Cell<bool>,
    /// Whether it stops for a look inside ([`Early`]).
    early: Early,
    /// How many splits of what was left of an unknown program, as data, led
    /// to this case.
    rests: Cell<usize>,
    /// Whether a program was split as data ([`splits_past_a_seal`]).
    took_program_apart: Cell<bool>,
    /// Whether a case the closers left open, of this try or of a `cases` in
    /// its `t`, had a `Π` for its goal ([`Wants::binders`]).
    met_binders: Cell<bool>,
    /// Set while a case's goal is decided ([`decide_case`]), and still where
    /// the steps ran out in that.
    deciding: Cell<bool>,
    /// `t`, for `cases then t`.
    body: Option<Box<Expr>>,
    /// The `cases` as written: the alternatives' bodies are `cases`s with
    /// this span, which continue this one.
    span: Span,
    /// Cases made so far.
    cases: Cell<usize>,
    /// The atoms split on, as shown, in the order first split, and whether
    /// each was first split as a fallback.
    atoms: RefCell<Vec<(String, bool)>>,
    /// Whether one of them is a call, which a `let` can name, and not a
    /// variable or an `∨`.
    split_named: Cell<bool>,
    /// How the closed cases were closed.
    closed: RefCell<Closed>,
    /// Set once the budget is exceeded: every case after that fails at once.
    over: Cell<bool>,
    /// Set when the budget ran out because a case was too large to split
    /// ([`SPLIT_READ_BACK_NODES`]), not because of the number of cases.
    over_size: Cell<bool>,
    /// Set when the budget ran out because the cases took more than
    /// [`STEPS`] evaluation steps between them.
    over_steps: Cell<bool>,
    /// The split that exceeded the budget, `x : T`, when it was a fallback.
    over_fallback: RefCell<Option<String>>,
    /// Whether an `Int` was split into its constructors (`OfNat`, `NegSucc`).
    split_int: Cell<bool>,
    /// The first call of a definition with abilities that was split as
    /// data (a `Comp` taken apart into `Done` and `Call`), as shown.
    split_call: RefCell<Option<String>>,
    /// For each atom in `atoms`, its type, when it is a variable.
    atom_types: RefCell<Vec<Option<Value>>>,
    /// When the budget ran out and every atom split was a variable of a
    /// type with a `Finite` instance: those variables, `x : T`, for the
    /// note pointing to `Finite.check`.
    over_finite: RefCell<Option<Vec<String>>>,
    /// The first case still open when the budget ran out.
    open_at: RefCell<Option<CasePath>>,
    /// Facts added by taking equations apart, for their names.
    facts: Cell<usize>,
    /// The names of the facts [`take_apart`] added (and of their copies,
    /// which keep the name): those [`substitute`] may eliminate a variable
    /// by.
    injected: RefCell<Vec<Name>>,
    /// The facts [`substitute`] has used on the way to this case (used
    /// again, the variable left would be replaced back), each with how
    /// `E-CASES` shows it ("`y` is replaced by `x`: …"), if it needs to.
    substituted: RefCell<Vec<(Name, Option<String>)>>,
    /// Whether each data type is splittable, and its constructor count.
    splittable: RefCell<HashMap<DataId, Option<usize>>>,
    /// The second try, after the first ran out of cases ([`cases_goal`]):
    /// the hypotheses are split before the goal, and every case tries
    /// `arithmetic` before it is split.
    thrifty: bool,
    /// The first try ([`cases_goal`]): a hypothesis `A ∨ B` is split before
    /// what the goal is stuck on ([`or_hypothesis`]).
    or_first: bool,
    /// Which last try this is, if one.
    last: Last,
    /// The last tries that what this one met makes worth making.
    wants: Wants,
    /// The types of the variables around this `cases`, and its goal.
    asked: (Vec<Value>, Value),
    /// The error about the case that set [`Wants::refuted`], where it isn't the
    /// first one left open.
    refuted_by: RefCell<Option<Diagnostic>>,
    /// How many of the cases it left open [`refuted`] looked at.
    looks: Cell<usize>,
    /// Whether a case on the way to this one, or this one, has a hypothesis that
    /// [`Last::Written`] uses.
    past_written: Cell<bool>,
    /// The names of the `∨` hypotheses split on the way to this case (a
    /// copy keeps the name), never split again.
    split_ors: RefCell<Vec<Name>>,
    /// Whether an `∨` was split at all.
    split_or: Cell<bool>,
    /// The values `cases x, y then t` names (SW-4474): only they, and the
    /// fields and sides of their splits, are split ([`named_split`]).
    /// Empty for `cases` choosing its own splits.
    targets: Vec<ast::Name>,
    /// The facts that splitting a named `∨` (or a side of one) added, each
    /// with the index of the target it came from: a side that is an `∨` in
    /// turn is split deeper.
    named_facts: RefCell<Vec<(Name, usize)>>,
    /// The named split being made, as the budget error shows it.
    splitting: RefCell<Option<String>>,
    /// Set once [`false_number_equation`] found a hypothesis and
    /// `arithmetic` didn't close the case from it: it isn't asked again in
    /// this try, so a try that fails pays for one such search, not one a
    /// case.
    false_equation_failed: Cell<bool>,
    /// The steps [`by_known_value`] may still take in this try
    /// ([`KNOWN_STEPS`] at first).
    known_steps: Cell<u64>,
    /// The types of the facts with no variables whose decision procedure
    /// didn't say they are false ([`decided_false`]): a fact with no
    /// variables is the same in every case, so it is decided once a try.
    undecided: RefCell<Vec<Value>>,
    /// How many nodes each large fact's type reads back to, by level
    /// ([`fact_nodes`]).
    fact_nodes: RefCell<HashMap<usize, FactNodes>>,
    /// The names of the `∃` hypotheses opened on the way to this case (a
    /// copy keeps the name), and the [`part_key`]s of the `∃` parts, each
    /// opened once ([`open_exists`]). `E-CASES` doesn't show an opened
    /// hypothesis: its witness and facts stand in for it.
    opened: RefCell<Vec<Name>>,
    /// How `E-CASES` shows the hypotheses `cases` bound under names a
    /// program can't write (`%factN`, `%hypN`), by name: where each came
    /// from, `(path, label)` as `held.right` and `held (opened, ...)`. Names
    /// are reused once a scope ends, so a scope truncates what it added.
    origins: RefCell<Vec<(Name, String, String)>>,
    /// Set while [`goal_sides`] introduces a direction's premise: the
    /// direction's arrow, which [`introduce`] labels the premise with.
    direction: Cell<Option<&'static str>>,
    /// The most evaluation steps it may take.
    allowed: Cell<u64>,
    /// What it is doing, the steps taken when it began to
    /// ([`Budget::total_work`](stitchwort_core::budget::Budget::total_work)),
    /// and the steps each [`Doing`] took before that ([`Run::turn_to`]).
    doing: Cell<Doing>,
    since: Cell<u64>,
    spent: Cell<[u64; 3]>,
    /// The cases `t` was tried in.
    tried: Cell<usize>,
    /// The case being checked when the steps ran out.
    ran_out_at: RefCell<Option<KeptCase>>,
    /// The first case this try couldn't close.
    open_part: RefCell<Option<OpenPart>>,
    /// What a `cases` inside `t` left open, in the try of `t` being made.
    left_by_term: RefCell<Option<OpenPart>>,
    /// The first of those of a try of `t` that failed.
    left_open: RefCell<Option<OpenPart>>,
}

impl Run {
    /// Whether it is in the `t` of another.
    pub(crate) fn is_inner(&self) -> bool {
        self.outer.is_some()
    }

    /// Counts the steps from here on as `doing`'s; what it was doing. Once
    /// the steps have run out nothing changes, so what was being done then
    /// can still be told.
    fn turn_to(&self, cx: &Ctx, doing: Doing) -> Doing {
        let was = self.doing.get();
        if cx.g().machine.budget.exhausted().is_none() {
            self.count_steps(cx);
            self.doing.set(doing);
        }
        was
    }

    /// Adds the steps taken since the last count to what it is doing.
    fn count_steps(&self, cx: &Ctx) {
        let now = cx.g().machine.budget.total_work();
        let mut spent = self.spent.get();
        spent[self.doing.get() as usize] += now.saturating_sub(self.since.replace(now));
        self.spent.set(spent);
    }

    /// Whether [`Last::Written`] would come to this case, which was left open,
    /// as this try did, and leave it open too. It makes the first try's splits,
    /// and does otherwise only where a hypothesis says what a variable is, or a
    /// variable has a type with no values ([`Wants::closing`]), or with what a
    /// try asks once in all its cases, if earlier ones differed.
    fn last_without_written_fails(&self) -> bool {
        self.or_first
            && !self.thrifty
            && self.last == Last::No
            && self.manner.near == Near::No
            && self.body.is_none()
            && self.outer.is_none()
            && !self.past_written.get()
            && !self.false_equation_failed.get()
            && self.known_steps.get() > 0
    }

    /// The most cases this try may make.
    fn limit(&self) -> usize {
        if self.thrifty { THRIFTY_CASES } else { CASES }
    }
}

/// Whether a way of proving that is tried only where every other fails has
/// to wait here: inside `cases`' `t`, tried in each case, where a failure
/// tells `cases` to go on splitting. It is then told that the first of its
/// last tries, which all take such steps, is worth making. [`large_try`] is
/// after them all, so nothing waits there.
pub(crate) fn left_to_last_try(cx: &Ctx) -> bool {
    let run = (cx.cases.as_ref()).filter(|run| run.last == Last::No && !run.manner.large);
    if let Some(run) = run {
        run.wants.closing.set(true);
    }
    run.is_some()
}

#[derive(Default)]
struct Closed {
    computation: usize,
    contradiction: usize,
    hypothesis: usize,
    term: usize,
    omega: usize,
    decision: usize,
}

impl Closed {
    fn total(&self) -> usize {
        self.computation
            + self.contradiction
            + self.hypothesis
            + self.term
            + self.omega
            + self.decision
    }

    fn describe(&self) -> String {
        let parts: Vec<String> = [
            (self.computation, "by computation"),
            (self.contradiction, "by contradiction"),
            (self.hypothesis, "by a hypothesis"),
            (self.term, "by the term after `then`"),
            (self.omega, "by `arithmetic`"),
            (self.decision, "by deciding"),
        ]
        .iter()
        .filter(|(n, _)| *n > 0)
        .map(|(n, how)| format!("{n} {how}"))
        .collect();
        parts.join(", ")
    }
}

/// `cases` where nothing says what it should prove.
pub(crate) fn no_goal(_cx: &Ctx, expr: &Expr) -> Diagnostic {
    Diagnostic::error("E-CASES", "`cases` needs to know what it proves")
        .with_label(expr.span(), "the expected type isn't known here")
        .with_note("give it a type: `(cases: P)`")
}

/// `cases` against the goal `expected`. Outside a split of a `cases`, one
/// that fails while the goal holds an unknown the declaration will still
/// settle waits for it, whole, and tries again (`queue::tactic_or_wait`;
/// docs/proposals/postponement.md, step 4.2). Inside a split it runs as
/// before: the split's alternatives can't wait in the middle of it.
pub(crate) fn check_cases(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let _scope = stitchwort_core::open_counts::scope("cases");
    if cx.cases.is_some() {
        return cases_goal(cx, expr, expected);
    }
    crate::queue::tactic_or_wait(cx, expr, expected, cases_retried)
}

/// [`cases_goal`], made again without the partial unfold if it fails after
/// keeping a result of it ([`crate::unfold_path::retried`]), as `match` and
/// `rewrite` are: a split whose scrutinee was found in a partly unfolded
/// hypothesis leaves its cases that hypothesis partly folded, where the
/// term after `then` can fail on what it proved from it computed (SW-6777).
fn cases_retried(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    crate::unfold_path::retried(cx, |cx| cases_goal(cx, expr, expected), || {})
}

/// [`check_cases`]'s `cases` itself.
///
/// An alternative of a split goes straight on to [`node`]; a `cases` of
/// its own starts in [`cases_start`], or, in another's `t`, in [`all_tries`],
/// out of line, so that the cases nested splits make don't stand on that
/// frame (SW-6809).
fn cases_goal(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let Expr::Cases { span, .. } = expr else {
        unreachable!("only called on `cases`")
    };
    // An alternative of a split this `cases` made: go on splitting.
    if let Some(run) = cx.cases.as_ref()
        && run.span == *span
    {
        let run = run.clone();
        return node(cx, &run, expected);
    }
    // Nested `cases` stand on each other's frames: only the outermost has
    // that of the choice there.
    if let Some(manner) = cx.cases.as_ref().map(|outer| outer.manner) {
        return all_tries(cx, expr, expected, manner, None);
    }
    cases_start(cx, expr, expected)
}

/// The split this `cases` made, and its goal forced, if `rhs`, the
/// right-hand side of an arm of the `match` being checked, is one of that
/// split's alternatives (each the same `cases` again, at the same place),
/// and if `check` would take it straight to [`check_cases`]: `None`
/// otherwise, and `check` takes it as any other expression.
///
/// The case tree's leaf then goes on to [`split_arm`] instead of `check`,
/// so that each level of nested splits doesn't stand on the frames of
/// `check`, `check_inner`, `check_value` and `tactic_against` too: 1.7 KiB
/// of the 6.9 a level took (SW-6814). Nothing `check` does there matters
/// to the case: its notes for navigation and probes at the `cases` are
/// made again, last, by the `cases` the proof wrote, which goes through
/// `check`; `inside_proof` and `lift_proof` leave the case's proof as it is
/// (where they wouldn't, [`crate::lift::may_lift`], `check` takes it); the
/// explanations it adds to errors are added there too.
#[inline(never)]
fn split_alternative(cx: &Ctx, rhs: &Expr, goal: &Value) -> Option<Box<(Rc<Run>, Value)>> {
    let Expr::Cases { span, .. } = rhs else {
        return None;
    };
    let run = cx.cases.as_ref().filter(|run| run.span == *span)?;
    if cx.e.divergence_case_body() || crate::lift::may_lift(cx, goal) {
        return None;
    }
    let forced = guess::force(&cx.g(), goal)?;
    // An implicit `Π` is introduced before a tactic is checked against
    // it, and a computation is checked in computation mode.
    if matches!(forced, Value::Pi(_, icit, ..) if icit.is_implicit())
        || crate::effects::comp_headed(cx, &forced)
        || !matches!(crate::effects::comp_parts(cx, &forced), Ok(None))
    {
        return None;
    }
    Some(Box::new((run.clone(), forced)))
}

/// `rhs`, the right-hand side of an arm of the `match` being checked
/// against `goal`, checked as `check` would check it, if it is an
/// alternative of a split this `cases` made ([`split_alternative`]):
/// `None` otherwise.
pub(crate) fn split_arm(cx: &mut Ctx, rhs: &Expr, goal: &Value) -> Option<Result<Term>> {
    let case = split_alternative(cx, rhs, goal)?;
    if let Err(e) = cx.g().machine.budget.nesting(crate::check::PASS) {
        return Some(Err(e.into()));
    }
    let saved = arm_enter(cx, case.0.span, goal);
    let result = node(cx, &case.0, &case.1);
    Some(arm_leave(cx, saved, result))
}

/// What [`split_arm`] puts back once its case is checked.
struct ArmSaved {
    span: Span,
    written: Option<Value>,
}

/// [`split_arm`]'s set-up: the span errors point at, and the goal as
/// written for messages, as `check` and `check_value` set them.
#[inline(never)]
fn arm_enter(cx: &mut Ctx, span: Span, written: &Value) -> Box<ArmSaved> {
    let written = matches!(written, Value::Call(..)).then(|| written.clone());
    let written = cx.e.decl.written_expected.replace(written);
    stitchwort_core::budget::push_span(span);
    Box::new(ArmSaved {
        span: std::mem::replace(&mut cx.span, span),
        written,
    })
}

/// [`split_arm`]'s putting back of what [`arm_enter`] set, and its case's
/// proof placed at the `cases`.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn arm_leave(cx: &mut Ctx, saved: Box<ArmSaved>, result: Result<Term>) -> Result<Term> {
    stitchwort_core::budget::pop_span();
    let span = std::mem::replace(&mut cx.span, saved.span);
    *cx.e.decl.written_expected.borrow_mut() = saved.written;
    result.map(|term| Term::Loc(span, Rc::new(term)))
}

/// [`cases_goal`] for a `cases` that isn't inside another.
///
/// Where the tries of [`program_tries`] fail in a case, or on a goal, that
/// waits for a call of a definition sealed here, and the definition's home
/// says of every such call what it is ([`crate::seals`]), they are made once
/// more and go on past such calls ([`through_seal`], SW-8487).
///
/// What `cases` proves without that it proves as before, but for one thing. A
/// program that waits for such a call, taken apart as data, has more cases
/// than any try gets through, which took minutes to find out. So the first
/// round stops soon after it does so ([`Seals::Briefly`]), and only where the
/// second fails too is the first made again in full, as if there had been
/// nothing before it.
///
/// Not for a goal with an unknown, whose failure the caller waits for. As for
/// a try that splits what a program tests whole ([`program_tries`]), what
/// fails here takes nothing from the declaration's limits, and has as many
/// steps, its own; what succeeds takes its steps as any proof does.
///
/// Where all of these fail and one of them met a case too large to split, or
/// to decide, one more try is made ([`large_try`], SW-8535).
#[inline(never)]
fn cases_start(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    if let Expr::Cases { span, .. } = expr
        && cx.e.decl.cases_followed.follows(*span)
        && !holds_unknown(cx, expected)?
    {
        return followed(cx, expr, expected);
    }
    if let Some(failed) = failed_in_goal(cx, expected)? {
        return waiting_try(cx, expr, expected, failed);
    }
    let wants = Wants::default();
    let said = Failures::default();
    let result = match sealed_tries(cx, expr, expected, &wants, &said) {
        Err(e) if !crate::undo::fatal(&e) && wants.large.get() => {
            large_try(cx, expr, expected, e, &said)
        }
        result => result,
    };
    let result = result.map_err(|e| said.report(e));
    if let Err(e) = &result {
        crate::trace::cases_gives(e);
    }
    if let Err(e) = &result
        && e.kind == Kind::CasesBudget
        && let Expr::Cases { span, .. } = expr
    {
        let costly = || crate::spared_facts::to_spare(cx, &visible(cx));
        cx.e.decl.cases_followed.note(*span, costly);
    }
    result
}

/// A definition in `goal` that has an error and no stand-in, if the declaration
/// being checked uses such a one. The kernel accepts nothing that mentions it.
#[inline(never)]
fn failed_in_goal(cx: &Ctx, goal: &Value) -> Result<Option<DefId>> {
    if !cx.e.uses_failed_declaration() {
        return Ok(None);
    }
    let g = cx.g();
    let goal = cx.quote_folded(goal)?;
    let mut parts = goal.subterms();
    Ok(parts.find_map(|(part, _)| match part {
        Term::Def(id) if g.def(*id).state() == State::Failed => Some(*id),
        _ => None,
    }))
}

/// The only try of a `cases` whose goal has `failed` in it, a definition with an
/// error. Whatever `cases` proves of it, all that is said of the declaration is
/// that it waits for that one (`Elaborator::only_waits`). So this is for what is
/// written after the `cases` and in its `t`, which may have mistakes of its own:
/// it closes what is closed quickly, and stops where the first try does for a
/// look inside ([`inside_early`]). The others would each take all their steps, as
/// a call of `failed` is an unknown program to them (SW-9318).
#[inline(never)]
fn waiting_try(cx: &mut Ctx, expr: &Expr, expected: &Value, failed: DefId) -> Result<Term> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    let way = Way {
        thrifty: false,
        or_first: targets.is_empty(),
        last: Last::No,
        manner: Manner {
            reads: Reads::Inside,
            seals: Seals::InFull,
            large: false,
            binders: false,
            ranges: false,
            near: Near::No,
            spares: Spares::None,
        },
        early: Early::Stops,
    };
    for target in targets {
        named_kind(cx, target, targets)?;
    }
    let unused = Cell::new(false);
    let (wants, said) = (Wants::default(), Failures::default());
    let told = (&unused, &unused, &wants, &said);
    let result = attempt(cx, targets, body, *span, expected, way, told);
    if matches!(&result, Err(e) if !crate::undo::fatal(e)) {
        stitchwort_core::Shown::note_failed_mentioned(cx.e, failed);
    }
    result
}

/// The tries, all there are, of a `cases` that ran out where its declaration's
/// body is checked again for it ([`crate::cases_followed`]): it goes under a
/// goal's binders at once and splits what the program tests as the program
/// does, a case of any size, past sealed calls ([`large_try`]'s way). The
/// steps are the declaration's, which has few of them in that check. In a
/// check after that one it leaves out the facts that cost too much to read.
#[inline(never)]
fn followed(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    let spares = cx.e.decl.cases_followed.spares();
    if spares == Spares::Large {
        // Without the large facts a case may be one the usual tries can split.
        let manner = Manner {
            reads: Reads::Inside,
            seals: Seals::InFull,
            large: false,
            binders: false,
            ranges: false,
            near: Near::No,
            spares,
        };
        let told = (&Wants::default(), &Failures::default());
        let errors = cx.e.attempt.branch_errors.borrow().len();
        match all_tries(cx, expr, expected, manner, Some(told)) {
            Err(e) if !crate::undo::fatal(&e) => {
                (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
            }
            result => return result,
        }
    }
    // `t` may be written for the goal with the sealed call in it.
    let seals: &[Seals] = match body {
        Some(_) => &[Seals::Briefly, Seals::Past],
        None => &[Seals::Past],
    };
    let pool = crate::known_arms::Pool::Large;
    let mut result = Err(Diagnostic::cases_budget("not tried"));
    for &seals in seals {
        let unused = Cell::new(false);
        let way = Way {
            thrifty: false,
            or_first: false,
            last: Last::No,
            manner: Manner {
                reads: Reads::Whole,
                seals,
                large: true,
                binders: true,
                ranges: false,
                near: Near::No,
                spares,
            },
            early: Early::No,
        };
        let said = Failures::default();
        let told = (&unused, &unused, &Wants::default(), &said);
        let errors = cx.e.attempt.branch_errors.borrow().len();
        cx.e.decl.known_arms.change_pools(pool);
        result = attempt(cx, targets, body, *span, expected, way, told);
        cx.e.decl.known_arms.change_pools(pool);
        match &result {
            Err(e) if !crate::undo::fatal(e) => {
                (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
            }
            _ => return result,
        }
    }
    result
}

/// The last try of a `cases` whose others failed with `error`, a case having
/// been too large to write out in full. A handler that hashes a token it
/// doesn't know makes every case so, though the hash has nothing to do with
/// what the handler branches on. This one splits such a case
/// ([`Manner::large`]).
///
/// It follows the program: it splits what that tests whole and goes past
/// sealed calls, since the ways of looking inside take more cases, each of
/// which costs much here. Like those tries, it isn't made for a goal with an
/// unknown, and has steps of its own ([`crate::known_arms::Pool::Large`]).
#[inline(never)]
fn large_try(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    error: Diagnostic,
    said: &Failures,
) -> Result<Term> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    let g = cx.g();
    let budget = &g.machine.budget;
    let pool = crate::known_arms::Pool::Large;
    cx.e.decl.known_arms.change_pools(pool);
    let left = cx.e.decl.known_arms.whole_left();
    let before = crate::known_arms::taken(cx.e);
    let (large, steps) = budget.apart(|| {
        if left == 0 || holds_unknown(cx, expected)? {
            return Ok(None);
        }
        // `t` may be written for the goal with the sealed call in it.
        let seals: &[Seals] = match body {
            Some(_) => &[Seals::Briefly, Seals::Past],
            None => &[Seals::Past],
        };
        let mut open = None;
        for &seals in seals {
            let errors = cx.e.attempt.branch_errors.borrow().len();
            let unused = Cell::new(false);
            let met = Wants::default();
            let way = Way {
                thrifty: false,
                or_first: false,
                last: Last::No,
                manner: Manner {
                    reads: Reads::Whole,
                    seals,
                    large: true,
                    binders: false,
                    ranges: false,
                    near: Near::No,
                    spares: Spares::None,
                },
                early: Early::No,
            };
            let told = (&unused, &unused, &met, said);
            match attempt(cx, targets, body, *span, expected, way, told) {
                Err(e) if !crate::undo::fatal(&e) => {
                    (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
                    let e = match met.binders.get() {
                        true => match binders_try(cx, expr, expected, way.manner, e, said) {
                            Err(e) if !crate::undo::fatal(&e) => e,
                            result => return result.map(Some),
                        },
                        false => e,
                    };
                    // One that stopped early has nothing to say.
                    if !met.brief.get() {
                        open = Some(match open {
                            Some(before) => later_error(before, Some(e)),
                            None => e,
                        });
                    }
                }
                result => return result.map(Some),
            }
        }
        open.map_or(Ok(None), Err)
    });
    let short = cut_short(left, cx.e.decl.known_arms.whole_left());
    cx.e.decl.known_arms.change_pools(pool);
    let large = match large {
        Ok(Some(term)) => {
            budget.take_in(steps)?;
            return Ok(term);
        }
        Ok(None) => None,
        Err(e) => Some(e),
    };
    crate::known_arms::leave_out_since(cx.e, before);
    Err(match (left, short) {
        (0, _) => error.with_note(no_last_try("didn't make", LARGE_CASES)),
        (_, true) => error.with_note(no_last_try("cut short", LARGE_CASES)),
        _ => later_error(error, large),
    })
}

/// [`cases_start`]'s tries but the last. `wants` is told whether a case was
/// too large.
#[inline(never)]
fn sealed_tries(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    wants: &Wants,
    said: &Failures,
) -> Result<Term> {
    let g = cx.g();
    let budget = &g.machine.budget;
    let began = budget.total_work();
    let taken = crate::known_arms::taken(cx.e);
    let whole = cx.e.decl.known_arms.whole_left();
    let error = match program_tries(cx, expr, expected, Seals::Briefly, wants, said) {
        Err(e) if !crate::undo::fatal(&e) => e,
        result => return result,
    };
    let brief = wants.brief.get();
    let mut sealed = wants.sealed.take();
    if sealed.is_empty() {
        sealed = sealed_at(cx, expected);
    }
    let laws: Vec<Said> = (sealed.iter())
        .map(|&id| crate::seals::law_of(cx.e, id))
        .collect();
    if !brief && !laws.iter().any(|law| matches!(law, Said::By(_))) {
        return Err(laws.iter().fold(error, |error, law| match law {
            Said::Several(names) => error.with_note(several_laws(names)),
            _ => error,
        }));
    }
    if brief {
        // Made over again below, if at all.
        budget.set_apart(budget.total_work() - began);
        crate::known_arms::leave_out_since(cx.e, taken);
        let arms = &cx.e.decl.known_arms;
        arms.give_whole(whole - arms.whole_left());
    }
    let pool = crate::known_arms::Pool::PastSeals;
    cx.e.decl.known_arms.change_pools(pool);
    let left = cx.e.decl.known_arms.whole_left();
    let before = crate::known_arms::taken(cx.e);
    let (past, steps) = budget.apart(|| {
        if left == 0 || holds_unknown(cx, expected)? {
            return Ok(None);
        }
        let errors = cx.e.attempt.branch_errors.borrow().len();
        let met = Wants::default();
        let result = program_tries(cx, expr, expected, Seals::Past, &met, said);
        wants.large.set(wants.large.get() || met.large.get());
        if result.is_err() {
            (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
        }
        result.map(Some)
    });
    let short = cut_short(left, cx.e.decl.known_arms.whole_left());
    cx.e.decl.known_arms.change_pools(pool);
    let past = match past {
        Ok(Some(term)) => {
            budget.take_in(steps)?;
            return Ok(term);
        }
        Ok(None) => None,
        Err(e) => Some(e),
    };
    crate::known_arms::leave_out_since(cx.e, before);
    // What stopped early goes on as if neither it nor the last tries had been
    // made: with all the steps there were.
    let error = match brief {
        true => {
            let met = Wants::default();
            let result = program_tries(cx, expr, expected, Seals::InFull, &met, said);
            wants.large.set(wants.large.get() || met.large.get());
            match result {
                Err(e) if !crate::undo::fatal(&e) => e,
                result => return result,
            }
        }
        false => error,
    };
    // A case that one of the last tries left open says more than that another
    // of them was cut short.
    let open = (past.as_ref()).is_some_and(|past| past.kind != Kind::CasesBudget);
    Err(match (left, short) {
        (0, _) => error.with_note(no_last_try("didn't make", PAST_SEALS)),
        (_, true) if !open => error.with_note(no_last_try("cut short", PAST_SEALS)),
        _ => later_error(error, past),
    })
}

/// The definitions sealed here whose calls `goal` waits for, looked for on
/// the side: a failure is what asks, and mustn't cost what comes after it.
fn sealed_at(cx: &Ctx, goal: &Value) -> Vec<DefId> {
    if cx.e.tables.abstract_homes_all().is_empty() {
        return Vec::new();
    }
    let found = crate::known_arms::uncounted_note(cx.e, || {
        cases_failed::aside(cx, || crate::seals::waits_at(cx, goal).map(Some))
    });
    let mut ids: Vec<DefId> = Vec::new();
    for (id, _) in found.unwrap_or_default() {
        if !ids.contains(&id) {
            ids.push(id);
        }
    }
    ids
}

/// The note for a sealed call that the theorems `names` each say something of.
fn several_laws(names: &[String]) -> String {
    format!(
        "the goal waits for a call that is sealed here, and {} each say what every such call \
         is: `cases` doesn't choose; `rewrite` with one of them, `then cases`",
        crate::opaque::join_and(names, "and")
    )
}

/// The error of a `cases` whose usual tries gave `error` and whose later ones
/// gave `later`, if they were made: a case left open before running out, the
/// second and third of [`crate::cases_says`]'s order. The kind is the usual
/// tries', which the caller goes by: only which words say it is chosen here.
fn later_error(error: Diagnostic, later: Option<Diagnostic>) -> Diagnostic {
    match later {
        Some(later) if !crate::undo::fatal(&later) => match (later.kind, error.kind) {
            (Kind::CasesBudget, Kind::CasesBudget) => later,
            (Kind::CasesBudget, _) => error,
            (_, Kind::CasesBudget) => later.with_kind(Kind::CasesBudget),
            _ => later,
        },
        _ => error,
    }
}

/// [`cases_start`]'s tries, all of them doing `seals` at sealed calls.
/// `wants` is told what sealed calls the open cases waited for.
///
/// A program in the goal, run as far as it goes, waits for what it tests
/// next: `(jobById id).first.means way shop`, say. The tries of
/// [`all_tries`] split what that is stuck on inside, innermost first, as they
/// split everything: how the database orders its rows, the rows, a row. That
/// proves small programs, and runs out on others, in cases nobody wrote. So
/// one more try ([`Reads::Whole`]) splits such a value itself, as the program
/// does, and says in its errors what the program tests. Going inside may be
/// needed all the same (two reads that must agree), so neither will do alone.
/// The whole try is made only where the others failed after a split inside
/// such a value, so what they prove they prove as they would without it.
///
/// Not for a goal with an unknown, whose failure the caller waits for (as in
/// [`all_tries`]). One inside another `cases`' `t` does as that one's try
/// does ([`cases_goal`]).
///
/// The whole tries that fail have their own steps, so many together for each
/// attempt at a body ([`crate::known_arms::KnownArms::whole_left`]). Where
/// they run out, a `cases` fails as it would without this try, and a note
/// says so. One that succeeds takes its steps from the declaration's, as the
/// other tries do.
#[inline(never)]
fn program_tries(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    seals: Seals,
    wants: &Wants,
    said: &Failures,
) -> Result<Term> {
    let inside = Manner {
        reads: Reads::Inside,
        seals,
        large: false,
        binders: false,
        ranges: false,
        near: Near::No,
        spares: Spares::None,
    };
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    // The splits the proof names leave nothing to choose.
    if !targets.is_empty() {
        return all_tries(cx, expr, expected, inside, Some((wants, said)));
    }
    let g = cx.g();
    let budget = &g.machine.budget;
    let error = match all_tries(cx, expr, expected, inside, Some((wants, said))) {
        Err(e) if !crate::undo::fatal(&e) && wants.whole.get() => e,
        result => return result,
    };
    let left = cx.e.decl.known_arms.whole_left();
    if left == 0 {
        return Err(error.with_note(no_last_try("didn't make", WHOLE_READS)));
    }
    // A proof can go on after a `cases` that fails (`t` in another, one of
    // several ways to elaborate a term). So that it goes on as it would
    // without this try, one that fails takes nothing from the declaration's
    // limits, nor from those set by the steps taken so far.
    let before = crate::known_arms::taken(cx.e);
    let manner = Manner {
        reads: Reads::Whole,
        ..inside
    };
    let met = Wants::default();
    let (whole, steps) = budget.apart(|| {
        if holds_unknown(cx, expected)? {
            return Ok(None);
        }
        let unused = Cell::new(false);
        let way = Way {
            thrifty: false,
            or_first: true,
            last: Last::No,
            manner,
            early: Early::No,
        };
        let errors = cx.e.attempt.branch_errors.borrow().len();
        let result = attempt(
            cx,
            targets,
            body,
            *span,
            expected,
            way,
            (&unused, &unused, &met, said),
        );
        wants.add_later(&met);
        if result.is_err() {
            (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
        }
        result.map(Some)
    });
    let whole = match whole {
        Ok(Some(term)) => {
            budget.take_in(steps)?;
            return Ok(term);
        }
        Ok(None) => None,
        Err(e) => Some(e),
    };
    crate::known_arms::leave_out_since(cx.e, before);
    // It had fewer steps than its error says, and perhaps than it needs.
    if cut_short(left, cx.e.decl.known_arms.whole_left()) {
        return Err(error.with_note(no_last_try("cut short", WHOLE_READS)));
    }
    let error = later_error(error, whole);
    match met.binders.get() {
        true => binders_try(cx, expr, expected, manner, error, said),
        false => Err(error),
    }
}

/// Whether a try [apart](Manner::apart) had fewer steps than any other try
/// and used them up, given what such tries had left before it and after.
fn cut_short(before: u64, after: u64) -> bool {
    before < most_steps() && after == 0
}

/// What a [`Reads::Whole`] try does, one that goes [past](Seals::Past)
/// sealed calls, [`large_try`], and [`binders_try`], for [`no_last_try`].
const WHOLE_READS: &str = "splits what a program tests as the program itself does";
const PAST_SEALS: &str = "goes past a call that is sealed here by what its home says it is";
const LARGE_CASES: &str = "splits a case too large to write out in full";
const UNDER_BINDERS: &str = "introduces what a case's goal is about before it splits anything";

/// The note for a `cases` that `did` something with its last try, which
/// `does` that, for want of steps, which those before it took.
fn no_last_try(did: &str, does: &str) -> String {
    format!(
        "`cases` {did} its last try, which {does}: all such tries in one proof share {} evaluation steps, and earlier `cases` here \
         that failed used them up; prove this part as a lemma of its own, which has its own \
         steps",
        stitchwort_core::budget::with_commas(crate::known_arms::whole_steps())
    )
}

/// The tries of [`usual_tries`], and where they all fail, up to two last tries
/// ([`Last`]). Where a case had a variable of an empty type in scope, one
/// closes such a case by it (SW-7740). Where one of the usual tries took a
/// stuck call of computation type apart as data, the other goes into such a
/// call before taking it apart (SW-7731): what a helper threw or returned
/// is decided by what it tests inside (a header's text, a path), and taken
/// apart from outside it is any operation of its row. Where a hypothesis says
/// what a variable is, the last puts that in its place. Last, so that what
/// the others prove they prove as before; a `cases` that fails pays for
/// those it makes, of at most [`CASES`] cases each. If they fail too, the
/// last one's error is reported: the usual tries' can be about a case that
/// can't happen, or about running out of cases by splitting inside one. Not
/// one that ran out of its budget, which says less than the error before it:
/// that is reported, but still as [`Kind::CasesBudget`], since the caller
/// goes by the kind, and only the words are to be the earlier ones. Nor that of
/// [`Last::Written`], which shows the goal without a variable that the proof
/// has. An error
/// that names a part nothing can prove goes before all of these
/// ([`crate::cases_says`]).
///
/// Not where the failure tells the caller something, which a proof from an
/// impossible value would hide:
/// - The goal holds an unknown. The caller waits for it
///   ([`crate::queue::tactic_or_wait`]) or tries another way that settles
///   it; a last try proves the goal without looking at it, and nothing
///   else may work the unknown out.
/// - It is written inside another `cases`' `t`, which that one tries in each
///   case and goes on without if it fails. Then the outer one is told which
///   last tries are worth making, and in each of its own this one goes as
///   far as that.
///
/// `told` is told what else is worth trying: [`Wants::whole`] and
/// [`Wants::sealed`].
#[inline(never)]
fn all_tries(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    manner: Manner,
    told: Option<(&Wants, &Failures)>,
) -> Result<Term> {
    let Some((told, said)) = told else {
        // One in another's `t`: what it says is chosen from its own tries.
        let said = Failures::default();
        let result = tries(cx, expr, expected, manner, None, &said);
        if result.is_ok()
            && let Some(outer) = &cx.cases
            && let Some(left) = &*outer.left_by_term.borrow()
            && left.span == expr.span()
        {
            left.closed.set(true);
        }
        return result.map_err(|e| {
            let e = said.report(e);
            crate::trace::cases_gives(&e);
            e
        });
    };
    tries(cx, expr, expected, manner, Some(told), said)
}

/// [`all_tries`] themselves, whose failures `said` is told.
fn tries(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    manner: Manner,
    told: Option<&Wants>,
    said: &Failures,
) -> Result<Term> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    let g = cx.g();
    let now = |cx: &Ctx| {
        (
            g.machine.budget.total_work(),
            crate::known_arms::taken(cx.e),
        )
    };
    let mut began = now(cx);
    let stops = match targets.is_empty() && cx.cases.is_none() && manner.seals != Seals::Past {
        true => first_try(cx),
        false => Early::No,
    };
    let mut wants = Wants::default();
    let mut near = targets.is_empty() && near::worth_trying(cx, manner);
    let mut made = None;
    if near {
        made = match near::cut_first(cx, expr, expected, (manner, stops), (&wants, said))? {
            near::First::Near(term) => return Ok(term),
            near::First::Made(made) => Some(made),
            near::First::Again => {
                near = false;
                wants = Wants::default();
                began = now(cx);
                None
            }
        };
    }
    let first = FirstTry {
        early: stops,
        made,
        near,
    };
    let mut result = usual_tries(cx, expr, expected, manner, first, (&wants, said));
    if wants.early.get() && matches!(&result, Err(e) if !crate::undo::fatal(e)) {
        if let Some(term) = inside_early(cx, expr, expected, manner, began)? {
            return Ok(term);
        }
        wants = Wants::default();
        let first = FirstTry {
            early: Early::No,
            made: None,
            near,
        };
        result = usual_tries(cx, expr, expected, manner, first, (&wants, said));
    }
    let mut error = match result {
        Err(e) if !crate::undo::fatal(&e) => e,
        result => return result,
    };
    if let Some(refuted) = said.refuted() {
        return Err(refuted);
    }
    if let Some(told) = told {
        told.add(&wants);
    }
    // An outer `cases` whose `t` this one is: this one goes as far as that
    // one does, and tells it what more is worth trying.
    let furthest = (cx.cases.as_ref()).map_or(Last::Written, |outer| outer.last);
    if let Some(outer) = &cx.cases {
        outer.wants.add(&wants);
    }
    let written_repeats = wants.open_without_written.get() && !wants.closing.get();
    let tries = [
        (wants.closing.get(), Last::Closing),
        (wants.inside.get(), Last::Inside),
        (wants.written.get() && !written_repeats, Last::Written),
    ];
    let tries = tries
        .into_iter()
        .filter(|&(wanted, last)| wanted && last <= furthest)
        .map(|(_, last)| last)
        .collect::<Vec<_>>();
    if tries.is_empty() || holds_unknown(cx, expected)? {
        return Err(error);
    }
    for last in tries {
        let unused = Cell::new(false);
        let met = Wants::default();
        let unsaid = Failures::default();
        let said = match last {
            Last::Written => &unsaid,
            _ => said,
        };
        let result = attempt(
            cx,
            targets,
            body,
            *span,
            expected,
            Way {
                thrifty: false,
                or_first: targets.is_empty(),
                last,
                manner,
                early: Early::No,
            },
            (&unused, &unused, &met, said),
        );
        for wants in told
            .into_iter()
            .chain(cx.cases.as_ref().map(|outer| &outer.wants))
        {
            wants.add_later(&met);
        }
        match result {
            Err(e) if e.kind == Kind::CasesBudget => error = error.with_kind(e.kind),
            Err(e) if !crate::undo::fatal(&e) => {
                if last != Last::Written {
                    error = e;
                }
            }
            result => return result,
        }
    }
    Err(error)
}

/// What the first try does at such a split: stops, unless
/// `STITCHWORT_CASES_RESTS` says to go on, or the declaration couldn't be
/// checked again without looks if it failed after one
/// ([`crate::cases_followed`]).
fn first_try(cx: &Ctx) -> Early {
    match !crate::rest_count::off() && cx.e.decl.cases_followed.may_look() {
        true => Early::Stops,
        false => Early::No,
    }
}

/// The try that looks inside calls ([`Last::Inside`]), made early, in few
/// steps: where the first try would split what is left of an unknown program
/// a second time. What such a program does next is any operation, answered by
/// anything, and what is left then is unknown again, so there is no end to
/// those splits, and the usual tries could each take all their steps on them
/// before the one that closes the goal was made (SW-8870).
///
/// Some proofs need two such splits. So where this try fails, `None`, every
/// try is made that would have been without it, the first again and in full,
/// with the steps there were at `began` (all of them, and those
/// [`crate::known_arms::taken`]).
///
/// Only for a proposition, since the proof can be another than the first
/// try's, and data proved another way is other data. Nor for a goal with an
/// unknown, as in [`all_tries`].
#[inline(never)]
fn inside_early(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    manner: Manner,
    (began, taken): (u64, u64),
) -> Result<Option<Term>> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    let g = cx.g();
    let budget = &g.machine.budget;
    budget.set_apart(budget.total_work() - began);
    // What the declaration has: the first try may close the goal in fewer.
    let left = match budget.is_running() {
        true => budget.work_left(),
        false => EARLY,
    };
    let pool = crate::known_arms::Pool::Early;
    cx.e.decl.known_arms.change_pools(pool);
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let marks = Marks::of(cx.e);
    let noted = cx.e.decl.further.noted_so_far();
    let (result, steps) = budget.apart(|| {
        if cx.e.decl.known_arms.whole_left() == 0
            || !is_proposition(cx, expected)?
            || holds_unknown(cx, expected)?
        {
            return Ok(None);
        }
        let unused = Cell::new(false);
        let way = Way {
            thrifty: false,
            or_first: true,
            last: Last::Inside,
            manner,
            early: Early::Looks(EARLY.min(left)),
        };
        // What it says isn't reported: it has few steps.
        let said = Failures::default();
        let told = (&unused, &unused, &Wants::default(), &said);
        attempt(cx, targets, body, *span, expected, way, told).map(Some)
    });
    cx.e.decl.known_arms.change_pools(pool);
    if let Ok(Some(term)) = result {
        budget.take_in(steps)?;
        cx.e.decl.cases_followed.note_look();
        return Ok(Some(term));
    }
    // Also where it ran out of depth or size: the other tries may not.
    (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
    marks.put_back(cx.e);
    cx.e.decl.further.put_back(noted);
    crate::known_arms::leave_out_since(cx.e, taken);
    Ok(None)
}

/// One more try of a `cases` whose first try failed and had met a value to
/// split in a long range: one that splits the value before the numbers
/// ([`Manner::ranges`], SW-8772). `None` where it fails: the other tries go on
/// as if it had not been made, with its steps apart in a pool of their own.
///
/// Only for a proposition, as [`inside_early`] is and for its reason, not for
/// a goal with an unknown, and not in another `cases`' `t`, where the outermost
/// makes it.
#[inline(never)]
fn ranges_try(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    manner: Manner,
    said: &Failures,
) -> Result<Option<Term>> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    if manner.ranges || cx.cases.is_some() || !targets.is_empty() {
        return Ok(None);
    }
    let g = cx.g();
    let budget = &g.machine.budget;
    let pool = crate::known_arms::Pool::Ranges;
    cx.e.decl.known_arms.change_pools(pool);
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let marks = Marks::of(cx.e);
    let noted = cx.e.decl.further.noted_so_far();
    let taken = crate::known_arms::taken(cx.e);
    let (result, steps) = budget.apart(|| {
        if cx.e.decl.known_arms.whole_left() == 0
            || !is_proposition(cx, expected)?
            || holds_unknown(cx, expected)?
        {
            return Ok(None);
        }
        let unused = Cell::new(false);
        let way = Way {
            thrifty: false,
            or_first: true,
            last: Last::No,
            manner: Manner {
                ranges: true,
                ..manner
            },
            early: Early::No,
        };
        // What it says isn't reported: the first try's cases are those of the
        // goal as it is written.
        let own = Failures::default();
        let told = (&unused, &unused, &Wants::default(), &own);
        let result = attempt(cx, targets, body, *span, expected, way, told);
        said.take_refuted(&own);
        result.map(Some)
    });
    cx.e.decl.known_arms.change_pools(pool);
    if let Ok(Some(term)) = result {
        budget.take_in(steps)?;
        return Ok(Some(term));
    }
    (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
    marks.put_back(cx.e);
    cx.e.decl.further.put_back(noted);
    crate::known_arms::leave_out_since(cx.e, taken);
    Ok(None)
}

/// Whether `goal` mentions an unknown that elaboration may still solve: not
/// a frozen one, which stands for a helper not lifted yet or an open goal.
pub(crate) fn holds_unknown(cx: &Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    let goal = cx.quote_folded(goal)?;
    let goal = cx.e.zonk_keeping(&goal, cx.level(), &|_| true)?;
    Ok(goal.subterms().any(|(t, _)| {
        matches!(t, Term::Meta(m) if g.meta_solution(*m).is_none() && !cx.metas().meta_frozen(*m))
    }))
}

/// What [`usual_tries`] is to do about its first try.
struct FirstTry {
    /// Its part in a look inside: one that stopped for it is the only one made.
    early: Early,
    /// What it gave, if it is made already ([`near::cut_first`]).
    made: Option<near::Made>,
    /// Whether the near try is still to be made if it runs out.
    near: bool,
}

/// [`cases_start`]'s tries but the last ones.
fn usual_tries(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    manner: Manner,
    first: FirstTry,
    (wants, said): (&Wants, &Failures),
) -> Result<Term> {
    let way = |thrifty, or_first| Way {
        thrifty,
        or_first,
        last: Last::No,
        manner,
        early: Early::No,
    };
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    // The splits are the proof's: one try, with nothing to choose
    // differently a second time.
    if !targets.is_empty() {
        for target in targets {
            named_kind(cx, target, targets)?;
            if let Some(level) = cx.lookup(&target.text) {
                cx.e.note_local(cx, target, &cx.types[level]);
            }
        }
        let unused = Cell::new(false);
        return attempt(
            cx,
            targets,
            body,
            *span,
            expected,
            way(false, false),
            (&unused, &unused, wants, said),
        );
    }
    let out_of_cases = Cell::new(false);
    // The first try splits a hypothesis `A ∨ B` before what the goal is
    // stuck on (SW-4472): one split of two cases, where the goal's own
    // atom may have sixty. A try that split one and failed is followed by
    // the try without it, as `cases` was before, so what that proved it
    // still proves.
    let split_or = Cell::new(false);
    let FirstTry { early, made, near } = first;
    let first = match made {
        Some(made) => {
            out_of_cases.set(made.out_of_cases);
            split_or.set(made.split_or);
            made.result
        }
        None => attempt(
            cx,
            targets,
            body,
            *span,
            expected,
            Way {
                early,
                ..way(false, true)
            },
            (&out_of_cases, &split_or, wants, said),
        ),
    };
    if manner.reads == Reads::Whole || wants.early.get() {
        return first;
    }
    if near
        && matches!(&first, Err(e) if !crate::undo::fatal(e) && e.kind == Kind::CasesBudget)
        && let Some(term) = near::near_try(cx, expr, expected, manner, said)?
    {
        return Ok(term);
    }
    if wants.ranges.get()
        && matches!(&first, Err(e) if !crate::undo::fatal(e))
        && let Some(term) = ranges_try(cx, expr, expected, manner, said)?
    {
        return Ok(term);
    }
    let first = match first {
        Err(e) if !crate::undo::fatal(&e) && wants.binders.get() => {
            binders_try(cx, expr, expected, manner, e, said)
        }
        first => first,
    };
    let first = match first {
        Err(e) if split_or.get() && !crate::undo::fatal(&e) => {
            out_of_cases.set(false);
            let open = e.code == "E-CASES" || e.cases_failure().is_some();
            let without = attempt(
                cx,
                targets,
                body,
                *span,
                expected,
                way(false, false),
                (&out_of_cases, &split_or, wants, said),
            );
            // Both failed: the `∨` split's error says which side was left
            // open; the retry's can only say it found nothing to split.
            match without {
                // One of [`cases_start`]'s errors after a last try that ran
                // out isn't the split's own. The kind says so, whichever of its
                // errors a `cases` in `t` gave the words of.
                Err(_) if open && e.kind != Kind::CasesBudget => Err(e),
                without => crate::retries::ran_out_after(&e, without),
            }
        }
        first => first,
    };
    // A `cases` that failed tries once more, another way (SW-3752): the
    // hypotheses, and the parts of them, are split before the goal, and
    // every case tries `arithmetic` before it is split. Split goal first,
    // ten comparisons of `c` in the goal each took the four comparisons of
    // a hypothesis that `c` is a letter again (SW-3459); and a hypothesis
    // that a call is a constructor is inverted where the goal's own splits
    // left nothing to say (SW-3461). Only a `cases` that would fail gets
    // here, so the proofs it gave before keep their terms; a failure
    // reports the first try, which follows the goal as it is written.
    let Err(e) = first else {
        return first;
    };
    if crate::undo::fatal(&e) || e.kind == Kind::CasesBudget && !out_of_cases.get() {
        return Err(e);
    }
    let ran_out = out_of_cases.get();
    match attempt(
        cx,
        targets,
        body,
        *span,
        expected,
        way(true, false),
        (&out_of_cases, &split_or, wants, said),
    ) {
        Ok(term) => Ok(term),
        Err(second) if crate::undo::fatal(&second) => {
            crate::retries::ran_out_after(&e, Err(second))
        }
        Err(_) if ran_out => Err(e.with_note(format!(
            "a second try, splitting the hypotheses before the goal and trying `arithmetic` \
             before each split, didn't close them all either, in {THRIFTY_CASES} cases"
        ))),
        Err(_) => Err(e),
    }
}

/// One more try of a `cases` whose try in this `manner` ran out, giving
/// `error`, after meeting a case whose goal is a `Π`: one that takes such a
/// goal under its binders at once ([`Manner::binders`], SW-8601). Gives
/// `error`, or what it can better say, if it fails.
///
/// Nothing in a `Π` goal is stuck, so what is split there is what the
/// hypotheses wait for, in every combination, though what lies under the
/// binders may need none of it: a rule that names every table of a database
/// splits a proof about a write to one of them on the key of each. In a case
/// too large to write out, only finding out that nothing is to be split takes
/// millions of steps.
///
/// It isn't what the other tries do, since under the binders a hypothesis no
/// longer has the goal's type: a split may have been what gave it that. As
/// after those of [`program_tries`], a `cases` goes on after this one fails as
/// if it had not been made: its steps are apart, in a pool of their own
/// ([`crate::known_arms::Pool::Binders`]). It isn't made for a goal with an
/// unknown, whose failure the caller waits for, nor by a `cases` in another's
/// `t`: the outermost makes it, and those inside do as it does.
#[inline(never)]
fn binders_try(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    manner: Manner,
    error: Diagnostic,
    said: &Failures,
) -> Result<Term> {
    let Expr::Cases {
        targets,
        body,
        span,
    } = expr
    else {
        unreachable!("only called on `cases`")
    };
    if manner.binders || cx.cases.is_some() || !targets.is_empty() {
        return Err(error);
    }
    let g = cx.g();
    let budget = &g.machine.budget;
    let pool = crate::known_arms::Pool::Binders;
    cx.e.decl.known_arms.change_pools(pool);
    let left = cx.e.decl.known_arms.whole_left();
    let before = crate::known_arms::taken(cx.e);
    let (under, steps) = budget.apart(|| {
        if left == 0 || holds_unknown(cx, expected)? {
            return Ok(None);
        }
        let errors = cx.e.attempt.branch_errors.borrow().len();
        let unused = Cell::new(false);
        let way = Way {
            thrifty: false,
            or_first: true,
            last: Last::No,
            manner: Manner {
                binders: true,
                ..manner
            },
            early: Early::No,
        };
        let told = (&unused, &unused, &Wants::default(), said);
        let result = attempt(cx, targets, body, *span, expected, way, told);
        if result.is_err() {
            (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
        }
        result.map(Some)
    });
    let short = cut_short(left, cx.e.decl.known_arms.whole_left());
    cx.e.decl.known_arms.change_pools(pool);
    let under = match under {
        Ok(Some(term)) => {
            budget.take_in(steps)?;
            return Ok(term);
        }
        Ok(None) => None,
        Err(e) => Some(e),
    };
    // The tries it is one of there leave its steps out with their own.
    if !manner.large && manner.seals != Seals::Past {
        crate::known_arms::leave_out_since(cx.e, before);
    }
    Err(match (left, short) {
        (0, _) => error.with_note(no_last_try("didn't make", UNDER_BINDERS)),
        (_, true) => error.with_note(no_last_try("cut short", UNDER_BINDERS)),
        _ => later_error(error, under),
    })
}

/// One try of [`cases_goal`]'s `cases`; `thrifty` for the second
/// ([`Run::thrifty`]); `or_first` for one that splits `∨` hypotheses first
/// ([`Run::or_first`]); `last` for the last ones ([`Last`]). `out_of_cases`
/// is set when it fails for making more than [`CASES`] cases, `split_or`
/// when it split an `∨`; `wants` gets the last tries worth making, and `said`
/// what it says if it fails.
fn attempt(
    cx: &mut Ctx,
    targets: &[ast::Name],
    body: &Option<Box<Expr>>,
    span: Span,
    expected: &Value,
    way: Way,
    (out_of_cases, split_or, wants, said): (&Cell<bool>, &Cell<bool>, &Wants, &Failures),
) -> Result<Term> {
    if let Some(error) = said.refuted() {
        return Err(error);
    }
    let plain = targets.is_empty() && body.is_none() && cx.cases.is_none();
    if !plain {
        let snapshot = crate::undo::Snapshot::take(cx);
        let result = attempt_once(
            cx,
            targets,
            body,
            span,
            expected,
            way,
            (out_of_cases, split_or, wants),
        );
        if let Err(e) = &result {
            trace_failed(way, e, false);
            said.note(e, wants.refuted.get());
            snapshot.restore(cx);
        }
        return result;
    }
    let asked = Asked { span, way };
    let mut known = false;
    let found = match cases_failed::known(cx, asked, expected) {
        Some(found) => {
            known = true;
            crate::metrics::collect("cases: known to fail");
            cx.e.decl.known_arms.take_whole(found.whole);
            found
        }
        None => match attempt_plain(cx, asked, expected)? {
            Ok(term) => return Ok(term),
            Err(found) => *found,
        },
    };
    out_of_cases.set(found.out_of_cases);
    split_or.set(split_or.get() || found.split_or);
    wants.add(&found.wants);
    found.marks.set(cx.e);
    trace_failed(way, &found.error, known);
    said.note(&found.error, found.wants.refuted.get());
    Err(found.error)
}

/// `STITCHWORT_TRACE_CASES`: an attempt made in this `way` failed.
#[inline(never)]
fn trace_failed(way: Way, error: &Diagnostic, known: bool) {
    if crate::trace::cases_on() {
        crate::trace::cases_failed(&way_name(way), error, known);
    }
}

/// [`attempt`]'s try of a `cases` with no `t` and no named values: the
/// proof, or what the failure gave, kept for the next time the same is
/// asked where it took long ([`cases_failed`]). What fails for good is an
/// error.
fn attempt_plain(
    cx: &mut Ctx,
    asked: Asked,
    expected: &Value,
) -> Result<std::result::Result<Term, Box<Found>>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let marks = Marks::default().put_back(cx.e);
    let (out_of_cases, split_or) = (Cell::new(false), Cell::new(false));
    let wants = Wants::default();
    let before = crate::known_arms::taken(cx.e);
    let whole_left = cx.e.decl.known_arms.whole_left();
    let lines = cx.e.decl.case_lines.borrow().len();
    let noted = cx.e.decl.further.begin_leaves();
    let result = attempt_once(
        cx,
        &[],
        &None,
        asked.span,
        expected,
        asked.way,
        (&out_of_cases, &split_or, &wants),
    );
    let more_alone = cx.e.decl.further.end_leaves(noted);
    let steps = crate::known_arms::taken(cx.e) - before;
    let marks = marks.put_back(cx.e);
    let error = match result {
        Err(e) if !crate::undo::fatal(&e) => e,
        result => {
            marks.set(cx.e);
            if result.is_err() {
                snapshot.restore(cx);
            }
            return result.map(Ok);
        }
    };
    snapshot.restore(cx);
    let left = cx.e.decl.known_arms.whole_left();
    let found = Found {
        error,
        marks,
        out_of_cases: out_of_cases.get(),
        split_or: split_or.get(),
        wants,
        whole: whole_left - left,
    };
    let short = asked.way.pooled() && whole_left < asked.way.steps() && left == 0;
    if steps >= cases_failed::WORTH_KEEPING && !short {
        cases_failed::keep(cx, asked, expected, found.clone(), lines, more_alone);
    }
    Ok(Err(Box::new(found)))
}

fn attempt_once(
    cx: &mut Ctx,
    targets: &[ast::Name],
    body: &Option<Box<Expr>>,
    span: Span,
    expected: &Value,
    way: Way,
    (out_of_cases, split_or, wants): (&Cell<bool>, &Cell<bool>, &Wants),
) -> Result<Term> {
    let name = way_name(way);
    let run = new_run(cx, targets, body, (span, expected), way);
    let saved = cx.cases.replace(run.clone());
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let g = cx.g();
    // A `cases` in the `t` of one that splits so is within that one's steps.
    let apart = way.pooled() && run.outer.is_none();
    let allowed = match apart {
        true => way.steps().min(cx.e.decl.known_arms.whole_left()),
        false => way.steps(),
    };
    run.allowed.set(allowed);
    let mut steps = allowed;
    let counting = crate::rest_count::begin(cx);
    let result = crate::trace::cases_attempt(&g, &name, || {
        g.machine
            .budget
            .limited(&mut steps, || node(cx, &run, expected))
    });
    crate::rest_count::end(cx, counting, &name, matches!(result, Ok(Some(_))));
    let outcome = match &result {
        Ok(Some(_)) => "closed the goal",
        Ok(None) => "ran out",
        Err(_) => "didn't close it",
    };
    crate::trace::cases_took(&name, (allowed - steps, allowed), way.steps(), outcome);
    if apart && !matches!(result, Ok(Some(_))) {
        cx.e.decl.known_arms.take_whole(allowed - steps);
    }
    let result = match result {
        Ok(Some(term)) => Ok(term),
        Ok(None) => {
            run.count_steps(cx);
            run.over.set(true);
            run.over_steps.set(true);
            run.wants.cut.set(way.manner.near == Near::Cut);
            let large = run.wants.large.get() || run.deciding.get();
            run.wants.large.set(large);
            Err(Diagnostic::cases_budget("over budget"))
        }
        Err(e) => Err(e),
    };
    if let (Ok(_), Some(body), 0) = (&result, body, run.tried.get()) {
        note_untried(cx, &run, body, expected);
    }
    cx.cases = saved;
    split_or.set(split_or.get() || run.split_or.get());
    run.wants
        .binders
        .set(run.over.get() && run.met_binders.get());
    wants.add(&run.wants);
    if let (Ok(_), Some(body)) = (&result, body) {
        (cx.e).note_lint_then_unused(body.span(), run.tried.get() == 0);
    }
    match result {
        Err(e) if !crate::undo::fatal(&e) => {
            attempt_failed(cx, &run, expected, errors, out_of_cases, e)
        }
        result => result,
    }
}

/// For an editor: checks the `t` of a `cases then t` that closed every case
/// without it, for what the names in it refer to, and undoes it. What a name
/// after a dot is depends on the types, and a rename must find it
/// (`Elaborator::note_untried_names` finds the others).
#[inline(never)]
fn note_untried(cx: &mut Ctx, run: &Run, body: &Expr, goal: &Value) {
    if cx.e.present.nav.is_none() {
        return;
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let warnings = cx.e.attempt.lambda_warnings.borrow().len();
    let mark = cx.mark();
    // That it fails here is no fault of the program's.
    let _ = crate::undo::for_a_hint(cx, |cx| {
        named_aliases(cx, run)?;
        crate::check::check(cx, body, goal)
    });
    cx.reset(mark);
    crate::trace::truncate(&mut cx.e.attempt.branch_errors.borrow_mut(), errors);
    crate::trace::truncate(&mut cx.e.attempt.lambda_warnings.borrow_mut(), warnings);
    snapshot.restore(cx);
}

/// What the trace calls a try made in this `way`.
#[inline(never)]
fn way_name(way: Way) -> std::borrow::Cow<'static, str> {
    let Way {
        thrifty,
        or_first,
        last,
        manner,
        early,
    } = way;
    let name = match (thrifty, or_first, last) {
        _ if matches!(early, Early::Looks(_)) => "inside computations, early",
        _ if manner.near == Near::Only => "near the goal",
        _ if manner.near == Near::Cut => "`∨` first, for a few steps",
        _ if manner.large => "what the program tests, whole, in cases of any size",
        _ if manner.reads == Reads::Whole => "what the program tests, whole",
        _ if manner.ranges => "what is in a long range first",
        (true, ..) => "hypotheses first",
        (_, true, Last::No) => "`∨` first",
        (_, _, Last::No) => "the goal first",
        (_, _, Last::Closing) => "last, closing",
        (_, _, Last::Inside) => "last, inside computations",
        (_, _, Last::Written) => "last, with the hypotheses' equations",
    };
    let under = match manner.binders {
        true => "under binders first: ",
        false => "",
    };
    match manner.seals == Seals::Past {
        true => format!("{under}past sealed calls: {name}").into(),
        false if manner.binders => format!("{under}{name}").into(),
        false => name.into(),
    }
}

/// The [`Run`] of one try. Out of line, as is [`attempt_failed`], since a
/// `cases` in another's `t` stands on [`attempt_once`] (SW-8517).
#[inline(never)]
fn new_run(
    cx: &Ctx,
    targets: &[ast::Name],
    body: &Option<Box<Expr>>,
    (span, expected): (Span, &Value),
    way: Way,
) -> Rc<Run> {
    let Way {
        thrifty,
        or_first,
        last,
        manner,
        early,
    } = way;
    Rc::new(Run {
        outer: cx.cases.clone(),
        // A `cases` in its `t` makes its tries in full.
        manner: match manner.near {
            Near::Cut => Manner {
                near: Near::No,
                ..manner
            },
            Near::No | Near::Only => manner,
        },
        spared: crate::spared_facts::SparedFacts::of(manner.spares),
        early,
        rests: Cell::new(0),
        laws: RefCell::new(Vec::new()),
        laws_open: RefCell::new(Vec::new()),
        past_seals: Cell::new(0),
        reached: Cell::new(false),
        looked_for_seals: Cell::new(false),
        took_program_apart: Cell::new(false),
        met_binders: Cell::new(false),
        deciding: Cell::new(false),
        thrifty,
        or_first,
        last,
        wants: Wants::default(),
        asked: (cx.types.to_vec(), expected.clone()),
        refuted_by: RefCell::new(None),
        looks: Cell::new(0),
        past_written: Cell::new(false),
        split_ors: RefCell::new(Vec::new()),
        body: body.clone(),
        span,
        cases: Cell::new(1),
        atoms: RefCell::new(Vec::new()),
        split_named: Cell::new(false),
        split_int: Cell::new(false),
        split_call: RefCell::new(None),
        closed: RefCell::new(Closed::default()),
        over: Cell::new(false),
        over_size: Cell::new(false),
        over_steps: Cell::new(false),
        over_fallback: RefCell::new(None),
        atom_types: RefCell::new(Vec::new()),
        over_finite: RefCell::new(None),
        open_at: RefCell::new(None),
        facts: Cell::new(0),
        injected: RefCell::new(Vec::new()),
        substituted: RefCell::new(Vec::new()),
        splittable: RefCell::new(HashMap::default()),
        split_or: Cell::new(false),
        targets: targets.to_vec(),
        named_facts: RefCell::new(Vec::new()),
        undecided: RefCell::new(Vec::new()),
        fact_nodes: RefCell::new(HashMap::default()),
        opened: RefCell::new(Vec::new()),
        origins: RefCell::new(Vec::new()),
        direction: Cell::new(None),
        splitting: RefCell::new(None),
        false_equation_failed: Cell::new(false),
        known_steps: Cell::new(KNOWN_STEPS),
        allowed: Cell::new(way.steps()),
        doing: Cell::new(Doing::Reading),
        since: Cell::new(cx.g().machine.budget.total_work()),
        spent: Cell::new([0; 3]),
        tried: Cell::new(0),
        ran_out_at: RefCell::new(None),
        open_part: RefCell::new(None),
        left_by_term: RefCell::new(None),
        left_open: RefCell::new(None),
    })
}

/// What a try that failed with `error` gives, an error too: about its budget,
/// or with what became of the other cases. `errors` is how many errors of
/// failed branches there were before it.
#[inline(never)]
fn attempt_failed(
    cx: &Ctx,
    run: &Run,
    expected: &Value,
    errors: usize,
    out_of_cases: &Cell<bool>,
    error: Diagnostic,
) -> Result<Term> {
    // The other cases that failed were kept for the definition to report
    // after this one (`check_tree`): one error says it for the `cases`.
    let others = cx.e.attempt.branch_errors.borrow().len() - errors;
    crate::trace::truncate(&mut cx.e.attempt.branch_errors.borrow_mut(), errors);
    if run.wants.early.get() || run.wants.cut.get() {
        // Nobody reads it: the try is made again, or isn't needed.
        return Err(error);
    }
    let refuted = run.wants.refuted.get();
    let error = run.refuted_by.take().unwrap_or(error);
    if run.manner.near == Near::Only && !refuted {
        return Err(near::left_open(cx, run).unwrap_or(error));
    }
    if run.over.get() && !refuted {
        // A case too large to split, or cases too costly to search, would
        // be as large and as costly on the second try.
        out_of_cases.set(!run.over_size.get() && !run.over_steps.get());
        return Err(budget_error(cx, run, expected));
    }
    // The first try's, which follows the goal as it is written. While `t` is
    // elaborated with its goal not all known, what is left open says nothing.
    //
    // Whether it isn't all known is asked once, since a proof that passes may
    // have many such tries on its way: on the side only where the outer one has
    // an open part to report instead ([`left_by_term_error`]).
    let mut unknown = false;
    if let Some(outer) = &cx.cases
        && !run.thrifty
        && run.last == Last::No
    {
        unknown = match outer.left_open.borrow().is_none() {
            true => holds_unknown(cx, expected)?,
            false => unknown_in_goal(cx, expected),
        };
    }
    if let Some(outer) = &cx.cases
        && !run.thrifty
        && run.last == Last::No
        && outer.left_open.borrow().is_none()
        && !unknown
    {
        let deeper = run.left_open.take();
        *outer.left_by_term.borrow_mut() = deeper.or_else(|| {
            let own = run.open_part.take()?;
            Some(OpenPart {
                asked: asked_note(cx, expected),
                ..own
            })
        });
    }
    if error.cases_failure() == Some(CasesFailure::OpenUnknown)
        && let Some(left) = &*run.left_open.borrow()
        && !left.closed.get()
    {
        return Err(left_by_term_error(cx, run, left).with_kind(error.kind));
    }
    let mut error = error;
    if unknown && error.cases_failure() == Some(CasesFailure::Open) {
        error = error.with_cases_failure(CasesFailure::OpenUnknown);
    }
    let closed = run.closed.borrow();
    // Where a case shows that the goal is false, no other was tried after it.
    if others > 0 && !refuted {
        error = error.with_note(format!(
            "{others} other case{} couldn't be closed either",
            if others == 1 { "" } else { "s" }
        ));
    }
    if closed.total() > 0 {
        error = error.with_note(format!(
            "{} other case{} {} closed ({})",
            closed.total(),
            if closed.total() == 1 { "" } else { "s" },
            if closed.total() == 1 { "was" } else { "were" },
            closed.describe()
        ));
    }
    Err(error)
}

/// The note on `expected`, what the `cases` being tried is to prove, as it was
/// written: as a law states it, `Sql.Stepping.Steps failing rule (() =>
/// room.save)`, not what that computes to.
///
/// Where the law found the program after `cases` had computed some of it, the call
/// is gone, and what is left is its body, with names that the compiler made. Then
/// it says whose body that is. A library definition's says nothing to the reader.
fn asked_note(cx: &Ctx, expected: &Value) -> Option<String> {
    let written = cx.e.decl.written_expected.borrow().clone();
    let asked = written.as_ref().unwrap_or(expected);
    let g = cx.g();
    let term = crate::known_arms::uncounted_note(cx.e, || {
        (g.machine.budget).aside(crate::assume::side_limits(), || {
            stitchwort_core::value::quote_as_written_shown(&g, cx.level(), asked)
        })
    });
    let term = term.ok()?;
    let mut bodies = (term.subterms())
        .filter_map(|(t, _)| match t {
            Term::Def(id) => g
                .def(*id)
                .name()
                .rsplit_once(".%match")
                .map(|(of, _)| (*id, of)),
            _ => None,
        })
        .peekable();
    if bodies.peek().is_none() {
        let asked = cx.show_term(&term);
        return Some(format!("what that `cases` is asked to prove: {asked}"));
    }
    let own = bodies.find(|(id, _)| !g.def(*id).path().starts_with("Std."))?;
    Some(format!(
        "what that `cases` is asked to prove is about what `{}` does",
        own.1
    ))
}

/// [`holds_unknown`], on the side, for a message.
fn unknown_in_goal(cx: &Ctx, goal: &Value) -> bool {
    let unknown = crate::known_arms::uncounted_note(cx.e, || {
        (cx.g().machine.budget).aside(crate::assume::side_limits(), || holds_unknown(cx, goal))
    });
    unknown.unwrap_or(false)
}

/// The error of a `cases then t` where a `cases` in `t` left `left` open, in the
/// first case where what `t` had to prove there was all known. In the cases split
/// from that one `t` no longer fits: `Sql.Steps.mapThen` is about a loop, and
/// says nothing of a goal that has gone into the loop's first round. What fails
/// there is about a function `_f` that the law never found (SW-8902).
fn left_by_term_error(cx: &Ctx, run: &Run, left: &OpenPart) -> Diagnostic {
    let mut d = Diagnostic::error(
        "E-CASES",
        "`cases` couldn't prove a part that the term after `then` asks for",
    )
    .with_label(left.span, "this `cases` leaves it open")
    .with_label(run.span, "the outer `cases`")
    .with_cases_failure(match left.why {
        Some((_, true)) => CasesFailure::Unprovable,
        _ => CasesFailure::Open,
    });
    if let Some(asked) = &left.asked {
        d = d.with_note(asked.clone());
    }
    d = d.with_note(left.goal.said(cx.e, "what stays open: ", ""));
    if let Some((why, _)) = &left.why {
        d = d.with_note(why.clone());
    }
    if !left.path.is_empty() {
        d = d.with_note(left.path.said(cx.e, "it is in the case ", ""));
    }
    if !left.outer.is_empty() {
        d = d.with_note(left.outer.said(
            cx.e,
            "the term after `then` was being tried in the case ",
            "",
        ));
    }
    d.with_waits_at(left.goal.waits_at())
        .with_waits_at(left.path.waits_at())
}

/// The note for a `cases` that took a call of a definition with abilities
/// apart as data: `match reify` on the call splits on what it did, in the
/// user's words, and names the operations (SW-7728).
fn reify_offer(call: &str) -> String {
    // A case's own names (`value✝`) can't be written: offer the function
    // and leave the arguments to the statement.
    let written = match call.split_once(' ') {
        Some((function, _)) if call.contains('✝') => format!(
            "`match reify (() => {function} …) with`, on the call as your statement has it \
             (this case has it as `{call}`)"
        ),
        _ => format!("`match reify (() => {call}) with`"),
    };
    format!(
        "`cases` took the computation `{call}` apart as data, into `Done` and `Call`; to split \
         on what the call did, write {written}, then `| return result => …` and a clause for \
         each operation of its row, written as a handler's, and use `cases` in the clauses; in \
         each clause every such call in the goal is what it did, under whatever handlers. It \
         splits on the first thing the call does (docs/syntax.md, \"Proofs about effectful \
         code\")"
    )
}

/// Where the steps of a `cases` that ran out of them went: most of them,
/// and what it was doing when it ran out, in which case.
fn steps_note(cx: &Ctx, run: &Run) -> String {
    let shown = |doing: Doing| match doing {
        Doing::Reading => {
            "reading the goal and the facts, to close a case or find what to split".to_string()
        }
        Doing::Term => match run.tried.get() {
            1 => "the term after `then`, tried once".to_string(),
            n => format!("the term after `then`, tried in {n} cases"),
        },
        Doing::Splitting => "writing out the splits".to_string(),
    };
    let spent = run.spent.get();
    let mut most = Doing::Reading;
    for doing in [Doing::Term, Doing::Splitting] {
        if spent[doing as usize] > spent[most as usize] {
            most = doing;
        }
    }
    let last = run.doing.get();
    let there = match last == most {
        true => "there".to_string(),
        false => format!("in {}", shown(last)),
    };
    let path = match &*run.ran_out_at.borrow() {
        Some(kept) => {
            let mut cx = Ctx::from_parts(
                cx.e,
                kept.env.clone(),
                kept.types.clone(),
                kept.names.clone(),
                run.span,
            );
            cx.goal = kept.goal.clone();
            // Its names aren't in scope, which is how `path` tells the
            // latest copy of an equation.
            let levels: Vec<usize> = (0..cx.level())
                .filter(|&l| is_equation(&cx, l) && !stale(&cx, l))
                .collect();
            CasePath::new(&cx, run.span, levels, &[], true)
        }
        None => CasePath::default(),
    };
    let went = format!(
        "most of the steps went on {}; they ran out {there}, ",
        shown(most)
    );
    match path.is_empty() {
        true if last == Doing::Splitting => format!("{went}at the first one"),
        true => format!("{went}before any split"),
        false => path.said(cx.e, &format!("{went}in the case "), ""),
    }
}

/// Whether `goal` mentions an ability row that nothing has solved yet: an
/// unknown for a row, for a row's operations, or for how one row's are found
/// among another's (a `SigMap`, an implicit argument of `Effect.passes`).
/// Asked once a try has failed, so on the side: its steps aren't the
/// proof's.
fn unknown_row(cx: &Ctx, goal: &Value) -> bool {
    let g = cx.g();
    let registry = g.env.registry();
    let of = |ty: &Value, which| matches!(force(&g, ty.clone()), Ok(Value::Data(d, _)) if registry.is_data(which, d));
    let unknown = |m: usize| {
        m != stitchwort_core::value::ELIDED
            && g.meta_solution(m).is_none()
            && !cx.metas().meta_frozen(m)
    };
    let look = || -> Result<bool> {
        let goal = cx.quote_folded(goal)?;
        let goal = cx.e.zonk_keeping(&goal, cx.level(), &|_| true)?;
        Ok(goal.subterms().any(|(t, _)| match t.spine() {
            (Term::Meta(m), _) if unknown(*m) => (cx.metas().meta_type(*m))
                .is_some_and(|(ty, _)| of(&ty, Builtin::Row) || of(&ty, Builtin::SigMap)),
            (Term::Data(d, args), _) if registry.is_data(Builtin::Comp, *d) => (args.first())
                .is_some_and(|ops| matches!(ops.spine().0, Term::Meta(m) if unknown(*m))),
            _ => false,
        }))
    };
    g.machine
        .budget
        .aside(crate::assume::side_limits(), look)
        .unwrap_or(false)
}

/// Whether a `cases then t` ran out in `t` before it split anything, where `t`
/// is a call with a `cases` in an argument (`Sql.Steps.transaction cases`): it
/// fits the goal as it is, or that `cases` would have had nothing to work on.
fn term_splits_alone(run: &Run) -> bool {
    let has_cases = |t: &Expr| {
        matches!(t, Expr::App(..))
            && crate::numbers::contains(t, |e| matches!(e, Expr::Cases { .. }))
    };
    run.over_steps.get()
        && run.doing.get() == Doing::Term
        && run.atoms.borrow().is_empty()
        && run.body.as_deref().is_some_and(has_cases)
}

/// The error of a `cases` on `goal` that went over its budget.
fn budget_error(cx: &Ctx, run: &Run, goal: &Value) -> Diagnostic {
    let atoms = run.atoms.borrow();
    let allowed = run.allowed.get();
    let few = allowed < most_steps();
    let message = if run.over_steps.get() && few {
        format!(
            "`cases` took the {} evaluation steps it had left without closing every case",
            stitchwort_core::budget::with_commas(allowed)
        )
    } else if run.over_steps.get() {
        format!(
            "`cases` took more than {} evaluation steps without closing every case",
            stitchwort_core::budget::with_commas(allowed)
        )
    } else if run.over_size.get() {
        "`cases` made a case too large to split: its goal and hypotheses, written out in \
         full, have more than a million parts"
            .to_string()
    } else {
        format!("`cases` made more than {CASES} cases without closing them all")
    };
    // What no case could close says more than what was tried after it. A part
    // of the goal, or of a case of its own, only if nothing can prove it.
    let settled = |part: &&OpenPart| matches!(part.why, Some((_, true)));
    let inner = run.left_open.borrow();
    let inner = inner.as_ref().filter(|left| !left.closed.get());
    // Where it ran out in `t`, what a `cases` in that had left open by then.
    let by_term = run.left_by_term.borrow();
    let by_term = by_term.as_ref().filter(|left| !left.closed.get());
    let own = run.open_part.borrow();
    let whole;
    let left = match (inner.filter(settled))
        .or(own.as_ref().filter(settled))
        .or(by_term.filter(settled))
    {
        Some(left) => Some(left),
        None => {
            whole = unprovable_part(cx, run, goal);
            whole.as_ref().or(inner).or(by_term)
        }
    };
    let message = match left {
        Some(_) => format!("a part of this proof stayed open, and then {message}"),
        None => message,
    };
    let mut d = Diagnostic::cases_budget(message)
        .with_label(run.span, "this `cases`")
        .with_cases_failure(match left {
            Some(left) if settled(&left) => CasesFailure::Unprovable,
            Some(_) => CasesFailure::RanOutOpen,
            None => CasesFailure::RanOut,
        });
    if let Some(left) = left {
        if left.span != run.span {
            d = d.with_label(left.span, "the open part is in this `cases`");
        }
        if let Some(asked) = &left.asked {
            d = d.with_note(asked.clone());
        }
        d = d.with_note(left.goal.said(cx.e, "the open part: ", ""));
        if let Some((why, _)) = &left.why {
            d = d.with_note(why.clone());
        }
        if !left.path.is_empty() {
            d = d.with_note(left.path.said(cx.e, "it is in the case ", ""));
        }
        d = d
            .with_waits_at(left.goal.waits_at())
            .with_waits_at(left.path.waits_at());
        if !left.outer.is_empty() {
            d = d.with_note(left.outer.said(
                cx.e,
                "the term after `then` was being tried in the case ",
                "",
            ));
        }
        // Nothing `cases` does could prove it, so where the steps went and
        // how to spend fewer don't help.
        if left.why.is_some() {
            return d;
        }
    }
    if run.over_steps.get() && few {
        d = d.with_note(format!(
            "all such tries in one proof share {} evaluation steps, and earlier ones that failed \
             took the rest; prove this part as a lemma of its own, which has its own steps",
            stitchwort_core::budget::with_commas(crate::known_arms::whole_steps())
        ));
    }
    // Any row could stand there, so `cases` goes on splitting on what its
    // operations are: where the steps went is no help.
    if run.over_steps.get() && unknown_row(cx, goal) {
        return d.with_note(
            "the goal has an ability row that isn't known yet here, so `cases` splits on the \
             operations of every row it could be. State what this `cases` proves as a theorem \
             of its own, with the row written in its statement (`service: () → {Fail} a`), \
             prove that by `cases`, and use the theorem here",
        );
    }
    if run.over_steps.get() {
        d = d.with_note(steps_note(cx, run));
    }
    if let Some(split) = &*run.splitting.borrow()
        && !run.over_steps.get()
    {
        d = d.with_note(format!("it went over splitting {split}"));
    }
    if let Some(split) = &*run.over_fallback.borrow() {
        d = d.with_note(format!(
            "`cases` tried splitting `{split}` as a fallback; this would exceed the \
             {CASES}-case budget"
        ));
    }
    d = d.with_note(if atoms.is_empty() {
        "it hadn't split anything yet".to_string()
    } else {
        format!(
            "it split on {}: {}",
            atoms.len(),
            atoms
                .iter()
                .map(|(a, fallback)| if *fallback {
                    format!("`{a}` (fallback)")
                } else {
                    format!("`{a}`")
                })
                .collect::<Vec<_>>()
                .join(", ")
        )
    });
    if let Some(call) = &*run.split_call.borrow() {
        d = d.with_note(reify_offer(call));
    }
    if run.split_int.get() {
        d = d.with_note(
            "`cases` is taking an `Int` apart into `OfNat` and `NegSucc` (`Int.natAbs`, `max`, \
             `Int.subNatNat` … test them); split on a comparison of the `Int`s instead, as `match \
             a <= b with` or an `if` the goal depends on, and let `arithmetic` read each side",
        );
    }
    if let Some(open) = &*run.open_at.borrow() {
        let before = "the first case still open: ";
        d = d.with_waits_at(open.waits_at());
        d = d.with_note(match open.is_empty() {
            true => format!("{before}the first, before any split"),
            false => open.said(cx.e, before, ""),
        });
    }
    if let Some(vars) = &*run.over_finite.borrow() {
        d = d.with_note(format!(
            "every variable it split has a finite type ({}): to check every value by \
             computing instead, state it as a `Bool` function `p` of one record or pair \
             holding them and prove `p v = True` by `Finite.check p byComputing v` (`import Std \
             (Finite)`)",
            vars.join(", ")
        ));
    }
    if !run.targets.is_empty() {
        return d.with_generic_note(
            "name fewer values to split, prove a fact that decides some of the cases at once \
             and use it in `t`, or split by hand with `match`",
        );
    }
    if term_splits_alone(run) {
        return d.with_note(
            "the term after `then` has a `cases` of its own, which was at work on the goal \
             before anything was split: write that term alone, without `cases then` before it. \
             Then the goal is searched once",
        );
    }
    if !run.split_named.get() {
        return d.with_generic_note(
            "prove a fact that decides some of the cases at once and give it as `cases then t`, \
             or split by hand with `match`",
        );
    }
    d.with_generic_note(
        "prove a fact that decides some of the cases at once and give it as `cases then t`; \
         or name the values that decide it, and `cases` splits nothing else: `let found := …`, \
         then `cases found then t`; or split by hand with `match`",
    )
}

/// One case: close it, or split it.
///
/// The cases a split makes stand on this frame, so it holds little more than
/// the result (SW-6782): the two halves, [`node_next`] and [`node_choice`],
/// are out of line and return the split to make, which is made here once they
/// have returned (SW-6809, SW-8517).
fn node(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Term> {
    let entered = node_enter(cx, run, goal);
    let result = match node_next(cx, run, goal) {
        Ok(Closers::Closed(term) | Closers::Past(term)) => Ok(term),
        Ok(Closers::Named(split)) => named_split(cx, run, split, goal),
        Ok(Closers::Rest(failed_body)) => named_rest(cx, run, goal, failed_body),
        Ok(Closers::Open(failed_body)) => match node_choice(cx, run, goal, failed_body) {
            Ok(Choice::Closed(term)) => Ok(term),
            Ok(Choice::Or(level)) => split_disjunction(cx, run, level, goal, None),
            Ok(Choice::On(atom)) => split_on(cx, run, atom, goal, false),
            Ok(Choice::Fallback(atom)) => split_on(cx, run, atom, goal, true),
            Err(e) => Err(e),
        },
        Ok(Closers::Sealed(..)) => unreachable!("`node_next` goes past it"),
        Err(e) => Err(e),
    };
    node_leave(cx, run, goal, entered, result)
}

/// What [`node_enter`] gives: how many variables the case has, what the run
/// was doing, whether a part had been left open by then, and
/// [`Run::past_written`] of the case around it.
type Entered = (usize, Doing, bool, bool);

/// [`node`]'s start.
#[inline(never)]
fn node_enter(cx: &Ctx, run: &Run, goal: &Value) -> Entered {
    crate::trace::case_begins(cx, || {
        crate::case_path::shown(cx, &path_levels(cx), &[goal])
    });
    let was = run.turn_to(cx, Doing::Reading);
    run.reached.set(true);
    let open = run.left_open.borrow().is_some();
    (cx.level(), was, open, run.past_written.get())
}

/// [`node`]'s end, with its `result`: what a case that failed leaves noted.
#[inline(never)]
fn node_leave(
    cx: &Ctx,
    run: &Run,
    goal: &Value,
    (level, was, open, past_written): Entered,
    result: Result<Term>,
) -> Result<Term> {
    crate::trace::case_ends(result.is_ok());
    run.past_written.set(past_written);
    if result.is_err() {
        note_ran_out(cx, run, level);
        note_sealed(cx, run, goal);
    } else if !open && let Some(left) = &*run.left_open.borrow() {
        left.closed.set(true);
    }
    run.turn_to(cx, was);
    result
}

/// [`node_closers`], going past the sealed calls it finds
/// ([`through_seal`]): never [`Closers::Sealed`]. Out of line, so that only
/// the cases past such a call stand on what that takes.
#[inline(never)]
fn node_next(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Closers> {
    crate::search_cap::look(cx)?;
    loop {
        let sealed = match node_closers(cx, run, goal)? {
            Closers::Sealed(sealed) => sealed,
            found => return Ok(found),
        };
        let (call, law) = &*sealed;
        if let Some(term) = through_seal(cx, run, goal, call, law)? {
            return Ok(Closers::Past(term));
        }
        // Found nothing to rewrite after all: on without it.
        for (_, known) in run.laws.borrow_mut().iter_mut() {
            known.take_if(|known| known.id == law.id);
        }
    }
}

/// Notes the sealed calls that this case waits for, if it is the first that
/// this try left open, and not for running out of something.
#[inline(never)]
fn note_sealed(cx: &Ctx, run: &Run, goal: &Value) {
    if run.manner.seals == Seals::Past
        || run.looked_for_seals.replace(true)
        || run.over.get()
        || cx.g().machine.budget.exhausted().is_some()
    {
        return;
    }
    run.wants.add_sealed(&sealed_at(cx, goal));
}

/// The most sealed calls one case goes past: a home whose theorems each say a
/// call is made of another would have no end of them.
const MAX_PAST_SEALS: usize = 32;

/// The prefix of the name of the hypothesis that says what a sealed call is:
/// not one a program can write.
const LAW: &str = "%law";

/// The first call sealed here that this case waits for, with what its home
/// says of every such call, in a try that goes past them.
#[inline(never)]
fn sealed_call(cx: &Ctx, run: &Run, goal: &Value) -> Result<Option<(Value, Law)>> {
    if run.manner.seals != Seals::Past || run.past_seals.get() >= MAX_PAST_SEALS {
        return Ok(None);
    }
    for (id, call) in crate::seals::waits_at(cx, goal)? {
        let known = (run.laws.borrow().iter())
            .find(|(f, _)| *f == id)
            .map(|(_, law)| law.clone());
        let law = known.unwrap_or_else(|| {
            let law = match crate::seals::law_of(cx.e, id) {
                Said::By(law) => Some(law),
                Said::Nothing | Said::Several(_) => None,
            };
            run.laws.borrow_mut().push((id, law.clone()));
            law
        });
        if let Some(law) = law {
            return Ok(Some((call, law)));
        }
    }
    Ok(None)
}

/// The case with `call`, which is sealed here, replaced by what `law` says it
/// is, going on with this `cases`: what `let (closed, same) := law` and
/// `rewrite same then cases` are, written by hand. `None`, with nothing
/// changed, if the rewrite finds no place for it.
///
/// The witnesses of the law's `∃`s are hidden variables: the rest of the
/// proof knows nothing of them, as it would by hand.
#[inline(never)]
fn through_seal(
    cx: &mut Ctx,
    run: &Rc<Run>,
    goal: &Value,
    call: &Value,
    law: &Law,
) -> Result<Option<Term>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let mark = cx.mark();
    let opened = run.laws_open.borrow().len();
    let serves_all = !law.opening.iter().any(|b| matches!(b, Bound::Argument(..)));
    let open = (run.laws_open.borrow().iter())
        .find(|(id, name)| *id == law.id && cx.lookup(name).is_some())
        .map(|(_, name)| name.clone());
    let (name, wraps) = match open {
        Some(name) => (name, Vec::new()),
        None => {
            let Some((name, wraps)) = open_law(cx, run, goal, call, law)? else {
                cx.reset(mark);
                snapshot.restore(cx);
                return Ok(None);
            };
            if serves_all {
                run.laws_open.borrow_mut().push((law.id, name.clone()));
            }
            (name, wraps)
        }
    };
    let rewrite = Expr::Rewrite {
        rules: vec![ast::RewriteRule {
            reverse: false,
            proof: Expr::Var(ast::Name {
                text: name.to_string(),
                span: run.span,
            }),
            unfold: false,
            // Empty: not a step that the proof wrote.
            span: Span {
                end: run.span.start,
                ..run.span
            },
        }],
        target: None,
        body: Some(Box::new(Expr::Cases {
            targets: run.targets.clone(),
            body: run.body.clone(),
            span: run.span,
        })),
        keyword: run.span,
        repeatedly: None,
        at: None,
        end: ast::RewriteEnd::Then {
            keyword: run.span,
            bracketed: false,
        },
        span: run.span,
    };
    crate::trace::case_goes_past(cx, || cx.show(call));
    run.past_seals.set(run.past_seals.get() + 1);
    run.reached.set(false);
    let result = crate::rewrite::rewrite_goal_once_only(cx, &rewrite, goal);
    run.past_seals.set(run.past_seals.get() - 1);
    run.laws_open.borrow_mut().truncate(opened);
    cx.reset(mark);
    match result {
        // The rewrite leaves a goal too large to read to a later try.
        Err(e) if crate::undo::recoverable(cx, &e) => {
            crate::trace::case_stays_before(cx, || cx.show(call), &e);
            Err(too_large_here(cx, run))
        }
        Ok(term) => Ok(Some(
            wraps
                .into_iter()
                .rev()
                .fold(term, |term, wrap| wrap.around(term)),
        )),
        Err(e) if crate::undo::fatal(&e) || run.reached.get() => Err(e),
        Err(e) => {
            snapshot.restore(cx);
            crate::trace::case_stays_before(cx, || cx.show(call), &e);
            Ok(None)
        }
    }
}

/// What the proof of a case under a law's hypothesis is put in.
enum Wrap {
    /// `Exists.elim h`, applied to a function of the witness and what holds
    /// of it.
    Witness {
        head: Term,
        witness: Name,
        holds: Name,
    },
    /// A `let`.
    Let { name: Name, ty: Term, value: Term },
}

impl Wrap {
    fn around(self, term: Term) -> Term {
        let lam = |name, body| Term::Lam(name, Icit::Explicit, Rc::new(body), ProofMark::Unknown);
        match self {
            Wrap::Witness {
                head,
                witness,
                holds,
            } => Term::app(head, lam(witness, lam(holds, term))),
            Wrap::Let { name, ty, value } => Term::let_(name, ty, value, term),
        }
    }
}

/// Binds a hypothesis that says what `call` is, by `law`, with its `∃`s
/// opened: its name, and what the proof under it is put in, outermost first.
/// `None` if `law` can't be used here: its `∃` is opened only for a goal that
/// is a proposition.
#[inline(never)]
fn open_law(
    cx: &mut Ctx,
    run: &Run,
    goal: &Value,
    call: &Value,
    law: &Law,
) -> Result<Option<(Name, Vec<Wrap>)>> {
    let g = cx.g();
    let mut wraps = Vec::new();
    let mut proof = Term::Def(law.id);
    let mut ty = eval(&g, &[], g.def(law.id).ty())?;
    run.facts.set(run.facts.get() + 1);
    let name = Name::from(format!("{LAW}{}", run.facts.get()).as_str());
    if law.opening.is_empty() {
        let ty_term = cx.quote_folded(&ty)?;
        cx.define(
            Some(&name),
            name.clone(),
            ty,
            ty_term.clone(),
            proof.clone(),
        )?;
        wraps.push(Wrap::Let {
            name: name.clone(),
            ty: ty_term,
            value: proof,
        });
        return Ok(Some((name, wraps)));
    }
    if !is_proposition(cx, goal)? {
        return Ok(None);
    }
    let Some(elim) = crate::facts::lookup_def(cx, "Exists.elim") else {
        return Ok(None);
    };
    let Value::Neutral(_, args) = call else {
        return Ok(None);
    };
    for (at, bound) in law.opening.iter().enumerate() {
        match (bound, force(&g, ty.clone())?) {
            (Bound::Argument(place, icit), Value::Pi(_, _, _, rest, _)) => {
                let Some(Elim::App(arg, _)) = args.get(*place) else {
                    return Ok(None);
                };
                proof = Term::app_icit(proof, cx.quote_folded(arg)?, *icit);
                ty = rest.apply(&g, arg.clone())?;
            }
            (Bound::Witness, Value::Data(_, parts)) if parts.len() == 2 => {
                let Some(head) = exists_elim(cx, elim, (proof, ty), goal)? else {
                    return Ok(None);
                };
                let shown = match force(&g, parts[1].clone())? {
                    Value::Lam(name, ..) if &*name != "_" && !name.is_empty() => name,
                    _ => Name::from("x"),
                };
                let x = cx.level();
                cx.bind_hidden(Name::from(format!("{shown}✝").as_str()), parts[0].clone());
                ty = stitchwort_core::value::apply(&g, parts[1].clone(), cx.env[x].clone())?;
                let holds = match at + 1 == law.opening.len() {
                    true => {
                        cx.bind(&name, ty.clone());
                        name.clone()
                    }
                    false => {
                        cx.bind_hidden(Name::from("_"), ty.clone());
                        Name::from("_")
                    }
                };
                proof = Term::Var(0);
                wraps.push(Wrap::Witness {
                    head,
                    witness: shown,
                    holds,
                });
            }
            _ => return Ok(None),
        }
    }
    Ok(Some((name, wraps)))
}

/// `Exists.elim h`, for the proof `h` of an `∃` and its type, with the goal
/// `goal`: what a proof of the goal from the witness is given to. `None` if
/// it doesn't fit.
#[inline(never)]
fn exists_elim(cx: &mut Ctx, elim: DefId, h: (Term, Value), goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let Some((head, rest)) = crate::facts::apply_global(cx, elim, vec![h], None)? else {
        return Ok(None);
    };
    let Value::Pi(_, Icit::Explicit, dom, cod, _) = force(&g, rest)? else {
        return Ok(None);
    };
    let result = cod.apply(&g, cx.fresh_var(&dom))?;
    Ok(crate::undo::unify(cx, &result, goal)?.then_some(head))
}

/// Keeps the case, of `level` variables, whose check just failed because
/// the steps ran out: the innermost, which fails first.
#[inline(never)]
fn note_ran_out(cx: &Ctx, run: &Run, level: usize) {
    if cx.g().machine.budget.exhausted().is_none() || run.ran_out_at.borrow().is_some() {
        return;
    }
    let level = level.min(cx.level());
    *run.ran_out_at.borrow_mut() = Some(KeptCase {
        env: cx.env[..level].to_vec(),
        types: cx.types[..level].to_vec(),
        names: cx.names[..level].to_vec(),
        goal: cx.goal.clone(),
    });
}

/// What [`node_closers`] found to do with a case.
enum Closers {
    Closed(Term),
    /// Go past this sealed call, by what its home says of it
    /// ([`through_seal`]).
    Sealed(Box<(Value, Law)>),
    /// Proved past such a call.
    Past(Term),
    /// Make this split the proof names.
    Named(Box<Planned>),
    /// [`named_rest`], with why `t` failed (`None` without one).
    Rest(Option<Diagnostic>),
    /// [`node_choice`], with why `t` failed (`None` without one).
    Open(Option<Diagnostic>),
}

/// [`node`]'s first half: the closers, `t`, and which split the proof
/// names, if any.
#[inline(never)]
fn node_closers(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Closers> {
    if run.over.get() || run.wants.refuted.get() {
        return Err(Diagnostic::cases_budget("over budget"));
    }
    let g = cx.g();
    if let Some(term) = case_phase(&g, "by computation", || by_computation(cx, goal))? {
        run.closed.borrow_mut().computation += 1;
        return Ok(Closers::Closed(term));
    }
    let found = case_phase(&g, "by contradiction", || {
        by_contradiction(cx, goal, &visible(cx))
    });
    if let Some(term) = found? {
        run.closed.borrow_mut().contradiction += 1;
        return Ok(Closers::Closed(term));
    }
    if let Some(term) = case_phase(&g, "take apart", || take_apart(cx, run, goal))? {
        return Ok(Closers::Closed(term));
    }
    if let Some(term) = case_phase(&g, "by a hypothesis", || by_hypothesis(cx, goal))? {
        run.closed.borrow_mut().hypothesis += 1;
        return Ok(Closers::Closed(term));
    }
    let found = case_phase(&g, "by a hypothesis's part", || {
        by_hypothesis_part(cx, goal)
    });
    if let Some(term) = found? {
        run.closed.borrow_mut().hypothesis += 1;
        return Ok(Closers::Closed(term));
    }
    // Before the splits the proof names and `t`, which are written for the
    // goal past the call.
    if let Some((call, law)) = sealed_call(cx, run, goal)? {
        return Ok(Closers::Sealed(Box::new((call, law))));
    }
    // The values the proof names are split before `t` is tried: until
    // they are, `t` faces the goal the proof says to split.
    if !run.targets.is_empty()
        && let Some(split) = named_target(cx, run)?
    {
        return Ok(Closers::Named(Box::new(split)));
    }
    let mut failed_body = None;
    if let Some(body) = &run.body {
        match case_phase(&g, "then t", || by_body(cx, run, body, goal))? {
            Ok(term) => return Ok(Closers::Closed(term)),
            Err(e) => failed_body = Some(e),
        }
    }
    // A conjunction whose parts each close as above (SW-4472). After `t`,
    // so a case `t` closed keeps its proof; before the splits, which a goal
    // already proved doesn't need (a closed conjunction took 46 ms of
    // splitting hypotheses, against 2 for the pair).
    if let Some(term) = case_phase(&g, "by the goal's parts", || by_parts(cx, goal))? {
        run.closed.borrow_mut().hypothesis += 1;
        return Ok(Closers::Closed(term));
    }
    // After the closers and `t`: a case they close at this node keeps its
    // proof. One closed deeper (after a split, an implication or `arithmetic`)
    // now goes through the substitution first, so its term changes.
    if let Some(term) = case_phase(&g, "substitute", || {
        substitute(cx, run, goal, Equations::Facts)
    })? {
        return Ok(Closers::Closed(term));
    }
    if let Some(term) = case_phase(&g, "apply guarded", || apply_guarded(cx, run, goal))? {
        return Ok(Closers::Closed(term));
    }
    // Only in the last tries, and last of its closers: a case that closes
    // another way keeps that proof.
    if run.last != Last::No {
        if let Some(term) = case_phase(&g, "a type with no values", || no_values(cx, goal))? {
            run.closed.borrow_mut().contradiction += 1;
            return Ok(Closers::Closed(term));
        }
    } else if !run.wants.closing.get() && empty_variable(cx)?.is_some() {
        run.wants.closing.set(true);
    }
    if run.last != Last::Written
        && run.targets.is_empty()
        && !run.past_written.get()
        && says_what_a_variable_is(cx)?
    {
        run.wants.written.set(true);
        run.past_written.set(true);
    }
    if !run.targets.is_empty() {
        return Ok(Closers::Rest(failed_body));
    }
    Ok(Closers::Open(failed_body))
}

/// What [`node_choice`] found to do with a case.
enum Choice {
    Closed(Term),
    /// Split the hypothesis `A ∨ B` at this level.
    Or(usize),
    /// Split on this atom.
    On(Box<Atom>),
    /// Split on this atom, which the goal isn't stuck on
    /// (docs/proposals/decide.md §6.1.3).
    Fallback(Box<Atom>),
}

/// [`node`]'s second half: which split `cases` finds, and the steps for a
/// case that would otherwise be open.
#[inline(never)]
fn node_choice(
    cx: &mut Ctx,
    run: &Rc<Run>,
    goal: &Value,
    failed_body: Option<Diagnostic>,
) -> Result<Choice> {
    if matches!(force(&cx.g(), goal.clone())?, Value::Pi(..)) {
        if run.manner.binders
            && let Some(term) = case_phase(&cx.g(), "introduce", || introduce(cx, run, goal))?
        {
            return Ok(Choice::Closed(term));
        }
        let mut met = Some(run);
        while let Some(run) = met {
            run.met_binders.set(true);
            met = run.outer.as_ref();
        }
    }
    // Where the case would split: the facts inside the hypotheses' `∧`s
    // that a closer or a split here reads, bound as facts of their own.
    // Not before, so a case closed above keeps its proof.
    // Before any split: a hypothesis that equates two different numbers
    // (`made: 200 = 201`, once a status computes) closes the case, where the
    // splits would go on taking apart whatever else is stuck (SW-7981).
    // `arithmetic` is asked only with such a hypothesis in scope, and not
    // again in this try once it couldn't close a case from one.
    if !run.false_equation_failed.get() && false_number_equation(cx)? {
        let found = case_phase(&cx.g(), "arithmetic", || {
            crate::omega::prove_case(cx, goal, run.span)
        })?;
        if let Some(term) = found {
            run.closed.borrow_mut().omega += 1;
            return Ok(Choice::Closed(term));
        }
        run.false_equation_failed.set(true);
    }
    let g = cx.g();
    if let Some(term) = case_phase(&g, "different literals", || by_different_literals(cx, goal))? {
        run.closed.borrow_mut().contradiction += 1;
        return Ok(Choice::Closed(term));
    }
    // Before any split too, and after `t` and the closers, so a case they
    // close keeps its proof, and `t` settles what the goal leaves unknown.
    if let Some(term) = case_phase(&g, KNOWN_VALUE, || by_known_value(cx, run, goal))? {
        return Ok(Choice::Closed(term));
    }
    if run.manner.near == Near::Only
        && let Some(term) = case_phase(&g, "by decision", || near::by_decision(cx, run, goal))?
    {
        run.closed.borrow_mut().decision += 1;
        return Ok(Choice::Closed(term));
    }
    if let Some(term) = case_phase(&g, "open parts", || open_parts(cx, run, goal))? {
        return Ok(Choice::Closed(term));
    }
    if run.or_first
        && let Some(level) = case_phase(&g, "or hypothesis", || or_hypothesis(cx, run, goal))?
    {
        // Number by number may close each case with the value whole, and the
        // rest of the range at once, where splitting the value first makes as
        // many cases again for each of its own. So that is left to a try of
        // its own.
        if (run.manner.ranges || !run.wants.ranges.get())
            && crate::omega::is_long_disjunction(cx, &cx.types[level])?
            && let Some(atom) = range_split(cx, run)?
        {
            return Ok(Choice::On(Box::new(atom)));
        }
        return Ok(Choice::Or(level));
    }
    if run.body.is_some()
        && let Some(atom) = visible_condition(cx, run, goal)?
    {
        return Ok(Choice::On(Box::new(atom)));
    }
    let (atom, stuck, fallback, last_resort) = find_split(cx, run, goal)?;
    if let Some(atom) = atom {
        // Splitting on the goal's own side (`Nat.leq a b = True` into
        // `True = True` and `False = True`) is the last resort: `arithmetic` may
        // prove it whole, which is one case instead of two.
        if (atom.side || run.thrifty)
            && let Some(term) = case_phase(&g, "arithmetic", || {
                crate::omega::prove_case(cx, goal, run.span)
            })?
        {
            run.closed.borrow_mut().omega += 1;
            return Ok(Choice::Closed(term));
        }
        return Ok(Choice::On(Box::new(atom)));
    }
    let found = case_phase(&g, "arithmetic", || {
        crate::omega::prove_case(cx, goal, run.span)
    })?;
    if let Some(term) = found {
        run.closed.borrow_mut().omega += 1;
        return Ok(Choice::Closed(term));
    }
    // Only a case that would otherwise be open reaches the steps below, so
    // a proof that `cases` gave before them keeps its term.
    let decided = case_phase(&g, "by decision", || decide_case(cx, run, goal))?;
    if let Decided::Yes(term) = decided {
        run.closed.borrow_mut().decision += 1;
        return Ok(Choice::Closed(term));
    }
    // Everything above saw the goal as it stands, so a `Π` goal that a
    // hypothesis, `arithmetic` or `t` proves whole keeps that proof; only a case
    // that would otherwise be open goes on to have its binders introduced.
    if let Some(term) = case_phase(&g, "introduce", || introduce(cx, run, goal))? {
        return Ok(Choice::Closed(term));
    }
    // An implication applied to a part of a hypothesis (SW-4472), only
    // where the case would otherwise be open or split anyway, and only to
    // close it there: so the cases `cases` closed before keep their proofs.
    if let Some(term) = case_phase(&g, "apply an implication", || apply_to_part(cx, run, goal))? {
        run.closed.borrow_mut().hypothesis += 1;
        return Ok(Choice::Closed(term));
    }
    // The last resort (SW-3752): what the goal, or a hypothesis, is stuck on
    // that `cases` doesn't otherwise split: a number compared with numbers
    // (a character pattern's code), or a value of a recursive type, once.
    // Only a case that would otherwise be open or a fallback gets here, so
    // a proof `cases` gave before keeps its term.
    if let Some(atom) = last_resort {
        return Ok(Choice::On(Box::new(atom)));
    }
    // Before the fallback, whose split says nothing of such a value.
    if let Some(atom) = range_split(cx, run)? {
        return Ok(Choice::On(Box::new(atom)));
    }
    // The fallback (docs/proposals/decide.md §6.1.3): the goal isn't stuck
    // on anything splittable, so split a variable it mentions anyway, the
    // one whose split makes the fewest cases, ties to the latest bound. In
    // each case it is a constructor, which may let a closer finish.
    if let Some(atom) = fallback {
        return Ok(Choice::Fallback(Box::new(atom)));
    }
    // What an earlier split's own equation is still stuck on (SW-4226):
    // after `5 <= level tok` is split, the case `(5 <= level tok) = True`
    // has the goal `True = False`, which mentions nothing, while the
    // comparison, which the search took whole, still waits for `tok`.
    // Splitting `tok` computes the equation in each case, and the cases
    // where it is false contradict it. Only in the second try, and only in
    // a case that would otherwise be open: the first try is as it was, so
    // its proofs keep their terms and a failure it reports doesn't turn
    // into running out of steps, which would skip the second try.
    let under_split = if run.thrifty {
        find_under_split(cx, run)?
    } else {
        None
    };
    if let Some(atom) = under_split {
        return Ok(Choice::On(Box::new(atom)));
    }
    // What a split before says that a variable is (SW-9397). Here, where the
    // case would otherwise be open, since most cases close without it, and
    // copying the hypotheses at each costs more than it saves.
    if let Some(term) = case_phase(&g, "substitute by a split", || {
        substitute(cx, run, goal, Equations::Splits)
    })? {
        return Ok(Choice::Closed(term));
    }
    // Only where the case would otherwise fail (docs/proposals/cases-closing.md
    // §4.1, step 3): so every case closed before keeps its proof, and a
    // proof that splits a lot pays nothing at the cases it closes.
    if let Some(term) = case_phase(&g, "decided false", || decided_false(cx, run, goal))? {
        run.closed.borrow_mut().contradiction += 1;
        return Ok(Choice::Closed(term));
    }
    if let Some(void) = case_phase(&g, "denied", || {
        match crate::denied::void(cx, visible(cx).into_iter())? {
            None => crate::denied_test::void(cx, visible(cx).into_iter()),
            found => Ok(found),
        }
    })? && !holds_unknown(cx, goal)?
    {
        run.closed.borrow_mut().contradiction += 1;
        return Ok(Choice::Closed(absurd(cx, void, goal)?));
    }
    // Then an `∃` hypothesis opened, there for the same reason.
    if let Some(term) = case_phase(&g, "open an `∃`", || open_exists(cx, run, goal))? {
        return Ok(Choice::Closed(term));
    }
    // Then the goal's own shape: an `∨` by a side, an `↔` by its two
    // directions; there for the same reason.
    if let Some(term) = case_phase(&g, "the goal's sides", || goal_sides(cx, run, goal))? {
        return Ok(Choice::Closed(term));
    }
    let refuted = case_phase(&g, "values that refute it", || {
        refuted::shows_false(cx, run, goal)
    });
    run.wants.refuted.set(refuted);
    let error = open_error(cx, run, goal, stuck, failed_body, decided)?;
    if refuted {
        if run.looks.get() > 1 {
            *run.refuted_by.borrow_mut() = Some(error.clone());
        }
        return Err(error);
    }
    if run.last_without_written_fails() {
        run.wants.open_without_written.set(true);
    }
    // The near try has failed by now, and its other cases say nothing that the
    // tries after it don't: they fail at once.
    if run.manner.near == Near::Only {
        run.over.set(true);
    }
    Err(error)
}

/// [`node`]'s try of the proof's `t` on the case: the proof, or why `t`
/// failed, with the attempt undone. Out of line, as are [`node`]'s other
/// steps that don't split, so that the frame each case's splits stand on
/// stays small (SW-6782).
#[inline(never)]
fn by_body(cx: &mut Ctx, run: &Run, body: &Expr, goal: &Value) -> Result<Result<Term>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let warnings = cx.e.attempt.lambda_warnings.borrow().len();
    let queued = cx.e.attempt.obligations.borrow().len();
    let mark = cx.mark();
    run.tried.set(run.tried.get() + 1);
    run.left_by_term.take();
    let was = run.turn_to(cx, Doing::Term);
    // `t`'s `[auto]` arguments are proved only at the end of the
    // declaration, in the context of this case; one that already fails
    // here fails `t`, so the case splits and `t` is tried again with the
    // split's equation in scope (SW-7005).
    let checked = named_aliases(cx, run).and_then(|aliases| {
        let term = crate::check::check(cx, body, goal)?;
        match cx.e.failing_obligation(queued)? {
            Some(e) => Err(e),
            None => Ok((term, aliases)),
        }
    });
    cx.reset(mark);
    run.turn_to(cx, was);
    match checked {
        Ok((mut term, aliases)) => {
            for (name, ty, value) in aliases.into_iter().rev() {
                term = Term::let_(name, ty, value, term);
            }
            run.closed.borrow_mut().term += 1;
            run.left_by_term.take();
            Ok(Ok(term))
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) => {
            crate::trace::truncate(&mut cx.e.attempt.branch_errors.borrow_mut(), errors);
            // The warnings are the attempt's own, as its errors are: the case
            // closes another way, and `t`'s real error is what `open_case`
            // reports if nothing does.
            crate::trace::truncate(&mut cx.e.attempt.lambda_warnings.borrow_mut(), warnings);
            snapshot.restore(cx);
            if run.left_open.borrow().is_none()
                && let Some(mut left) = run.left_by_term.take()
            {
                left.outer = path(cx, run.span, &[], true);
                *run.left_open.borrow_mut() = Some(left);
            }
            Ok(Err(e))
        }
    }
}

/// What [`node`] would split: the atom the goal or a hypothesis is stuck
/// on, what it is stuck on that can't be split, the fallback (only without
/// an atom), and the last resort.
type FoundSplit = (Option<Atom>, Option<Stuck>, Option<Atom>, Option<Atom>);

/// [`node`]'s search for what to split ([`Finder`]), out of line.
#[inline(never)]
fn find_split(cx: &Ctx, run: &Run, goal: &Value) -> Result<FoundSplit> {
    let g = cx.g();
    let mut finder = Finder::new(cx, run);
    let atom = case_phase(&g, "find: walk", || finder.find(goal))?;
    let fallback = match atom {
        None => finder.fallback()?,
        Some(_) => None,
    };
    Ok((
        atom,
        finder.stuck.take(),
        fallback,
        finder.last_resort.take(),
    ))
}

/// What a value that a fact has in a long range waits for: `(if n < 1 then 1
/// else n) ∈ 1 ..< 700` computes to one equation for each number, and is split
/// as one of them would be.
#[inline(never)]
fn find_in_range(cx: &Ctx, run: &Run) -> Result<Option<Atom>> {
    Finder::new(cx, run).in_range()
}

/// [`find_in_range`] in the try that splits it ([`ranges_try`]). The others
/// note that there is one, and go on: what they prove keeps its proof.
fn range_split(cx: &Ctx, run: &Run) -> Result<Option<Atom>> {
    if !run.manner.ranges && run.wants.ranges.get() {
        return Ok(None);
    }
    let found = find_in_range(cx, run)?;
    if found.is_some() && !run.manner.ranges {
        run.wants.ranges.set(true);
        return Ok(None);
    }
    Ok(found)
}

/// [`Finder::under_split`], out of line for [`node`].
#[inline(never)]
fn find_under_split(cx: &Ctx, run: &Run) -> Result<Option<Atom>> {
    Finder::new(cx, run).under_split()
}

/// The note on a goal that [`decide_case`] found false.
fn false_note(cx: &Ctx, run: &Run, goal: &Value) -> Result<String> {
    let member = crate::omega::in_range(cx, goal, run.span, true)?;
    Ok(match member.filter(|member| member.holds == Some(false)) {
        Some(member) => format!(
            "the value is `{}` in this case, which isn't in `{}`",
            member.value, member.range
        ),
        None => "the goal's decision procedure says it is false".to_string(),
    })
}

/// The error for a case [`node`] couldn't close or split, out of line.
#[inline(never)]
fn open_error(
    cx: &mut Ctx,
    run: &Run,
    goal: &Value,
    stuck: Option<Stuck>,
    failed_body: Option<Diagnostic>,
    decided: Decided,
) -> Result<Diagnostic> {
    let error = open_case(cx, run, goal, stuck, failed_body);
    Ok(match decided {
        Decided::No if !visibly_false(cx, goal)? => error.with_note(false_note(cx, run, goal)?),
        _ => error,
    })
}

// `cases x, y then t` (SW-4474): the splits the proof names.

/// What a named split takes apart: a variable of data type `d` at a level,
/// into its constructors, or the `∨` hypothesis at a level into its sides.
#[derive(Clone, Copy)]
enum NamedSplit {
    Data(usize, DataId),
    Or(usize),
}

/// A named split to make: what, the index of the target it comes from, and
/// how the budget error shows it.
struct Planned {
    split: NamedSplit,
    root: usize,
    shown: String,
}

/// What `target` names, checked before the first case: a variable or
/// hypothesis in scope, of a type `cases` can split, or whose type mentions
/// another of `targets`, so that it may become one once that is split
/// (`connects: Connects shape d` in `cases shape, connects`); where it still
/// isn't, the error is the one a case gives ([`unsplittable_target`]).
fn named_kind(cx: &Ctx, target: &ast::Name, targets: &[ast::Name]) -> Result<()> {
    let Some(level) = cx.lookup(&target.text) else {
        return Err(Diagnostic::error(
            "E-CASES",
            format!("`{}` isn't a variable or hypothesis in scope", target.text),
        )
        .with_label(target.span, "not in scope here")
        .with_note(
            "`cases x then t` splits a variable or hypothesis of the proof; to split a value \
             computed from them, write `match e with`",
        ));
    };
    match classify(cx, level) {
        Ok(NamedSplit::Data(_, d)) => {
            cx.e.check_abstract(d, target.span, crate::abstract_types::Use::Match)
        }
        Ok(NamedSplit::Or(_)) => Ok(()),
        Err(why) => {
            if depends_on_target(cx, level, targets)? {
                return Ok(());
            }
            let error = unsplittable(target, &why);
            Err(match force(&cx.g(), cx.types[level].clone())? {
                Value::Eq(..) => error.with_note(
                    "an equation isn't split: where its sides can never be equal, `cases` alone, \
                     without a name, proves the goal from it",
                ),
                _ => error,
            })
        }
    }
}

/// `E-CASES` for a named target that can't be split, `why` with the type it
/// has.
fn unsplittable(target: &ast::Name, why: &str) -> Diagnostic {
    Diagnostic::error(
        "E-CASES",
        format!("`{}` can't be split: {why}", target.text),
    )
    .with_label(target.span, "named here")
    .with_note(
        "`cases x then t` splits data into its constructors (a `Bool` into `True` and \
         `False`) and an `∨` hypothesis into its two sides",
    )
}

/// Whether the type of the value at `level` mentions another named target,
/// whose split may change it.
fn depends_on_target(cx: &Ctx, level: usize, targets: &[ast::Name]) -> Result<bool> {
    let mentioned = crate::matching::free_levels(&cx.quote_folded(&cx.types[level])?, cx.level());
    Ok(targets.iter().any(|t| {
        cx.lookup(&t.text)
            .is_some_and(|other| other != level && mentioned.contains(&other))
    }))
}

/// A target no split made splittable, in a case nothing else closes: the
/// error it would have given before the first case, with its type as the
/// case has it.
fn stranded_target(cx: &Ctx, run: &Run) -> Option<Diagnostic> {
    run.targets.iter().find_map(|target| {
        let level = cx.lookup(&target.text)?;
        classify(cx, level)
            .err()
            .map(|why| unsplittable(target, &why))
    })
}

/// How the value at `level` splits, or why it can't.
fn classify(cx: &Ctx, level: usize) -> std::result::Result<NamedSplit, String> {
    let g = cx.g();
    let ty =
        force(&g, cx.types[level].clone()).map_err(|_| "its type can't be read".to_string())?;
    // Shown only for a reason: a type can be large (a disjunction forty
    // deep), and printing it is a recursion over it (SW-6809).
    let shown = || cx.show(&ty);
    let Value::Data(d, args) = &ty else {
        return Err(format!(
            "its type `{}` isn't data, an `∨` or a `Bool`",
            shown()
        ));
    };
    if g.env.registry().is_data(Builtin::Or, *d) && args.len() == 2 {
        return Ok(NamedSplit::Or(level));
    }
    let data = g.data(*d);
    if data.sort() == Sort::Prop {
        return Err(format!(
            "it is a proof of `{}`, a proposition other than an `∨`",
            shown()
        ));
    }
    if !data.indices().is_empty() {
        return Err(format!(
            "its type `{}` is an indexed family, which `cases` doesn't split; write the \
             `match` by hand",
            shown()
        ));
    }
    if data.ctors().is_empty() {
        return Err(format!("its type `{}` has no constructors", shown()));
    }
    Ok(NamedSplit::Data(level, *d))
}

/// The first named value not split yet in this case, in the order written.
fn named_target(cx: &Ctx, run: &Run) -> Result<Option<Planned>> {
    let finder = Finder::new(cx, run);
    for (root, target) in run.targets.iter().enumerate() {
        // A value a substitution replaced is no longer in scope.
        let Some(level) = cx.lookup(&target.text) else {
            continue;
        };
        let Ok(split) = classify(cx, level) else {
            continue;
        };
        let open = match split {
            NamedSplit::Data(..) => !finder.is_known(&cx.env[level])?,
            NamedSplit::Or(_) => !run.split_ors.borrow().contains(&cx.names[level]),
        };
        if open {
            return Ok(Some(Planned {
                split,
                root,
                shown: format!("`{}`", target.text),
            }));
        }
    }
    // A side of a named `∨` that is an `∨` in turn: `A ∨ B ∨ C` is split
    // into its three cases before `t` is tried, as one split.
    let facts = run.named_facts.borrow().clone();
    for (name, root) in facts.into_iter().rev() {
        let Some(level) = cx.lookup(&name) else {
            continue;
        };
        if let Ok(NamedSplit::Or(level)) = classify(cx, level)
            && !run.split_ors.borrow().contains(&cx.names[level])
        {
            return Ok(Some(Planned {
                split: NamedSplit::Or(level),
                root,
                shown: format!("a side of `{}`", run.targets[root].text),
            }));
        }
    }
    Ok(None)
}

/// Makes the named split `planned`.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn named_split(cx: &mut Ctx, run: &Rc<Run>, planned: Box<Planned>, goal: &Value) -> Result<Term> {
    let (split, root) = (planned.split, planned.root);
    *run.splitting.borrow_mut() = Some(planned.shown);
    match split {
        NamedSplit::Data(level, d) => split_on(
            cx,
            run,
            Box::new(Atom {
                value: cx.env[level].clone(),
                d,
                side: false,
                numbers: None,
                inside_read: false,
            }),
            goal,
            false,
        ),
        NamedSplit::Or(level) => split_disjunction(cx, run, level, goal, Some(root)),
    }
}

/// In a case of `cases x then t`, each named data value split on the way
/// here, bound under its own name to what the case says it is (`d` to
/// `False`, `edge` to `Plain (Some w)`), so that `t` naming it agrees with
/// the goal, which has the constructor in its place. Each is a local
/// definition, returned as the `let`s to wrap `t`'s term in.
fn named_aliases(cx: &mut Ctx, run: &Run) -> Result<Vec<(Name, Term, Term)>> {
    let mut aliases = Vec::new();
    for target in &run.targets {
        let Some(level) = cx.lookup(&target.text) else {
            continue;
        };
        let Ok(NamedSplit::Data(..)) = classify(cx, level) else {
            continue;
        };
        let value = case_value(cx, &cx.env[level], 32)?;
        if matches!(&value, Value::Neutral(Head::Var(l, _, _), spine) if *l == level && spine.is_empty())
        {
            continue;
        }
        let ty = cx.types[level].clone();
        let (ty_term, value_term) = (cx.quote_folded(&ty)?, cx.quote_folded(&value)?);
        let name = Name::from(target.text.as_str());
        cx.define(
            Some(&target.text),
            name.clone(),
            ty,
            ty_term.clone(),
            value_term.clone(),
        )?;
        aliases.push((name, ty_term, value_term));
    }
    Ok(aliases)
}

/// `value` as this case's split equations say it is: a variable a split
/// equation (the latest copy) gives a constructor form for is that form,
/// with its fields given the same way, `depth` levels deep.
fn case_value(cx: &Ctx, value: &Value, depth: usize) -> Result<Value> {
    let g = cx.g();
    let value = force(&g, value.clone())?;
    if depth == 0 {
        return Ok(value);
    }
    match &value {
        Value::Neutral(Head::Var(level, _, _), spine) if spine.is_empty() => {
            for l in (0..cx.level()).rev() {
                if !is_equation(cx, l) || stale(cx, l) {
                    continue;
                }
                let Value::Eq(_, lhs, rhs) = force(&g, cx.types[l].clone())? else {
                    continue;
                };
                if matches!(force(&g, (*lhs).clone())?, Value::Neutral(Head::Var(x, _, _), s) if x == *level && s.is_empty())
                {
                    return case_value(cx, &rhs, depth - 1);
                }
            }
            Ok(value)
        }
        Value::Ctor(d, c, args) => {
            let args: Vec<Value> = args
                .iter()
                .map(|a| case_value(cx, a, depth - 1))
                .collect::<Result<_>>()?;
            Ok(Value::Ctor(*d, *c, args.into()))
        }
        _ => Ok(value),
    }
}

/// The variables a constructor form holds, its own fields' fields too, in the
/// order first written: one may come again, but not from fields the form
/// shares. The fields still to look at are on the heap, as a value can be as
/// deep as a list is long.
fn ctor_vars(g: &Ev, value: &Value) -> Result<Vec<usize>> {
    let mut found = Vec::new();
    let mut met = Met::new();
    let mut pending = vec![value.clone()];
    while let Some(value) = pending.pop() {
        let value = force(g, value)?;
        match &value {
            Value::Neutral(Head::Var(level, _, _), spine) if spine.is_empty() => found.push(*level),
            Value::Ctor(_, _, args) if met.first(args, &value) => {
                pending.extend(args.iter().rev().cloned());
            }
            _ => {}
        }
    }
    Ok(found)
}

/// The fields of the named splits so far, transitively (a field of a
/// field), each with the target it comes from, in the order split.
fn named_fields(cx: &Ctx, run: &Run) -> Result<Vec<(usize, usize)>> {
    let g = cx.g();
    let mut found: Vec<(usize, usize)> = Vec::new();
    for (root, target) in run.targets.iter().enumerate() {
        if let Some(level) = cx.lookup(&target.text) {
            found.push((level, root));
        }
    }
    let equations: Vec<usize> = (0..cx.level()).filter(|&l| is_equation(cx, l)).collect();
    let mut done = vec![false; equations.len()];
    loop {
        let mut grew = false;
        for (i, &level) in equations.iter().enumerate() {
            if done[i] {
                continue;
            }
            let Value::Eq(_, l, r) = force(&g, cx.types[level].clone())? else {
                done[i] = true;
                continue;
            };
            let Value::Neutral(Head::Var(left, _, _), spine) = force(&g, (*l).clone())? else {
                done[i] = true;
                continue;
            };
            let Some(&(_, root)) = found.iter().find(|(f, _)| *f == left && spine.is_empty())
            else {
                continue;
            };
            done[i] = true;
            grew = true;
            for var in ctor_vars(&g, &r)? {
                if !found.iter().any(|(f, _)| *f == var) {
                    found.push((var, root));
                }
            }
        }
        if !grew {
            break;
        }
    }
    Ok(found)
}

/// The deeper splits a case may still make once every named value is
/// split: the fields of their splits not split yet, of a type `cases`
/// splits (data that isn't recursive, a record too) and mentioned by the
/// goal or a hypothesis, in the order split; each with how it is shown.
fn named_candidates(cx: &Ctx, run: &Run, goal: &Value) -> Result<Vec<Planned>> {
    let g = cx.g();
    let n = cx.level();
    let finder = Finder::new(cx, run);
    let mut mentioned = crate::matching::free_levels(&cx.quote_folded(goal)?, n);
    for level in visible(cx) {
        if !is_equation(cx, level) {
            mentioned.extend(crate::matching::free_levels(
                &cx.quote_folded(&cx.types[level])?,
                n,
            ));
        }
    }
    let mut out = Vec::new();
    for (level, root) in named_fields(cx, run)? {
        if !mentioned.contains(&level) || stale(cx, level) || is_equation(cx, level) {
            continue;
        }
        let Value::Data(d, _) = force(&g, cx.types[level].clone())? else {
            continue;
        };
        if finder.ctors(d).is_none() || finder.is_known(&cx.env[level])? {
            continue;
        }
        let field = cx.show(&cx.env[level]);
        out.push(Planned {
            split: NamedSplit::Data(level, d),
            root,
            shown: format!(
                "`{field} : {}`, a field of `{}`",
                cx.show(&cx.types[level]),
                run.targets[root].text
            ),
        });
    }
    Ok(out)
}

/// A case of `cases x, y then t` with every named value split, that
/// neither the closers nor `t` closed: a field of a named split is split
/// further, the one the goal is stuck on first; otherwise
/// `arithmetic`, deciding the goal, introducing its binders and applying an
/// implication are tried, as `cases` tries them; then any field still
/// mentioned. Nothing the proof didn't name is split.
#[inline(never)]
fn named_rest(
    cx: &mut Ctx,
    run: &Rc<Run>,
    goal: &Value,
    failed_body: Option<Diagnostic>,
) -> Result<Term> {
    let g = cx.g();
    if let Some(term) = case_phase(&g, KNOWN_VALUE, || by_known_value(cx, run, goal))? {
        return Ok(term);
    }
    let mut candidates = named_candidates(cx, run, goal)?;
    if !candidates.is_empty() {
        let atom = Finder::new(cx, run).find(goal)?;
        let stuck_on = atom.and_then(|atom| match guess::force(&g, &atom.value)? {
            Value::Neutral(Head::Var(level, _, _), spine) if spine.is_empty() => Some(level),
            _ => None,
        });
        if let Some(at) = candidates
            .iter()
            .position(|c| matches!(c.split, NamedSplit::Data(l, _) if Some(l) == stuck_on))
        {
            return named_split(cx, run, Box::new(candidates.swap_remove(at)), goal);
        }
    }
    let found = case_phase(&g, "arithmetic", || {
        crate::omega::prove_case(cx, goal, run.span)
    })?;
    if let Some(term) = found {
        run.closed.borrow_mut().omega += 1;
        return Ok(term);
    }
    let decided = case_phase(&g, "by decision", || decide_case(cx, run, goal))?;
    if let Decided::Yes(term) = decided {
        run.closed.borrow_mut().decision += 1;
        return Ok(term);
    }
    if let Some(term) = case_phase(&g, "introduce", || introduce(cx, run, goal))? {
        return Ok(term);
    }
    if let Some(term) = case_phase(&g, "apply an implication", || apply_to_part(cx, run, goal))? {
        run.closed.borrow_mut().hypothesis += 1;
        return Ok(term);
    }
    if !candidates.is_empty() {
        return named_split(cx, run, Box::new(candidates.remove(0)), goal);
    }
    // Only where the case would otherwise fail (docs/proposals/cases-closing.md
    // §4.1, step 3): so every case closed before keeps its proof, and a
    // proof that splits a lot pays nothing at the cases it closes.
    if let Some(term) = case_phase(&g, "decided false", || decided_false(cx, run, goal))? {
        run.closed.borrow_mut().contradiction += 1;
        return Ok(term);
    }
    // Then an `∃` hypothesis opened, there for the same reason.
    if let Some(term) = case_phase(&g, "open an `∃`", || open_exists(cx, run, goal))? {
        return Ok(term);
    }
    if let Some(term) = case_phase(&g, "the goal's sides", || goal_sides(cx, run, goal))? {
        return Ok(term);
    }
    if let Some(error) = stranded_target(cx, run) {
        return Err(error);
    }
    let error = open_case(cx, run, goal, None, failed_body);
    Err(match decided {
        Decided::No if !visibly_false(cx, goal)? => error.with_note(false_note(cx, run, goal)?),
        _ => error,
    })
}

/// Whether `goal` is an equation between two constructors or literals
/// (`False = True`), which the note on the goal shows to be false already.
fn visibly_false(cx: &Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    Ok(match force(&g, goal.clone())? {
        Value::Eq(_, l, r) => {
            is_ctor_form(&force(&g, (*l).clone())?) && is_ctor_form(&force(&g, (*r).clone())?)
        }
        _ => false,
    })
}

/// What the decision closer made of a goal.
enum Decided {
    /// Its decision procedure's test is `True`: the proof.
    Yes(Term),
    /// The test is `False`. The case isn't failed for that: its hypotheses may
    /// still contradict each other (decide/closer_order.sw,
    /// `falseGoalImpossibleCase`), which a later step may show.
    No,
    /// No procedure was found, or running it got stuck.
    Unknown,
}

/// The error that ends a try at a case found too large to write out, by a
/// [recoverable](crate::undo::recoverable) error, as at one too large to
/// split: [`large_try`] may go on where this one can't.
fn too_large_here(cx: &Ctx, run: &Run) -> Diagnostic {
    crate::undo::recovered(cx);
    run.wants.large.set(true);
    run.over.set(true);
    run.over_size.set(true);
    *run.open_at.borrow_mut() = Some(path(cx, run.span, &[], true));
    Diagnostic::cases_budget("over budget")
}

/// [`by_decision`] in a case of a `cases`. Where the goal is too large for
/// that, which can take most of a try's steps to find out, the try ends as at
/// a case too large to split, and [`large_try`], for which there is nothing to
/// decide in such a case, may go on.
#[inline(never)]
fn decide_case(cx: &mut Ctx, run: &Run, goal: &Value) -> Result<Decided> {
    if run.manner.large && too_large_to_split(cx, run, goal, LARGE_NODES)? {
        return Ok(Decided::Unknown);
    }
    // One that holds is `arithmetic`'s, which has had the case by now.
    if let Some(member) = crate::omega::in_range(cx, goal, run.span, false)? {
        match member.holds {
            Some(true) => {}
            Some(false) => return Ok(Decided::No),
            None => return Ok(Decided::Unknown),
        }
    }
    run.deciding.set(true);
    let decided = by_decision(cx, goal);
    match decided {
        Err(e) if crate::undo::recoverable(cx, &e) => {
            run.deciding.set(false);
            Err(too_large_here(cx, run))
        }
        // Left set where the steps ran out.
        Err(e) => Err(e),
        Ok(decided) => {
            run.deciding.set(false);
            Ok(decided)
        }
    }
}

/// The decision closer (docs/proposals/decide.md §6.1.2): the goal's
/// decision procedure, found as `auto` finds one (`auto::decide`), run now,
/// and when its test is `True` the proof `d.sound byComputing` (`auto::from_yes`).
/// Where the test is stuck and the case says that it is `True`, that is the
/// proof of it ([`near::known_test`]).
///
/// Trust: nothing new enters the trusted base. The term is the one `auto`
/// writes for `[auto h: P]`; the kernel checks it by running `d` again
/// itself, as it does for `auto`, so running it here is only to choose the
/// closer and to say what happened, never what is believed.
fn by_decision(cx: &mut Ctx, goal: &Value) -> Result<Decided> {
    let goal = force(&cx.g(), goal.clone())?;
    if !is_proposition(cx, &goal)? {
        return Ok(Decided::Unknown);
    }
    let mut no = false;
    let found = crate::undo::transaction(cx, |cx| {
        let decision = match crate::auto::decide(cx, &goal, 0) {
            Ok(decision) => decision,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => return Ok(None),
        };
        match crate::auto::verdict(cx, &decision)? {
            Some(true) => crate::auto::from_yes(cx, &goal, decision).map(Some),
            Some(false) => {
                no = true;
                Ok(None)
            }
            None => match near::known_test(cx, &decision)? {
                Some(fact) => crate::auto::from_test(cx, &goal, decision, fact).map(Some),
                None => Ok(None),
            },
        }
    })?;
    Ok(match found {
        Some(term) => Decided::Yes(term),
        None if no => Decided::No,
        None => Decided::Unknown,
    })
}

/// A fact with no variables that its decision procedure says is false
/// (docs/proposals/cases-closing.md §4.1, step 3, as Lean's `contradiction`
/// does for a decidable false proposition): `held: ¬(Up = Up ∧ Right =
/// Right)`, or `"ab" = "ac"`, which no other closer reads. The proof is
/// `Decidable.refute d byComputing held`, which the kernel checks by
/// running `d`'s test again.
///
/// Only a fact with no variables (and no unknowns): one that mentions a
/// variable is the splits' and the other closers' to settle, and a decision
/// that happens to compute in spite of it isn't asked.
fn decided_false(cx: &mut Ctx, run: &Run, goal: &Value) -> Result<Option<Term>> {
    for level in visible(cx) {
        let g = cx.g();
        let ty = force(&g, cx.types[level].clone())?;
        match &ty {
            Value::Data(d, _) if g.data(*d).sort() != Sort::Prop => continue,
            Value::Sort(_) => continue,
            _ => {}
        }
        // As written, so a call that ignores a variable (`k n = 3`) still
        // counts as mentioning it.
        let written = cx.quote_folded(&cx.types[level])?;
        let closed = !written.subterms().any(|(t, under)| match t {
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i >= under,
            Term::Meta(_) => true,
            _ => false,
        });
        if !closed || !is_proposition(cx, &ty)? {
            continue;
        }
        let mut seen = false;
        for other in run.undecided.borrow().iter() {
            if conv(&g, cx.level(), other, &ty)? {
                seen = true;
                break;
            }
        }
        if seen {
            continue;
        }
        let found = crate::undo::transaction(cx, |cx| {
            let decision = match crate::auto::decide(cx, &ty, 0) {
                Ok(decision) => decision,
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => return Ok(None),
            };
            if crate::auto::verdict(cx, &decision)? != Some(false) {
                return Ok(None);
            }
            let refute = Term::app(
                Term::app(
                    Term::app_icit(
                        Term::Def(builtin_def(cx, Builtin::Refute)?),
                        written.clone(),
                        Icit::Implicit,
                    ),
                    decision,
                ),
                Term::Refl,
            );
            let void_proof = Term::app(refute, Term::Var(cx.level() - 1 - level));
            absurd(cx, void_proof, goal).map(Some)
        })?;
        if found.is_some() {
            return Ok(found);
        }
        run.undecided.borrow_mut().push(ty);
    }
    Ok(None)
}

/// The goal's own shape, in a case nothing else closes
/// (docs/proposals/cases-closing.md §4.1, the goal's side): an `A ∨ B` by
/// a side that closes without a split ([`or_side`]), and an `A ↔ B` by its
/// two directions, each this `cases` again under its introduced premise,
/// sharing the run's budget: `{ forward = h => cases, backward = h => cases
/// }`. A direction that fails is the case's error, with its premise in
/// scope.
///
/// Only where the case would otherwise fail, so a proof `cases` gave
/// before keeps its term: `(a == b) = True ↔ a = b` is still split on `a`
/// and `b` and decided.
fn goal_sides(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Option<Term>> {
    if let Some(term) = or_side(cx, goal, 0, &mut None)? {
        run.closed.borrow_mut().hypothesis += 1;
        return Ok(Some(term));
    }
    let g = cx.g();
    let Value::Data(d, _) = force(&g, goal.clone())? else {
        return Ok(None);
    };
    if !g.env.registry().is_data(Builtin::Iff, d) {
        return Ok(None);
    }
    let Some((iff, directions)) = goal_parts(cx, goal)? else {
        return Ok(None);
    };
    let mut proofs = Vec::with_capacity(directions.len());
    for (direction, arrow) in directions.iter().zip(["→", "←"]) {
        let scope = run.origins.borrow().len();
        run.direction.set(Some(arrow));
        let proof = introduce(cx, run, direction);
        run.direction.set(None);
        run.origins.borrow_mut().truncate(scope);
        let proof = proof.map_err(|e| {
            if e.code == "E-CASES" {
                e.with_note(format!(
                    "this is in proving the {arrow} direction of the goal `{}`: `cases` proves \
                     an `↔` as its two directions, each as an implication from its own premise",
                    cx.show(goal)
                ))
            } else {
                e
            }
        })?;
        match proof {
            Some(proof) => proofs.push(proof),
            None => return Ok(None),
        }
    }
    Ok(Some(Term::ctor(iff, 0, proofs)))
}

/// A side of the goal `A ∨ B`, left first, that closes by computing, by a
/// hypothesis or a part of one, or as a conjunction of such parts
/// ([`by_parts`]); a side that is an `∨` in turn is tried the same way.
/// Nothing is split or searched: each side gets those closers once.
///
/// Depth: one frame for each nested `∨`, at most `MAX_CONJUNCTS_DEPTH`.
fn or_side(
    cx: &Ctx,
    goal: &Value,
    depth: usize,
    parts: &mut Option<Parts>,
) -> Result<Option<Term>> {
    if depth >= MAX_CONJUNCTS_DEPTH {
        return Ok(None);
    }
    let g = cx.g();
    let Value::Data(or, args) = force(&g, goal.clone())? else {
        return Ok(None);
    };
    if !g.env.registry().is_data(Builtin::Or, or) || args.len() != 2 {
        return Ok(None);
    }
    for (c, side) in args.iter().enumerate() {
        let mut proof = by_fact(cx, side, parts)?;
        if proof.is_none() {
            proof = by_parts_at(cx, side, 0, parts)?;
        }
        if proof.is_none() {
            proof = or_side(cx, side, depth + 1, parts)?;
        }
        if let Some(proof) = proof {
            return Ok(Some(Term::ctor(or, c, vec![proof])));
        }
    }
    Ok(None)
}

/// The prefix of the names unnamed binders are introduced under: not one a
/// program can write.
const UNNAMED: &str = "%hyp";

/// A goal that is a `Π`, introduced (docs/proposals/decide.md §6.1.1): every
/// leading binder, explicit, implicit and `auto`, whatever its type, bound
/// under its written name, or an unnamed one (`A → B`) under `%hypN`, and
/// the case goes on under them. The proof is one lambda per binder, the
/// term `x y => cases` elaborates to. `None` if the goal isn't a `Π`.
fn introduce(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let mut goal = force(&g, goal.clone())?;
    if !matches!(goal, Value::Pi(..)) {
        return Ok(None);
    }
    let mark = cx.mark();
    let mut binders: Vec<(Name, Icit)> = Vec::new();
    while let Value::Pi(x, icit, dom, cod, _) = goal {
        let var = cx.fresh_var(&dom);
        let name = if &*x == "_" || x.is_empty() {
            let unnamed = cx.names.iter().filter(|n| n.starts_with(UNNAMED)).count();
            Name::from(format!("{UNNAMED}{}", unnamed + 1).as_str())
        } else {
            x.clone()
        };
        cx.bind(&name, (*dom).clone());
        if icit != Icit::Explicit {
            cx.set_kind(icit);
        }
        if let Some(arrow) = run.direction.take() {
            let label = format!("the premise of the {arrow} direction");
            run.origins
                .borrow_mut()
                .push((name.clone(), label.clone(), label));
        }
        binders.push((name, icit));
        goal = force(&g, cod.apply(&g, var)?)?;
    }
    let body = node(cx, run, &goal);
    cx.reset(mark);
    let mut body = body?;
    for (name, icit) in binders.into_iter().rev() {
        body = Term::Lam(name, icit, Rc::new(body), ProofMark::Unknown);
    }
    Ok(Some(body))
}

/// How the hypothesis at `level` is shown: its name, for one introduced
/// from an unnamed binder `hypothesis N (unnamed)`, and for a fact `cases`
/// added (`%factN`, which can't be written) `fact N (added by cases)`.
fn hypothesis_name(cx: &Ctx, level: usize, name: &str) -> String {
    if &*cx.names[level] != name {
        return name.to_string();
    }
    if let Some(n) = name.strip_prefix(UNNAMED) {
        return format!("hypothesis {n} (unnamed)");
    }
    match name.strip_prefix(FACT) {
        Some(n) => format!("fact {n} (added by `cases`)"),
        None => name.to_string(),
    }
}

/// How `E-CASES` shows the hypothesis at `level`: where `cases` got it, if
/// it bound it (`held.right`), else as [`hypothesis_name`].
fn fact_label(cx: &Ctx, run: &Run, level: usize, name: &str) -> String {
    let origins = run.origins.borrow();
    match origins.iter().rev().find(|(n, _, _)| *n == cx.names[level]) {
        Some((_, _, label)) => label.clone(),
        None => hypothesis_name(cx, level, name),
    }
}

/// Where the proof `term` of a fact `cases` took apart comes from, as a
/// path from a hypothesis: `held`, `held.right` (`And.right held`, or the
/// accessor of a record of proofs). `None` for a proof of another shape.
///
/// Depth: one frame for each projection in the part's proof, as deep as the
/// nesting of `∧`s and records that `cases` took apart to reach the part.
/// A hypothesis can compute that nesting; taking it apart is guarded.
fn part_source(cx: &Ctx, run: &Run, term: &Term) -> Option<String> {
    match term {
        Term::Var(i) => {
            let level = cx.level().checked_sub(1 + i)?;
            let name = &cx.names[level];
            let origins = run.origins.borrow();
            if let Some((_, path, _)) = origins.iter().rev().find(|(n, _, _)| n == name) {
                return Some(path.clone());
            }
            cx.name_of_level(level)
                .filter(|n| !n.starts_with('%'))
                .map(str::to_string)
        }
        Term::App(f, x, _) => {
            let mut head = &**f;
            while let Term::App(inner, _, _) = head {
                head = inner;
            }
            let Term::Def(id) = head else {
                return None;
            };
            let name = cx.g().def(*id).name().to_string();
            let field = name.rsplit('.').next()?.to_string();
            Some(format!("{}.{field}", part_source(cx, run, x)?))
        }
        _ => None,
    }
}

/// What names a part of a hypothesis in [`Run::opened`]: the hypothesis's
/// name and the projections to the part, `held.right`, the same on every
/// path through the case (unlike [`part_source`], which shows a fact
/// `cases` bound by where it came from). `None` for a proof of another
/// shape.
///
/// Depth: one frame for each projection in the part's proof, as deep as the
/// nesting of `∧`s and records that `cases` took apart to reach the part.
/// A hypothesis can compute that nesting; taking it apart is guarded.
fn part_key(cx: &Ctx, term: &Term) -> Option<Name> {
    match term {
        Term::Var(i) => Some(cx.names[cx.level().checked_sub(1 + i)?].clone()),
        Term::App(f, x, _) => {
            let mut head = &**f;
            while let Term::App(inner, _, _) = head {
                head = inner;
            }
            let Term::Def(id) = head else {
                return None;
            };
            let name = cx.g().def(*id).name().to_string();
            let field = name.rsplit('.').next()?.to_string();
            Some(Name::from(format!("{}.{field}", part_key(cx, x)?).as_str()))
        }
        _ => None,
    }
}

/// What `cases` doesn't do with the facts of a case it couldn't close, one
/// note each (docs/proposals/cases-closing.md §4.2, §4.7): a proposition
/// stuck on a value `cases` doesn't split, a rule it doesn't apply, and an
/// `∃` goal, whose witness it doesn't choose.
fn unused_fact_notes(cx: &Ctx, run: &Run, goal: &Value) -> Vec<String> {
    let mut notes = Vec::new();
    let g = cx.g();
    for level in 0..cx.level() {
        if is_equation(cx, level) {
            continue;
        }
        let Some(name) = cx.name_of_level(level) else {
            continue;
        };
        if name.starts_with(LAW) || left_out(cx, level) {
            continue;
        }
        let ty = cx.types[level].clone();
        let Ok(forced) = force(&g, ty.clone()) else {
            continue;
        };
        let label = fact_label(cx, run, level, name);
        match &forced {
            Value::Neutral(Head::Def(_), _) => {
                if let Ok(Some((raw, d, _))) = blocker(cx, &forced, true)
                    && (splittable(cx, d).is_none() || recursive(cx, d))
                {
                    let what = g.data(d).name().to_string();
                    let a = if what.starts_with(['A', 'E', 'I', 'O', 'U']) {
                        "an"
                    } else {
                        "a"
                    };
                    notes.push(format!(
                        "`{label}: {}` waits for `{}`, {a} `{what}`, which `cases` doesn't \
                         split here: split it with `match {} with …`",
                        cx.show(&ty),
                        cx.show(&raw),
                        cx.show(&raw),
                    ));
                }
            }
            Value::Pi(x, _, dom, cod, _) if is_proposition(cx, &forced).unwrap_or(false) => {
                // A negation `¬P` is `P → Void`: nothing to chain or apply.
                let void = builtin_data(cx, Builtin::Void).ok();
                let negation = matches!(
                    cod.apply(&g, cx.fresh_var(dom)).and_then(|c| force(&g, c)),
                    Ok(Value::Data(d, _)) if Some(d) == void
                );
                if negation {
                    continue;
                }
                let shown = cx.show(&ty);
                notes.push(if &**x == "_" || x.is_empty() {
                    format!(
                        "`{label}: {shown}` is an implication whose premise isn't known in \
                         this case: `cases` doesn't chain implications, `cases then byFacts` does"
                    )
                } else {
                    format!(
                        "`{label}: {shown}` is a rule `cases` doesn't apply: \
                         `cases then byFacts`"
                    )
                });
            }
            _ => {}
        }
    }
    if let Ok(Value::Data(d, _)) = force(&g, goal.clone())
        && g.env.registry().is_data(Builtin::Exists, d)
    {
        notes.push(
            "the goal is an `∃`, and `cases` doesn't choose a witness: give it as `(witness, cases)`"
                .to_string(),
        );
    }
    notes
}

/// The prefix of the names of the facts `cases` adds: not one a program can
/// write.
const FACT: &str = "%fact";

/// The splits made on the way to this case, oldest first, as shown
/// ([`crate::case_path::shown`]): the latest copy of each. `beside`: what
/// the message shows next to them. `reported`: whether the message may be
/// reported ([`CasePath`]).
fn path(cx: &Ctx, span: Span, beside: &[&Value], reported: bool) -> CasePath {
    CasePath::new(cx, span, path_levels(cx), beside, reported)
}

/// The levels of the equations of [`path`].
fn path_levels(cx: &Ctx) -> Vec<usize> {
    (0..cx.level())
        .filter(|&l| is_equation(cx, l) && cx.name_of_level(l).is_some())
        .collect()
}

/// `cases`' failure where the kernel refuses, for the reason `e`, the type
/// of a helper that one of its splits was lifted as, `draft`: something in
/// that case (a decision's proof, in the goal) is typed by the value split
/// as it was (SW-7868). Found only once the declaration's body is done, so
/// no other split is tried. `None` for a `match` that isn't a split of
/// `cases`.
#[cold]
#[inline(never)]
pub(crate) fn refused_split(
    e: &crate::Elaborator,
    draft: &crate::lift::Draft,
    refusal: &Diagnostic,
) -> Option<Diagnostic> {
    let cx = Ctx::from_parts(
        e,
        draft.env.to_vec(),
        draft.types.to_vec(),
        draft.names.to_vec(),
        draft.span,
    );
    // The split's own equation, not a copy of an earlier one that a written
    // `match` in `t` carries along (a copy keeps the name).
    let own = (draft.base..cx.level())
        .find(|&l| is_equation(&cx, l) && !cx.names[..draft.base].contains(&cx.names[l]))?;
    let value = match force(&cx.g(), cx.types[own].clone()) {
        Ok(Value::Eq(_, a, _)) => cx.show_side(&a),
        _ => return None,
    };
    let before: Vec<usize> = (0..draft.base)
        .filter(|&l| is_equation(&cx, l) && !stale(&cx, l))
        .collect();
    let before = crate::case_path::shown(&cx, &before, &[]);
    let reached = match before.is_empty() {
        true => "it is the first split".to_string(),
        false => format!("the case was reached by the splits {}", before.join(", ")),
    };
    Some(
        Diagnostic::error(
            "E-CASES",
            format!(
                "`cases` can't split `{value}`: the goal or a hypothesis of that case holds a \
                 proof about the value as it is"
            ),
        )
        .with_label(draft.span, "this `cases`")
        .with_note(reached)
        .with_note(format!("the kernel's reason: {}", refusal.message))
        .with_note(
            "split by hand on the call that tests this value, with `cases` in each \
             alternative (`match headers.lookup \"name\" with`, where the lookup compares the \
             keys), or on what a call with abilities did (`match reify (() => …) with`)",
        ),
    )
}

/// The end of the names of the equations of fallback splits.
const FALLBACK: &str = "%fallback";

/// Whether the variable at `level` is the equation of a fallback split.
pub(crate) fn is_fallback(cx: &Ctx, level: usize) -> bool {
    is_equation(cx, level) && cx.names[level].ends_with(FALLBACK)
}

/// Whether the variable at `level` is a hypothesis a generalising `match`
/// has copied: it can't be referred to, and a later variable of the same
/// name can.
pub(crate) fn stale(cx: &Ctx, level: usize) -> bool {
    cx.name_of_level(level).is_none()
        && (level + 1..cx.level())
            .any(|l| cx.names[l] == cx.names[level] && cx.name_of_level(l).is_some())
}

/// Whether a hypothesis of this name is one a `cases` bound: a split's
/// equation, or a side or part of another fact.
pub(crate) fn is_case_fact(name: &str) -> bool {
    name.starts_with(EQUATION) || name.starts_with(FACT)
}

/// What the splits of the case at `cx` say, by level: each split's equation
/// (`p n = False`), its latest copy. Not a variable's (`x = Some y`): the
/// goal and its facts have the value in its place.
pub(crate) fn case_equations(cx: &Ctx) -> Result<Vec<usize>> {
    let g = cx.g();
    let mut found = Vec::new();
    for level in 0..cx.level() {
        if !is_equation(cx, level)
            || cx.name_of_level(level).and_then(|n| cx.lookup(n)) != Some(level)
        {
            continue;
        }
        if let Value::Eq(_, left, _) = force(&g, cx.types[level].clone())?
            && !matches!(force(&g, (*left).clone())?, Value::Neutral(Head::Var(..), spine) if spine.is_empty())
        {
            found.push(level);
        }
    }
    Ok(found)
}

pub(crate) fn is_equation(cx: &Ctx, level: usize) -> bool {
    cx.names[level].starts_with(EQUATION)
}

/// `E-CASES` for a case nothing closed, with nothing left to split.
fn open_case(
    cx: &Ctx,
    run: &Run,
    goal: &Value,
    stuck: Option<Stuck>,
    failed_body: Option<Diagnostic>,
) -> Diagnostic {
    // The facts and the goal are in the message too.
    let mut beside: Vec<&Value> = vec![goal];
    beside.extend(
        (0..cx.level())
            .filter(|&l| !is_equation(cx, l) && cx.name_of_level(l).is_some())
            .filter(|&l| !left_out(cx, l))
            .map(|l| &cx.types[l]),
    );
    // The first open case is the one reported, and where this `cases` is in
    // the `t` of another, only until that one has an open part to report.
    let reported = run.open_part.borrow().is_none()
        && (run.outer.as_ref()).is_none_or(|outer| outer.left_open.borrow().is_none());
    let case = path(cx, run.span, &beside, reported);
    if let Some(e) = failed_body {
        let note = if case.is_empty() {
            "`cases` found nothing to split on, and this is what the term after `then` gave"
                .to_string()
        } else {
            case.said(
                cx.e,
                "in the case ",
                ", this is what the term after `then` gave",
            )
        };
        return e.with_note(note);
    }
    // A case of a split `∨` hypothesis has no equation on its path: say
    // which hypothesis was split and which side this case holds.
    let split_or = run.split_ors.borrow().last().cloned();
    let mut d = if let (true, Some(hypothesis)) = (case.is_empty(), split_or) {
        let side = (0..cx.level())
            .rev()
            .find(|&l| cx.names[l].starts_with(FACT))
            .map(|l| format!("`{}`", cx.show(&cx.types[l])));
        let in_case = match side {
            Some(side) => format!("the case where {side} holds"),
            None => "one of its cases".to_string(),
        };
        Diagnostic::error(
            "E-CASES",
            format!(
                "`cases` split the `∨` hypothesis `{hypothesis}`, and found nothing more to \
                 split on and nothing that closes the goal in {in_case}"
            ),
        )
        .with_label(run.span, "this `cases`")
    } else if case.is_empty() {
        Diagnostic::error(
            "E-CASES",
            "`cases` found nothing to split on, and nothing closes the goal",
        )
        .with_label(run.span, "this `cases`")
    } else {
        Diagnostic::error(
            "E-CASES",
            case.said(
                cx.e,
                "`cases` couldn't close the case it reached by the splits ",
                "",
            ),
        )
        .with_label(run.span, "this `cases`")
    };
    for level in 0..cx.level() {
        if is_equation(cx, level) {
            continue;
        }
        let Some(name) = cx.name_of_level(level) else {
            continue;
        };
        // What a sealed call is, which the goal has in it already.
        if name.starts_with(LAW) || left_out(cx, level) {
            continue;
        }
        if run
            .substituted
            .borrow()
            .iter()
            .any(|(n, _)| *n == cx.names[level])
        {
            continue;
        }
        // An `∃` opened on the way here is shown by its witness and facts.
        if run.opened.borrow().contains(&cx.names[level]) {
            continue;
        }
        if is_fact(cx, &cx.types[level]) && !trivial(cx, &cx.types[level]) {
            d = d.with_note(format!(
                "{}: {}",
                fact_label(cx, run, level, name),
                cx.show(&cx.types[level])
            ));
        }
    }
    for note in unused_fact_notes(cx, run, goal) {
        d = d.with_note(note);
    }
    for shown in run
        .substituted
        .borrow()
        .iter()
        .filter_map(|(_, s)| s.as_ref())
    {
        d = d.with_note(shown.clone());
    }
    let shown = cx.show(goal);
    // Aside, so that a proof's budget never depends on what a message costs:
    // an outer `cases` may still close what this one leaves open.
    let why = (cx.g().machine.budget)
        .aside(crate::assume::side_limits(), || by_variable(cx, run, goal))
        .ok()
        .flatten();
    let why = why.map(|why| {
        let proof = proof_of(cx, run, &why);
        (why.note(proof), proof.settled())
    });
    d = d.with_cases_failure(match &why {
        Some((_, true)) => CasesFailure::Unprovable,
        _ => CasesFailure::Open,
    });
    let open_goal = CasePath::goal(cx, run.span, goal, shown.clone());
    d = d
        .with_waits_at(case.waits_at())
        .with_waits_at(open_goal.waits_at());
    if run.open_part.borrow().is_none() {
        *run.open_part.borrow_mut() = Some(OpenPart {
            span: run.span,
            asked: None,
            goal: open_goal,
            why: why.clone(),
            path: path(cx, run.span, &[goal], reported),
            outer: CasePath::default(),
            closed: Rc::default(),
        });
    }
    d = d.with_note(format!("goal: {shown}"));
    if let Some((why, _)) = why {
        d = d.with_note(why);
    }
    // The case's own equations hold the atoms split on, where an unused
    // equation's left side may be (SW-882).
    let mut searched = vec![goal];
    searched.extend(
        (0..cx.level())
            .filter(|&l| is_equation(cx, l))
            .map(|l| &cx.types[l]),
    );
    d = cx.with_unused_equation_notes(d, &searched);
    let d = match stuck {
        Some(Stuck { what, ty, again }) => {
            let a = if ty.starts_with(['A', 'E', 'I', 'O', 'U']) {
                "an"
            } else {
                "a"
            };
            d.with_note(if again {
                format!(
                    "it stopped here because the goal is stuck on `{what}`, {a} `{ty}` that is \
                     part of one `cases` took apart already: taking it apart again would be \
                     induction, which is written as recursion (a `match` whose arm calls the \
                     theorem on `{what}`)"
                )
            } else {
                format!(
                    "it stopped here because the goal is stuck on `{what}`, {a} `{ty}`, which \
                     `cases` doesn't take apart; give this case's proof as `cases then t`"
                )
            })
        }
        // No `t` would prove it.
        None if run.wants.refuted.get() => d.with_generic_note(
            "the goal isn't stuck on anything `cases` can take apart, and neither `byComputing`, a \
             contradiction, a hypothesis, `arithmetic` nor deciding it (as `byDecision` does) proves \
             it",
        ),
        None => d.with_generic_note(
            "the goal isn't stuck on anything `cases` can take apart, and neither `byComputing`, a \
             contradiction, a hypothesis, `arithmetic` nor deciding it (as `byDecision` does) proves \
             it; give this case's proof as `cases then t`",
        ),
    };
    let d = match &*run.split_call.borrow() {
        Some(call) => d.with_note(reify_offer(call)),
        None => d,
    };
    // The fallback splits on the way here, by what they split.
    let fallbacks: Vec<String> = (0..cx.level())
        .filter(|&l| is_fallback(cx, l) && cx.name_of_level(l).is_some())
        .filter_map(|l| match force(&cx.g(), cx.types[l].clone()) {
            Ok(Value::Eq(_, split, _)) => Some(format!("`{}`", cx.show(&split))),
            _ => None,
        })
        .collect();
    if fallbacks.is_empty() {
        return d;
    }
    d.with_note(format!(
        "it split {} as a fallback, though the goal wasn't stuck on {}",
        fallbacks.join(", "),
        if fallbacks.len() == 1 { "it" } else { "them" }
    ))
}

/// [`settled`], on the side. Not asked in a look inside a program's calls: what
/// that says is never reported, since a proof that fails after one is checked
/// again without looks.
fn proof_of(cx: &Ctx, run: &Run, open: &ByVariable) -> Proof {
    if matches!(run.early, Early::Looks(_)) {
        return Proof::Maybe;
    }
    let proof = crate::known_arms::uncounted_note(cx.e, || {
        (cx.g().machine.budget).aside(crate::assume::side_limits(), || {
            settled(cx, &open.part, open.predicate, &visible(cx))
        })
    });
    proof.unwrap_or(Proof::Maybe)
}

/// The part of `goal`, which a `cases` that ran out was asked, that nothing can
/// prove however it is split, if it has one: it may have run out before it left
/// a case open that shows it.
fn unprovable_part(cx: &Ctx, run: &Run, goal: &Value) -> Option<OpenPart> {
    if matches!(run.early, Early::Looks(_)) {
        return None;
    }
    crate::known_arms::uncounted_note(cx.e, || {
        (cx.g().machine.budget).aside(crate::assume::side_limits(), || {
            let open = by_variable(cx, run, goal).ok()??;
            let proof = proof_of(cx, run, &open);
            proof.settled().then(|| OpenPart {
                span: run.span,
                asked: None,
                goal: CasePath::goal(cx, run.span, &open.part, open.shown.clone()),
                why: Some((open.note(proof), true)),
                path: CasePath::default(),
                outer: CasePath::default(),
                closed: Rc::default(),
            })
        })
    })
}

/// For a goal, or a part of one, `P a` where `P` is a variable, with a fact
/// `P b` in scope: only a fact about `P` can prove it, since `P` may be anything.
/// Where `P` is bound by the definition the theorem states (`∀ (rule: …) =>
/// …` in its body), that is what asks this of every one.
fn by_variable(cx: &Ctx, run: &Run, goal: &Value) -> Result<Option<ByVariable>> {
    let g = cx.g();
    let head = |ty: &Value| -> Result<Option<usize>> {
        Ok(match force(&g, ty.clone())? {
            Value::Neutral(Head::Var(level, ..), spine) if !spine.is_empty() => Some(level),
            _ => None,
        })
    };
    let mut open = vec![(goal.clone(), 0)];
    let mut parts = None;
    while let Some((part, depth)) = open.pop() {
        if let Some(predicate) = head(&part)? {
            let Some(name) = cx.name_of_level(predicate) else {
                continue;
            };
            let mut fact = None;
            for level in visible(cx) {
                if head(&cx.types[level])? == Some(predicate) {
                    fact = Some(level);
                    break;
                }
            }
            let Some(fact) = fact else { continue };
            if !is_proposition(cx, &part)? || by_fact(cx, &part, &mut parts)?.is_some() {
                continue;
            }
            let label = fact_label(cx, run, fact, cx.name_of_level(fact).unwrap_or("_"));
            return Ok(Some(ByVariable {
                shown: cx.show(&part),
                name: name.to_string(),
                fact: format!("{label}: {}", cx.show(&cx.types[fact])),
                asked_by: bound_by(cx, predicate)?,
                part,
                predicate,
            }));
        }
        if depth < MAX_CONJUNCTS_DEPTH
            && let Some((_, parts)) = goal_parts(cx, &part)?
        {
            open.extend(parts.into_iter().rev().map(|part| (part, depth + 1)));
        }
    }
    Ok(None)
}

/// The definition whose body binds the variable at `level`, where the
/// theorem being checked states a call of one and introduced that binder:
/// `Sql.OnlyReads` for `rule` in `rule => …`.
fn bound_by(cx: &Ctx, level: usize) -> Result<Option<String>> {
    let Some((mut ty, _)) = cx.e.decl.body_type.borrow().clone() else {
        return Ok(None);
    };
    let g = cx.g();
    let mut definition = None;
    for l in 0..=level {
        if let Value::Call(id, ..) = &ty {
            definition = Some(*id);
        }
        let Value::Pi(_, _, dom, cod, _) = force(&g, ty)? else {
            return Ok(None);
        };
        if !conv(&g, l, &cx.types[l], &dom)? {
            return Ok(None);
        }
        ty = cod.apply(&g, cx.var_at(l, &dom))?;
    }
    Ok(definition.map(|id| cx.e.kernel.def(id).name().to_string()))
}

/// Whether `ty` is an equation whose sides compute to the same thing, such
/// as the copy `Some x = Some x` a substitution leaves of `Some x = Some y`:
/// it says nothing, so `E-CASES` doesn't show it.
fn trivial(cx: &Ctx, ty: &Value) -> bool {
    match guess::force(&cx.g(), ty) {
        Some(Value::Eq(_, l, r)) => guess::conv(&cx.g(), cx.level(), &l, &r),
        _ => false,
    }
}

/// `goal` without the sides of its `∧`s that are [`trivial`], for a message:
/// `rule s`, not `rule s ∧ True = True`. As it is if every side is.
pub(crate) fn without_trivial(cx: &Ctx, goal: &Value) -> Value {
    let g = cx.g();
    let mut left = goal.clone();
    loop {
        let sides = match force(&g, left.clone()) {
            Ok(Value::Data(d, sides)) if g.env.registry().is_data(Builtin::And, d) => sides,
            _ => return left,
        };
        let [a, b] = &sides[..] else { return left };
        left = match (trivial(cx, a), trivial(cx, b)) {
            (true, false) => b.clone(),
            (false, true) => a.clone(),
            _ => return left,
        };
    }
}

/// Whether a hypothesis of type `ty` is worth showing: a proposition, as
/// far as can be told cheaply (an equation, or a type of proofs).
pub(crate) fn is_fact(cx: &Ctx, ty: &Value) -> bool {
    match guess::force(&cx.g(), ty) {
        Some(Value::Eq(..)) => true,
        Some(Value::Data(d, _)) => cx.g().data(d).sort() == Sort::Prop,
        Some(Value::Neutral(Head::Def(_), _)) => true,
        _ => false,
    }
}

// The closers.

/// `cases`' closers that don't split or search: a contradiction among the
/// hypotheses, a hypothesis of the goal's type, or a part of one, in that
/// order. The one definition of "closes from the facts in scope" for
/// `rewrite repeatedly` (after computing has failed to close the goal), the
/// walk's leaves, and [`apply_to_part`]; [`node`] runs the same steps with
/// [`take_apart`] between the first and the second, so an equation of
/// constructors is taken apart before a hypothesis closes the case.
pub(crate) fn close_by_hypotheses(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    if let Some(term) = by_contradiction(cx, goal, &visible(cx))? {
        return Ok(Some(term));
    }
    if let Some(term) = by_hypothesis(cx, goal)? {
        return Ok(Some(term));
    }
    by_hypothesis_part(cx, goal)
}

fn by_computation(cx: &Ctx, goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let Value::Eq(_, l, r) = force(&g, goal.clone())? else {
        return Ok(None);
    };
    let budget = &g.machine.budget;
    let before = budget.steps_so_far();
    let same = match budget.limited(&mut { QUICK_COMPARISON }, || cx.conv_now(&l, &r))? {
        Some(same) => same,
        None => {
            // What settled nothing is done over again, so it isn't counted:
            // no `cases` that closes its goal runs out for having tried.
            budget.set_apart(budget.steps_so_far() - before);
            let (alike, steps) = budget
                .apart(|| budget.limited(&mut { QUICK_COMPARISON }, || alike_opened(&g, &l, &r)));
            match matches!(alike, Ok(Some(true))) {
                true => {
                    budget.take_in(steps)?;
                    true
                }
                false => cx.conv_now(&l, &r)?,
            }
        }
    };
    Ok(same.then_some(Term::Refl))
}

/// The steps in which [`by_computation`] compares two sides whole before it
/// asks whether they are [`alike_opened`], which gets as many: more than an
/// ordinary goal takes, and few beside what a `cases` may take.
const QUICK_COMPARISON: u64 = 20_000;

/// Whether `l` and `r` are the same once a few calls at their heads, or at the
/// heads of their constructors' fields, are opened: `pick True (grow 20 Leaf)`
/// and `grow 20 Leaf`, where comparing the trees that both compute to takes a
/// step for each of their two million nodes (SW-8568). `false` says nothing:
/// it also gives up after a hundred parts.
fn alike_opened(g: &Ev, l: &Value, r: &Value) -> Result<bool> {
    let mut pending = vec![(l.clone(), r.clone())];
    let mut parts = 0;
    while let Some((l, r)) = pending.pop() {
        parts += 1;
        if parts > 100 {
            return Ok(false);
        }
        let (l, r) = (force_solved(g, l)?, force_solved(g, r)?);
        if same_value(&l, &r) {
            continue;
        }
        if let (Value::Ctor(d, c, xs), Value::Ctor(e, k, ys)) = (&l, &r)
            && (d, c, xs.len()) == (e, k, ys.len())
        {
            pending.extend(xs.iter().cloned().zip(ys.iter().cloned()));
            continue;
        }
        if !opens_to(g, &l, &r)? && !opens_to(g, &r, &l)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the call `from` is `to` after at most [`OPENED`] steps at its head.
fn opens_to(g: &Ev, from: &Value, to: &Value) -> Result<bool> {
    let mut value = from.clone();
    for _ in 0..OPENED {
        let Value::Call(id, spine, _) = &value else {
            return Ok(false);
        };
        value = force_solved(g, unfold_once(g, *id, spine.clone())?)?;
        if same_value(&value, to) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The calls that [`opens_to`] opens.
const OPENED: usize = 8;

/// A proof of `goal` by computing, by a hypothesis, or by a part of one
/// (`parts`, taken apart once for every goal it is asked about): the
/// closer [`by_parts`] and [`or_side`] try on each part or side.
fn by_fact(cx: &Ctx, goal: &Value, parts: &mut Option<Parts>) -> Result<Option<Term>> {
    if let Some(term) = by_computation(cx, goal)? {
        return Ok(Some(term));
    }
    if let Some(term) = by_hypothesis(cx, goal)? {
        return Ok(Some(term));
    }
    let parts = match parts {
        Some(parts) => parts,
        None => parts.insert(Parts::of(cx, &visible(cx))?),
    };
    parts.find(cx, goal)
}

/// The hypotheses that can be referred to, by level, latest first: a
/// variable's latest copy, never a stale one. Without those the `cases`
/// around leaves out.
pub(crate) fn visible(cx: &Ctx) -> Vec<usize> {
    (0..cx.level())
        .rev()
        .filter(|&l| cx.name_of_level(l).is_some())
        .filter(|&l| !left_out(cx, l))
        .collect()
}

fn left_out(cx: &Ctx, level: usize) -> bool {
    spared(cx).is_some_and(|spared| spared.leaves_out(cx, level))
}

/// Whether a split leaves the variable at `level` as it is: a [`stale`] one,
/// and a large fact left out ([`Spares::Large`]), which says what it says of
/// the values before the split. A copy would have it written out.
fn uncopied(cx: &Ctx, level: usize) -> bool {
    let large = |run: &Rc<Run>| run.manner.spares == Spares::Large;
    stale(cx, level) || cx.cases.as_ref().is_some_and(large) && left_out(cx, level)
}

/// What the `cases` around knows of the facts it leaves out, if it does.
pub(crate) fn spared<'a>(cx: &'a Ctx) -> Option<&'a crate::spared_facts::SparedFacts> {
    (cx.cases.as_ref())
        .filter(|run| run.manner.spares != Spares::None)
        .map(|run| &run.spared)
}

pub(crate) fn by_hypothesis(cx: &Ctx, goal: &Value) -> Result<Option<Term>> {
    let levels = visible(cx);
    let found = |l: usize| Ok(Some(Term::Var(cx.level() - 1 - l)));
    for &level in &levels {
        if says(cx, level, goal)? {
            return found(level);
        }
    }
    // Again with what's been solved since the goal or a hypothesis was
    // computed (`Ctx::conv_now`), the goal computed again only once.
    if cx.metas().meta_trail.borrow().is_empty() {
        return Ok(None);
    }
    let goal = crate::interfaces::refresh(cx, goal)?;
    for level in levels {
        let ty = crate::interfaces::refresh(cx, &cx.types[level])?;
        if same_fact(cx, (&ty, Named::Level(level)), &goal)? {
            return found(level);
        }
    }
    Ok(None)
}

/// A part of a hypothesis of exactly the goal's type: a side of a
/// conjunction, or what a test fact reads as, taken apart in turn
/// (`auto::hypothesis_parts`; docs/proposals/bool-as-proposition.md §9).
fn by_hypothesis_part(cx: &Ctx, goal: &Value) -> Result<Option<Term>> {
    if let Some(term) = Parts::of(cx, &visible(cx))?.find(cx, goal)? {
        return Ok(Some(term));
    }
    for level in (0..cx.level()).rev() {
        if cx.name_of_level(level).is_none() || !left_out(cx, level) {
            continue;
        }
        for (proof, ty) in crate::auto::parts_not_costly(cx, level)? {
            if conv(&cx.g(), cx.level(), &ty, goal)? {
                return Ok(Some(proof));
            }
        }
    }
    Ok(None)
}

/// The parts of the hypotheses in scope (`auto::hypothesis_parts`), and
/// whether reading them stopped at its bound with test facts left unread.
struct Parts {
    parts: Vec<(Term, Value)>,
    cut: bool,
    levels: Vec<usize>,
    /// The sides of the hypotheses' `&&`s, collected when first needed.
    and_sides: std::cell::OnceCell<crate::auto::AndSides>,
}

impl Parts {
    fn of(cx: &Ctx, levels: &[usize]) -> Result<Parts> {
        let (parts, cut) = crate::auto::hypothesis_parts_cut(cx, levels)?;
        Ok(Parts {
            parts,
            cut,
            levels: levels.to_vec(),
            and_sides: std::cell::OnceCell::new(),
        })
    }

    /// A part of type `goal`; or, where reading stopped at its bound, a
    /// side of a hypothesis's `&&` that is the goal `t = True`
    /// ([`auto::AndSides`]).
    fn find(&self, cx: &Ctx, goal: &Value) -> Result<Option<Term>> {
        for (proof, ty) in &self.parts {
            if same_fact(cx, (ty, Named::Part), goal)? {
                return Ok(Some(proof.clone()));
            }
        }
        if self.cut {
            if self.and_sides.get().is_none() {
                let sides = crate::auto::AndSides::collect(cx, &self.levels)?;
                let _ = self.and_sides.set(sides);
            }
            if let Some(sides) = self.and_sides.get() {
                return sides.find(cx, goal);
            }
        }
        Ok(None)
    }
}

/// The most levels of `∧` [`by_parts`] goes into: past it the goal is left
/// to the other closers.
const MAX_CONJUNCTS_DEPTH: usize = 16;

/// The two parts of `goal`, if it is a conjunction `p ∧ q`, and its type.
pub(crate) fn conjuncts(cx: &Ctx, goal: &Value) -> Result<Option<(DataId, Value, Value)>> {
    if let Value::Data(d, args) = force(&cx.g(), goal.clone())?
        && cx.g().env.registry().is_data(Builtin::And, d)
        && args.len() == 2
    {
        return Ok(Some((d, args[0].clone(), args[1].clone())));
    }
    Ok(None)
}

/// The parts of `goal` if it is a conjunction `p ∧ q` (its two sides) or a
/// record of proofs (its fields' statements, `facts::is_record_of_proofs`),
/// with its type: what [`by_parts`] proves one by one.
fn goal_parts(cx: &Ctx, goal: &Value) -> Result<Option<(DataId, Vec<Value>)>> {
    if let Some((and, p, q)) = conjuncts(cx, goal)? {
        return Ok(Some((and, vec![p, q])));
    }
    let g = cx.g();
    let Value::Data(d, args) = force(&g, goal.clone())? else {
        return Ok(None);
    };
    if !crate::facts::is_record_of_proofs(cx, d) {
        return Ok(None);
    }
    let data = g.data(d);
    let np = data.params().len();
    let mut parts = Vec::new();
    // No field's type mentions an earlier field, so `Refl` stands for each.
    for (i, (_, field_ty)) in data.ctors()[0].fields.iter().enumerate() {
        let env: Vec<Value> = args[..np]
            .iter()
            .cloned()
            .chain(std::iter::repeat_n(Value::Refl, i))
            .collect();
        parts.push(eval(&g, &env, field_ty)?);
    }
    Ok(Some((d, parts)))
}

/// A conjunction, or a record of proofs, each of whose parts closes by
/// computing, by a hypothesis or a part of one, or is such a conjunction or
/// record in turn: the pair (or record) of their proofs. No search: each
/// part is tried by those closers only, so a goal that is already proved
/// (`True = True ∧ (a == a) = True`) closes at once, and doesn't wait for a
/// split or a decision procedure.
fn by_parts(cx: &Ctx, goal: &Value) -> Result<Option<Term>> {
    if goal_parts(cx, goal)?.is_none() {
        return Ok(None);
    }
    // The hypotheses' parts are taken apart once, for every part of the goal.
    let mut parts = None;
    by_parts_at(cx, goal, 0, &mut parts)
}

fn by_parts_at(
    cx: &Ctx,
    goal: &Value,
    depth: usize,
    parts: &mut Option<Parts>,
) -> Result<Option<Term>> {
    if depth >= MAX_CONJUNCTS_DEPTH {
        return Ok(None);
    }
    let Some((d, goals)) = goal_parts(cx, goal)? else {
        return Ok(None);
    };
    let mut proofs = Vec::with_capacity(goals.len());
    for part in goals {
        let mut proof = by_fact(cx, &part, parts)?;
        if proof.is_none() {
            proof = by_parts_at(cx, &part, depth + 1, parts)?;
        }
        match proof {
            Some(proof) => proofs.push(proof),
            None => return Ok(None),
        }
    }
    Ok(Some(Term::ctor(d, 0, proofs)))
}

/// An equation `l = r` of data `d` whose sides compute to constructors.
struct CtorEquation {
    level: usize,
    ty: Value,
    d: DataId,
    left: (usize, Vec<Value>),
    right: (usize, Vec<Value>),
    /// For an equation whose sides start with the same constructor (`Succ a
    /// = Succ b`) but clash once injectivity has peeled it: the data types
    /// and left constructors of the fields reached, outermost first, the
    /// last one's sides differing. Empty when the sides differ at the top.
    peeled: Vec<Peeled>,
}

/// One level of a peeled equation ([`CtorEquation::peeled`]): the field of
/// the level above that the equation went into, and the data type and left
/// constructor found there.
struct Peeled {
    field: usize,
    d: DataId,
    left: usize,
}

fn ctor_equations(cx: &Ctx, levels: &[usize]) -> Result<Vec<CtorEquation>> {
    let mut out = Vec::new();
    for &level in levels {
        out.extend(ctor_equation(cx, level)?);
    }
    Ok(out)
}

/// The variable at `level`, if its type equates two constructors of a data
/// type that isn't a proposition or an indexed family.
fn ctor_equation(cx: &Ctx, level: usize) -> Result<Option<CtorEquation>> {
    ctor_equation_with(cx, level, false)
}

/// [`ctor_equation`], where with `numbers` a side that computes to a number
/// counts as `Zero` or `Succ` of one (`Succ (List.length rest) = 0` once a
/// list is `[_, ..rest]` and a count is `Zero`; SW-5506). Only the callers
/// that refute an equation of different constructors ask for this: taking
/// `Succ`s apart is `arithmetic`'s work, not `take_apart`'s.
fn ctor_equation_with(cx: &Ctx, level: usize, numbers: bool) -> Result<Option<CtorEquation>> {
    let fact = (&cx.types[level], Named::Level(level));
    let read = read_fact(cx, fact, Against::Nothing, |cx| {
        computed_ctor_equation(cx, level, numbers)
    })?;
    Ok(read.flatten())
}

/// [`ctor_equation_with`], whatever it takes.
fn computed_ctor_equation(cx: &Ctx, level: usize, numbers: bool) -> Result<Option<CtorEquation>> {
    let g = cx.g();
    // Run for every variable in scope at every leaf, and most types aren't
    // equations: borrow the type, and look at the right side only once the
    // left one is a constructor.
    let forced = stitchwort_core::value::force_ref(&g, &cx.types[level])?;
    let Value::Eq(ty, l, r) = &*forced else {
        return Ok(None);
    };
    let Some((d, c1, f1)) = ctor_side(&g, numbers, l)? else {
        return Ok(None);
    };
    let Some((d2, c2, f2)) = ctor_side(&g, numbers, r)? else {
        return Ok(None);
    };
    if d != d2 {
        return Ok(None);
    }
    Ok(Some(CtorEquation {
        level,
        ty: (**ty).clone(),
        d,
        left: (c1, f1),
        right: (c2, f2),
        peeled: Vec::new(),
    }))
}

/// `v` computed to a constructor of a data type that isn't a proposition or
/// an indexed family: its data type, constructor and fields. With `numbers`,
/// a number counts as `Zero` or `Succ` of one.
fn ctor_side(g: &Ev, numbers: bool, v: &Value) -> Result<Option<(DataId, usize, Vec<Value>)>> {
    let forced = stitchwort_core::value::force_ref(g, v)?;
    let found = match &*forced {
        Value::Ctor(d, c, fields) => {
            // The filter below, before the copy of the fields.
            if g.data(*d).sort() == Sort::Prop || !g.data(*d).indices().is_empty() {
                return Ok(None);
            }
            Some((*d, *c, fields.to_vec()))
        }
        v if numbers => match stitchwort_core::native::split_value(v) {
            Some((c, fields)) => g.env.builtins().nat.map(|nat| (nat, c, fields)),
            None => None,
        },
        _ => None,
    };
    Ok(
        found
            .filter(|(d, _, _)| g.data(*d).sort() != Sort::Prop && g.data(*d).indices().is_empty()),
    )
}

/// The most constructors [`peel`] takes apart on one path: a count of
/// `Succ`s past this is not refuted (it would be a very long case anyway).
const PEEL_LIMIT: usize = 256;

/// The most fields [`peel`] looks at in all: past this an equation isn't
/// refuted, so a big shared structure (`full 28 = full 28` for a tree built
/// by sharing) costs no more than before.
const PEEL_BUDGET: usize = 10_000;

/// The fields of two same-constructor sides, `f1` and `f2`, of constructor
/// `ctor` of `data`, when injectivity takes them apart into a clash of
/// different constructors: the path to it (`Succ (Succ a) = 1` is `[Succ's
/// field, Zero against Succ]`). A field whose type mentions an earlier field
/// is skipped: the helper's `case` on it wouldn't type. `budget` counts the
/// fields still to look at; at zero the search gives up.
///
/// Depth: at most `PEEL_LIMIT + 1` frames, one for each constructor peeled
/// (`depth` counts them from 0); each frame loops over one constructor's
/// fields.
fn peel(
    g: &Ev,
    (data, ctor): (DataId, usize),
    (f1, f2): (&[Value], &[Value]),
    depth: usize,
    budget: &mut usize,
) -> Result<Option<Vec<Peeled>>> {
    let fields = &g.data(data).ctors()[ctor].fields;
    for (field, (a, b)) in f1.iter().zip(f2).enumerate() {
        if *budget == 0 {
            return Ok(None);
        }
        *budget -= 1;
        if (0..field).any(|earlier| fields[field].1.mentions(earlier)) {
            continue;
        }
        let (Some((d, c1, g1)), Some((d2, c2, g2))) =
            (ctor_side(g, true, a)?, ctor_side(g, true, b)?)
        else {
            continue;
        };
        if d != d2 {
            continue;
        }
        let here = Peeled { field, d, left: c1 };
        if c1 != c2 {
            return Ok(Some(vec![here]));
        }
        if depth < PEEL_LIMIT
            && let Some(mut rest) = peel(g, (d, c1), (&g1, &g2), depth + 1, budget)?
        {
            rest.insert(0, here);
            return Ok(Some(rest));
        }
    }
    Ok(None)
}

/// The variable at `level`'s equation, if its sides compute to different
/// constructors, numbers included ([`ctor_equation_with`]), or to the same
/// constructor with fields that [`peel`] into different ones.
fn different_ctors(cx: &Ctx, level: usize) -> Result<Option<CtorEquation>> {
    let Some(mut eq) = ctor_equation_with(cx, level, true)? else {
        return Ok(None);
    };
    if eq.left.0 != eq.right.0 {
        return Ok(Some(eq));
    }
    let g = cx.g();
    match peel(&g, (eq.d, eq.left.0), (&eq.left.1, &eq.right.1), 0, &mut {
        PEEL_BUDGET
    })? {
        Some(path) => {
            eq.peeled = path;
            Ok(Some(eq))
        }
        None => Ok(None),
    }
}

/// Whether the variable at `level` has a type that equates two different
/// constructors, numbers included, which [`refute_equation`] refutes.
pub(crate) fn equates_different_ctors(cx: &Ctx, level: usize) -> Result<bool> {
    Ok(different_ctors(cx, level)?.is_some())
}

/// The variable at `level`'s equation with its sides computed, as it would
/// read in a message (`Equal = Less`), when that differs from how it's
/// written: what [`equates_different_ctors`] refutes, and why. Only asked
/// once a reason is found.
pub(crate) fn computed_equation(cx: &Ctx, level: usize) -> Result<Option<String>> {
    let g = cx.g();
    let Value::Eq(_, l, r) = force(&g, cx.types[level].clone())? else {
        return Ok(None);
    };
    let (left, right) = (force(&g, (*l).clone())?, force(&g, (*r).clone())?);
    let written = format!("{} = {}", cx.show_side(&l), cx.show_side(&r));
    let computed = format!("{} = {}", cx.show_side(&left), cx.show_side(&right));
    Ok((written != computed).then_some(computed))
}

/// A proof of `goal` from the variable at `level`, when its type equates
/// two different constructors (an argument matched by `()`).
pub(crate) fn refute_equation(cx: &mut Ctx, level: usize, goal: &Value) -> Result<Option<Term>> {
    match different_ctors(cx, level)? {
        Some(eq) => contradiction(cx, eq, goal).map(Some),
        None => Ok(None),
    }
}

/// A proof of `goal` from hypotheses that can't both hold: an equation
/// between different constructors, or `e = True` beside `e = False`. (`auto`
/// uses it too, over every level: its context has no names.) `levels` are
/// the hypotheses to look at.
pub(crate) fn by_contradiction(
    cx: &mut Ctx,
    goal: &Value,
    levels: &[usize],
) -> Result<Option<Term>> {
    if let Some(eq) = ctor_equations(cx, levels)?
        .into_iter()
        .find(|e| e.left.0 != e.right.0)
    {
        return contradiction(cx, eq, goal).map(Some);
    }
    bool_clash(cx, goal, levels)
}

/// Whether a hypothesis that can be referred to equates two different
/// numbers, `Nat` or `Int`, each side computing to a number with nothing
/// stuck in it. [`by_contradiction`] leaves these to `arithmetic`: as
/// constructors, `200 = 201` is two hundred `Succ`s deep.
fn false_number_equation(cx: &Ctx) -> Result<bool> {
    let g = cx.g();
    let int = g.env.registry().loaded_data(Builtin::Int);
    // A `Nat`, or an `Int`'s constructor and the `Nat` it holds.
    let number = |v: &Value| -> Result<Option<(usize, Rc<BigUint>)>> {
        Ok(match &*stitchwort_core::value::force_ref(&g, v)? {
            Value::Nat(n) => Some((0, n.clone())),
            Value::Ctor(d, c, fields) if Some(*d) == int && fields.len() == 1 => {
                match &*stitchwort_core::value::force_ref(&g, &fields[0])? {
                    Value::Nat(n) => Some((1 + c, n.clone())),
                    _ => None,
                }
            }
            _ => None,
        })
    };
    for level in visible(cx) {
        let forced = stitchwort_core::value::force_ref(&g, &cx.types[level])?;
        let Value::Eq(_, l, r) = &*forced else {
            continue;
        };
        let Some(left) = number(l)? else {
            continue;
        };
        if number(r)?.is_some_and(|right| right != left) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A proof of `goal` from a hypothesis that equates two different literals once
/// it computes: `"it was finished before" = "finished"`, or lists or records of
/// such. [`by_contradiction`] sees only the constructors at the top of the two,
/// and a decision of the hypothesis comes after the splits, which take apart
/// what other hypotheses are stuck on.
fn by_different_literals(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    for level in visible(cx) {
        if crate::literal_facts::equates_different(cx, level)? && !holds_unknown(cx, goal)? {
            return crate::literal_facts::refute(cx, level, goal);
        }
    }
    Ok(None)
}

/// The latest variable in scope whose type is data with no constructors,
/// and that type. Every variable is looked at, the ones a split bound
/// without a name too; a stale copy has no values either. Not a type whose
/// declaration isn't finished, which has no constructors yet: the kernel
/// refuses a `case` on one.
fn empty_variable(cx: &Ctx) -> Result<Option<(usize, DataId)>> {
    let g = cx.g();
    for level in (0..cx.level()).rev() {
        if let Value::Data(d, _) = &*stitchwort_core::value::force_ref(&g, &cx.types[level])? {
            let data = g.data(*d);
            if data.ctors().is_empty() && data.state() == stitchwort_core::globals::State::Final {
                return Ok(Some((level, *d)));
            }
        }
    }
    Ok(None)
}

/// A proof of the proposition `goal` from a variable in scope whose type
/// is data with no constructors (`Empty`, `Void`, and `Effect.NoOp`, the
/// operations of a row with no abilities left, which a computation taken
/// apart as data binds once each ability of its row is accounted for):
/// `Void.impossible` of the `case` on it with no alternatives, lifted as a
/// helper, since a `case` stands only at the top of a definition. `None`
/// for a goal that is data: `cases` is a proof.
fn no_values(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    let Some((level, d)) = empty_variable(cx)? else {
        return Ok(None);
    };
    if !is_proposition(cx, goal)? {
        return Ok(None);
    }
    let void = builtin_data(cx, Builtin::Void)?;
    let variable = Term::Var(cx.level() - 1 - level);
    let void_proof = if d == void {
        variable
    } else {
        let body = Term::Case(cx.level() - 1 - level, d, Vec::new().into());
        let result = Value::Data(void, Vec::new().into());
        crate::lift::draft(cx, cx.level(), Vec::new(), body, &result, cx.span)?
    };
    absurd(cx, void_proof, goal).map(Some)
}

/// A hypothesis `e = C` or `C = e` (`C` a Bool constructor, `e` a Bool term
/// that doesn't compute to one), as `(level, e, C is True, C on the left)`.
fn bool_facts(cx: &Ctx, levels: &[usize]) -> Result<Vec<(usize, Value, bool, bool)>> {
    let g = cx.g();
    let bool_data = builtin_data(cx, Builtin::Bool)?;
    let tru = builtin_ctor(cx, Builtin::True)?.1;
    let sides = |cx: &Ctx, level: usize| -> Result<Option<(Value, Value)>> {
        let Value::Eq(ty, l, r) = force(&g, cx.types[level].clone())? else {
            return Ok(None);
        };
        if !matches!(force(&g, (*ty).clone())?, Value::Data(d, _) if d == bool_data) {
            return Ok(None);
        }
        Ok(Some((force(&g, (*l).clone())?, force(&g, (*r).clone())?)))
    };
    let mut out = Vec::new();
    for &level in levels {
        let fact = (&cx.types[level], Named::Level(level));
        let read = read_fact(cx, fact, Against::Nothing, |cx| sides(cx, level))?;
        let Some((l, r)) = read.flatten() else {
            continue;
        };
        let ctor = |v: &Value| match v {
            Value::Ctor(d, c, _) if *d == bool_data => Some(*c == tru),
            _ => None,
        };
        match (ctor(&l), ctor(&r)) {
            (None, Some(is_true)) => out.push((level, l, is_true, false)),
            (Some(is_true), None) => out.push((level, r, is_true, true)),
            _ => {}
        }
    }
    Ok(out)
}

/// Hypotheses `h1: e = True` and `h2: e = False` (either way round) for the
/// same `e`, whatever `e` is: no reader or decision needed.
///
/// With both turned to the form `e = C` (a `J` along `C = e` into `y = C`,
/// when the constructor is on the left), the proof of `False = True` is
/// two `J`s: along `h2` into `y = e`, from `byComputing`, gives `False = e`; along
/// `h1` into `False = y`, from that, gives `False = True`. `Bool.falseNotTrue`
/// refutes it.
fn bool_clash(cx: &mut Ctx, goal: &Value, levels: &[usize]) -> Result<Option<Term>> {
    let facts = bool_facts(cx, levels)?;
    let g = cx.g();
    let mut pair = None;
    'search: for a in &facts {
        if !a.2 {
            continue;
        }
        for b in &facts {
            if !b.2 && conv(&g, cx.level(), &a.1, &b.1)? {
                pair = Some((a.clone(), b.clone()));
                break 'search;
            }
        }
    }
    let Some(((t_level, e, _, t_left), (f_level, _, _, f_left))) = pair else {
        return Ok(None);
    };
    let bool_data = builtin_data(cx, Builtin::Bool)?;
    let bool_ty = || Some(Rc::new(Term::data(bool_data, Vec::new())));
    let (tru, fls) = (
        builtin_ctor(cx, Builtin::True)?,
        builtin_ctor(cx, Builtin::False)?,
    );
    let ctor = |(d, c): (DataId, usize)| Term::ctor(d, c, Vec::new());
    let motive = |body: Term| {
        Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "q".into(),
                Icit::Explicit,
                Rc::new(body),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        )
    };
    let var = |level: usize| Term::Var(cx.level() - 1 - level);
    // `h: C = e` turned into `e = C`.
    let turned = |h: Term, c: Term, flipped: bool| {
        if !flipped {
            return h;
        }
        let body = Term::Eq(bool_ty(), Rc::new(Term::Var(1)), Rc::new(c));
        Term::transport(
            Rc::new(motive(body)),
            Rc::new(Term::Refl),
            Rc::new(h),
            ProofMark::Unknown,
        )
    };
    let e_term = cx.quote_or_written(&e)?;
    let h_true = turned(var(t_level), ctor(tru), t_left);
    let h_false = turned(var(f_level), ctor(fls), f_left);
    let e_under = e_term.shift(&g, 2, 0)?;
    let back = Term::Eq(bool_ty(), Rc::new(Term::Var(1)), Rc::new(e_under));
    let false_eq_e = Term::transport(
        Rc::new(motive(back)),
        Rc::new(Term::Refl),
        Rc::new(h_false),
        ProofMark::Unknown,
    );
    let forward = Term::Eq(bool_ty(), Rc::new(ctor(fls)), Rc::new(Term::Var(1)));
    let false_eq_true = Term::transport(
        Rc::new(motive(forward)),
        Rc::new(false_eq_e),
        Rc::new(h_true),
        ProofMark::Unknown,
    );
    let void_proof = Term::app(
        Term::Def(builtin_def(cx, Builtin::FalseNotTrue)?),
        false_eq_true,
    );
    absurd(cx, void_proof, goal).map(Some)
}

/// The most nodes of a normal form [`by_known_value`] reads, a fact's or a
/// known value's: a larger one isn't looked at.
const KNOWN_READ_BACK_NODES: u64 = 2_000;

/// The most pairs of a known value and an equation that mentions it
/// [`by_known_value`] tries in a case, the latest hypotheses first.
const KNOWN_PAIRS: usize = 1_000;

/// The most steps [`by_known_value`] takes in one case, and, below, in all
/// the cases of one try. They are its own, not taken from [`STEPS`], so
/// that a proof close to that limit doesn't go over it for a step that
/// finds nothing.
const KNOWN_CASE_STEPS: u64 = 200_000;
const KNOWN_STEPS: u64 = 2_000_000;

/// A hypothesis that says what constructor a stuck value is: `e = C …`, or
/// `C … = e`.
#[derive(Clone)]
struct KnownValue {
    level: usize,
    ty: Value,
    stuck: Value,
    ctor: Value,
    ctor_on_left: bool,
}

fn known_values(cx: &Ctx, levels: &[usize]) -> Result<Vec<KnownValue>> {
    let g = cx.g();
    let mut out = Vec::new();
    for &level in levels {
        let forced = stitchwort_core::value::force_ref(&g, &cx.types[level])?;
        let Value::Eq(ty, l, r) = &*forced else {
            continue;
        };
        let (l, r) = (force(&g, (**l).clone())?, force(&g, (**r).clone())?);
        let ctor = |v: &Value| Ok::<_, Diagnostic>(ctor_side(&g, false, v)?.is_some());
        let ctor_on_left = match (ctor(&l)?, ctor(&r)?) {
            (true, false) if is_stuck(&r) => true,
            (false, true) if is_stuck(&l) => false,
            _ => continue,
        };
        let (stuck, ctor) = if ctor_on_left { (r, l) } else { (l, r) };
        out.push(KnownValue {
            level,
            ty: (**ty).clone(),
            stuck,
            ctor,
            ctor_on_left,
        });
    }
    Ok(out)
}

/// A proof of `goal` from two hypotheses that can't both hold once one is
/// put into the other: `known: e = C …` (or `C … = e`), which says what
/// constructor the stuck value `e` is, and an equation `fact` that mentions
/// `e` and, with `C …` in its place, computes to an equation of different
/// constructors (`head.returned = Some day` beside `head.returned.isNone =
/// True`, which is then `False = True`). A split replaces its value where
/// the case shows it; what a definition folded away (`loan.isOpen`) comes
/// to light later, and is then split as if nothing were known of it.
///
/// `e` is found in the fact's normal form, as a term; any function that
/// computes on the constructor counts. The proof is `fact` carried along
/// `known`, `J (y q => fact's type [y/e]) fact known`, bound by a `let`,
/// and [`contradiction`] of that. The motive is checked first, as `rewrite`
/// checks its own: something in the fact may depend on `e`.
///
/// It can't stand in for [`bool_clash`], which has no limits, comes before
/// `t`, and closes a goal that holds an unknown.
///
/// Running out of steps, frames or size here means "not closed this way",
/// never an error: a fact can be as costly to compute as it likes (`fits
/// (Some 5000000)`), and the case may close without it. Not for a goal that
/// holds an unknown, which this proof would leave unsolved.
fn by_known_value(cx: &mut Ctx, run: &Run, goal: &Value) -> Result<Option<Term>> {
    let levels = visible(cx);
    let Some(found) = within_known_steps(cx, run, |cx| known_clash(cx, &levels))? else {
        return Ok(None);
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let term = within_known_steps(cx, run, |cx| {
        if holds_unknown(cx, goal)? {
            return Ok(None);
        }
        refute_clash(cx, found, goal)
    })?;
    match &term {
        Some(_) => run.closed.borrow_mut().contradiction += 1,
        None => snapshot.restore(cx),
    }
    Ok(term)
}

/// `f` within what is left of [`KNOWN_CASE_STEPS`] and [`KNOWN_STEPS`], and
/// as much big-number work as takes about as long; `None` too if that isn't
/// enough.
fn within_known_steps<T>(
    cx: &mut Ctx,
    run: &Run,
    f: impl FnOnce(&mut Ctx) -> Result<Option<T>>,
) -> Result<Option<T>> {
    let left = run.known_steps.get();
    if left == 0 {
        return Ok(None);
    }
    let limits = stitchwort_core::Limits {
        work: left.min(KNOWN_CASE_STEPS),
        stack: 128 * 1024,
        size: READ_BACK_NODES,
        frames: 10_000,
        native_frames: 10_000,
    };
    let before = cx.g().machine.budget.total_work();
    let result = crate::omega::within_try(cx, limits, |cx| {
        let words = cx.g().machine.budget.start_words(crate::unify::CHEAP_WORDS);
        let result = f(cx);
        if cx.g().machine.budget.end_words(words) {
            return Ok(None);
        }
        result
    });
    let spent = cx.g().machine.budget.total_work().saturating_sub(before);
    run.known_steps.set(left.saturating_sub(spent));
    result.unwrap_or(Ok(None))
}

/// What [`known_clash`] found: the fact at level `fact`, whose type is
/// `body` with `known`'s stuck value for `y` (under `y` and `q`), and `ty`,
/// an equation of different constructors, with its constructor.
struct KnownClash {
    known: KnownValue,
    fact: usize,
    body: Term,
    ty: Value,
}

fn known_clash(cx: &mut Ctx, levels: &[usize]) -> Result<Option<KnownClash>> {
    let known = known_values(cx, levels)?;
    if known.is_empty() {
        return Ok(None);
    }
    let g = cx.g();
    let n = cx.level();
    let mut needles = Vec::new();
    for k in known {
        if let Some(needle) = quote_at_most(&g, n, &k.stuck, KNOWN_READ_BACK_NODES)? {
            needles.push((k, needle, Vec::new()));
        }
    }
    let mut by_root: HashMap<Root, Vec<usize>> = HashMap::default();
    for (i, (_, needle, _)) in needles.iter().enumerate() {
        if let Some(root) = root(needle, 0) {
            by_root.entry(root).or_default().push(i);
        }
    }
    // Each equation among the hypotheses, read back and walked once, for the
    // known values it mentions. Neither the walk nor a comparison computes
    // anything, so each node and each comparison is charged a step here.
    let mut facts: Vec<(usize, Term)> = Vec::new();
    for &level in levels {
        let equation = matches!(
            &*stitchwort_core::value::force_ref(&g, &cx.types[level])?,
            Value::Eq(..)
        );
        if !equation {
            continue;
        }
        let Some(fact) = quote_at_most(&g, n, &cx.types[level], KNOWN_READ_BACK_NODES)? else {
            continue;
        };
        for (term, under) in fact.subterms() {
            g.machine.budget.step()?;
            let same_root = root(term, under).and_then(|root| by_root.get(&root));
            for &i in same_root.into_iter().flatten() {
                let (k, needle, mentioned_in) = &mut needles[i];
                if k.level == level || mentioned_in.last() == Some(&facts.len()) {
                    continue;
                }
                g.machine.budget.step()?;
                if crate::matching::same_shifted(needle, term, under, 0) {
                    mentioned_in.push(facts.len());
                }
            }
        }
        facts.push((level, fact));
    }
    let mut pairs = 0;
    for (k, needle, mentioned_in) in &needles {
        for (fact, fact_ty) in mentioned_in.iter().map(|&i| &facts[i]) {
            pairs += 1;
            if pairs > KNOWN_PAIRS {
                return Ok(None);
            }
            // The fact's type under `y` and `q`, `y` in `e`'s place.
            let body = crate::check::abstract_needle(&g, fact_ty, n, needle, 2, &Term::Var(1))?;
            let mut env = cx.env[..n].to_vec();
            env.push(k.ctor.clone());
            env.push(k.ctor.clone());
            let ty = eval(&g, &env, &body)?;
            if !clashes(cx, &ty)? {
                continue;
            }
            let mut kcx = crate::rewrite::kernel_context(cx)?;
            kcx.bind("y".into(), k.ty.clone(), cx.mark_of_type(&k.ty));
            let y = kcx.last_var();
            kcx.bind(
                "q".into(),
                Value::Eq(
                    Rc::new(k.ty.clone()).into(),
                    Rc::new(k.stuck.clone()).into(),
                    Rc::new(y).into(),
                ),
                ProofMark::Proof,
            );
            match crate::kernel::check_type(&mut kcx, &body) {
                Ok(_) => {
                    return Ok(Some(KnownClash {
                        known: k.clone(),
                        fact: *fact,
                        body,
                        ty,
                    }));
                }
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => continue,
            }
        }
    }
    Ok(None)
}

/// What a term is an application of, and to how many arguments: only terms
/// with the same root can be the same.
#[derive(PartialEq, Eq, Hash)]
enum Root {
    /// A variable, by its index outside the binders the term is under.
    Var(usize, usize),
    Def(stitchwort_core::DefId, usize),
    Other(usize),
}

/// The root of `term`, found under `under` binders: `None` for one that
/// applies a variable bound there, which nothing outside them can equal.
fn root(term: &Term, under: usize) -> Option<Root> {
    let mut head = term.strip_loc();
    let mut args = 0;
    while let Term::App(f, ..) = head {
        head = f.strip_loc();
        args += 1;
    }
    match head {
        Term::Var(ix) => ix.checked_sub(under).map(|ix| Root::Var(ix, args)),
        Term::Def(d) => Some(Root::Def(*d, args)),
        _ => Some(Root::Other(args)),
    }
}

/// Whether `ty` is an equation of different constructors, as
/// [`different_ctors`] finds one.
fn clashes(cx: &mut Ctx, ty: &Value) -> Result<bool> {
    let mark = cx.mark();
    let level = cx.level();
    cx.bind_hidden(KNOWN.into(), ty.clone());
    let clash = different_ctors(cx, level);
    cx.reset(mark);
    Ok(clash?.is_some())
}

fn refute_clash(cx: &mut Ctx, found: KnownClash, goal: &Value) -> Result<Option<Term>> {
    let KnownClash {
        known: k,
        fact,
        body,
        ty,
    } = found;
    let g = cx.g();
    let n = cx.level();
    let lam2 = |body: Term| {
        Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "q".into(),
                Icit::Explicit,
                Rc::new(body),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        )
    };
    let at = |l: usize| Term::Var(n - 1 - l);
    let equation = if k.ctor_on_left {
        // `J (y q => y = C …) byComputing known : e = C …`.
        let turn = Term::Eq(
            Some(Rc::new(cx.quote_folded(&k.ty)?.shift(&g, 2, 0)?)),
            Rc::new(Term::Var(1)),
            Rc::new(cx.quote_folded(&k.ctor)?.shift(&g, 2, 0)?),
        );
        Term::transport(
            Rc::new(lam2(turn)),
            Rc::new(Term::Refl),
            Rc::new(at(k.level)),
            ProofMark::Unknown,
        )
    } else {
        at(k.level)
    };
    let moved = Term::transport(
        Rc::new(lam2(body)),
        Rc::new(at(fact)),
        Rc::new(equation),
        ProofMark::Unknown,
    );
    let ty_term = cx.quote_folded(&ty)?;
    let name = Name::from(KNOWN);
    let mark = cx.mark();
    let closed = (|| -> Result<Option<Term>> {
        cx.define(None, name.clone(), ty, ty_term.clone(), moved.clone())?;
        match different_ctors(cx, n)? {
            Some(eq) => contradiction(cx, eq, goal).map(Some),
            None => Ok(None),
        }
    })();
    cx.reset(mark);
    Ok(closed?.map(|term| Term::let_(name, ty_term, moved, term)))
}

/// The `cases` trace's phase for [`by_known_value`].
const KNOWN_VALUE: &str = "by a known value";

/// The name [`by_known_value`] binds a fact under once a known value is put
/// into it: not one a program can write.
const KNOWN: &str = "%known";

/// `Void.impossible` (or `Void.absurd`, for a goal that isn't a proposition)
/// of `J (y q => D y) Trivial h`, where `D` is a helper that is `Unit` at
/// `h`'s left constructor and `Void` at the others. Two kinds of equation
/// need no helper: on `Bool`, `Bool.falseNotTrue`, and on `Ordering`, its
/// six lemmas such as `Ordering.lessNotEqual`, once they're bound. The
/// `compare` laws meet `Ordering`'s equations in most of their cases, and
/// a helper for each would be a declaration of its own.
fn contradiction(cx: &mut Ctx, eq: CtorEquation, goal: &Value) -> Result<Term> {
    let h = Term::Var(cx.level() - 1 - eq.level);
    if let Some(lemma) = ordering_distinct(cx, &eq) {
        return absurd(cx, Term::app(Term::Def(lemma), h), goal);
    }
    let g = cx.g();
    let bool_data = builtin_data(cx, Builtin::Bool)?;
    // Until the prelude has admitted `Bool.falseNotTrue`, a `Bool` equation
    // takes the helper below like any other type's; that is how the lemma
    // itself is proved, by `()`.
    let false_not_true = g.env.registry().def(Builtin::FalseNotTrue);
    let void_proof = if let (true, Some(lemma), true) =
        (eq.d == bool_data, false_not_true, eq.peeled.is_empty())
    {
        // `Bool.falseNotTrue h`, or for `h: True = False`, of `h` turned
        // round by `J (y q => y = True) byComputing h`.
        let tru = builtin_ctor(cx, Builtin::True)?;
        let false_true = if eq.left.0 == tru.1 {
            let motive_body = Term::Eq(
                Some(Rc::new(Term::data(bool_data, Vec::new()))),
                Rc::new(Term::Var(1)),
                Rc::new(Term::ctor(tru.0, tru.1, Vec::new())),
            );
            let motive = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "q".into(),
                    Icit::Explicit,
                    Rc::new(motive_body),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            );
            Term::transport(
                Rc::new(motive),
                Rc::new(Term::Refl),
                Rc::new(h),
                ProofMark::Unknown,
            )
        } else {
            h
        };
        Term::app(Term::Def(lemma), false_true)
    } else {
        let unit = builtin_data(cx, Builtin::Unit)?;
        let void = builtin_data(cx, Builtin::Void)?;
        let trivial = builtin_ctor(cx, Builtin::Trivial)?;
        let branches = clash_branches(&g, eq.d, eq.left.0, &eq.peeled, unit, void);
        let left = force(&g, cx.types[eq.level].clone())?;
        let Value::Eq(_, l, _) = left else {
            unreachable!("an equation")
        };
        let motive = family(cx, &eq.ty, &l, eq.d, branches, &Value::Sort(Sort::Prop))?;
        Term::transport(
            Rc::new(motive),
            Rc::new(Term::ctor(trivial.0, trivial.1, Vec::new())),
            Rc::new(h),
            ProofMark::Unknown,
        )
    };
    absurd(cx, void_proof, goal)
}

/// The branches of a helper that is `Unit` on values shaped like the left
/// side of an equation and `Void` elsewhere: `Unit` at constructor `left`
/// of `d` when `peeled` is empty, and otherwise at the constructors it
/// lists, each looked at in the field the next level goes into.
///
/// Depth: one frame for each of `peeled`'s levels, at most `PEEL_LIMIT + 1`.
fn clash_branches(
    g: &Ev,
    d: DataId,
    left: usize,
    peeled: &[Peeled],
    unit: DataId,
    void: DataId,
) -> Vec<Branch> {
    g.data(d)
        .ctors()
        .iter()
        .enumerate()
        .map(|(c, ctor)| {
            let body = match peeled.split_first() {
                Some((next, rest)) if c == left => {
                    let inner = clash_branches(g, next.d, next.left, rest, unit, void);
                    Term::Case(ctor.fields.len() - 1 - next.field, next.d, inner.into())
                }
                _ => Term::data(if c == left { unit } else { void }, Vec::new()),
            };
            Branch {
                names: ctor.fields.iter().map(|(n, _)| n.clone()).collect(),
                body: Some(Rc::new(body)),
            }
        })
        .collect()
}

/// The lemma refuting `eq` when it's an equation of two different
/// `Ordering`s (`Ordering.lessNotEqual` for `Less = Equal`): `None` for
/// another type, or while the prelude loads, before the lemma is admitted.
fn ordering_distinct(cx: &Ctx, eq: &CtorEquation) -> Option<stitchwort_core::DefId> {
    let g = cx.g();
    let registry = g.env.registry();
    if registry.data(Builtin::Ordering) != Some(eq.d) {
        return None;
    }
    let which = |c: usize| {
        [
            Builtin::OrderingLess,
            Builtin::OrderingEqual,
            Builtin::OrderingGreater,
        ]
        .into_iter()
        .find(|b| registry.ctor(*b) == Some((eq.d, c)))
    };
    let lemma = match (which(eq.left.0)?, which(eq.right.0)?) {
        (Builtin::OrderingLess, Builtin::OrderingEqual) => Builtin::LessNotEqual,
        (Builtin::OrderingLess, Builtin::OrderingGreater) => Builtin::LessNotGreater,
        (Builtin::OrderingEqual, Builtin::OrderingLess) => Builtin::EqualNotLess,
        (Builtin::OrderingEqual, Builtin::OrderingGreater) => Builtin::EqualNotGreater,
        (Builtin::OrderingGreater, Builtin::OrderingLess) => Builtin::GreaterNotLess,
        (Builtin::OrderingGreater, Builtin::OrderingEqual) => Builtin::GreaterNotEqual,
        _ => return None,
    };
    registry.def(lemma)
}

/// `goal` from a proof of `Void`: `Void.impossible` for a proposition,
/// `Void.absurd` otherwise.
pub(crate) fn absurd(cx: &mut Ctx, void_proof: Term, goal: &Value) -> Result<Term> {
    let goal_term = cx.quote_folded(goal)?;
    let via = if is_proposition(cx, goal)? {
        builtin_def(cx, Builtin::VoidImpossible)?
    } else {
        builtin_def(cx, Builtin::VoidAbsurd)?
    };
    Ok(Term::app(
        Term::app_icit(Term::Def(via), goal_term, Icit::Implicit),
        void_proof,
    ))
}

/// `y q => helper … y`, a motive for `J` along an equation `l = y` of type
/// `ty`, where the helper is lifted with the case tree `case y of branches`
/// (of type `result`, which mustn't mention `y`).
fn family(
    cx: &mut Ctx,
    ty: &Value,
    l: &Value,
    d: DataId,
    branches: Vec<Branch>,
    result: &Value,
) -> Result<Term> {
    let mark = cx.mark();
    let y = cx.level();
    cx.bind_hidden("y".into(), ty.clone());
    cx.bind_hidden(
        "q".into(),
        Value::Eq(
            Rc::new(ty.clone()).into(),
            Rc::new(l.clone()).into(),
            Rc::new(cx.env[y].clone()).into(),
        ),
    );
    let body = Term::Case(1, d, branches.into());
    let call = crate::lift::draft(cx, cx.level(), Vec::new(), body, result, cx.span);
    cx.reset(mark);
    let call = call?;
    Ok(Term::Lam(
        "y".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "q".into(),
            Icit::Explicit,
            Rc::new(call),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    ))
}

pub(crate) fn is_proposition(cx: &Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    Ok(match force(&g, goal.clone())? {
        Value::Eq(..) => true,
        Value::Data(d, _) => g.data(d).sort() == Sort::Prop,
        other => {
            // The type read back as written first: its sort is the same as
            // its unfolding's, since a term has one type up to conversion
            // (no cumulativity, docs/core.md), and for a statement about a
            // large program (`SelfFollows self selfTwin`, a two-run walk's
            // premise) reading it back unfolded is most of the cost
            // (SW-4469). Not with an unknown in it, which the kernel can't
            // type, nor where the kernel refuses it: then as before.
            let folded = cx.quote_folded(&other)?;
            if !folded.subterms().any(|(t, _)| matches!(t, Term::Meta(_))) {
                let mut kcx = crate::rewrite::kernel_context(cx)?;
                // Glued, as only whether the sort is `Prop` is kept.
                match crate::kernel::infer(&mut kcx, &folded) {
                    Ok((_, ty)) => return Ok(matches!(force(&g, ty)?, Value::Sort(Sort::Prop))),
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => {}
                }
            }
            let term = cx.quote_unfolded(&other)?;
            let mut kcx = crate::rewrite::kernel_context(cx)?;
            match crate::kernel::infer(&mut kcx, &term) {
                Ok((_, ty)) => matches!(force(&g, ty)?, Value::Sort(Sort::Prop)),
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => true,
            }
        }
    })
}

/// A hypothesis `C a1 … = C b1 …` adds `ai = bi` for each field that
/// differs and isn't known equal already (§5.4, 3), as `let`s, and the case
/// starts again with them. `None` if there's nothing to add.
fn take_apart(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let mut facts: Vec<(usize, usize, Value, Value, Value)> = Vec::new();
    for eq in ctor_equations(cx, &visible(cx))? {
        if eq.left.0 != eq.right.0 {
            continue;
        }
        let ctor = &g.data(eq.d).ctors()[eq.left.0];
        for (i, (a, b)) in eq.left.1.iter().zip(&eq.right.1).enumerate() {
            // `mentions_fields` before `conv`: a field whose type depends on
            // an earlier field could have different types on the two sides,
            // and `conv` needs one type, as it skips proofs by position.
            // Proof fields are equal by irrelevance; a type field isn't
            // (`MkH Bool = MkH Nat` gives `Bool = Nat`).
            // Proof fields are equal by irrelevance, as in `take_apart`.
            if ctor.field_sorts.get(i) == Some(&Sort::Prop)
                || mentions_fields(&ctor.fields[i].1, i)
                || conv(&g, cx.level(), a, b)?
            {
                continue;
            }
            let Value::Data(_, params) = force(&g, eq.ty.clone())? else {
                continue;
            };
            // A field's type is in the context of the parameters and the
            // earlier fields (SW-975: evaluating it under the parameters
            // alone misread `List a` in `Cons`'s tail and `b` in a pair's
            // second field). It doesn't mention those fields (checked
            // above), so either side's fields will do; the left's are used.
            let np = g.data(eq.d).params().len();
            let env: Vec<Value> = params[..np]
                .iter()
                .chain(&eq.left.1[..i])
                .cloned()
                .collect();
            let field_ty = eval(&g, &env, &ctor.fields[i].1)?;
            let fact = Value::Eq(
                Rc::new(field_ty.clone()).into(),
                Rc::new(a.clone()).into(),
                Rc::new(b.clone()).into(),
            );
            if visible(cx)
                .into_iter()
                .any(|l| guess::conv(&g, cx.level(), &cx.types[l], &fact))
            {
                continue;
            }
            facts.push((eq.level, i, a.clone(), field_ty, fact));
        }
    }
    if facts.is_empty() {
        return Ok(None);
    }
    let mark = cx.mark();
    let mut lets = Vec::new();
    for (level, i, a, field_ty, fact) in facts {
        let proof = field_proof(cx, level, i, &a, &field_ty)?;
        let fact_term = cx.quote_within(FIELD_STEPS, &fact)?;
        run.facts.set(run.facts.get() + 1);
        let name = format!("{FACT}{}", run.facts.get());
        run.injected.borrow_mut().push(Name::from(name.as_str()));
        lets.push((Name::from(name.as_str()), fact_term.clone(), proof.clone()));
        cx.define(Some(&name), name.as_str().into(), fact, fact_term, proof)?;
    }
    let body = node(cx, run, goal);
    cx.reset(mark);
    let mut body = body?;
    for (name, ty, value) in lets.into_iter().rev() {
        body = Term::let_(name, ty, value, body);
    }
    Ok(Some(body))
}

/// The steps that computing a side of a field's equation may take to be written
/// out in its proof ([`Ctx::quote_within`]): past them its calls stay calls.
const FIELD_STEPS: u64 = 20_000;

/// The proof that field `i` of the constructor equation at `level` has
/// equal sides, `a = b` (`a` the left side's field, of type `field_ty`):
/// `J` along the equation with a projection ([`take_apart`]).
fn field_proof(cx: &mut Ctx, level: usize, i: usize, a: &Value, field_ty: &Value) -> Result<Term> {
    let g = cx.g();
    let Value::Eq(ty, l, _) = force(&g, cx.types[level].clone())? else {
        unreachable!("an equation")
    };
    let Value::Data(d, _) = force(&g, (*ty).clone())? else {
        unreachable!("data")
    };
    let data = g.data(d);
    let Value::Ctor(_, c, _) = force(&g, (*l).clone())? else {
        unreachable!("a constructor")
    };
    // `case y of C … fi … => fi | _ => a`, under each branch's fields.
    let a_term = cx.quote_within(FIELD_STEPS, a)?;
    let mut branches = Vec::new();
    for (k, ctor) in data.ctors().iter().enumerate() {
        let fields = ctor.fields.len();
        // The branch is under y, q and the fields.
        let body = if k == c {
            Term::Var(fields - 1 - i)
        } else {
            a_term.shift(&g, 2 + fields, 0)?
        };
        branches.push(Branch {
            names: ctor.fields.iter().map(|(n, _)| n.clone()).collect(),
            body: Some(Rc::new(body)),
        });
    }
    let project = family(cx, &ty, &l, d, branches, field_ty)?;
    // `J (y q => a = project y) byComputing h : a = project r`, which computes to
    // `a = b`.
    let Term::Lam(_, _, inner, _) = &project else {
        unreachable!("a lambda")
    };
    let Term::Lam(_, _, call, _) = &**inner else {
        unreachable!("a lambda")
    };
    let motive_body = Term::Eq(
        Some(Rc::new(cx.quote_or_written(field_ty)?.shift(&g, 2, 0)?)),
        Rc::new(a_term.shift(&g, 2, 0)?),
        call.clone(),
    );
    let motive = Term::Lam(
        "y".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "q".into(),
            Icit::Explicit,
            Rc::new(motive_body),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    let proof = Term::transport(
        Rc::new(motive),
        Rc::new(Term::Refl),
        Rc::new(Term::Var(cx.level() - 1 - level)),
        ProofMark::Unknown,
    );
    Ok(proof)
}

/// The equations a fact `C a… = C b…` at `level` gives for its fields
/// whose sides differ, as [`take_apart`] finds them: the field's number,
/// `aᵢ = bᵢ` and its proof. `None` if it isn't such an equation.
pub(crate) fn field_equations(
    cx: &mut Ctx,
    level: usize,
) -> Result<Option<Vec<(usize, Value, Term)>>> {
    let g = cx.g();
    let Some(eq) = ctor_equation(cx, level)? else {
        return Ok(None);
    };
    if eq.left.0 != eq.right.0 {
        return Ok(None);
    }
    let Value::Data(_, params) = force(&g, eq.ty.clone())? else {
        return Ok(None);
    };
    let ctor = &g.data(eq.d).ctors()[eq.left.0];
    let np = g.data(eq.d).params().len();
    let mut out = Vec::new();
    for (i, (a, b)) in eq.left.1.iter().zip(&eq.right.1).enumerate() {
        if ctor.field_sorts.get(i) == Some(&Sort::Prop)
            || mentions_fields(&ctor.fields[i].1, i)
            || conv(&g, cx.level(), a, b)?
        {
            continue;
        }
        let env: Vec<Value> = params[..np]
            .iter()
            .chain(&eq.left.1[..i])
            .cloned()
            .collect();
        let field_ty = eval(&g, &env, &ctor.fields[i].1)?;
        let fact = Value::Eq(
            Rc::new(field_ty.clone()).into(),
            Rc::new(a.clone()).into(),
            Rc::new(b.clone()).into(),
        );
        let proof = field_proof(cx, level, i, a, &field_ty)?;
        out.push((i, fact, proof));
    }
    Ok(Some(out))
}

/// Which equations [`substitute`] may use.
#[derive(Clone, Copy, PartialEq)]
enum Equations {
    /// Those of [`take_apart`], and in some tries those the proof wrote.
    Facts,
    /// Those of the splits before: one of a field, `slot.kind = Numbers`, says
    /// what a variable is once `slot` itself is split, and nothing else does,
    /// as that variable counts as known and isn't split.
    Splits,
}

/// A fact [`take_apart`] added, `x = t` or `t = x` with `x` a variable that
/// something else in scope mentions, eliminates `x` (SW-3344): `t` is put in
/// its place in the goal and in every hypothesis that mentions it, and the
/// case starts again. So `h: Some x = Some y` proves `f x = f y`. When both
/// sides are variables, the right one is replaced.
///
/// The hypotheses that mention `x` (and those that mention them) are
/// copied with `t` in its place, under their own names, so the originals
/// can no longer be referred to (as a split's copies replace them). The
/// proof is `J (z q => (d…: D… [z/x]) → G [z/x]) (d… => cases) e d…`,
/// where `e: t = x` is the fact, or the fact turned round by `J`. `None`
/// if no fact fits: `t` mentions `x`, or a hypothesis `t` mentions would
/// have to be copied, or nothing but the fact mentions `x`, or the goal or a
/// copy mentions the fact.
fn substitute(cx: &mut Ctx, run: &Rc<Run>, goal: &Value, from: Equations) -> Result<Option<Term>> {
    let g = cx.g();
    let n = cx.level();
    let injected = run.injected.borrow().clone();
    // In `cases x then t` (SW-4474), a hypothesis as written, `kind =
    // Minus`, is used too: with a constructor on one side and a variable on
    // the other, it says what the split isn't allowed to learn by splitting
    // the variable. Plain `cases` uses one only in the try after all others,
    // so its proofs keep their terms, and there whatever the other side is.
    let any = run.last == Last::Written;
    let written = any || !run.targets.is_empty();
    if from == Equations::Facts && injected.is_empty() && !written {
        return Ok(None);
    }
    let substituted: Vec<Name> = run
        .substituted
        .borrow()
        .iter()
        .map(|(n, _)| n.clone())
        .collect();
    let visible = visible(cx);
    let mut facts: Vec<usize> = Vec::new();
    for &l in &visible {
        if substituted.contains(&cx.names[l]) {
            continue;
        }
        if match from {
            Equations::Facts => {
                injected.contains(&cx.names[l]) || written && written_fact(cx, l, any)?
            }
            Equations::Splits => is_equation(cx, l) && variable_is_form(cx, l, false)?,
        } {
            facts.push(l);
        }
    }
    if facts.is_empty() {
        return Ok(None);
    }
    // The facts with a variable side, before anything is read back: most
    // nodes have none.
    let mut candidates = Vec::new();
    for fact in facts {
        let Value::Eq(a, l, r) = force(&g, cx.types[fact].clone())? else {
            continue;
        };
        let (l, r) = (force(&g, (*l).clone())?, force(&g, (*r).clone())?);
        for (var_on_right, side, other) in [(true, &r, &l), (false, &l, &r)] {
            let Value::Neutral(Head::Var(x, _, _), spine) = side else {
                continue;
            };
            let x = *x;
            if spine.is_empty() && crate::matching::is_var(&cx.env[x], x) && cx.lets[x].is_none() {
                candidates.push((fact, x, var_on_right, (*a).clone(), other.clone()));
            }
        }
    }
    if candidates.is_empty() {
        return Ok(None);
    }
    let goal_term = cx.quote_folded(goal)?;
    let goal_free = crate::matching::free_levels(&goal_term, n);
    // Every type is read, not only those after the earliest `x`: a split
    // can refine a hypothesis's type to mention a variable bound after it.
    let mut types: Vec<Vec<usize>> = Vec::with_capacity(n);
    for l in 0..n {
        types.push(crate::matching::free_levels(
            &cx.quote_folded(&cx.types[l])?,
            n,
        ));
    }
    let free_of = |l: usize| types[l].as_slice();
    let mut found = None;
    for (fact, x, var_on_right, a, other) in candidates {
        // The hypotheses `x` reaches (but the fact): those whose type
        // mentions it, or one reached already, wherever they are bound,
        // since a split may have refined an earlier hypothesis's type to
        // mention `x` or a later one reached (SW-6997). Repeated until
        // nothing more is reached; kept in level order.
        let mut reached: Vec<usize> = Vec::new();
        loop {
            let before = reached.len();
            for l in 0..n {
                if l != fact
                    && l != x
                    && !reached.contains(&l)
                    && free_of(l).iter().any(|&f| f == x || reached.contains(&f))
                {
                    reached.push(l);
                }
            }
            if reached.len() == before {
                break;
            }
        }
        reached.sort_unstable();
        let other_free = crate::matching::free_levels(&cx.quote_folded(&other)?, n);
        let a_free = crate::matching::free_levels(&cx.quote_folded(&a)?, n);
        if other_free
            .iter()
            .chain(&a_free)
            .any(|&f| f == x || reached.contains(&f))
        {
            continue;
        }
        // Of those, what must be copied: the visible ones, and what the goal
        // or a copy mentions. A hidden one nothing copied mentions (an old
        // copy) is left as it is, as nothing can name it: copying those too
        // doubled the copies at each substitution (SW-3344 review, F2).
        let mut needed: Vec<usize> = reached
            .iter()
            .copied()
            .filter(|l| visible.contains(l) || goal_free.contains(l))
            .collect();
        let mut i = 0;
        while i < needed.len() {
            for &f in free_of(needed[i]) {
                if reached.contains(&f) && !needed.contains(&f) {
                    needed.push(f);
                }
            }
            i += 1;
        }
        // Copied in an order where each copy's type mentions only copies
        // bound before it: the lowest level that is ready each time, which
        // is context order unless a split put a later variable into an
        // earlier type (SW-6995).
        needed.sort_unstable();
        let mut ordered: Vec<usize> = Vec::with_capacity(needed.len());
        while !needed.is_empty() {
            let ready = needed
                .iter()
                .position(|&l| free_of(l).iter().all(|f| *f == l || !needed.contains(f)));
            let Some(at) = ready else { break };
            ordered.push(needed.remove(at));
        }
        if !needed.is_empty() {
            continue;
        }
        let needed = ordered;
        if needed.is_empty() && !goal_free.contains(&x) {
            continue;
        }
        // What mentions the fact itself, which only one the proof wrote can be
        // named in, would need the fact at the new variable.
        if goal_free.contains(&fact) || needed.iter().any(|&l| free_of(l).contains(&fact)) {
            continue;
        }
        found = Some((fact, x, var_on_right, a, other, needed));
        break;
    }
    let Some((fact, x, var_on_right, a, t, deps)) = found else {
        return Ok(None);
    };
    let dep_types: Vec<Term> = deps
        .iter()
        .map(|&d| cx.quote_folded(&cx.types[d]))
        .collect::<Result<_>>()?;
    // `value` (a type or the goal, in the first `n` variables) with `x`
    // as `with`, and each copied hypothesis as its copy, from `copies` on.
    let replaced = |cx: &Ctx, value: &Term, with: Value, copies: usize| -> Result<Value> {
        let mut env = cx.env[..n].to_vec();
        env[x] = with;
        for (i, &d) in deps.iter().enumerate() {
            env[d] = Value::var_unmarked(copies + i);
        }
        Ok(eval(&g, &env, value)?)
    };
    let copy_name =
        |cx: &Ctx, d: usize| (cx.name_of_level(d).map(str::to_string), cx.names[d].clone());

    // The motive, `z q => (d…: D… [z/x]) → G [z/x]`.
    let mark = cx.mark();
    let motive = (|| -> Result<Term> {
        let z = cx.fresh_var(&a);
        cx.bind_hidden("z".into(), a.clone());
        let q_ty = Value::Eq(
            Rc::new(a.clone()).into(),
            Rc::new(t.clone()).into(),
            Rc::new(z.clone()).into(),
        );
        cx.bind_hidden("q".into(), q_ty);
        let mut pis = Vec::new();
        for (&d, d_ty) in deps.iter().zip(&dep_types) {
            let ty = replaced(cx, d_ty, z.clone(), n + 2)?;
            pis.push((cx.names[d].clone(), cx.quote_folded(&ty)?));
            cx.bind_hidden(cx.names[d].clone(), ty);
        }
        let goal = replaced(cx, &goal_term, z.clone(), n + 2)?;
        let mut body = cx.quote_folded(&goal)?;
        for (name, ty) in pis.into_iter().rev() {
            body = Term::Pi(
                name,
                Icit::Explicit,
                Rc::new(ty),
                Rc::new(body),
                ProofMark::Unknown,
            );
        }
        Ok(Term::Lam(
            "z".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "q".into(),
                Icit::Explicit,
                Rc::new(body),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        ))
    })();
    cx.reset(mark);
    let motive = motive?;

    let shown = match cx.name_of_level(fact) {
        // The case's own list of splits says it.
        _ if is_equation(cx, fact) => None,
        Some(name) if !injected.contains(&cx.names[fact]) => Some(format!(
            "`{}` is replaced by `{}`: `{name}` says they are equal",
            cx.show(&Value::var_unmarked(x)),
            cx.show(&t),
        )),
        _ => Some(format!(
            "`{}` is replaced by `{}`: an equation `cases` took apart says they are equal",
            cx.show(&Value::var_unmarked(x)),
            cx.show(&t),
        )),
    };
    // The base, `d… => cases`, with the copies in scope.
    let base = (|| -> Result<Term> {
        let mut names = Vec::new();
        for (&d, d_ty) in deps.iter().zip(&dep_types) {
            let ty = replaced(cx, d_ty, t.clone(), n)?;
            let (visible_name, name) = copy_name(cx, d);
            match visible_name {
                Some(shown) => cx.bind(&shown, ty),
                None => cx.bind_hidden(name.clone(), ty),
            }
            names.push(name);
        }
        // `x`'s name now stands for `t`, so a term after `then` that names it
        // still checks against the goal, which says `t` (review F1).
        let alias = match cx.name_of_level(x) {
            Some(name) => {
                let name = name.to_string();
                let (a_term, t_term) = (cx.quote_folded(&a)?, cx.quote_folded(&t)?);
                cx.define(
                    Some(&name),
                    name.as_str().into(),
                    a.clone(),
                    a_term.clone(),
                    t_term.clone(),
                )?;
                Some((Name::from(name.as_str()), a_term, t_term))
            }
            None => None,
        };
        let goal = replaced(cx, &goal_term, t.clone(), n)?;
        run.substituted
            .borrow_mut()
            .push((cx.names[fact].clone(), shown.clone()));
        let body = node(cx, run, &goal);
        run.substituted.borrow_mut().pop();
        let mut body = body?;
        if let Some((name, ty, value)) = alias {
            body = Term::let_(name, ty, value, body);
        }
        for name in names.into_iter().rev() {
            body = Term::Lam(name, Icit::Explicit, Rc::new(body), ProofMark::Unknown);
        }
        Ok(body)
    })();
    cx.reset(mark);
    let base = base?;

    let at = |l: usize| Term::Var(n - 1 - l);
    let equation = if var_on_right {
        at(fact)
    } else {
        // `J (z q => z = x) byComputing fact : t = x`.
        let a_term = cx.quote_folded(&a)?.shift(&g, 2, 0)?;
        let turn = Term::Eq(
            Some(Rc::new(a_term)),
            Rc::new(Term::Var(1)),
            Rc::new(Term::Var(n + 1 - x)),
        );
        let turn = Term::Lam(
            "z".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "q".into(),
                Icit::Explicit,
                Rc::new(turn),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        Term::transport(
            Rc::new(turn),
            Rc::new(Term::Refl),
            Rc::new(at(fact)),
            ProofMark::Unknown,
        )
    };
    let mut proof = Term::transport(
        Rc::new(motive),
        Rc::new(base),
        Rc::new(equation),
        ProofMark::Unknown,
    );
    for &d in &deps {
        proof = Term::app(proof, at(d));
    }
    Ok(Some(proof))
}

/// Whether the hypothesis at `level`, one the proof has (not a fact `cases`
/// added, nor a split's equation), is an equation between a variable and a
/// constructor form, or with `any` between a variable and anything: what
/// [`substitute`] may use as written.
fn written_fact(cx: &Ctx, level: usize, any: bool) -> Result<bool> {
    Ok(!is_equation(cx, level) && variable_is_form(cx, level, any)?)
}

/// Whether the type of the hypothesis at `level` is such an equation.
fn variable_is_form(cx: &Ctx, level: usize, any: bool) -> Result<bool> {
    let g = cx.g();
    let Value::Eq(_, l, r) = force(&g, cx.types[level].clone())? else {
        return Ok(false);
    };
    let (l, r) = (force(&g, (*l).clone())?, force(&g, (*r).clone())?);
    let var = |v: &Value| matches!(v, Value::Neutral(Head::Var(..), spine) if spine.is_empty());
    Ok(var(&l) && (any || is_ctor_form(&r)) || var(&r) && (any || is_ctor_form(&l)))
}

/// Whether some hypothesis is one that [`Last::Written`]'s try may use.
fn says_what_a_variable_is(cx: &Ctx) -> Result<bool> {
    for level in visible(cx) {
        if written_fact(cx, level, true)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A hypothesis `h: P → Q` (`Q` not mentioning the proof of `P`, `P` an
/// equation) whose premise holds in this case adds `Q`, as `h byComputing` when
/// `P`'s sides compute to the same thing (`b = True → fact`, after `b` was
/// split, generalised to `True = True → fact`), or as `h e` for a
/// hypothesis `e: P`; and the case starts again with it (SW-948). `None` if
/// there's nothing to add: every such `Q` is already a hypothesis.
fn apply_guarded(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let levels = visible(cx);
    // Each fact: its type, the hypothesis it comes from, and the premise's
    // proof (`None` for `byComputing`, else a hypothesis's level).
    let mut facts: Vec<(Value, usize, Option<usize>)> = Vec::new();
    for &level in &levels {
        let Value::Pi(_, Icit::Explicit, dom, closure, _) = force(&g, cx.types[level].clone())?
        else {
            continue;
        };
        if closure.body.mentions(0) {
            continue;
        }
        let premise = force(&g, (*dom).clone())?;
        let Value::Eq(_, l, r) = &premise else {
            continue;
        };
        let given = if cx.conv_now(l, r)? {
            None
        } else {
            let mut found = None;
            for &k in &levels {
                if k != level && conv(&g, cx.level(), &cx.types[k], &premise)? {
                    found = Some(k);
                    break;
                }
            }
            match found {
                Some(k) => Some(k),
                None => continue,
            }
        };
        let fact = closure.apply(&g, Value::Refl)?;
        if !is_fact(cx, &fact) && !matches!(force(&g, fact.clone())?, Value::Pi(..)) {
            continue;
        }
        let known = levels
            .iter()
            .any(|&k| guess::conv(&g, cx.level(), &cx.types[k], &fact))
            || facts
                .iter()
                .any(|(f, ..)| guess::conv(&g, cx.level(), f, &fact));
        if known {
            continue;
        }
        facts.push((fact, level, given));
    }
    if facts.is_empty() {
        return Ok(None);
    }
    let mark = cx.mark();
    let mut lets = Vec::new();
    for (fact, level, given) in facts {
        let at = |l: usize| Term::Var(cx.level() - 1 - l);
        let premise = match given {
            None => Term::Refl,
            Some(k) => at(k),
        };
        let proof = Term::app(at(level), premise);
        let fact_term = cx.quote_or_written(&fact)?;
        run.facts.set(run.facts.get() + 1);
        let name = format!("{FACT}{}", run.facts.get());
        lets.push((Name::from(name.as_str()), fact_term.clone(), proof.clone()));
        cx.define(Some(&name), name.as_str().into(), fact, fact_term, proof)?;
    }
    let body = node(cx, run, goal);
    cx.reset(mark);
    let mut body = body?;
    for (name, ty, value) in lets.into_iter().rev() {
        body = Term::let_(name, ty, value, body);
    }
    Ok(Some(body))
}

/// A hypothesis `h: P → Q` (`Q` not mentioning the proof of `P`) applied
/// once to a proof of `P` in scope that [`apply_guarded`] doesn't use: a
/// hypothesis whose `P` isn't an equation (a plain proposition `a: Prop`
/// too), or a part of a hypothesis (a side of a conjunction, or what a test
/// fact reads as). While `Q` is again such an implication whose premise is
/// in scope, it is applied to that too: `f: a → b → c`, `x: a` and `y: b`
/// add `c`. Each such last `Q` is added, and the case is closed by the
/// closers that don't split or search (a contradiction, a hypothesis or a
/// part of one, a conjunction or record of those), or `None`, with nothing
/// added. One application per implication, never chained: `ended: trails =
/// True ∧ Token w` and `implies: trails = True → trails' = True` prove
/// `trails' = True ∧ Token w`, but a `Q` added isn't a premise for another.
fn apply_to_part(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let levels = visible(cx);
    let mut parts: Option<Parts> = None;
    let mut facts: Vec<(Value, usize, Vec<Term>)> = Vec::new();
    for &level in &levels {
        let mut ty = cx.types[level].clone();
        let mut givens = Vec::new();
        // At most one premise per binder of the hypothesis as written.
        while let Value::Pi(_, Icit::Explicit, dom, closure, _) = force(&g, ty.clone())? {
            if closure.body.mentions(0) {
                break;
            }
            let premise = (*dom).clone();
            if !premise_kind(cx, &premise)? {
                break;
            }
            let Some(given) = proof_in_scope(cx, level, &levels, &mut parts, &premise)? else {
                break;
            };
            givens.push(given);
            ty = closure.apply(&g, Value::Refl)?;
        }
        if givens.is_empty() {
            continue;
        }
        let fact = ty;
        let known = levels
            .iter()
            .any(|&k| guess::conv(&g, cx.level(), &cx.types[k], &fact));
        if known {
            continue;
        }
        facts.push((fact, level, givens));
    }
    if facts.is_empty() {
        return Ok(None);
    }
    let mark = cx.mark();
    let facts_before = run.facts.get();
    let mut lets = Vec::new();
    for (fact, level, givens) in facts {
        // Each given was read back before any fact was defined: each fact
        // defined since is one more binder over it.
        let mut proof = Term::Var(cx.level() - 1 - level);
        for given in givens {
            proof = Term::app(proof, given.shift(&g, lets.len(), 0)?);
        }
        let fact_term = cx.quote_or_written(&fact)?;
        run.facts.set(run.facts.get() + 1);
        let name = format!("{FACT}{}", run.facts.get());
        lets.push((Name::from(name.as_str()), fact_term.clone(), proof.clone()));
        cx.define(Some(&name), name.as_str().into(), fact, fact_term, proof)?;
    }
    let closed = match close_by_hypotheses(cx, goal)? {
        Some(term) => Some(term),
        None => by_parts(cx, goal)?,
    };
    cx.reset(mark);
    let Some(mut body) = closed else {
        run.facts.set(facts_before);
        return Ok(None);
    };
    for (name, ty, value) in lets.into_iter().rev() {
        body = Term::let_(name, ty, value, body);
    }
    Ok(Some(body))
}

/// Whether [`apply_to_part`] looks for a proof of `premise`: a fact as
/// [`is_fact`] sees it cheaply, or a plain proposition, a variable of type
/// `Prop` or one applied to arguments (`a`, `p x` for `p: Nat → Prop`),
/// as `byFacts` sees it (`facts::is_fact`). Not data: `f: Nat → Nat` is
/// never applied.
fn premise_kind(cx: &Ctx, premise: &Value) -> Result<bool> {
    if is_fact(cx, premise) {
        return Ok(true);
    }
    match force(&cx.g(), premise.clone())? {
        Value::Neutral(Head::Var(..), _) => crate::facts::is_fact(cx, premise),
        _ => Ok(false),
    }
}

/// A proof of `premise` in scope for the hypothesis at `level`: another
/// hypothesis of that type, or a part of one (`parts`, taken apart once).
fn proof_in_scope(
    cx: &Ctx,
    level: usize,
    levels: &[usize],
    parts: &mut Option<Parts>,
    premise: &Value,
) -> Result<Option<Term>> {
    for &k in levels {
        if k != level && says(cx, k, premise)? {
            return Ok(Some(Term::Var(cx.level() - 1 - k)));
        }
    }
    let parts = match parts {
        Some(parts) => parts,
        None => parts.insert(Parts::of(cx, levels)?),
    };
    parts.find(cx, premise)
}

/// Whether field type `ty` (in the context of the parameters and the
/// previous `i` fields) mentions a previous field.
pub(crate) fn mentions_fields(ty: &Term, i: usize) -> bool {
    ty.subterms().any(|(t, under)| {
        matches!(t, Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..)
            if *ix >= under && *ix - under < i)
    })
}

// Finding what to split on.

/// What to split on: a value the goal or a hypothesis is stuck on, of data
/// type `d`.
struct Atom {
    value: Value,
    d: DataId,
    /// Whether it is a whole side of the goal's equation (`f x = True`), not
    /// something a definition tests.
    side: bool,
    /// For a number a definition compares with numbers (a `NumCase`): those
    /// numbers, split into one case each and one for the rest. `None`: split
    /// into the constructors.
    numbers: Option<Vec<BigUint>>,
    /// Whether it was found inside a value that a running program tests
    /// ([`Reads`]).
    inside_read: bool,
}

struct Finder<'a, 'e> {
    cx: &'a Ctx<'e>,
    run: &'a Run,
    /// The first one-constructor atom met, split only if nothing else is.
    single: Option<Atom>,
    /// What the last resort splits, when nothing else is left
    /// ([`Finder::last_resort_atom`]): the innermost such value on the first
    /// chain that has one, the goal's before the hypotheses'.
    last_resort: Option<Atom>,
    /// The innermost value the goal is stuck on that isn't splittable:
    /// why a case with nothing to split stopped.
    stuck: Option<Stuck>,
    /// The split equations' left sides, as types hold them: values known
    /// in this case, never split again.
    known: Vec<Term>,
    /// The ones too large to read back ([`READ_BACK_NODES`]), compared as
    /// values.
    known_big: Vec<Value>,
    /// Values visited, against runaway sharing.
    visits: usize,
    in_goal: bool,
    /// How many stuck calls' arguments the walk is inside: a record
    /// is split only outside them.
    under_stuck: usize,
    /// The variables met in the goal, by level: the fallback's candidates.
    mentioned: Vec<usize>,
    /// Set for the survey pass ([`Finder::shared`]): `chain` records each
    /// chain instead of choosing an atom.
    survey: Option<Vec<Chain>>,
    /// Set for the second try's look at the goal's structure
    /// ([`Finder::find`]): `chain` records only the last resort's split,
    /// whether or not an atom is outside it, and chooses no atom.
    resort_only: bool,
    /// Set for the search of a [`Reads::Whole`] try ([`Finder::whole_read`]):
    /// `chain` chooses only a value that a running program tests, itself.
    whole_only: bool,
    /// In the near try, what a fact has to be about to be followed.
    about: Option<near::About>,
}

/// What the survey pass records (SW-939): a chain of stuck calls whose
/// innermost value is of a recursive type, which `cases` doesn't otherwise
/// split. Nothing on it is read back yet.
struct Chain {
    /// The stuck call it starts from.
    start: Value,
    /// What each call on it waits for, outermost first.
    links: Vec<Link>,
}

/// A value on a [`Chain`].
struct Link {
    value: Value,
    d: DataId,
    /// The stuck call the value is, where it is one as it stands: a walk
    /// that meets the value starts a chain from this very call. `None` where
    /// the chain goes on into its unfolding, which reads back differently.
    call: Option<Value>,
    /// The whole side of an equation the chain starts from, which is no
    /// link of its own: only whether it is an atom counts.
    side: bool,
}

impl Chain {
    /// The value it ends at, and its type.
    fn end(&self) -> (&Value, DataId) {
        let last = self.links.last().expect("a chain has a link");
        (&last.value, last.d)
    }

    /// Where on this chain `start` is, no further out than `from`: 0 for the
    /// call this chain starts from, `i` for its `i`th link. Found without
    /// reading anything back, so it may miss a call that reads back alike,
    /// never the other way round: values alike read back as the same term.
    fn place(&self, start: &Value, from: usize) -> Option<usize> {
        let calls = std::iter::once(Some(&self.start))
            .chain(self.links.iter().map(|link| link.call.as_ref()));
        (calls.enumerate().skip(from))
            .find(|(_, call)| call.is_some_and(|call| alike_values(call, start)))
            .map(|(at, _)| at)
    }
}

/// Chains found to be one chain, met first at its outermost call and then
/// again at calls further and further in.
///
/// The survey counts at most one of them: once one is read back whole, each
/// later one starts from a value read already, and one with a value too
/// large to read back doesn't count.
struct Family {
    /// The outermost chain, by its place among the survey's chains.
    outermost: usize,
    /// Where on it the chain found last starts ([`Chain::place`]).
    place: usize,
    /// Whether one of them has been read back whole, or starts from a value
    /// read already, so that the later ones do too.
    read: bool,
}

/// The most values the search for an atom visits in one case.
const VISITS: usize = 100_000;

/// How many times on the way to one case a program is split where it goes on
/// from an answer that there can't be ([`Finder::runs_on_from_nothing`]). The
/// second time finds what the first did; one more is for a goal that looks a
/// few operations ahead.
const MAX_FROM_NOTHING: usize = 3;

impl<'a, 'e> Finder<'a, 'e> {
    fn new(cx: &'a Ctx<'e>, run: &'a Run) -> Self {
        let mut known = Vec::new();
        let mut known_big = Vec::new();
        for level in 0..cx.level() {
            if !is_equation(cx, level) {
                continue;
            }
            if let Some(Value::Eq(_, l, _)) = guess::force(&cx.g(), &cx.types[level]) {
                let split = "find: read back, what was split";
                match cx.guess(|| read_back(&cx.g(), cx.level(), &l, split)) {
                    Ok(Some(t)) => known.push(t),
                    Ok(None) => known_big.push((*l).clone()),
                    Err(_) => {}
                }
            }
        }
        Finder {
            cx,
            run,
            single: None,
            last_resort: None,
            stuck: None,
            known,
            known_big,
            visits: 0,
            in_goal: false,
            under_stuck: 0,
            mentioned: Vec::new(),
            survey: None,
            resort_only: false,
            whole_only: false,
            about: None,
        }
    }

    /// The atom to split on in this case, if any (§5.2, §5.3).
    fn find(&mut self, goal: &Value) -> Result<Option<Atom>> {
        let cx = self.cx;
        let g = cx.g();
        if self.run.manner.near == Near::Only {
            return self.nearest(goal);
        }
        if self.run.manner.reads == Reads::Whole
            && let Some(atom) = Finder::new(cx, self.run).whole_read(goal)?
        {
            return Ok(Some(atom));
        }
        if let Some(atom) = case_phase(&g, "find: survey", || self.shared(goal))? {
            return Ok(Some(atom));
        }
        // The second try splits the hypotheses first: most of their cases
        // contradict them at once, and the goal's splits are then made only
        // in the cases left, not again under each of their own. What a
        // hypothesis waits for is split whatever it is, a record or what
        // only the last resort splits otherwise: its cases are the ones
        // that refute it. Then what the goal's structure waits for, before
        // its tests: a `match group, rest` whose other arms compute once
        // `rest` is taken apart needs none of the tests on `group`'s parts
        // that both sides make alike.
        if self.run.thrifty {
            for (_, stuck_side) in stuck_sides(cx, self.run.thrifty.then_some(true))? {
                let found = self.walk(&stuck_side)?;
                if let Some(atom) = found.or_else(|| self.single.take()) {
                    return Ok(Some(atom));
                }
                if let Some(atom) = self.last_resort.take() {
                    return Ok(Some(atom));
                }
            }
            let mut structure = Finder::new(cx, self.run);
            structure.resort_only = true;
            structure.in_goal = true;
            structure.walk(goal)?;
            if let Some(atom) = structure.last_resort.take() {
                return Ok(Some(atom));
            }
        }
        self.in_goal = true;
        // The goal's whole side (`Nat.leq n 2 = True` on `Nat.leq n 2`) waits
        // for the hypotheses: what they are stuck on says more.
        let mut side = None;
        match self.walk(goal)? {
            Some(atom) if atom.side => side = Some(atom),
            Some(atom) => return Ok(Some(atom)),
            None => {}
        }
        self.in_goal = false;
        // Parts of hypotheses too, in both tries: a fact `x.kind = Minus`
        // inside an `∧` is followed as it would be on its own. The first
        // try leaves out what a test fact reads as, which splitting the
        // test itself covers.
        for (_, stuck_side) in stuck_sides(cx, Some(self.run.thrifty))? {
            if let Some(atom) = self.walk(&stuck_side)? {
                return Ok(Some(atom));
            }
        }
        if let Some(atom) = side.or_else(|| self.single.take()) {
            return Ok(Some(atom));
        }
        // What a fact waits for (cases-closing.md §4.1, step 2.3), only
        // where nothing above is found: split before what an equation
        // `stuck = C` waits for, it sent a `cases` in tools/fmt
        // (`doc1Hangs`, `facts: DeclHangs kinds decl` beside `within:
        // decl.within1 = True`) into the comments its definition tests, past
        // the step budget (SW-6708).
        Finder::new(cx, self.run).waited_for()
    }

    /// The value that a running program in the goal waits for, or else one in
    /// a hypothesis, as the program tests it.
    fn whole_read(mut self, goal: &Value) -> Result<Option<Atom>> {
        self.whole_only = true;
        self.in_goal = true;
        if let Some(atom) = self.walk(goal)? {
            return Ok(Some(atom));
        }
        self.in_goal = false;
        for (_, stuck_side) in stuck_sides(self.cx, None)? {
            if let Some(atom) = self.walk(&stuck_side)? {
                return Ok(Some(atom));
            }
        }
        Ok(None)
    }

    /// `raw`, of type `d`, which a running program tests, as the split of
    /// it whole, if it can be split: once more too, where it is known but
    /// came up again after its split (as [`Finder::chain`]'s `resplit`).
    fn as_whole(
        &self,
        raw: &Value,
        d: DataId,
        numbers: Option<Vec<BigUint>>,
    ) -> Result<Option<Atom>> {
        if self.ctors(d).is_none() {
            return self.last_resort_atom(raw, d, numbers, false);
        }
        if self.may_have_meta(raw)? || self.is_known(raw)? && self.known_times(raw)? != 1 {
            return Ok(None);
        }
        Ok(Some(Atom {
            value: raw.clone(),
            d,
            side: false,
            numbers: None,
            inside_read: false,
        }))
    }

    /// A value of a recursive type that two or more chains of stuck calls
    /// end at, each with an atom outside it (SW-939): `List.get t 0 =
    /// List.head t` splits `t`, not `List.get t 0` and then `List.head t`,
    /// which would make cases that can't happen (one `None`, the other
    /// `Some`) and lose what ties them together. Split once: a value that
    /// is itself a field of an earlier split of its type isn't split again,
    /// so `cases` never follows a list down by itself. `Nat` is left to
    /// `arithmetic`.
    fn shared(&self, goal: &Value) -> Result<Option<Atom>> {
        let cx = self.cx;
        let mut survey = Finder::new(cx, self.run);
        survey.survey = Some(Vec::new());
        survey.in_goal = true;
        survey.walk(goal)?;
        survey.in_goal = false;
        // The whole equation, so its stuck side counts as one that would be
        // split, as the goal's sides do.
        for (equation, _) in stuck_sides(cx, self.run.thrifty.then_some(true))? {
            survey.walk(&equation)?;
        }
        let ends = self.ends(&survey.survey.take().expect("set above"))?;
        for (term, value, d) in &ends {
            let chains = ends
                .iter()
                .filter(|(other, _, _)| crate::matching::same(other, term))
                .count();
            if chains >= 2
                && !self.is_known(value)?
                && !self.may_have_meta(value)?
                && !self.split_field(term, *d)?
            {
                return Ok(Some(Atom {
                    value: value.clone(),
                    d: *d,
                    side: false,
                    numbers: None,
                    inside_read: false,
                }));
            }
        }
        Ok(None)
    }

    /// Where the chains that could meet end, in the order they were found:
    /// for each with an atom on it, and nothing but recursive types after its
    /// last atom, its last value, read back and as it is, and its type. A
    /// chain that starts from a value on an earlier one isn't a chain of its
    /// own (a stuck call met again inside another's chain), and one with a
    /// value too large to read back is left out.
    ///
    /// The values on a chain contain one another, each nearly as large as
    /// the goal, so chains are read back only where the answer can matter.
    /// Two chains meet only at the same last value, and a chain that starts
    /// from a value on another has the other's last value. So chains found
    /// to be one chain without reading them back are taken together
    /// ([`Family`]), and only families whose last value another has are read.
    fn ends(&self, chains: &[Chain]) -> Result<Vec<(Term, Value, DataId)>> {
        let cx = self.cx;
        let g = cx.g();
        let mut families: Vec<Family> = Vec::new();
        // Each chain's family.
        let mut family_of = Vec::with_capacity(chains.len());
        for (i, chain) in chains.iter().enumerate() {
            let found = families.iter_mut().enumerate().find_map(|(at, family)| {
                let place = chains[family.outermost].place(&chain.start, family.place)?;
                family.place = place;
                Some(at)
            });
            family_of.push(found.unwrap_or(families.len()));
            if found.is_none() {
                families.push(Family {
                    outermost: i,
                    place: 0,
                    read: false,
                });
            }
        }
        if families.len() < 2 {
            return Ok(Vec::new());
        }
        // Each family's last value read back, if it isn't too large.
        let mut last: Vec<Option<Term>> = Vec::with_capacity(families.len());
        for family in &families {
            let (value, _) = chains[family.outermost].end();
            last.push(read_back(&g, cx.level(), value, SURVEY_READ)?);
        }
        let met: Vec<Option<&Term>> = (last.iter().enumerate())
            .map(|(at, term)| {
                let term = term.as_ref()?;
                (last.iter().enumerate())
                    .any(|(other, t)| {
                        other != at && t.as_ref().is_some_and(|t| crate::matching::same(t, term))
                    })
                    .then_some(term)
            })
            .collect();
        let mut ends = Vec::new();
        let mut seen: Vec<Term> = Vec::new();
        for (chain, at) in chains.iter().zip(family_of) {
            let family = &mut families[at];
            let Some(end) = met[at].filter(|_| !family.read) else {
                continue;
            };
            let Some(start) = read_back(&g, cx.level(), &chain.start, SURVEY_READ)? else {
                continue;
            };
            if seen.iter().any(|t| crate::matching::same(t, &start)) {
                family.read = true;
                continue;
            }
            let Some(read) = self.read_chain(chain, start, end)? else {
                continue;
            };
            seen.extend(read);
            family.read = true;
            if self.waits_directly(chain)? {
                let (value, d) = chain.end();
                ends.push((end.clone(), value.clone(), d));
            }
        }
        Ok(ends)
    }

    /// `start` and every value on `chain` read back, its last value being
    /// `end`; `None` if one is too large.
    fn read_chain(&self, chain: &Chain, start: Term, end: &Term) -> Result<Option<Vec<Term>>> {
        let cx = self.cx;
        let mut read = vec![start];
        let (_, links) = chain.links.split_last().expect("a chain has a link");
        for link in links.iter().filter(|link| !link.side) {
            let Some(term) = read_back(&cx.g(), cx.level(), &link.value, SURVEY_READ)? else {
                return Ok(None);
            };
            read.push(term);
        }
        read.push(end.clone());
        Ok(Some(read))
    }

    /// Whether `chain` has an atom on it, and everything after its last atom
    /// is of a recursive type: a chain through a number (`Nat.leq
    /// (List.count xs p) k`) isn't decided by taking one element off `xs`.
    fn waits_directly(&self, chain: &Chain) -> Result<bool> {
        for link in chain.links.iter().rev() {
            if self.ctors(link.d).is_some_and(|n| n >= 2)
                && !self.is_known(&link.value)?
                && !self.may_have_meta(&link.value)?
            {
                return Ok(true);
            }
            if !recursive(self.cx, link.d) {
                return Ok(false);
            }
        }
        Ok(false)
    }

    /// [`Finder::chain`] in the survey pass: follows what `stuck` waits for
    /// inwards, as `chain` does, and records the chain if it ends at a value
    /// of a recursive type.
    fn survey_chain(&mut self, stuck: &Value, first: Option<(Value, DataId)>) -> Result<()> {
        let cx = self.cx;
        let g = cx.g();
        let mut links: Vec<Link> = (first.into_iter())
            .map(|(value, d)| Link {
                value,
                d,
                call: None,
                side: true,
            })
            .collect();
        let mut current = stuck.clone();
        while matches!(current, Value::Neutral(Head::Def(_), _)) {
            // No recursive value further in is what decides arithmetic.
            if int_arithmetic(&g, &current) {
                return Ok(());
            }
            let Some((value, d, _)) = blocker(cx, &current, self.run.thrifty)? else {
                break;
            };
            let next = force(&g, value.clone())?;
            let unfolded = match is_folded(&g, &next) {
                true => unfold_folded(&g, &next)?,
                false => None,
            };
            // A field of a stuck call (`(Bool.decEq a b).holds`) waits for
            // what the call waits for.
            let is_call = match &next {
                Value::Neutral(Head::Def(_), spine) => {
                    !is_folded(&g, &next) || stitchwort_core::value::is_call_field(spine)
                }
                _ => false,
            };
            // A field of a call may unfold to itself.
            let call = match &unfolded {
                Some(unfolded) => alike_values(unfolded, &next).then_some(next),
                None => is_call.then_some(next),
            };
            links.push(Link {
                value,
                d,
                call: call.clone(),
                side: false,
            });
            match unfolded.or(call) {
                Some(next) => current = next,
                None => break,
            }
        }
        if (links.last()).is_some_and(|last| !last.side && recursive(cx, last.d)) {
            let survey = self.survey.as_mut().expect("in the survey pass");
            survey.push(Chain {
                start: stuck.clone(),
                links,
            });
        }
        Ok(())
    }

    /// Whether `term`, of type `d`, is a field of a constructor of `d` that
    /// an earlier split in this case found (`xs` after `t = Cons x xs`).
    fn split_field(&self, term: &Term, d: DataId) -> Result<bool> {
        let cx = self.cx;
        let g = cx.g();
        for level in 0..cx.level() {
            if !is_equation(cx, level) {
                continue;
            }
            let Value::Eq(_, _, r) = force(&g, cx.types[level].clone())? else {
                continue;
            };
            let Value::Ctor(of, _, fields) = force(&g, (*r).clone())? else {
                continue;
            };
            if of != d {
                continue;
            }
            for field in fields.iter() {
                let Some(read) = read_back(&g, cx.level(), field, RESORT_READ)? else {
                    continue;
                };
                if crate::matching::same(&read, term) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether `term` is what a program does after an answer that there can't
    /// be, for the [`MAX_FROM_NOTHING`]th time on the way to this case: `rest o`,
    /// where an earlier split found `Call o rest` and `o` is a variable of a
    /// type with no values, an operation of a row with no abilities left.
    /// Splitting it finds such a call again, and the case is as it was but for
    /// the names, so a `cases` that hasn't closed it by then never does
    /// ([`Last::Closing`] closes it by `o`).
    fn runs_on_from_nothing(&self, term: &Term) -> Result<bool> {
        let cx = self.cx;
        let g = cx.g();
        let mut current = term.clone();
        for _ in 0..MAX_FROM_NOTHING {
            let (head, args) = current.spine();
            let &Term::Var(rest) = head.strip_loc() else {
                return Ok(false);
            };
            let mut from_nothing = false;
            for (part, under) in args.iter().flat_map(|a| a.subterms()) {
                if let &Term::Var(ix) = part
                    && ix >= under
                    && let Some(level) = (cx.level() - 1).checked_sub(ix - under)
                    && let Value::Data(d, _) = force(&g, cx.types[level].clone())?
                {
                    from_nothing |= g.data(d).ctors().is_empty();
                }
            }
            if !from_nothing {
                return Ok(false);
            }
            let rest = cx.level() - 1 - rest;
            let Some(called) = self.found_with_field(rest)? else {
                return Ok(false);
            };
            current = called;
        }
        Ok(true)
    }

    /// The value that a split of this case found to be a constructor with the
    /// variable at `field` as a field, read back.
    fn found_with_field(&self, field: usize) -> Result<Option<Term>> {
        let cx = self.cx;
        let g = cx.g();
        for level in (0..cx.level()).rev().filter(|&l| is_equation(cx, l)) {
            let Value::Eq(_, left, right) = force(&g, cx.types[level].clone())? else {
                continue;
            };
            let Value::Ctor(_, _, fields) = force(&g, (*right).clone())? else {
                continue;
            };
            for value in fields.iter() {
                if matches!(force(&g, value.clone())?, Value::Neutral(Head::Var(l, ..), spine) if l == field && spine.is_empty())
                {
                    return read_back(&g, cx.level(), &left, RESORT_READ);
                }
            }
        }
        Ok(None)
    }

    fn walk(&mut self, value: &Value) -> Result<Option<Atom>> {
        let g = self.cx.g();
        self.visits += 1;
        if self.visits > VISITS {
            return Ok(None);
        }
        g.machine.budget.step()?;
        let forced = force(&g, value.clone())?;
        match &forced {
            Value::Neutral(Head::Def(_), spine) => {
                if is_folded(&g, &forced) {
                    match unfold_folded(&g, &forced)? {
                        Some(unfolded) => return self.walk(&unfolded),
                        // A field of a stuck call (`(f x).i`) is stuck where
                        // the call is.
                        None if stitchwort_core::value::is_call_field(spine) => {}
                        None => return Ok(None),
                    }
                }
                if let Some(atom) = self.chain(&forced, None)? {
                    return Ok(Some(atom));
                }
                self.walk_stuck_spine(spine)
            }
            Value::Neutral(Head::Var(level, _, _), spine) => {
                // A field of a record variable (`start.aim`, a projection
                // with record eta) mentions the variable as a bare use does.
                if self.in_goal
                    && spine.iter().all(|e| matches!(e, Elim::Proj(..)))
                    && !self.mentioned.contains(level)
                {
                    self.mentioned.push(*level);
                }
                self.walk_spine(spine)
            }
            Value::Ctor(_, _, fields) => {
                for f in fields.iter() {
                    if let Some(atom) = self.walk(f)? {
                        return Ok(Some(atom));
                    }
                }
                Ok(None)
            }
            Value::Data(_, args) => {
                for a in args {
                    if let Some(atom) = self.walk(a)? {
                        return Ok(Some(atom));
                    }
                }
                Ok(None)
            }
            Value::Eq(ty, l, r) => {
                // A side that is itself stuck, of a splittable type, is the
                // outermost candidate: `f x = True` splits on `f x` if
                // nothing inside it is splittable.
                let d = match force(&g, (**ty).clone())? {
                    Value::Data(d, _) => Some(d),
                    _ => None,
                };
                for side in [l, r] {
                    let forced = force(&g, (**side).clone())?;
                    if let (Some(d), Value::Neutral(Head::Def(_), spine)) = (d, &forced)
                        && !is_folded(&g, &forced)
                    {
                        if let Some(atom) = self.chain(&forced, Some(((**side).clone(), d)))? {
                            return Ok(Some(atom));
                        }
                        if let Some(atom) = self.walk_stuck_spine(spine)? {
                            return Ok(Some(atom));
                        }
                        continue;
                    }
                    if let Some(atom) = self.walk(side)? {
                        return Ok(Some(atom));
                    }
                }
                Ok(None)
            }
            Value::NatAdd(_, x) => self.walk(x),
            _ => Ok(None),
        }
    }

    fn walk_stuck_spine(&mut self, spine: &stitchwort_core::value::Spine) -> Result<Option<Atom>> {
        self.under_stuck += 1;
        let found = self.walk_spine(spine);
        self.under_stuck -= 1;
        found
    }

    fn walk_spine(&mut self, spine: &stitchwort_core::value::Spine) -> Result<Option<Atom>> {
        for elim in spine.iter() {
            if let Elim::App(a, _) = elim
                && let Some(atom) = self.walk(a)?
            {
                return Ok(Some(atom));
            }
        }
        Ok(None)
    }

    /// The innermost splittable value on the chain of what the stuck call
    /// `stuck` waits for.
    fn chain(&mut self, stuck: &Value, first: Option<(Value, DataId)>) -> Result<Option<Atom>> {
        if self.survey.is_some() {
            self.survey_chain(stuck, first)?;
            return Ok(None);
        }
        let g = self.cx.g();
        let mut best: Option<Atom> = None;
        // The innermost value on this chain that perhaps only the last resort
        // splits, asked after the loop: what the chain passes on the way in
        // can each be as large as the goal, and asking reads it back.
        let mut innermost: Option<(Value, DataId, Option<Vec<BigUint>>, bool)> = None;
        let mut resplit: Option<Atom> = None;
        // In the last try ([`Last::Inside`]): the innermost call of computation
        // type on the chain, and the innermost value inside it that a
        // record's or the last resort's split takes apart.
        let mut deferred: Option<Atom> = None;
        let mut inside: Option<Atom> = None;
        let comp = g.env.registry().loaded_data(Builtin::Comp);
        let mut current = stuck.clone();
        let mut last_unsplittable = None;
        let mut first = first;
        // Whether the chain has passed a running program ([`runs_on`]), and
        // whether it has then passed the value that program tests.
        let mut program = false;
        let mut inside_read = false;
        loop {
            // A call of `Int`'s own arithmetic is as far in as the chain
            // goes (SW-937): it is neither an atom itself, unless a
            // definition outside that arithmetic tests it (the previous
            // step, already taken), nor is what it waits for, which would
            // be `Int`'s internals (`Int.subNatNatFrom n (Succ m) …`).
            // `arithmetic` and `algebra` take the arithmetic as it is.
            if int_arithmetic(&g, &current) {
                if last_unsplittable.is_none()
                    && let Some(int) = g.env.registry().loaded_data(Builtin::Int)
                {
                    last_unsplittable = Some((current.clone(), int));
                }
                break;
            }
            // `stuck` itself first, if it's a candidate; then what it waits
            // for, and so on inwards.
            let (raw, d, numbers, is_first) = match first.take() {
                Some((raw, d)) => (raw, d, None, true),
                None => match blocker(self.cx, &current, self.run.thrifty || deferred.is_some())? {
                    Some((raw, d, numbers)) => (raw, d, numbers, false),
                    None => break,
                },
            };
            // A comparison of numbers that something outside tests (`if
            // x + 1 == y then …`) is one atom, true or false, which `omega`
            // reads in each case; what its decision waits for, the operands,
            // is `Int`'s insides.
            if best.is_some() && number_equality(&g, &current) {
                break;
            }
            // A record in between is only the program's way to a value.
            let tested = if runs_on(self.cx, d) {
                program = true;
                false
            } else {
                program && !is_first && self.ctors(d) != Some(1)
            };
            // This search is made only where a program was found, so the goal
            // itself may be what a handler makes of one: a proposition that
            // waits for what the program does next.
            let outermost = self.in_goal && !is_first && self.ctors(d).is_some_and(|n| n >= 2);
            if self.whole_only
                && (tested || outermost)
                && let Some(atom) = self.as_whole(&raw, d, numbers.clone())?
            {
                return Ok(Some(atom));
            }
            match self.ctors(d) {
                Some(n) if !self.is_known(&raw)? && !self.may_have_meta(&raw)? => {
                    let atom = Atom {
                        value: raw.clone(),
                        d,
                        side: is_first,
                        numbers: None,
                        inside_read,
                    };
                    if n >= 2 {
                        best = Some(atom);
                    } else if deferred.is_some() && last_unsplittable.is_none() {
                        inside = Some(atom);
                    } else if best.as_ref().is_some_and(|b| b.side)
                        && last_unsplittable.is_none()
                        && self.under_stuck == 0
                    {
                        // The call's own result (`eqbId x x = True` on
                        // `eqbId x x`) waits on a record (`x`): taking the
                        // record apart first is one case, and reaches the
                        // real obstacle, where splitting the result would
                        // report a case (`eqbId x x = False`) that reads as
                        // if the statement were false.
                        best = Some(Atom {
                            side: false,
                            ..atom
                        });
                    } else if self.single.is_none()
                        && last_unsplittable.is_none()
                        && self.under_stuck == 0
                    {
                        // A record is split only for what waits on it
                        // directly (`p.row`), never under a number
                        // (`Nat.leq x.bits y.bits` waits on `x.bits`): taking
                        // `x` apart doesn't decide that.
                        self.single = Some(atom);
                    }
                }
                Some(n) => {
                    // Split already in this case, yet still stuck here: an
                    // occurrence the split's generalisation couldn't see,
                    // because it only appeared once a later split computed
                    // (`if f x then …` out of a call stuck on a number).
                    // Splitting it again puts the constructor there; the
                    // other cases contradict the first split's equation.
                    // Once: a value split twice is left, so a generalisation
                    // that can't see it never loops.
                    if n >= 2 && !is_first && resplit.is_none() && self.known_times(&raw)? == 1 {
                        resplit = Some(Atom {
                            value: raw.clone(),
                            d,
                            side: false,
                            numbers: None,
                            inside_read,
                        });
                    }
                }
                None => {
                    // The innermost candidate decides: one inside that
                    // can't be split (a part of an earlier split) leaves
                    // nothing, not the stuck call around it, whose split
                    // would forget what it is (`tail ++ []`).
                    if self.run.last == Last::Inside
                        && Some(d) == comp
                        && is_call(&force(&g, raw.clone())?)
                    {
                        deferred = self.last_resort_atom(&raw, d, None, false)?;
                        inside = None;
                    } else {
                        if deferred.is_some() {
                            // A list is followed down: a text pattern tests
                            // one character after another.
                            if let Some(atom) = self.last_resort_atom(&raw, d, numbers, true)? {
                                inside = Some(atom);
                            }
                        } else if !is_first && (numbers.is_some() || recursive(self.cx, d)) {
                            innermost = Some((raw.clone(), d, numbers, inside_read));
                        }
                        last_unsplittable = Some((raw.clone(), d));
                    }
                }
            }
            inside_read |= tested;
            if is_first {
                continue;
            }
            let next = force(&g, raw)?;
            current = if is_folded(&g, &next) {
                match unfold_folded(&g, &next)? {
                    Some(u) => u,
                    // A field of a stuck call (`(Bool.decEq a b).holds`)
                    // waits for what the call waits for.
                    None if matches!(&next, Value::Neutral(Head::Def(_), spine) if stitchwort_core::value::is_call_field(spine)) => {
                        next
                    }
                    None => break,
                }
            } else {
                next
            };
            if !matches!(current, Value::Neutral(Head::Def(_), _)) {
                break;
            }
        }
        if self.whole_only {
            return Ok(None);
        }
        if best.is_none()
            && self.in_goal
            && self.stuck.is_none()
            && let Some((raw, d)) = last_unsplittable
        {
            self.stuck = Some(Stuck {
                what: self.cx.show(&raw),
                ty: g.data(d).name().to_string(),
                again: recursive(self.cx, d),
            });
        }
        if self.last_resort.is_none() && (self.resort_only || best.is_none()) {
            let again = resplit.filter(|_| !self.resort_only);
            self.last_resort = match (again, deferred, innermost) {
                (Some(again), ..) => Some(again),
                (None, Some(call), _) => inside.or(Some(call)),
                (None, None, Some((raw, d, numbers, inside_read))) => self
                    .last_resort_atom(&raw, d, numbers, false)?
                    .map(|atom| Atom {
                        inside_read,
                        ..atom
                    }),
                (None, None, None) => None,
            };
        }
        if self.resort_only {
            return Ok(None);
        }
        Ok(best)
    }

    /// `raw`, of type `d`, as the last resort's split (SW-3752), if it is
    /// one: a number that a definition compares with `numbers`, split into
    /// each of them and the rest; or a value of a recursive type other than
    /// `Nat`, split into its constructors, once (not a field of an earlier
    /// split of its type, so never induction; with `again`, such a field
    /// too).
    fn last_resort_atom(
        &self,
        raw: &Value,
        d: DataId,
        numbers: Option<Vec<BigUint>>,
        again: bool,
    ) -> Result<Option<Atom>> {
        let cx = self.cx;
        let g = cx.g();
        if self.may_have_meta(raw)? {
            return Ok(None);
        }
        if let Some(numbers) = numbers {
            // `k + x` isn't split: what it is apart from says nothing of
            // `x` here.
            if !matches!(force(&g, raw.clone())?, Value::Neutral(..)) {
                return Ok(None);
            }
            return Ok(Some(Atom {
                value: raw.clone(),
                d,
                side: false,
                numbers: Some(numbers),
                inside_read: false,
            }));
        }
        if !recursive(cx, d) || self.is_known(raw)? {
            return Ok(None);
        }
        let Some(term) = read_back(&g, cx.level(), raw, RESORT_READ)? else {
            return Ok(None);
        };
        if !again && (self.split_field(&term, d)? || self.runs_on_from_nothing(&term)?) {
            return Ok(None);
        }
        Ok(Some(Atom {
            value: raw.clone(),
            d,
            side: false,
            numbers: None,
            inside_read: false,
        }))
    }

    /// What a fact waits for (docs/proposals/cases-closing.md §4.1, step
    /// 2.3): a hypothesis, or a part of one, whose own type is a proposition
    /// stuck on a value (`Connects shape d`, a `match` on `shape`), or an
    /// equation with no constructor side, stuck on one side or both
    /// (`d.opposite = d`). The atom is the innermost splittable value on its
    /// chain, as for the goal; but an equation one of whose sides is a
    /// variable of a splittable type splits that variable, which makes the
    /// side a constructor: the chain of `d.opposite` runs through `d`'s
    /// index arithmetic, whose innermost test is a comparison of numbers. A
    /// hypothesis `stuck = C` is [`stuck_sides`]', followed already.
    fn waited_for(&mut self) -> Result<Option<Atom>> {
        let cx = self.cx;
        let g = cx.g();
        let levels: Vec<usize> = visible(cx)
            .into_iter()
            .filter(|&level| !is_equation(cx, level))
            .collect();
        let mut types: Vec<Value> = levels.iter().map(|&l| cx.types[l].clone()).collect();
        types.extend(
            crate::auto::hypothesis_parts_unread(cx, &levels)?
                .into_iter()
                .map(|(_, ty)| ty),
        );
        if let Some(about) = &self.about {
            types = about.nearest_first(cx, types, |ty| ty)?;
        }
        self.in_goal = false;
        for ty in types {
            let fact = force(&g, ty.clone())?;
            let waits = match &fact {
                Value::Eq(a, l, r) => {
                    let (l, r) = (force(&g, (**l).clone())?, force(&g, (**r).clone())?);
                    let waits = !is_ctor_form(&l)
                        && !is_ctor_form(&r)
                        && (matches!(l, Value::Neutral(Head::Def(_), _))
                            || matches!(r, Value::Neutral(Head::Def(_), _)));
                    if waits
                        && let Value::Data(d, _) = force(&g, (**a).clone())?
                        && self.ctors(d).is_some_and(|n| n >= 2)
                    {
                        for side in [&l, &r] {
                            if matches!(side, Value::Neutral(Head::Var(..), spine) if spine.is_empty())
                                && !self.is_known(side)?
                            {
                                return Ok(Some(Atom {
                                    value: side.clone(),
                                    d,
                                    side: false,
                                    numbers: None,
                                    inside_read: false,
                                }));
                            }
                        }
                    }
                    waits
                }
                Value::Neutral(Head::Def(_), _) => is_proposition(cx, &fact)?,
                _ => false,
            };
            if waits && let Some(atom) = self.walk(&fact)? {
                return Ok(Some(atom));
            }
        }
        Ok(None)
    }

    /// What the value waits for that a fact, or a part of one, says is in a
    /// long range.
    fn in_range(&mut self) -> Result<Option<Atom>> {
        let cx = self.cx;
        let levels: Vec<usize> = (visible(cx).into_iter())
            .filter(|&level| !is_equation(cx, level))
            .collect();
        let mut types: Vec<Value> = levels.iter().map(|&l| cx.types[l].clone()).collect();
        types.extend(
            crate::auto::hypothesis_parts_unread(cx, &levels)?
                .into_iter()
                .map(|(_, ty)| ty),
        );
        for ty in types {
            if !crate::omega::is_long_disjunction(cx, &ty)? {
                continue;
            }
            if let Value::Data(_, sides) = force(&cx.g(), ty)?
                && let Value::Eq(..) = force(&cx.g(), sides[0].clone())?
                && let Some(atom) = self.walk(&sides[0])?
            {
                return Ok(Some(atom));
            }
        }
        Ok(None)
    }

    /// The fallback's split, after [`Finder::find`] found nothing
    /// (docs/proposals/decide.md §6.1.3): of the variables the goal
    /// mentions, as computed, whose type is splittable and that aren't
    /// known in this case, the one whose split makes the fewest cases (its
    /// constructor count: a record's 1, `Bool`'s 2), ties to the latest
    /// bound.
    fn fallback(&self) -> Result<Option<Atom>> {
        let cx = self.cx;
        let mut best: Option<(usize, usize, DataId)> = None;
        for &level in &self.mentioned {
            if is_equation(cx, level) {
                continue;
            }
            let Value::Data(d, _) = force(&cx.g(), cx.types[level].clone())? else {
                continue;
            };
            let Some(count) = self.ctors(d) else {
                continue;
            };
            if self.is_known(&cx.env[level])? {
                continue;
            }
            let better = match best {
                None => true,
                Some((c, l, _)) => count < c || (count == c && level > l),
            };
            if better {
                best = Some((count, level, d));
            }
        }
        Ok(best.map(|(_, level, d)| Atom {
            value: cx.env[level].clone(),
            d,
            side: false,
            numbers: None,
            inside_read: false,
        }))
    }

    /// An atom inside what an earlier split's equation is stuck on, latest
    /// split first: the search takes a call it can't see into (a native
    /// comparison of numbers, `Nat.leq 5 (level tok)`) as a whole, so once
    /// that call is split its arguments may still wait for a value
    /// (`level tok` for `tok`). The equations are left out of every other
    /// search, as what they equate is known in the case.
    fn under_split(&mut self) -> Result<Option<Atom>> {
        let cx = self.cx;
        let g = cx.g();
        for level in (0..cx.level()).rev() {
            if !is_equation(cx, level) || stale(cx, level) {
                continue;
            }
            let Value::Eq(_, l, r) = force(&g, cx.types[level].clone())? else {
                continue;
            };
            for side in [l, r] {
                let side = force(&g, (*side).clone())?;
                if is_stuck(&side)
                    && let Some(atom) = self.walk(&side)?
                {
                    return Ok(Some(atom));
                }
            }
        }
        Ok(None)
    }

    /// How many splits in this case split `value`, as far as can be read
    /// back.
    fn known_times(&self, value: &Value) -> Result<usize> {
        let g = self.cx.g();
        Ok(match read_back(&g, self.cx.level(), value, KNOWN_READ)? {
            Some(t) => self
                .known
                .iter()
                .filter(|k| crate::matching::same(k, &t))
                .count(),
            None => 0,
        })
    }

    fn is_known(&self, value: &Value) -> Result<bool> {
        if self.known.is_empty() && self.known_big.is_empty() {
            return Ok(false);
        }
        let g = self.cx.g();
        match read_back(&g, self.cx.level(), value, KNOWN_READ)? {
            Some(t) => Ok(self.known.iter().any(|k| crate::matching::same(k, &t))),
            None => {
                for k in &self.known_big {
                    if conv(&g, self.cx.level(), k, value)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }

    /// Whether `value` holds an unknown, or may ([`has_meta`]). One too large
    /// to read back is told by its calls as written in [`large_try`], which is
    /// for such values.
    fn may_have_meta(&self, value: &Value) -> Result<bool> {
        match self.run.manner.large {
            true => Ok(!self.cx.written_without_unknowns(value)?),
            false => has_meta(self.cx, value),
        }
    }

    /// The number of constructors of `d` if it's splittable.
    fn ctors(&self, d: DataId) -> Option<usize> {
        if let Some(known) = self.run.splittable.borrow().get(&d) {
            return *known;
        }
        let answer = splittable(self.cx, d);
        self.run.splittable.borrow_mut().insert(d, answer);
        answer
    }
}

pub(crate) fn has_meta(cx: &Ctx, value: &Value) -> Result<bool> {
    // Too large to read back: not split, as if it had one.
    let Some(t) = read_back(&cx.g(), cx.level(), value, "find: read back, any unknown?")? else {
        return Ok(true);
    };
    Ok(t.subterms().any(|(t, _)| matches!(t, Term::Meta(_))))
}

fn is_ctor_form(value: &Value) -> bool {
    matches!(value, Value::Ctor(..) | Value::Nat(_))
}

fn is_stuck(value: &Value) -> bool {
    matches!(value, Value::Neutral(..) | Value::NatAdd(..))
}

/// Whether `value` (forced) is a call of `Int`'s own arithmetic: the
/// definitions `arithmetic` reads (`-`, `+`, `-` between two, `*`, `/`, `%`,
/// `<=`, `<`, and the subtraction of naturals they compute through). Their
/// case trees test `OfNat`/`NegSucc`, which `cases` doesn't split for them
/// (SW-937), as it doesn't split `Float`'s bits for `Float.isNaN`.
fn int_arithmetic(g: &Ev, value: &Value) -> bool {
    let Value::Neutral(Head::Def(id), _) = value else {
        return false;
    };
    const ARITHMETIC: [Builtin; 8] = [
        Builtin::IntNeg,
        Builtin::IntAdd,
        Builtin::IntSub,
        Builtin::IntMul,
        Builtin::IntDiv,
        Builtin::IntMod,
        Builtin::IntLeq,
        Builtin::IntLess,
    ];
    ARITHMETIC
        .iter()
        .any(|b| g.env.registry().loaded_def(*b) == Some(*id))
        || matches!(
            &**g.def(*id).path(),
            "Std.Int.subNatNat" | "Std.Int.subNatNatFrom"
        )
}

/// The most nodes of a value's normal form that the search for an atom
/// reads back to compare. A scrutinee can unfold to a term that doubles with
/// every split, because the value shares its parts and a read-back copies
/// them: a mutated proof of `operatorStepComplete` reached 3.9 million nodes
/// in 15 cases, read back several times per case, and held 7 GB (SW-2576).
/// Folding the calls doesn't help; the term is large either way.
const READ_BACK_NODES: u64 = 100_000;

/// The `cases` trace's phases for the search's read-backs: to tell whether
/// two chains of stuck calls meet ([`Finder::shared`]), whether a value was
/// split already, and what the last resort would split.
const SURVEY_READ: &str = "find: read back, survey";
const KNOWN_READ: &str = "find: read back, split already?";
const RESORT_READ: &str = "find: read back, last resort";

/// `value` as a term for comparing with others, or `None` if its normal
/// form has more than [`READ_BACK_NODES`] nodes.
///
/// `why` is the phase the `cases` trace counts it as.
fn read_back(g: &Ev, level: usize, value: &Value, why: &'static str) -> Result<Option<Term>> {
    case_phase(g, why, || {
        Ok(quote_at_most(g, level, value, READ_BACK_NODES)?)
    })
}

/// Whether `value` (forced) is the test of a call of `Int.decEq`
/// (`(Int.decEq x y).holds`): what an `Int` `==` is.
fn number_equality(g: &Ev, value: &Value) -> bool {
    let Value::Neutral(Head::Def(id), _) = value else {
        return false;
    };
    g.env.registry().loaded_def(Builtin::DecEqInt) == Some(*id)
}

/// The hypotheses that `cases` follows (D1318), latest first: each equation
/// between a constructor and a stuck term, with the stuck term. With
/// `parts`, those that are a part of a hypothesis too (`Some(false)`: only
/// the parts found without a reading)
/// (a side of a conjunction, what a test fact reads as:
/// `auto::hypothesis_parts`), after them.
fn stuck_sides(cx: &Ctx, parts: Option<bool>) -> Result<Vec<(Value, Value)>> {
    let g = cx.g();
    let mut sides = Vec::new();
    let levels: Vec<usize> = visible(cx)
        .into_iter()
        .filter(|&level| !is_equation(cx, level))
        .collect();
    let mut types: Vec<Value> = levels.iter().map(|&l| cx.types[l].clone()).collect();
    match parts {
        Some(true) => types.extend(
            crate::auto::hypothesis_parts(cx, &levels)?
                .into_iter()
                .map(|(_, ty)| ty),
        ),
        Some(false) => types.extend(
            crate::auto::hypothesis_parts_unread(cx, &levels)?
                .into_iter()
                .map(|(_, ty)| ty),
        ),
        None => {}
    }
    for ty in types {
        let equation = force(&g, ty)?;
        let Value::Eq(_, l, r) = &equation else {
            continue;
        };
        let (l, r) = (force(&g, (**l).clone())?, force(&g, (**r).clone())?);
        if is_ctor_form(&r) && is_stuck(&l) {
            sides.push((equation, l));
        } else if is_ctor_form(&l) && is_stuck(&r) {
            sides.push((equation, r));
        }
    }
    Ok(sides)
}

/// Whether `value` (forced) is a call of a definition, stuck.
fn is_call(value: &Value) -> bool {
    matches!(value, Value::Neutral(Head::Def(_), _) | Value::Call(..))
}

/// The constructor count of `d` if a value of it can be split: data that
/// isn't a proposition, an indexed family or recursive.
fn splittable(cx: &Ctx, d: DataId) -> Option<usize> {
    let data = cx.g().data(d);
    if data.sort() == Sort::Prop || !data.indices().is_empty() || data.ctors().is_empty() {
        return None;
    }
    (!is_recursive(data)).then_some(data.ctors().len())
}

/// Whether `d` is splittable but for being recursive, and isn't `Nat`
/// (which `arithmetic` reasons about instead): what [`Finder::shared`] may split
/// once, where several stuck calls wait for the same value of it.
fn recursive(cx: &Ctx, d: DataId) -> bool {
    let g = cx.g();
    let data = g.data(d);
    data.sort() != Sort::Prop
        && data.indices().is_empty()
        && data.ctors().len() >= 2
        && g.env.builtins().nat != Some(d)
        && is_recursive(data)
}

/// Whether a value of `d` is a program that runs on from an answer: one of
/// its constructors holds what comes next, as a function that gives a `d`
/// again. So is a computation of any abilities, whose `Call` holds the rest
/// of the program, and so are the pieces a handler takes one apart into.
fn runs_on(cx: &Ctx, d: DataId) -> bool {
    let g = cx.g();
    let data = g.data(d);
    data.ctors().iter().any(|c| {
        c.fields.iter().any(|(_, ty)| {
            let mut ty = ty.strip_loc();
            let mut function = false;
            while let Term::Pi(_, _, _, result, _) = ty {
                function = true;
                ty = result.strip_loc();
            }
            function && matches!(ty, Term::Data(x, _) if data.group().contains(x))
        })
    })
}

/// What a case with nothing to split was stuck on, as shown.
struct Stuck {
    what: String,
    ty: String,
    /// Its type is recursive, so it is a part of an earlier split of its
    /// type: the last resort splits such a value only once.
    again: bool,
}

/// What a stuck call waits for ([`blocker`]): the value, its type, and the
/// numbers a `NumCase` compares it with.
type Blocker = (Value, DataId, Option<Vec<BigUint>>);

pub(crate) fn is_recursive(data: &stitchwort_core::globals::Data) -> bool {
    data.ctors().iter().any(|c| {
        c.fields.iter().any(|(_, ty)| {
            ty.subterms()
                .any(|(t, _)| matches!(t, Term::Data(x, _) if data.group().contains(x)))
        })
    })
}

/// What the stuck call `value` (forced and unfolded) waits for, for a message
/// ([`blocker`]).
pub(crate) fn waits_for(cx: &Ctx, value: &Value) -> Result<Option<Value>> {
    Ok(blocker(cx, value, true)?.map(|(on, ..)| on))
}

/// What the stuck call `value` (forced) waits for: the value its case tree
/// tests where it can't take a step, as the call's arguments hold it (a
/// folded call is kept as the call, for display), with its type, and for a
/// number compared with numbers (a `NumCase`), those numbers. With
/// `numbers_known`, for the second try, a `NumCase` on a known number goes
/// on into its arm (so does the last try, inside a computation's call); the
/// first try stops there, as it always has, so its proofs keep their terms.
fn blocker(cx: &Ctx, value: &Value, numbers_known: bool) -> Result<Option<Blocker>> {
    let g = cx.g();
    let Value::Neutral(Head::Def(id), spine) = value else {
        return Ok(None);
    };
    let def = g.def(*id);
    let Some(body) = body_seen(&g, *id) else {
        return Ok(None);
    };
    if def.arity() == 0 || spine.len() < def.arity() {
        return Ok(None);
    }
    let mut env = Vec::with_capacity(def.arity());
    for elim in spine.iter().take(def.arity()) {
        match elim {
            Elim::App(v, _) => env.push(v.clone()),
            Elim::J { .. } | Elim::Proj(..) => return Ok(None),
        }
    }
    let mut tree = Term::peel_lams_rc(body, def.arity());
    loop {
        g.machine.budget.step()?;
        let node = Term::strip_loc_rc(&tree);
        match &*node {
            Term::Case(ix, d, branches) => {
                let raw = env[env.len() - 1 - ix].clone();
                let mut scrutinee = force(&g, raw.clone())?;
                if is_folded(&g, &scrutinee)
                    && let Some(u) = unfold_folded(&g, &scrutinee)?
                {
                    scrutinee = u;
                }
                match scrutinee {
                    Value::Ctor(_, c, fields) => {
                        let Some(next) = branches[c].body.clone() else {
                            return Ok(None);
                        };
                        env.extend(fields.iter().cloned());
                        tree = next;
                    }
                    Value::Neutral(..) => return Ok(Some((raw, *d, None))),
                    _ => return Ok(None),
                }
            }
            Term::NumCase(ix, arms, default) => {
                let raw = env[env.len() - 1 - ix].clone();
                let nat = g.env.builtins().nat;
                match (force(&g, raw.clone())?, nat) {
                    // A known number takes its arm, or the default, as
                    // running would (`['-', ..tail]` goes on to `tail`).
                    (Value::Nat(k), _) if numbers_known => {
                        tree = match arms.iter().find(|arm| *arm.value == *k) {
                            Some(arm) => arm.body.clone(),
                            None => default.clone(),
                        };
                    }
                    (Value::Neutral(..), Some(nat)) => {
                        let numbers = arms.iter().map(|arm| (*arm.value).clone()).collect();
                        return Ok(Some((raw, nat, Some(numbers))));
                    }
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        }
    }
}

/// For `cases then t`, the condition of the first `if` the goal shows (read
/// back folded, calls as calls, in pre-order), when it is stuck and not
/// known in this case (SW-3530, D2542). `t` is written against the goal
/// as it is shown, so the split it is given is the one it can see: on
/// `(if fits then wide else narrow).words = …` that is `fits`, and each
/// case's goal keeps the branch's calls (`wide.words`), which `t` can
/// rewrite. What [`Finder::find`] would split instead is what the
/// condition's call is stuck on inside its definition, innermost first,
/// and each of those cases' goals is computed past the calls `t` names.
/// Only an `if` outside every binder of the goal is taken.
#[inline(never)]
fn visible_condition(cx: &Ctx, run: &Run, goal: &Value) -> Result<Option<Atom>> {
    let ite = builtin_def(cx, Builtin::IfThenElse)?;
    let bool_data = builtin_data(cx, Builtin::Bool)?;
    // A goal too large to read back has no condition to show: the usual
    // search goes on, and the budget check before a split reports it.
    let written = match cx.quote_folded(goal) {
        Ok(written) => written,
        Err(e) if crate::undo::recoverable(cx, &e) => {
            crate::undo::recovered(cx);
            return Ok(None);
        }
        Err(e) => return Err(e),
    };
    let finder = Finder::new(cx, run);
    for (term, under) in written.subterms() {
        if under > 0 {
            continue;
        }
        let (head, args) = term.spine();
        if !matches!(head, Term::Def(id) if *id == ite) || args.len() != 4 {
            continue;
        }
        let condition = cx.eval(args[1])?;
        if !matches!(force(&cx.g(), condition.clone())?, Value::Neutral(..))
            || finder.is_known(&condition)?
            || has_meta(cx, &condition)?
        {
            continue;
        }
        return Ok(Some(Atom {
            value: condition,
            d: bool_data,
            side: false,
            numbers: None,
            inside_read: false,
        }));
    }
    Ok(None)
}

/// Splits the case on `atom`: the generated `match` with one alternative
/// per constructor, each going on with this `cases`. `fallback`: the goal
/// isn't stuck on it (§6.1.3), which the diagnostics say.
///
/// The cases stand on this frame, so all it holds is the split made ready
/// (SW-8517).
fn split_on(
    cx: &mut Ctx,
    run: &Rc<Run>,
    atom: Box<Atom>,
    goal: &Value,
    fallback: bool,
) -> Result<Term> {
    let rests = run.rests.get();
    let (split, brief, large) = split_match(cx, run, atom, goal, fallback)?;
    let result = match (brief, large) {
        (true, _) => split_briefly(cx, run, split, large, goal),
        (false, true) => split_large(cx, run, split, goal),
        (false, false) => crate::matching::generalised_split(cx, split, uncopied, run.span, goal),
    };
    run.rests.set(rests);
    result
}

/// Whether `atom` is what is left of an unknown program: `rest answer`, where
/// a split of a program gave `rest`, or a call of one that the statement is
/// about.
fn unknown_rest(cx: &Ctx, atom: &Atom) -> bool {
    cx.g().env.registry().loaded_data(Builtin::Comp) == Some(atom.d)
        && matches!(&atom.value, Value::Neutral(Head::Var(..), spine) if !spine.is_empty())
}

/// [`split_on`]'s split where it [passes a seal](splits_past_a_seal): in few
/// steps.
#[inline(never)]
fn split_briefly(
    cx: &mut Ctx,
    run: &Run,
    split: Box<ToSplit>,
    large: bool,
    goal: &Value,
) -> Result<Term> {
    let g = cx.g();
    let mut steps = BRIEFLY;
    let split = g.machine.budget.limited(&mut steps, || match large {
        true => split_large(cx, run, split, goal),
        false => crate::matching::generalised_split(cx, split, uncopied, run.span, goal),
    })?;
    split.ok_or_else(|| {
        run.over.set(true);
        run.over_steps.set(true);
        run.wants.brief.set(true);
        Diagnostic::cases_budget("over budget")
    })
}

/// The split of a case too large to write out in full, in what its goal and
/// hypotheses compute to but for the calls that can't hold what is split
/// ([`crate::matching::generalised_large_split`]). Where that is too large
/// too, the try ends as it does at such a case otherwise.
#[inline(never)]
fn split_large(cx: &mut Ctx, run: &Run, split: Box<ToSplit>, goal: &Value) -> Result<Term> {
    let most = SPLIT_READ_BACK_NODES;
    crate::matching::generalised_large_split(cx, split, stale, run.span, goal, most)?
        .ok_or_else(|| too_large_here(cx, run))
}

/// Whether splitting `atom` takes a program apart as data, for the first time
/// in a try that does so only [briefly](Seals::Briefly), where the goal waits
/// for a sealed call that its home says what is.
#[inline(never)]
fn splits_past_a_seal(cx: &Ctx, run: &Run, atom: &Atom, goal: &Value) -> bool {
    let g = cx.g();
    if run.manner.seals != Seals::Briefly
        || g.env.registry().loaded_data(Builtin::Comp) != Some(atom.d)
        || run.took_program_apart.replace(true)
    {
        return false;
    }
    let sealed = sealed_at(cx, goal);
    run.wants.add_sealed(&sealed);
    (sealed.iter()).any(|&id| matches!(crate::seals::law_of(cx.e, id), Said::By(_)))
}

/// The `match` [`split_on`] checks, whether it is to be checked in few steps
/// ([`splits_past_a_seal`]), and whether [`split_large`] makes it. Out of line, so that the frame the cases
/// stand on doesn't hold what building it takes (SW-6782).
#[inline(never)]
fn split_match(
    cx: &mut Ctx,
    run: &Rc<Run>,
    atom: Box<Atom>,
    goal: &Value,
    fallback: bool,
) -> Result<(Box<ToSplit>, bool, bool)> {
    if atom.inside_read {
        run.wants.whole.set(true);
    }
    let rest = unknown_rest(cx, &atom);
    if rest && run.rests.get() == 1 {
        crate::rest_count::again(cx);
        if run.early == Early::Stops && run.wants.inside.get() {
            run.over.set(true);
            run.over_steps.set(true);
            run.wants.early.set(true);
            return Err(Diagnostic::cases_budget("stopped for a look inside"));
        }
    }
    run.turn_to(cx, Doing::Splitting);
    let brief = splits_past_a_seal(cx, run, &atom, goal);
    let split = case_phase(&cx.g(), "the split's match", || {
        match_on(cx, run, &atom, goal, fallback)
    })?;
    let large = run.manner.large && too_large_to_split(cx, run, goal, LARGE_NODES)?;
    run.rests.set(run.rests.get() + usize::from(rest));
    Ok((split, brief, large))
}

/// [`split_match`]'s `match`: its scrutinee, the scrutinee's type, the name
/// of its equation, and its alternatives.
fn match_on(
    cx: &mut Ctx,
    run: &Run,
    atom: &Atom,
    goal: &Value,
    fallback: bool,
) -> Result<Box<ToSplit>> {
    // An abstract type is taken apart only in its home, by `cases` too.
    cx.e.check_abstract(atom.d, cx.span, crate::abstract_types::Use::Match)?;
    let g = cx.g();
    let data = g.data(atom.d);
    let shown = cx.show(&atom.value);
    crate::trace::case_splits(&shown, atom.inside_read);
    let first = !run.atoms.borrow().iter().any(|(a, _)| *a == shown);
    if first {
        run.atoms.borrow_mut().push((shown.clone(), fallback));
        let ty = match &atom.value {
            Value::Neutral(Head::Var(..), spine) if spine.is_empty() => {
                Some(atom_type(cx, &cx.quote_folded(&atom.value)?, atom.d)?)
            }
            _ => {
                run.split_named.set(true);
                None
            }
        };
        run.atom_types.borrow_mut().push(ty);
        if g.env.registry().loaded_data(Builtin::Int) == Some(atom.d) {
            run.split_int.set(true);
        }
        // A call of a definition the user wrote: a `match` the compiler
        // lifted out of one (`f.%match1`) has no call to write.
        let called = match &atom.value {
            Value::Neutral(Head::Def(id), _) | Value::Call(id, ..) => Some(*id),
            _ => None,
        };
        let computation = g.env.registry().loaded_data(Builtin::Comp) == Some(atom.d);
        // Splits the proof names leave nothing to choose differently.
        if computation && called.is_some() && run.targets.is_empty() {
            run.wants.inside.set(true);
        }
        if computation
            && called.is_some_and(|id| !cx.e.kernel.def(id).name().contains('%'))
            && run.split_call.borrow().is_none()
        {
            *run.split_call.borrow_mut() = Some(shown.clone());
        }
    }
    let count = match &atom.numbers {
        Some(numbers) => numbers.len() + 1,
        None => data.ctors().len(),
    };
    run.cases.set(run.cases.get() + count - 1);
    let too_many = run.cases.get() > run.limit();
    let too_large = || too_large_to_split(cx, run, goal, SPLIT_READ_BACK_NODES);
    if too_many || !run.manner.large && case_phase(&g, "too large to split", too_large)? {
        run.over.set(true);
        run.over_size.set(!too_many);
        if !too_many {
            run.wants.large.set(true);
        }
        if too_many {
            *run.over_finite.borrow_mut() = finite_atoms(cx, run)?;
        }
        if fallback && too_many {
            let ty = atom_type(cx, &cx.quote_folded(&atom.value)?, atom.d)?;
            *run.over_fallback.borrow_mut() = Some(format!("{shown} : {}", cx.show(&ty)));
        }
        *run.open_at.borrow_mut() = Some(path(cx, run.span, &[], true));
        return Err(Diagnostic::cases_budget("over budget"));
    }
    // A decision's test, `d.holds`, is split as what it computes to: that
    // is what an `if` on `d`, unfolded, is stuck on.
    let term = cx.quote_folded(&atom.value)?;
    let holds = g.env.registry().def(Builtin::Holds);
    let term = match term.spine().0 {
        Term::Def(id) if Some(*id) == holds => cx.quote_unfolded(&atom.value)?,
        Term::Proj(d, 0, _) if g.env.registry().data(Builtin::Decidable) == Some(*d) => {
            cx.quote_unfolded(&atom.value)?
        }
        _ => term,
    };
    let ty = atom_type(cx, &term, atom.d)?;
    let depth = (0..cx.level()).filter(|&l| is_equation(cx, l)).count();
    let name = ast::Name {
        text: if fallback {
            format!("{EQUATION}{}{FALLBACK}", depth + 1)
        } else {
            format!("{EQUATION}{}", depth + 1)
        },
        span: run.span,
    };
    let alt = |pattern: Pattern| Alt {
        guard: None,
        patterns: vec![pattern],
        body: Some(Expr::Cases {
            targets: run.targets.clone(),
            body: run.body.clone(),
            span: run.span,
        }),
        span: run.span,
    };
    let alts: Vec<Alt> = match &atom.numbers {
        // Each number, and then the rest, which the `match` knows to be none
        // of them, so the comparison takes its default there.
        Some(numbers) => numbers
            .iter()
            .map(|k| alt(Pattern::Num(k.clone(), run.span)))
            .chain([alt(Pattern::Wildcard(run.span))])
            .collect(),
        None => data
            .ctors()
            .iter()
            .enumerate()
            .map(|(c, ctor)| {
                let explicit = (0..ctor.fields.len())
                    .filter(|&i| !ctor.implicit.get(i).copied().unwrap_or(false))
                    .count();
                let fields = (0..explicit).map(|_| Pattern::Wildcard(run.span)).collect();
                alt(crate::internal_ctor_pattern(atom.d, c, fields, run.span))
            })
            .collect(),
    };
    Ok(Box::new(ToSplit {
        term,
        ty,
        name: Some(name),
        alts,
    }))
}

/// The facts inside the hypotheses that this case's closers and splits read
/// as hypotheses of their own (docs/proposals/cases-closing.md §4.1, step
/// 1): of the parts `auto::hypothesis_parts` finds (the sides of an `∧`, the
/// fields of a record of proofs and what a test fact reads as, `(a || b) =
/// True` as `a = True ∨ b = True`, taken apart in turn), an equation of
/// different constructors, `e = True` beside `e = False`, an equation `x =
/// C` of a variable and a constructor form, which [`substitute`] then uses,
/// and, in the first try, an `∨` neither of whose sides is known, which
/// [`or_hypothesis`] then splits. Each is bound by a `let` to its proof, and
/// the case is taken again under them. A part of the type of a variable
/// already in scope isn't bound again: that is what keeps a case from
/// opening the same part twice, whatever became of its name.
#[inline(never)]
fn open_parts(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Option<Term>> {
    let levels = visible(cx);
    let parts = crate::auto::hypothesis_parts(cx, &levels)?;
    if parts.is_empty() {
        return Ok(None);
    }
    let g = cx.g();
    let present = |cx: &Ctx, ty: &Value| -> Result<bool> {
        for l in 0..cx.level() {
            if conv(&g, cx.level(), &cx.types[l], ty)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    let known = |cx: &Ctx, side: &Value| {
        trivial(cx, side)
            || levels
                .iter()
                .any(|&k| guess::conv(&g, cx.level(), &cx.types[k], side))
    };
    let bool_data = builtin_data(cx, Builtin::Bool)?;
    let tru = builtin_ctor(cx, Builtin::True)?.1;
    // A Bool fact `e = C` as `(e, C is True)`.
    let bool_fact = |ty: &Value| -> Result<Option<(Value, bool)>> {
        let Value::Eq(a, l, r) = force(&g, ty.clone())? else {
            return Ok(None);
        };
        if !matches!(force(&g, (*a).clone())?, Value::Data(d, _) if d == bool_data) {
            return Ok(None);
        }
        let (l, r) = (force(&g, (*l).clone())?, force(&g, (*r).clone())?);
        let ctor = |v: &Value| match v {
            Value::Ctor(d, c, _) if *d == bool_data => Some(*c == tru),
            _ => None,
        };
        Ok(match (ctor(&l), ctor(&r)) {
            (None, Some(t)) => Some((l, t)),
            (Some(t), None) => Some((r, t)),
            _ => None,
        })
    };
    let mut bool_known: Vec<(Value, bool)> = Vec::new();
    for &l in &levels {
        bool_known.extend(bool_fact(&cx.types[l])?);
    }
    for (_, ty) in &parts {
        bool_known.extend(bool_fact(ty)?);
    }
    // Each part to bind, with whether [`substitute`] may use it.
    let mut chosen: Vec<(Term, Value, bool)> = Vec::new();
    for (proof, ty) in parts {
        let mut replaces = false;
        let useful = match force(&g, ty.clone())? {
            Value::Data(d, args) if g.env.registry().is_data(Builtin::Or, d) && args.len() == 2 => {
                run.or_first
                    && is_proposition(cx, goal)?
                    && !args.iter().any(|side| known(cx, side))
            }
            Value::Eq(_, l, r) => {
                let (l, r) = (force(&g, (*l).clone())?, force(&g, (*r).clone())?);
                let clash = match (ctor_side(&g, true, &l)?, ctor_side(&g, true, &r)?) {
                    (Some((d1, c1, _)), Some((d2, c2, _))) => d1 == d2 && c1 != c2,
                    _ => false,
                };
                let bool_clash = match bool_fact(&ty)? {
                    Some((e, t)) => {
                        let mut found = false;
                        for (other, u) in &bool_known {
                            if *u != t && conv(&g, cx.level(), &e, other)? {
                                found = true;
                                break;
                            }
                        }
                        found
                    }
                    None => false,
                };
                let variable = |v: &Value| {
                    matches!(v, Value::Neutral(Head::Var(x, _, _), spine)
                        if spine.is_empty()
                            && crate::matching::is_var(&cx.env[*x], *x)
                            && cx.lets[*x].is_none())
                };
                replaces = !clash
                    && !bool_clash
                    && (variable(&l) && is_ctor_form(&r) || variable(&r) && is_ctor_form(&l));
                clash || bool_clash || replaces
            }
            _ => false,
        };
        if useful
            && !present(cx, &ty)?
            && !chosen
                .iter()
                .any(|(_, c, _)| guess::conv(&g, cx.level(), c, &ty))
        {
            chosen.push((proof, ty, replaces));
        }
    }
    if chosen.is_empty() {
        return Ok(None);
    }
    let mark = cx.mark();
    let mut lets = Vec::new();
    let sources: Vec<Option<String>> = chosen
        .iter()
        .map(|(proof, _, _)| part_source(cx, run, proof))
        .collect();
    for ((proof, ty, replaces), source) in chosen.into_iter().zip(sources) {
        run.facts.set(run.facts.get() + 1);
        let text = format!("{FACT}{}", run.facts.get());
        let name = Name::from(text.as_str());
        if let Some(path) = source {
            run.origins
                .borrow_mut()
                .push((name.clone(), path.clone(), path));
        }
        if replaces {
            run.injected.borrow_mut().push(name.clone());
        }
        // Bound one after another, so each proof is shifted under the
        // facts bound before it.
        let proof = proof.shift(&g, lets.len(), 0)?;
        let ty_term = cx.quote_folded(&ty)?;
        cx.define(
            Some(&text),
            name.clone(),
            ty,
            ty_term.clone(),
            proof.clone(),
        )?;
        lets.push((name, ty_term, proof));
    }
    let result = node(cx, run, goal);
    cx.reset(mark);
    let mut term = result?;
    for (name, ty, value) in lets.into_iter().rev() {
        term = Term::let_(name, ty, value, term);
    }
    Ok(Some(term))
}

/// The most `∃` facts opened on the way to one case
/// (docs/proposals/cases-closing.md §4.5): each one opened may hold another.
const MAX_OPENED: usize = 8;

/// A hypothesis `∃ x => P x`, when the goal is a proposition, opened
/// (docs/proposals/cases-closing.md §4.1, step 1): its witness is bound
/// under a name the proof can't write (shown `x✝`), `P x` as a fact, and
/// the parts of that fact found without a reading (the sides of an `∧`,
/// taken apart in turn) as facts of their own, all of which [`substitute`]
/// may use, so `x✝ = Up` puts `Up` in the witness's place. The case is then
/// taken again under them; the proof is `Exists.elim h (x fact => …)`. The
/// latest such hypothesis not opened on the way here is opened, one at a
/// time, at most [`MAX_OPENED`] on one path.
///
/// An `∃` that is a part of a hypothesis (`held: A ∧ ∃ x => P x`) is
/// opened the same way, after every hypothesis that is one; it is told
/// apart from the others by its path from the hypothesis ([`part_key`]).
///
/// Only in a case that would otherwise fail, so every proof `cases` gave
/// before keeps its term, and a proof that splits a lot pays nothing for
/// it.
fn open_exists(cx: &mut Ctx, run: &Rc<Run>, goal: &Value) -> Result<Option<Term>> {
    if run.opened.borrow().len() >= MAX_OPENED || !is_proposition(cx, goal)? {
        return Ok(None);
    }
    let g = cx.g();
    let reg = g.env.registry();
    let exists = |ty: &Value| -> Result<Option<stitchwort_core::value::DataArgs>> {
        Ok(match force(&g, ty.clone())? {
            Value::Data(d, args) if reg.is_data(Builtin::Exists, d) && args.len() == 2 => {
                Some(args)
            }
            _ => None,
        })
    };
    let levels = visible(cx);
    let mut found = None;
    for &level in &levels {
        if let Some(args) = exists(&cx.types[level])?
            && !run.opened.borrow().contains(&cx.names[level])
        {
            let h = Term::Var(cx.level() - 1 - level);
            found = Some((h, cx.types[level].clone(), args, cx.names[level].clone()));
            break;
        }
    }
    // Then a part of one (`held.right`), taken apart only when no hypothesis
    // is an `∃` to open. A part some hypothesis already states, as the parts
    // of an opened fact are, is opened as that hypothesis.
    if found.is_none() {
        for (proof, ty) in crate::auto::hypothesis_parts_unread(cx, &levels)? {
            let Some(args) = exists(&ty)? else {
                continue;
            };
            let Some(key) = part_key(cx, &proof) else {
                continue;
            };
            if run.opened.borrow().contains(&key)
                || levels
                    .iter()
                    .any(|&k| guess::conv(&g, cx.level(), &cx.types[k], &ty))
            {
                continue;
            }
            found = Some((proof, ty, args, key));
            break;
        }
    }
    let Some((h, h_ty, args, key)) = found else {
        return Ok(None);
    };
    let Some(elim) = crate::facts::lookup_def(cx, "Exists.elim") else {
        return Ok(None);
    };
    // `Exists.elim h : (∀ x => p x → goal) → goal`, its implicit arguments
    // fixed by `h` and the goal.
    let snapshot = crate::undo::Snapshot::take(cx);
    let source = part_source(cx, run, &h);
    let Some(head) = exists_elim(cx, elim, (h, h_ty), goal)? else {
        snapshot.restore(cx);
        return Ok(None);
    };
    let shown = match force(&g, args[1].clone())? {
        Value::Lam(name, ..) if &*name != "_" && !name.is_empty() => name,
        _ => Name::from("x"),
    };
    let mark = cx.mark();
    let x = cx.level();
    cx.bind_hidden(Name::from(format!("{shown}✝").as_str()), args[0].clone());
    let fact_ty = stitchwort_core::value::apply(&g, args[1].clone(), cx.env[x].clone())?;
    run.facts.set(run.facts.get() + 1);
    let fact = Name::from(format!("{FACT}{}", run.facts.get()).as_str());
    run.injected.borrow_mut().push(fact.clone());
    cx.bind(&fact, fact_ty);
    if let Some(path) = source {
        let label = format!("{path} (opened; its witness is `{shown}✝`)");
        run.origins.borrow_mut().push((fact.clone(), path, label));
    }
    let mut lets = Vec::new();
    let parts = crate::auto::hypothesis_parts_unread(cx, &[cx.level() - 1])?;
    // Read before the first part is bound: the proofs are in this scope.
    let sources: Vec<Option<String>> = parts
        .iter()
        .map(|(proof, _)| part_source(cx, run, proof))
        .collect();
    for ((proof, ty), source) in parts.into_iter().zip(sources) {
        // A side that is an `∧` itself is there through its own sides.
        if matches!(force(&g, ty.clone())?, Value::Data(d, _) if reg.is_data(Builtin::And, d)) {
            continue;
        }
        run.facts.set(run.facts.get() + 1);
        let text = format!("{FACT}{}", run.facts.get());
        let name = Name::from(text.as_str());
        run.injected.borrow_mut().push(name.clone());
        if let Some(path) = source {
            run.origins
                .borrow_mut()
                .push((name.clone(), path.clone(), path));
        }
        // Bound one after another, so each proof is shifted under the
        // parts bound before it.
        let proof = proof.shift(&g, lets.len(), 0)?;
        let ty_term = cx.quote_folded(&ty)?;
        cx.define(
            Some(&text),
            name.clone(),
            ty,
            ty_term.clone(),
            proof.clone(),
        )?;
        lets.push((name, ty_term, proof));
    }
    run.opened.borrow_mut().push(key);
    let result = node(cx, run, goal);
    run.opened.borrow_mut().pop();
    cx.reset(mark);
    let mut body = result?;
    for (name, ty, value) in lets.into_iter().rev() {
        body = Term::let_(name, ty, value, body);
    }
    let body = Term::Lam(
        shown,
        Icit::Explicit,
        Rc::new(Term::Lam(
            fact,
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    Ok(Some(Term::app(head, body)))
}

/// The latest hypothesis `A ∨ B` worth splitting in this case, for the first
/// try ([`Run::or_first`]): one not split on the way here, neither of whose
/// sides is already known (an equation whose sides compute to the same
/// thing, or a hypothesis), under a goal that is a proposition, which is
/// what a proof of `∨` may be taken apart into.
#[inline(never)]
fn or_hypothesis(cx: &Ctx, run: &Run, goal: &Value) -> Result<Option<usize>> {
    let g = cx.g();
    let levels = visible(cx);
    let about = match run.manner.near {
        Near::Only => Some(near::About::of(cx, goal)?),
        Near::No | Near::Cut => None,
    };
    let mut found = None;
    for &level in &levels {
        let Value::Data(d, args) = force(&g, cx.types[level].clone())? else {
            continue;
        };
        if !g.env.registry().is_data(Builtin::Or, d) || args.len() != 2 {
            continue;
        }
        if run.split_ors.borrow().contains(&cx.names[level]) {
            continue;
        }
        if let Some(about) = &about
            && !about.near(cx, &cx.types[level])?
        {
            continue;
        }
        let mut known = false;
        for side in args.iter() {
            known = known
                || trivial(cx, side)
                || levels
                    .iter()
                    .any(|&k| guess::conv(&g, cx.level(), &cx.types[k], side));
        }
        if !known {
            found = Some(level);
            break;
        }
    }
    match found {
        Some(level) if is_proposition(cx, goal)? => Ok(Some(level)),
        _ => Ok(None),
    }
}

/// Splits the hypothesis at `level`, `A ∨ B`, into a case with `A` and one
/// with `B`, each a fact named as [`take_apart`]'s are (so [`substitute`]
/// may use an equation `x = t` among them), and each case is this `cases`
/// again. The split is the `match h with | Inl a | Inr b` a proof writes.
///
/// The `match` is built in [`disjunction_match`], out of line, so that the
/// cases, which stand on this frame, don't hold it (SW-6809).
fn split_disjunction(
    cx: &mut Ctx,
    run: &Rc<Run>,
    level: usize,
    goal: &Value,
    root: Option<usize>,
) -> Result<Term> {
    let split = disjunction_match(cx, run, level, root)?;
    let result = crate::matching::generalised_split(cx, split, uncopied, run.span, goal);
    run.split_ors.borrow_mut().pop();
    result
}

/// [`split_disjunction`]'s `match` of the hypothesis at `level`, with two
/// alternatives, each this `cases` again.
#[inline(never)]
fn disjunction_match(
    cx: &mut Ctx,
    run: &Rc<Run>,
    level: usize,
    root: Option<usize>,
) -> Result<Box<ToSplit>> {
    run.turn_to(cx, Doing::Splitting);
    let g = cx.g();
    let hypothesis = cx.names[level].clone();
    let shown = hypothesis_name(cx, level, &hypothesis);
    if !run.atoms.borrow().iter().any(|(a, _)| *a == shown) {
        run.atoms.borrow_mut().push((shown, false));
        run.atom_types.borrow_mut().push(None);
    }
    run.split_or.set(true);
    run.cases.set(run.cases.get() + 1);
    if run.cases.get() > run.limit() {
        run.over.set(true);
        *run.open_at.borrow_mut() = Some(path(cx, run.span, &[], true));
        return Err(Diagnostic::cases_budget("over budget"));
    }
    let ty = cx.types[level].clone();
    let Value::Data(or, _) = force(&g, ty.clone())? else {
        unreachable!("an `∨`")
    };
    run.facts.set(run.facts.get() + 1);
    let name = Name::from(format!("{FACT}{}", run.facts.get()).as_str());
    run.injected.borrow_mut().push(name.clone());
    if let Some(root) = root {
        run.named_facts.borrow_mut().push((name.clone(), root));
    }
    let alts: Vec<Alt> = (0..2)
        .map(|c| Alt {
            guard: None,
            patterns: vec![crate::internal_ctor_pattern(
                or,
                c,
                vec![Pattern::Var(ast::Name {
                    text: name.to_string(),
                    span: run.span,
                })],
                run.span,
            )],
            body: Some(Expr::Cases {
                targets: run.targets.clone(),
                body: run.body.clone(),
                span: run.span,
            }),
            span: run.span,
        })
        .collect();
    run.split_ors.borrow_mut().push(hypothesis);
    Ok(Box::new(ToSplit {
        term: Term::Var(cx.level() - 1 - level),
        ty,
        name: None,
        alts,
    }))
}

/// The most nodes of a case's goal and hypotheses, read back unfolded, that
/// a split generalises. The generalisation (`matching::generalised_now`)
/// reads all of them back in full and builds its motive and the copied
/// hypotheses from them, several copies in all: a mutated proof of
/// `operatorStepComplete` reached a goal of 3.9 million nodes, and the
/// hypothesis repeating it, after 13 cases, and its split held 2 GB more
/// (SW-2606). Ordinary splits read back a few thousand. `E-CASES-BUDGET`
/// says "a million".
const SPLIT_READ_BACK_NODES: u64 = 1_000_000;

/// The most such nodes of a case that [`large_try`] splits as any other try
/// does. Fewer than [`SPLIT_READ_BACK_NODES`], so that finding out in each
/// case that there are more takes little of its steps.
const LARGE_NODES: u64 = 100_000;

/// Whether the goal and the hypotheses a split would read back in this case
/// have more than `most` nodes between them.
///
/// They all count, those that the split leaves unread
/// ([`crate::matching::generalised_split`]) too: that a case is too large
/// is what [`large_try`] goes by, and a proof it finds would be lost if the
/// case no longer were.
fn too_large_to_split(cx: &Ctx, run: &Run, goal: &Value, most: u64) -> Result<bool> {
    let mut left = most;
    for l in (0..cx.level()).filter(|&l| !stale(cx, l) && !left_out(cx, l)) {
        match fact_nodes(cx, run, l, left)? {
            Some(nodes) => left -= nodes,
            None => return Ok(true),
        }
    }
    let Some(goal) = read_to_split(cx, run, goal, left)? else {
        return Ok(true);
    };
    let nodes = goal.subterms().count() as u64;
    crate::trace::case_size(nodes, most - left + nodes);
    Ok(false)
}

/// `value`, of this case, as the split would read it back, or `None` for more
/// than `most` nodes: a long proof in a field as written, as in
/// [`crate::check::quote_unfolded`] (SW-9407). [`large_try`] counts all of it,
/// since what it does is for the cases that are large that way.
fn read_to_split(cx: &Ctx, run: &Run, value: &Value, most: u64) -> Result<Option<Term>> {
    let (g, level) = (cx.g(), cx.level());
    Ok(match run.manner.large {
        true => quote_at_most(&g, level, value, most)?,
        false => quote_or_proofs_as_written_at_most(&g, level, value, most)?,
    })
}

/// The fewest nodes of a fact that [`fact_nodes`] keeps the count of, and the
/// most of what it knows the fact by: a smaller one is as soon read again.
const FACT_KEPT_NODES: u64 = 10_000;

/// What [`fact_nodes`] found: a fact's type with its calls kept as calls, the
/// level it was read at, and how many nodes it has with them unfolded.
struct FactNodes {
    written: Term,
    level: usize,
    nodes: u64,
}

/// How many nodes the type of the variable at `l` reads back to, or `None`
/// for more than `most`. A large one is read once a try, not in every case:
/// most splits change nothing in it. That is told by its type as written,
/// since a split makes every type anew; a solution of an unknown in it shows
/// there too. What doesn't show is what a case knows of a variable that stays
/// one (that it isn't 0), which may make the type compute further. The count
/// is then the earlier one, and decides only whether the case is too large.
fn fact_nodes(cx: &Ctx, run: &Run, l: usize, most: u64) -> Result<Option<u64>> {
    let g = cx.g();
    let (level, ty) = (cx.level(), &cx.types[l]);
    let written = || quote_folded_at_most(&g, level, ty, FACT_KEPT_NODES);
    let known = run.fact_nodes.borrow().contains_key(&l);
    let now = if known { written()? } else { None };
    if let Some(now) = &now
        && let Some(read) = run.fact_nodes.borrow().get(&l)
        && match level.checked_sub(read.level) {
            Some(more) => crate::matching::same_shifted(&read.written, now, more, 0),
            None => crate::matching::same_shifted(now, &read.written, read.level - level, 0),
        }
    {
        return Ok((read.nodes <= most).then_some(read.nodes));
    }
    let Some(term) = read_to_split(cx, run, ty, most)? else {
        return Ok(None);
    };
    let nodes = term.subterms().count() as u64;
    if nodes >= FACT_KEPT_NODES {
        let written = if known { now } else { written()? };
        if let Some(written) = written {
            let read = FactNodes {
                written,
                level,
                nodes,
            };
            run.fact_nodes.borrow_mut().insert(l, read);
        }
    }
    Ok((nodes <= most).then_some(nodes))
}

/// The variables split so far, `x : T`, if every atom split is a variable
/// whose type has a `Finite` instance: then `Finite.check` can check the
/// statement for every value of them (docs/proposals/decide.md §6.1.4).
fn finite_atoms(cx: &mut Ctx, run: &Run) -> Result<Option<Vec<String>>> {
    let Some(finite) = crate::interfaces::finite(cx.e) else {
        return Ok(None);
    };
    let atoms = run.atoms.borrow().clone();
    let types = run.atom_types.borrow().clone();
    let mut shown = Vec::new();
    for ((atom, _), ty) in atoms.iter().zip(&types) {
        let Some(ty) = ty else {
            return Ok(None);
        };
        let goal = Value::Data(finite, vec![ty.clone()].into());
        if crate::interfaces::findable(cx, &goal)?.is_some() {
            return Ok(None);
        }
        shown.push(format!("`{atom} : {}`", cx.show(ty)));
    }
    Ok(Some(shown))
}

/// The type of the atom `term`, of data `d`: `d` itself if it has no
/// parameters, and otherwise as the kernel infers it.
///
/// The kernel refuses a term with an unknown in it, such as the call of
/// `let found := decode text` while its `[auto]` argument waits for the end
/// of the declaration (SW-8689). Its type is then that of the `let` it is the
/// value of, or read off its head; where neither is known, the error names
/// the unknown.
pub(crate) fn atom_type(cx: &Ctx, term: &Term, d: DataId) -> Result<Value> {
    let g = cx.g();
    if g.data(d).params().is_empty() {
        return Ok(Value::Data(d, Vec::new().into()));
    }
    let unknown = term.subterms().find_map(|(t, _)| match t {
        Term::Meta(m) => Some(*m),
        _ => None,
    });
    if let Some(m) = unknown {
        return match unfinished_type(cx, term, d)? {
            Some(ty) => Ok(ty),
            None => Err(cx.e.unsolved_error(m)),
        };
    }
    let mut kcx = crate::rewrite::kernel_context(cx)?;
    let (_, ty) = crate::kernel::without_glue(&g, || crate::kernel::infer(&mut kcx, term))?;
    Ok(ty)
}

/// [`atom_type`] of a `term` with an unknown in it, if it can be told.
#[inline(never)]
fn unfinished_type(cx: &Ctx, term: &Term, d: DataId) -> Result<Option<Value>> {
    let g = cx.g();
    let of_data = |ty: Value| -> Result<Option<Value>> {
        let ty = force(&g, ty)?;
        Ok(matches!(&ty, Value::Data(of, _) if *of == d).then_some(ty))
    };
    for level in (0..cx.level()).rev() {
        if cx.lets[level].is_some()
            && crate::matching::same(&cx.quote_folded(&cx.env[level])?, term)
            && let Some(ty) = of_data(cx.types[level].clone())?
        {
            return Ok(Some(ty));
        }
    }
    match crate::rewrite::type_off_head(cx, term)? {
        Some(ty) => of_data(ty),
        None => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use stitchwort_core::{DataId, Value};

    /// The variables of a value a million constructors deep are found, in the
    /// order written, without overflowing the stack (SW-5161).
    #[test]
    fn the_variables_of_a_deep_value_are_found_in_order() {
        let e = crate::Elaborator::test_elaborator();
        let mut deep = Value::var_unmarked(9);
        for level in (0..1_000_000).rev() {
            let field = Value::var_unmarked(level % 8);
            deep = Value::Ctor(DataId(0), 1, vec![field, deep].into());
        }
        let found = super::ctor_vars(&e.ev(), &deep).unwrap();
        assert_eq!(found.len(), 1_000_001);
        assert_eq!(found[..10], [0, 1, 2, 3, 4, 5, 6, 7, 0, 1]);
        assert_eq!(found.last(), Some(&9));
    }

    /// Fields a value shares are looked at once, not once for each place in
    /// the tree they stand for (SW-2418).
    #[test]
    fn the_variables_of_a_shared_value_are_found() {
        let e = crate::Elaborator::test_elaborator();
        let shared = crate::met::doubled(60, Value::var_unmarked(3));
        let both = Value::Ctor(DataId(0), 1, vec![shared, Value::var_unmarked(4)].into());
        // The two fields of the innermost constructor, then the last.
        assert_eq!(super::ctor_vars(&e.ev(), &both).unwrap(), [3, 3, 4]);
    }
}
