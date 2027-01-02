//! The arms of `match`es that failed after some work, kept while a body is
//! elaborated, so that an attempt that is to be undone anyway doesn't check
//! the same arm again (SW-8326).
//!
//! A `match` in a proof that fails is checked again another way: against
//! its goal computed rather than as written
//! ([`crate::matching::check_match_named`]), and without the partial unfold
//! ([`crate::unfold_path::retried`]). Each way checks the arms again, with
//! every `match` inside them both ways too, so a mistake under `n` nested
//! `match`es was found 2ⁿ times and more: 254 retries and 2.6 billion steps
//! for a proof about a handler that checks in 34 million when it is right,
//! with one arm checked every time against the same goal.
//!
//! **What is skipped.** An arm known to fail fails at once, with the error
//! it gave, only where its failure is thrown away ([`Fate`]): in a first way,
//! which is undone if it fails, and then the second way is tried as ever.
//! The last way of each `match` is always checked in full, since what it
//! leaves behind when it fails is used: its error is the one reported, and
//! the helpers it drafted are admitted for the next attempt at the body
//! (`Elaborator::local_retries`). So an error costs a few checks per level.
//!
//! **When an arm is known to fail.** Nothing that a second way could accept
//! may be refused, so an arm is known only if everything its check reads is
//! as it was: the goal, each variable's name, type and value, by their
//! terms ([`Question`]); what else the context keeps ([`Around`]); the rules
//! in force ([`Modes`]); and the arm's own syntax. The other ways usually
//! change the goal of the outermost `match` and leave those of the arms
//! further in alone. Of the rules in force one may differ: the partial unfold
//! may be off now and have been on when the arm failed, if the arm kept
//! nothing of it ([`FailedArm::same_searches`]), as then it would be checked
//! the same. Without that a proof with a wrong test under two `match`es and
//! five more took 39 M steps for 30 M, and one of a real service 1,604 M for
//! 1,123 M (`failed_arm_cost/later.sw`, SW-8925). Another is that a call
//! around it is being made again for its `_`s ([`FailedArm::by_rules`]).
//!
//! A question of a handler's program may have hundreds of thousands of nodes.
//! Reading one that large takes about as many steps, so it is read only for an
//! arm that took at least twice as many, and all that are kept have a limit too
//! ([`MOST_HELD`]).
//!
//! Not kept:
//! - an arm whose goal or hypotheses mention an unknown, or a definition
//!   made since the declaration's check began, as for `cases`
//!   ([`crate::cases_failed`]), or that solved an unknown made before it. What
//!   else its context keeps may mention such a definition, if it is that very
//!   one ([`Made`]);
//! - one checked while a check, a row or a helper from outside it waits,
//!   which its check might have come to; automatic arguments that wait are
//!   compared ([`waiting_autos`]);
//! - one that left a note for what is around it which undoing it doesn't
//!   take back ([`left_a_note`]), since failing at once wouldn't leave it;
//! - one that failed in fewer than [`WORTH_KEEPING`] steps.
//!
//! How many partly unfolded goals an arm kept is a note of that kind which
//! nearly every arm leaves: it is counted, and given again. So are:
//! - the steps it took ([`steps`]): what a `rewrite`'s second try, or a
//!   tactic's further one, may take grows with what was done before it;
//! - the steps its `cases` took to split what a program tests whole, to go past
//!   calls sealed here, and to split cases too large to write out, of each of
//!   which an attempt at a body has only so many ([`WHOLE_STEPS`]);
//! - what it noted of the rows of lambdas in it
//!   ([`crate::effects::LambdaRowsLeft`]), unless that is of a row that ends in
//!   an unknown, which is another the next time;
//! - the second tries of the `rewrite`s in it, which it shares with those
//!   around it (`rewrite::Places`);
//! - the `match`es whose equations it wanted ([`Wanted`]), which are checked
//!   again with them;
//! - the test facts it built ([`crate::build::Builds::made`]), which a note
//!   beside an error inside one tells of;
//! - the notes of its tactics that had more to try, which decide whether the
//!   whole is checked again with them trying further ([`crate::further`]). An
//!   arm in which such a try ran out of steps isn't kept: it may be allowed
//!   more the next time.
//!
//! What decides how a check fails is compared: the variables and the goal
//! ([`Question`]), the rules in force ([`modes`]) and the rest of the context
//! ([`Ctx::read_by_checks`]). The last two name every field there is.
//!
//! **From one check of a body to the next** failures are forgotten, but where
//! the next is the same without a rule: type arguments given from what a call is
//! expected to be (`Elaborator::settle_retried`), or its variables checked first
//! (`Elaborator::variables_retried`). Then a failure is still known if the rule
//! had nothing to do in it, or in one arm of it that failed ([`AskedRules`]),
//! and the attempt begins as the last one did ([`BeginsWith`]). The mistake of a
//! proof with such a call was found afresh eight times over (SW-9426). Where the
//! rule had nothing to do in any failure, the attempt without it isn't made
//! ([`KnownArms::fails_without`]).
//!
//! **Lambdas and receivers** ([`failing_once`], SW-8841) are kept too, for a
//! smaller price, and so is code that may perform operations, whole: as a value
//! and run (SW-8750), and a call or a `rewrite` given to another, or at the end
//! of a block ([`given_once`], SW-9341). Their errors are given in every way, the
//! last too, so only where the failure left nothing else. Unlike an arm's, what
//! they are asked may have unknowns in it
//! ([`open_question_of`](crate::cases_failed::open_question_of)), and so may
//! the rest of their context ([`Around::numbered_as`]): below `let (x, h) :=
//! lemma a cases`, the `match` made for that `cases` is one, until the body is
//! checked and it is lifted (SW-9419).
//!
//! **That code isn't a plain value** ([`not_plain_once`], SW-7643) is kept too:
//! only that, and it is then run as it would have been.
//!
//! The next attempt at the body starts with none ([`KnownArms::clear`]): it
//! follows other rules, or has helpers admitted that this one hadn't.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use stitchwort_core::collections::HashSet;
use stitchwort_core::value::quote_folded_at_most;
use stitchwort_core::{Icit, Name, Term, Value};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Kind, Span, Unavoidable};

use crate::cases_failed::{QUESTION_NODES, Question};
use crate::check::{Ctx, ReadByChecks, Result, Statement};
use crate::signature_types::SignedBy;
use crate::state::{Decl, HolesRetry, LambdaWaits};

/// The evaluation steps a failed arm took for it to be kept: more than
/// reading back what it was asked usually takes.
const WORTH_KEEPING: u64 = 50_000;

/// The same for what is [failing once](failing_once), which is asked for more
/// often, and mostly stands in a small context.
const ONCE_WORTH_KEEPING: u64 = 500;

/// An arm isn't kept while more automatic arguments than this wait outside
/// it: each is read back with its context.
const MOST_WAITING: usize = 16;

/// The most arms kept at a time, the latest: every failing arm of a large
/// `match` and of those inside it.
const MOST_KEPT: usize = 256;

/// The most nodes a question has that an arm is kept with, if the arm took as
/// many steps as reading it does. A handler's goal has 600,000 where a proof
/// `match`es on another query than it asks, since nothing decides the rest of
/// the program then (SW-8883).
const LARGEST: u64 = 1_000_000;

/// How many nodes the questions of all the arms kept have between them, a goal
/// that several share counted once: some 700 MB. The oldest arms are dropped
/// past that.
const MOST_HELD: u64 = 8_000_000;

/// The most steps an arm not checked again counts for: past any limit, and so
/// few that no number of them overflows.
const MOST_STEPS: u64 = 1 << 40;

/// What becomes of what is elaborated now, if it fails.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Fate {
    /// It may be what the body's failure leaves.
    #[default]
    Kept,
    /// It is undone and another way tried if it kept a partly unfolded goal
    /// ([`crate::unfold_path::retried`]): more than this many are kept.
    UndoneIfUnfolded(u64),
    /// It is undone, and another way tried.
    Undone,
}

/// `state::Decl::known_arms`.
#[derive(Default)]
pub(crate) struct KnownArms {
    fate: Cell<Fate>,
    /// Whether what is elaborated now leaves nothing but its error if it fails
    /// ([`leaving_nothing`]).
    leaves_nothing: Cell<bool>,
    failed: RefCell<Vec<FailedArm>>,
    /// The steps of the checks not made again, never reset while a
    /// declaration is checked.
    saved: Cell<u64>,
    /// The steps the notes on failed `match`es took ([`uncounted`]), never
    /// reset either.
    noted: Cell<u64>,
    /// The steps of [`WHOLE_STEPS`] taken in this attempt at the body, by
    /// the tries that failed: those of one that succeeds are the
    /// declaration's, as all else that makes its proof. No
    /// attempt inside it gives them back when it is undone, or a tactic that
    /// tries one `cases` after another would never run out of them.
    whole: Cell<u64>,
    /// The same of the tries of each [`Pool`], which have as many for
    /// themselves; while one is made, those of the others
    /// ([`KnownArms::change_pools`]).
    resting: [Cell<u64>; POOLS],
    /// How many tries of code as plain calls are being made, each inside the
    /// one before ([`not_plain_once`]).
    plain_tries: Cell<usize>,
    asked_rules: Cell<AskedRules>,
    walk: Cell<Walk>,
    /// What the attempt at the body began with, and whether the next one may
    /// keep what it found ([`KnownArms::begin_attempt`]).
    began_with: RefCell<Option<BeginsWith>>,
    /// How many attempts at the body took so many of [`WHOLE_STEPS`] that a try
    /// of `cases` may have been cut short.
    cut: Cell<usize>,
    keeps: Cell<bool>,
    /// The rules of `rewrite`s that found nothing in this attempt.
    pub(crate) not_found: RefCell<Vec<crate::rewrite::NotFound>>,
}

/// The tries of `cases` that have [`WHOLE_STEPS`] of their own.
#[derive(Clone, Copy)]
pub(crate) enum Pool {
    /// Those that go past calls sealed here.
    PastSeals,
    /// Those that split a case too large to write out in full.
    Large,
    /// Those that go under a goal's binders before they split.
    Binders,
    /// Those that look inside calls early.
    Early,
    /// Those that split a value in a long range before its numbers.
    Ranges,
    /// Those that split only what is near the goal.
    Near,
}

/// How many [`Pool`]s there are.
const POOLS: usize = 6;

/// The evaluation steps that the tries of `cases` which split what a program
/// tests whole ([`crate::cases`]) and fail may take between them in one
/// attempt at a body: two that run out. The declaration's own limits don't
/// count them. The tries of each [`Pool`] have as many again.
pub(crate) const WHOLE_STEPS: u64 = 40_000_000;

/// [`WHOLE_STEPS`], or the part of them that a run of `cases` in fewer or more
/// has ([`crate::cases_says::of_the_last_tries`]).
pub(crate) fn whole_steps() -> u64 {
    crate::cases_says::of_the_last_tries(WHOLE_STEPS)
}

/// What [`taken`] counts from. The budget's count leaves out the steps of an
/// operation while another runs inside it, and those left out of [`taken`] may
/// be among them: counted from 0, there would be fewer than none. Stopped at 0
/// it would depend on what was checked before the declaration, the library if
/// it isn't from the cache, and so would each limit set by it (SW-8957).
const TAKEN_FROM: u64 = 1 << 62;

/// The evaluation steps taken so far, without those of [`uncounted`], from
/// [`TAKEN_FROM`]: only the difference of two such counts says anything.
pub(crate) fn taken(e: &crate::Elaborator) -> u64 {
    counted(e.kernel.machine.budget.total_work()).saturating_sub(e.decl.known_arms.noted.get())
}

/// The budget's count `all`, from [`TAKEN_FROM`].
fn counted(all: u64) -> u64 {
    all.saturating_add(TAKEN_FROM)
}

/// `f`, whose steps [`taken`] and [`steps`] leave out: work that only words
/// an error, which may be caught, so it mustn't raise a limit set by them. Nor
/// does it leave a note for a second check ([`crate::further`]).
pub(crate) fn uncounted<'e, T>(cx: &mut Ctx<'e>, f: impl FnOnce(&mut Ctx<'e>) -> T) -> T {
    let before = taken(cx.e);
    let noted = cx.e.decl.further.noted_so_far();
    let out = f(cx);
    cx.e.decl.further.put_back(noted);
    leave_out_since(cx.e, before);
    out
}

/// [`uncounted`], for a note worded with nothing but a look at the context.
pub(crate) fn uncounted_note<T>(e: &crate::Elaborator, f: impl FnOnce() -> T) -> T {
    let before = taken(e);
    let out = f();
    leave_out_since(e, before);
    out
}

/// The evaluation steps taken so far, from where [`taken`] counts, those of
/// the arms not checked again counted as if they had been. Whatever sets a
/// limit by the steps something took reads this and not the budget's own count,
/// or what checks with every arm checked would run out where some are known to
/// fail.
pub(crate) fn steps(e: &crate::Elaborator) -> u64 {
    taken(e).saturating_add(saved(e))
}

/// The part of [`steps`] that wasn't taken: that of the arms not checked again.
pub(crate) fn saved(e: &crate::Elaborator) -> u64 {
    e.decl.known_arms.saved.get()
}

/// Counts what was done since [`steps`] was `since` once more: a second
/// attempt that would have been the same, and isn't made.
pub(crate) fn count_again(e: &crate::Elaborator, since: u64) {
    count_saved(e, steps(e).saturating_sub(since).min(MOST_STEPS));
}

/// Counts `took` steps in [`steps`] that weren't taken, since what they came
/// to is known.
pub(crate) fn count_saved(e: &crate::Elaborator, took: u64) {
    let saved = &e.decl.known_arms.saved;
    saved.set(saved.get().saturating_add(took));
}

/// Leaves out of [`taken`] and [`steps`] all that was taken since [`taken`] was
/// `before`. What work inside it left out already is left out once.
pub(crate) fn leave_out_since(e: &crate::Elaborator, before: u64) {
    let all = counted(e.kernel.machine.budget.total_work());
    let noted = &e.decl.known_arms.noted;
    noted.set(all.saturating_sub(before));
}

/// What a failed check was of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    /// An arm of a `match`.
    Arm,
    /// An expression that fails [once](failing_once).
    Once,
    /// An expression tried [as plain calls](not_plain_once).
    Plain,
}

/// What came of a failed check.
#[derive(Clone)]
enum Gave {
    Error(Diagnostic),
    NotPlain(NotPlain),
}

/// How code turned out to be no plain value (`effects::as_plain`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NotPlain {
    /// It fits as written, but is a computation nothing has run.
    Computation,
    /// It doesn't work as plain calls.
    Fails,
}

struct FailedArm {
    at: At,
    of: Of,
    /// The arm's right-hand side, printed: its shape and every span, without
    /// the nodes' identities.
    body: String,
    /// Which searches were on ([`crate::unfold_path::searches`]), and how many
    /// results of the partial unfold the arm kept.
    unfold_path: (bool, bool),
    kept: u64,
    /// How many results of the late search it kept.
    kept_late: u64,
    /// How many second tries the `rewrite`s in it had left, and used.
    second_tries: usize,
    second_tries_used: usize,
    /// The steps it took ([`steps`]), and those of [`WHOLE_STEPS`], of every
    /// kind.
    steps: u64,
    whole: u64,
    resting: [u64; POOLS],
    question: Question,
    around: Around,
    waiting: Vec<WaitingAuto>,
    further: crate::further::ArmNotes,
    /// Whether a lambda had been put off ([`LambdaWaits::Used`]), which the
    /// application around it is to be told again.
    put_off: bool,
    /// The same of a proof ([`Decl::proof_waits`]).
    proof_put_off: bool,
    /// Whether a retry was left to the code around it
    /// ([`Decl::holes_retry_skipped`]).
    retry_skipped: bool,
    /// How many retries in it were accepted ([`Decl::holes_rescued`]).
    rescued: u64,
    /// Whether it noted [`Decl::proposition_differs`].
    differs: bool,
    wanted: Wanted,
    gave: Gave,
    /// Where its error may say something of an unknown, those of the question,
    /// which are to be the same ones: a message may have an unknown's number.
    numbers: Option<Vec<usize>>,
    /// Whether it drafted helpers, and noted open goals, which whoever asks is
    /// told where its failure is given as known. One that [fails
    /// once](failing_once) is known only where a failure leaves neither
    /// ([`leaving_nothing`]).
    drafted: bool,
    opened: bool,
    /// What it had noted for the editor, if it [fails once](failing_once).
    left: Option<Rc<crate::nav::LeftForEditor>>,
    /// What it noted of lambdas' rows, which is noted again.
    rows: Option<crate::effects::LambdaRowsLeft>,
    /// The test facts it built ([`crate::build::Builds::made`]), noted again too.
    built: Vec<(Span, String)>,
    asked_rules: AskedRules,
    /// Whether the first check had met a call that can't be judged when it began
    /// ([`crate::further::Checks::met_unjudged`]).
    met_unjudged: bool,
}

/// How often two rules that a body is checked once more without
/// (`Elaborator::settle_retried`, `Elaborator::variables_retried`) had
/// something to do. It only grows while a declaration is checked, also in what
/// is undone, but where it made no difference to a `match` that failed
/// ([`walk_ended`]): a check in which it stays the same would be the same
/// without them, or fail as well.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct AskedRules {
    /// The calls given type arguments from their expected types.
    settled: u64,
    /// The calls whose variables were checked first.
    planned: u64,
}

impl AskedRules {
    fn since(self, before: AskedRules) -> AskedRules {
        AskedRules {
            settled: self.settled - before.settled,
            planned: self.planned - before.planned,
        }
    }
}

/// The cases of one `match` being checked, for telling what their failure hangs
/// on ([`walk_ended`]).
#[derive(Clone, Copy, Default)]
pub(crate) struct Walk {
    began: AskedRules,
    metas: usize,
    trail: usize,
    /// What the arms checked so far asked of the rules.
    in_arms: AskedRules,
    /// Whether one failed that asked nothing of them, nor comes after an arm
    /// that solved an unknown from outside.
    fails_anyway: bool,
}

/// The cases of a `match` begin to be checked. The `match` around them has its
/// own, for [`walk_ended`] to put back.
pub(crate) fn walk_began(cx: &Ctx) -> Walk {
    let arms = &cx.e.decl.known_arms;
    let mark = cx.e.attempt.mark();
    arms.walk.replace(Walk {
        began: arms.asked_rules.get(),
        metas: mark.metas(),
        trail: mark.trail(),
        ..Walk::default()
    })
}

/// An arm has been checked, or its failure was known. `may_pass`: the `match`
/// may be accepted though it failed, as an `if` around a guarded arm is tried
/// another way, and a first arm that gives the type is checked against none.
pub(crate) fn walked(cx: &Ctx, began: &Began, failed: bool, may_pass: bool) {
    let arms = &cx.e.decl.known_arms;
    let asked = arms.asked_rules.get().since(began.asked_rules);
    let mut walk = arms.walk.get();
    walk.in_arms.settled += asked.settled;
    walk.in_arms.planned += asked.planned;
    if failed && !may_pass && asked == AskedRules::default() && !walk.fails_anyway {
        let trail = cx.e.attempt.store.meta_trail.borrow();
        let before = trail.get(walk.trail..began.trail).unwrap_or_default();
        walk.fails_anyway = before.iter().all(|(m, _)| *m >= walk.metas);
    }
    arms.walk.set(walk);
}

/// The cases are checked. Where an arm failed that had asked nothing of the rules
/// that the body is checked once more without, they all fail without those too,
/// whatever the other arms asked: so they count as having asked nothing. Where
/// that is so of all that the body failed for, it isn't checked without them
/// ([`KnownArms::fails_without`]): a wrong arm beside a right one with a
/// call given type arguments was found afresh in each of those checks, with all
/// that leads to it (SW-9470).
pub(crate) fn walk_ended(cx: &Ctx, outer: Walk, failed: bool) {
    let arms = &cx.e.decl.known_arms;
    let walk = arms.walk.replace(outer);
    let asked = arms.asked_rules.get().since(walk.began);
    if failed && walk.fails_anyway && asked == walk.in_arms {
        arms.asked_rules.set(walk.began);
    }
}

/// A rule that [`AskedRules`] counts.
#[derive(Clone, Copy)]
pub(crate) enum Rule {
    Settling,
    Variables,
}

/// What there was before a body was checked by such a rule
/// ([`KnownArms::before_rules`]).
pub(crate) struct BeforeRules {
    with: BeginsWith,
    met_unjudged: bool,
    asked: AskedRules,
    cut: usize,
}

/// What an attempt at a body begins with besides the rules, as far as attempts
/// at one body differ in it (`Elaborator::begins_with`).
#[derive(PartialEq)]
pub(crate) struct BeginsWith {
    /// How much is admitted, and how many test facts may be built. They only
    /// grow.
    pub(crate) lengths: [usize; 8],
    /// How often a further try ran out of steps, which is then allowed more.
    pub(crate) ran_out: u64,
    pub(crate) switches: [bool; 4],
    pub(crate) row_seeds: Vec<crate::effects::RowSeed>,
}

impl FailedArm {
    /// Whether a check with the searches `now` on would be the arm's: with the
    /// same ones, or with one off that the arm kept nothing of. That one is
    /// told by the same count as whether a `match` is made again without it
    /// ([`crate::unfold_path::retried`], [`crate::unfold_path::late_retried`]).
    fn same_searches(&self, now: (bool, bool)) -> bool {
        let alike = |was: bool, now: bool, kept: u64| was == now || (was && kept == 0);
        alike(self.unfold_path.0, now.0, self.kept + self.kept_late)
            && alike(self.unfold_path.1, now.1, self.kept_late)
    }

    /// Whether a check by the rules `now` would be the arm's: by the same ones,
    /// but for a call around it being made again for its `_`s
    /// ([`Decl::holes_by_arguments`]). Which call that is matters to its own
    /// arguments alone. That there is one means that calls in the arm aren't
    /// made again in turn, so an arm that failed with none fails with one too,
    /// if nothing in it was accepted by being made again.
    ///
    /// Or by the same but for a rule that the whole body is being checked once
    /// more without, and that had nothing to do in the arm ([`AskedRules`]).
    fn by_rules(&self, now: &Modes) -> bool {
        let was = &self.around.modes;
        if was == now {
            return true;
        }
        let mut as_now = was.clone();
        let again = (was.holes_by_arguments, now.holes_by_arguments);
        let alike = match again {
            (before, now) if before == now => true,
            (0, _) => self.rescued == 0,
            (_, again) => again != 0,
        };
        as_now.holes_by_arguments = again.1;
        for (rule, asked) in [
            (SETTLING, self.asked_rules.settled),
            (VARIABLES, self.asked_rules.planned),
        ] {
            if was.switches[rule] && asked == 0 {
                as_now.switches[rule] = now.switches[rule];
            }
        }
        alike && as_now == *now
    }

    /// Whether it is the same check as `other`, which failed too.
    fn same(&self, other: &FailedArm) -> bool {
        self.at == other.at
            && self.of == other.of
            && self.unfold_path == other.unfold_path
            && self.second_tries == other.second_tries
            && self.numbers == other.numbers
            && self.wanted == other.wanted
            && self.body == other.body
            && self.around.same(&other.around)
            && self.question.same(&other.question)
            && same_waiting(&self.waiting, &other.waiting)
    }
}

/// [`Decl::equation_wanted`] as a check began, which has to be the same for
/// another to be known to fail (one noted already isn't looked for, and some
/// errors say so), and as it ended, which is noted again.
#[derive(Clone, PartialEq, Eq)]
struct Wanted {
    before: Vec<Span>,
    after: Vec<Span>,
}

/// Where an arm and its right-hand side are written, and whether it is
/// inside the `if` of its guard, or, of what [fails once](failing_once), whether
/// it was inferred.
pub(crate) type At = (Span, Span, bool);

impl KnownArms {
    pub(crate) fn is_empty(&self) -> bool {
        self.fate.get() == Fate::Kept
            && self.failed.borrow().is_empty()
            && self.not_found.borrow().is_empty()
    }

    /// An attempt at a body begins, `with` this, and with such a call met before
    /// it ([`FailedArm::met_unjudged`]) or not. It keeps what the last one found
    /// only where it is the body once more without a rule
    /// ([`KnownArms::once_more_without_a_rule`]) and begins with the same: then
    /// that a check fails in which the rule had nothing to do is still known
    /// ([`FailedArm::by_rules`]). Nor where a try of `cases` may have been cut
    /// short for the steps that those before it took ([`WHOLE_STEPS`]), which
    /// the next attempt has afresh.
    pub(crate) fn begin_attempt(&self, with: BeginsWith, met_unjudged: bool) {
        let keeps = self.keeps.take();
        let before = self.began_with.take();
        if keeps && self.none_cut() && before.as_ref() == Some(&with) {
            (self.failed.borrow_mut()).retain(|arm| {
                // Expressions go by their addresses there, and those made for
                // the last attempt are gone.
                arm.met_unjudged == met_unjudged && arm.around.modes.not_coerced.is_empty()
            });
        } else {
            self.failed.borrow_mut().clear();
        }
        self.began_with.replace(Some(with));
        self.not_found.borrow_mut().clear();
        if !self.none_cut() {
            self.cut.set(self.cut.get() + 1);
        }
        self.steps_afresh();
    }

    fn steps_afresh(&self) {
        self.whole.set(0);
        self.resting.iter().for_each(|resting| resting.set(0));
    }

    /// What there is before a body is checked by rules that it is checked once
    /// more without, for [`KnownArms::fails_without`].
    pub(crate) fn before_rules(&self, with: BeginsWith, met_unjudged: bool) -> BeforeRules {
        BeforeRules {
            with,
            met_unjudged,
            asked: self.asked_rules.get(),
            cut: self.cut.get(),
        }
    }

    /// Whether the body, which has failed in each attempt since `before`, would
    /// fail as well without `rule`, where the next attempt would begin `with`
    /// this: the rule had nothing to do in what made them fail, and nothing else
    /// is another.
    pub(crate) fn fails_without(
        &self,
        rule: Rule,
        before: &BeforeRules,
        with: &BeginsWith,
        met_unjudged: bool,
    ) -> bool {
        let asked = self.asked_rules.get().since(before.asked);
        let asked = match rule {
            Rule::Settling => asked.settled,
            Rule::Variables => asked.planned,
        };
        asked == 0
            && self.none_cut()
            && self.cut.get() == before.cut
            && met_unjudged == before.met_unjudged
            && *with == before.with
    }

    /// Whether no try of `cases` in this attempt may have been cut short for the
    /// steps that those before it took ([`WHOLE_STEPS`]).
    fn none_cut(&self) -> bool {
        let taken = (self.resting().into_iter()).fold(self.whole.get(), u64::max);
        taken <= whole_steps() / 2
    }

    /// The next attempt at the body is the last one without a rule that
    /// [`AskedRules`] counts.
    pub(crate) fn once_more_without_a_rule(&self) {
        self.keeps.set(true);
    }

    /// A call was given type arguments from its expected type.
    pub(crate) fn note_settled(&self) {
        let asked = self.asked_rules.get();
        self.asked_rules.set(AskedRules {
            settled: asked.settled + 1,
            ..asked
        });
    }

    /// A call's variables were checked first.
    pub(crate) fn note_planned(&self) {
        let asked = self.asked_rules.get();
        self.asked_rules.set(AskedRules {
            planned: asked.planned + 1,
            ..asked
        });
    }

    /// Before and after the tries of a `cases` that are `pool`'s: what they
    /// take is not taken from the other tries, which may be what proves a
    /// later goal.
    pub(crate) fn change_pools(&self, pool: Pool) {
        self.whole.swap(&self.resting[pool as usize]);
    }

    /// What was taken of each [`Pool`].
    fn resting(&self) -> [u64; POOLS] {
        self.resting.each_ref().map(Cell::get)
    }

    /// What is left of [`WHOLE_STEPS`].
    pub(crate) fn whole_left(&self) -> u64 {
        whole_steps().saturating_sub(self.whole.get())
    }

    /// Takes `steps` from [`KnownArms::whole_left`]: those of such a try that
    /// failed, or of one known to fail, which counts as if it were made again. So
    /// whether it was known makes no difference to the tries after it.
    pub(crate) fn take_whole(&self, steps: u64) {
        self.whole.set(self.whole.get().saturating_add(steps));
    }

    /// Gives back `steps` taken by [`KnownArms::take_whole`], for a caller
    /// that makes the same tries again.
    pub(crate) fn give_whole(&self, steps: u64) {
        self.whole.set(self.whole.get().saturating_sub(steps));
    }

    /// Whether a failure now is undone and another way tried, so that nobody
    /// reads its error: what only words one needn't be worked out.
    pub(crate) fn failure_undone(&self) -> bool {
        match self.fate.get() {
            Fate::Kept => false,
            Fate::UndoneIfUnfolded(before) => crate::unfold_path::kept() > before,
            Fate::Undone => true,
        }
    }
}

/// `f`, with [`WHOLE_STEPS`] of its own, and none taken of those of the attempt
/// at the body: for a look at code that only words an error.
pub(crate) fn with_whole_steps_afresh<'e, T>(
    cx: &mut Ctx<'e>,
    f: impl FnOnce(&mut Ctx<'e>) -> T,
) -> T {
    let arms = &cx.e.decl.known_arms;
    let (whole, resting) = (arms.whole.take(), arms.resting());
    arms.resting.iter().for_each(|resting| resting.set(0));
    let out = f(cx);
    arms.whole.set(whole);
    for (now, before) in arms.resting.iter().zip(resting) {
        now.set(before);
    }
    out
}

/// `f`, where what it does is undone if it fails, as `fate` says.
pub(crate) fn undone_if_failed<'e, T>(
    cx: &mut Ctx<'e>,
    fate: Fate,
    f: impl FnOnce(&mut Ctx<'e>) -> T,
) -> T {
    struct Restore<'a>(&'a Cell<Fate>, Fate);
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            self.0.set(self.1);
        }
    }
    let now = &cx.e.decl.known_arms.fate;
    let outer = now.get();
    now.set(match (outer, fate) {
        (Fate::Undone, _) | (_, Fate::Kept) => outer,
        // Undone further out at the latest, and there sooner.
        (Fate::UndoneIfUnfolded(before), Fate::UndoneIfUnfolded(_)) => {
            Fate::UndoneIfUnfolded(before)
        }
        _ => fate,
    });
    let _restore = Restore(now, outer);
    f(cx)
}

/// `f`, which is undone if it fails, its helpers and open goals with it, and
/// only its error, and those of other arms, are used. So a failure inside it
/// that left helpers or goals is known too ([`failing_once`], SW-9449).
pub(crate) fn leaving_nothing<'e, T>(cx: &mut Ctx<'e>, f: impl FnOnce(&mut Ctx<'e>) -> T) -> T {
    struct Restore<'a>(&'a Cell<bool>, bool);
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            self.0.set(self.1);
        }
    }
    let now = &cx.e.decl.known_arms.leaves_nothing;
    let _restore = Restore(now, now.replace(true));
    f(cx)
}

/// Where things were when an arm's check began, for [`keep`].
pub(crate) struct Began {
    metas: usize,
    trail: usize,
    /// The helpers drafted, and the open goals noted here and known of.
    drafts: usize,
    open: (usize, u32),
    steps: u64,
    whole: u64,
    resting: [u64; POOLS],
    kept: u64,
    kept_late: u64,
    builds: usize,
    /// Whether a check, a row or a helper from outside the arm waited, and
    /// the unknowns of the automatic arguments that did.
    waits: bool,
    autos: Vec<usize>,
    lambda_rows: crate::effects::LambdaRowsSet,
    second_tries: usize,
    further: crate::further::ArmBegan,
    rescued: u64,
    wanted: Vec<Span>,
    identity: u64,
    asked_rules: AskedRules,
    met_unjudged: bool,
}

impl Began {
    /// How many unknowns there were.
    pub(crate) fn metas(&self) -> usize {
        self.metas
    }
}

pub(crate) fn began(cx: &Ctx) -> Began {
    let mark = cx.e.attempt.mark();
    Began {
        metas: mark.metas(),
        trail: mark.trail(),
        drafts: mark.drafts(),
        open: (cx.e.pending_goals(), mark.known_open()),
        steps: steps(cx.e),
        whole: cx.e.decl.known_arms.whole.get(),
        resting: cx.e.decl.known_arms.resting(),
        kept: crate::unfold_path::kept(),
        kept_late: crate::unfold_path::kept_late(),
        builds: cx.e.decl.builds.borrow().made.len(),
        waits: something_waits(cx),
        autos: autos(cx),
        lambda_rows: cx.e.attempt.lambda_rows.borrow().set(),
        second_tries: cx.e.decl.rewrite_places.borrow().second_tries_left(),
        further: cx.e.decl.further.arm_began(),
        rescued: cx.e.decl.holes_rescued.get(),
        wanted: cx.e.decl.equation_wanted.borrow().clone(),
        identity: cx.identity(),
        asked_rules: cx.e.decl.known_arms.asked_rules.get(),
        met_unjudged: cx.e.decl.further.met_unjudged(),
    }
}

/// The error the arm `at` fails with here, if that is known and its failure
/// is to be undone. The context is as the arm's check would find it.
#[inline(never)]
pub(crate) fn known(cx: &Ctx, at: At, body: &Expr, goal: &Value) -> Option<Diagnostic> {
    let fate = cx.e.decl.known_arms.fate.get();
    if fate == Fate::Kept {
        return None;
    }
    match known_where(cx, at, body, goal, Asked::Arm(fate))? {
        Gave::Error(error) => Some(error),
        Gave::NotPlain(_) => None,
    }
}

/// `f`, which checks `expr` against `goal`, or infers it, and whose error is
/// kept, to be given at once wherever the same is asked again in this attempt at
/// the body (SW-8841).
///
/// Each way of elaborating a call elaborates its arguments again. In
/// `lf (xs.map (x => (…).length))` the lambda is tried where it stands and again
/// after what is expected of the `map`; the `map` with that propagated into it
/// and without; the whole as plain code and run. So with another such call
/// inside it, each level did all below it six times. An `if` in the `else` of an
/// `if` is checked as plain code and run by both.
///
/// The error is given in every way, the last too, where an arm's is only in one
/// that is undone. So the failure must have left nothing but an error: no helper
/// drafted, no other arm's error, no warning. What it noted for the editor is
/// noted again.
///
/// Under code tried as plain calls first, which leaves no helper or open goal if
/// it fails ([`leaving_nothing`]), one that left those is kept too, and given
/// only there; the run that follows checks it in full. Without that each of `n`
/// `if`s above a wrong step, below which a `match` is to be lifted, was three
/// times the work of the next (SW-9449).
#[inline(never)]
pub(crate) fn failing_once<'e, T>(
    cx: &mut Ctx<'e>,
    expr: &Expr,
    goal: Option<&Value>,
    f: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
) -> Result<T> {
    // A run takes the pipe away, and what it began with isn't compared; nor
    // what an argument inside notes of a `_` beside it (`note_compared`).
    if cx.pipe_began.is_some() || !cx.e.decl.holes_watched.borrow().is_empty() {
        return f(cx);
    }
    // Inferring isn't checking against `Prop`.
    let at = (expr.span(), expr.span(), goal.is_none());
    let none = no_goal();
    let goal = goal.unwrap_or(&none);
    if !cx.e.decl.known_arms.failed.borrow().is_empty()
        && let Some(Gave::Error(e)) = known_where(cx, at, expr, goal, Asked::Once)
    {
        return Err(e);
    }
    let start = OnceStart::take(cx);
    match f(cx) {
        Err(e) => Err(keep_once(cx, (at, expr, goal), e, start)),
        ok => ok,
    }
}

/// `expr`, an argument or the last line of a block, checked against `goal`:
/// a call or a `rewrite` [fails once](failing_once) (SW-9341).
///
/// In `step a (step b (step c wrong))` each level has more than one way: its
/// arguments with what is expected propagated into them and without, in place
/// and after the call's type, and with each `_` taken from the arguments after
/// it. Each way checked all the levels below it, which had as many ways each.
///
/// What an argument inside notes of a `_` beside it is of its own call, so the
/// `_`s that the calls around watch ([`Decl::holes_watched`]) are set aside.
#[inline(never)]
pub(crate) fn given_once(cx: &mut Ctx, expr: &Expr, goal: &Value) -> Result<Term> {
    let mut inner = expr;
    while let Expr::Bracketed(e, _) = inner {
        inner = e;
    }
    if !matches!(inner, Expr::App(..) | Expr::Rewrite { .. }) {
        return crate::check::check(cx, expr, goal);
    }
    let watched = cx.e.decl.holes_watched.take();
    let result = failing_once(cx, expr, Some(goal), |cx| {
        crate::check::check(cx, expr, goal)
    });
    cx.e.decl.holes_watched.replace(watched);
    result
}

/// Where [`failing_once`] began, on the heap: nested lambdas stand on its
/// frame.
struct OnceStart {
    snapshot: crate::undo::Snapshot,
    began: Began,
    rows: RowNotes,
}

impl OnceStart {
    #[inline(never)]
    fn take(cx: &Ctx) -> Box<OnceStart> {
        Box::new(OnceStart {
            snapshot: crate::undo::Snapshot::take(cx),
            began: began(cx),
            rows: crate::effects::noted_of_rows(cx.e),
        })
    }
}

/// `error`, kept for [`failing_once`] if it can be.
#[cold]
#[inline(never)]
fn keep_once(
    cx: &mut Ctx,
    (at, expr, goal): (At, &Expr, &Value),
    error: Diagnostic,
    start: Box<OnceStart>,
) -> Diagnostic {
    let OnceStart {
        snapshot,
        began,
        rows,
    } = *start;
    // One that a run may mend is another's there, and one of an ability is of
    // the row around too, which isn't compared.
    if error.kind != Kind::Other
        || error.told_if_run()
        || error.beside().iter().any(Diagnostic::told_if_run)
    {
        crate::retries::note_arm("not kept: it may be another's in another row", at.1);
        return error;
    }
    let (drafted, opened) = (snapshot.drafted_since(cx), snapshot.opened_since(cx));
    let undone = cx.e.decl.known_arms.leaves_nothing.get();
    if drafted && !undone {
        crate::retries::note_arm("not kept: it left a helper to lift", at.1);
        return error;
    }
    if opened && !undone || !snapshot.left_no_others(cx) || !snapshot.warned_nothing(cx) {
        crate::retries::note_arm("not kept: it left more than its error", at.1);
        return error;
    }
    let gave = Gave::Error(error.clone());
    let Some(ended) = ended(cx, (at, Of::Once), &gave, &began) else {
        return error;
    };
    let left = snapshot.left_for_editor(cx);
    snapshot.restore(cx);
    note_left_out(cx, drafted, opened);
    if let Some(left) = &left {
        cx.e.note_left(left);
    }
    (cx.e.decl.builds.borrow_mut().made).extend_from_slice(&ended.built);
    // A body is checked again for these, which another check might add to.
    if crate::effects::noted_of_rows(cx.e) == rows {
        let left = Left {
            drafted,
            opened,
            editor: left,
        };
        keep_ended(cx, (at, Of::Once), expr, goal, gave, (&began, ended, left));
    } else {
        crate::retries::note_arm("not kept: it noted something of a row", at.1);
    }
    error
}

/// What a failure left beside its error.
#[derive(Default)]
struct Left {
    drafted: bool,
    opened: bool,
    editor: Option<Rc<crate::nav::LeftForEditor>>,
}

/// Notes that a failure left helpers, or open goals, which aren't there.
fn note_left_out(cx: &Ctx, drafted: bool, opened: bool) {
    let attempt = &cx.e.attempt;
    for (count, left) in [
        (&attempt.known_drafted, drafted),
        (&attempt.known_open, opened),
    ] {
        count.set(count.get() + u32::from(left));
    }
}

/// `f`, which tries `expr` as plain calls, against `goal` if one is expected,
/// and undoes all it did where `how` says that it is no plain value. That is
/// kept, and given at once wherever the same is asked again in this attempt at
/// the body (SW-7643).
///
/// Whether a call in an open row performs is found by such a try: in
/// `Fail.toResult (() => …)` the function given says it. So a function is
/// checked in the try of its call, in that of each call around that one, and
/// once more when it is run. With another such call in a block inside it, each
/// level did all below it three times, and a right program with five catches
/// inside each other took 40 million steps.
///
/// Only what is tried inside another try is kept: nothing else is asked twice.
/// The run that follows is made in full, so only a try that would fail again
/// is left out.
#[inline(never)]
pub(crate) fn not_plain_once<'e, T>(
    cx: &mut Ctx<'e>,
    expr: &Expr,
    goal: Option<&Value>,
    f: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
    how: impl FnOnce(&T) -> Option<NotPlain>,
) -> Result<std::result::Result<T, NotPlain>> {
    struct Restore<'a>(&'a Cell<usize>, usize);
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            self.0.set(self.1);
        }
    }
    // As for [`failing_once`].
    if cx.pipe_began.is_some() || !cx.e.decl.holes_watched.borrow().is_empty() {
        return f(cx).map(Ok);
    }
    let at = (expr.span(), expr.span(), goal.is_some());
    let none = no_goal();
    let goal = goal.unwrap_or(&none);
    if !cx.e.decl.known_arms.failed.borrow().is_empty()
        && let Some(Gave::NotPlain(known)) = known_where(cx, at, expr, goal, Asked::Plain)
    {
        return Ok(Err(known));
    }
    let tries = &cx.e.decl.known_arms.plain_tries;
    let around = tries.get();
    tries.set(around + 1);
    let _restore = Restore(tries, around);
    if around == 0 {
        return f(cx).map(Ok);
    }
    let start = OnceStart::take(cx);
    let found = f(cx)?;
    if let Some(how) = how(&found) {
        keep_not_plain(cx, (at, expr, goal), how, &start);
    }
    Ok(Ok(found))
}

/// Keeps `how` for [`not_plain_once`] if the try, which is undone, left nothing
/// but what is left again where it is known.
#[inline(never)]
fn keep_not_plain(
    cx: &Ctx,
    (at, expr, goal): (At, &Expr, &Value),
    how: NotPlain,
    start: &OnceStart,
) {
    let OnceStart {
        snapshot,
        began,
        rows,
    } = start;
    if !snapshot.left_only_warnings_and_builds(cx)
        || !snapshot.warned_nothing(cx)
        || crate::effects::noted_of_rows(cx.e) != *rows
    {
        return crate::retries::note_arm("not kept: the plain try left something", at.1);
    }
    let gave = Gave::NotPlain(how);
    if let Some(ended) = ended(cx, (at, Of::Plain), &gave, began) {
        let left = Left::default();
        keep_ended(cx, (at, Of::Plain), expr, goal, gave, (began, ended, left));
    }
}

/// [`crate::effects::noted_of_rows`].
type RowNotes = (usize, Option<Vec<crate::effects::RowSeed>>);

/// `error`, given again here: if no run can avoid it ([`crate::unavoidable`]),
/// that holds from here on, with all that is solved by now.
fn again_here(cx: &Ctx, error: Diagnostic) -> Diagnostic {
    match error.unavoidable() {
        Some(needs) if needs.levels <= cx.level() => {
            let number = &cx.e.decl.further.receivers;
            number.set(number.get() + 1);
            error.with_unavoidable(Unavoidable {
                solutions: cx.e.attempt.mark().trail(),
                receiver: number.get(),
                ..needs
            })
        }
        _ => error,
    }
}

/// What stands for the goal of code that nothing is expected of.
fn no_goal() -> Value {
    Value::Sort(stitchwort_core::Sort::Prop)
}

/// Who asks what is known of a check.
#[derive(Clone, Copy)]
enum Asked {
    /// [`known`], where a failure has this fate.
    Arm(Fate),
    /// [`failing_once`].
    Once,
    /// [`not_plain_once`].
    Plain,
}

impl Asked {
    fn of(self) -> Of {
        match self {
            Asked::Arm(_) => Of::Arm,
            Asked::Once => Of::Once,
            Asked::Plain => Of::Plain,
        }
    }
}

/// [`known`], and the same for [`failing_once`] and [`not_plain_once`].
fn known_where(cx: &Ctx, at: At, body: &Expr, goal: &Value, asked: Asked) -> Option<Gave> {
    let arms = &cx.e.decl.known_arms;
    let unfold_path = crate::unfold_path::searches();
    let second_tries = cx.e.decl.rewrite_places.borrow().second_tries_left();
    let here = |arm: &FailedArm| {
        arm.at == at
            && arm.of == asked.of()
            && (arm.of != Of::Once || arms.leaves_nothing.get() || !arm.drafted && !arm.opened)
            && arm.second_tries >= second_tries
            && arm.wanted.before == *cx.e.decl.equation_wanted.borrow()
            && arm.same_searches(unfold_path)
            && match asked {
                Asked::Once | Asked::Plain | Asked::Arm(Fate::Undone) => true,
                // That many only grow.
                Asked::Arm(Fate::UndoneIfUnfolded(before)) => {
                    crate::unfold_path::kept() + arm.kept > before
                }
                Asked::Arm(Fate::Kept) => false,
            }
    };
    let largest = (arms.failed.borrow().iter())
        .filter(|arm| here(arm))
        .map(|arm| arm.question.nodes())
        .max()?;
    if something_waits(cx) {
        return None;
    }
    let waiting = waiting_autos(cx, &autos(cx))?;
    let around = around(cx, (goal, asked.of()))?;
    // One larger than all of those is none of them.
    let most = largest.max(QUESTION_NODES);
    let question = match asked {
        Asked::Arm(_) => crate::cases_failed::question_of(cx, goal, most)?,
        Asked::Once | Asked::Plain => crate::cases_failed::open_question_of(cx, goal, most)?,
    };
    let mut question = question;
    let around = around.numbered_as(cx, &mut question)?;
    let body = format!("{body:?}");
    let failed = arms.failed.borrow();
    // The goals compared, many arms having the same one.
    let mut goals: Vec<(*const Term, bool)> = Vec::new();
    let arm = (failed.iter()).find(|arm| {
        here(arm)
            && arm.body == body
            && arm.by_rules(&around.modes)
            && arm.around.same_context(&around)
            && arm.question.same_variables(&question)
            && same_waiting(&arm.waiting, &waiting)
            && (arm.numbers.as_ref())
                .is_none_or(|numbers| question.unknowns().eq(numbers.iter().copied()))
            && {
                let goal = arm.question.goal();
                let known = goals.iter().find(|(at, _)| *at == goal);
                known.map(|(_, same)| *same).unwrap_or_else(|| {
                    let same = arm.question.same_goal(&question);
                    goals.push((goal, same));
                    same
                })
            }
    })?;
    for _ in 0..arm.kept {
        crate::unfold_path::note_kept();
    }
    crate::unfold_path::repeat_late(arm.kept_late);
    cx.e.decl.further.repeat(&arm.further);
    let rescued = &cx.e.decl.holes_rescued;
    rescued.set(rescued.get() + arm.rescued);
    if arm.differs {
        cx.e.decl.proposition_differs.set(true);
    }
    (cx.e.decl.equation_wanted.borrow_mut()).clone_from(&arm.wanted.after);
    if arm.put_off {
        LambdaWaits::put_off(&cx.e.decl.lambda_waits);
    }
    if arm.proof_put_off {
        LambdaWaits::put_off(&cx.e.decl.proof_waits);
    }
    if arm.retry_skipped {
        cx.e.decl.holes_retry_skipped.set(true);
    }
    (cx.e.decl.rewrite_places.borrow_mut()).use_second_tries(arm.second_tries_used);
    (arms.saved).set(arms.saved.get().saturating_add(arm.steps.min(MOST_STEPS)));
    arms.take_whole(arm.whole);
    for (resting, took) in arms.resting.iter().zip(arm.resting) {
        resting.set(resting.get().saturating_add(took));
    }
    note_left_out(cx, arm.drafted, arm.opened);
    if let Some(left) = &arm.left {
        cx.e.note_left(left);
    }
    if let Some(rows) = &arm.rows {
        cx.e.attempt.lambda_rows.borrow_mut().leave(rows);
    }
    (cx.e.decl.builds.borrow_mut().made).extend_from_slice(&arm.built);
    let asked = arms.asked_rules.get();
    arms.asked_rules.set(AskedRules {
        settled: asked.settled + arm.asked_rules.settled,
        planned: asked.planned + arm.asked_rules.planned,
    });
    Some(match arm.gave.clone() {
        Gave::NotPlain(how) => {
            crate::metrics::collect("arm: known to be no plain value");
            crate::retries::note_arm("known to be no plain value", at.1);
            Gave::NotPlain(how)
        }
        Gave::Error(error) => {
            crate::metrics::collect("arm: known to fail");
            crate::retries::note_arm("known to fail", at.1);
            Gave::Error(match arm.of {
                Of::Once => again_here(cx, error),
                _ => error,
            })
        }
    })
}

/// Keeps that the arm `at` failed with `error`, if the same check would be
/// known to fail again ([the module](self)). The context is as the arm's
/// check found it.
#[inline(never)]
pub(crate) fn keep(cx: &Ctx, at: At, body: &Expr, goal: &Value, error: &Diagnostic, began: &Began) {
    let gave = Gave::Error(error.clone());
    if let Some(ended) = ended(cx, (at, Of::Arm), &gave, began) {
        let left = Left {
            drafted: cx.e.attempt.drafted() != began.drafts,
            opened: (cx.e.pending_goals(), cx.e.attempt.known_open.get()) != began.open,
            editor: None,
        };
        keep_ended(cx, (at, Of::Arm), body, goal, gave, (began, ended, left));
    }
}

/// What the check of an arm that has failed did, before it is undone.
pub(crate) struct Ended {
    steps: u64,
    further: crate::further::ArmNotes,
    kept: u64,
    kept_late: u64,
    second_tries_used: usize,
    whole: u64,
    resting: [u64; POOLS],
    put_off: bool,
    /// The same of a proof ([`Decl::proof_waits`]).
    proof_put_off: bool,
    /// Whether a retry was left to the code around it
    /// ([`Decl::holes_retry_skipped`]).
    retry_skipped: bool,
    rescued: u64,
    differs: bool,
    wanted: Wanted,
    /// The unknowns from outside that it solved.
    solved: Vec<usize>,
    /// What it noted of lambdas' rows, if it noted any or was a [plain
    /// try](Of::Plain).
    rows: Option<crate::effects::LambdaRowsLeft>,
    built: Vec<(Span, String)>,
    asked_rules: AskedRules,
}

fn ended(cx: &Ctx, (at, of): (At, Of), gave: &Gave, began: &Began) -> Option<Ended> {
    let once = of != Of::Arm;
    let worth = if once {
        ONCE_WORTH_KEEPING
    } else {
        WORTH_KEEPING
    };
    let steps = steps(cx.e).saturating_sub(began.steps);
    let stops = matches!(gave, Gave::Error(error)
        if crate::undo::fatal(error) || error.kind == Kind::OpenGoal);
    if steps < worth || stops {
        if once {
            crate::retries::note_arm("not kept: it took few steps, or stops the check", at.1);
        }
        return None;
    }
    // Whatever the error says; and a check of its own may go on after it
    // (`Budget::go_on_after_frames`).
    if cx.g().machine.budget.exhausted().is_some() {
        return None;
    }
    let not_kept = |why: &str| {
        crate::retries::note_arm(why, at.1);
        None
    };
    if began.waits {
        return not_kept("not kept: a check outside it waits");
    }
    // Set, it only has the code around tried again, so it can be again.
    let retry_skipped = cx.e.decl.holes_retry_skipped.get();
    let lambda_rows = cx.e.attempt.lambda_rows.borrow();
    let changed = lambda_rows.set().changes != began.lambda_rows.changes;
    let rows = if changed || of == Of::Plain {
        let Some(rows) = lambda_rows.left_since(began.lambda_rows) else {
            return not_kept("not kept: it noted a row that is another the next time");
        };
        Some(rows)
    } else {
        None
    };
    if let Some(note) = left_a_note(cx, began) {
        return not_kept(note);
    }
    if retry_skipped && !once {
        return not_kept("not kept: it left a retry to the code around it");
    }
    let wanted = Wanted {
        before: began.wanted.clone(),
        after: cx.e.decl.equation_wanted.borrow().clone(),
    };
    let Some(further) = cx.e.decl.further.arm_notes(began.further) else {
        return not_kept("not kept: a further try in it ran out of steps");
    };
    let solved = solved_from_outside(cx, began);
    if !solved.is_empty() && !once {
        return not_kept("not kept: it solved an unknown from outside");
    }
    let resting = cx.e.decl.known_arms.resting();
    Some(Ended {
        steps,
        further,
        kept: crate::unfold_path::kept() - began.kept,
        kept_late: crate::unfold_path::kept_late() - began.kept_late,
        second_tries_used: (began.second_tries)
            .saturating_sub(cx.e.decl.rewrite_places.borrow().second_tries_left()),
        whole: (cx.e.decl.known_arms.whole.get()).saturating_sub(began.whole),
        resting: std::array::from_fn(|pool| resting[pool].saturating_sub(began.resting[pool])),
        put_off: cx.e.decl.lambda_waits.get() == LambdaWaits::Used,
        proof_put_off: cx.e.decl.proof_waits.get() == LambdaWaits::Used,
        retry_skipped,
        solved,
        rescued: cx.e.decl.holes_rescued.get() - began.rescued,
        differs: cx.e.decl.proposition_differs.get(),
        wanted,
        rows,
        built: (cx.e.decl.builds.borrow().made.get(began.builds..))
            .unwrap_or_default()
            .to_vec(),
        asked_rules: (cx.e.decl.known_arms.asked_rules.get()).since(began.asked_rules),
    })
}

fn keep_ended(
    cx: &Ctx,
    (at, of): (At, Of),
    body: &Expr,
    goal: &Value,
    gave: Gave,
    (began, ended, left): (&Began, Ended, Left),
) {
    let not_kept = |why: &str| crate::retries::note_arm(why, at.1);
    // The check left the context changed.
    if began.identity != cx.identity() {
        return not_kept("not kept: its context changed");
    }
    let Ended {
        steps,
        further,
        kept,
        kept_late,
        second_tries_used,
        whole,
        resting,
        put_off,
        proof_put_off,
        retry_skipped,
        solved,
        rescued,
        differs,
        wanted,
        rows,
        built,
        asked_rules,
    } = ended;
    // Before the context, whose solved terms are written out whole.
    let Some(waiting) = waiting_autos(cx, &began.autos) else {
        return not_kept("not kept: an automatic argument can't be compared");
    };
    let Some(around) = around(cx, (goal, of)) else {
        return not_kept("not kept: its context can't be compared");
    };
    // Reading it takes about two steps a node: no more than the arm's check.
    let most = (steps / 2).clamp(QUESTION_NODES, LARGEST);
    let question = match of {
        Of::Arm => crate::cases_failed::question_of(cx, goal, most),
        Of::Once | Of::Plain => crate::cases_failed::open_question_of(cx, goal, most),
    };
    let Some(mut question) = question else {
        return not_kept("not kept: its goal or hypotheses can't be compared");
    };
    let Some(around) = around.numbered_as(cx, &mut question) else {
        return not_kept("not kept: its context has an unknown that can't be compared");
    };
    let numbers = matches!(&gave, Gave::Error(error)
        if error.shows_unknown() || error.has_parameters_unknown())
    .then(|| question.unknowns().collect());
    // Those in the question are undone, and another check would solve its own.
    if !solved
        .iter()
        .all(|m| question.unknowns().any(|unknown| unknown == *m))
    {
        return not_kept("not kept: it solved an unknown from outside");
    }
    (cx.e.decl.known_arms.failed.borrow().iter()).any(|old| question.share_goal(&old.question));
    let body = format!("{body:?}");
    let unfold_path = crate::unfold_path::searches();
    let arm = FailedArm {
        at,
        of,
        body,
        unfold_path,
        kept,
        kept_late,
        second_tries: began.second_tries,
        second_tries_used,
        steps,
        whole,
        resting,
        question,
        around,
        waiting,
        further,
        put_off,
        proof_put_off,
        retry_skipped,
        rescued,
        differs,
        wanted,
        gave,
        numbers,
        drafted: left.drafted,
        opened: left.opened,
        left: left.editor,
        rows,
        built,
        asked_rules,
        met_unjudged: began.met_unjudged,
    };
    let mut failed = cx.e.decl.known_arms.failed.borrow_mut();
    // Checked in full again, on the last way.
    failed.retain(|old| !old.same(&arm));
    if failed.len() == MOST_KEPT {
        failed.remove(0);
    }
    failed.push(arm);
    while failed.len() > 1 && held(&failed) > MOST_HELD {
        failed.remove(0);
    }
}

/// How many nodes the questions of `arms` hold ([`MOST_HELD`]).
fn held(arms: &[FailedArm]) -> u64 {
    held_by((arms.iter()).flat_map(|arm| {
        std::iter::once(&arm.question).chain(arm.waiting.iter().map(|(.., question)| question))
    }))
}

fn held_by<'q>(questions: impl Iterator<Item = &'q Question>) -> u64 {
    let mut goals = HashSet::default();
    questions
        .map(|question| match goals.insert(question.goal()) {
            true => question.nodes(),
            false => question.nodes() - question.goal_nodes(),
        })
        .sum()
}

/// The unknowns made before the check that it solved: read back now, its goal
/// and hypotheses may have them solved where they hadn't.
fn solved_from_outside(cx: &Ctx, began: &Began) -> Vec<usize> {
    let trail = cx.e.attempt.store.meta_trail.borrow();
    (trail.get(began.trail..).unwrap_or_default().iter())
        .map(|(m, _)| *m)
        .filter(|m| *m < began.metas)
        .collect()
}

/// Whether the check left something that the code around it reads after a
/// failure, and that isn't taken back with it, but for its notes on lambdas'
/// rows ([`ended`]).
fn left_a_note(cx: &Ctx, began: &Began) -> Option<&'static str> {
    let decl = &cx.e.decl;
    if decl.failed_mentioned.get() {
        Some("not kept: a definition that failed is mentioned")
    } else if !decl.stuck_on_goal.borrow().is_empty() {
        Some("not kept: a term is stuck on an open goal")
    } else if decl.builds.borrow().made.len() < began.builds {
        Some("not kept: a test fact built before it is taken back")
    } else if cx.e.attempt.held_if_step.get() {
        Some("not kept: it left an `if` for the code around it")
    } else {
        None
    }
}

/// Whether something made outside the arm is still to be settled, which its
/// check could come to: all but automatic arguments, which are compared
/// ([`waiting_autos`]).
fn something_waits(cx: &Ctx) -> bool {
    let attempt = &cx.e.attempt;
    !attempt.row_constraints.borrow().is_empty()
        || !attempt.awaiting_helpers.borrow().is_empty()
        || crate::queue::waiting_since(cx, 0)
}

/// Whether every unknown so far is solved and nothing waits, so that what is
/// checked now can't change how anything else is, nor be changed by it. One
/// that stands for a `match` whose helper is still to be made counts as solved:
/// comparing never solves it.
pub(crate) fn nothing_open(cx: &Ctx) -> bool {
    let store = cx.metas();
    !something_waits(cx)
        && cx.e.attempt.obligations.borrow().is_empty()
        && (0..store.metas.borrow().len())
            .all(|m| cx.g().meta_solution(m).is_some() || store.frozen_metas.borrow().contains(&m))
}

/// The unknowns of the automatic arguments still to be proved, in order, but
/// no more than the first [`MOST_WAITING`] and one: an arm isn't kept with as
/// many outside it, and one of many cases may be checked while hundreds wait.
fn autos(cx: &Ctx) -> Vec<usize> {
    (cx.e.attempt.obligations.borrow().iter())
        .take(MOST_WAITING + 1)
        .map(|ob| {
            let mut head = ob.meta.strip_loc();
            while let Term::App(f, ..) = head {
                head = f.strip_loc();
            }
            match head {
                Term::Meta(m) => *m,
                _ => usize::MAX,
            }
        })
        .collect()
}

/// An automatic argument asked for outside the arm, still to be proved:
/// where, whether its unknown is solved, and its goal in its context. The
/// arm's check may search for it, as where a helper is lifted.
type WaitingAuto = (Span, bool, Question);

/// The automatic arguments that waited as the arm's check began, of which
/// `outside` are the unknowns; `None` if one can't be compared with another.
fn waiting_autos(cx: &Ctx, outside: &[usize]) -> Option<Vec<WaitingAuto>> {
    if outside.is_empty() {
        return Some(Vec::new());
    }
    if outside.len() > MOST_WAITING || !autos(cx).starts_with(outside) {
        return None;
    }
    let waiting = cx.e.attempt.obligations.borrow()[..outside.len()].to_vec();
    (waiting.iter().zip(outside))
        .map(|(ob, m)| {
            if ob.beside.is_some() || *m == usize::MAX {
                return None;
            }
            let question = crate::cases_failed::question(&ob.context(cx.e), &ob.goal)?;
            Some((ob.span, cx.g().meta_solution(*m).is_some(), question))
        })
        .collect()
}

fn same_waiting(a: &[WaitingAuto], b: &[WaitingAuto]) -> bool {
    a.len() == b.len() && (a.iter().zip(b)).all(|(a, b)| (a.0, a.1) == (b.0, b.1) && a.2.same(&b.2))
}

/// What a tactic's search in `goal` reads besides it and the variables' types
/// and values; `None` too where something waits that it might come to.
pub(crate) fn around_tactic(cx: &Ctx, goal: &Value) -> Option<Around> {
    let waits = something_waits(cx) || !cx.e.attempt.obligations.borrow().is_empty();
    match waits {
        true => None,
        false => around(cx, (goal, Of::Arm)),
    }
}

/// What an arm's check reads besides its goal and the variables' types and
/// values.
pub(crate) struct Around {
    modes: Modes,
    /// By variable: its type as written, for dot notation, and how it was
    /// bound.
    written: Vec<Option<(Term, Vec<Term>)>>,
    kinds: Vec<Icit>,
    order: Vec<usize>,
    /// [`Ctx::guard_facts`]: the facts of the tests around it (an `if`'s, an
    /// `&&`'s left side), which its open goals and their errors list.
    guard_facts: Vec<usize>,
    /// [`Ctx::scrutinees`], [`Ctx::unread_scrutinees`], then
    /// [`Ctx::uncomputed_scrutinees`].
    scrutinees: [Vec<Scrutinee>; 3],
    /// [`Ctx::stated`].
    stated: Vec<(Term, [usize; 3])>,
    /// Display names, which errors show.
    names: Vec<Name>,
    scope: Vec<(String, usize)>,
    /// Which variables a `let` bound: a tactic leaves those alone. The type and
    /// the value it gave are in the question, but for a proof's value.
    lets: Vec<bool>,
    /// The statement as written, which errors show.
    goal: Option<(usize, Rc<Term>)>,
    statement: Option<Rc<Statement>>,
    tree_start: usize,
    /// [`Ctx::silent`] and what is around it: a note on an error is about one.
    silent: Vec<crate::silent::Said>,
    /// If there is one, [`crate::silent::mentioned_by_lets`].
    through_lets: Vec<Vec<usize>>,
    partial_helpers: Vec<(usize, Span)>,
    /// What is sure of an error, by [`Ctx::signed`].
    signed: Vec<(usize, SignedBy)>,
    /// The facts of `guard_facts` as written.
    guard_written: Vec<(usize, Term)>,
    /// [`Ctx::named_condition`] and [`Ctx::statement_arms`].
    named_condition: bool,
    statement_arms: bool,
    /// [`crate::effects::RowAround::read`]: it decides whether an error waits
    /// for the run. A lambda kept by itself sees nothing of it, as its body is in
    /// a row of its own ([`Ctx::in_lambda`]).
    row: Option<(Vec<usize>, bool)>,
    /// Where an error is that says nothing of where.
    span: Span,
    /// Whether any of its terms has an unknown in it.
    open: bool,
    /// The definitions in its terms that were made since the declaration's check
    /// began: another may have the number of one that is undone.
    made: Vec<Made>,
}

/// A definition made while the declaration is checked, by what no other has.
struct Made {
    id: stitchwort_core::DefId,
    /// Allocated when it was made, and held here, so that none made later has it
    /// at the same address.
    path: stitchwort_core::Name,
    defined: bool,
    body: Option<Rc<Term>>,
}

impl Made {
    fn read(cx: &Ctx, id: stitchwort_core::DefId) -> Made {
        let def = cx.e.kernel.def(id);
        Made {
            id,
            path: def.path().clone(),
            defined: def.defined(),
            body: def.computing_body().cloned(),
        }
    }

    fn same(&self, other: &Made) -> bool {
        let same_body = match (&self.body, &other.body) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        (self.id, self.defined) == (other.id, other.defined)
            && Rc::ptr_eq(&self.path, &other.path)
            && same_body
    }
}

/// An entry of [`Ctx::scrutinees`].
type Scrutinee = (usize, Term, Span, usize, Option<usize>);

impl Around {
    /// With the unknowns in its terms numbered as in `question`, where they are
    /// compared; `None` if one can't be.
    fn numbered_as(mut self, cx: &Ctx, question: &mut Question) -> Option<Around> {
        if !self.open {
            return Some(self);
        }
        let mut unknowns: Vec<usize> = question.unknowns().collect();
        let types = (self.written.iter_mut().flatten())
            .flat_map(|(ty, values)| std::iter::once(ty).chain(values));
        let terms = types
            .chain(self.scrutinees.iter_mut().flatten().map(|s| &mut s.1))
            .chain(self.stated.iter_mut().map(|(term, _)| term))
            .chain(self.silent.iter_mut().filter_map(|said| said.shown_mut()))
            .chain(self.guard_written.iter_mut().map(|(_, term)| term));
        for term in terms {
            let Some(numbered) = crate::cases_failed::numbered(term, &mut unknowns) else {
                crate::retries::note_arm("its context has an unknown in a case tree", self.span);
                return None;
            };
            *term = numbered;
        }
        question.has_also(cx, &unknowns)?;
        Some(self)
    }

    pub(crate) fn same(&self, other: &Around) -> bool {
        self.modes == other.modes && self.same_context(other)
    }

    /// [`Around::same`], but for the rules in force.
    fn same_context(&self, other: &Around) -> bool {
        let same_term = stitchwort_core::value::same_term;
        let same_terms = |a: &[Term], b: &[Term]| {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_term(a, b))
        };
        let same_scrutinees = |a: &[Scrutinee], b: &[Scrutinee]| {
            a.len() == b.len()
                && (a.iter().zip(b)).all(|(a, b)| {
                    (a.0, a.2, a.3, a.4) == (b.0, b.2, b.3, b.4) && same_term(&a.1, &b.1)
                })
        };
        self.span == other.span
            && self.row == other.row
            && (self.named_condition, self.statement_arms, self.tree_start)
                == (
                    other.named_condition,
                    other.statement_arms,
                    other.tree_start,
                )
            && self.lets == other.lets
            && self.scope == other.scope
            && self.names == other.names
            && self.partial_helpers == other.partial_helpers
            && self.signed == other.signed
            && match (&self.goal, &other.goal) {
                (None, None) => true,
                (Some((n, a)), Some((m, b))) => n == m && (Rc::ptr_eq(a, b) || same_term(a, b)),
                _ => false,
            }
            && match (&self.statement, &other.statement) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b) || a.same(b),
                _ => false,
            }
            && self.through_lets == other.through_lets
            && self.made.len() == other.made.len()
            && (self.made.iter().zip(&other.made)).all(|(a, b)| a.same(b))
            && self.silent.len() == other.silent.len()
            && (self.silent.iter().zip(&other.silent)).all(|(a, b)| a.same(b))
            && self.guard_written.len() == other.guard_written.len()
            && (self.guard_written.iter().zip(&other.guard_written))
                .all(|(a, b)| a.0 == b.0 && same_term(&a.1, &b.1))
            && self.kinds == other.kinds
            && self.order == other.order
            && self.guard_facts == other.guard_facts
            && self.written.len() == other.written.len()
            && (self.written.iter().zip(&other.written)).all(|pair| match pair {
                (None, None) => true,
                (Some((a, xs)), Some((b, ys))) => same_term(a, b) && same_terms(xs, ys),
                _ => false,
            })
            && (self.scrutinees.iter().zip(&other.scrutinees)).all(|(a, b)| same_scrutinees(a, b))
            && self.stated.len() == other.stated.len()
            && (self.stated.iter().zip(&other.stated))
                .all(|(a, b)| a.1 == b.1 && same_term(&a.0, &b.0))
    }
}

/// `None` where that can't be told from what another check would read. It is of
/// a check `of` this against `goal`.
fn around(cx: &Ctx, (goal, of): (&Value, Of)) -> Option<Around> {
    let ReadByChecks {
        names,
        written,
        scope,
        kinds,
        lets,
        goal: stated_goal,
        order,
        tree_start,
        scrutinees,
        stated,
        silent,
        named_condition,
        guard_facts,
        partial_helpers,
        signed,
        guard_written,
        statement,
        statement_arms,
        row_around,
        span,
    } = cx.read_by_checks()?;
    let defs = cx.e.decl.failed_cases.borrow().defs;
    // With the solutions of its unknowns in it: these terms are kept as they
    // were elaborated, `a > b` with the unknown for its type that comparing
    // `a` has solved since. `level`: the variables in scope where it stands.
    // Those that nothing has solved stay in it, where the question may have some
    // too ([`Around::numbered_as`]): below `let (a, b) := lemma .value h`, the
    // types of `a` and `b` as written have the `.value` still unknown (SW-9405).
    let may_be_open = of != Of::Arm;
    let open = Cell::new(false);
    let made = RefCell::new(BTreeMap::new());
    let lasting = |t: &Term, level: usize| {
        let lasts = |t: &Term| crate::cases_failed::lasts(t, defs).0;
        if lasts(t) {
            return Some(t.clone());
        }
        let solved = crate::cases_failed::aside(cx, || {
            match crate::unify::zonk_in(&cx.u(), level, t, &|_| may_be_open, &[]) {
                Ok(t) => Ok(Some(t)),
                Err(crate::unify::ZonkError::Unsolved(_)) => Ok(None),
                Err(crate::unify::ZonkError::Resource(e)) => Err(e.into()),
            }
        })?;
        if !lasts(&solved) {
            for (part, _) in solved.subterms() {
                match part {
                    Term::Meta(_) if !may_be_open => return None,
                    Term::Meta(_) => open.set(true),
                    Term::Def(id) if id.0 >= defs => {
                        made.borrow_mut().insert(id.0, Made::read(cx, *id));
                    }
                    _ => {}
                }
            }
        }
        Some(solved)
    };
    let written = (written.iter().enumerate())
        .map(|(l, w)| match w {
            None => Some(None),
            Some(crate::dot::Written::Here(t)) => Some(Some((lasting(t, l)?, Vec::new()))),
            Some(crate::dot::Written::With(t, env)) => {
                let values = (env.iter().rev().enumerate())
                    // One the type doesn't mention may be a placeholder,
                    // which can't be read back.
                    .filter(|(ix, _)| t.mentions(*ix))
                    .map(|(_, v)| {
                        let value = crate::cases_failed::aside(cx, || {
                            Ok(quote_folded_at_most(
                                &cx.g(),
                                cx.level(),
                                v,
                                QUESTION_NODES,
                            )?)
                        })?;
                        lasting(&value, cx.level())
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(Some((lasting(t, env.len())?, values)))
            }
        })
        .collect::<Option<Vec<_>>>()?;
    let all_lasting = |of: &[Scrutinee]| {
        (of.iter())
            .map(|(base, t, at, level, equation)| {
                Some((*base, lasting(t, *base)?, *at, *level, *equation))
            })
            .collect::<Option<Vec<_>>>()
    };
    let stated = (stated.iter())
        .map(|s| Some((lasting(&s.prop, s.base)?, [s.base, s.matched, s.equation])))
        .collect::<Option<Vec<_>>>()?;
    Some(Around {
        modes: modes(cx)?,
        written,
        kinds: kinds.to_vec(),
        order: order.to_vec(),
        guard_facts: guard_facts.to_vec(),
        scrutinees: [
            all_lasting(scrutinees[0])?,
            all_lasting(scrutinees[1])?,
            all_lasting(scrutinees[2])?,
        ],
        stated,
        names: names.to_vec(),
        scope: scope.to_vec(),
        lets: lets.iter().map(Option::is_some).collect(),
        goal: stated_goal.clone(),
        statement: statement.clone(),
        tree_start,
        silent: match silent {
            None => Vec::new(),
            Some(silent) => silent.said(&lasting)?,
        },
        through_lets: match silent {
            None => Vec::new(),
            Some(_) => crate::silent::mentioned_by_lets(cx),
        },
        partial_helpers: partial_helpers.to_vec(),
        signed: signed.iter().map(|(l, s)| (*l, s.by())).collect(),
        guard_written: (guard_written.iter())
            .map(|(l, t)| Some((*l, lasting(t, *l)?)))
            .collect::<Option<_>>()?,
        named_condition,
        statement_arms,
        row: match goal {
            Value::Pi(..) if of == Of::Once => None,
            _ => row_around,
        },
        span,
        open: open.get(),
        made: made.into_inner().into_values().collect(),
    })
}

/// Where [`Decl::variable_propagation`] and [`Decl::settling`] are in
/// [`Modes::switches`].
const VARIABLES: usize = 0;
const SETTLING: usize = 11;

/// The rules in force: the switches that a guard sets around one way of
/// elaborating something, and those of the context.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Modes {
    counts: [usize; 14],
    /// [`Decl::holes_by_arguments`].
    holes_by_arguments: usize,
    switches: [bool; 25],
    holes_retry: HolesRetry,
    check: crate::further::Check,
    /// Expressions, by address: one of the arm's own is still allocated, and
    /// any other is met by no check inside it.
    not_coerced: Vec<usize>,
    guard_refined: Vec<Span>,
    guards: (Vec<(usize, usize)>, Vec<usize>),
    /// The definition with `decreasing` whose body this is.
    decreasing: Option<stitchwort_core::DefId>,
}

/// `None` in the declarations whose bodies keep more state than is compared
/// here. Every field of [`Decl`] is named, so that a new one is looked at:
/// is it a rule that an arm's check goes by (compared here), or something it
/// leaves for the code around it to read ([`left_a_note`])?
pub(crate) fn modes(cx: &Ctx) -> Option<Modes> {
    let Decl {
        // The rules.
        no_propagation,
        no_hole_propagation,
        no_variable_propagation,
        variable_propagation,
        settle_propositions,
        no_argument_propagation,
        no_holding,
        holes_by_arguments,
        holes_retry,
        holds_put_off,
        checked_again,
        pipes_as_calls,
        own_calls_in_rows,
        own_calls_in_names,
        in_place_trial,
        lambda_waits,
        proof_waits,
        proof_depth,
        bare_rows_pure,
        unjudged_pure,
        late_literals,
        condition,
        not_coerced,
        settling,
        in_hint_trial,
        in_arm_probe,
        no_quantified_tests,
        in_left_out_trial,
        total_rows_only,
        guard_refined,
        unrefined_guards,
        guard_no_retry,
        plain_bool_ifs,
        plain_bool_guards,
        errors_only,
        coverage_only,
        only_tested,
        // Which check this is, since a tactic that fails in the first may
        // find a proof in the second. An attempt at a body starts with no
        // arms known, so its second check does; but those in a statement are
        // still there. The notes and the steps are no rules: they are left
        // and counted again where an arm is known to fail
        // ([`FailedArm::further`], [`steps`]). Whether a further try has
        // succeeded was set when the arm was checked.
        further,
        // The measure is made once, before the first attempt at the body. That
        // the body calls the definition, for `L-DECREASING-UNUSED`, is never
        // taken back: the check that failed has noted it (SW-9382).
        decreasing,
        // Kept only while these are empty. A check leaves notes in a
        // `recursion` that it can take back.
        recursion,
        hole_log,
        search_rows,
        // Set only with `in_hint_trial`, the same all through the trial.
        unlisted: _,
        // Left by a failure for what is around it (`left_a_note`).
        failed_mentioned: _,
        stuck_on_goal: _,
        equation_wanted: _,
        holes_retry_skipped: _,
        // Counted again where an arm is known to fail
        // ([`FailedArm::rescued`]).
        holes_rescued: _,
        builds: _,
        // The same all through an attempt at a body, or only added to by it:
        // the first check of the arm has added what another would.
        header_literals: _,
        header_rows: _,
        bool_statement: _,
        bool_result_hints: _,
        variable_plans: _,
        proposition_waited: _,
        proposition_differs: _,
        settled: _,
        arguments_at: _,
        row_seeds: _,
        moved_open: _,
        // The same all through an attempt at a body.
        outer_rows: _,
        settle_off: _,
        // Only a message reads it.
        let_rows: _,
        given_props: _,
        row_joins: _,
        preadmitted: _,
        owner: _,
        body_type: _,
        signature_matches: _,
        owner_unfolding: _,
        owner_helpers: _,
        local_helpers: _,
        in_instance_signature: _,
        generating_unsealed: _,
        declaring_type: _,
        // The same for an arm each time: where its own tactics' `then`s are.
        then_body: _,
        running_afresh,
        failed_part: _,
        auto_equation: _,
        auto_equation_failed: _,
        if_retry_failed: _,
        wanted_equation: _,
        failed_cases: _,
        // The same all through an attempt at a body, but for the `cases` that
        // ran out: the first check of the arm has noted those in it.
        cases_followed: _,
        // Likewise, of what is only noted.
        last_check: _,
        // Only a message reads it.
        said_where: _,
        both_branches: _,
        closed_arms: _,
        case_lines: _,
        failed_instance: _,
        type_names: _,
        performs_memo: _,
        context_mentions: _,
        // How many second tries are left is compared apart
        // ([`FailedArm::second_tries`]); its notes are each about one
        // `rewrite`'s own rules.
        rewrite_places: _,
        // About the application or the `match` around the arm, not what is
        // inside it.
        holes_watched: _,
        app_expected: _,
        call_checked: _,
        conjunction: _,
        failed_arms: _,
        made_up_types: _,
        guard_nodes: _,
        // Whether the other arms are looked at after one that ran out, which
        // isn't kept.
        recomputing_leaves: _,
        arounds: _,
        read_backs: _,
        // Set and taken by one `match`, as it fails or is made again.
        unfound: _,
        laws_kept: _,
        laws_first: _,
        // For messages, warnings, the editor and what is made once the
        // declaration has checked.
        written_expected: _,
        sides_capture: _,
        arm_reach: _,
        step_lines: _,
        pending_run_bodies: _,
        run_twins: _,
        run_seeds: _,
        leaf_log: _,
        arm_probe: _,
        local_asts: _,
        computed_matches: _,
        repeat_arms: _,
        matches_shown: _,
        matches_waiting: _,
        locals_waiting: _,
        char_patterns: _,
        byte_patterns: _,
        text_spans: _,
        text_fallbacks: _,
        text_fixed_vars: _,
        text_fixed_uses: _,
        keep_arms: _,
        kept_by_a_check: _,
        ne_ascii: _,
        taken_proofs: _,
        known_arms: _,
    } = &cx.e.decl;
    if recursion.is_some() || hole_log.borrow().is_some() || search_rows.borrow().is_some() {
        return None;
    }
    Some(Modes {
        counts: [
            no_propagation.get(),
            no_hole_propagation.get(),
            no_variable_propagation.get(),
            no_argument_propagation.get(),
            no_holding.get(),
            in_place_trial.get(),
            proof_depth.get(),
            late_literals.get(),
            condition.get(),
            unrefined_guards.get(),
            guard_no_retry.get(),
            plain_bool_ifs.get(),
            plain_bool_guards.get(),
            only_tested.get(),
        ],
        holes_by_arguments: holes_by_arguments.get(),
        switches: [
            variable_propagation.get(),
            settle_propositions.get(),
            holds_put_off.get(),
            matches!(lambda_waits.get(), LambdaWaits::Allowed | LambdaWaits::Used),
            matches!(proof_waits.get(), LambdaWaits::Allowed | LambdaWaits::Used),
            checked_again.get(),
            pipes_as_calls.get(),
            own_calls_in_rows.get(),
            own_calls_in_names.get(),
            bare_rows_pure.get(),
            unjudged_pure.get(),
            settling.get(),
            in_hint_trial.get(),
            in_arm_probe.get(),
            no_quantified_tests.get(),
            in_left_out_trial.get(),
            total_rows_only.get(),
            running_afresh.get(),
            errors_only.get() > 0,
            coverage_only.get() > 0,
            cx.parts_as_written,
            cx.failure_skips_rule,
            cx.in_rule_proof,
            cx.rule_proofs_take_ifs,
            cx.kept_matches,
        ],
        holes_retry: holes_retry.get(),
        check: further.check(),
        not_coerced: not_coerced.borrow().clone(),
        guard_refined: guard_refined.borrow().clone(),
        guards: (cx.guard_copies.to_vec(), cx.guard_splits.to_vec()),
        decreasing: decreasing.borrow().as_ref().map(|active| active.target),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// SW-8396: the whole tries of an attempt at a body have so many steps
    /// between them, and the next attempt has as many.
    #[test]
    fn whole_tries_share_the_steps_of_an_attempt_at_a_body() {
        let arms = KnownArms::default();
        assert_eq!(arms.whole_left(), WHOLE_STEPS);
        arms.take_whole(WHOLE_STEPS - 1);
        assert_eq!(arms.whole_left(), 1);
        arms.take_whole(MOST_STEPS);
        assert_eq!(arms.whole_left(), 0);
        arms.take_whole(u64::MAX);
        assert_eq!(arms.whole_left(), 0);
        arms.steps_afresh();
        assert_eq!(arms.whole_left(), WHOLE_STEPS);
    }

    /// SW-8487: the tries that go past sealed calls take nothing from the
    /// whole tries, which prove what they proved before there were any.
    #[test]
    fn tries_past_sealed_calls_leave_the_whole_tries_their_steps() {
        let arms = KnownArms::default();
        arms.take_whole(5);
        arms.change_pools(Pool::PastSeals);
        assert_eq!(arms.whole_left(), WHOLE_STEPS);
        arms.take_whole(u64::MAX);
        assert_eq!(arms.whole_left(), 0);
        arms.change_pools(Pool::PastSeals);
        assert_eq!(arms.whole_left(), WHOLE_STEPS - 5);
    }

    /// SW-8957: what was checked before a declaration, as the library is where
    /// it isn't from the cache, makes no difference to how much of its steps is
    /// counted, though more are left out than the budget's count has while an
    /// operation runs inside another.
    #[test]
    fn steps_count_the_same_whatever_was_checked_before() {
        let counted = |before: u64| {
            let e = crate::Elaborator::test_elaborator();
            let budget = &e.kernel.machine.budget;
            let taking = |steps: u64| {
                let _operation = budget.operation(stitchwort_core::Limits::default());
                budget.spend(steps).unwrap();
            };
            taking(before);
            let _outer = budget.operation(stitchwort_core::Limits::default());
            let began = taken(&e);
            budget.spend(5_000).unwrap();
            leave_out_since(&e, began);
            let _inner = budget.operation(stitchwort_core::Limits::default());
            let from = steps(&e);
            budget.spend(100).unwrap();
            steps(&e) - from
        };
        assert_eq!((counted(0), counted(1_000_000)), (100, 100));
    }

    /// SW-8967: work left out inside other work left out is so once, and what is
    /// taken after both counts whole.
    #[test]
    fn nested_work_is_left_out_once() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let budget = &e.kernel.machine.budget;
        let _operation = budget.operation(stitchwort_core::Limits::default());
        let from = steps(&e);
        uncounted(&mut cx, |_| {
            budget.spend(1_000).unwrap();
            uncounted_note(&e, || budget.spend(5_000)).unwrap();
        });
        budget.spend(7_000).unwrap();
        assert_eq!(steps(&e) - from, 7_000);
    }

    fn span() -> Span {
        let mut sources = stitchwort_syntax::SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    /// What failed is known to fail while a call around it is made again for
    /// its `_`s, whichever call that is; but not the other way round, as calls
    /// in it are then made again too, nor if one of those was accepted so
    /// (SW-9341).
    #[test]
    fn what_failed_fails_while_a_call_around_it_is_made_again() {
        let known_when = |failed_in: usize, rescued: bool, asked_in: usize| {
            let e = crate::Elaborator::test_elaborator();
            let cx = Ctx::new(&e, span());
            let (at, body) = ((span(), span(), false), Expr::Prop(span()));
            let goal = Value::Sort(stitchwort_core::Sort::Type(0));
            e.decl.holes_by_arguments.set(failed_in);
            let began = began(&cx);
            e.kernel.machine.budget.spend(WORTH_KEEPING).unwrap();
            if rescued {
                e.decl.holes_rescued.set(e.decl.holes_rescued.get() + 1);
            }
            let error = Diagnostic::error("E-TYPE-MISMATCH", "");
            keep(&cx, at, &body, &goal, &error, &began);
            e.decl.known_arms.fate.set(Fate::Undone);
            e.decl.holes_by_arguments.set(asked_in);
            known(&cx, at, &body, &goal).is_some()
        };
        assert!(known_when(0, false, 0));
        assert!(known_when(0, false, 8));
        assert!(known_when(8, false, 16));
        assert!(!known_when(8, false, 0));
        assert!(!known_when(0, true, 8));
    }

    /// What failed and left a helper is known to fail only where a failure leaves
    /// none, and is still said to have left one: what follows from that is then
    /// the same as if it had been checked again (SW-9449).
    #[test]
    fn what_failed_and_left_a_helper_is_known_where_none_is_left() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let checks = Cell::new(0);
        let fails = |cx: &mut Ctx| {
            let snapshot = crate::undo::Snapshot::take(cx);
            let failed: Result<()> = failing_once(cx, &Expr::Prop(span()), None, |cx| {
                checks.set(checks.get() + 1);
                cx.g().machine.budget.spend(ONCE_WORTH_KEEPING).unwrap();
                // As a helper drafted is counted.
                let count = &cx.e.attempt.known_drafted;
                count.set(count.get() + 1);
                Err(Diagnostic::error("E-TYPE-MISMATCH", ""))
            });
            assert!(failed.is_err());
            assert!(snapshot.drafted_since(cx) && !snapshot.left_only_warnings(cx));
            snapshot.restore(cx);
            checks.get()
        };
        assert_eq!(fails(&mut cx), 1);
        assert_eq!(leaving_nothing(&mut cx, fails), 2);
        assert_eq!(leaving_nothing(&mut cx, fails), 2);
        assert_eq!(fails(&mut cx), 3);
    }

    /// An arm's failure is known only where it is undone, so it is known too if it
    /// left a helper, and is said to have left one (SW-9453).
    #[test]
    fn an_arm_that_left_a_helper_is_said_to_have_left_one() {
        let e = crate::Elaborator::test_elaborator();
        let cx = Ctx::new(&e, span());
        let (at, body) = ((span(), span(), false), Expr::Prop(span()));
        let goal = Value::Sort(stitchwort_core::Sort::Type(0));
        let began = began(&cx);
        e.kernel.machine.budget.spend(WORTH_KEEPING).unwrap();
        // As a helper drafted, and an open goal, are counted.
        e.attempt.known_drafted.set(1);
        e.attempt.known_open.set(1);
        let error = Diagnostic::error("E-TYPE-MISMATCH", "");
        keep(&cx, at, &body, &goal, &error, &began);
        // Undone.
        e.attempt.known_drafted.set(0);
        e.attempt.known_open.set(0);
        let snapshot = crate::undo::Snapshot::take(&cx);
        e.decl.known_arms.fate.set(Fate::Undone);
        assert!(known(&cx, at, &body, &goal).is_some());
        assert!(snapshot.drafted_since(&cx) && snapshot.opened_since(&cx));
    }

    /// Whether an arm that failed with `before` set is known to fail with `now`.
    fn known_with(before: impl FnOnce(&mut Ctx), now: impl FnOnce(&mut Ctx)) -> bool {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let (at, body) = ((span(), span(), false), Expr::Prop(span()));
        let goal = Value::Sort(stitchwort_core::Sort::Type(0));
        before(&mut cx);
        let began = began(&cx);
        e.kernel.machine.budget.spend(WORTH_KEEPING).unwrap();
        let error = Diagnostic::error("E-TYPE-MISMATCH", "");
        keep(&cx, at, &body, &goal, &error, &began);
        e.decl.known_arms.fate.set(Fate::Undone);
        now(&mut cx);
        known(&cx, at, &body, &goal).is_some()
    }

    /// How many lambdas deep a check is decides nothing but what
    /// `L-UNUSED-ABILITY` counts, and a failure leaves that lint nothing
    /// (SW-9381).
    #[test]
    fn what_failed_fails_at_another_depth_of_lambdas() {
        assert!(known_with(
            |cx| cx.fn_depth = Some(0),
            |cx| cx.fn_depth = Some(1)
        ));
    }

    /// In a definition with `decreasing` too, if it is the same one (SW-9382).
    #[test]
    fn what_failed_is_known_to_in_a_definition_with_decreasing() {
        let recursive = |target: usize| {
            move |cx: &mut Ctx| {
                let active = crate::decreasing::Active {
                    target: stitchwort_core::DefId(target),
                    used: Cell::new(false),
                    measure: Term::Var(0),
                    more: Vec::new(),
                    header: 1,
                };
                cx.e.decl.decreasing.replace(Some(active));
            }
        };
        assert!(known_with(recursive(1), |_| ()));
        assert!(!known_with(recursive(1), recursive(2)));
        assert!(!known_with(|_| (), recursive(1)));
    }

    /// Where the equation of a `match` was wanted, if the same ones were noted
    /// as it began; those it noted are noted again (SW-9405).
    #[test]
    fn what_failed_notes_the_equations_it_wanted_again() {
        let e = crate::Elaborator::test_elaborator();
        let cx = Ctx::new(&e, span());
        let (at, body) = ((span(), span(), false), Expr::Prop(span()));
        let goal = Value::Sort(stitchwort_core::Sort::Type(0));
        let began = began(&cx);
        e.kernel.machine.budget.spend(WORTH_KEEPING).unwrap();
        e.decl.equation_wanted.replace(vec![span()]);
        let error = Diagnostic::error("E-TYPE-MISMATCH", "");
        keep(&cx, at, &body, &goal, &error, &began);
        e.decl.known_arms.fate.set(Fate::Undone);
        assert!(known(&cx, at, &body, &goal).is_none());
        e.decl.equation_wanted.take();
        assert!(known(&cx, at, &body, &goal).is_some());
        assert_eq!(*e.decl.equation_wanted.borrow(), [span()]);
    }

    /// An arm that isn't checked again gives back how many results of the
    /// searches it kept: the arm around it is kept with them, and so isn't
    /// known to fail with those searches off (SW-8883).
    #[test]
    fn an_arm_known_to_fail_gives_back_what_it_kept_of_the_searches() {
        let e = crate::Elaborator::test_elaborator();
        let cx = Ctx::new(&e, span());
        let (at, body) = ((span(), span(), false), Expr::Prop(span()));
        let goal = Value::Sort(stitchwort_core::Sort::Type(0));
        let began = began(&cx);
        e.kernel.machine.budget.spend(WORTH_KEEPING).unwrap();
        crate::unfold_path::note_kept();
        crate::unfold_path::count_late(2);
        let error = Diagnostic::error("E-TYPE-MISMATCH", "");
        keep(&cx, at, &body, &goal, &error, &began);
        e.decl.known_arms.fate.set(Fate::Undone);
        let before = (crate::unfold_path::kept(), crate::unfold_path::kept_late());
        assert!(known(&cx, at, &body, &goal).is_some());
        let after = (crate::unfold_path::kept(), crate::unfold_path::kept_late());
        assert_eq!(after, (before.0 + 1, before.1 + 2));
        let arms = e.decl.known_arms.failed.borrow();
        assert!(arms[0].same_searches(arms[0].unfold_path));
        assert!(!arms[0].same_searches((false, false)));
    }

    /// The `match` around an arm that isn't checked again is made again without
    /// the late search if the arm kept a result of it, as if it were (SW-8919).
    #[test]
    fn a_match_is_made_again_for_the_late_search_of_an_arm_known_to_fail() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let (at, body) = ((span(), span(), false), Expr::Prop(span()));
        let goal = Value::Sort(stitchwort_core::Sort::Type(0));
        let mut tries = 0;
        let made = crate::unfold_path::late_retried(
            &mut cx,
            |cx| {
                tries += 1;
                if tries == 2 {
                    return Ok(());
                }
                let began = began(cx);
                e.kernel.machine.budget.spend(WORTH_KEEPING).unwrap();
                crate::unfold_path::count_late(1);
                let error = Diagnostic::error("E-TYPE-MISMATCH", "");
                keep(cx, at, &body, &goal, &error, &began);
                e.decl.known_arms.fate.set(Fate::Undone);
                let known = known(cx, at, &body, &goal).expect("known to fail");
                e.decl.known_arms.fate.set(Fate::Kept);
                Err(known)
            },
            || (),
        );
        assert!(made.is_ok());
        assert_eq!(tries, 2);
    }

    /// An error kept is given again only where every field of the context that
    /// a check or its message goes by is the same (SW-8943). Each of these alone
    /// makes it another.
    #[test]
    fn a_kept_error_is_only_given_in_the_same_context() {
        type Change = fn(&mut Ctx);
        let changes: [(&str, Change); 14] = [
            ("nothing", |_| ()),
            ("named_condition", |cx| cx.named_condition = true),
            ("statement_arms", |cx| cx.statement_arms = true),
            ("tree_start", |cx| cx.tree_start = 1),
            ("span", |cx| cx.span.end += 1),
            ("goal", |cx| cx.goal = Some((0, Rc::new(Term::Refl)))),
            ("statement", |cx| {
                cx.statement = Some(Rc::new(Statement {
                    term: Rc::new(Term::Refl),
                    level: 0,
                    at: span(),
                    outer: None,
                }));
            }),
            ("partial_helpers", |cx| cx.partial_helpers.push((0, span()))),
            ("guard_written", |cx| {
                cx.guard_written.push((0, Rc::new(Term::Refl)));
            }),
            ("signed", |cx| cx.sign_parameter(&no_goal())),
            ("scope", |cx| cx.alias("y", 0)),
            ("silent", |cx| {
                let place = crate::silent::Place::Left;
                crate::silent::enter(cx, place, &Expr::Prop(span()), &Term::Refl);
            }),
            ("row_around", |cx| {
                let row = crate::effects::Row::empty();
                cx.row_around = Some(Rc::new(crate::effects::RowAround::of(&row)));
            }),
            ("by_computing_field", |cx| {
                cx.by_computing_field = Some("law".to_string());
            }),
        ];
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let kind = Value::Sort(stitchwort_core::Sort::Type(0));
        cx.bind("x", kind.clone());
        let (at, body) = ((span(), span(), false), Expr::Prop(span()));
        let began = began(&cx);
        e.kernel.machine.budget.spend(WORTH_KEEPING).unwrap();
        let error = Diagnostic::error("E-TYPE-MISMATCH", "");
        keep(&cx, at, &body, &kind, &error, &began);
        e.decl.known_arms.fate.set(Fate::Undone);
        let given = changes.into_iter().filter(|(_, change)| {
            let mut cx = Ctx::new(&e, span());
            cx.bind("x", kind.clone());
            change(&mut cx);
            known(&cx, at, &body, &kind).is_some()
        });
        let given: Vec<&str> = given.map(|(field, _)| field).collect();
        e.decl.known_arms.fate.set(Fate::Kept);
        assert_eq!(given, ["nothing"], "given though these differ");
    }

    /// Code that a try inside another found to be no plain value isn't tried
    /// again where all is the same, and is where a variable, the rules or what
    /// is expected differ (SW-7643).
    #[test]
    fn what_is_no_plain_value_is_tried_once_in_the_same_place() {
        type Change = fn(&mut Ctx);
        fn kind(n: u32) -> Value {
            Value::Sort(stitchwort_core::Sort::Type(n))
        }
        let tried_again = |steps: u64, change: Change, goal: Option<Value>| {
            let e = crate::Elaborator::test_elaborator();
            let mut cx = Ctx::new(&e, span());
            cx.bind("x", kind(0));
            let code = Expr::Prop(span());
            let tries = Cell::new(0);
            let ask = |cx: &mut Ctx, goal: Option<&Value>| {
                let tried = |_: &mut Ctx| {
                    tries.set(tries.get() + 1);
                    e.kernel.machine.budget.spend(steps).unwrap();
                    Ok(())
                };
                let how = |(): &()| Some(NotPlain::Fails);
                not_plain_once(cx, &code, goal, tried, how).unwrap()
            };
            let around = Expr::Prop(span());
            let both = |cx: &mut Ctx| {
                assert_eq!(ask(cx, None), Ok(()));
                change(cx);
                let again = ask(cx, goal.as_ref());
                assert_eq!(again.is_err(), tries.get() == 1);
                Ok(())
            };
            assert!(not_plain_once(&mut cx, &around, None, both, |()| None).is_ok());
            tries.get() == 2
        };
        let long = ONCE_WORTH_KEEPING;
        assert!(!tried_again(long, |_| (), None));
        assert!(tried_again(long - 1, |_| (), None));
        assert!(tried_again(long, |_| (), Some(kind(0))));
        assert!(tried_again(long, |cx| cx.bind("y", kind(1)), None));
        assert!(tried_again(
            long,
            |cx| cx.e.decl.no_propagation.set(1),
            None
        ));
    }

    /// Arms with one goal still hold their hypotheses each (SW-8883).
    #[test]
    fn a_shared_goal_is_counted_once_and_the_hypotheses_of_each_arm() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let ty = |n| Value::Sort(stitchwort_core::Sort::Type(n));
        cx.bind_hidden("x".into(), ty(3));
        let ask = |cx: &Ctx| crate::cases_failed::question(cx, &ty(0)).unwrap();
        let (first, mut second) = (ask(&cx), ask(&cx));
        assert_eq!((first.goal_nodes(), first.nodes()), (1, 2));
        assert_eq!(held_by([&first, &second].into_iter()), 4);
        assert!(second.share_goal(&first));
        assert_eq!(held_by([&first, &second].into_iter()), 3);
    }

    /// SW-8535: nor do those that split a case too large to write out, from
    /// either of the others.
    #[test]
    fn tries_of_large_cases_leave_the_others_their_steps() {
        let arms = KnownArms::default();
        arms.change_pools(Pool::Large);
        arms.take_whole(u64::MAX);
        arms.change_pools(Pool::Large);
        assert_eq!(arms.whole_left(), WHOLE_STEPS);
        arms.change_pools(Pool::PastSeals);
        assert_eq!(arms.whole_left(), WHOLE_STEPS);
    }
}
