//! `STITCHWORT_RETRY_METRICS`: how often each retry in the elaborator
//! fires, and what it comes to (SW-6293, stage 0 of
//! docs/proposals/error-retry-cost.md).
//!
//! A retry is elaborating something again, after it failed or, for the
//! last, came out in a form to improve. Forty-four sites do:
//!
//! | [`Site`] | The second attempt |
//! |---|---|
//! | `pure_first` | the expression run in the empty row, after the plain way failed |
//! | `match_named` | a `match` against the unfolded goal, after the folded one failed |
//! | `unfold_path` | a `match` or `rewrite` with the partial unfold off |
//! | `rewrite_shown` | a `rewrite` one of whose rules found nothing after a rule before it opened a call, with the rules before it replacing only what the goal shows (`rewrite.rs`, `shown_only_retried`, SW-5243) |
//! | `lambda_late` | a lambda argument after the application's expected type, after it failed in place |
//! | `late_literals` | an application with its number-list literals checked last |
//! | `variables_body` | the whole body, with variable propagation off (`variables_retried`) |
//! | `propositions_body` | the whole body, with the literals of a named condition settled before its proof is used (`propositions_retried`) |
//! | `settle_body` | the whole body, with no call's type arguments settled from its expected type (`settle_retried`) |
//! | `local_retries` | the whole body again, after a helper or test fact was admitted (`local_retries`'s loop) |
//! | `cost_times` | the whole body again, once the time functions a `M.cost` waited for are made (`make_wanted_cost_times`, in a definition group's member loop) |
//! | `retype_total` | the whole body again, with the computation of a bare row `{e}` typed total, after a rigid divergence (`retype_total`, same loop) |
//! | `held_whole`, `held_first`, `held_lambda` | a call whose lambdas were held for its goal (`fallback_holding_lambdas`), elaborated the ordinary way after the held order failed; split by where the held error was: about the whole call, anywhere else outside a lambda (the first lemma), inside a lambda argument (docs/proposals/retry-cost.md §4 (5), SW-7225) |
//! | `proofs_in_place` | the outermost such call, after both ways failed, with each proof that waited for a goal checked where it is (`proofs_in_place`, SW-9292) |
//! | `propagate_failed` | an application elaborated without the propagation that failed (`propagate_failed`) |
//! | `after_arguments` | an application inferred and then compared, after propagation matched its type only by the arguments of two calls (`after_arguments_failed`) |
//! | `by_variables` | an application propagated again with variable propagation off (`propagate`'s `by_variables` arm) |
//! | `match_carried` | a `match` whose scrutinees overlap, checked again without the hypotheses it only carries along (`check_match_as_match`, SW-7730) |
//! | `lambda_row` | a lambda whose type isn't written, its row made to hold what the body turned out to need (`check::infer::with_own_row`, SW-7886, SW-7883) |
//! | `match_apart` | a `match` against its goal as it is, after it failed with the goal's unknowns kept from depending on the matched variables (`matching::apart_from_matched`, SW-8043) |
//! | `match_nested` | a proof's `match` on several expressions, one of them not found, as `match`es nested in each other (`matching/one_by_one.rs`, SW-8587) |
//! | `match_laws_first` | a proof's `match` whose arms failed, with the laws of the goal's records taken out before propositions are kept (`matching/laws_first.rs`, SW-8752) |
//! | `row_order` | the whole body, checked or failed, with each row it worked out given its abilities at once in a written row's order (`rows_in_order`, SW-7986); a rescue is the second body kept, a fail the first run again and kept |
//! | `rows_joined` | the whole body, with a list, `if` or `match` whose items, or a record whose fields, are functions with different abilities given a type that has them all, or with a named function that said what a call's row is taken as a lambda (`rows_joined`, SW-8109, SW-7737, SW-8721) |
//! | `rows_known` | the whole body, after it failed, with the rows it used before they were known given their abilities from the start, or taken from the place they are used in (`rows_known`, SW-8537); also a theorem once it has failed for good, its proof checked against its statement read again, where that moved a computation between such rows (`statement_again.rs`, SW-8756) |
//! | `checked_further` | the whole body, statement or type declaration, with each tactic that failed trying further (`further.rs`, SW-8340) |
//! | `lambdas_held` | an application with nested lambdas, each held for its own application's expected type, after it failed with the inner ones waiting for the outermost (`check::waiting_for_the_outermost`, SW-8584) |
//! | `holes_by_arguments` | a call with an argument written `_`, each later argument compared with its parameter's type by the arguments of the two calls (`check::holes_by_arguments`, SW-8621) |
//! | `cases_followed` | the whole body, once it has failed for good because a `cases` ran out, with each that did following the program from the start (`cases_followed.rs`, SW-8771) |
//! | `last_check` | the whole body, once it has failed for good, with what the checks before only noted: a type that had to be left unchecked was refused (SW-8922), or a scrutinee is where only its equation reaches, with fields taken (SW-8921); or a `match` waited to the end for what its own alternatives say (SW-929); or a lambda failed with its type not known yet, which then waits for what says it (SW-3437, SW-3901, SW-3309, SW-3673); and once more after it, for two types that differ only in what an unknown is applied to (SW-9270), and for a comparison with an argument written `_` in it that failed, made by the arguments of the two calls (SW-9289, SW-9290) (`last_check.rs`) |
//! | `no_early_looks` | a theorem from its body, once it has failed after an early look inside calls proved a `cases`, without such looks (`cases_followed.rs`, SW-8870) |
//! | `no_fields_taken` | a theorem from its body, once it has failed after a `match` found its scrutinee by taking the fields of written-out records, without that search (`cases_followed.rs`, `matching/fields.rs`, SW-8915) |
//! | `test_partial` | a test, checked as a `Bool`, as a partial computation of one, if its error is that it isn't total (`Kind::Partial`; `test_body.rs`, D1183; not counted) |
//! | `test_fallible` | a test, as a computation that may fail or give up, if its error is that an ability isn't allowed (`Kind::Ability`; `test_body.rs`, D4044, D4045; not counted) |
//! | `test_performs` | the same after any other error, which may be that a call in it wasn't run (`test_body.rs`, SW-9309) |
//! | `loop_moved` | a law that failed against a goal waiting for a loop moved whole into a larger row, against the goal with the move inside the loop (`moved_loop.rs`, SW-8873) |
//! | `moved_pure` | a `byComputing` whose sides differ in how a program that performs nothing was moved to other abilities, with its result in its place (`moved_pure.rs`, SW-9364) |
//! | `tactic_afresh` | a tactic on its goal computed again, after it failed on one made before an unknown in it was solved (`queue::again_afresh`, SW-1844) |
//! | `said_where` | the body as far as a `match` that the error is in an arm of, once it has failed for good, to say what the goal asks there; it always "fails" (`said_where.rs`, SW-8872) |
//! | `both_branches` | the body, once it has failed for good in a branch or the condition of an `if`, or in a line with others below it, for the mistakes in what it didn't come to (`both_branches.rs`, SW-8899, SW-8920, SW-8932), or in an argument whose first arm gave it its type, for those against the parameter's (SW-8929) |
//! | `closed_arms` | the body as far as a `match` that leaves cases out, once it has failed for good, to say which of them `arithmetic` proves; it always "fails" (`closed_arms.rs`, SW-9285) |
//! | `dot_notation` | a method call by dot notation, after its prefix form failed (`dot.rs`, `as_dot_notation`); a call that then waits for an unknown has no outcome |
//! | `pipe_as_call` | `x \|> f y` as the call `f x y`, after it failed with `x` elaborated before anything said what `f` takes (`pipe::again_as_call`, SW-9300) |
//! | `own_calls_in_rows` | a value or a local definition with its type written, in a partial recursive definition, with the definition's own calls allowed in the `{Partial}` rows written there; then in those that a name there stands for too (`effects::allowing_own_calls`, SW-9303, SW-9315, SW-9331) |
//!
//! For each, a count of fires (the first attempt failed, the second ran),
//! rescues (the second succeeded) and fails-again (it failed too); for
//! `pure_first` also how many of the fails were `E-ABILITY`, the message
//! only the run finds. Set the variable to print, per declaration that
//! retried and then in total ([`print_totals`], called by `stitchwort
//! check`), one line of counts. `STITCHWORT_RETRY_METRICS=trace` also
//! prints a line per fire and outcome, indented by how many retries are
//! running around it, with the source position of the retried expression
//! and the error that started it. Outcomes also go to the collector
//! ([`crate::metrics`]), so an example's `-- metrics:` header or a test can
//! see them.
//!
//! Unset (and not collecting), a retry pays one cached read of the
//! variable, and only after it already failed.
//!
//! **Where the second attempt runs out** of steps, depth or size, the first's
//! error is what the user is told, with a note that the check isn't finished
//! (SW-8807): [`Fired::finish`], [`ran_out_after`] and [`report_first`].
//! [`Site::first_is_the_programs`] says for which sites.
//!
//! **How many whole checks** a failing body can cost: at most seven, in this
//! order. The first three are only for a theorem in no group with others, each
//! has all its steps, and each may be two (`CheckedFurther`):
//! 1. with fields taken and early looks;
//! 2. without fields, if 1 took one (`NoFieldsTaken`);
//! 3. without looks either, if the last one made one (`NoEarlyLooks`);
//! 4. following the program, if all its errors are that a `cases` ran out
//!    (`CasesFollowed`): a quarter of the steps the last took, and as many
//!    again without the facts that cost a lot to read, if there are any; or with
//!    what the checks before only noted (`LastCheck`): all its steps,
//!    but as many as the last took if it is made for lambdas, and only if there
//!    was any. Never both;
//! 5. for what a goal asks, for the message (`SaidWhere`): a quarter too;
//! 6. for the other branches of `if`s, for the message (`BothBranches`): as
//!    many as it took;
//! 7. for the cases a `match` leaves out, for the message (`ClosedArms`): as
//!    many too.
//!
//! Any other body has one check in place of 1 to 3. The retries inside a body
//! are inside each of these.

use std::cell::{Cell, RefCell};
use std::sync::{Mutex, OnceLock};

use stitchwort_syntax::{Diagnostic, Kind, Limit, Span};

use crate::check::{Ctx, Result};
use crate::metrics;

const VAR: &str = "STITCHWORT_RETRY_METRICS";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Site {
    PureFirst,
    MatchNamed,
    UnfoldPath,
    RewriteShown,
    LambdaLate,
    LateLiterals,
    VariablesBody,
    SettleBody,
    PropositionsBody,
    LocalRetries,
    CostTimes,
    RetypeTotal,
    HeldWhole,
    HeldFirst,
    HeldLambda,
    ProofsInPlace,
    PropagateFailed,
    AfterArguments,
    ByVariables,
    MatchCarried,
    LambdaRow,
    MatchApart,
    MatchNested,
    MatchLawsFirst,
    RowOrder,
    RowsJoined,
    RowsKnown,
    CheckedFurther,
    LambdasHeld,
    HolesByArguments,
    CasesFollowed,
    LastCheck,
    NoEarlyLooks,
    NoFieldsTaken,
    TestPerforms,
    LoopMoved,
    MovedPure,
    TacticAfresh,
    SaidWhere,
    BothBranches,
    ClosedArms,
    DotNotation,
    PipeAsCall,
    OwnCallsInRows,
}

const N: usize = 44;

const NAMES: [&str; N] = [
    "pure_first",
    "match_named",
    "unfold_path",
    "rewrite_shown",
    "lambda_late",
    "late_literals",
    "variables_body",
    "settle_body",
    "propositions_body",
    "local_retries",
    "cost_times",
    "retype_total",
    "held_whole",
    "held_first",
    "held_lambda",
    "proofs_in_place",
    "propagate_failed",
    "after_arguments",
    "by_variables",
    "match_carried",
    "lambda_row",
    "match_apart",
    "match_nested",
    "match_laws_first",
    "row_order",
    "rows_joined",
    "rows_known",
    "checked_further",
    "lambdas_held",
    "holes_by_arguments",
    "cases_followed",
    "last_check",
    "no_early_looks",
    "no_fields_taken",
    "test_performs",
    "loop_moved",
    "moved_pure",
    "tactic_afresh",
    "said_where",
    "both_branches",
    "closed_arms",
    "dot_notation",
    "pipe_as_call",
    "own_calls_in_rows",
];

#[derive(Clone, Copy, Default)]
struct Counts {
    fires: u64,
    rescues: u64,
    fails: u64,
    /// Of `fails`, those that were `E-ABILITY`.
    ability: u64,
}

type Table = [Counts; N];

const EMPTY: Table = [Counts {
    fires: 0,
    rescues: 0,
    fails: 0,
    ability: 0,
}; N];

thread_local! {
    /// The retries of the declaration this thread is checking.
    static DECL: RefCell<Table> = const { RefCell::new(EMPTY) };
    /// How many retries are running on this thread, for the trace's indent.
    static DEPTH: Cell<usize> = const { Cell::new(0) };
}

static TOTAL: Mutex<Table> = Mutex::new(EMPTY);

fn printing() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| stitchwort_core::env_flag::env_flag(VAR))
}

pub(crate) fn tracing() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var(VAR).is_ok_and(|v| v == "trace"))
}

/// Whether anything is counted: the variable is set, or this thread is
/// collecting outcomes for a test.
pub(crate) fn enabled() -> bool {
    printing() || metrics::collecting()
}

/// A retry that has started, counted as fired. Say how it ended with
/// [`Fired::outcome`]; dropped without, it is counted as neither.
pub(crate) struct Fired {
    site: Site,
    live: bool,
    /// The error that made it retry, if it is to be reported where the retry
    /// doesn't finish ([`Site::first_is_the_programs`]).
    first: Option<Diagnostic>,
}

impl Site {
    /// Whether an error of this kind is what the second way is for, so that it
    /// is no error there, and says nothing of a program that fails both ways.
    fn mends(self, kind: Kind) -> bool {
        matches!((self, kind), (Site::OwnCallsInRows, Kind::OwnCallEscapes))
    }

    /// Whether what the first way failed with says something about the
    /// program, so that it is reported, and not `E-RESOURCE`, where the second
    /// way runs out ([`ran_out_after`]). Not where the first way lacked
    /// something that the second has: a right program fails so too, and then
    /// what it runs out of is what there is to say.
    fn first_is_the_programs(self) -> bool {
        match self {
            // The lambda's type, or the literal's, had unknowns.
            Site::LambdaLate | Site::LateLiterals => false,
            // The row, or what is in it, wasn't worked out.
            Site::LambdaRow | Site::RetypeTotal | Site::OwnCallsInRows => false,
            // A helper, or a time function, wasn't there yet.
            Site::LocalRetries | Site::CostTimes => false,
            // A refusal of the `match` as written, which the second way isn't
            // about.
            Site::MatchCarried => false,
            // Dot notation's own error is told of a call that is wrong both
            // ways (`compare::dot_error`).
            Site::DotNotation => false,
            // The first way may not have failed (`fire_unfailed`).
            Site::RowOrder => false,
            Site::PureFirst
            | Site::MatchNamed
            | Site::UnfoldPath
            | Site::RewriteShown
            | Site::VariablesBody
            | Site::SettleBody
            | Site::PropositionsBody
            | Site::HeldWhole
            | Site::HeldFirst
            | Site::HeldLambda
            | Site::ProofsInPlace
            | Site::PropagateFailed
            | Site::AfterArguments
            | Site::ByVariables
            | Site::MatchApart
            | Site::MatchNested
            | Site::MatchLawsFirst
            | Site::RowsJoined
            | Site::RowsKnown
            | Site::CheckedFurther
            | Site::LambdasHeld
            | Site::HolesByArguments
            | Site::CasesFollowed
            | Site::LastCheck
            | Site::NoEarlyLooks
            | Site::NoFieldsTaken
            | Site::TestPerforms
            | Site::LoopMoved
            | Site::MovedPure
            | Site::TacticAfresh
            | Site::SaidWhere
            | Site::BothBranches
            | Site::ClosedArms
            | Site::PipeAsCall => true,
        }
    }
}

thread_local! {
    /// What the first way of the retry that has just run out failed with,
    /// between [`Fired::outcome`] and [`after_first`].
    static FAILED_FIRST: RefCell<Option<Diagnostic>> = const { RefCell::new(None) };
}

/// Whether running out this way is said beside the error another way found:
/// of steps, of depth, or in a value or a program too large, which are the
/// same on every run. Not a deadline, which its host asked for and reports in
/// its own words (`proof_time.rs`), nor a cancelled check, which reports
/// nothing.
pub(crate) fn said_beside(e: &Diagnostic) -> bool {
    matches!(
        e.kind,
        Kind::Resource(Limit::Work | Limit::Depth | Limit::Nesting | Limit::Size)
    )
}

/// Whether `e` says that something is wrong with the program: not that the
/// check has to stop, nor that a goal is open.
fn is_the_programs(e: &Diagnostic) -> bool {
    !crate::undo::fatal(e) && e.kind != Kind::OpenGoal
}

/// `again`, what a second way of checking something gave after the first
/// failed with `first`. If the second ran out, its error goes on, and stops
/// the elaborator as it did, so no choice is made otherwise; but it takes
/// `first` with it, to be reported in its place ([`report_first`]). Of retries
/// inside each other the outermost whose first way failed says it: that way
/// was tried with all there was inside it.
pub(crate) fn ran_out_after<T>(first: &Diagnostic, mut again: Result<T>) -> Result<T> {
    if let Err(e) = &mut again
        && said_beside(e)
        && is_the_programs(first)
    {
        crate::trace::error_replaced(first, e);
        let detail = e.detail_mut();
        detail.failed_first = Some(first.clone());
        // What the second way found before it ran out is of that way alone.
        detail.beside.clear();
        detail.in_another_arm = false;
    }
    again
}

/// `stop`, the error of an arm that ends the check of a `match`, with those of
/// the arms before it, which `failed` (SW-8819): the first of these is
/// reported in its place ([`report_first`]), as it can be mended. Not one that
/// another check might not have: where a tactic has more to try in the second
/// check, or a computation is still to be run.
#[cold]
#[inline(never)]
pub(crate) fn stopped_beside(
    cx: &crate::check::Ctx,
    stop: Diagnostic,
    mut failed: Vec<Diagnostic>,
) -> Diagnostic {
    let further = &cx.e.decl.further;
    let stands = |e: &Diagnostic, awaits_run: bool| {
        (is_the_programs(e) || e.is_certain()) && !awaits_run && !further.may_mend(e)
    };
    let noted = |e: &Diagnostic| stands(e, e.awaits_run());
    let told = |e: &Diagnostic| stands(e, e.told_if_run());
    failed.retain_mut(|e| {
        let (is_noted, is_told) = (noted(e), told(e));
        e.keep_for(is_noted, is_told);
        *e = (e.clone()).keep_beside_for(|e| is_noted && noted(e), |e| is_told && told(e));
        is_noted || is_told
    });
    stop.with_beside(failed)
}

/// Takes the errors found beside `d`, which a declaration has failed with for
/// good ([`stitchwort_syntax::Detail::beside`]). Where `d` is that an arm ran
/// out and there are any, the first stays with it, to be reported in its place
/// ([`report_first`]). Where `d` isn't to be told
/// ([`stitchwort_syntax::Detail::untold`]), the first of them takes its place.
// Depth: one level. Only an error for running out has a `failed_first`, and that
// is one of the program's, which isn't such an error.
pub(crate) fn take_beside(d: &mut Diagnostic) -> Vec<Diagnostic> {
    let mut beside = d.take_told_beside();
    if d.is_untold() && !beside.is_empty() {
        let ran_out = d.detail.as_mut().and_then(|d| d.ran_out.take());
        *d = beside.remove(0);
        if ran_out.is_some() {
            d.detail_mut().ran_out = ran_out;
        }
    }
    if let Some(first) = d.detail.as_mut().and_then(|d| d.failed_first.as_mut()) {
        beside.extend(take_beside(first));
    } else if said_beside(d) && !beside.is_empty() {
        let first = beside.remove(0);
        let detail = d.detail_mut();
        detail.failed_first = Some(first);
        detail.in_another_arm = true;
    }
    beside
}

/// `d`, which code has failed with for good that has one error told, or the one
/// told in its place ([`stitchwort_syntax::Detail::untold`]).
pub(crate) fn told_alone(mut d: Diagnostic) -> Diagnostic {
    if d.is_untold() {
        take_beside(&mut d);
    }
    d
}

/// The error that is reported for `d`, unless it is that an arm ran out, which
/// says nothing of the others.
pub(crate) fn told(d: &Diagnostic) -> Option<&Diagnostic> {
    let first = d.detail.as_ref().and_then(|d| d.failed_first.as_ref());
    first.or_else(|| (!d.is_resource()).then_some(d))
}

/// [`ran_out_after`] for a retry whose [`Fired::outcome`] was called in what
/// gave `again`, just before it returned.
pub(crate) fn after_first<T>(again: Result<T>) -> Result<T> {
    match FAILED_FIRST.take() {
        Some(first) => ran_out_after(&first, again),
        None => again,
    }
}

/// The resource error that `further` ended with, a way tried after another,
/// where the caller goes back to the first way's outcome: for
/// [`with_ran_out`].
pub(crate) fn ran_out<T>(further: &Result<T>) -> Option<Diagnostic> {
    (further.as_ref().err()).filter(|e| said_beside(e)).cloned()
}

/// `result`, with the note to come that another way ran out with `ran_out`,
/// if it is an error of the program.
pub(crate) fn with_ran_out<T>(mut result: Result<T>, ran_out: Option<Diagnostic>) -> Result<T> {
    if let (Err(e), Some(mut ran_out)) = (&mut result, ran_out)
        && is_the_programs(e)
    {
        if let Some(detail) = &mut ran_out.detail {
            detail.failed_first = None;
        }
        e.detail_mut().ran_out = Some(ran_out);
    }
    result
}

/// `first`, which is the error of code whose `second` way failed too: with the
/// note to come, if that way ran out.
pub(crate) fn error_with_ran_out(first: Diagnostic, second: Diagnostic) -> Diagnostic {
    let second: Result<()> = Err(second);
    let ran_out = ran_out(&second);
    match with_ran_out::<()>(Err(first), ran_out) {
        Err(first) => first,
        Ok(()) => unreachable!("an error is given back"),
    }
}

/// What is reported for `d`, an error of a declaration that is done with
/// (`checking` names it): where one way of checking it failed and another ran
/// out, the error of the first, and that the check isn't finished. Where `d`
/// is the resource error, its notes from the one numbered `advice` say more
/// than that it ran out and where, and are given too.
pub(crate) fn report_first(d: &mut Diagnostic, checking: &str, advice: usize) {
    let mut more = Vec::new();
    let arm = d.detail.as_ref().is_some_and(|d| d.in_another_arm);
    if d.is_resource() {
        let Some(first) = d.detail.as_mut().and_then(|d| d.failed_first.take()) else {
            return;
        };
        let ran_out = std::mem::replace(d, first);
        more = ran_out.notes.get(advice..).unwrap_or_default().to_vec();
        d.detail_mut().ran_out = Some(ran_out);
    } else if let Some(ran_out) = d.detail.as_mut().and_then(|d| d.ran_out.as_mut()) {
        // Kept aside when it was met, so it doesn't say where yet.
        ran_out.notes.push(format!("{WHERE}{checking}"));
    }
    let Some(ran_out) = d.detail.as_ref().and_then(|d| d.ran_out.as_ref()) else {
        return;
    };
    let note = if arm {
        format!(
            "this is what the check of one branch in {checking} found. The check of another {}, \
             so not everything has been checked",
            ran_out.message
        )
    } else {
        format!(
            "this is what one way of checking {checking} found. Another way {}, so the check \
             isn't finished, and the program may be right as it is",
            ran_out.message
        )
    };
    d.add_note(note);
    d.notes.extend(more);
}

/// How the note begins that says which declaration ran out.
pub(crate) const WHERE: &str = "it happened while checking ";

/// What failed with `failed` since `before`, once more by `again`, with
/// `switch` on meanwhile, which says how: where it is on already, the caller
/// goes that way at once, so that attempts inside each other add up and don't
/// multiply. If `again` fails too the error is `failed`, about the program as
/// the first attempt reads it; but where that was only for what `again` allows
/// ([`Site::mends`]), it is what `again` met once it was allowed.
pub(crate) fn once_more<'e, T>(
    cx: &mut Ctx<'e>,
    (site, at): (Site, Span),
    switch: impl Fn(&crate::state::Decl) -> &Cell<bool>,
    (before, failed): (Box<crate::undo::Snapshot>, Diagnostic),
    again: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
) -> Result<T> {
    let said = before.restore_saying(cx);
    let before = crate::undo::Snapshot::boxed(cx);
    let fired = fire(site, Some(at), &failed);
    let outer = switch(&cx.e.decl).replace(true);
    let again = again(cx);
    switch(&cx.e.decl).set(outer);
    match fired.finish(again) {
        Err(e) if !crate::undo::fatal(&e) => {
            if site.mends(failed.kind) && !site.mends(e.kind) {
                return Err(before.restore_saying(cx).again_with(cx, e));
            }
            let second = before.restore_saying(cx).with(e);
            Err(said.again_after(cx, failed, &second))
        }
        result => result,
    }
}

/// Counts a retry of `site` as fired. `at` is the expression retried (the
/// error's position where the site has no expression of its own), `first`
/// the error that made it retry.
pub(crate) fn fire(site: Site, at: Option<Span>, first: &Diagnostic) -> Fired {
    let kept = site.first_is_the_programs().then(|| first.clone());
    if !enabled() {
        return Fired {
            site,
            live: false,
            first: kept,
        };
    }
    DECL.with(|d| d.borrow_mut()[site as usize].fires += 1);
    let depth = DEPTH.with(|d| d.replace(d.get() + 1));
    if tracing() {
        let at = at.or_else(|| first.labels.first().map(|l| l.span));
        let first_line = first.message.lines().next().unwrap_or("");
        let shown: String = first_line.chars().take(60).collect();
        eprintln!(
            "{:indent$}retry {}: fired at {} after {}: {shown}",
            "",
            NAMES[site as usize],
            place(at),
            first.code,
            indent = depth * 2,
        );
    }
    metrics::collect(&format!("retry {}: fired", NAMES[site as usize]));
    Fired {
        site,
        live: true,
        first: kept,
    }
}

/// Counts a retry of `site` that follows no error as fired: `at` is where
/// what it is about was found.
pub(crate) fn fire_unfailed(site: Site, at: Span) -> Fired {
    if !enabled() {
        return Fired {
            site,
            live: false,
            first: None,
        };
    }
    DECL.with(|d| d.borrow_mut()[site as usize].fires += 1);
    let depth = DEPTH.with(|d| d.replace(d.get() + 1));
    if tracing() {
        eprintln!(
            "{:indent$}retry {}: fired at {}",
            "",
            NAMES[site as usize],
            place(Some(at)),
            indent = depth * 2,
        );
    }
    metrics::collect(&format!("retry {}: fired", NAMES[site as usize]));
    Fired {
        site,
        live: true,
        first: None,
    }
}

impl Fired {
    /// [`Self::outcome`] of `again`, which is given back: with the first
    /// attempt's error, if it ran out ([`ran_out_after`]).
    pub(crate) fn finish<T>(mut self, again: Result<T>) -> Result<T> {
        let first = self.first.take();
        self.outcome(&again);
        match first {
            Some(first) => ran_out_after(&first, again),
            None => again,
        }
    }

    /// Counts the second attempt's result: a rescue if it succeeded, else
    /// failing again.
    pub(crate) fn outcome<T>(mut self, result: &Result<T>) {
        if matches!(self.site, Site::LambdasHeld) {
            FAILED_FIRST.set(self.first.take().filter(|_| result.is_err()));
        }
        if !self.live {
            return;
        }
        self.live = false;
        DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
        let name = NAMES[self.site as usize];
        let what = match result {
            Ok(_) => {
                DECL.with(|d| d.borrow_mut()[self.site as usize].rescues += 1);
                "rescued"
            }
            Err(e) => {
                DECL.with(|d| {
                    let c = &mut d.borrow_mut()[self.site as usize];
                    c.fails += 1;
                    c.ability += u64::from(e.code == "E-ABILITY");
                });
                "failed again"
            }
        };
        if tracing() {
            let depth = DEPTH.with(Cell::get);
            let error = (result.as_ref().err()).map(crate::trace::described);
            eprintln!(
                "{:indent$}retry {name}: {what} {}",
                "",
                error.unwrap_or_default(),
                indent = depth * 2
            );
        }
        metrics::collect(&format!("retry {name}: {what}"));
    }
}

impl Drop for Fired {
    fn drop(&mut self) {
        if self.live {
            DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
        }
    }
}

/// Prints, with the trace on, what an attempt made of the arm whose
/// right-hand side is at `at` ([`crate::known_arms`]).
pub(crate) fn note_arm(what: &str, at: Span) {
    if tracing() {
        let depth = DEPTH.with(Cell::get);
        eprintln!(
            "{:indent$}arm {}: {what}",
            "",
            place(Some(at)),
            indent = depth * 2
        );
    }
}

/// Prints, with the trace on, the calls that were given type arguments from
/// their expected types in an attempt at a body that failed.
pub(crate) fn note_settled(settled: &[crate::state::Settled]) {
    if !tracing() {
        return;
    }
    for call in settled {
        let how = match (call.undone, &call.note) {
            (true, _) => "undone",
            (false, Some(_)) => "failed",
            (false, None) => "stands",
        };
        eprintln!(
            "{:indent$}settled: `{}` of the call at {}: {how}",
            "",
            call.param,
            place(Some(call.span)),
            indent = DEPTH.with(Cell::get) * 2
        );
    }
}

/// Prints, with the trace on, that the body was checked once more, in `steps`,
/// by which of the retries around it can be seen from what was printed before.
pub(crate) fn note_body(steps: u64, passed: bool) {
    if tracing() {
        eprintln!(
            "{:indent$}body {} in {steps} steps",
            "",
            if passed { "passed" } else { "failed" },
            indent = DEPTH.with(Cell::get) * 2
        );
    }
}

/// Prints, with the trace on, why the unknown `m` keeps the question of a check
/// from being compared with another ([`crate::cases_failed`]).
#[cold]
pub(crate) fn note_unknown(cx: &Ctx, m: usize, why: &str) {
    if tracing() {
        let metas = cx.metas().metas.borrow();
        let (stands_for, at) = metas.get(m).map_or((None, None), |meta| {
            (meta.origin.as_deref(), Some(meta.span))
        });
        eprintln!(
            "{:indent$}unknown ?{m} ({}, made at {}): {why}",
            "",
            stands_for.unwrap_or("no parameter's"),
            place(at),
            indent = DEPTH.with(Cell::get) * 2
        );
    }
}

/// `file:line:col` of `span`, or a stand-in.
pub(crate) fn place(span: Option<Span>) -> String {
    span.and_then(stitchwort_syntax::describe_span).map_or(
        "an unplaced position".to_string(),
        |s| {
            s.split_once("  ")
                .map_or(s.clone(), |(at, _)| at.to_string())
        },
    )
}

/// A declaration is about to be checked: starts its counts afresh.
pub(crate) fn begin_declaration() {
    if enabled() {
        DECL.with(|d| *d.borrow_mut() = EMPTY);
    }
}

/// The declaration `label` has been checked: adds its counts to the total,
/// and prints them if it retried.
pub(crate) fn end_declaration(label: impl FnOnce() -> String) {
    if !enabled() {
        return;
    }
    let counts = DECL.with(|d| d.replace(EMPTY));
    if counts.iter().all(|c| c.fires == 0) {
        return;
    }
    {
        let mut total = TOTAL.lock().unwrap_or_else(|e| e.into_inner());
        for (t, c) in total.iter_mut().zip(counts) {
            t.fires += c.fires;
            t.rescues += c.rescues;
            t.fails += c.fails;
            t.ability += c.ability;
        }
    }
    if printing() {
        eprintln!("retries {}: {}", label(), render(&counts));
    }
}

fn render(counts: &Table) -> String {
    let parts: Vec<String> = counts
        .iter()
        .enumerate()
        .filter(|(_, c)| c.fires > 0)
        .map(|(i, c)| {
            let ability = if c.ability > 0 {
                format!(" ({} E-ABILITY)", c.ability)
            } else {
                String::new()
            };
            format!(
                "{} fires={} rescues={} fails={}{ability}",
                NAMES[i], c.fires, c.rescues, c.fails
            )
        })
        .collect();
    parts.join("; ")
}

/// Prints the counts of every declaration checked so far on any thread,
/// if the variable is set.
pub fn print_totals() {
    if !printing() {
        return;
    }
    let total = TOTAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut all = String::new();
    for (i, c) in total.iter().enumerate() {
        all.push_str(&format!(
            " {} fires={} rescues={} fails={}",
            NAMES[i], c.fires, c.rescues, c.fails
        ));
    }
    eprintln!("retries total:{all}");
}

#[cfg(test)]
mod tests {
    use stitchwort_core::ResourceError;

    use super::*;

    /// Which error is reported where the first way failed with a mismatch and
    /// the second with `second`: its code, and whether it says that another
    /// way ran out.
    fn reported(second: Diagnostic) -> (&'static str, bool) {
        let first = Diagnostic::error("E-TYPE-MISMATCH", "type mismatch");
        let again: Result<()> = ran_out_after(&first, Err(second));
        let mut d = again.unwrap_err();
        report_first(&mut d, "`t`", 1);
        let said = d.notes.iter().any(|n| n.contains("Another way"));
        (d.code, said)
    }

    /// Each limit is one that is said beside the first way's error, or one
    /// that is reported itself (SW-8807).
    #[test]
    fn each_limit_is_said_beside_the_first_error_or_reported_itself() {
        let beside = ("E-TYPE-MISMATCH", true);
        assert_eq!(reported(ResourceError::Work.into()), beside);
        assert_eq!(reported(ResourceError::Depth.into()), beside);
        assert_eq!(reported(ResourceError::Nesting("a pass").into()), beside);
        assert_eq!(reported(ResourceError::Size(1).into()), beside);
        assert_eq!(
            reported(ResourceError::Deadline.into()),
            ("E-RESOURCE", false)
        );
        assert_eq!(
            reported(ResourceError::Cancelled.into()),
            ("E-RESOURCE", false)
        );
        // Nor is another error of the second way's touched.
        assert_eq!(
            reported(Diagnostic::error("E-ABILITY", "no")),
            ("E-ABILITY", false)
        );
    }

    /// The elaborator still sees a resource error, and stops at it: only the
    /// report has the first way's.
    #[test]
    fn a_way_that_ran_out_is_still_fatal() {
        let first = Diagnostic::error("E-TYPE-MISMATCH", "type mismatch");
        let work = Diagnostic::from(ResourceError::Work);
        let again: Result<()> = ran_out_after(&first, Err(work));
        assert!(crate::undo::fatal(&again.unwrap_err()));
        // A first way that ran out itself found nothing.
        let ran_out = Diagnostic::from(ResourceError::Work);
        let again: Result<()> = ran_out_after(&ran_out, Err(ResourceError::Work.into()));
        let mut d = again.unwrap_err();
        report_first(&mut d, "`t`", 1);
        assert_eq!(d.code, "E-RESOURCE");
    }

    /// The outermost retry's first error is the one reported.
    #[test]
    fn the_outermost_first_error_is_reported() {
        let inner = Diagnostic::error("E-CASES", "inside");
        let outer = Diagnostic::error("E-TYPE-MISMATCH", "around");
        let again: Result<()> = Err(ResourceError::Work.into());
        let mut d = ran_out_after(&outer, ran_out_after(&inner, again)).unwrap_err();
        report_first(&mut d, "`t`", 1);
        assert_eq!(d.code, "E-TYPE-MISMATCH");
        assert!(d.ran_out().is_some_and(Diagnostic::is_resource));
    }
}
