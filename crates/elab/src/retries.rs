//! `STITCHWORT_RETRY_METRICS`: how often each retry in the elaborator
//! fires, and what it comes to (SW-6293, stage 0 of
//! docs/proposals/error-retry-cost.md).
//!
//! A retry is elaborating something again, after it failed or, for the
//! last, came out in a form to improve. Twenty-seven sites do:
//!
//! | [`Site`] | The second attempt |
//! |---|---|
//! | `pure_first` | the expression run in the empty row, after the plain way failed |
//! | `match_named` | a `match` against the unfolded goal, after the folded one failed |
//! | `unfold_path` | a `match` or `rewrite` with the partial unfold off |
//! | `lambda_late` | a lambda argument after the application's expected type, after it failed in place |
//! | `late_literals` | an application with its number-list literals checked last |
//! | `variables_body` | the whole body, with variable propagation off (`variables_retried`) |
//! | `propositions_body` | the whole body, with the literals of a named condition settled before its proof is used (`propositions_retried`) |
//! | `settle_body` | the whole body, with no call's type arguments settled from its expected type (`settle_retried`) |
//! | `local_retries` | the whole body again, after a helper or test fact was admitted (`local_retries`'s loop) |
//! | `cost_times` | the whole body again, once the time functions a `M.cost` waited for are made (`make_wanted_cost_times`, in a definition group's member loop) |
//! | `retype_total` | the whole body again, with the computation of a bare row `{e}` typed total, after a rigid divergence (`retype_total`, same loop) |
//! | `held_whole`, `held_first`, `held_lambda` | a call whose lambdas were held for its goal (`fallback_holding_lambdas`), elaborated the ordinary way after the held order failed; split by where the held error was: about the whole call, anywhere else outside a lambda (the first lemma), inside a lambda argument (docs/proposals/retry-cost.md §4 (5), SW-7225) |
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
//! | `rows_known` | the whole body, after it failed, with the rows it used before they were known given their abilities from the start, or taken from the place they are used in (`rows_known`, SW-8537) |
//! | `checked_further` | the whole body, statement or type declaration, with each tactic that failed trying further (`further.rs`, SW-8340) |
//! | `lambdas_held` | an application with nested lambdas, each held for its own application's expected type, after it failed with the inner ones waiting for the outermost (`check::waiting_for_the_outermost`, SW-8584) |
//! | `holes_by_arguments` | a call with an argument written `_`, each later argument compared with its parameter's type by the arguments of the two calls (`check::holes_by_arguments`, SW-8621) |
//! | `cases_followed` | the whole body, once it has failed for good because a `cases` ran out, with each that did following the program from the start (`cases_followed.rs`, SW-8771) |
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

use std::cell::{Cell, RefCell};
use std::sync::{Mutex, OnceLock};

use stitchwort_syntax::{Diagnostic, Span};

use crate::check::Result;
use crate::metrics;

const VAR: &str = "STITCHWORT_RETRY_METRICS";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Site {
    PureFirst,
    MatchNamed,
    UnfoldPath,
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
}

const N: usize = 29;

const NAMES: [&str; N] = [
    "pure_first",
    "match_named",
    "unfold_path",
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

thread_local! {
    /// The retries of the declaration this thread is checking.
    static DECL: RefCell<Table> = const { RefCell::new([Counts { fires: 0, rescues: 0, fails: 0, ability: 0 }; N]) };
    /// How many retries are running on this thread, for the trace's indent.
    static DEPTH: Cell<usize> = const { Cell::new(0) };
}

static TOTAL: Mutex<Table> = Mutex::new(
    [Counts {
        fires: 0,
        rescues: 0,
        fails: 0,
        ability: 0,
    }; N],
);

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
}

/// Counts a retry of `site` as fired. `at` is the expression retried (the
/// error's position where the site has no expression of its own), `first`
/// the error that made it retry.
pub(crate) fn fire(site: Site, at: Option<Span>, first: &Diagnostic) -> Fired {
    if !enabled() {
        return Fired { site, live: false };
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
    Fired { site, live: true }
}

/// Counts a retry of `site` that follows no error as fired: `at` is where
/// what it is about was found.
pub(crate) fn fire_unfailed(site: Site, at: Span) -> Fired {
    if !enabled() {
        return Fired { site, live: false };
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
    Fired { site, live: true }
}

impl Fired {
    /// Counts the second attempt's result: a rescue if it succeeded, else
    /// failing again.
    pub(crate) fn outcome<T>(mut self, result: &Result<T>) {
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
            let code = result.as_ref().err().map_or("", |e| e.code);
            eprintln!(
                "{:indent$}retry {name}: {what} {code}",
                "",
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
        DECL.with(|d| *d.borrow_mut() = Table::default());
    }
}

/// The declaration `label` has been checked: adds its counts to the total,
/// and prints them if it retried.
pub(crate) fn end_declaration(label: impl FnOnce() -> String) {
    if !enabled() {
        return;
    }
    let counts = DECL.with(|d| std::mem::take(&mut *d.borrow_mut()));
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
