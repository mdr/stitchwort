//! [`Decl`]: the scratch state of the declaration (or group, or expression
//! typed in) being elaborated. It starts empty and is emptied again when
//! the declaration is done (`Elaborator::glued`), by `Decl::default()`, so
//! nothing is listed by hand and nothing one declaration leaves reaches the
//! next. It is empty at every rewind mark (but for the `failed_mentioned` and `stuck_on_goal` flags), and a rewind empties it.
//!
//! Unlike [`super::Attempt`], none of it is taken back when an attempt is
//! undone: what's here is either set and put back around one call (a
//! guard), or kept across the attempts at one declaration on purpose.
//! Some fields are emptied by hand inside a declaration too, between its
//! parts or its attempts (`local_helpers`, `preadmitted`, `owner`): those
//! clears are part of how the declaration is checked, not cleanup after it.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::{DefId, Term, Value};
use stitchwort_syntax::Span;
use stitchwort_syntax::ast;

use crate::{SidesCapture, decreasing, effects, equations, families, lift};

/// When `check::holes_by_arguments` elaborates a failed application again
/// ([`Decl::holes_retry`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum HolesRetry {
    /// As soon as it fails.
    #[default]
    Now,
    /// Not yet: inside an argument checked in place that is checked again
    /// if it fails.
    Deferred,
    /// As soon as it fails, also in the arguments checked in place inside:
    /// while an argument whose retries were put off is checked again
    /// because it won't be checked later.
    Always,
}

/// When a body that failed with type arguments settled from the expected type
/// is checked with none (`Elaborator::settle_retried`), and one that failed
/// with a row out of order with that put right (`Elaborator::rows_in_order`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum SettleOff {
    /// As soon as it fails.
    #[default]
    AtOnce,
    /// Not until its rows are given from the start, if it failed with some
    /// that were used before they were known (`Elaborator::rows_known`).
    MayWait,
    /// The same, and the first of these waits.
    Waited,
    /// The same, and the second does, whether or not the first does.
    OrderWaited,
    /// Now: the check with them settled was made before.
    Alone,
}

/// An argument written `_` ([`Decl::holes_watched`]).
pub(crate) struct WatchedHole {
    /// Its address.
    pub(crate) at: usize,
    /// Whether a later argument as written has a parameter type that
    /// mentions it, found when the `_` is reached.
    pub(crate) fixed_later: bool,
    /// Whether its application had an argument that
    /// `check::holes_by_arguments` would compare in another way: noted on
    /// the last `_` of the application.
    pub(crate) compared: bool,
}

/// Whether something may wait that would otherwise be checked where it is, with
/// one more try around it that has it checked there: a lambda that fails inside
/// another tried so, for that one to be checked again
/// (`check::waiting_for_the_outermost`), or a proof whose goal its own call
/// doesn't say yet (`check::fallback_holding_lambdas`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum LambdaWaits {
    /// In no application that would be elaborated again without it.
    #[default]
    Unasked,
    /// Allowed, and not done yet in this application.
    Allowed,
    /// Done: if this application fails it is elaborated again without.
    Used,
    /// Not here: it is being elaborated again.
    Never,
}

impl LambdaWaits {
    /// Whether it waits, noting it if so.
    pub(crate) fn put_off(waits: &Cell<LambdaWaits>) -> bool {
        let may = matches!(waits.get(), LambdaWaits::Allowed | LambdaWaits::Used);
        if may {
            waits.set(LambdaWaits::Used);
        }
        may
    }
}

/// A lifted `match` whose scrutinee isn't a plain variable, recorded for a
/// termination error inside it to explain: what its patterns bind isn't seen
/// as a part of the variables the scrutinee was built from. `tuple` says the
/// scrutinee was a tuple of variables, which gets wording of its own.
pub(crate) struct ComputedMatch {
    pub(crate) span: Span,
    pub(crate) shown: String,
    pub(crate) names: Vec<String>,
    pub(crate) tuple: bool,
}

/// An arm whose patterns write a name more than once: the arm's span and
/// the repeated names (the first occurrence's text).
pub(crate) struct RepeatArm {
    pub(crate) span: Span,
    pub(crate) names: Vec<String>,
}

#[derive(Default)]
pub(crate) struct Decl {
    /// Whether an error message has shown a term that uses a failed
    /// definition since the component's check began: its errors are then
    /// fallout of that failure, not its own (`blame_failed_dependency`). The
    /// printer sets it through the elaborator's `Shown`. Unlike the
    /// rest, it outlives the `glued` call it is set in: the component's
    /// blame is decided after it. So [`Decl::reset`] keeps it, the
    /// component's start clears it, and a rewind empties it.
    pub(crate) failed_mentioned: Cell<bool>,
    /// The open goals' assumptions an error message has shown a term stuck
    /// on, once computed, since the component's check began (the first such
    /// message's): its errors then can't be decided until the goals are
    /// filled
    /// (`blame_failed_dependency`). Kept, cleared and emptied as
    /// [`Self::failed_mentioned`] is.
    pub(crate) stuck_on_goal: RefCell<Vec<stitchwort_core::DefId>>,
    /// While a test is checked: the comparisons in it whose sides are
    /// shown when it fails (`probe.rs`).
    pub(crate) sides_capture: RefCell<SidesCapture>,
    /// Arms of the definition being checked that a case on an indexed family
    /// dropped because their constructor can't be there, with a reason, and
    /// the arms that were reached: those dropped and never reached are
    /// `W-UNREACHABLE` (`families.rs`).
    pub(crate) arm_reach: RefCell<families::ArmReach>,
    /// While a `match`'s cases are checked: the arms whose body has failed
    /// in one of them (`FailedArms` in `lib.rs`).
    pub(crate) failed_arms: RefCell<crate::FailedArms>,
    /// The types expected inside a `match` or an `if` of which none was
    /// expected: one of its own branches gives it, and the others are then
    /// checked against that (`check::made_up`). The innermost last.
    pub(crate) made_up_types: RefCell<Vec<Value>>,
    /// The literals in the declaration's own type that took their default
    /// (`Nat`, `Rat`) when the header was finished, before the body was
    /// checked: a mismatch in the body that shows one says so
    /// (`numbers::explain_header_default`).
    pub(crate) header_literals: RefCell<Vec<crate::numbers::HeaderLiteral>>,
    /// The implicit rows of calls in the declaration's own type that were taken
    /// as empty when the header was finished (`rows::explain_header_row`).
    pub(crate) header_rows: RefCell<Vec<crate::rows::HeaderRow>>,
    /// Set when the declaration's own type has a `match`, an `if` or a `let` that
    /// was read as a `Bool`, and so as the proposition that it is `True`,
    /// though an equation is stated in it (`logic::branching_statement`):
    /// a failed proof of it says how to state the equations. Which of the
    /// three it is, and where.
    pub(crate) bool_statement: Cell<Option<(&'static str, Span)>>,
    /// For a `let` of a `match` used where a `Bool` test is expected, the
    /// annotation a message suggested at each span, once one was worked out
    /// without unknowns: another attempt at the same body may have the
    /// call's expected type still unknown where the message is built
    /// (`check::decide_results`, SW-6919).
    pub(crate) bool_result_hints: RefCell<HashMap<Span, String>>,
    /// Above zero while an application is elaborated again the old way
    /// after its expected result type was used first and failed: no
    /// application inside uses its expected type first
    /// (docs/proposals/syntax-conveniences.md §7.4).
    pub(crate) no_propagation: Cell<usize>,
    /// Above zero while an application whose result type depends on
    /// arguments written `_` is elaborated again after comparing that type
    /// with its expected type first failed: no application inside is
    /// compared that way (`check::propagate`, D2342).
    pub(crate) no_hole_propagation: Cell<usize>,
    /// Above zero while an application whose result type mentions
    /// variables, checked first with its `_`s, is elaborated again after
    /// that failed: elaborated as it would be without that rule, and so is
    /// every application inside (`check::propagate`, SW-5220).
    pub(crate) no_variable_propagation: Cell<usize>,
    /// Set while variables a call's result type mentions may be checked
    /// first with its `_`s (`check::propagate`, SW-5220): in a body's first
    /// attempt (`Elaborator::variables_retried`), which is made again
    /// without if it fails after that rule made a plan.
    pub(crate) variable_propagation: Cell<bool>,
    /// The plans that rule made in the body attempt being elaborated, also
    /// in parts of it later undone.
    pub(crate) variable_plans: Cell<usize>,
    /// Set while the literals and dictionaries of an `if h: p` or an
    /// annotation `(proof: p)` are settled before `h` is used
    /// (`Elaborator::settle_proposition`): in a body's second attempt
    /// (`Elaborator::propositions_retried`), made when the first failed.
    pub(crate) settle_propositions: Cell<bool>,
    /// Whether such a proposition had something of its own left to settle,
    /// in the body attempt being elaborated, also in parts of it later
    /// undone.
    pub(crate) proposition_waited: Cell<bool>,
    /// Whether settling them, or restating a proposition, would have changed
    /// anything in that attempt, or that wasn't found out.
    pub(crate) proposition_differs: Cell<bool>,
    /// Above zero while an application is elaborated again after its
    /// result type, compared with its expected type by the arguments of the
    /// two calls (the plain comparison having failed), was used first and
    /// the application then failed: no application inside is compared by
    /// arguments that way, so a failing chain of lemmas isn't tried twice at
    /// every level (`check::propagate`, SW-3281).
    pub(crate) no_argument_propagation: Cell<usize>,
    /// Above zero while an application whose lambdas were held for its
    /// expected type (`check::fallback_holding_lambdas`) is elaborated
    /// again the ordinary way after that failed: no application inside
    /// holds its lambdas, so a failing chain isn't tried both ways at
    /// every level.
    pub(crate) no_holding: Cell<usize>,
    /// While an application with an argument written `_` and an explicit
    /// argument after it is elaborated again, after it failed against its
    /// expected type (`check::holes_by_arguments`): the address of its last
    /// written argument, or 0. That application's later arguments then
    /// solve the `_`s their types mention from what they are as written.
    pub(crate) holes_by_arguments: Cell<usize>,
    /// The arguments written `_` of the applications `check::fallback_named`
    /// is elaborating, which `check::holes_by_arguments` would elaborate
    /// again after a failure. The retry can only change what a later
    /// argument makes of a `_`.
    pub(crate) holes_watched: RefCell<Vec<WatchedHole>>,
    /// How many times something `check::holes_by_arguments` elaborated
    /// again, or an argument checked once more with nothing put off, was
    /// accepted. Only grows: read before and after.
    pub(crate) holes_rescued: Cell<u64>,
    /// Whether `check::holes_by_arguments` elaborates a failed application
    /// again now: not while an argument is checked in place that is checked
    /// again after its application's expected type if it fails
    /// (`check::explicit_arg`, `check::lambda_arg`), where it would be tried
    /// again then with more known. Day 16 of 2020's `runsNotes` retried 816
    /// such calls, all failing again, at 326 million steps against the
    /// proof's 42 million. Nor, there, is a failing argument held
    /// ([`Decl::holds_put_off`]).
    pub(crate) holes_retry: Cell<HolesRetry>,
    /// Set when a retry or a held argument's check was put off
    /// ([`HolesRetry::Deferred`]), until the argument checked in place that
    /// put it off ends.
    pub(crate) holes_retry_skipped: Cell<bool>,
    /// Whether an argument that fails in place is not held for after its
    /// application's expected type but fails the argument around it, to be
    /// checked again with more known (`check::explicit_arg_failed`): set
    /// while an argument is checked in place that is checked again if it
    /// fails ([`HolesRetry::Deferred`]), and cleared again inside it while a
    /// held argument is checked after its own application's expected type
    /// (`check::finish_application`), where holding is what lets an
    /// argument that only that check fixes succeed. Held at every level,
    /// the nine nested `Parse.runsBind`s of 2020 day 16's `runsNotes` cost
    /// 40 million steps, the innermost elaborated 192 times; put off, 2.4
    /// million (SW-4582, SW-4595).
    pub(crate) holds_put_off: Cell<bool>,
    /// Whether a failure here isn't an error yet: an enclosing argument is
    /// being checked in place that is checked again, with more known, if it
    /// fails (`check::explicit_arg`, `check::lambda_arg`), or an enclosing
    /// call is elaborated one way that has another to fall back on. A
    /// lambda whose parameter's type is still unknown isn't inferred then
    /// (`check::lambda_arg`), as the type to come may not be the one its
    /// body gives alone: `x => x + 1` is `Nat → Nat`, and doesn't fit
    /// `Nat → {Fail} Nat` once inferred (SW-7992).
    pub(crate) checked_again: Cell<bool>,
    /// While a pipe that failed is elaborated once more as the call it stands
    /// for (`pipe::again_as_call`): every pipe inside is a call too.
    pub(crate) pipes_as_calls: Cell<bool>,
    /// While a value or local definition that writes a `{Partial}` type is
    /// elaborated once more in a partial recursive definition
    /// (`effects::allowing_own_calls`): each `{Partial}` row written there may
    /// also call the definition itself.
    pub(crate) own_calls_in_rows: Cell<bool>,
    /// The same, for the `{Partial}` rows that a name in the type stands for
    /// as well.
    pub(crate) own_calls_in_names: Cell<bool>,
    /// Above zero while a lambda is checked in place in an application
    /// elaborated again after a propagation by `_`s failed
    /// (`check::apply_args_postponing`): a lambda inside is not tried in
    /// place first, only after its application's expected type, so nested
    /// lambdas that fail aren't each checked twice per level (SW-2638).
    pub(crate) in_place_trial: Cell<usize>,
    /// Whether a nested lambda that fails in place waits for the one around it
    /// ([`LambdaWaits`]).
    pub(crate) lambda_waits: Cell<LambdaWaits>,
    /// Whether a proof given to a law whose lambdas are held waits with them
    /// for the law's goal (`check::fallback_holding_lambdas`).
    pub(crate) proof_waits: Cell<LambdaWaits>,
    /// Above zero while the proof of a lifted proof is elaborated
    /// (`lift::inside_proof`): the proofs `auto` finds and the tactics
    /// inside it stay in it, not theorems of their own.
    pub(crate) proof_depth: Cell<usize>,
    /// Set while asking whether an expression in a pure context performs
    /// anything besides calls whose result is in a bare row (`{e} b`, as
    /// `List.map`'s): those are elaborated as plain calls first, and the row
    /// is settled by unification (`check::pure_first`).
    pub(crate) bare_rows_pure: Cell<bool>,
    /// Set while asking whether an expression performs anything besides
    /// calls that can't be judged (`effects::unsure`).
    pub(crate) unjudged_pure: Cell<bool>,
    /// The effects pre-pass's answers for the declaration
    /// (`crate::performs_memo`).
    pub(crate) performs_memo: RefCell<crate::performs_memo::Memo>,
    /// The variables that large types in scope mention, kept for
    /// `check::ignorable_arguments` (`check::context_type_mentions`).
    pub(crate) context_mentions: RefCell<Vec<ContextMentions>>,
    /// Above zero while an application is elaborated again after failing,
    /// with an argument that is a list of numbers checked after the
    /// arguments after it, so they can say its element type
    /// (`check::retrying`).
    pub(crate) late_literals: Cell<usize>,
    /// The address of the condition whose `Bool` reading `logic::condition`
    /// is trying, or 0: a proposition there isn't decided into a `Bool` by
    /// `check::decide_to_bool`, as the condition's proposition reading does
    /// that its own way.
    pub(crate) condition: Cell<usize>,
    /// The addresses of the expressions a `Bool` isn't read as a proposition
    /// at, though one is expected there (`check::bool_as_prop`): a side of
    /// an `=` between propositions, and the operands of the `∧`, `∨` and `¬`
    /// that side is made of, where coercing would turn a comparison of
    /// `Bool`s into an equation between propositions; and the results of an
    /// `if`, `let` or `match` checked against `Prop`, which is coerced whole
    /// instead (`check::whole_test`).
    pub(crate) not_coerced: RefCell<Vec<usize>>,
    /// The short names written where a type is wanted (a type's head and
    /// its bare arguments): one of them that means both a type and its
    /// constructor of the same name is the type (`check::type_names`).
    pub(crate) type_names: RefCell<Vec<String>>,
    /// The `if` lines read as steps so far (`if_line.rs`): each line's span
    /// and its rest's, so an error found later in the rest (`E-DECREASING`)
    /// can say that the line gave it no fact.
    pub(crate) step_lines: RefCell<Vec<(Span, Span)>>,
    /// Whether a lint hint's trial of a rewritten form is running
    /// (`lint_fact_hints`): a shape inside it isn't tried again.
    pub(crate) in_hint_trial: Cell<bool>,
    /// In such a trial of an `if h:` without its name, the items of
    /// `arithmetic [...]` lists that are `h`: read as if not listed
    /// (`lint_if_name::bare_if_checks`).
    pub(crate) unlisted: RefCell<Vec<Span>>,
    /// Whether an arm that failed is being elaborated again with no type
    /// expected, to see whether its own type is another than the one an
    /// earlier arm gave the `match` (`note_arm_type`): an arm inside it
    /// isn't tried again that way.
    pub(crate) in_arm_probe: Cell<bool>,
    /// While a `match`, `if` or `let` in a proposition's place is read as one
    /// test (`check::infer::whole_test`): a statement about every value of a
    /// type, or about some value (`∃ (x ∈ xs) => p x`), isn't decided, though an
    /// instance could. Beside an arm that is a `Bool` (`| _ => True`) it is the
    /// proposition it says, and not a run of that instance (SW-9451).
    pub(crate) no_quantified_tests: Cell<bool>,
    /// Whether a call that failed is being elaborated again with an unknown
    /// for a parameter it may leave out (`left_out.rs`): a call inside it
    /// isn't tried that way.
    pub(crate) in_left_out_trial: Cell<bool>,
    /// The expression being checked against a type, by address: the error of
    /// a call that is this one is worded there, where the type is known, and
    /// not where it is inferred on the way (`left_out.rs`).
    pub(crate) call_checked: Cell<usize>,
    /// While `logic::condition` tries the `Bool` reading of a condition `a
    /// && b`: the address of `a`, and the conjunction that reading decides
    /// with its decision, once `logic::as_bool` has found them. A guard.
    pub(crate) conjunction: RefCell<Option<Conjunction>>,
    /// While an application checked against a known type is inferred
    /// (`check::fallback`): the address of its last written argument and
    /// that type, so a lambda argument that fails where its type still has
    /// unknowns is checked again once the application's type has been
    /// compared with it (`check::apply_args_postponing`). The second type is
    /// the first before it was forced (a call such as `Parse.Runs p …`, not
    /// its unfolding), for `check::settle_from_expected`.
    pub(crate) app_expected: RefCell<Option<AppExpected>>,
    /// The type [`check_value`](crate::check::check_value) is checking
    /// against, as written, when that is a call of a definition (`Grid`):
    /// [`Ctx::mismatch`] shows it instead of the unfolding the arms compare
    /// with, if the two print alike.
    pub(crate) written_expected: RefCell<Option<Value>>,
    /// The calls `check::settle_from_expected` gave type arguments from
    /// their expected type, in the body attempt being elaborated, also in
    /// parts of it later undone (which can only cost a retry not needed).
    /// If the attempt fails, it is made once more with nothing settled
    /// (`Elaborator::settle_retried`), which reads them.
    pub(crate) settled: RefCell<Vec<Settled>>,
    /// Where the arguments of calls are written, by the call, the definition
    /// it calls and the parameter's place, for an error about one
    /// (`check::argument_asked_of`).
    pub(crate) arguments_at: RefCell<HashMap<(Span, DefId, usize), Span>>,
    /// Set while `check::settle_from_expected` may give type arguments: in
    /// a body's first attempt (`Elaborator::settle_retried`), which is
    /// retried without if it fails.
    pub(crate) settling: Cell<bool>,
    /// While the body of a definition with `decreasing` is elaborated: what
    /// its recursive calls stand for (`decreasing.rs`).
    pub(crate) decreasing: RefCell<Option<decreasing::Active>>,
    /// While the members of a partial recursive group are described: their
    /// private recursion signature (`partial.rs`).
    pub(crate) recursion: Option<effects::Recursion>,
    /// While lifting, the `let`s each draft's terms are folded back to
    /// (`lift::Arounds`); empty otherwise.
    pub(crate) arounds: RefCell<lift::Arounds>,
    /// While a batch of drafts is resolved: what reading back each draft's
    /// body and goal gave (`lift::ReadBacks`); `None` otherwise.
    pub(crate) read_backs: RefCell<Option<lift::ReadBacks>>,
    /// Run bodies for lifted helpers that take a `let`'s value from their
    /// caller, set once the helper is final (`lift.rs`). A helper is final
    /// when its owner is, in the same declaration; one whose owner failed
    /// never is, and its entry is dropped with the declaration.
    pub(crate) pending_run_bodies: Vec<(DefId, Term)>,
    /// The run twins of this declaration's local definitions
    /// (`run_lets.rs`), for its final pass to route calls through.
    pub(crate) run_twins: Vec<crate::run_lets::RunTwin>,
    /// For this declaration's helpers that take `let`s as captures: each
    /// parameter's value, if it is a `let`'s, over the parameters before
    /// it (`lift.rs`), for the same final pass.
    pub(crate) run_seeds: Vec<(DefId, Vec<Option<Term>>)>,
    /// While a declaration is elaborated: its key, then the names of the
    /// local definitions being elaborated inside it, for their keys
    /// (`local.rs`).
    pub(crate) owner: RefCell<Vec<String>>,
    /// While a top-level declaration's body is elaborated: its declared type
    /// (and where it is), whose erasure decides whether `match reify` may be
    /// used in it (D1147, `reify.rs`). `None` elsewhere.
    pub(crate) body_type: RefCell<Option<(Value, Span)>>,
    /// Local definitions and `match`es admitted after an attempt at their
    /// owner's body failed, for the next attempt (`local.rs`).
    pub(crate) preadmitted: RefCell<lift::Preadmitted>,
    /// By declaration key: how many `match`es its type has, by the prefix
    /// they're numbered under, so that the body's are numbered after them
    /// (docs/proposals/syntax-conveniences.md §2.4). Written each time the
    /// type is elaborated and only read when the body's are lifted, so an
    /// attempt at the body that's undone or tried again numbers the same.
    /// A declaration's type and body are elaborated in the same
    /// declaration, and the row is written before it is read, so nothing
    /// later reads it: it isn't a table.
    pub(crate) signature_matches: HashMap<String, HashMap<String, usize>>,
    /// While the body of a declaration with an `unfolding` clause is
    /// elaborated: that clause, which each helper lifted from the body (a
    /// `match`, a local definition) gets too, opaque, so its body may use
    /// what the declaration's may (docs/proposals/opaque-definitions.md
    /// §6.4: a definition that unfolds others must be opaque). `None`
    /// elsewhere (`opaque.rs`).
    pub(crate) owner_unfolding: RefCell<Option<Rc<[DefId]>>>,
    /// The helpers [`Self::owner_unfolding`] made opaque that were admitted
    /// on their own, before their owner: the owner unfolds them.
    pub(crate) owner_helpers: RefCell<Vec<DefId>>,
    /// The local definitions lifted from the declaration (or group) being
    /// checked, bound in the module's scope once it's final.
    pub(crate) local_helpers: Vec<(String, DefId, Span)>,
    /// While a `rewrite` rule is elaborated (`rewrite.rs`), each `_` it
    /// makes, so `rewrite` can prove the premises left open.
    pub(crate) hole_log: RefCell<Option<Vec<LoggedHole>>>,
    /// While set, a signature's bare row variables get no divergence index:
    /// they stand for total rows only, as before stage 3 (D1215's re-check).
    pub(crate) total_rows_only: Cell<bool>,
    /// While a body is checked again to put its rows in order
    /// (`Elaborator::rows_in_order`): what each unknown row is given at
    /// once, where the first check gave it one ability after another
    /// (`effects::RowSeed`). Empty otherwise.
    pub(crate) row_seeds: RefCell<Vec<crate::effects::RowSeed>>,
    /// While a body is checked that can be checked again with its rows known
    /// from the start (`Elaborator::rows_known`): the seeds of the rows that
    /// were undone (`effects::keep_moved_open`).
    pub(crate) moved_open: RefCell<Option<Vec<crate::effects::RowSeed>>>,
    /// What a call does that settles as empty a row the code around has yet
    /// to work out (`Elaborator::rows_known`).
    pub(crate) outer_rows: Cell<crate::effects::OuterRows>,
    /// When a body that failed is checked with no type argument settled, or
    /// with its rows in order.
    pub(crate) settle_off: Cell<SettleOff>,
    /// The names of the `let`s in the body whose lambda was taken to perform
    /// nothing while the row it used was one the code around has yet to work
    /// out (`effects::note_let_rows`), in an attempt undone too: for the
    /// message, if the body fails.
    pub(crate) let_rows: RefCell<Vec<stitchwort_syntax::ast::Name>>,
    /// The propositions given where a value of any type was wanted
    /// (`"${a < b}"`), in an attempt undone too: for the message, if that
    /// needs an instance for `Prop` (`interfaces::decidable_note`).
    pub(crate) given_props: RefCell<Vec<crate::interfaces::GivenProp>>,
    /// The lists, `if`s and `match`es of a body whose items are functions
    /// with different abilities (`row_joins`).
    pub(crate) row_joins: RefCell<crate::row_joins::Joins>,
    /// Which check of the declaration's part this is, and the tactics with
    /// more to try.
    pub(crate) further: crate::further::Checks,
    /// The last `match` whose arms failed with an expression of it not
    /// found, and that expression's place among what it matches
    /// (`matching/one_by_one.rs`).
    pub(crate) unfound: Cell<Option<(Span, usize)>>,
    /// The `match`es made with propositions kept where a record's laws could
    /// be taken out instead (`matching/laws_first.rs`).
    pub(crate) laws_kept: RefCell<Vec<Span>>,
    /// Whether one of those is being made again with the laws taken out first.
    pub(crate) laws_first: Cell<bool>,
    /// Whether an instance's signature is being elaborated: there, a data
    /// type's `auto` parameter must be written as a variable
    /// (docs/proposals/interfaces.md §7.5).
    pub(crate) in_instance_signature: Cell<bool>,
    /// Whether the definitions being generated are those of a type that
    /// isn't abstract, or of an ability: an abstract type's home doesn't
    /// seal them, since they are that type's or ability's own, known by
    /// its declaration (`abstract_types.rs`).
    pub(crate) generating_unsealed: Cell<bool>,
    /// The key of the data type whose parameters, indices or fields are
    /// being elaborated: what says which abstract types' homes they are in
    /// (`abstract_types.rs`). Not [`Self::owner`], which also lets a term
    /// define helpers: a type declaration has none.
    pub(crate) declaring_type: RefCell<Option<String>>,
    /// While a tactic runs: where its `then`'s tactic is, whose goal it makes
    /// (`queue::run_tactic`).
    pub(crate) then_body: Cell<Option<Span>>,
    /// Whether a tactic is running once more, on its goal computed again
    /// (`queue::again_afresh`).
    pub(crate) running_afresh: Cell<bool>,
    /// Where each arm's leaves are in the case trees checked for the
    /// declaration being elaborated, for its generated equations
    /// (`equations.rs`, docs/proposals/function-equations.md §9 stage 1a).
    pub(crate) leaf_log: RefCell<equations::LeafLog>,
    /// What `equations.rs`'s probe saw: the context at an arm's leaf.
    pub(crate) arm_probe: RefCell<equations::ProbeState>,
    /// The local definitions elaborated in the declaration being checked,
    /// by key, for their equations once their owner is final.
    pub(crate) local_asts: RefCell<Vec<(String, ast::LocalDef)>>,
    /// Each lifted `match` whose scrutinee isn't a plain variable, such as
    /// `match (xs, n) with` or `match k + 0 with`: its span, how it was
    /// written, the variables it was built from, and whether it was a tuple,
    /// so a termination error inside it can say why (SW-941, SW-4803,
    /// `lift.rs`). A termination error's labels are at calls in the group
    /// being admitted, so only this declaration's matches can explain it.
    pub(crate) computed_matches: RefCell<Vec<ComputedMatch>>,
    /// The arms with a name written twice in their patterns, for a
    /// termination error in one to say that the body's name is the first
    /// occurrence (`lift.rs`).
    pub(crate) repeat_arms: RefCell<Vec<RepeatArm>>,
    /// The calls of lifted `match` helpers the printer showed as
    /// `(match … with …)`, by that text, so `explain_lifted` finds which
    /// `match` a message means. Kept between declarations like
    /// [`Self::stuck_on_goal`] (the messages are explained after the
    /// declaration is done), and emptied as the next one starts.
    pub(crate) matches_shown: RefCell<Vec<(String, DefId)>>,
    /// The helpers of the declaration's `match`es that call it, or one
    /// defined together with it, so that they are defined with it too: each
    /// with what a message about it says of that (`lift::waits_for`). Kept
    /// between declarations as [`Self::matches_shown`] is.
    pub(crate) matches_waiting: Vec<(DefId, String)>,
    /// The local definitions that the last attempt at the body lifted to be
    /// defined together with it, since they call it or one defined with it:
    /// each by its name, with that of what it calls, as
    /// `local::Preadmission::waiting` has those of an attempt that failed
    /// before it lifted any. For messages. Emptied as an attempt starts.
    pub(crate) locals_waiting: Vec<(String, String)>,
    /// The characters whose patterns became number patterns (by span), so
    /// a missing case can be reported as characters. Cleared with the rest of
    /// the declaration's state ([`Decl::reset`]).
    pub(crate) char_patterns: RefCell<HashMap<Span, char>>,
    /// The spans of the number patterns on a `Byte`, which became number
    /// patterns on its value, so a missing case among them is reported as
    /// bytes and its example is one (at most 255). Cleared per declaration,
    /// like [`Self::char_patterns`].
    pub(crate) byte_patterns: RefCell<HashSet<Span>>,
    /// The spans of the patterns a text pattern was expanded to (its list
    /// cells and each of its characters), each to the text pattern's own
    /// span, so that a case left out among them is reported as a text one
    /// (docs/proposals/text-patterns.md §4.4). Cleared per declaration, like
    /// [`Self::char_patterns`].
    pub(crate) text_spans: RefCell<HashMap<Span, Span>>,
    /// The text patterns that fixed a column of a type not yet known to
    /// `Text`, so that a later mismatch of `Text` with something else can
    /// point at them (SW-3295). Cleared per declaration.
    pub(crate) text_fallbacks: RefCell<Vec<Span>>,
    /// The variables (by level) such a pattern fixed to `Text`, each with
    /// its pattern, and the uses of them noted so far (SW-3315): a mismatch
    /// at a use gets the pattern's label whichever side is the `Text`.
    pub(crate) text_fixed_vars: RefCell<Vec<(usize, Span)>>,
    pub(crate) text_fixed_uses: RefCell<Vec<(Span, Span)>>,
    /// The guarded rows' `else` trees made so far by the pattern match being
    /// compiled, which bound how much a guard may copy (`MAX_GUARD_NODES`).
    pub(crate) guard_nodes: Cell<usize>,
    /// How deep the checker is in a guard chain checked only for its arms'
    /// errors, its term thrown away (the chain's case is impossible): a
    /// case filled in at its end isn't lifted into a helper there.
    pub(crate) errors_only: Cell<usize>,
    /// How deep the checker is in a `match` checked again for its cases
    /// alone (`deletable`): an arm's body stands for itself unchecked.
    pub(crate) coverage_only: Cell<usize>,
    /// Above zero while an error is made only to be tested (`only_tested`):
    /// its caller reads its code and message, if anything, and throws the
    /// rest away. Its labels and notes are left out: they cost more than
    /// the test (a failed `byComputing`'s read-backs and printing), and
    /// some search the session for what to suggest (an instance's named
    /// alternatives, a lifted `match`'s branch equations), which the read
    /// recorder notes as reads of their own.
    pub(crate) only_tested: Cell<usize>,
    /// Whether a definition's arms are compiled again for its equations: if
    /// that runs out they aren't made, and the arms after aren't looked at
    /// for errors to tell (`arms_after_stop`).
    pub(crate) recomputing_leaves: Cell<bool>,
    /// The scrutinees (by span) of unnamed generalised `match`es whose
    /// arms met a comparison that the `match`'s equation would have
    /// carried a proof across: such a `match` checks its arms again with a
    /// hidden equation if they failed (`matching::in_arms_or_equation`,
    /// docs/proposals/match-refinement.md R2). Kept across attempts on
    /// purpose: the attempt that wanted the equation is undone before the
    /// `match` reads it.
    pub(crate) equation_wanted: RefCell<Vec<Span>>,
    /// For each unnamed generalised `match` (by its span and its first
    /// unnamed scrutinee's) whose arms made an `[auto]` argument that
    /// wanted its equation (effectful-let-facts.md (c3)), and for each goal
    /// and hypotheses it met (`matching::wanted_context`): whether checking
    /// them with the equation bound was kept, or which enclosing equations
    /// were missing when it wasn't. A `match` checked again in the same
    /// declaration against the same goal and hypotheses goes by it
    /// (`matching::with_hidden_equation`), so nested retries cost a check
    /// per level, not one per combination.
    pub(crate) auto_equation: RefCell<crate::matching::AutoMemo>,
    /// The spans of the `[auto]` calls that still wanted an unnamed
    /// `match`'s equation after it was bound: the equation was tried and
    /// didn't help, so naming the `match` wouldn't either (E-AUTO-STUCK
    /// leaves that suggestion out), each with the error the proof ended in
    /// with the equation bound, once it has (E-AUTO-STUCK reports it when
    /// it is more specific than the first way's).
    pub(crate) auto_equation_failed:
        RefCell<stitchwort_core::collections::HashMap<Span, Option<stitchwort_syntax::Diagnostic>>>,
    /// For an `if` on a `Bool` test checked again with the test's fact and
    /// kept plain, since that failed too (`check::check_if_in`): the
    /// `[auto]` argument the plain way fails at first, by its call's span and
    /// its error's message (two arguments of one call share the span), with
    /// the error at the later one the retry failed at, having proved the
    /// first. That is the one to report: the first is no mistake of the
    /// program's.
    pub(crate) if_retry_failed: RefCell<
        stitchwort_core::collections::HashMap<(Span, String), stitchwort_syntax::Diagnostic>,
    >,
    /// For each unnamed generalised `match` (by its span and its first
    /// unnamed scrutinee's) whose arms failed and wanted its equation
    /// (match-refinement.md R2), and for each goal and hypotheses it met
    /// (`matching::wanted_context`): how checking them again with the
    /// equation bound went, and in which contexts of enclosing equations.
    /// A `match` checked again in the same declaration against the same
    /// goal and hypotheses goes by it (`matching::with_hidden_equation`),
    /// so a chain of them isn't checked three times per level.
    pub(crate) wanted_equation: RefCell<crate::matching::WantedMemo>,
    /// The conditions (by span) of the guards whose refined arms are being
    /// checked (`matching::refined_guard`): a `rewrite` in them that finds
    /// nothing because the refinement already replaced the condition is a
    /// warning, not an error (`L-REWRITE-UNNEEDED`, D3701).
    pub(crate) guard_refined: RefCell<Vec<Span>>,
    /// Above 0 while a guarded proof arm whose refined split failed is
    /// checked again unrefined (`check::check_guard_if`): the guards inside
    /// don't refine either.
    pub(crate) unrefined_guards: Cell<usize>,
    /// Above 0 while a refined split is checked again for its errors, after
    /// the unrefined one failed too: the guards inside don't retry.
    pub(crate) guard_no_retry: Cell<usize>,
    /// Above 0 while the branches of a plain `if` on a `Bool` are checked
    /// without the test's fact (`check::check_if_in`): the `if`s inside
    /// are checked plainly and not asked about their `auto`s, since the
    /// outer one asks about every `auto` made inside it and, if one finds
    /// nothing, checks them again with its fact. So a failing chain of
    /// `else if`s costs a few checks per level, not two to the power of
    /// its depth.
    pub(crate) plain_bool_ifs: Cell<usize>,
    /// How many guarded arms with a `Bool` condition are being checked, in the
    /// second check, without the condition's fact (`check::guard_with_fact`):
    /// the guards inside aren't checked again with theirs, as for
    /// [`Decl::plain_bool_ifs`].
    pub(crate) plain_bool_guards: Cell<usize>,
    /// The clauses of a `match reify` being checked. Each one is required
    /// whatever its case, so `W-UNREACHABLE` doesn't offer to delete them
    /// (`reify.rs`, `families.rs`).
    pub(crate) keep_arms: RefCell<Vec<Span>>,
    /// The arms a `W-UNREACHABLE` ("this case can't happen") isn't offered
    /// for, because some check of their `match` found the case possible or
    /// couldn't delete the arm. A `match` in an arm that is split further
    /// (`match z, xs` with an arm `z, [x, ..rest]`) is checked once for each
    /// case of the split, and an arm ruled out in one may not be in the
    /// next: offering each check's arms would delete them all.
    pub(crate) kept_by_a_check: RefCell<Vec<Span>>,
    /// Where the body being checked may build a test fact from a proof of
    /// its reading, what it built, and where it wrote `.read`
    /// (`build.rs`). Kept across the attempts at one body on purpose: a
    /// failed attempt is what adds a place.
    pub(crate) builds: RefCell<crate::build::Builds>,
    /// Where an `a != b` was written with the ASCII `!=` (not the Unicode
    /// `≠`): the `!=` note quotes the source, so it is given only where the
    /// source wrote `!=` (SW-3125). Unlike [`Self::builds`], a declaration's
    /// type keeps it visible while its body is checked.
    pub(crate) ne_ascii: RefCell<Vec<Span>>,
    /// What the goal `rewrite`s being checked noted of the places their
    /// rules took, for the second try at another place and the note on a
    /// failure (`rewrite.rs`, `as_written_first`): empty outside them.
    pub(crate) rewrite_places: RefCell<crate::rewrite::Places>,
    /// The failed instance the last instance search reached, if any: a
    /// derive records it so a use waits for it (SW-3078).
    pub(crate) failed_instance: RefCell<Option<DefId>>,
    /// While a generalised `match`'s (`cases`') alternatives are checked:
    /// the proofs it took out of its goal, each with the level of the
    /// variable standing for it and where it was written, so that a goal
    /// shown at an arm writes the proof as written (`h n`), not by the
    /// variable's compiler-made name (`proof`) (SW-6899, display only).
    pub(crate) taken_proofs: RefCell<Vec<crate::matching::TakenProof>>,
    /// While a search pattern is elaborated: its rows with abilities left
    /// open (`effects::open_row_type`); `None` otherwise, when `_` in a row
    /// is an error.
    pub(crate) search_rows: RefCell<Option<Vec<crate::search::RowHole>>>,
    /// The long searches of `cases` that failed, which the retries of the
    /// proof around them would make again (`cases_failed.rs`). Kept across
    /// the attempts at one body on purpose.
    pub(crate) failed_cases: RefCell<crate::cases_failed::FailedCases>,
    /// Which `cases` ran out, and whether the body is being checked again for
    /// them ([`crate::cases_followed`]).
    pub(crate) cases_followed: crate::cases_followed::Followed,
    /// What the checks of the body only noted, and whether it is being checked
    /// once more for that ([`crate::last_check`]).
    pub(crate) last_check: crate::last_check::LastCheck,
    /// The failed `match`es that may be on the wrong expression, and the look
    /// at them for the message ([`crate::said_where`]).
    pub(crate) said_where: crate::said_where::SaidWhere,
    /// The `if`s whose first branch failed, and whether the body is being
    /// checked again for the other ([`crate::both_branches`]).
    pub(crate) both_branches: crate::both_branches::BothBranches,
    /// The cases missing from its `match`es, while they are tried for the
    /// message ([`crate::closed_arms`]).
    pub(crate) closed_arms: crate::closed_arms::ClosedArms,
    /// The messages that say the way to a case, with the cases, for the
    /// declaration's errors (`case_path.rs`). Kept across the attempts at one
    /// body, less those that mention a definition since forgotten.
    pub(crate) case_lines: RefCell<crate::case_path::CaseLines>,
    /// Which part of a tuple of proofs the body failed in, while it is
    /// elaborated again other ways (`failed_part.rs`). Set and put back
    /// around one run at the body.
    pub(crate) failed_part: crate::failed_part::FailedPart,
    /// The arms of `match`es that failed in the attempt at the body being
    /// made, which a way of elaborating them that is undone if it fails
    /// needn't check again (`known_arms.rs`).
    pub(crate) known_arms: crate::known_arms::KnownArms,
}

/// A `_` made while a `rewrite` rule is elaborated ([`Decl::hole_log`]).
pub(crate) struct LoggedHole {
    /// Its metavariable, applied to the variables in scope, and the type
    /// expected of it.
    pub(crate) hole: Term,
    pub(crate) ty: Value,
    /// The `let`s of the context it was made in, by level: one entry for
    /// each variable. That needn't be the rule's context, nor one under it:
    /// a check that a `let`'s value left waiting is resumed by the rule that
    /// uses the `let` (`Elaborator::resume_adopting`), in its own.
    pub(crate) lets: Vec<Option<Rc<crate::check::LetDef>>>,
}

/// [`Decl::conjunction`].
/// A call `check::settle_from_expected` gave a type argument from its
/// expected type (`Decl::settled`).
pub(crate) struct Settled {
    /// The call, or its arguments.
    pub(crate) span: Span,
    /// The first parameter given and the type it was given, for the note
    /// made if the call fails.
    pub(crate) param: stitchwort_core::Name,
    pub(crate) given: Value,
    /// How many metavariables there were when `given` was noted: it may
    /// mention any below that.
    pub(crate) metas: usize,
    /// Set when the attempt that noted it was undone and dropped the
    /// metavariables `given` may mention (`Elaborator::restore_attempt`): it
    /// still counts as a settled call, but can't be printed.
    pub(crate) undone: bool,
    /// `given` printed, set with `note`: to tell whether an error is about it.
    pub(crate) given_shown: Option<String>,
    /// What an error from the call is given if the body fails with it,
    /// made when the call fails, while its unknowns are still solved.
    pub(crate) note: Option<String>,
}

/// [`Decl::context_mentions`]: a type of a variable in scope, the unknowns
/// its read-back depends on with their solutions then
/// (`check::unknowns_in`), and the levels of the variables it mentions read
/// back.
pub(crate) struct ContextMentions {
    pub(crate) ty: Value,
    pub(crate) unknowns: Vec<(usize, Option<Value>)>,
    pub(crate) levels: Rc<[usize]>,
}

pub(crate) struct Conjunction {
    /// The address of the condition's left operand.
    pub(crate) lhs: usize,
    /// The conjunction of the operands and its decision.
    pub(crate) found: Option<(Term, Term)>,
}

impl Decl {
    /// Notes the `a != b` written `!=` at `span` (SW-3125).
    pub(crate) fn note_ne_ascii(&self, span: Span) {
        let mut spans = self.ne_ascii.borrow_mut();
        if !spans.contains(&span) {
            spans.push(span);
        }
    }

    /// Whether an `a != b` written `!=` (not `≠`) starts at `span`.
    pub(crate) fn wrote_ascii_ne_at(&self, span: &Span) -> bool {
        self.ne_ascii.borrow().contains(span)
    }

    /// Empties everything but [`Self::failed_mentioned`] and
    /// [`Self::stuck_on_goal`].
    pub(crate) fn reset(&mut self) {
        let failed_mentioned = self.failed_mentioned.get();
        let stuck_on_goal = self.stuck_on_goal.take();
        let matches_shown = self.matches_shown.take();
        let matches_waiting = std::mem::take(&mut self.matches_waiting);
        *self = Decl {
            matches_shown: RefCell::new(matches_shown),
            matches_waiting,
            failed_mentioned: Cell::new(failed_mentioned),
            stuck_on_goal: RefCell::new(stuck_on_goal),
            ..Decl::default()
        };
    }

    /// Empties everything, the flags too: a rewind.
    pub(crate) fn rewind(&mut self) {
        self.reset();
        self.failed_mentioned.set(false);
        self.stuck_on_goal.take();
        self.matches_shown.take();
        self.matches_waiting.clear();
    }

    /// The first field that isn't empty, if any: none should be between
    /// declarations, where a rewind mark is taken.
    pub(crate) fn leftover(&self) -> Option<&'static str> {
        let Decl {
            // Kept between declarations on purpose (see its doc).
            failed_mentioned: _,
            stuck_on_goal: _,
            matches_shown: _,
            matches_waiting: _,
            locals_waiting,
            sides_capture,
            arm_reach,
            failed_arms,
            made_up_types,
            header_literals,
            header_rows,
            bool_statement,
            bool_result_hints,
            no_propagation,
            no_hole_propagation,
            no_variable_propagation,
            variable_propagation,
            variable_plans,
            settle_propositions,
            proposition_waited,
            proposition_differs,
            no_argument_propagation,
            no_holding,
            holes_by_arguments,
            holes_watched,
            holes_rescued: _,
            holes_retry,
            holes_retry_skipped,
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
            performs_memo,
            context_mentions,
            late_literals,
            condition,
            not_coerced,
            type_names,
            step_lines,
            in_hint_trial,
            unlisted,
            in_arm_probe,
            no_quantified_tests,
            in_left_out_trial,
            call_checked,
            conjunction,
            app_expected,
            written_expected,
            settled,
            arguments_at,
            settling,
            decreasing,
            recursion,
            arounds,
            read_backs,
            pending_run_bodies,
            run_twins,
            run_seeds,
            owner,
            body_type,
            preadmitted,
            signature_matches,
            owner_unfolding,
            owner_helpers,
            local_helpers,
            hole_log,
            total_rows_only,
            row_seeds,
            moved_open,
            outer_rows,
            settle_off,
            let_rows,
            given_props,
            row_joins,
            further,
            unfound,
            laws_kept,
            laws_first,
            in_instance_signature,
            generating_unsealed,
            declaring_type,
            then_body,
            running_afresh,
            leaf_log,
            arm_probe,
            local_asts,
            computed_matches,
            repeat_arms,
            char_patterns,
            byte_patterns,
            text_spans,
            text_fallbacks,
            text_fixed_vars,
            text_fixed_uses,
            guard_nodes,
            errors_only,
            coverage_only,
            only_tested,
            recomputing_leaves,
            equation_wanted,
            auto_equation,
            auto_equation_failed,
            if_retry_failed,
            wanted_equation,
            guard_refined,
            unrefined_guards,
            guard_no_retry,
            plain_bool_ifs,
            plain_bool_guards,
            keep_arms,
            kept_by_a_check,
            builds,
            ne_ascii,
            rewrite_places,
            failed_instance,
            taken_proofs,
            search_rows,
            failed_cases,
            cases_followed,
            last_check,
            said_where,
            both_branches,
            closed_arms,
            case_lines,
            failed_part,
            known_arms,
        } = self;
        let fields = [
            ("locals_waiting", locals_waiting.is_empty()),
            ("sides_capture", sides_capture.borrow().is_empty()),
            ("arm_reach", arm_reach.borrow().is_empty()),
            ("failed_arms", failed_arms.borrow().is_empty()),
            ("made_up_types", made_up_types.borrow().is_empty()),
            ("header_literals", header_literals.borrow().is_empty()),
            ("header_rows", header_rows.borrow().is_empty()),
            ("bool_statement", bool_statement.get().is_none()),
            ("bool_result_hints", bool_result_hints.borrow().is_empty()),
            ("no_propagation", no_propagation.get() == 0),
            ("no_hole_propagation", no_hole_propagation.get() == 0),
            (
                "no_variable_propagation",
                no_variable_propagation.get() == 0,
            ),
            ("variable_propagation", !variable_propagation.get()),
            ("variable_plans", variable_plans.get() == 0),
            ("settle_propositions", !settle_propositions.get()),
            ("proposition_waited", !proposition_waited.get()),
            ("proposition_differs", !proposition_differs.get()),
            (
                "no_argument_propagation",
                no_argument_propagation.get() == 0,
            ),
            ("no_holding", no_holding.get() == 0),
            ("holes_by_arguments", holes_by_arguments.get() == 0),
            ("holes_watched", holes_watched.borrow().is_empty()),
            ("holes_retry", holes_retry.get() == HolesRetry::Now),
            ("holes_retry_skipped", !holes_retry_skipped.get()),
            ("holds_put_off", !holds_put_off.get()),
            ("checked_again", !checked_again.get()),
            ("pipes_as_calls", !pipes_as_calls.get()),
            ("own_calls_in_rows", !own_calls_in_rows.get()),
            ("own_calls_in_names", !own_calls_in_names.get()),
            ("in_place_trial", in_place_trial.get() == 0),
            ("lambda_waits", lambda_waits.get() == LambdaWaits::Unasked),
            ("proof_waits", proof_waits.get() == LambdaWaits::Unasked),
            ("proof_depth", proof_depth.get() == 0),
            ("bare_rows_pure", !bare_rows_pure.get()),
            ("unjudged_pure", !unjudged_pure.get()),
            ("performs_memo", performs_memo.borrow().is_empty()),
            ("context_mentions", context_mentions.borrow().is_empty()),
            ("late_literals", late_literals.get() == 0),
            ("condition", condition.get() == 0),
            ("not_coerced", not_coerced.borrow().is_empty()),
            ("type_names", type_names.borrow().is_empty()),
            ("step_lines", step_lines.borrow().is_empty()),
            ("in_hint_trial", !in_hint_trial.get()),
            ("unlisted", unlisted.borrow().is_empty()),
            ("in_arm_probe", !in_arm_probe.get()),
            ("no_quantified_tests", !no_quantified_tests.get()),
            ("in_left_out_trial", !in_left_out_trial.get()),
            ("call_checked", call_checked.get() == 0),
            ("conjunction", conjunction.borrow().is_none()),
            ("app_expected", app_expected.borrow().is_none()),
            ("written_expected", written_expected.borrow().is_none()),
            ("settled", settled.borrow().is_empty()),
            ("arguments_at", arguments_at.borrow().is_empty()),
            ("settling", !settling.get()),
            ("decreasing", decreasing.borrow().is_none()),
            ("recursion", recursion.is_none()),
            ("arounds", arounds.borrow().is_empty()),
            ("read_backs", read_backs.borrow().is_none()),
            ("pending_run_bodies", pending_run_bodies.is_empty()),
            ("run_twins", run_twins.is_empty()),
            ("run_seeds", run_seeds.is_empty()),
            ("owner", owner.borrow().is_empty()),
            ("body_type", body_type.borrow().is_none()),
            ("preadmitted", preadmitted.borrow().is_clear()),
            ("signature_matches", signature_matches.is_empty()),
            ("owner_unfolding", owner_unfolding.borrow().is_none()),
            ("owner_helpers", owner_helpers.borrow().is_empty()),
            ("local_helpers", local_helpers.is_empty()),
            ("hole_log", hole_log.borrow().is_none()),
            ("total_rows_only", !total_rows_only.get()),
            ("row_seeds", row_seeds.borrow().is_empty()),
            ("moved_open", moved_open.borrow().is_none()),
            ("outer_rows", outer_rows.get() == Default::default()),
            ("settle_off", settle_off.get() == Default::default()),
            ("let_rows", let_rows.borrow().is_empty()),
            ("given_props", given_props.borrow().is_empty()),
            ("row_joins", row_joins.borrow().is_unused()),
            ("further", further.is_empty()),
            ("unfound", unfound.get().is_none()),
            ("laws_kept", laws_kept.borrow().is_empty()),
            ("laws_first", !laws_first.get()),
            ("in_instance_signature", !in_instance_signature.get()),
            ("generating_unsealed", !generating_unsealed.get()),
            ("declaring_type", declaring_type.borrow().is_none()),
            ("then_body", then_body.get().is_none()),
            ("running_afresh", !running_afresh.get()),
            ("leaf_log", leaf_log.borrow().is_empty()),
            ("arm_probe", arm_probe.borrow().is_empty()),
            ("local_asts", local_asts.borrow().is_empty()),
            ("computed_matches", computed_matches.borrow().is_empty()),
            ("repeat_arms", repeat_arms.borrow().is_empty()),
            ("char_patterns", char_patterns.borrow().is_empty()),
            ("byte_patterns", byte_patterns.borrow().is_empty()),
            ("text_spans", text_spans.borrow().is_empty()),
            ("text_fallbacks", text_fallbacks.borrow().is_empty()),
            ("text_fixed_vars", text_fixed_vars.borrow().is_empty()),
            ("text_fixed_uses", text_fixed_uses.borrow().is_empty()),
            ("guard_nodes", guard_nodes.get() == 0),
            ("errors_only", errors_only.get() == 0),
            ("coverage_only", coverage_only.get() == 0),
            ("only_tested", only_tested.get() == 0),
            ("recomputing_leaves", !recomputing_leaves.get()),
            ("equation_wanted", equation_wanted.borrow().is_empty()),
            ("auto_equation", auto_equation.borrow().is_empty()),
            (
                "auto_equation_failed",
                auto_equation_failed.borrow().is_empty(),
            ),
            ("if_retry_failed", if_retry_failed.borrow().is_empty()),
            ("wanted_equation", wanted_equation.borrow().is_empty()),
            ("guard_refined", guard_refined.borrow().is_empty()),
            ("unrefined_guards", unrefined_guards.get() == 0),
            ("guard_no_retry", guard_no_retry.get() == 0),
            ("plain_bool_ifs", plain_bool_ifs.get() == 0),
            ("plain_bool_guards", plain_bool_guards.get() == 0),
            ("keep_arms", keep_arms.borrow().is_empty()),
            ("kept_by_a_check", kept_by_a_check.borrow().is_empty()),
            ("builds", builds.borrow().is_empty()),
            ("ne_ascii", ne_ascii.borrow().is_empty()),
            ("rewrite_places", rewrite_places.borrow().is_empty()),
            ("failed_instance", failed_instance.borrow().is_none()),
            ("taken_proofs", taken_proofs.borrow().is_empty()),
            ("search_rows", search_rows.borrow().is_none()),
            ("failed_cases", failed_cases.borrow().is_empty()),
            ("cases_followed", cases_followed.is_empty()),
            ("last_check", last_check.is_empty()),
            ("said_where", said_where.is_empty()),
            ("both_branches", both_branches.is_empty()),
            ("closed_arms", closed_arms.is_empty()),
            ("case_lines", case_lines.borrow().is_empty()),
            ("failed_part", failed_part.is_empty()),
            ("known_arms", known_arms.is_empty()),
        ];
        fields
            .into_iter()
            .find(|(_, empty)| !empty)
            .map(|(name, _)| name)
    }
}

/// The application [`Decl::app_expected`] describes: the address of
/// its last written argument, the type expected of it, forced and as
/// written, and whether its lambdas wait for that type without a trial in
/// place (`check::infer_expecting`).
pub(crate) struct AppExpected {
    pub(crate) key: usize,
    pub(crate) expected: Value,
    pub(crate) named: Value,
    pub(crate) hold_lambdas: bool,
}
