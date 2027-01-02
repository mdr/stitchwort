//! The elaborator's type checker: checks surface expressions while turning them
//! into core terms, inserting implicit arguments as metavariables and solving
//! them by unification. Its output is re-checked by the kernel.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::goals::StepForm;
use crate::kernel;
use crate::queue::TestPlace;
use crate::state::AppExpected;
use crate::state::{HolesRetry, LambdaWaits};
use stitchwort_core::budget::{Phase, ResourceError, step_phases};
use stitchwort_core::chars::{self as compact, Chars};
use stitchwort_core::partial::Primitive;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Closure, Head, apply, eval, force, quote_at_most, unused};
use stitchwort_core::{DataId, Ev, Icit, MAX_LEVEL, Name, Sort, Term, Value, pretty};
use stitchwort_syntax::ast::{
    Alt, BinOp, Bracket, Expr, MatchKind, Mode, Name as AstName, NegForm, NodeId, Pattern, SECTION,
    Scrutinee,
};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::unify::{ByUnknown, unify};
use crate::{Elaborator, Global, effects, records, scope};

pub type Result<T> = std::result::Result<T, Diagnostic>;

/// The name the elaborator's depth guards report. Each function the
/// elaborator recurses through over syntax or terms (`infer`, `check`,
/// `may_perform`, …) checks it has stack left first
/// (docs/proposals/stack-safe-evaluation.md).
pub(crate) const PASS: &str = "elaborator";

/// How many elements of a list literal are written as one `Cons` chain when
/// it's too long to be one; then it's several chains joined by `append`s
/// (SW-62).
const LITERAL_CHUNK: usize = 64;

/// The stack a `Cons` chain costs per element, rounded up from what was
/// measured on 2026-10-22: about 1,850 bytes of the limit's stack (a limit of
/// 1.2 MB took 640 elements, 50 MB took 27,136, checking and running `main`).
/// A literal whose chain would use more than the limit's stack is chunked.
const LITERAL_BYTES: usize = 2400;

/// `k` in superscript digits, numbering names shown alike: `¹`, `¹²`.
fn superscript(k: usize) -> String {
    const DIGITS: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    (k.to_string().chars())
        .map(|d| DIGITS[d.to_digit(10).unwrap_or(0) as usize])
        .collect()
}

/// The name a repeat's hidden binder `%repeat<k>.<x>` stands for, `x`. A
/// goal shows it as any variable that can't be referred to, with a dagger:
/// `x✝`, numbered from the innermost out when several are alike
/// (docs/proposals/equality-patterns.md §2.6).
pub(crate) fn repeat_base(text: &str) -> Option<&str> {
    let rest = text.strip_prefix(stitchwort_syntax::ast::REPEAT_PREFIX)?;
    let (k, x) = rest.split_once('.')?;
    k.parse::<usize>().ok().map(|_| x)
}

/// One side of a failed comparison, for the notes in its message: each
/// readback ([`Ctx::normal_of`], [`Ctx::shown_of`]) is made the first time a
/// note asks and shared by the rest, since a big side takes long to read
/// back (SW-2600).
pub(crate) struct NoteSide<'a> {
    value: &'a Value,
    normal: std::cell::OnceCell<Option<Term>>,
    shown: std::cell::OnceCell<Option<Term>>,
}

impl<'a> NoteSide<'a> {
    pub(crate) fn new(value: &'a Value) -> Self {
        NoteSide {
            value,
            normal: std::cell::OnceCell::new(),
            shown: std::cell::OnceCell::new(),
        }
    }
}

/// The part of a [`Ctx`]'s binding state that only `Ctx`'s methods change,
/// so that each change keeps [`Ctx::identity`] right: read through
/// `Deref`, never written outside this module.
pub struct Frozen<T>(Vec<T>);

impl<T> std::ops::Deref for Frozen<T> {
    type Target = Vec<T>;
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<'a, T> IntoIterator for &'a Frozen<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// For a context whose `scope` is long: the last position of each name's
/// hash in its first `len` names, kept as names are added at the end and
/// dropped when the scope is cut or rewritten. Without it, the effects
/// pre-pass scanned the whole scope for every name in the rest of a block,
/// at every `let` of the block: cubic in a block's length (SW-2021); and
/// rebuilt at every `let`, quadratic (SW-7133).
struct ScopeIndex {
    len: usize,
    last: stitchwort_core::collections::HashMap<u64, usize>,
}

/// Which of a context's first `len` variables may hold a dictionary, for
/// [`Ctx::dictionary_levels`]: the rest have types that are, as values,
/// already a non-interface type former, a function type, a sort, an
/// equation or stuck on a variable. Forcing such a value returns it as it
/// is, whatever metavariables are solved later, and whether a data type is
/// an interface can't change while the elaborator is borrowed by a `Ctx`,
/// so they stay excluded until their slot's type is replaced. Kept as
/// variables are added; cut by [`Ctx::reset`] and dropped by every other
/// change of `types`. Without it, every interface method use (each `+`)
/// looked at the type of every variable in scope: quadratic in a long
/// `let` block (SW-7297).
#[derive(Default)]
struct DictionaryScan {
    len: usize,
    open: Vec<usize>,
}

/// How long a scope has to be for [`Ctx::scope_position`] to index it.
const INDEXED_SCOPE: usize = 64;

pub(crate) fn name_hash(name: &str) -> u64 {
    use std::hash::BuildHasher;
    stitchwort_core::collections::Fixed::default().hash_one(name)
}

/// The next identity [`Ctx::identity`] hands out. One counter for all
/// contexts, so identities from different contexts (a saved one resumed
/// later) never collide.
static NEXT_IDENTITY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

fn fresh_identity() -> u64 {
    NEXT_IDENTITY.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// A scrutinee of a `match` whose alternatives are being checked
/// ([`Ctx::scrutinees`] says what each part is).
pub(crate) type ArmScrutinee = (usize, Term, Span, usize, Option<usize>);

pub struct Ctx<'e> {
    pub e: &'e Elaborator,
    /// Names the variables, types, scope and local definitions as they are
    /// now: fresh on every new binding and every wholesale change of them,
    /// and restored by [`Ctx::reset`] and by putting a saved narrowing back,
    /// so equal identities mean equal contexts ([`Ctx::identity`]).
    identity: u64,
    /// The identity given by the last wholesale change of the values, types,
    /// scope or written types (not by a push or a truncation): a
    /// [`Ctx::reset`] can bring back its mark's identity only if this is
    /// still what the mark saw.
    epoch: u64,
    /// What each variable evaluates to (inside a case branch, the matched
    /// variable is the constructor value).
    pub env: Frozen<Value>,
    pub types: Frozen<Value>,
    /// For each variable, from which level a case split's refinement gives
    /// its value and type back as they are (`kernel::substitution_reach`),
    /// so that a split of a variable at or above it skips it
    /// ([`Ctx::refined`]). A cache: it holds only what's true of `env` and
    /// `types` as they are, so every change to them changes it too, and a
    /// length other than theirs means nothing is known.
    ///
    /// Invariant: an entry other than `Unknown` was worked out from the
    /// current `env[l]`, `types[l]` and the facts (`Apart`) of the
    /// variables below `l`. So every mutation of `env` or `types` must
    /// clear the cache, reset the entries it touches to `Unknown`, or carry
    /// over the entries of values that came back as they were (as
    /// `set_values`, `set_type`, `narrow_with_reach` and the pushes do).
    /// A stale entry makes a split skip a variable it should refine; debug
    /// builds catch that in `kernel::refine_in`.
    reach: Vec<VarReach>,
    /// Whether variable 0 is bound for the elaborator's own use with a
    /// closed type that no split needs to refine
    /// ([`Ctx::bind_first_unrefined`]).
    first_unrefined: bool,
    /// Display names, for error messages.
    pub names: Frozen<Name>,
    /// Each variable's type as written, where known: a term in the context
    /// of the variables before it. Dot notation finds a namespace from it
    /// (docs/proposals/namespaces.md §4.8), since `types` may have unfolded
    /// a nickname like `Price = Nat`.
    pub written: Frozen<Option<crate::dot::Written>>,
    /// Names that can be referred to, and the level each refers to.
    pub(crate) scope: Frozen<(String, usize)>,
    /// Where each name is last in a long `scope`, for [`Ctx::scope_position`].
    scope_index: std::cell::RefCell<Option<ScopeIndex>>,
    /// The variables that may hold a dictionary, for [`Ctx::dictionary_levels`].
    dictionary_scan: std::cell::RefCell<DictionaryScan>,
    /// How each variable was bound: an implicit or `auto` parameter keeps
    /// its kind when a local definition captures it
    /// (docs/proposals/syntax-conveniences.md §2.1).
    pub kinds: Frozen<Icit>,
    /// Local definitions in scope (`local.rs`), each shadowing the names
    /// bound before it and shadowed by those bound after.
    locals: Vec<LocalName>,
    /// For each variable bound by a transparent `let` ([`Ctx::define`]), its
    /// type and value as written in the core term, so a lifted helper can
    /// re-create the `let` (docs/proposals/let.md §A.4).
    pub lets: Frozen<Option<Rc<LetDef>>>,
    /// The type of the definition body being checked, as written, with the
    /// number of variables in scope where it makes sense. A failed `byComputing`
    /// shows the sides of an `=` as they were written, if this is the type.
    pub goal: Option<(usize, Rc<Term>)>,
    /// Set by `calc` just before it checks a step's proof that is a
    /// `rewrite`: the step's proposition as it was built (a term in the
    /// current context), which `rewrite` shows in its messages. It searches
    /// the goal as it computes, not this (docs/proposals/calc-rewrite.md,
    /// "As built"). Taken by the first `rewrite` that looks.
    pub(crate) written_goal: Option<Term>,
    /// The context's variables in the order a helper lifted here takes its
    /// captures: the header's parameters, then the pattern variables of the
    /// arm being checked as written, left to right, then the rest by level
    /// (D228; set by `check_tree` at each leaf). A level not listed comes
    /// after the listed ones.
    pub(crate) order: Vec<usize>,
    /// The first level the current case tree binds (`check_tree`).
    pub(crate) tree_start: usize,
    /// The expression scrutinees of the generalised `match`es whose
    /// alternatives are being checked: the variables in scope at the `match`,
    /// the scrutinee as types hold it, where it is written, and the level of
    /// the variable standing for it (in a branch, the branch's constructor),
    /// and the level of its equation if the `match` names one (`match h:
    /// e`). A mismatch that still contains one gets a hint (D230), and a
    /// proof whose type has the scrutinee where what's expected has the
    /// branch's value is rewritten along the equation (SW-1538).
    pub(crate) scrutinees: Vec<ArmScrutinee>,
    /// The expression scrutinees of those `match`es that `scrutinees`
    /// leaves out because the `match` didn't compute their normal form
    /// (`matching::normals`: one that can't occur in the goal or the
    /// hypotheses, or a `match` refined as written), with the scrutinee as
    /// elaborated (in the context of the variables in scope at the `match`)
    /// in place of its normal form. Read back only once an arm fails: as
    /// written, for whether the failure wanted an unnamed one's equation
    /// ([`Ctx::note_equation_wanted`]), and unfolded within
    /// [`READ_STEPS`], for rewriting a goal along a named one's
    /// ([`Ctx::refined_again`]).
    pub(crate) unread_scrutinees: Vec<ArmScrutinee>,
    /// Those that `unread_scrutinees` leaves out: the ones that the source
    /// names, of a `match` refined as written because its goal is too large
    /// to compute. Read only to carry a proof along the equation where both
    /// sides are compared as written ([`Ctx::along_match_equation`]).
    pub(crate) uncomputed_scrutinees: Vec<ArmScrutinee>,
    /// The propositions the scrutinees of the named `match`es whose
    /// alternatives are being checked state ([`Stated`]).
    pub(crate) stated: Vec<Stated>,
    /// How to show the goal of a `?` that is a `match reify`'s `return`
    /// clause (`reify.rs`); display only.
    pub(crate) reify_display: Option<ReifyDisplay>,
    /// The `cases` whose cases are being checked (`cases.rs`): its
    /// alternatives' bodies go on splitting.
    pub(crate) cases: Option<Rc<crate::cases::Run>>,
    /// The call whose automatic argument is being proved, named in an
    /// `E-AUTO-FALSE` message (`auto.rs`).
    pub(crate) auto_call: Option<crate::auto::Wanted>,
    /// The record literal's field whose written value, `byComputing` alone,
    /// is being checked: its error may say the field can be left out
    /// (`rfl_against_other`).
    pub(crate) by_computing_field: Option<String>,
    /// The left side of the `∧` or `∨` whose right side asked for the
    /// automatic argument being proved, for `E-AUTO-STUCK` (`auto.rs`).
    pub(crate) auto_beside: Option<Rc<crate::auto::Beside>>,
    /// The conditions what is being checked is under that a proof can't
    /// use, nearest first, for a note on an error (`silent.rs`).
    pub(crate) silent: Option<Rc<crate::silent::Silent>>,
    /// Set while the condition of an `if h: …` is checked (messages only).
    pub(crate) named_condition: bool,
    /// Set while a queued automatic argument that can still wait is
    /// searched for ([`crate::auto::OpenTypes`]).
    pub(crate) open_types: Option<crate::auto::OpenTypes>,
    /// Whether [`crate::auto::decide`] also matches a proposition as
    /// written when the decision it finds for the computed form is stuck:
    /// set only while `auto` retries a stuck goal as written, so the parts
    /// of `Nat.pow 2 (Succ k) ≠ 0 ∧ 1 < 2` are decided as written too, and
    /// no decision that settles today changes (`auto.rs`).
    pub(crate) parts_as_written: bool,
    /// Set while `rewrite repeatedly` tries a rule: one that fails is
    /// skipped, so a way that `rewrite` tries only after every other fails
    /// isn't tried (`Carrying::KeepingIf`, `rewrite.rs`).
    pub(crate) failure_skips_rule: bool,
    /// Set while the proof of a rule of `rewrite repeatedly` is elaborated
    /// (`e (rewrite ok)`). A `rewrite` in it takes that way only when
    /// [`Ctx::rule_proofs_take_ifs`] says so; otherwise it notes that it
    /// was held (`Attempt::held_if_step`).
    pub(crate) in_rule_proof: bool,
    /// Set while a `rewrite repeatedly` that failed is run again
    /// (`repeatedly::rewrite_repeatedly`): the proofs of its rules take every
    /// way a `rewrite` has. Not the first time, so that a list that checks
    /// with such a rule skipped checks as it did, with the same term.
    pub(crate) rule_proofs_take_ifs: bool,
    /// The levels of the unnamed guards' facts in scope (`if c` in a proof
    /// arm), bound as `_`: the goal lists them under the context
    /// (display only).
    pub(crate) guard_facts: Vec<usize>,
    /// The levels of the local helpers in scope that are partial with no
    /// type written, each with what in its body is (messages only).
    pub(crate) partial_helpers: Vec<(usize, Span)>,
    /// The levels of the variables whose types a signature or an annotation
    /// says, each with what says it, innermost last. Kept neither for a queued
    /// check nor for a helper's own context: a variable not listed is one it
    /// isn't known of.
    signed: Vec<(usize, crate::signature_types::Signed)>,
    /// For some of [`Ctx::guard_facts`], the fact's type as written (a term
    /// in the context before its level), which the goal prints as it does a
    /// hypothesis's.
    pub(crate) guard_written: Vec<(usize, Rc<Term>)>,
    /// While a guard that refines a proof's goal checks its two arms
    /// (`matching::refined_guard`): each variable it copied, with its copy's
    /// level. The arms were compiled against the originals, and are moved
    /// onto the copies (`lib.rs`, `check_guard`).
    pub(crate) guard_copies: Rc<[(usize, usize)]>,
    /// The levels the arms of the guard being checked split, below it
    /// (`lib.rs`, `check_guard`): a guard on one of them refines by
    /// generalising, never by splitting it in place.
    pub(crate) guard_splits: Rc<[usize]>,
    /// The declaration's statement as written, and the expression checked
    /// against it (or against it with an arm's patterns put in): a `?`
    /// there shows the statement as written where its value has computed
    /// away (`0 < 1`, not `True = True`, as a native comparison is never
    /// kept as a call). Display only.
    pub(crate) statement: Option<Rc<Statement>>,
    /// Whether the case tree being checked is the statement's: the whole
    /// body, or a `match` that is the whole of an expression checked
    /// against the statement ([`Ctx::statement`]), so each arm's right-hand
    /// side is checked against the statement too.
    pub(crate) statement_arms: bool,
    /// In a case of a `match induct`: what its hypotheses say of variables
    /// bound outside it. Display only.
    pub(crate) fixed_in_case: Option<Rc<crate::induct_match::Fixed>>,
    /// Set by a pipe into a lambda in computation mode just before it checks
    /// the `let` it stands for, and taken by that `let`: where the pipe
    /// began ([`crate::pipe::Began`]).
    pub(crate) pipe_began: Option<crate::pipe::Began>,
    /// Whether a pattern `let` on a proof, in a proof, stays a `match`
    /// rather than binding projections (`patlet.rs`): set while the `match`
    /// it falls back to is checked, so the `let`s inside aren't each tried
    /// both ways.
    pub(crate) kept_matches: bool,
    /// The types of the variables a lambda binds for the statement's `∀` or
    /// `→`, as the statement writes them, by the variable's level and in
    /// the context of the variables before it. Display only.
    pub(crate) statement_params: Vec<(usize, Rc<Term>)>,
    /// How many lambdas deep in a computation this is: `None` before any
    /// computation is checked (a definition's parameters), `Some(0)` in the
    /// first one (the definition's own row), and one more for each lambda
    /// inside it. `L-UNUSED-ABILITY` counts only what is performed at
    /// depth 0: a lambda's body runs where the lambda is called, which is
    /// noted there ([`crate::effects::note_passed`]). Not part of the
    /// identity: the effects pre-pass never reads it. Only
    /// [`Ctx::in_lambda`] and [`Ctx::in_computation`] change it, and they
    /// put it back however their check ends, so a [`Mark`] needn't keep it.
    pub(crate) fn_depth: Option<usize>,
    /// What the computation around may perform, for messages alone
    /// ([`effects::RowAround`]). Kept as `fn_depth` is.
    pub(crate) row_around: Option<Rc<effects::RowAround>>,
    /// The identity the last named binding ([`Ctx::bind`], a named
    /// [`Ctx::define`]) gave, and the one before it: while the first is
    /// still `identity`, the context is the earlier one with that binding
    /// (the last of `scope` and `types`) added ([`Ctx::extends`]).
    last_bind: Option<(u64, u64)>,
    pub span: Span,
}

/// The proposition a named scrutinee states (`3 ≤ 5` of `match h: 3 ≤ 5`),
/// matched as the `Bool` that decides it, for [`Ctx::restate`].
#[derive(Clone)]
pub(crate) struct Stated {
    /// As elaborated, with the `base` variables in scope at the `match`.
    pub(crate) prop: Term,
    pub(crate) base: usize,
    /// The level of the variable standing for the scrutinee.
    pub(crate) matched: usize,
    /// The level of its equation `h`.
    pub(crate) equation: usize,
}

/// [`Ctx::statement`].
pub(crate) struct Statement {
    /// The statement, in the context of the first `level` variables.
    pub term: Rc<Term>,
    pub level: usize,
    /// The expression checked against it.
    pub at: Span,
    /// The statement this one was made from, tried where this one isn't
    /// the goal: a generalised `match`'s arms are checked against the
    /// statement with its scrutinee abstracted, and the arm's goal may not
    /// be that where the scrutinee written differs from the one matched.
    pub outer: Option<Rc<Statement>>,
}

impl Statement {
    /// Whether it is the same, by its terms. They are made of the declaration's
    /// signature, which no way of checking the body elaborates again.
    pub(crate) fn same(&self, other: &Statement) -> bool {
        let Statement {
            term,
            level,
            at,
            outer,
        } = self;
        (*level, *at) == (other.level, other.at)
            && (Rc::ptr_eq(term, &other.term)
                || stitchwort_core::value::same_term(term, &other.term))
            && match (outer, &other.outer) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b) || a.same(b),
                _ => false,
            }
    }
}

impl Statement {
    /// The same statement, checked against the expression at `at`.
    pub(crate) fn at(&self, at: Span) -> Statement {
        Statement {
            term: self.term.clone(),
            level: self.level,
            at,
            outer: self.outer.clone(),
        }
    }
}

/// What `goals::hole` needs to show a `match reify` `return` clause's goal
/// in terms of what was written, instead of the handlers unfolded.
#[derive(Clone)]
pub(crate) struct ReifyDisplay {
    /// The `?` that is the clause's whole body.
    pub hole: Span,
    /// The `match`'s goal, calls kept folded, in `base` variables.
    pub folded: Term,
    pub base: usize,
    /// The computation being taken apart, as the goal holds it.
    pub computation: Term,
    /// The thunk, when it is a variable (a level below `base`).
    pub thunk: Option<usize>,
    /// The clause's variable: what the computation returns.
    pub result: String,
    /// `Comp`, whose `Done` is what the clause says the computation is.
    pub comp: stitchwort_core::DataId,
}

/// A `let`'s type and value, as terms in the context of the variables
/// before it.
pub(crate) struct LetDef {
    pub ty: Term,
    pub value: Term,
    /// The checks its value left waiting, which an application using the
    /// variable resumes (`queue::Owned`; D3819).
    pub owned: crate::queue::Owned,
}

/// A local definition's name in scope: what it means, as a term in the
/// context of the first `base` variables, and its type.
#[derive(Clone)]
pub(crate) struct LocalName {
    pub name: String,
    /// `scope.len()` when it was bound.
    scope: usize,
    pub term: Term,
    pub base: usize,
    pub ty: Value,
    /// For a local method (`def Shape.fitsHere …`, docs/proposals/
    /// local-methods.md): what dot notation finds it by.
    pub method: Option<LocalMethod>,
}

/// A local method, `def Shape.fitsHere …`.
#[derive(Clone)]
pub(crate) struct LocalMethod {
    /// The namespace key of the type it's on, as dot notation names it
    /// ([`crate::dot::global_namespace`]).
    pub ns: String,
    pub short: String,
    /// Where its name is written, `Shape.fitsHere`.
    pub at: Span,
}

/// A [`Ctx`] without its elaborator, kept by a queued check to be resumed
/// in later (`queue.rs`). Everything but `written_goal`, which only the
/// next `rewrite` reads. What it keeps besides the span is shared between
/// checks queued in the same context ([`Ctx::save_sharing`]): a list's
/// thousands of waiting literals keep one copy (SW-1048).
#[derive(Clone)]
pub(crate) struct Saved {
    context: Rc<SavedContext>,
    pub span: Span,
    /// The type being checked against as written (`Decl::written_expected`),
    /// a value in this context: whoever elaborates in the saved context puts
    /// it back meanwhile ([`Elaborator::in_saved`]), as the one there then
    /// belongs to another context, where its variables are others.
    written_expected: Option<Value>,
}

impl Elaborator {
    /// What `run` gives in the context `saved`, with the type being checked
    /// against that it was saved with.
    pub(crate) fn in_saved<T>(&self, saved: &Saved, run: impl FnOnce(&mut Ctx) -> T) -> T {
        let outer = (self.decl.written_expected).replace(saved.written_expected.clone());
        let result = run(&mut saved.ctx(self));
        *self.decl.written_expected.borrow_mut() = outer;
        result
    }
}

/// What [`Saved`] keeps of the context, but for its span.
struct SavedContext {
    identity: u64,
    env: Vec<Value>,
    types: Vec<Value>,
    first_unrefined: bool,
    names: Vec<Name>,
    written: Vec<Option<crate::dot::Written>>,
    scope: Vec<(String, usize)>,
    kinds: Vec<Icit>,
    locals: Vec<LocalName>,
    lets: Vec<Option<Rc<LetDef>>>,
    goal: Option<(usize, Rc<Term>)>,
    order: Vec<usize>,
    tree_start: usize,
    scrutinees: Vec<ArmScrutinee>,
    unread_scrutinees: Vec<ArmScrutinee>,
    uncomputed_scrutinees: Vec<ArmScrutinee>,
    reify_display: Option<ReifyDisplay>,
    cases: Option<Rc<crate::cases::Run>>,
    silent: Option<Rc<crate::silent::Silent>>,
    fn_depth: Option<usize>,
}

impl Values {
    /// The values the variables had.
    pub(crate) fn env(&self) -> &[Value] {
        &self.env
    }
}

impl Saved {
    /// The context saved, again.
    pub(crate) fn ctx<'e>(&self, e: &'e Elaborator) -> Ctx<'e> {
        let c = &*self.context;
        Ctx {
            e,
            identity: c.identity,
            epoch: c.identity,
            env: Frozen(c.env.clone()),
            types: Frozen(c.types.clone()),
            reach: Vec::new(),
            first_unrefined: c.first_unrefined,
            names: Frozen(c.names.clone()),
            written: Frozen(c.written.clone()),
            scope: Frozen(c.scope.clone()),
            scope_index: std::cell::RefCell::new(None),
            dictionary_scan: Default::default(),
            kinds: Frozen(c.kinds.clone()),
            locals: c.locals.clone(),
            lets: Frozen(c.lets.clone()),
            goal: c.goal.clone(),
            written_goal: None,
            order: c.order.clone(),
            tree_start: c.tree_start,
            scrutinees: c.scrutinees.clone(),
            unread_scrutinees: c.unread_scrutinees.clone(),
            uncomputed_scrutinees: c.uncomputed_scrutinees.clone(),
            // Read only as a `match`'s own branches are entered, never in a
            // check resumed inside one.
            stated: Vec::new(),
            reify_display: c.reify_display.clone(),
            cases: c.cases.clone(),
            auto_call: None,
            by_computing_field: None,
            auto_beside: None,
            silent: c.silent.clone(),
            named_condition: false,
            open_types: None,
            parts_as_written: false,
            failure_skips_rule: false,
            in_rule_proof: false,
            rule_proofs_take_ifs: false,
            guard_facts: Vec::new(),
            partial_helpers: Vec::new(),
            signed: Vec::new(),
            guard_written: Vec::new(),
            guard_copies: Rc::from([]),
            guard_splits: Rc::from([]),
            statement: None,
            statement_arms: false,
            fixed_in_case: None,
            pipe_began: None,
            kept_matches: false,
            statement_params: Vec::new(),
            fn_depth: c.fn_depth,
            row_around: None,
            last_bind: None,
            span: self.span,
        }
    }
}

impl SavedContext {
    /// Whether `cx` is the context this keeps, but for its span: told
    /// cheaply, and only where it is certain (the same values, shared or
    /// built alike from variables, sorts and data types; no local
    /// definition, `match` scrutinee or `reify` display in scope). Where it
    /// can't tell, `false`, and the context is kept again.
    fn is(&self, cx: &Ctx) -> bool {
        let same_options = |a: &Option<Rc<LetDef>>, b: &Option<Rc<LetDef>>| match (a, b) {
            (None, None) => true,
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        };
        let same_written = |a: &Option<crate::dot::Written>, b: &Option<crate::dot::Written>| {
            use crate::dot::Written;
            match (a, b) {
                (None, None) => true,
                (Some(Written::Here(a)), Some(Written::Here(b))) => Rc::ptr_eq(a, b),
                (Some(Written::With(a, xs)), Some(Written::With(b, ys))) => {
                    Rc::ptr_eq(a, b) && same_values(xs, ys)
                }
                _ => false,
            }
        };
        self.env.len() == cx.env.len()
            && self.tree_start == cx.tree_start
            && self.fn_depth == cx.fn_depth
            && self.locals.is_empty()
            && cx.locals.is_empty()
            && self.scrutinees.is_empty()
            && cx.scrutinees.is_empty()
            && self.unread_scrutinees.is_empty()
            && cx.unread_scrutinees.is_empty()
            && self.uncomputed_scrutinees.is_empty()
            && cx.uncomputed_scrutinees.is_empty()
            && self.reify_display.is_none()
            && cx.reify_display.is_none()
            && self.kinds == cx.kinds.0
            && self.names == cx.names.0
            && self.scope == cx.scope.0
            && self.order == cx.order
            && match (&self.goal, &cx.goal) {
                (None, None) => true,
                (Some((a, x)), Some((b, y))) => a == b && Rc::ptr_eq(x, y),
                _ => false,
            }
            && match (&self.cases, &cx.cases) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
            && match (&self.silent, &cx.silent) {
                (None, None) => true,
                (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
            && self.lets.len() == cx.lets.len()
            && (self.lets.iter().zip(&cx.lets)).all(|(a, b)| same_options(a, b))
            && self.written.len() == cx.written.len()
            && (self.written.iter().zip(&cx.written)).all(|(a, b)| same_written(a, b))
            && same_values(&self.env, &cx.env)
            && same_values(&self.types, &cx.types)
    }
}

/// Whether `xs` and `ys` are certainly the same values ([`same_value`]).
fn same_values(xs: &[Value], ys: &[Value]) -> bool {
    xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same_value(x, y))
}

/// Whether `a` and `b` are certainly the same value, told without
/// computing: built alike from variables, sorts, data types and function
/// types, with what they share shared. `false` where it can't tell.
fn same_value(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Sort(s), Value::Sort(t)) => s == t,
        (Value::Neutral(Head::Var(l, x, _), s), Value::Neutral(Head::Var(m, y, _), t)) => {
            l == m && x == y && s.is_empty() && t.is_empty()
        }
        (Value::Data(d, xs), Value::Data(e, ys)) => d == e && same_values(xs, ys),
        (Value::Pi(x, i, a, f, _), Value::Pi(y, j, b, g, _)) => {
            x == y
                && i == j
                && (stitchwort_core::value::Shared::ptr_eq(a, b) || same_value(a, b))
                && Rc::ptr_eq(&f.body, &g.body)
                && f.env.ptr_eq(&g.env)
        }
        _ => false,
    }
}

/// A position to return to with [`Ctx::reset`].
#[derive(Clone, Copy)]
pub struct Mark {
    level: usize,
    scope: usize,
    locals: usize,
    identity: u64,
    epoch: u64,
}

/// The proofs a generalised `match` (`cases`) took out of its goal that are
/// in scope where a goal is noted, and the environment to read them in: kept
/// so that the goal, printed at the end of the declaration, writes each proof
/// as it was (`h n`) rather than by the compiler-made name of the variable
/// standing for it (`proof`) (SW-6899, SW-6922, display only).
#[derive(Clone)]
pub(crate) struct TakenDisplay {
    /// The context level where the goal was noted.
    level: usize,
    /// The environment there, for [`substitute_folded`](kernel::substitute_folded).
    env: Vec<Value>,
    /// Each proof taken out, its variable's level and the value it was
    /// written with ([`Ctx::taken_proofs_in_scope`]).
    values: Vec<(usize, Value)>,
    /// The same, as terms shifted into that context
    /// ([`Ctx::taken_terms_in_scope`]), for a term already read back.
    terms: Vec<(usize, Term)>,
}

impl TakenDisplay {
    /// `value` with each proof written as it was. `None` if none is kept.
    pub(crate) fn value(&self, g: &Ev, value: &Value) -> Option<Value> {
        proofs_as_written(g, &self.env, &self.values, value)
    }

    /// [`TakenDisplay::value`] for a term already read back.
    pub(crate) fn term(&self, g: &Ev, term: &Term) -> Option<Term> {
        proofs_as_written_term(g, self.level, &self.terms, term)
    }
}

/// `value` with the proofs `taken` (each the level of the variable standing
/// for it and the value it was written with) written as they were
/// (`(Some v).get (h n)`): display only, the value and the term are what they
/// were (SW-6899). `None` if no such proof is in scope, the usual case.
fn proofs_as_written(
    g: &Ev,
    env: &[Value],
    taken: &[(usize, Value)],
    value: &Value,
) -> Option<Value> {
    if taken.is_empty() {
        return None;
    }
    let mut value = value.clone();
    for (level, proof) in taken {
        let Ok(mut out) =
            kernel::substitute_folded(g, env, *level, proof, std::slice::from_ref(&value))
        else {
            continue;
        };
        if let Some(next) = out.pop() {
            value = next;
        }
    }
    Some(value)
}

/// [`proofs_as_written`] for a term already read back: each proof written as
/// it was, from `taken` (each its variable's level and its term, shifted into
/// a context of `level` variables). `None` if `taken` is empty.
fn proofs_as_written_term(
    g: &Ev,
    level: usize,
    taken: &[(usize, Term)],
    term: &Term,
) -> Option<Term> {
    if taken.is_empty() {
        return None;
    }
    let f = |l: usize| -> Result<Term> {
        match taken.iter().find(|(x, _)| *x == l) {
            Some((_, term)) => Ok(term.clone()),
            None => Ok(Term::Var(level - 1 - l)),
        }
    };
    crate::lift::replace_with(g, term, level, &f, &|_, _| None).ok()
}

/// `value`, in a context of `level` variables, with each call of a `decreasing`
/// definition's step written as the definition's body: `rewrite half.unfold n`
/// leaves `half.%step n (n' => half n')`, a name no source can write applied to
/// a function that says nothing, and is shown as
/// `if n < 2 then 0 else half (n - 2) + 1` (SW-4276). Display only, on a budget
/// of its own. `None` if there is no such call, or reading it takes too much.
pub(crate) fn steps_as_bodies(g: &Ev, level: usize, value: &Value) -> Option<Value> {
    step_display(g, || {
        let term = stitchwort_core::value::quote_shown_within_words(g, level, value)?;
        value_with_step_bodies(g, level, &term)
    })
}

/// [`steps_as_bodies`] for a value that has been read back as `term`.
pub(crate) fn steps_as_bodies_of(g: &Ev, level: usize, term: &Term) -> Option<Value> {
    step_display(g, || value_with_step_bodies(g, level, term))
}

/// [`steps_as_bodies`] for a term already read back, as a term.
pub(crate) fn steps_as_bodies_term(g: &Ev, level: usize, term: &Term) -> Option<Term> {
    step_display(g, || {
        let value = value_with_step_bodies(g, level, term)?;
        stitchwort_core::value::quote_shown_within_words(g, level, &value)
    })
}

/// Runs `f` within what [`steps_as_bodies`] may take, in steps and in words
/// of big-number work: a value that costs more to read is cut short in a
/// message anyway, and most have no such call in them.
fn step_display<T>(g: &Ev, f: impl FnOnce() -> Option<T>) -> Option<T> {
    const STEPS: u64 = 10_000;
    let budget = &g.machine.budget;
    let limits = budget.limits();
    let limits = stitchwort_core::Limits {
        work: limits.work.min(STEPS),
        size: limits.size.min(STEPS),
        ..limits
    };
    budget.aside(limits, || {
        let shown = budget.limited_words(crate::unify::CHEAP_WORDS, || {
            Ok::<_, stitchwort_core::ResourceError>(f())
        });
        shown.ok().flatten().flatten()
    })
}

/// [`with_step_bodies`], as a value.
fn value_with_step_bodies(g: &Ev, level: usize, term: &Term) -> Option<Value> {
    let term = with_step_bodies(g, level, term)?;
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    stitchwort_core::value::eval(g, &env, &term).ok()
}

/// `term` with the body of each `decreasing` definition's step in place of its
/// name where it has all its arguments. `None` if there is none.
fn with_step_bodies(g: &Ev, level: usize, term: &Term) -> Option<Term> {
    let step = |t: &Term| -> Option<Term> {
        let (head, args) = t.spine_icit();
        let Term::Def(f) = head.strip_loc() else {
            return None;
        };
        let def = g.def(*f);
        if !def.name().ends_with(".%step") {
            return None;
        }
        // A theorem's step is its proof, which isn't shown.
        let body = def.computing_body()?;
        let mut inner: &Term = body.strip_loc();
        for _ in &args {
            let Term::Lam(_, _, rest, _) = inner else {
                return None;
            };
            inner = rest.strip_loc();
        }
        // One with fewer arguments than it takes stays a name, and so does one
        // whose body starts with a `match`: only a definition's own case tree
        // may be stuck on a variable.
        let splits = |t: &Term| matches!(t, Term::Case(..) | Term::NumCase(..));
        if args.is_empty()
            || matches!(inner, Term::Lam(..))
            || inner.subterms().any(|(t, _)| splits(t))
        {
            return None;
        }
        Some((args.iter()).fold((**body).clone(), |f, (arg, icit)| {
            Term::app_icit(f, (*arg).clone(), *icit)
        }))
    };
    if !term.subterms().any(|(t, _)| step(t).is_some()) {
        return None;
    }
    let same = |l: usize| -> Result<Term> { Ok(Term::Var(level - 1 - l)) };
    crate::lift::replace_with(g, term, level, &same, &|t, _| step(t)).ok()
}

/// The values and types of a [`Ctx`]'s variables as they were, with the
/// context's identity then, to put back with [`Ctx::restore_values`] after
/// a narrowing.
pub(crate) struct Values {
    env: Vec<Value>,
    types: Vec<Value>,
    reach: Vec<VarReach>,
    identity: u64,
    epoch: u64,
}

/// A variable's entry in [`Ctx::reach`].
#[derive(Clone, Copy)]
enum VarReach {
    /// Not worked out yet.
    Unknown,
    /// Every split refines it.
    Never,
    /// Its value's and type's reach, together.
    From(kernel::Reach),
}

impl VarReach {
    /// Whether a split of `x` gives the variable back as it is, evaluation
    /// gluing if `gluing`.
    fn skips(self, x: usize, gluing: bool) -> bool {
        matches!(self, VarReach::From(r) if r.level <= x && (gluing || !r.calls))
    }
}

/// A context as a case split refined it ([`Ctx::refined`]), to put in
/// place with [`Ctx::narrow_refined`].
pub(crate) struct Refinement {
    env: Vec<Value>,
    types: Vec<Value>,
    reach: Vec<VarReach>,
    /// The goal, refined.
    pub(crate) goal: Value,
}

/// The [`Apart`](stitchwort_core::value::Apart) facts a slot holding `v`
/// gives its variable `l`, if it's that variable.
fn own_facts(l: usize, v: &Value) -> Option<stitchwort_core::value::Apart> {
    match v {
        Value::Neutral(Head::Var(at, known, _), spine) if *at == l && spine.is_empty() => {
            Some(*known)
        }
        _ => None,
    }
}

/// A message shows a few hundred characters, so a value that unfolds to
/// more than this many nodes is not read back whole for one (SW-2569).
const UNFOLD_NODES: u64 = 200_000;

/// The longest a side of a type mismatch is printed inline in its label;
/// past it, the sides go one above the other with their agreeing parts
/// left out (docs/proposals/helpful-errors.md §3.3). Most mismatches are
/// under 40 characters a side and read well inline.
const LONG_MISMATCH: usize = 60;

/// The longest each differing part may be to be named in a mismatch's
/// headline. Wide enough for a parser step such as
/// `Call (L (Parse.span Parse.isSpace)) (r => Done r)` (SW-7408).
const HEADLINE_PART: usize = 60;

/// The label on a text pattern that fixed a value's type to `Text`.
const TEXT_FALLBACK_LABEL: &str = "the type of the matched value wasn't known yet, so this \
     text pattern made it a `Text`; annotate the value's type if it is a `List Char`";

mod apply;
mod checking;
mod compare;
mod ctx;
pub(crate) use ctx::{KeptCtx, ReadByChecks};
mod infer;
pub(crate) mod made_up;
mod messages;
mod sibling_law;
mod transport;
mod written_argument;

pub(crate) use self::apply::*;
pub use self::checking::*;
pub(crate) use self::compare::*;
pub use self::infer::*;
pub(crate) use self::messages::*;
pub(crate) use self::transport::*;

#[cfg(test)]
mod tests {
    use stitchwort_syntax::SourceMap;

    use super::*;

    fn span() -> Span {
        let mut sources = SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    /// `Held` stays alive in an application's frame while its arguments are
    /// checked, so a nested application adds one more per level of
    /// recursion: a field added here multiplies its cost down the recursion.
    /// A new field must be boxed, or this bound raised with a reason. (The
    /// size is for a 64-bit target.)
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn held_size_is_bounded() {
        let size = std::mem::size_of::<Held<'static>>();
        assert!(
            size <= 208,
            "Held grew to {size} bytes, over the 208-byte bound: box the new field, or raise the bound with a reason"
        );
    }

    /// The context's identity (what a memo of answers about it is keyed
    /// by): every binding and every narrowing gets a new one, and going
    /// back to a saved point brings back the saved one, so a pop followed by
    /// a different push is never taken for the context before it.
    #[test]
    fn a_context_identity_is_new_for_each_change_and_restored_by_going_back() {
        let e = Elaborator::new();
        let type0 = || Value::Sort(Sort::Type(0));
        let mut cx = Ctx::new(&e, span());
        let empty = cx.identity();
        let mark = cx.mark();
        cx.bind("a", type0());
        let with_a = cx.identity();
        assert_ne!(empty, with_a);
        cx.reset(mark);
        assert_eq!(cx.identity(), empty);
        // The same length of context, bound differently: not the same.
        cx.bind("b", type0());
        assert_ne!(cx.identity(), with_a);
        assert_ne!(cx.identity(), empty);
        cx.bind("c", type0());
        let with_bc = cx.identity();
        // A narrowing is a new context; putting it back restores the old.
        let saved = cx.narrow(cx.env.clone(), cx.types.clone());
        let narrowed = cx.identity();
        assert_ne!(narrowed, with_bc);
        let inside = cx.mark();
        cx.bind("d", type0());
        cx.reset(inside);
        assert_eq!(cx.identity(), narrowed);
        cx.restore_values(saved);
        assert_eq!(cx.identity(), with_bc);
        // A reset past a narrowing that wasn't undone can't bring back the
        // identity from before it.
        let before = cx.mark();
        cx.set_values(cx.env.clone(), cx.types.clone());
        let narrowed = cx.identity();
        cx.reset(before);
        assert_ne!(cx.identity(), with_bc);
        assert_ne!(cx.identity(), narrowed);
        // Equal contexts rebuilt from a saved one keep its identity.
        assert_eq!(cx.save().ctx(&e).identity(), cx.identity());
    }

    /// A case split can refine an earlier variable's type to mention a
    /// later one, as `Int.div`'s `ok: divisor != OfNat 0` mentions `n` in
    /// its `OfNat (Succ n)` case. That later variable isn't ignorable, and
    /// reading the earlier type back mustn't assume it mentions only earlier
    /// variables (SW-416: an overflow in debug builds, and in release a
    /// mention silently lost).
    #[test]
    fn a_later_variable_mentioned_by_an_earlier_refined_type_is_not_ignorable() {
        let e = Elaborator::new();
        let type0 = || Value::Sort(Sort::Type(0));
        let eq = |a: Value, b: Value| {
            Value::Eq(
                Rc::new(Value::Sort(Sort::Type(1))).into(),
                Rc::new(a).into(),
                Rc::new(b).into(),
            )
        };
        // `a: Type0`, `ok: n = n`, `n: Type0`, proving `Type0 = Type0`.
        let cx = Ctx::from_parts(
            &e,
            (0..3).map(Value::var_unmarked).collect(),
            vec![
                type0(),
                eq(Value::var_unmarked(2), Value::var_unmarked(2)),
                type0(),
            ],
            vec!["a".into(), "ok".into(), "n".into()],
            span(),
        );
        let ignorable = ignorable_arguments(&cx, &eq(type0(), type0())).expect("types read back");
        assert_eq!(&*ignorable, &[true, true, false]);
    }

    /// An unsolved instance argument is shown as its type (`Add b`), which
    /// may mention the variables in scope there: printing it needs their
    /// names (SW-3592: it once indexed an empty name list).
    #[test]
    fn an_unknown_instance_type_mentioning_a_variable_prints_with_its_names() {
        let e = Elaborator::new();
        let cx = Ctx::from_parts(
            &e,
            vec![Value::var_unmarked(0)],
            vec![Value::Sort(Sort::Type(0))],
            vec!["b".into()],
            span(),
        );
        let meta = cx.fresh_meta();
        let Term::Meta(m) = *meta.spine().0 else {
            panic!("an unknown")
        };
        cx.metas()
            .set_meta_instance(m, instance_type(Value::var_unmarked(0), 1));
        assert_eq!(cx.show(&cx.eval(&meta).expect("evaluates")), "b");
    }

    /// `ty`, a type made under `level` variables, all in its unknown's spine.
    fn instance_type(ty: Value, level: usize) -> crate::state::InstanceType {
        crate::state::InstanceType {
            ty,
            level,
            scope: (0..level).collect(),
        }
    }

    /// Printed in another context than it was made in, an instance's type
    /// is about what its unknown is applied to there: made under `x` and
    /// `h` as an instance of `h`, it is `b` applied to `a b` (SW-8699: it
    /// panicked with fewer variables in scope, and named the wrong one with
    /// others).
    #[test]
    fn an_unknown_instance_type_prints_by_its_arguments_in_another_context() {
        let e = Elaborator::new();
        let cx = |names: &[&str]| {
            let levels = 0..names.len();
            Ctx::from_parts(
                &e,
                levels.clone().map(Value::var_unmarked).collect(),
                levels.map(|_| Value::Sort(Sort::Type(0))).collect(),
                names.iter().map(|n| (*n).into()).collect(),
                span(),
            )
        };
        let meta = Term::Meta(cx(&[]).metas().new_meta(span()));
        let Term::Meta(m) = meta else {
            panic!("an unknown")
        };
        let two = cx(&["a", "b"]);
        two.metas()
            .set_meta_instance(m, instance_type(Value::var_unmarked(1), 2));
        let applied = |x: Term, h: Term| Term::app(Term::app(Term::Meta(m), x), h);
        let shown = |cx: &Ctx, t: Term| cx.show(&cx.eval(&t).expect("evaluates"));
        let var = Term::Var;
        assert_eq!(shown(&two, applied(var(1), var(0))), "b");
        assert_eq!(shown(&two, applied(var(0), var(1))), "a");
        assert_eq!(shown(&cx(&["c"]), applied(var(0), var(0))), "c");
        // With nothing standing for the variable.
        let bare = Term::app(Term::Meta(m), var(0));
        assert_eq!(shown(&cx(&["c"]), bare), "…");
    }

    /// Elaborates `text`, a closed expression, with no library: the shown
    /// type, or the error's message and labels.
    fn elaborate(text: &str) -> std::result::Result<String, String> {
        let mut sources = SourceMap::new();
        let file = sources.add("test", text);
        let expr = stitchwort_syntax::parse_expression(file, text).expect("parses");
        let mut e = Elaborator::new();
        match e.infer_expr(&expr) {
            Ok((_, ty)) => Ok(e.show(&ty)),
            Err(d) => Err(format!(
                "{} {}",
                d.message,
                d.labels
                    .iter()
                    .map(|l| l.message.as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            )),
        }
    }

    /// docs/proposals/lambda-syntax.md §4.3 (D91): inferring a lambda with
    /// an implicit or auto parameter builds a function type of that kind.
    #[test]
    fn a_binder_lambda_infers_a_function_type_of_its_mode() {
        assert_eq!(
            elaborate("[a: Type] (x: a) => x").as_deref(),
            Ok("[a: Type] → a → a")
        );
        assert_eq!(
            elaborate("[a: Type] [auto h: a] (x: a) => h").as_deref(),
            Ok("[a: Type] → [auto h: a] → a → a")
        );
        // Not applied to an unknown in an annotation, either.
        assert_eq!(
            elaborate("([a: Type] (x: a) => x: [b: Type] -> b -> b)").as_deref(),
            Ok("[b: Type] → b → b")
        );
    }

    /// Checking consumes a function type of the lambda's mode, and only
    /// that: a mismatch says which kind each side has.
    #[test]
    fn a_binder_lambda_consumes_only_its_own_kind_of_parameter() {
        let mismatch = |text: &str, says: &str| {
            let message = elaborate(text).expect_err(text);
            assert!(message.contains(says), "{text}: {message}");
        };
        mismatch(
            "([a: Type] (x: a) => x: Type -> Type)",
            "takes an implicit parameter first, but the expected type `Type → Type` takes an \
             explicit one",
        );
        mismatch(
            "([a: Type] (x: a) => x: [auto h: Type] -> Type)",
            "takes an `auto` one",
        );
        mismatch(
            "([auto h: Type] => h: [a: Type] -> Type)",
            "this lambda takes an `auto` parameter first",
        );
        mismatch("([a: Type] => a: Type)", "isn't a function type");
        // The written type must agree with the expected one.
        mismatch(
            "([a: Type 1] => a: [a: Type] -> Type)",
            "this parameter is annotated `Type 1`",
        );
        // A plain lambda still has the implicit parameter introduced.
        assert_eq!(
            elaborate("(x => x: [a: Type] → a → a)").as_deref(),
            Ok("[a: Type] → a → a")
        );
    }

    /// SW-4676: a proof pair unified through [`Ctx::unify`], directly or
    /// through [`crate::undo::unify`], is counted at the line that asked for
    /// the comparison, not at either wrapper's own.
    #[test]
    fn proof_counts_name_the_unify_caller_not_the_wrapper() {
        stitchwort_core::proof_counts::force_on_for_tests();
        // `byComputing` proves `p = q` by unifying the two proofs through
        // `undo::unify`, whose comparison runs in a closure.
        elaborate("[a: Prop] (p q: a) => (byComputing: p = q)").expect("checks");
        let e = Elaborator::new();
        let p = Value::var_marked(0, ProofMark::Proof);
        let q = Value::var_marked(1, ProofMark::Proof);
        let cx = Ctx::from_parts(
            &e,
            vec![p.clone(), q.clone()],
            vec![Value::Sort(Sort::Prop); 2],
            vec!["p".into(), "q".into()],
            span(),
        );
        let direct_line = line!() + 1;
        let _ = cx.unify(&p, &q).expect("unifies");
        let report = stitchwort_core::proof_counts::report().expect("counts are on");
        let this_file = file!();
        let source = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/check.rs"));
        let line = source
            .lines()
            .position(|l| l.contains("Ok(unify(&self.u_typed(), self.level(), a, b)?)"))
            .map(|i| i + 1)
            .expect("the wrapper's forwarding line");
        let wrapper = format!("{this_file}:{line}");
        let direct = format!("{this_file}:{direct_line}");
        let rows: Vec<&str> = report
            .lines()
            .filter(|l| l.contains("  unify  elab  "))
            .collect();
        assert!(!rows.is_empty(), "no unify caller recorded:\n{report}");
        assert!(
            rows.iter().any(|r| r.ends_with(&direct)),
            "no pair recorded at the direct call ({direct}):\n{report}"
        );
        for row in rows {
            assert!(
                !row.ends_with(&wrapper),
                "recorded at the wrapper ({wrapper}):\n{report}"
            );
            assert!(!row.contains("undo.rs:"), "recorded in undo.rs:\n{report}");
        }
    }
}
