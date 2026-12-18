//! The elaborator's type checker: checks surface expressions while turning them
//! into core terms, inserting implicit arguments as metavariables and solving
//! them by unification. Its output is re-checked by the kernel.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::goals::StepForm;
use crate::kernel;
use crate::state::AppExpected;
use crate::state::HolesRetry;
use stitchwort_core::budget::{Phase, ResourceError, step_phases};
use stitchwort_core::chars::{self as compact, Chars};
use stitchwort_core::partial::Primitive;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Closure, Head, apply, eval, force, quote, quote_at_most, unused};
use stitchwort_core::{DataId, Ev, Icit, MAX_LEVEL, Name, Sort, Term, Value, pretty};
use stitchwort_syntax::ast::{
    Alt, BinOp, Bracket, Expr, MatchKind, Mode, Name as AstName, NegForm, NodeId, Pattern, SECTION,
    Scrutinee,
};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::unify::unify;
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
/// hash in it, built for the context with `identity` (equal identities
/// mean equal scopes) and `len` names. Without it, the effects pre-pass
/// scanned the whole scope for every name in the rest of a block, at every
/// `let` of the block: cubic in a block's length (SW-2021).
struct ScopeIndex {
    identity: u64,
    len: usize,
    last: stitchwort_core::collections::HashMap<u64, usize>,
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
    pub(crate) scrutinees: Vec<(usize, Term, Span, usize, Option<usize>)>,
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
    pub(crate) unread_scrutinees: Vec<(usize, Term, Span, usize, Option<usize>)>,
    /// How to show the goal of a `?` that is a `match reify`'s `return`
    /// clause (`reify.rs`); display only.
    pub(crate) reify_display: Option<ReifyDisplay>,
    /// The `cases` whose cases are being checked (`cases.rs`): its
    /// alternatives' bodies go on splitting.
    pub(crate) cases: Option<Rc<crate::cases::Run>>,
    /// The call whose automatic argument is being proved, named in an
    /// `E-AUTO-FALSE` message (`auto.rs`).
    pub(crate) auto_call: Option<crate::auto::Wanted>,
    /// Whether [`crate::auto::decide`] also matches a proposition as
    /// written when the decision it finds for the computed form is stuck:
    /// set only while `auto` retries a stuck goal as written, so the parts
    /// of `Nat.pow 2 (Succ k) ≠ 0 ∧ 1 < 2` are decided as written too, and
    /// no decision that settles today changes (`auto.rs`).
    pub(crate) parts_as_written: bool,
    /// The levels of the unnamed guards' facts in scope (`if c` in a proof
    /// arm), bound as `_`: the goal lists them under the context
    /// (display only).
    pub(crate) guard_facts: Vec<usize>,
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
    /// The identity the last named binding ([`Ctx::bind`], a named
    /// [`Ctx::define`]) gave, and the one before it: while the first is
    /// still `identity`, the context is the earlier one with that binding
    /// (the last of `scope` and `types`) added ([`Ctx::extends`]).
    last_bind: Option<(u64, u64)>,
    pub span: Span,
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
    /// local-methods.md): the namespace key of the type it's on, as dot
    /// notation names it ([`crate::dot::global_namespace`]), and its short
    /// name.
    pub method: Option<(String, String)>,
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
}

/// What [`Saved`] keeps of the context, but for its span.
struct SavedContext {
    identity: u64,
    env: Vec<Value>,
    types: Vec<Value>,
    names: Vec<Name>,
    written: Vec<Option<crate::dot::Written>>,
    scope: Vec<(String, usize)>,
    kinds: Vec<Icit>,
    locals: Vec<LocalName>,
    lets: Vec<Option<Rc<LetDef>>>,
    goal: Option<(usize, Rc<Term>)>,
    order: Vec<usize>,
    tree_start: usize,
    scrutinees: Vec<(usize, Term, Span, usize, Option<usize>)>,
    unread_scrutinees: Vec<(usize, Term, Span, usize, Option<usize>)>,
    reify_display: Option<ReifyDisplay>,
    cases: Option<Rc<crate::cases::Run>>,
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
            names: Frozen(c.names.clone()),
            written: Frozen(c.written.clone()),
            scope: Frozen(c.scope.clone()),
            scope_index: std::cell::RefCell::new(None),
            kinds: Frozen(c.kinds.clone()),
            locals: c.locals.clone(),
            lets: Frozen(c.lets.clone()),
            goal: c.goal.clone(),
            written_goal: None,
            order: c.order.clone(),
            tree_start: c.tree_start,
            scrutinees: c.scrutinees.clone(),
            unread_scrutinees: c.unread_scrutinees.clone(),
            reify_display: c.reify_display.clone(),
            cases: c.cases.clone(),
            auto_call: None,
            parts_as_written: false,
            guard_facts: Vec::new(),
            guard_written: Vec::new(),
            guard_copies: Rc::from([]),
            guard_splits: Rc::from([]),
            statement: None,
            statement_arms: false,
            kept_matches: false,
            statement_params: Vec::new(),
            fn_depth: c.fn_depth,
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
/// headline.
const HEADLINE_PART: usize = 40;

/// The label on a text pattern that fixed a value's type to `Text`.
const TEXT_FALLBACK_LABEL: &str = "the type of the matched value wasn't known yet, so this \
     text pattern made it a `Text`; annotate the value's type if it is a `List Char`";

impl<'e> Ctx<'e> {
    pub fn new(e: &'e Elaborator, span: Span) -> Self {
        let identity = fresh_identity();
        Ctx {
            e,
            identity,
            epoch: identity,
            env: Frozen(Vec::new()),
            types: Frozen(Vec::new()),
            reach: Vec::new(),
            names: Frozen(Vec::new()),
            written: Frozen(Vec::new()),
            scope: Frozen(Vec::new()),
            scope_index: std::cell::RefCell::new(None),
            kinds: Frozen(Vec::new()),
            locals: Vec::new(),
            lets: Frozen(Vec::new()),
            goal: None,
            written_goal: None,
            order: Vec::new(),
            tree_start: 0,
            scrutinees: Vec::new(),
            unread_scrutinees: Vec::new(),
            reify_display: None,
            cases: None,
            auto_call: None,
            parts_as_written: false,
            guard_facts: Vec::new(),
            guard_written: Vec::new(),
            guard_copies: Rc::from([]),
            guard_splits: Rc::from([]),
            statement: None,
            statement_arms: false,
            kept_matches: false,
            statement_params: Vec::new(),
            fn_depth: None,
            last_bind: None,
            span,
        }
    }

    /// A context with the given variables in scope (none of them by name).
    pub fn from_parts(
        e: &'e Elaborator,
        env: Vec<Value>,
        types: Vec<Value>,
        names: Vec<Name>,
        span: Span,
    ) -> Self {
        let written = vec![None; env.len()];
        let kinds = vec![Icit::Explicit; env.len()];
        let lets = vec![None; env.len()];
        let identity = fresh_identity();
        Ctx {
            e,
            identity,
            epoch: identity,
            env: Frozen(env),
            types: Frozen(types),
            reach: Vec::new(),
            names: Frozen(names),
            written: Frozen(written),
            scope: Frozen(Vec::new()),
            scope_index: std::cell::RefCell::new(None),
            kinds: Frozen(kinds),
            locals: Vec::new(),
            lets: Frozen(lets),
            goal: None,
            written_goal: None,
            order: Vec::new(),
            tree_start: 0,
            scrutinees: Vec::new(),
            unread_scrutinees: Vec::new(),
            reify_display: None,
            cases: None,
            auto_call: None,
            parts_as_written: false,
            guard_facts: Vec::new(),
            guard_written: Vec::new(),
            guard_copies: Rc::from([]),
            guard_splits: Rc::from([]),
            statement: None,
            statement_arms: false,
            kept_matches: false,
            statement_params: Vec::new(),
            fn_depth: None,
            last_bind: None,
            span,
        }
    }

    /// The context a helper's draft was elaborated in, with its bindings'
    /// kinds, `let`s and capture order, so that what is elaborated in it
    /// lifts as the draft's own body does.
    pub(crate) fn from_draft(e: &'e Elaborator, d: &crate::lift::Draft, span: Span) -> Self {
        let mut cx = Ctx::from_parts(e, d.env.clone(), d.types.clone(), d.names.clone(), span);
        cx.kinds = Frozen(d.kinds.clone());
        cx.lets = Frozen(d.lets.clone());
        cx.order = d.order.clone();
        cx
    }

    /// Everything but the elaborator, for a queued check ([`Saved`]).
    pub(crate) fn save(&self) -> Saved {
        self.save_sharing(None)
    }

    /// [`Ctx::save`], sharing what `last` keeps if this is the same context
    /// but for its span (`SavedContext::is`): checks queued one after
    /// another in one context (a list's literals) keep it once.
    pub(crate) fn save_sharing(&self, last: Option<&Saved>) -> Saved {
        let context = match last {
            Some(last) if last.context.is(self) => last.context.clone(),
            _ => Rc::new(SavedContext {
                identity: self.identity,
                env: self.env.0.clone(),
                types: self.types.0.clone(),
                names: self.names.0.clone(),
                written: self.written.0.clone(),
                scope: self.scope.0.clone(),
                kinds: self.kinds.0.clone(),
                locals: self.locals.clone(),
                lets: self.lets.0.clone(),
                goal: self.goal.clone(),
                order: self.order.clone(),
                tree_start: self.tree_start,
                scrutinees: self.scrutinees.clone(),
                unread_scrutinees: self.unread_scrutinees.clone(),
                reify_display: self.reify_display.clone(),
                cases: self.cases.clone(),
                fn_depth: self.fn_depth,
            }),
        };
        Saved {
            context,
            span: self.span,
        }
    }

    /// What the evaluator reads, with the elaborator's metavariables.
    pub fn g(&self) -> Ev<'e> {
        self.e.ev()
    }

    /// The elaborator's metavariables.
    pub(crate) fn metas(&self) -> &'e crate::state::MetaStore {
        &self.e.attempt.store
    }

    /// The unifier, on this elaborator's metavariables and attempt.
    pub(crate) fn u(&self) -> crate::unify::Unifier<'e> {
        self.e.unifier()
    }

    pub fn level(&self) -> usize {
        self.env.len()
    }

    /// `f`, checking a lambda: inside a computation, one deeper
    /// ([`Ctx::fn_depth`]).
    pub(crate) fn in_lambda<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.fn_depth;
        self.fn_depth = saved.map(|depth| depth + 1);
        let result = f(self);
        self.fn_depth = saved;
        result
    }

    /// `f`, checking a computation: the first one is at depth 0
    /// ([`Ctx::fn_depth`]).
    pub(crate) fn in_computation<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.fn_depth;
        self.fn_depth = Some(saved.unwrap_or(0));
        let result = f(self);
        self.fn_depth = saved;
        result
    }

    pub fn mark(&self) -> Mark {
        Mark {
            level: self.level(),
            scope: self.scope.len(),
            locals: self.locals.len(),
            identity: self.identity,
            epoch: self.epoch,
        }
    }

    pub fn reset(&mut self, mark: Mark) {
        self.env.0.truncate(mark.level);
        self.types.0.truncate(mark.level);
        self.reach.truncate(mark.level);
        self.names.0.truncate(mark.level);
        self.written.0.truncate(mark.level);
        self.kinds.0.truncate(mark.level);
        self.lets.0.truncate(mark.level);
        self.guard_facts.retain(|&l| l < mark.level);
        self.guard_written.retain(|(l, _)| *l < mark.level);
        self.scope.0.truncate(mark.scope);
        self.locals.truncate(mark.locals);
        self.identity = if self.epoch == mark.epoch {
            mark.identity
        } else {
            fresh_identity()
        };
    }

    /// Names the variables, types, scope and local definitions as they are
    /// now: two contexts, or one at two times, with the same identity have
    /// the same ones. A new binding and every change of them gets a fresh
    /// identity, and [`Ctx::reset`] and [`Ctx::restore_values`] bring back
    /// the one they restore, so a pop followed by a different push is never
    /// taken for the context before it. The display names ([`Ctx::names`]),
    /// the bindings' kinds and the goal are not part of it.
    pub(crate) fn identity(&self) -> u64 {
        self.identity
    }

    /// The values and types of the variables, to put back with
    /// [`Ctx::restore_values`].
    pub(crate) fn save_values(&self) -> Values {
        Values {
            env: self.env.0.clone(),
            types: self.types.0.clone(),
            reach: self.reach.clone(),
            identity: self.identity,
            epoch: self.epoch,
        }
    }

    /// Puts back what [`Ctx::save_values`] or [`Ctx::narrow`] kept,
    /// with the identity the context had then.
    pub(crate) fn restore_values(&mut self, saved: Values) {
        self.env.0 = saved.env;
        self.types.0 = saved.types;
        self.reach = saved.reach;
        self.identity = saved.identity;
        self.epoch = saved.epoch;
    }

    /// Replaces the variables' values and types (a case split's refinement
    /// of them), under a fresh identity.
    pub(crate) fn set_values(&mut self, env: Vec<Value>, types: Vec<Value>) {
        self.env.0 = env;
        self.types.0 = types;
        self.reach.clear();
        self.change_wholesale();
    }

    /// [`Ctx::set_values`], returning what it replaced.
    pub(crate) fn narrow(&mut self, env: Vec<Value>, types: Vec<Value>) -> Values {
        self.narrow_with_reach(env, types, Vec::new())
    }

    /// [`Ctx::narrow`] to a context [`Ctx::refined`] made.
    pub(crate) fn narrow_refined(&mut self, refined: Refinement) -> Values {
        self.narrow_with_reach(refined.env, refined.types, refined.reach)
    }

    fn narrow_with_reach(
        &mut self,
        env: Vec<Value>,
        types: Vec<Value>,
        reach: Vec<VarReach>,
    ) -> Values {
        let saved = Values {
            env: std::mem::replace(&mut self.env.0, env),
            types: std::mem::replace(&mut self.types.0, types),
            reach: std::mem::replace(&mut self.reach, reach),
            identity: self.identity,
            epoch: self.epoch,
        };
        self.change_wholesale();
        saved
    }

    /// A case split's refinement of the context: `value` for variable `x`
    /// in the variables' values and types and in `goal`
    /// (`kernel::refine_in`), skipping the variables [`Ctx::reach`] says
    /// it would give back as they are. Each level of a nested `match`
    /// binds a few more variables and splits several times, so refining
    /// every variable at every split cost the square of the depth
    /// (SW-7086); the variables bound before `x`, most of them, are
    /// skipped once their reach is known.
    pub(crate) fn refined(
        &mut self,
        x: usize,
        value: &Value,
        goal: &Value,
    ) -> stitchwort_core::budget::Result<Refinement> {
        let g = self.g();
        let n = self.env.len();
        if self.reach.len() != n {
            self.reach = vec![VarReach::Unknown; n];
        }
        // Only a variable before `x` can be skipped (its own value
        // mentions it otherwise), so only those are worked out, once for
        // this context.
        for l in 0..x.min(n) {
            if let VarReach::Unknown = self.reach[l] {
                let reach = |v: &Value| kernel::substitution_reach(&g, &self.env, v);
                self.reach[l] = match (reach(&self.env[l]), reach(&self.types[l])) {
                    (Some(a), Some(b)) => VarReach::From(kernel::Reach {
                        level: a.level.max(b.level),
                        calls: a.calls || b.calls,
                    }),
                    _ => VarReach::Never,
                };
            }
        }
        let gluing = g.machine.glue.get();
        let reach = &self.reach;
        let refined = kernel::refine_in(&g, &self.env, &self.types, x, value, goal, |l| {
            reach[l].skips(x, gluing)
        })?;
        // What's known stays known of a variable that came back as it
        // was, unless some other variable's facts changed, which the
        // reach of one mentioning it took as they were. That shouldn't
        // happen: a slot holding its own variable is substituted into as
        // `identity_in`'s entry for it, which is the slot itself, and no
        // other slot becomes one. Only `x`'s slot changes, and the
        // variables mentioning `x` weren't skipped. It's a guard against a
        // stale cache, not a case that arises.
        let facts_changed = (0..n).any(|m| {
            m != x
                && !refined.unchanged[m]
                && own_facts(m, &self.env[m]) != own_facts(m, &refined.env[m])
        });
        let reach = if facts_changed {
            vec![VarReach::Unknown; n]
        } else {
            (0..n)
                .map(|l| {
                    if refined.unchanged[l] {
                        self.reach[l]
                    } else {
                        VarReach::Unknown
                    }
                })
                .collect()
        };
        Ok(Refinement {
            env: refined.env,
            types: refined.types,
            reach,
            goal: refined.goal,
        })
    }

    /// The type of the variable at `level`, read again after metavariables
    /// were solved.
    pub(crate) fn set_type(&mut self, level: usize, ty: Value) {
        self.types.0[level] = ty;
        if let Some(reach) = self.reach.get_mut(level) {
            *reach = VarReach::Unknown;
        }
        self.change_wholesale();
    }

    /// Puts back the display names a caller took (`cx.names.clone()`),
    /// after it renamed or hid some.
    pub(crate) fn set_shown_names(&mut self, names: Vec<Name>) {
        self.names.0 = names;
    }

    /// Shows the variable at `level` as `name`.
    pub(crate) fn rename(&mut self, level: usize, name: Name) {
        self.names.0[level] = name;
    }

    /// Puts back the first `n` display names from `names`.
    pub(crate) fn set_shown_names_before(&mut self, n: usize, names: &[Name]) {
        self.names.0[..n].clone_from_slice(&names[..n]);
    }

    /// Sets the types written and the names in scope to those a waiting
    /// obligation kept, under a fresh identity.
    pub(crate) fn set_written_scope(
        &mut self,
        written: Vec<Option<crate::dot::Written>>,
        scope: Vec<(String, usize)>,
    ) {
        self.written.0 = written;
        self.scope.0 = scope;
        self.change_wholesale();
    }

    fn change_wholesale(&mut self) {
        self.identity = fresh_identity();
        self.epoch = self.identity;
    }

    /// Whether a variable of type `ty`, here, is a proof
    /// ([`stitchwort_core::value::mark_of_type`]), for its mark. Unknown
    /// if working it out runs out of budget: the mark only lets
    /// comparison skip the variable.
    pub fn mark_of_type(&self, ty: &Value) -> stitchwort_core::ProofMark {
        let g = self.g();
        let types = |l: usize| self.types.get(l).cloned();
        stitchwort_core::value::mark_of_type(&g, ty, &types, self.level() + 1_000_000)
            .unwrap_or(stitchwort_core::ProofMark::Unknown)
    }

    /// The variable binding of type `ty` at an explicit `level` makes, with
    /// its mark. For walks whose level runs ahead of the context's.
    pub fn var_at(&self, level: usize, ty: &Value) -> Value {
        Value::var_marked(level, self.mark_of_type(ty))
    }

    /// The variable the next binding of type `ty` makes, with its mark.
    pub fn fresh_var(&self, ty: &Value) -> Value {
        self.var_at(self.level(), ty)
    }

    /// The variable bound last, as the context holds it (with its mark).
    pub fn last_var(&self) -> Value {
        self.env.last().cloned().expect("a variable is bound")
    }

    /// Binds a variable that can be referred to by `name`.
    pub fn bind(&mut self, name: &str, ty: Value) {
        let before = self.identity;
        self.scope.0.push((name.to_string(), self.level()));
        self.bind_hidden(
            repeat_base(name).map_or_else(|| name.into(), Name::from),
            ty,
        );
        self.last_bind = Some((self.identity, before));
    }

    /// The identity of the context this one extends by a single named
    /// binding, the last of `scope` and `types`, if it does: what the
    /// effects memo reuses answers across (`performs_memo`).
    pub(crate) fn extends(&self) -> Option<u64> {
        self.last_bind
            .and_then(|(now, before)| (now == self.identity).then_some(before))
    }

    /// Binds a variable that can't be referred to by name.
    pub fn bind_hidden(&mut self, name: Name, ty: Value) {
        self.forget_text_fixed_from(self.level());
        let mark = self.mark_of_type(&ty);
        if self.reach.len() == self.env.len() {
            self.reach.push(VarReach::Unknown);
        }
        self.env.0.push(Value::var_marked(self.level(), mark));
        self.types.0.push(ty);
        self.names.0.push(name);
        self.written.0.push(None);
        self.kinds.0.push(Icit::Explicit);
        self.lets.0.push(None);
        self.identity = fresh_identity();
    }

    /// Binds `name` (or, with `None`, a variable that can't be referred to,
    /// shown as `shown`) as a transparent local definition `value : ty`,
    /// where `ty_term` and `value` are terms in the current context. The
    /// variable takes a slot, but what it evaluates to there is `value`'s
    /// value, never a variable of its own (docs/proposals/let.md §6.1 rule
    /// 1). So nothing computed under it mentions it, and `fresh_meta`,
    /// lifting and matching, which look for slots that are their own
    /// variable, leave it out of metavariable spines and captures.
    ///
    /// A value that's cheap to compute (`unify::cheaply`: most are, being
    /// stuck on the context's variables) is computed now, once. Otherwise,
    /// as in the kernel, it's computed only when something needs it (a type
    /// that mentions the variable is compared, printed or read back), so a
    /// `let` of a large value that no type needs, like a long list in
    /// `main`, costs nothing to check (docs/proposals/let.md §A.3, "Cost at
    /// check time"). Such a *deferred* slot holds a solved metavariable
    /// applied to the context, `?d _ x₀ … xₙ`, whose solution is
    /// `_ x₀ … xₙ => value`: forcing it, as everything that looks at a value
    /// does, computes the value, again each time. It's not the slot's own
    /// variable, so the placeholder can't be taken for one (a pending slot
    /// has its own marker, stage 2's warning), and since the context is in
    /// its spine, a case split's refinement of a variable reaches the value.
    pub(crate) fn define(
        &mut self,
        name: Option<&str>,
        shown: Name,
        ty: Value,
        ty_term: Term,
        value: Term,
    ) -> Result<()> {
        let before = self.identity;
        let g = self.g();
        let v = match crate::unify::cheaply(&g, || eval(&g, &self.env, &value)) {
            Some(v) => v,
            None => self.deferred(&value)?,
        };
        self.forget_text_fixed_from(self.level());
        if let Some(name) = name {
            self.scope.0.push((name.to_string(), self.level()));
        }
        if self.reach.len() == self.env.len() {
            self.reach.push(VarReach::Unknown);
        }
        self.env.0.push(v);
        self.types.0.push(ty);
        self.names.0.push(shown);
        self.written.0.push(None);
        self.kinds.0.push(Icit::Explicit);
        self.lets.0.push(Some(Rc::new(LetDef {
            ty: ty_term,
            value,
            owned: crate::queue::Owned::default(),
        })));
        self.identity = fresh_identity();
        if name.is_some() {
            self.last_bind = Some((self.identity, before));
        }
        Ok(())
    }

    /// Gives the `let` just defined ([`Ctx::define`]) the checks its value
    /// left waiting ([`crate::Elaborator::owned_by_let`]).
    pub(crate) fn own_checks(&mut self, owned: crate::queue::Owned) {
        if owned.is_empty() {
            return;
        }
        if let Some(Some(def)) = self.lets.0.last_mut() {
            *def = Rc::new(LetDef {
                ty: def.ty.clone(),
                value: def.value.clone(),
                owned,
            });
        }
    }

    /// `value`, a term in the context, computed when it's forced: see
    /// [`Ctx::define`].
    fn deferred(&self, value: &Term) -> Result<Value> {
        let g = self.g();
        let mut solution = value.clone();
        for x in self.names.iter().rev() {
            solution = Term::Lam(
                x.clone(),
                Icit::Explicit,
                Rc::new(solution),
                ProofMark::Unknown,
            );
        }
        let solution = Term::Lam(
            "_".into(),
            Icit::Explicit,
            Rc::new(solution),
            ProofMark::Unknown,
        );
        let m = self.metas().new_meta(self.span);
        self.metas().solve_meta(m, eval(&g, &[], &solution)?);
        let spine = std::iter::once(Value::Sort(Sort::Prop))
            .chain(self.env.iter().cloned())
            .map(|v| stitchwort_core::value::Elim::App(v, Icit::Explicit))
            .collect();
        Ok(Value::Neutral(Head::Meta(m), spine))
    }

    /// Records that the latest variable is an implicit or `auto` parameter.
    pub(crate) fn set_kind(&mut self, icit: Icit) {
        if let Some(last) = self.kinds.0.last_mut() {
            *last = icit;
            self.identity = fresh_identity();
        }
    }

    /// Makes `name` refer to a local definition: `term`, in the context of
    /// the variables now in scope, of type `ty`.
    pub(crate) fn bind_local(&mut self, name: &str, term: Term, ty: Value) {
        self.bind_local_method(name, None, term, ty);
    }

    /// [`Ctx::bind_local`], for a local method if `method` is its type's
    /// namespace key and short name: dot notation on a value of that type
    /// finds it too ([`Ctx::local_method`]).
    pub(crate) fn bind_local_method(
        &mut self,
        name: &str,
        method: Option<(String, String)>,
        term: Term,
        ty: Value,
    ) {
        self.locals.push(LocalName {
            name: name.to_string(),
            scope: self.scope.len(),
            term,
            base: self.level(),
            ty,
            method,
        });
        self.identity = fresh_identity();
    }

    /// The local method `field` on the type whose namespace key is `ns`, if
    /// one is in scope: its term in the current context, and its type.
    pub(crate) fn local_method(&self, ns: &str, field: &str) -> Result<Option<(Term, Value)>> {
        let Some(local) = self.locals.iter().rev().find(|l| {
            l.method
                .as_ref()
                .is_some_and(|(n, f)| n == ns && f == field)
        }) else {
            return Ok(None);
        };
        if !self
            .local_entry(&local.name)
            .is_some_and(|l| std::ptr::eq(l, local))
        {
            return Ok(None);
        }
        let term = local.term.shift(&self.g(), self.level() - local.base, 0)?;
        Ok(Some((term, local.ty.clone())))
    }

    /// The local definition `name` refers to, if it does: one bound after
    /// any variable of that name. Its term (in the current context) and type.
    pub(crate) fn local(&self, name: &str) -> Result<Option<(Term, Value)>> {
        let Some(local) = self.local_entry(name) else {
            let call = self.decreasing_call(name);
            if call.is_some() {
                crate::performs_memo::read(self, name, true);
            }
            return Ok(call);
        };
        let term = local.term.shift(&self.g(), self.level() - local.base, 0)?;
        Ok(Some((term, local.ty.clone())))
    }

    /// A use of `name`, resolved by `local`: a local definition is noted as a
    /// local, but the recursive call of a definition with `decreasing` (stood
    /// in for by `%rec`) is a use of the global definition.
    pub(crate) fn note_local_use(&self, name: &AstName, ty: &Value) {
        if self.local_entry(&name.text).is_some() {
            self.e.note_local(self, name, ty);
        } else {
            self.e.note_name(name);
        }
    }

    /// A new binder at `level` ends the variables fixed by text patterns
    /// at that level or deeper: their scopes are over, and the level is
    /// reused by an unrelated variable (SW-3315).
    fn forget_text_fixed_from(&self, level: usize) {
        let mut fixed = self.e.decl.text_fixed_vars.borrow_mut();
        if !fixed.is_empty() {
            fixed.retain(|(l, _)| *l < level);
        }
    }

    /// A use of the variable at `level`: remembered when a text pattern
    /// fixed its type to `Text`, so that an error at the use points at the
    /// pattern (SW-3315).
    pub(crate) fn note_text_fixed_use(&self, level: usize, at: Span) {
        let fixed = self.e.decl.text_fixed_vars.borrow();
        if fixed.is_empty() {
            return;
        }
        if let Some(&(_, pattern)) = fixed.iter().find(|(l, _)| *l == level) {
            self.e.decl.text_fixed_uses.borrow_mut().push((at, pattern));
        }
    }

    /// Every local definition that can be referred to: its name, its term in
    /// the current context, and its type (for `arithmetic`, which reads them as
    /// facts).
    pub(crate) fn visible_locals(&self) -> Result<Vec<(String, Term, Value)>> {
        let mut out = Vec::new();
        for local in &self.locals {
            if self
                .local_entry(&local.name)
                .is_some_and(|l| std::ptr::eq(l, local))
            {
                let term = local.term.shift(&self.g(), self.level() - local.base, 0)?;
                out.push((local.name.clone(), term, local.ty.clone()));
            }
        }
        Ok(out)
    }

    /// The name `level` can be referred to by, if any.
    pub(crate) fn name_of_level(&self, level: usize) -> Option<&str> {
        self.scope
            .iter()
            .rev()
            .find(|(n, l)| *l == level && self.lookup(n) == Some(level))
            .map(|(n, _)| n.as_str())
    }

    /// Whether a local definition called `name` is in scope.
    pub(crate) fn has_local(&self, name: &str) -> bool {
        self.local_entry(name).is_some()
    }

    fn local_entry(&self, name: &str) -> Option<&LocalName> {
        let found = self
            .locals
            .iter()
            .rev()
            .find(|l| l.name == name)
            .and_then(|local| {
                let shadowed = self.scope[local.scope..].iter().any(|(n, _)| n == name);
                (!shadowed).then_some(local)
            });
        crate::performs_memo::read(self, name, found.is_some());
        found
    }

    /// Every name a variable or local definition in scope can be referred to by.
    pub(crate) fn scope_names(&self) -> Vec<String> {
        crate::performs_memo::read_all(self);
        self.scope
            .iter()
            .map(|(n, _)| n.clone())
            .chain(self.locals.iter().map(|l| l.name.clone()))
            .collect()
    }

    /// Records the type the latest variable was declared with, as written: a
    /// term in the context of the variables before it.
    pub(crate) fn set_written(&mut self, ty: crate::dot::Written) {
        if let Some(last) = self.written.0.last_mut() {
            *last = Some(ty);
            let was = self.identity;
            self.identity = fresh_identity();
            // Still one binding added, with its written type: only a read
            // of its name can see that, and the memo treats any such read
            // as one that may matter.
            if let Some((now, before)) = self.last_bind
                && now == was
            {
                self.last_bind = Some((self.identity, before));
            }
        }
    }

    /// Makes `name` refer to an existing variable.
    pub fn alias(&mut self, name: &str, level: usize) {
        self.scope.0.push((name.to_string(), level));
        self.identity = fresh_identity();
    }

    /// The names made since `mark` ([`Ctx::alias`], [`Ctx::bind`]) taken out
    /// of scope, for [`Ctx::restore_names`] to put back.
    pub(crate) fn suspend_names(&mut self, from: usize, to: usize) -> Vec<(String, usize)> {
        self.identity = fresh_identity();
        self.scope.0.drain(from..to).collect()
    }

    /// Puts back names [`Ctx::suspend_names`] took out, at `at`.
    pub(crate) fn restore_names(&mut self, at: usize, names: Vec<(String, usize)>) {
        self.scope.0.splice(at..at, names);
        self.identity = fresh_identity();
    }

    /// Where the next name goes, for [`Ctx::suspend_names`].
    pub(crate) fn names_len(&self) -> usize {
        self.scope.len()
    }

    /// Makes every name that now refers to the variable at `old` refer to
    /// the one at `new` instead (a generalised `match`'s copies).
    pub(crate) fn rebind(&mut self, old: usize, new: usize) {
        let names: Vec<String> = self
            .scope
            .iter()
            .filter(|(n, level)| *level == old && self.lookup(n) == Some(old))
            .map(|(n, _)| n.clone())
            .collect();
        for n in names {
            self.scope.0.push((n, new));
        }
        self.identity = fresh_identity();
    }

    /// Whether `name` now means a variable named before the first `end`
    /// names, not a later one (a `let`'s) or a local definition.
    pub(crate) fn is_bound_before(&self, name: &str, end: usize) -> bool {
        let Some(position) = self.scope_position(name) else {
            return false;
        };
        position < end
            && !self
                .locals
                .iter()
                .any(|l| l.name == name && l.scope > position)
    }

    /// The last position of `name` in `scope`. A long scope is indexed once
    /// per identity ([`ScopeIndex`]), so a name is found in constant time
    /// however many `let`s came before it.
    fn scope_position(&self, name: &str) -> Option<usize> {
        let found = self.scope_position_unnoted(name);
        crate::performs_memo::read(self, name, found.is_some());
        found
    }

    fn scope_position_unnoted(&self, name: &str) -> Option<usize> {
        let scan = || {
            let found = self.scope.iter().rposition(|(n, _)| n == name);
            #[cfg(feature = "test-bypass")]
            crate::work_counts::scanned(self.scope.len() - found.unwrap_or(0));
            found
        };
        if self.scope.len() < INDEXED_SCOPE {
            return scan();
        }
        let mut index = self.scope_index.borrow_mut();
        let index = match &mut *index {
            Some(i) if i.identity == self.identity && i.len == self.scope.len() => i,
            stale => {
                let mut last = stitchwort_core::collections::HashMap::default();
                last.reserve(self.scope.len());
                for (position, (n, _)) in self.scope.iter().enumerate() {
                    last.insert(name_hash(n), position);
                }
                stale.insert(ScopeIndex {
                    identity: self.identity,
                    len: self.scope.len(),
                    last,
                })
            }
        };
        let found = match index.last.get(&name_hash(name)) {
            None => None,
            Some(&position) if self.scope[position].0 == name => Some(position),
            // Another name with the same hash is later: scanned.
            Some(_) => scan(),
        };
        debug_assert_eq!(
            found,
            self.scope.iter().rposition(|(n, _)| n == name),
            "a stale scope index for {name}"
        );
        found
    }

    /// The variable `name` refers to, unless it's a local definition bound
    /// after it ([`Ctx::local`]).
    pub(crate) fn lookup(&self, name: &str) -> Option<usize> {
        let position = self.scope_position(name)?;
        let level = self.scope[position].1;
        let shadowed = self
            .locals
            .iter()
            .any(|l| l.name == name && l.scope > position);
        (!shadowed).then_some(level)
    }

    pub fn eval(&self, term: &Term) -> Result<Value> {
        Ok(eval(&self.g(), &self.env, term)?)
    }

    /// Unfolded read-back, which runs out (E-RESOURCE size) where a user's
    /// hypothesis or goal unfolds past the limit: callers that only need a
    /// convertible term use [`Ctx::quote_or_written`] (SW-4336).
    pub fn quote_unfolded(&self, value: &Value) -> Result<Term> {
        Ok(quote_unfolded(&self.g(), self.level(), value)?)
    }

    /// Read-back of a small internal term (a builtin's type, a test value)
    /// that cannot be a user's hypothesis or goal ([`quote_internal`]).
    pub fn quote_internal(&self, value: &Value) -> Result<Term> {
        Ok(quote_internal(&self.g(), self.level(), value)?)
    }

    /// [`Ctx::quote_unfolded`], or the value as written ([`quote_or_written`]) where
    /// it is too large to read back unfolded: for a term the elaboration
    /// keeps, such as the type an equation is at, when a user's hypothesis
    /// or goal makes the unfolding huge (SW-4237).
    pub fn quote_or_written(&self, value: &Value) -> Result<Term> {
        Ok(quote_or_written(&self.g(), self.level(), value)?.0)
    }

    /// [`Ctx::quote_unfolded`] for a note in a message, or `None` past
    /// [`UNFOLD_NODES`] nodes: `Parse.exactly 2^128 p` unfolds 2^128 levels
    /// deep, and a note does without a side that big (SW-2580).
    pub fn quote_for_note(&self, value: &Value) -> Option<Term> {
        quote_at_most(&self.g(), self.level(), value, UNFOLD_NODES)
            .ok()
            .flatten()
    }

    /// `side`'s normal form for a note, read back on first use ([`NoteSide`]).
    pub(crate) fn normal_of<'s>(&self, side: &'s NoteSide) -> Option<&'s Term> {
        side.normal
            .get_or_init(|| self.quote_for_note(side.value))
            .as_ref()
    }

    /// `side` with calls written as calls, for a note, read back on first
    /// use ([`NoteSide`]).
    pub(crate) fn shown_of<'s>(&self, side: &'s NoteSide) -> Option<&'s Term> {
        side.shown
            .get_or_init(|| self.quote_shown_for_note(side.value))
            .as_ref()
    }

    /// [`Ctx::quote_for_note`] with calls written as calls, one that steps
    /// at once by that step (`value::quote_shown`).
    pub fn quote_shown_for_note(&self, value: &Value) -> Option<Term> {
        stitchwort_core::value::quote_shown_at_most(&self.g(), self.level(), value, UNFOLD_NODES)
            .ok()
            .flatten()
    }

    /// [`Ctx::quote_unfolded`] with calls written as calls, not their unfoldings
    /// (`value::quote_folded`): for terms the elaboration produces, such as
    /// annotations and helper types. A value too large to write out that
    /// way is written as written instead ([`quote_folded`]).
    pub fn quote_folded(&self, value: &Value) -> Result<Term> {
        Ok(quote_folded(&self.g(), self.level(), value)?)
    }

    /// Whether a `let` in scope has a value that isn't cheap to compute
    /// ([`crate::bind::cheap`]): one whose occurrences [`Ctx::share_lets`]
    /// is worth folding back.
    pub(crate) fn has_costly_lets(&self) -> bool {
        (0..self.level()).any(|l| self.costly_let(l))
    }

    fn costly_let(&self, level: usize) -> bool {
        matches!(self.lets.get(level), Some(Some(def)) if !crate::bind::cheap(&def.value))
    }

    /// `term`, a term in the context read back as written, with each
    /// occurrence of the value of a `let` in scope folded back to its
    /// variable, as zonking does for a metavariable's solution inside the
    /// `let` (`unify::zonk_in`); `None` if there's none. In a value, a
    /// `let`'s variable is its value, so a term the program runs, read
    /// back from one, would compute the value again at each occurrence
    /// instead of sharing it.
    ///
    /// A `let`'s value is looked for in two forms: as the context holds it,
    /// with the values of the `let`s it mentions in it, latest `let` first,
    /// so that it is folded whole before its parts are (`192 * length`
    /// computed with `length`'s value is no longer `192 * length`); then as
    /// written, with those `let`s as variables, earliest first, as zonking
    /// does.
    pub(crate) fn share_lets(&self, term: &Term) -> Result<Option<Term>> {
        use crate::unify::{cheaply, refold, value_forms, worth_folding};
        let g = self.g();
        let costly: Vec<usize> = (0..self.level()).filter(|&l| self.costly_let(l)).collect();
        let forms = |l: usize, value: &dyn Fn() -> stitchwort_core::budget::Result<Value>| {
            let Some(Some(def)) = self.lets.get(l) else {
                return Vec::new();
            };
            let env: Vec<Value> = (0..l).map(Value::var).collect();
            cheaply(&g, || {
                let ty = eval(&g, &env, &def.ty)?;
                let proof =
                    stitchwort_core::value::mark_of_type(&g, &ty, &|_| None, l + 1_000_000)?
                        .is_proof();
                value_forms(&g, l, &value()?, proof)
            })
            .unwrap_or_default()
        };
        let mut around = Vec::new();
        for &l in costly.iter().rev() {
            for normal in forms(l, &|| Ok(self.env[l].clone())) {
                if worth_folding(&g, &normal) {
                    around.push((l, l, Rc::new(normal)));
                }
            }
        }
        for &l in &costly {
            let Some(Some(def)) = self.lets.get(l) else {
                continue;
            };
            let env: Vec<Value> = (0..l).map(Value::var).collect();
            for normal in forms(l, &|| eval(&g, &env, &def.value)) {
                if worth_folding(&g, &normal) {
                    around.push((l, l, Rc::new(normal)));
                }
            }
        }
        if around.is_empty() {
            return Ok(None);
        }
        let shared = refold(&g, term.clone(), self.level(), &around).map_err(|e| match e {
            crate::unify::ZonkError::Resource(e) => e,
            crate::unify::ZonkError::Unsolved(_) => unreachable!("refolding solves nothing"),
        })?;
        Ok((!stitchwort_core::value::same_term(&shared, term)).then_some(shared))
    }

    /// `Ok(false)` if `a` and `b` can't be made equal; an error if it ran out
    /// of resources finding out.
    #[track_caller]
    #[must_use = "`false` means the two can't be made equal"]
    pub fn unify(&self, a: &Value, b: &Value) -> Result<bool> {
        Ok(unify(&self.u(), self.level(), a, b)?)
    }

    /// [`Ctx::unify`] where the two are expected to be made equal (an
    /// unknown row or divergence settled to the value a rule demands): a
    /// failure (scope, occurs check) is a mismatch, not carried on from.
    pub(crate) fn unify_settling(&self, a: &Value, b: &Value) -> Result<()> {
        if self.unify(a, b)? {
            Ok(())
        } else {
            Err(self.mismatch(b, a))
        }
    }

    /// Whether `a` and `b` are equal by computation, solving nothing, with
    /// a computation stuck on an unknown solved since either was computed
    /// taken as what it computes to now. `value::conv` reads a solved
    /// unknown as its solution wherever it meets one (`Box ?a`, with `?a`
    /// solved as `Nat` since, is `Box Nat`), but a definition's `case` that
    /// was stuck on the unknown stays the stuck call, which isn't the
    /// constructor it now computes to (SW-862, SW-5640). So where `conv`
    /// says they differ and something has been solved, both are computed
    /// again (`interfaces::refresh`) and compared once more.
    pub(crate) fn conv_now(&self, a: &Value, b: &Value) -> Result<bool> {
        let g = self.g();
        if stitchwort_core::value::conv(&g, self.level(), a, b)? {
            return Ok(true);
        }
        if self.metas().meta_trail.borrow().is_empty() {
            return Ok(false);
        }
        let a = crate::interfaces::refresh(self, a)?;
        let b = crate::interfaces::refresh(self, b)?;
        Ok(stitchwort_core::value::conv(&g, self.level(), &a, &b)?)
    }

    /// The names the variables are shown by in a message (SW-1000): each by
    /// the name it can be referred to by here, if any (a `match` arm's own
    /// name for a variable an earlier arm named otherwise), else by its own;
    /// and never two different variables alike. Of variables shown alike,
    /// those that can't be referred to get a `✝`, and those still alike are
    /// numbered, the innermost unnumbered: `x✝`, then `x✝¹`, `x✝²`
    /// outwards. With `dagger`, every variable that can't be referred to
    /// gets a `✝`, as a goal's context lists it. A compiler-made `%x` or a
    /// `_` is left as it is.
    pub(crate) fn shown_names(&self, dagger: bool) -> Vec<Name> {
        let level = self.level();
        let mut referable: Vec<Option<&str>> = vec![None; level];
        let mut seen: stitchwort_core::collections::HashSet<&str> = Default::default();
        // A repeat's hidden binder can't be written: it is shown by the
        // name it repeats, which the dagger below marks.
        let mut repeats: Vec<Option<String>> = vec![None; level];
        for (position, (n, l)) in self.scope.iter().enumerate().rev() {
            if !seen.insert(n.as_str()) {
                continue;
            }
            if let Some(base) = repeat_base(n) {
                if *l < level && referable[*l].is_none() {
                    repeats[*l] = Some(base.to_string());
                }
                continue;
            }
            let shadowed = (self.locals.iter()).any(|x| x.name == *n && x.scope > position);
            if !shadowed && *l < level && referable[*l].is_none() {
                referable[*l] = Some(n);
            }
        }
        let mut shown: Vec<Name> = (referable.iter().zip(&self.names).zip(repeats))
            .map(|((r, raw), repeat)| match (r, repeat) {
                (Some(r), _) => Name::from(*r),
                (None, Some(repeat)) => Name::from(repeat),
                (None, None) => repeat_base(raw).map_or_else(|| raw.clone(), Name::from),
            })
            .collect();
        let mut count: stitchwort_core::collections::HashMap<Name, usize> = Default::default();
        for n in &shown {
            *count.entry(n.clone()).or_default() += 1;
        }
        for l in 0..level {
            let n = &shown[l];
            if referable[l].is_some() || n.starts_with('%') || &**n == "_" || n.contains('✝') {
                continue;
            }
            if dagger || count[n] > 1 {
                shown[l] = format!("{n}✝").into();
            }
        }
        // Those still alike, numbered from the innermost out.
        let mut later: stitchwort_core::collections::HashMap<Name, usize> = Default::default();
        for l in (0..level).rev() {
            if !shown[l].ends_with('✝') {
                continue;
            }
            let k = later.entry(shown[l].clone()).or_default();
            if *k > 0 {
                shown[l] = format!("{}{}", shown[l], superscript(*k)).into();
            }
            *k += 1;
        }
        shown
    }

    pub fn show(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::value_for_message_in(&g, self.e, &names, &shown),
            None => pretty::value_for_message_in(&g, self.e, &names, value),
        }
    }

    /// [`Ctx::show`], with `Bool` facts `e = True` written in full rather
    /// than as the proposition `e` (SW-7179).
    pub fn show_full_bool(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::value_for_message_full_bool_in(&g, self.e, &names, &shown),
            None => pretty::value_for_message_full_bool_in(&g, self.e, &names, value),
        }
    }

    /// The proofs a generalised `match` (`cases`) took out of its goal that
    /// are in scope ([`crate::matching::TakenProof`]), each with the value
    /// it was written with.
    fn taken_proofs_in_scope(&self) -> Vec<(usize, Value)> {
        let taken = self.e.decl.taken_proofs.borrow();
        let level = self.level();
        if taken.iter().all(|t| t.level >= level) {
            return Vec::new();
        }
        let g = self.g();
        taken
            .iter()
            .filter(|t| t.level < level && t.vars <= self.env.len())
            .filter_map(|t| {
                let value = eval(&g, &self.env[..t.vars], &t.term).ok()?;
                Some((t.level, value))
            })
            .collect()
    }

    /// [`Ctx::taken_proofs_in_scope`], as terms shifted into the current
    /// context, for one already read back.
    fn taken_terms_in_scope(&self) -> Vec<(usize, Term)> {
        let taken = self.e.decl.taken_proofs.borrow();
        let level = self.level();
        if taken.iter().all(|t| t.level >= level) {
            return Vec::new();
        }
        let g = self.g();
        taken
            .iter()
            .filter(|t| t.level < level && t.vars <= level)
            .filter_map(|t| Some((t.level, t.term.shift(&g, level - t.vars, 0).ok()?)))
            .collect()
    }

    /// `value` with the proofs a generalised `match` took out of its goal
    /// written as they were (`(Some v).get (h n)`), the goal at an arm as
    /// the user wrote it: display only, the value and the term are what they
    /// were (SW-6899). `None` if no such proof is in scope, the usual case.
    fn with_taken_proofs(&self, value: &Value) -> Option<Value> {
        let taken = self.taken_proofs_in_scope();
        let g = self.g();
        proofs_as_written(&g, &self.env, &taken, value)
    }

    /// What [`Ctx::with_taken_proofs`] needs, kept for a goal printed later
    /// (at the end of the declaration, after the proofs are dropped from the
    /// declaration): `None` if no such proof is in scope.
    pub(crate) fn taken_display(&self) -> Option<TakenDisplay> {
        let values = self.taken_proofs_in_scope();
        let terms = self.taken_terms_in_scope();
        if values.is_empty() && terms.is_empty() {
            return None;
        }
        Some(TakenDisplay {
            level: self.level(),
            env: self.env.clone(),
            values,
            terms,
        })
    }

    /// [`Ctx::with_taken_proofs`] for a term already read back: each proof
    /// written as it was. `None` if no such proof is in scope.
    fn with_taken_proofs_term(&self, term: &Term) -> Option<Term> {
        let taken = self.taken_terms_in_scope();
        let g = self.g();
        proofs_as_written_term(&g, self.level(), &taken, term)
    }

    /// [`Ctx::show`], but every call stays a call: the value as written,
    /// after filling in the arguments, rather than what it computes to.
    pub fn show_as_written(&self, value: &Value) -> String {
        match stitchwort_core::value::quote_as_written_shown(&self.g(), self.level(), value) {
            Ok(term) => self.show_term(&term),
            Err(_) => "…".into(),
        }
    }

    /// [`Ctx::show_as_written`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    fn show_as_written_full_bool(&self, value: &Value) -> String {
        match stitchwort_core::value::quote_as_written_shown(&self.g(), self.level(), value) {
            Ok(term) => self.show_term_full_bool(&term),
            Err(_) => "…".into(),
        }
    }

    /// [`Ctx::show`] for one side of an equation written `a = b`.
    pub fn show_side(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::side_for_message_in(&g, self.e, &names, &shown),
            None => pretty::side_for_message_in(&g, self.e, &names, value),
        }
    }

    /// [`Ctx::show`], but with calls unfolded: what `value` computes to,
    /// for a message that says so.
    pub fn show_unfolded(&self, value: &Value) -> String {
        // A message shows a few hundred characters of the top of a value, so
        // only this many levels are read back (and [`UNFOLD_NODES`] nodes,
        // for a value that is wide rather than deep).
        const UNFOLD_DEPTH: usize = 12;
        match stitchwort_core::value::quote_unfolded_shown_to_depth(
            &self.g(),
            self.level(),
            value,
            UNFOLD_NODES,
            UNFOLD_DEPTH,
        ) {
            Ok(Some(term)) => {
                let term = self.with_taken_proofs_term(&term).unwrap_or(term);
                pretty::term_for_message_in(&self.g(), self.e, &self.shown_names(false), &term)
            }
            Ok(None) | Err(_) => "…".into(),
        }
    }

    /// `d` with the "is opaque" notes (docs/proposals/opaque-definitions.md
    /// §6.10) for the opaque definitions left folded in `values`, the sides
    /// of a failed comparison. Error path only.
    pub fn with_opaque_notes(&self, d: Diagnostic, values: &[&Value]) -> Diagnostic {
        let sides: Vec<NoteSide> = values.iter().map(|v| NoteSide::new(v)).collect();
        self.with_opaque_notes_in(d, &sides)
    }

    /// [`Ctx::with_opaque_notes`] over sides already (or yet to be) read back.
    pub(crate) fn with_opaque_notes_in(&self, d: Diagnostic, sides: &[NoteSide]) -> Diagnostic {
        let g = self.g();
        if self.e.only_tested() || crate::opaque::none_opaque(&g) {
            return d;
        }
        let terms: Vec<Term> = sides
            .iter()
            .filter_map(|s| self.normal_of(s).cloned())
            .collect();
        let ids = crate::opaque::declined_in(&g, &terms);
        crate::opaque::opaque_notes(self.e, &ids)
            .into_iter()
            .fold(d, Diagnostic::with_note)
    }

    /// `d` with a note for each hypothesis `h: e = C` (`C` a constructor)
    /// whose `e` occurs inside a function in `values`, as they compute
    /// (SW-882): `byComputing` and `cases` compute and split, but don't rewrite with
    /// `h`, so `anyRemoved (ys => ok x && …) rest` keeps its `ok x` though
    /// `step: ok x = True` is in scope. `rewrite h` reaches it, since `e`
    /// can't mention the function's parameter. If `e` is a `match`'s
    /// scrutinee, the occurrence came in after the `match` refined the goal
    /// (from a lemma's statement, or a term written in the branch). Error
    /// path only.
    pub(crate) fn with_unused_equation_notes(
        &self,
        d: Diagnostic,
        values: &[&Value],
    ) -> Diagnostic {
        let sides: Vec<NoteSide> = values.iter().map(|v| NoteSide::new(v)).collect();
        self.with_unused_equation_notes_in(d, &sides)
    }

    /// [`Ctx::with_unused_equation_notes`] over sides already (or yet to be)
    /// read back.
    pub(crate) fn with_unused_equation_notes_in(
        &self,
        mut d: Diagnostic,
        sides: &[NoteSide],
    ) -> Diagnostic {
        let g = self.g();
        let level = self.level();
        let hay: Vec<&Term> = sides.iter().filter_map(|s| self.normal_of(s)).collect();
        if hay.is_empty() {
            return d;
        }
        for l in (0..level).rev() {
            let Some(name) = self.name_of_level(l) else {
                continue;
            };
            let Ok(Value::Eq(_, lhs, rhs)) = force(&g, self.types[l].clone()) else {
                continue;
            };
            if !matches!(
                force(&g, (*rhs).clone()),
                Ok(Value::Ctor(..) | Value::Nat(_))
            ) {
                continue;
            }
            let Some(needle) = self.quote_for_note(&lhs) else {
                continue;
            };
            if matches!(needle.strip_loc(), Term::Ctor(..) | Term::Nat(_)) {
                continue;
            }
            let under_binder = |t: &&Term| {
                t.subterms().any(|(sub, under)| {
                    under > 0 && crate::matching::same_shifted(&needle, sub, under, 0)
                })
            };
            if !hay.iter().any(under_binder) {
                continue;
            }
            let shown = pretty::term_for_message_in(&g, self.e, &self.shown_names(false), &needle);
            let ty = self.show(&self.types[l]);
            let matched = self.scrutinees.iter().any(|(base, s, ..)| {
                s.shift(&g, level - base, 0)
                    .is_ok_and(|s| crate::matching::same(&s, &needle))
            });
            let why = if matched {
                format!(
                    " This `{shown}` came in after the `match` on it (from a lemma's statement \
                     or a term written in the branch), so the `match` didn't replace it."
                )
            } else {
                String::new()
            };
            d = d.with_note(format!(
                "`{shown}` is inside a function here, where `{name}: {ty}` isn't used: `byComputing` \
                 and `cases` compute, but don't rewrite with a hypothesis.{why} `rewrite \
                 {name} then …` does, as `{shown}` doesn't mention the function's parameter"
            ));
        }
        d
    }

    /// [`Ctx::show`], with the arguments the compiler fills in.
    pub fn show_hidden(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::value_for_message_hidden_in(&g, self.e, &names, &shown),
            None => pretty::value_for_message_hidden_in(&g, self.e, &names, value),
        }
    }

    /// [`Ctx::show_hidden`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    pub fn show_hidden_full_bool(&self, value: &Value) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => {
                pretty::value_for_message_hidden_full_bool_in(&g, self.e, &names, &shown)
            }
            None => pretty::value_for_message_hidden_full_bool_in(&g, self.e, &names, value),
        }
    }

    /// Whether `a` and `b` differ only in arguments the compiler fills in,
    /// as shown (calls folded) or as computed. Error path only.
    pub fn differ_only_in_hidden(&self, a: &Value, b: &Value) -> bool {
        self.differ_only_in_hidden_in(&NoteSide::new(a), &NoteSide::new(b))
    }

    /// [`Ctx::differ_only_in_hidden`] over sides already (or yet to be) read back.
    pub(crate) fn differ_only_in_hidden_in(&self, a: &NoteSide, b: &NoteSide) -> bool {
        let g = self.g();
        [
            (self.shown_of(a), self.shown_of(b)),
            (self.normal_of(a), self.normal_of(b)),
        ]
        .iter()
        .any(|pair| match pair {
            (Some(x), Some(y)) => pretty::differ_only_in_hidden(&g, x, y),
            _ => false,
        })
    }

    /// Where what `a` and `b` compute to first differ, as a note. Error
    /// path only.
    pub fn first_difference_note(&self, a: &Value, b: &Value) -> Option<String> {
        self.first_difference(a, b).map(difference_note)
    }

    /// [`Self::first_difference_note`], but nothing when the parts that
    /// differ are the whole sides, which the message has shown already.
    pub fn first_difference_inside_note(&self, a: &Value, b: &Value) -> Option<String> {
        let found = self.first_difference(a, b)?;
        if found.left == self.show(a) && found.right == self.show(b) {
            return None;
        }
        Some(difference_note(found))
    }

    /// Where what `a` and `b` compute to first differ, when that is below
    /// their outermost layer and printed apart. Error path only.
    fn first_difference(&self, a: &Value, b: &Value) -> Option<pretty::Difference> {
        let g = self.g();
        let level = self.level();
        // Read back only this deep: `Parse.exactly 2^128 p` unfolds 2^128
        // levels deep (SW-2580). Deeper parts are `…` on both sides, which
        // compare alike, so a difference is only found above the depth.
        const DIFFERENCE_DEPTH: usize = 256;
        let shown = |v| {
            stitchwort_core::value::quote_unfolded_shown_to_depth(
                &g,
                level,
                v,
                UNFOLD_NODES,
                DIFFERENCE_DEPTH,
            )
            .ok()
            .flatten()
        };
        let (x, y) = (shown(a)?, shown(b)?);
        let found = pretty::first_difference_in(&g, self.e, &self.shown_names(false), &x, &y)?;
        if found.left == found.right || found.left == "…" || found.right == "…" {
            return None;
        }
        Some(found)
    }

    /// `d` with a note saying the sides are different updates, for two
    /// sides that print alike but whose values, as shown or computed, call
    /// two different helpers of updates (each prints as `{ x | f = s }`).
    /// Error path only.
    pub fn with_alike_updates_note(&self, d: Diagnostic, values: &[&Value]) -> Diagnostic {
        let sides: Vec<NoteSide> = values.iter().map(|v| NoteSide::new(v)).collect();
        self.with_alike_updates_note_in(d, &sides)
    }

    /// [`Ctx::with_alike_updates_note`] over sides already (or yet to be)
    /// read back.
    pub(crate) fn with_alike_updates_note_in(
        &self,
        d: Diagnostic,
        sides: &[NoteSide],
    ) -> Diagnostic {
        let mut helpers: Vec<stitchwort_core::DefId> = Vec::new();
        for side in sides {
            let terms = [self.shown_of(side), self.normal_of(side)];
            for term in terms.iter().flatten() {
                for (t, _) in term.subterms() {
                    if let Term::Def(id) = t
                        && self.e.tables.update_shown.contains_key(id)
                        && !helpers.contains(id)
                    {
                        helpers.push(*id);
                    }
                }
            }
        }
        if helpers.len() < 2 {
            return d;
        }
        d.with_note(
            "these are different updates that print alike: each `{ x | f = s }` is made into a \
             hidden function of its own, and two are equal only when they replace the same \
             fields with the same values and neither calls the definition it's written in \
             (here they may differ in a part shown as `…`, or one may be in a recursive \
             definition); to prove something about both, name the update as a `def` and use \
             it in both places",
        )
    }

    pub fn error(
        &self,
        code: &'static str,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> Diagnostic {
        Diagnostic::error(code, message).with_label(self.span, label)
    }

    /// A new metavariable, applied to every variable in scope (except those a
    /// case branch has replaced by a constructor), so its solution may depend
    /// on them.
    pub fn fresh_meta(&self) -> Term {
        let mut term = Term::Meta(self.metas().new_meta(self.span));
        for (level, value) in self.env.iter().enumerate() {
            if matches!(value, Value::Neutral(Head::Var(l, _, _), s) if *l == level && s.is_empty())
            {
                term = Term::app(term, Term::Var(self.level() - 1 - level));
            }
        }
        term
    }

    /// [`Ctx::fresh_meta`], of type `ty`, recorded for unification
    /// ([`stitchwort_core::globals::Meta::ty`]).
    pub fn fresh_meta_of(&self, ty: &Value) -> Term {
        let term = self.fresh_meta();
        let (head, args) = term.spine();
        if let Term::Meta(m) = head {
            self.metas().set_meta_type(*m, ty.clone(), args.len());
            let scope = args.iter().filter_map(|a| match a.strip_loc() {
                Term::Var(ix) => Some(self.level() - 1 - ix),
                _ => None,
            });
            self.metas().set_meta_scope(*m, scope.collect());
        }
        term
    }

    /// [`Ctx::show`], except that the expected type of the declaration's body
    /// is shown as it was written when it is a comparison: `3 < n` rather
    /// than `4 ≤ n`, what `<` computes to (SW-3100).
    fn show_expected(&self, expected: &Value) -> String {
        if let Some(written) = self.written_form(expected) {
            return self.show(&written);
        }
        if let Some((_, goal)) = &self.goal
            && written_comparison(&self.g(), goal)
            && let Some(goal) = self.goal_as_written(expected)
        {
            return self.show_term(&goal);
        }
        self.show(expected)
    }

    /// [`Ctx::show_expected`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    fn show_expected_full_bool(&self, expected: &Value) -> String {
        if let Some(written) = self.written_form(expected) {
            return self.show_full_bool(&written);
        }
        if let Some((_, goal)) = &self.goal
            && written_comparison(&self.g(), goal)
            && let Some(goal) = self.goal_as_written(expected)
        {
            return self.show_term_full_bool(&goal);
        }
        self.show_full_bool(expected)
    }

    /// The expected type as the user wrote it (`Grid`), when `expected` is
    /// what the type being checked against computes to (`List (List Nat)`):
    /// the two print alike. Error path only.
    fn written_form(&self, expected: &Value) -> Option<Value> {
        let written = self.e.decl.written_expected.borrow().clone()?;
        (self.show_unfolded(&written) == self.show(expected)).then_some(written)
    }

    /// The declaration's statement as written, when `expected` is the type
    /// of its whole body, folded or not: `Parse.Reads p spec`, where checking
    /// may have unfolded it to the `∀` it stands for. Error path only, so
    /// the comparison runs aside, on a budget of its own: without the
    /// conversion shortcuts, two equal values with huge normal forms are
    /// compared node by node, and that must not run out the declaration's
    /// budget and turn the mismatch into E-RESOURCE (SW-3660).
    fn goal_as_written(&self, expected: &Value) -> Option<Rc<Term>> {
        if let Some(term) = self.arm_goal_as_written(expected) {
            return Some(Rc::new(term));
        }
        let (level, goal) = self.goal.as_ref()?;
        let g = self.g();
        let same = *level == self.level()
            && g.machine.budget.aside(crate::assume::side_limits(), || {
                self.eval(goal).is_ok_and(|v| {
                    stitchwort_core::value::conv(&g, *level, &v, expected).unwrap_or(false)
                })
            });
        same.then(|| goal.clone())
    }

    /// [`Ctx::goal_as_written`] inside a `match` arm: the statement's own
    /// term is read at the arm's variables (`f` is `0` or `Succ g` there, and
    /// `g` is a variable the statement never had), so it is evaluated in the
    /// context as it was where the statement was written, which the arm's
    /// context extends, and read back at the arm's level with calls kept
    /// (SW-7160). `None` where the context is the statement's own (no
    /// variable bound since, none of its variables given a value), or where
    /// `expected` isn't that goal.
    pub(crate) fn arm_goal_as_written(&self, expected: &Value) -> Option<Term> {
        let (level, goal) = self.goal.as_ref()?;
        let prefix = self.env.get(..*level)?;
        let refined = prefix.iter().enumerate().any(|(l, v)| {
            !matches!(v, Value::Neutral(stitchwort_core::value::Head::Var(m, ..), sp)
                if *m == l && sp.is_empty())
        });
        if *level == self.level() && !refined {
            return None;
        }
        let g = self.g();
        let value = eval(&g, prefix, goal).ok()?;
        let same = g.machine.budget.aside(crate::assume::side_limits(), || {
            stitchwort_core::value::conv(&g, self.level(), &value, expected).unwrap_or(false)
        });
        if !same {
            return None;
        }
        stitchwort_core::value::quote_as_written_shown(&g, self.level(), &value).ok()
    }

    /// Whether the declaration body being checked is a proof (its type is a
    /// proposition) or a value, when the head of its written type shows it.
    /// Error path only, so nothing is evaluated: a large or opaque type must
    /// not be forced just to word a note.
    pub(crate) fn body_wants_proof(&self) -> Option<bool> {
        let (_, goal) = self.goal.as_ref()?;
        let g = self.g();
        let mut head: &Term = goal;
        loop {
            match head {
                Term::Loc(_, inner) | Term::Ann(inner, _) => head = inner,
                Term::Pi(_, _, _, cod, _) => head = cod,
                Term::App(function, _, _) => head = function,
                _ => break,
            }
        }
        match head {
            Term::Eq(..) => Some(true),
            Term::Data(d, _) => match g.data(*d).sort() {
                Sort::Prop => Some(true),
                Sort::Type(0) => Some(false),
                Sort::Type(_) => None,
            },
            // A predicate such as `x ≠ y`, or a name for a type of data.
            Term::Def(id) => {
                let mut result = g.def(*id).ty().strip_loc();
                while let Term::Pi(_, _, _, cod, _) = result {
                    result = cod.strip_loc();
                }
                match result {
                    Term::Sort(Sort::Prop) => Some(true),
                    Term::Sort(Sort::Type(0)) => Some(false),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(crate) fn show_term(&self, term: &Term) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs_term(term) {
            Some(shown) => pretty::term_for_message_in(&g, self.e, &names, &shown),
            None => pretty::term_for_message_in(&g, self.e, &names, term),
        }
    }

    /// [`Ctx::show_term`], with `Bool` facts written in full
    /// ([`Ctx::show_full_bool`]).
    fn show_term_full_bool(&self, term: &Term) -> String {
        let g = self.g();
        let names = self.shown_names(false);
        match self.with_taken_proofs_term(term) {
            Some(shown) => pretty::term_for_message_full_bool_in(&g, self.e, &names, &shown),
            None => pretty::term_for_message_full_bool_in(&g, self.e, &names, term),
        }
    }

    /// For a mismatch of an unknown type constructor applied to an argument
    /// (`_f _a`) with a type (`Pair Nat Bool`), where obligations ask an
    /// interface of the constructor (`Functor _f`): why the instances didn't
    /// say what it is (`unify::by_instance`). The type has no instance of
    /// one of them, or two of them leave different arguments open.
    fn former_note(&self, expected: &Value, found: &Value) -> Option<String> {
        let g = self.g();
        let Ok(Value::Neutral(Head::Meta(m), spine)) = force(&g, expected.clone()) else {
            return None;
        };
        let Ok(Value::Data(d, _)) = force(&g, found.clone()) else {
            return None;
        };
        if spine.is_empty() {
            return None;
        }
        // Those set aside too: a comparison resumed while the obligations
        // are retried fails with them out of the list.
        let mut asked =
            crate::interfaces::former_obligations(&g, &self.e.attempt.obligations.borrow(), m)
                .ok()?;
        for found in
            crate::interfaces::former_obligations(&g, &self.e.attempt.set_aside.borrow(), m).ok()?
        {
            if !asked.contains(&found) {
                asked.push(found);
            }
        }
        let instances = &self.e.tables.instances;
        let data = g.data(d);
        let type_name = data.name().rsplit('.').next().unwrap_or(data.name());
        let mut open = Vec::new();
        for (interface, _) in &asked {
            let shown = g.data(*interface).name();
            let shown = shown.rsplit('.').next().unwrap_or(shown).to_string();
            match crate::interfaces::open_argument(&g, instances, *interface, d).ok()? {
                Some(k) => open.push((shown, k)),
                None if shown == "Monad" => {
                    return Some(self.monad_callback_note(type_name));
                }
                None => {
                    return Some(format!(
                        "`{type_name}` has no `{shown}` instance, which is what would say which \
                         of its arguments the type constructor leaves open"
                    ));
                }
            }
        }
        let (first, k) = open.first()?;
        let param = self.metas().metas.borrow().get(m)?.param.clone()?;
        let (second, j) = open.iter().find(|(_, j)| j != k)?;
        let params: Vec<String> = data
            .params()
            .iter()
            .chain(data.indices())
            .map(|(x, _)| x.to_string())
            .collect();
        let name = |k: usize| {
            params
                .get(k)
                .cloned()
                .unwrap_or_else(|| format!("{}", k + 1))
        };
        Some(format!(
            "`{type_name}`'s `{first}` instance leaves its argument `{}` open and its `{second}` \
             instance leaves `{}`, so `{param}` isn't worked out from a `{type_name}`: \
             either could be meant",
            name(*k),
            name(*j)
        ))
    }

    /// The note for a value of the plain type `type_name` where a `Monad`'s
    /// applied type `f b` is wanted, as when a callback to `traverse` or
    /// `flatMap` returns no container. It leaves the callee to the notes on
    /// the unknown `f` (its origin), which not every call records, so it is
    /// worded for either.
    fn monad_callback_note(&self, type_name: &str) -> String {
        format!(
            "this has to be a value inside a monad (such as `Option {type_name}`), but it is a \
             plain `{type_name}`. If this is a callback to `traverse` or `flatMap` that needs \
             no monad, `map` changes each element; an effect such as `{{Fail}}` goes in the \
             callback's own row, not in a monad"
        )
    }

    pub(crate) fn mismatch(&self, expected: &Value, found: &Value) -> Diagnostic {
        self.mismatch_of(None, expected, found)
    }

    /// [`Ctx::mismatch`], with the term being compared where the caller has
    /// it: a note names the fact a term was taken as a `Bool` equation
    /// (`Eq.flipped same`), which the types alone don't.
    pub(crate) fn mismatch_of(
        &self,
        term: Option<&Term>,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        // Only here are unknowns told apart by subscripts: two sides are
        // compared, and `unknown_notes` shortens the labels again.
        let store = &self.metas();
        let before = store.label_subscripts.replace(true);
        let d = self.mismatch_worded(term, expected, found);
        store.label_subscripts.set(before);
        d
    }

    /// Whether `value` is a `Bool` fact `e = True` at the top level: `Some(true)`
    /// when it is shown as the bare test `e`, `Some(false)` when as the
    /// explicit equation `e = True`, and `None` otherwise (SW-7179).
    fn bool_true_fact_bare_test(&self, value: &Value) -> Option<bool> {
        let g = self.g();
        let Value::Eq(_, _, rhs) = force(&g, value.clone()).ok()? else {
            return None;
        };
        let Value::Ctor(d, c, _) = force(&g, (*rhs).clone()).ok()? else {
            return None;
        };
        if g.env.registry().ctor(Builtin::True) != Some((d, c)) {
            return None;
        }
        let names = self.shown_names(false);
        match self.with_taken_proofs(value) {
            Some(shown) => pretty::bool_true_fact_bare_test_in(&g, self.e, &names, &shown),
            None => pretty::bool_true_fact_bare_test_in(&g, self.e, &names, value),
        }
    }

    fn mismatch_worded(&self, term: Option<&Term>, expected: &Value, found: &Value) -> Diagnostic {
        let mut expected_shown = self.show_expected(expected);
        let mut found_shown = self.show(found);
        // `e = True` and its short form `e` are the same proposition, but a
        // mismatch compares them: when both sides are `Bool` facts `e = True`
        // and exactly one is written as the bare test `e` while the other is
        // an explicit equation, show both in full (SW-7179).
        let expected_full = self.show_expected_full_bool(expected);
        let found_full = self.show_full_bool(found);
        let kinds = (
            self.bool_true_fact_bare_test(expected),
            self.bool_true_fact_bare_test(found),
        );
        let full_bool = matches!(kinds, (Some(a), Some(b)) if a != b)
            && (expected_full != expected_shown) != (found_full != found_shown);
        if full_bool {
            expected_shown = expected_full;
            found_shown = found_full;
        }
        if let (Ok(Value::Sort(e)), Ok(Value::Sort(f))) = (
            force(&self.g(), expected.clone()),
            force(&self.g(), found.clone()),
        ) {
            let note = if (e == Sort::Prop) != (f == Sort::Prop) {
                "`Prop` and `Type` are separate universes: a proposition isn't a type of data, \
                 and a type of data isn't a proposition"
            } else {
                "`Type n` lives in `Type (n+1)`; allowing `Type: Type` would make the logic inconsistent"
            };
            return self
                .error(
                    "E-UNIVERSE",
                    "universe mismatch",
                    format!("expected something of type `{expected_shown}`, but this has type `{found_shown}`"),
                )
                .with_note(note);
        }
        // Two types that print the same may differ only in something the
        // compiler fills in (an implicit argument, a proof): show those.
        let (expected_shown, found_shown, hidden) = if expected_shown == found_shown {
            let (e, f) = if full_bool {
                (
                    self.show_hidden_full_bool(expected),
                    self.show_hidden_full_bool(found),
                )
            } else {
                (self.show_hidden(expected), self.show_hidden(found))
            };
            if e != f && self.differ_only_in_hidden(expected, found) {
                (e, f, true)
            } else {
                (expected_shown, found_shown, false)
            }
        } else {
            (expected_shown, found_shown, false)
        };
        // A long type is shown as declared, and the two sides one above the
        // other with the parts they agree on left out.
        let long = |shown: &str| shown.chars().count() > LONG_MISMATCH;
        // Read back from its value, calls kept: the term itself may hold
        // what elaborating the statement made (`(x => x < h) (n * s)` for
        // `n * s < h`).
        let written = if !hidden && long(&expected_shown) {
            self.goal_as_written(expected).and_then(|goal| {
                let value = self.eval(&goal).ok()?;
                stitchwort_core::value::quote_as_written_shown(&self.g(), self.level(), &value)
                    .ok()
                    .map(Rc::new)
            })
        } else {
            None
        };
        let expected_shown = match &written {
            Some(goal) if full_bool => self.show_term_full_bool(goal),
            Some(goal) => self.show_term(goal),
            None => expected_shown,
        };
        let rows = (!hidden && (long(&expected_shown) || long(&found_shown)))
            .then(|| self.mismatch_rows(written.as_deref(), expected, found, full_bool))
            .flatten();
        let difference = rows
            .is_some()
            .then(|| self.folded_difference(written.as_deref(), expected, found))
            .flatten()
            // An unknown not worked out is no mistake to name: it would
            // have been solved had the rest agreed.
            .filter(|found| {
                [&found.left, &found.right]
                    .iter()
                    .all(|part| part.chars().count() <= HEADLINE_PART && !part.starts_with('_'))
            });
        let d = match &rows {
            Some(rows) => {
                let headline = match &difference {
                    Some(found) => {
                        format!("`{}` here, but `{}` is expected", found.right, found.left)
                    }
                    None => "type mismatch".into(),
                };
                self.error(
                    "E-TYPE-MISMATCH",
                    headline,
                    "this has the `found` type below",
                )
                .with_note(rows.clone())
            }
            None => self.error(
                "E-TYPE-MISMATCH",
                "type mismatch",
                format!("expected `{expected_shown}`, but this has type `{found_shown}`"),
            ),
        };
        let d = self.unknown_notes(d, &[&expected_shown, &found_shown], &[expected, found]);
        let d = match self.former_note(expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = crate::numbers::explain_header_default(self, d, expected, found);
        // The expected type shown as written: say what it computes to.
        let d = match self.written_form(expected) {
            Some(written) => {
                let unfolded = self.show_unfolded(&written);
                let note = format!("`{expected_shown}` is `{unfolded}`");
                // A call shown in notation (`k < n`) is a relation, not a
                // name to explain (see `alias_notes`).
                let named = match &written {
                    Value::Call(id, ..) => {
                        let g = self.g();
                        g.def(*id)
                            .path()
                            .rsplit('.')
                            .next()
                            .is_some_and(|last| expected_shown.contains(last))
                    }
                    _ => true,
                };
                if named && expected_shown != unfolded && !d.notes.contains(&note) {
                    d.with_note(note)
                } else {
                    d
                }
            }
            None => d,
        };
        let d = if hidden {
            d.with_note(
                "the two types differ only in arguments the compiler fills in, shown here in \
                 `[brackets]` (an implicit or instance argument; proofs are never compared)",
            )
        } else {
            // The printed sides may hide where they differ: the same text,
            // or parts shown as `…`.
            let unclear = expected_shown == found_shown
                || expected_shown.contains('…')
                || found_shown.contains('…');
            // Not when the rows already show both differing parts whole.
            let shown_in_rows = |found: &pretty::Difference| {
                rows.as_deref()
                    .and_then(|rows| rows.strip_prefix(ROWS.0)?.split_once(ROWS.1))
                    .is_some_and(|(e, f)| e.contains(&found.left) && f.contains(&found.right))
            };
            let note = (unclear && difference.is_none())
                .then(|| self.first_difference(expected, found))
                .flatten()
                .filter(|found| !shown_in_rows(found))
                .map(difference_note);
            let d = match note {
                Some(note) => d.with_note(note),
                None => d,
            };
            if expected_shown == found_shown {
                self.with_alike_updates_note(d, &[expected, found])
            } else {
                d
            }
        };
        let d = match crate::data_auto::auto_mismatch_note(self, expected, found) {
            Some(note) => d.with_note(note),
            None => d,
        };
        let d = if bool_function_found_prop(&expected_shown, &found_shown) {
            d.with_note(format!(
                "a comparison such as `<` in a function written without its type is a `Prop`, \
                 since nothing asked for a `Bool`: annotate it, `let f: {expected_shown} := …`, \
                 or write the function where a `Bool` function is expected"
            ))
        } else {
            d
        };
        let d = if !bool_function_found_prop(&expected_shown, &found_shown)
            && bool_found_prop(&expected_shown, &found_shown)
        {
            d.with_note(
                "a comparison such as `<` in a lambda written without its result type is a \
                 `Prop`, since nothing asked for a `Bool`: annotate it, `n => (9 < n: Bool)`",
            )
        } else {
            d
        };
        let d = if ne_read_as_prop_here(self, expected, found, &expected_shown, &found_shown) {
            d.with_note(NE_AS_PROP_NOTE)
        } else {
            d
        };
        let d = match crate::reading::read_note(self, expected, found) {
            Ok(Some(note)) => d.with_note(note),
            _ => d,
        };
        let d = match crate::reading::under_head_note(self, expected, found) {
            Ok(Some(note)) => d.with_note(note),
            _ => d,
        };
        let d = match crate::reading::bool_equation_note(self, term, expected, found) {
            Ok(Some(note)) => d.with_note(note),
            _ => d,
        };
        // What an alias stands for helps against an expected type shown
        // unfolded, not against the statement as written.
        let mut notes = Vec::new();
        if written.is_none() {
            self.alias_notes(expected, found, ALIAS_NOTE_DEPTH, &mut notes);
        }
        let d = notes.into_iter().fold(d, |d, note| d.with_note(note));
        let d = self.with_opaque_notes(d, &[expected, found]);
        let d = self.with_text_fallback_label(d, expected, found);
        // The declaration's own statement is the user's text already.
        // Not where the sides differ only in what is hidden: the written
        // form hides it as well.
        let d = if rows.is_none() && !hidden {
            // In an arm the statement's text is not the arm's goal.
            let own_goal = self.arm_goal_as_written(expected).is_none()
                && self.goal_as_written(expected).is_some();
            let d = if own_goal {
                d
            } else {
                self.with_equation_as_written_note(d, expected, &expected_shown, full_bool)
            };
            self.with_equation_as_written_note(d, found, &found_shown, full_bool)
        } else {
            d
        };
        self.unrefined_hint(d, expected, found)
    }

    /// An equation is shown with both sides computed (`kn 1 = 1` as
    /// `1 = 1`): say what it was, when that differs. Only an equation
    /// itself, whose sides are what a reader would try to match.
    fn with_equation_as_written_note(
        &self,
        d: Diagnostic,
        side: &Value,
        shown: &str,
        full_bool: bool,
    ) -> Diagnostic {
        if !matches!(force(&self.g(), side.clone()), Ok(Value::Eq(..))) {
            return d;
        }
        let written = if full_bool {
            self.show_as_written_full_bool(side)
        } else {
            self.show_as_written(side)
        };
        let note = format!("`{written}` as written");
        // Not when a note already quotes it (the false statement's).
        let quoted = format!("`{written}`");
        if written == shown || written.contains('…') || d.notes.iter().any(|n| n.contains(&quoted))
        {
            return d;
        }
        d.with_note(note)
    }

    /// Where `expected` and `found` first differ as written, calls kept
    /// folded: in the forms shown, or else after unfolding each side to its
    /// outermost layer (`Parse.Reads p s` and `Parse.ReadsIn inv q s` both
    /// to a `∀`). Unlike [`Ctx::first_difference`], this never shows what
    /// a call computes to, which for a parser or a handler is its runtime
    /// form. Error path only.
    fn folded_difference(
        &self,
        written: Option<&Term>,
        expected: &Value,
        found: &Value,
    ) -> Option<pretty::Difference> {
        let g = self.g();
        let level = self.level();
        let quote = |v: &Value| stitchwort_core::value::quote_shown(&g, level, v).ok();
        let names = self.shown_names(false);
        let differ = |x: &Term, y: &Term| {
            pretty::first_difference_in(&g, self.e, &names, x, y)
                .filter(|d| d.left != d.right && d.left != "…" && d.right != "…")
        };
        let shown = || {
            let e = match written {
                Some(t) => t.clone(),
                None => quote(expected)?,
            };
            differ(&e, &quote(found)?)
        };
        let forced = || {
            let e = force(&g, expected.clone()).ok()?;
            let f = force(&g, found.clone()).ok()?;
            differ(&quote(&e)?, &quote(&f)?)
        };
        shown().or_else(forced)
    }

    /// The `expected:` and `found:` rows of a long mismatch, with the parts
    /// the two agree on as `…`; the expected side as `written` when there
    /// is that form. `None` if a side can't be read back.
    fn mismatch_rows(
        &self,
        written: Option<&Term>,
        expected: &Value,
        found: &Value,
        full_bool: bool,
    ) -> Option<String> {
        let g = self.g();
        let quote = |v| stitchwort_core::value::quote_shown(&g, self.level(), v).ok();
        let e = match written {
            Some(t) => t.clone(),
            None => quote(expected)?,
        };
        let (e, f) = pretty::elide_agreeing(&e, &quote(found)?);
        let show = |t: &Term| {
            if full_bool {
                self.show_term_full_bool(t)
            } else {
                self.show_term(t)
            }
        };
        Some(format!("{}{}{}{}", ROWS.0, show(&e), ROWS.1, show(&f)))
    }

    /// Points at the text pattern that made a value of a not yet known type
    /// a `Text` (SW-3295), if the declaration has one: when the error is at
    /// a use of a variable the pattern fixed, whichever side is the `Text`
    /// (SW-3315); otherwise only when `Text` is expected, since a found
    /// `Text` is as likely a string literal unrelated to the pattern, and
    /// the solved unknown can't be told from any other `Text` (SW-3312).
    fn with_text_fallback_label(
        &self,
        d: Diagnostic,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        let Some(&first) = self.e.decl.text_fallbacks.borrow().first() else {
            return d;
        };
        let at_use = self
            .e
            .decl
            .text_fixed_uses
            .borrow()
            .iter()
            .find(|(used, _)| *used == self.span)
            .map(|&(_, pattern)| pattern);
        let g = self.g();
        let is_text = |v: &Value| {
            matches!(force(&g, v.clone()), Ok(Value::Data(t, _))
                if g.env.registry().data(Builtin::Text) == Some(t))
        };
        let at = match at_use {
            Some(pattern) if is_text(expected) != is_text(found) => pattern,
            _ if is_text(expected) && !is_text(found) => first,
            _ => return d,
        };
        d.with_label(at, TEXT_FALLBACK_LABEL)
    }

    /// [`Self::with_text_fallback_label`] for an error made at `at`, a use
    /// of a variable, without a mismatch of two types to look at.
    pub(crate) fn with_text_fixed_use_label(&self, d: Diagnostic, at: Span) -> Diagnostic {
        let uses = self.e.decl.text_fixed_uses.borrow();
        match uses.iter().find(|(used, _)| *used == at) {
            Some(&(_, pattern)) => d.with_label(pattern, TEXT_FALLBACK_LABEL),
            None => d,
        }
    }

    /// Whether `expected` and `found` differ somewhere that no solution of
    /// an unknown could mend. Solves nothing: what the comparison solved is
    /// taken back.
    fn differ_beyond_unknowns(&self, expected: &Value, found: &Value) -> bool {
        let mark = self.e.attempt.mark();
        let clash = crate::unify::unify_what_agrees(&self.u(), self.level(), expected, found);
        self.e.attempt.restore(mark);
        clash.is_ok_and(|c| c.any)
    }

    /// Whether `expected` and `found` are built from different type formers
    /// (`Int` and a function type, say), so that no solution of an unknown
    /// inside either would make them agree. A head that is computed, stuck
    /// or an unknown itself settles nothing.
    fn heads_clash(&self, expected: &Value, found: &Value) -> bool {
        let g = self.g();
        let tag = |v: &Value| -> Option<String> {
            match force(&g, v.clone()).ok()? {
                Value::Sort(_) => Some("sort".into()),
                Value::Pi(..) => Some("pi".into()),
                Value::Data(id, _) => Some(format!("data{id:?}")),
                Value::Eq(..) => Some("eq".into()),
                _ => None,
            }
        };
        matches!((tag(expected), tag(found)), (Some(a), Some(b)) if a != b)
    }

    /// A note for each unknown printed as `_name` in `shown` whose origin is
    /// recorded ([`stitchwort_core::globals::Meta::origin`]): what it stands
    /// for, so that the message doesn't leave `_name` unexplained.
    fn unknown_notes(&self, mut d: Diagnostic, shown: &[&str], values: &[&Value]) -> Diagnostic {
        let mut seen = Vec::new();
        let mut present: Vec<(usize, String)> = Vec::new();
        let mut clashes = None;
        let mut heads = None;
        let mut plain: Vec<(String, String)> = Vec::new();
        let mut noted: Vec<(usize, String, String)> = Vec::new();
        for value in values {
            let Ok(term) = crate::interfaces::scanned(self, value) else {
                continue;
            };
            let Ok(term) = self.e.zonk_keeping(&term, self.level(), &|_| true) else {
                continue;
            };
            for (t, _) in term.subterms() {
                let Term::Meta(m) = t else { continue };
                let Some(name) =
                    stitchwort_core::Shown::unknown(self.e, *m, &self.shown_names(false))
                else {
                    continue;
                };
                if self.metas().meta_param_label(*m).is_none() {
                    continue;
                }
                let instance = self.metas().meta_instance(*m).is_some();
                let printed = shown.iter().any(|s| {
                    s.match_indices(&name).any(|(i, _)| {
                        !s[i + name.len()..]
                            .starts_with(|c: char| c.is_alphanumeric() || c == '_' || c == '\'')
                            && !s[i + name.len()..].starts_with(|c| ('₀'..='₉').contains(&c))
                    })
                });
                if !printed || seen.contains(m) || self.g().meta_solution(*m).is_some() {
                    continue;
                }
                seen.push(*m);
                if !instance {
                    present.push((*m, name.clone()));
                }
                if let Some(origin) = self.metas().meta_origin(*m) {
                    // Where the types are built from different type formers,
                    // no solution of the unknown would mend the mismatch, so
                    // saying it is not worked out only distracts from it.
                    // The name would then stand unexplained, so it is
                    // printed as the bare `_`.
                    if *heads.get_or_insert_with(|| {
                        values.len() == 2 && self.heads_clash(values[0], values[1])
                    }) {
                        present.retain(|(o, _)| o != m);
                        plain.push((name.clone(), "_".to_string()));
                        continue;
                    }
                    // Where they clash elsewhere, giving it isn't the fix,
                    // so the advice is left out.
                    let origin: &str = &origin;
                    let origin = match origin.split_once("; give it with") {
                        Some((what, _))
                            if *clashes.get_or_insert_with(|| {
                                values.len() == 2
                                    && self.differ_beyond_unknowns(values[0], values[1])
                            }) =>
                        {
                            what
                        }
                        _ => origin,
                    };
                    d = d.with_note(format!("`{name}` is {origin}"));
                    noted.push((*m, name.clone(), origin.to_string()));
                }
            }
        }
        // Two unknowns with the same origin (the `a` of two `List`s) have
        // the same note, so a label says where each was made.
        for (m, name, origin) in &noted {
            let twins = noted.iter().filter(|(_, _, o)| o == origin).count();
            let span = self.metas().metas.borrow()[*m].span;
            if twins > 1 && span != self.span {
                d = d.with_label(span, format!("`{name}` is made here"));
            }
        }
        // Subscripts only tell apart the unknowns that are in this message.
        let mut relabels = plain;
        for (i, (m, label)) in present.iter().enumerate() {
            let param = self.metas().metas.borrow()[*m].param.clone();
            let earlier = present[..i]
                .iter()
                .filter(|(o, _)| self.metas().metas.borrow()[*o].param == param)
                .count();
            let compact = unknown_label(param.as_deref().unwrap_or(""), earlier);
            if compact != *label {
                relabels.push((label.clone(), compact));
            }
        }
        if !relabels.is_empty() {
            d.message = relabel_unknowns(&d.message, &relabels);
            for l in &mut d.labels {
                l.message = relabel_unknowns(&l.message, &relabels);
            }
            for n in &mut d.notes {
                *n = relabel_unknowns(n, &relabels);
            }
        }
        d
    }

    /// SW-832: a side that is a definition kept folded in the message (an
    /// alias, `Q` for `Quot Bool AllTrue`) hides the difference when its
    /// unfolding has the same head as the other side, which is not itself a
    /// kept call: the two then differ in arguments that only the unfolded
    /// form shows. So say what the alias is. When the heads differ
    /// (`expected Nat, but this has type MyList`), the alias isn't what the
    /// mismatch is about. When both sides are kept calls of the same
    /// definition, their arguments are in the message. No note then.
    ///
    /// SW-845: the same inside the types, where they differ (`List Q`
    /// against `List Other`: both aliases are named, since neither name says
    /// what's different), and for a proposition named by a definition (`Same
    /// x y` against `y = x`). A call shown in notation isn't named: `b ≤ c`
    /// and `b < c` are relations in their own notation, and their unfoldings
    /// would only add noise.
    fn alias_notes(&self, expected: &Value, found: &Value, depth: usize, notes: &mut Vec<String>) {
        let g = self.g();
        let (Ok(fe), Ok(ff)) = (force(&g, expected.clone()), force(&g, found.clone())) else {
            return;
        };
        if depth == 0 || !same_type_head(&fe, &ff) {
            return;
        }
        let mut name = |alias: &Value, unfolded: &Value| {
            let shown = self.show(alias);
            // A call shown in notation (`n < 3`, whose definition's name
            // isn't in the text) is a relation, not a name to explain.
            if let Value::Call(id, ..) = alias
                && let Some(last) = g.def(*id).path().rsplit('.').next()
                && !shown.contains(last)
            {
                return;
            }
            let full = self.show_unfolded(unfolded);
            let note = format!("`{shown}` is `{full}`");
            if shown != full && !notes.contains(&note) {
                notes.push(note);
            }
        };
        match (expected, found) {
            (Value::Call(a, ..), Value::Call(b, ..)) => {
                if a != b {
                    name(expected, &fe);
                    name(found, &ff);
                }
            }
            (Value::Call(..), _) => name(expected, &fe),
            (_, Value::Call(..)) => name(found, &ff),
            _ => {
                let pairs: Vec<(&Value, &Value)> = match (&fe, &ff) {
                    (Value::Data(_, xs), Value::Data(_, ys)) => xs.iter().zip(ys).collect(),
                    (Value::Pi(_, _, x, _, _), Value::Pi(_, _, y, _, _)) => vec![(&**x, &**y)],
                    _ => Vec::new(),
                };
                for (x, y) in pairs {
                    // An alias only where the two differ: the same type
                    // written two ways says nothing. (Unfolded only for an
                    // alias, since showing a type unfolded can be costly.)
                    let alias = matches!(x, Value::Call(..)) || matches!(y, Value::Call(..));
                    if !alias || self.show_unfolded(x) != self.show_unfolded(y) {
                        self.alias_notes(x, y, depth - 1, notes);
                    }
                }
            }
        }
    }

    /// D230: inside a generalised `match`, a mismatch whose types still
    /// contain the scrutinee comes from a term written out in the branch,
    /// which the `match` didn't refine (only the goal and the variables in
    /// scope are). Only looked for here, when the error is being reported.
    pub(crate) fn unrefined_hint(
        &self,
        d: Diagnostic,
        expected: &Value,
        found: &Value,
    ) -> Diagnostic {
        if self.scrutinees.is_empty() {
            return d;
        }
        let g = self.g();
        let level = self.level();
        let proof = crate::rewrite::is_proof_type(self, found).unwrap_or(false);
        let (Ok(expected), Ok(found)) = (
            quote_unfolded(&g, level, expected),
            quote_unfolded(&g, level, found),
        ) else {
            return d;
        };
        for (base, needle, span, var, equation) in self.scrutinees.iter().rev() {
            let Ok(needle) = needle.shift(&g, level - base, 0) else {
                continue;
            };
            let contains = |t: &Term| crate::matching::occurs(&needle, t);
            // A proof is rewritten along the `match`'s equation, if it has
            // one, where the two differ only in scrutinee against value
            // (`along_match_equation`): so name it.
            let name_it = (proof && equation.is_none()).then_some(
                "name the `match`'s equation, `match h: … with`: a proof whose type has the \
                 scrutinee where this branch has its value, or the other way round, is then \
                 rewritten along it where the rewritten type still checks (otherwise `rewrite \
                 h at …` says why not). Or bind the lemma with `let` before the `match`, so it \
                 is refined like the hypotheses",
            );
            // What's expected is `found` refined by the `match`: a hypothesis
            // or `let`-bound lemma from before it, given the match's own
            // equation or another term about the unrefined scrutinee.
            if contains(&found)
                && let Some(value) = self.refined_value(*var)
                && self.refines_to(&needle, *var, &found, &expected)
            {
                let mut d = d
                    .with_label(
                        *span,
                        format!(
                            "this `match` replaced its scrutinee with `{value}` in this branch"
                        ),
                    )
                    .with_note(format!(
                        "what's expected was refined by the `match`: it has `{value}` where this \
                         has the scrutinee. The goal, the hypotheses and the `let`-bound lemmas \
                         from before the `match` are refined; the `match`'s own equation and \
                         terms written in the branch aren't"
                    ));
                if let Term::Eq(_, l, r) = expected.strip_loc()
                    && crate::matching::same(l, r)
                    && let Ok(side) = self.eval(l)
                {
                    // What's expected may be written as a decided
                    // proposition (`0 < 1`), whose sides aren't what it
                    // says: so say what it computes to.
                    let side = self.show(&side);
                    d = d.with_note(format!(
                        "what's expected computes to `{side} = {side}`, so `byComputing` proves it"
                    ));
                } else if let Some(note) = name_it {
                    d = d.with_note(note);
                }
                return d;
            }
            // The other way round: this was refined (a hypothesis), and
            // what's expected wasn't (a lemma's premise written in the
            // branch).
            if contains(&expected)
                && let Some(value) = self.refined_value(*var)
                && self.refines_to(&needle, *var, &expected, &found)
            {
                let mut d = d
                    .with_label(
                        *span,
                        format!(
                            "this `match` replaced its scrutinee with `{value}` in this branch"
                        ),
                    )
                    .with_note(format!(
                        "this was refined by the `match`: it has `{value}` where what's expected \
                         has the scrutinee. The goal and the hypotheses are refined; what's \
                         expected comes from terms written in the branch (a lemma's premise, or \
                         an explicit argument), which aren't. Write `_` for such an argument, so \
                         it is inferred from this"
                    ));
                if let Some(note) = name_it {
                    d = d.with_note(note);
                }
                return d;
            }
            if contains(&expected) || contains(&found) {
                return d
                    .with_label(*span, "the `match`'s scrutinee, still in this type")
                    .with_generic_note(
                        "a term written out inside a branch (an explicit argument, or a type you \
                     wrote) isn't refined by the `match`: only the goal and the variables in scope \
                     are, so it still has the scrutinee in it. Write `_` for such an argument, so \
                     it is inferred from the hypothesis (docs/syntax.md, \"Proving things about a \
                     definition with an inner `match`\")",
                    );
            }
        }
        d
    }

    /// In a branch of a generalised `match`, what the variable at `var`
    /// (standing for a scrutinee) is, shown: the branch's constructor or
    /// number. `None` where it is still a variable (a catch-all arm).
    pub(crate) fn refined_value(&self, var: usize) -> Option<String> {
        let value = self.env.get(var)?;
        if matches!(value, Value::Neutral(..)) {
            return None;
        }
        Some(self.show(value))
    }

    /// SW-1538: `term`, a proof of `found`, rewritten along a `match`'s
    /// named equation `h: e = s` where one of `found` and `expected` has the
    /// scrutinee `e` and the other the branch's value of `s`. The `match`
    /// refines the goal and the hypotheses but not the type of a term
    /// written in the branch (a lemma's result, or `h` itself), and not a
    /// goal that comes to mention `e` only later (after a `rewrite`), so
    /// either can meet the other form; without this, only `rewrite h at t
    /// in t` (or `rfl` for `h`) fixes the mismatch. Proofs only, so nothing
    /// that runs is transported. `None` when no such equation fits.
    pub(crate) fn along_match_equation(
        &mut self,
        term: &Term,
        found: &Value,
        expected: &Value,
    ) -> Result<Option<Term>> {
        // Only on the way to a mismatch: anything that fails here but for
        // running out of resources leaves that mismatch to be reported.
        if self.scrutinees.is_empty()
            || !crate::rewrite::is_proof_type(self, found).unwrap_or(false)
        {
            return Ok(None);
        }
        self.note_equation_wanted(&[found, expected]);
        if self.scrutinees.iter().all(|s| s.4.is_none()) {
            return Ok(None);
        }
        let attempt = crate::undo::attempt(self, |cx| {
            cx.along_match_equation_now(term, found, expected)
        });
        Ok(attempt?.flatten())
    }

    /// Notes, for each enclosing unnamed `match` whose scrutinee occurs in
    /// one of `sides` (as types hold them), that an arm wanted its equation:
    /// if the arms fail, the `match` checks them again with a hidden one
    /// (`matching::in_arms_or_equation`, match-refinement.md R2).
    pub(crate) fn note_equation_wanted(&self, sides: &[&Value]) {
        self.note_unread_equation_wanted(sides);
        if self.scrutinees.iter().all(|s| s.4.is_some()) {
            return;
        }
        let g = self.g();
        let level = self.level();
        // Within READ_STEPS each: a side too large or too slow to compute
        // only isn't searched.
        let quoted: Vec<Term> = (sides.iter())
            .filter_map(|side| {
                within_read_steps(&g, || quote_unfolded(&g, level, side)).unwrap_or_else(|_| {
                    crate::undo::recovered(self);
                    None
                })
            })
            .collect();
        let mut wanted = self.e.decl.equation_wanted.borrow_mut();
        for (base, needle, span, _, equation) in &self.scrutinees {
            if equation.is_some() || wanted.contains(span) {
                continue;
            }
            let Ok(needle) = needle.shift(&g, level - base, 0) else {
                continue;
            };
            if quoted.iter().any(|t| crate::matching::occurs(&needle, t)) {
                wanted.push(*span);
            }
        }
    }

    /// [`Ctx::note_equation_wanted`] for the unnamed scrutinees the `match`
    /// left uncomputed ([`Ctx::unread_scrutinees`]): compared as written,
    /// each side and the scrutinee read back folded, within [`READ_STEPS`]
    /// each. A read that takes more, or fails, only means the scrutinee
    /// isn't noted.
    fn note_unread_equation_wanted(&self, sides: &[&Value]) {
        if self.unread_scrutinees.iter().all(|s| s.4.is_some()) {
            return;
        }
        let g = self.g();
        let level = self.level();
        let read = |value: &Value| -> Option<Term> {
            match within_read_steps(&g, || quote_folded(&g, level, value)) {
                Ok(read) => read,
                Err(_) => {
                    crate::undo::recovered(self);
                    None
                }
            }
        };
        let mut quoted: Option<Vec<Term>> = None;
        for (base, term, span, _, equation) in &self.unread_scrutinees {
            if equation.is_some() || self.e.decl.equation_wanted.borrow().contains(span) {
                continue;
            }
            let needle = within_read_steps(&g, || -> Result<Term> {
                let value = self.eval(&term.shift(&g, level - base, 0)?)?;
                Ok(quote_folded(&g, level, &value)?)
            });
            let Some(needle) = needle.unwrap_or_else(|_| {
                crate::undo::recovered(self);
                None
            }) else {
                continue;
            };
            let quoted =
                quoted.get_or_insert_with(|| sides.iter().filter_map(|s| read(s)).collect());
            if quoted.iter().any(|t| crate::matching::occurs(&needle, t)) {
                self.e.decl.equation_wanted.borrow_mut().push(*span);
            }
        }
    }

    /// The normal form, here, of a scrutinee of [`Ctx::unread_scrutinees`]
    /// (`term`, elaborated at level `base`), as [`crate::matching`]'s
    /// occurrence test would have computed it, within [`READ_STEPS`].
    /// `None` if it takes more, or fails, or if it isn't stuck (a literal or
    /// a constructor's value): rewriting every copy of that in the goal
    /// could reach into a type, as an index, and make the motive ill-typed.
    fn unread_normal(&self, base: usize, term: &Term) -> Option<Term> {
        let g = self.g();
        let level = self.level();
        let read = within_read_steps(&g, || -> Result<Option<Term>> {
            let value = force(&g, self.eval(&term.shift(&g, level - base, 0)?)?)?;
            if !matches!(value, Value::Neutral(..)) {
                return Ok(None);
            }
            Ok(Some(quote_unfolded(&g, level, &value)?))
        });
        read.map(Option::flatten).unwrap_or_else(|_| {
            crate::undo::recovered(self);
            None
        })
    }

    /// `prove(goal)`, where `goal` is `expected` with an enclosing
    /// `match`'s scrutinee `e` rewritten to the arm's value `p` along the
    /// `match`'s equation, carried back to a proof of `expected`: for a
    /// closer (`byComputing`) whose goal still has `e` once computed, a
    /// copy that a definition uncovered only once the `match` had replaced
    /// another (match-refinement.md R3). Each round rewrites every `e` the
    /// goal shows, and may let it compute to show another; at most
    /// [`REFINE_ROUNDS`] rounds, then `E-MATCH-ROUNDS`. `None` if no
    /// enclosing `match` with an equation has its scrutinee in the goal, or
    /// if `prove` still fails on the rewritten goal; whatever was solved is
    /// then undone. Tried only after `prove` failed on `expected` itself.
    pub(crate) fn refined_again(
        &mut self,
        expected: &Value,
        prove: &dyn Fn(&mut Ctx, &Value) -> Result<Term>,
    ) -> Result<Option<Term>> {
        if self.scrutinees.is_empty() && self.unread_scrutinees.is_empty() {
            return Ok(None);
        }
        self.note_equation_wanted(&[expected]);
        if (self.scrutinees.iter())
            .chain(&self.unread_scrutinees)
            .all(|s| s.4.is_none())
        {
            return Ok(None);
        }
        let attempt = crate::undo::transaction(self, |cx| {
            let mut goal = expected.clone();
            // Each round's rewrite and the goal it rewrote.
            let mut rounds: Vec<(ScrutineeRewrite, Value)> = Vec::new();
            while let Some((rewrite, rewritten)) = cx.rewrite_scrutinee(&goal)? {
                if rounds.len() == REFINE_ROUNDS {
                    return Err(rounds_error(cx, rewrite.span));
                }
                rounds.push((rewrite, goal));
                goal = rewritten;
                let Some(mut term) = crate::undo::attempt(cx, |cx| prove(cx, &goal))? else {
                    continue;
                };
                let mut proved = goal;
                for (rewrite, before) in rounds.into_iter().rev() {
                    let Some(back) = cx.carry_back(&rewrite, &term, &before, &proved)? else {
                        return Ok(None);
                    };
                    term = back;
                    proved = before;
                }
                return Ok(Some(term));
            }
            Ok(None)
        });
        match attempt {
            Err(e) if !crate::undo::fatal(&e) && e.code != "E-MATCH-ROUNDS" => Ok(None),
            other => other,
        }
    }

    /// One round of [`Ctx::refined_again`]: `goal` with the innermost
    /// enclosing scrutinee that has an equation and occurs in it rewritten
    /// to the arm's value, and how.
    fn rewrite_scrutinee(&mut self, goal: &Value) -> Result<Option<(ScrutineeRewrite, Value)>> {
        let g = self.g();
        let level = self.level();
        let goal_term = quote_unfolded(&g, level, goal)?;
        // Those whose normal form the `match` has first, as before; then
        // those it left uncomputed, read back here.
        let candidates: Vec<(usize, Term, Span, usize, bool)> =
            (self.scrutinees.iter().rev())
                .map(|(base, needle, span, _, equation)| {
                    (*base, needle.clone(), *span, *equation, false)
                })
                .chain((self.unread_scrutinees.iter().rev()).map(
                    |(base, term, span, _, equation)| (*base, term.clone(), *span, *equation, true),
                ))
                .filter_map(|(base, t, span, equation, unread)| {
                    Some((base, t, span, equation?, unread))
                })
                .collect();
        for (base, needle, span, equation, unread) in &candidates {
            let (span, equation) = (span, *equation);
            let needle = match unread {
                false => needle.shift(&g, level - base, 0).ok(),
                true => self.unread_normal(*base, needle),
            };
            let Some(needle) = needle else {
                continue;
            };
            if !crate::matching::occurs(&needle, &goal_term) {
                continue;
            }
            let Value::Eq(carrier, lhs_value, rhs_value) = force(&g, self.types[equation].clone())?
            else {
                continue;
            };
            let generalised = abstract_needle(&g, &goal_term, level, &needle, 1, &Term::Var(0))?;
            let rhs = quote_unfolded(&g, level, &rhs_value)?;
            let rewritten = self.eval(&Term::app(
                Term::Lam(
                    "y".into(),
                    Icit::Explicit,
                    Rc::new(generalised.clone()),
                    ProofMark::Unknown,
                ),
                rhs.clone(),
            ))?;
            let rewrite = ScrutineeRewrite {
                carrier: (*carrier).clone(),
                lhs: quote_unfolded(&g, level, &lhs_value)?,
                lhs_value: (*lhs_value).clone(),
                rhs,
                equation,
                generalised,
                goal_term,
                span: *span,
            };
            return Ok(Some((rewrite, rewritten)));
        }
        Ok(None)
    }

    /// `term`, a proof of `proved` (`before` rewritten by `rewrite`),
    /// carried back along the equation to a proof of `before`.
    fn carry_back(
        &mut self,
        rewrite: &ScrutineeRewrite,
        term: &Term,
        before: &Value,
        proved: &Value,
    ) -> Result<Option<Term>> {
        let along = Along {
            term,
            carrier: &rewrite.carrier,
            lhs_value: &rewrite.lhs_value,
            lhs: &rewrite.lhs,
            rhs: &rewrite.rhs,
            equation: rewrite.equation,
        };
        self.transport_along(
            &along,
            false,
            (&rewrite.generalised, &rewrite.goal_term),
            before,
            proved,
        )
    }

    /// [`Ctx::along_match_equation`], its errors not yet turned into `None`.
    ///
    /// Each side that may have the scrutinee is tried as written first
    /// (goal-as-written.md stage 3, SW-1562): the side and the scrutinee
    /// read back folded, an occurrence found by computation, so a lemma
    /// stated with the scrutinee in another form than its normal form
    /// (up to eta, as after a `match` refined the goal as written) still
    /// fits. That result is used only where it agrees with the usual test's
    /// on everything the usual test finds ([`crate::matching::transport_target`]);
    /// otherwise, and if its transport doesn't fit, the usual test follows,
    /// unchanged: the scrutinee's normal form, found syntactically in the
    /// side's normal form.
    fn along_match_equation_now(
        &mut self,
        term: &Term,
        found: &Value,
        expected: &Value,
    ) -> Result<Option<Term>> {
        let g = self.g();
        let level = self.level();
        let found_term = quote_unfolded(&g, level, found)?;
        let expected_term = quote_unfolded(&g, level, expected)?;
        let scrutinees = self.scrutinees.clone();
        for (base, needle, span, _, equation) in scrutinees.iter().rev() {
            let Some(equation) = *equation else { continue };
            let Ok(needle) = needle.shift(&g, level - base, 0) else {
                continue;
            };
            let Value::Eq(carrier, lhs_value, _) = force(&g, self.types[equation].clone())? else {
                continue;
            };
            let Value::Eq(_, lhs, rhs) = force(&g, self.types[equation].clone())? else {
                continue;
            };
            let (lhs, rhs) = (
                quote_unfolded(&g, level, &lhs)?,
                quote_unfolded(&g, level, &rhs)?,
            );
            let along = Along {
                term,
                carrier: &carrier,
                lhs_value: &lhs_value,
                lhs: &lhs,
                rhs: &rhs,
                equation,
            };
            // `forward`: `found` has the scrutinee, `expected` its value.
            // Both may mention it (a goal that computed to it again), so
            // each way is tried where its side does.
            for forward in [true, false] {
                let (source, source_value, value_side) = match forward {
                    true => (&found_term, found, expected),
                    false => (&expected_term, expected, found),
                };
                // The usual test's generalisation of this side: the variable
                // for the scrutinee one past the context.
                let todays = match abstract_needle(&g, source, level, &needle, 1, &Term::Var(0)) {
                    Ok(todays) => todays,
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => continue,
                };
                let todays_found = crate::matching::occurs(&needle, source);
                // As written first. Its errors, but for running out of
                // resources, are a fall-back to the usual test, as is a
                // transport from it that doesn't fit.
                let written = crate::undo::attempt(self, |cx| {
                    crate::matching::transport_target(
                        cx,
                        &lhs_value,
                        &carrier,
                        source_value,
                        &todays,
                        todays_found,
                    )
                })?;
                match written {
                    Some(Ok((generalised, outcome))) => {
                        let built = crate::undo::attempt(self, |cx| {
                            let codomain = cx.quote_folded(source_value)?;
                            cx.transport_along(
                                &along,
                                forward,
                                (&generalised, &codomain),
                                source_value,
                                value_side,
                            )
                        })?
                        .flatten();
                        if built.is_some() {
                            crate::matching::report_transport(outcome, *span);
                            crate::matching::note_kept_as_written(outcome);
                            return Ok(built);
                        }
                        crate::matching::report_transport(
                            crate::matching::AsWritten::Unchecked,
                            *span,
                        );
                    }
                    Some(Err(outcome)) => crate::matching::report_transport(outcome, *span),
                    None => {
                        crate::matching::report_transport(crate::matching::AsWritten::Failed, *span)
                    }
                }
                if !todays_found {
                    continue;
                }
                let built = crate::undo::attempt(self, |cx| {
                    cx.transport_along(&along, forward, (&todays, source), source_value, value_side)
                })?
                .flatten();
                if built.is_some() {
                    return Ok(built);
                }
            }
        }
        Ok(None)
    }

    /// `along.term` rewritten along the equation `along.equation: lhs =
    /// rhs`, from `scrutinee_side` to `value_side` (forward: `along.term`
    /// proves `scrutinee_side`) or back. `generalised` is `scrutinee_side`
    /// with the occurrences to rewrite replaced by a variable one past the
    /// context, and `codomain` is `scrutinee_side` itself, both read back
    /// (folded or not, as the caller found them); `value_side` must be
    /// `generalised` with `rhs` there. `None` if it doesn't fit; whatever was
    /// solved is then undone.
    fn transport_along(
        &mut self,
        along: &Along,
        forward: bool,
        (generalised, codomain): (&Term, &Term),
        scrutinee_side: &Value,
        value_side: &Value,
    ) -> Result<Option<Term>> {
        let g = self.g();
        let level = self.level();
        crate::undo::transaction(self, |cx| {
            let with = |side: &Term| -> Term {
                Term::app(
                    Term::Lam(
                        "y".into(),
                        Icit::Explicit,
                        Rc::new(generalised.clone()),
                        ProofMark::Unknown,
                    ),
                    side.clone(),
                )
            };
            let trail = cx.metas().meta_trail.borrow().len();
            if !cx.unify(&cx.eval(&with(along.lhs))?, scrutinee_side)?
                || !cx.unify(&cx.eval(&with(along.rhs))?, value_side)?
            {
                return Ok(None);
            }
            // Matching the two sides must not solve an unknown: one
            // in `expected` (a lemma's `_` predicate, say) would be
            // solved from the branch's value, not the scrutinee
            // (`_ x = True` against `True = True` gives `x => True`),
            // where the comparison before this one would have waited
            // for something else to fix it (SW-1600).
            if cx.metas().meta_trail.borrow().len() != trail {
                return Ok(None);
            }
            // The kernel's `J motive base h`, with `h: lhs = rhs`, has
            // type `motive rhs h`, and `base` has type `motive lhs refl`.
            // Backward, the motive is `T y → T lhs`, from the identity.
            // `generalised` has `y` one past the context; under `p` too, it
            // is one further out.
            let at_y = generalised.shift(&g, 1, 0)?;
            let (body, base) = match forward {
                true => (at_y, along.term.clone()),
                false => {
                    let at_lhs = codomain.shift(&g, 3, 0)?;
                    let id = Term::Lam(
                        "x".into(),
                        Icit::Explicit,
                        Rc::new(Term::Var(0)),
                        ProofMark::Unknown,
                    );
                    (
                        Term::Pi(
                            "x".into(),
                            Icit::Explicit,
                            Rc::new(at_y),
                            Rc::new(at_lhs),
                            ProofMark::Unknown,
                        ),
                        id,
                    )
                }
            };
            // `body` was quoted before the matching above, which may
            // have solved unknowns in it; one still unsolved can't be
            // checked, so the mismatch stands rather than the motive
            // going in unchecked.
            let Ok(body) = cx.e.zonk(&body, level + 2) else {
                return Ok(None);
            };
            // Replacing every occurrence can leave a type that no
            // longer checks (a proof about the scrutinee inside it):
            // then this isn't a rewrite, and the mismatch stands.
            let mut kcx = crate::rewrite::kernel_context(cx)?;
            kcx.bind(
                "y".into(),
                along.carrier.clone(),
                cx.mark_of_type(along.carrier),
            );
            let y = kcx.last_var();
            kcx.bind(
                "p".into(),
                Value::Eq(
                    Rc::new(along.carrier.clone()).into(),
                    Rc::new(along.lhs_value.clone()).into(),
                    Rc::new(y).into(),
                ),
                ProofMark::Proof,
            );
            // Glued: only whether it checks is kept.
            crate::kernel::check_type(&mut kcx, &body)?;
            let motive = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "p".into(),
                    Icit::Explicit,
                    Rc::new(body),
                    ProofMark::Unknown,
                )),
                ProofMark::Unknown,
            );
            let proof = Term::Var(level - 1 - along.equation);
            let j = Term::transport(motive, base, proof, ProofMark::Unknown);
            Ok(Some(match forward {
                true => j,
                false => Term::app(j, along.term.clone()),
            }))
        })
    }

    /// Whether `term`, with `needle` replaced by the variable at `var`,
    /// computes to `refined` (quoted, as `needle` is, at the current level).
    pub(crate) fn refines_to(
        &self,
        needle: &Term,
        var: usize,
        term: &Term,
        refined: &Term,
    ) -> bool {
        let g = self.g();
        let level = self.level();
        let hook = |t: &Term, under: usize| {
            crate::matching::same_shifted(needle, t, under, 0)
                .then(|| Term::Var(level + under - 1 - var))
        };
        let Ok(replaced) =
            crate::lift::replace_with(&g, term, level, &|l| Ok(Term::Var(level - 1 - l)), &hook)
        else {
            return false;
        };
        let Ok(value) = self.eval(&replaced) else {
            return false;
        };
        quote_unfolded(&g, level, &value).is_ok_and(|t| crate::matching::same(&t, refined))
    }
}

/// [`Ctx::refined_again`] gave up after [`REFINE_ROUNDS`] rounds.
fn rounds_error(cx: &Ctx, span: Span) -> Diagnostic {
    cx.error(
        "E-MATCH-ROUNDS",
        "this goal keeps uncovering the `match`'s scrutinee",
        format!(
            "after {REFINE_ROUNDS} rewrites along the `match`'s equation, the goal still \
             computes to one with the scrutinee in it"
        ),
    )
    .with_label(span, "the `match` whose scrutinee this is")
    .with_note(
        "each rewrite of the scrutinee to this arm's value let the goal compute further and \
         uncover another copy. Prove a lemma about the definition that keeps uncovering it, or \
         `rewrite` along the equation by hand where it is needed",
    )
}

/// How many times [`Ctx::refined_again`] rewrites a goal along a `match`'s
/// equation before giving up: two rounds were enough in every case
/// match-refinement.md §4 (R3) looked at.
const REFINE_ROUNDS: usize = 8;

/// A goal with a scrutinee in it, generalised over it, and the equation to
/// rewrite it along ([`Ctx::rewrite_scrutinee`]).
struct ScrutineeRewrite {
    carrier: Value,
    lhs_value: Value,
    lhs: Term,
    rhs: Term,
    equation: usize,
    /// The goal with the scrutinee replaced by a variable one past the
    /// context.
    generalised: Term,
    /// The goal, read back.
    goal_term: Term,
    /// Where the scrutinee is written.
    span: Span,
}

/// What [`Ctx::transport_along`] rewrites, and along which equation.
struct Along<'a> {
    /// The proof whose type mismatches.
    term: &'a Term,
    /// The equation `lhs = rhs`, `lhs` the scrutinee and `rhs` the
    /// variable standing for it: its type, and its sides (`lhs` also as a
    /// value), and its level.
    carrier: &'a Value,
    lhs_value: &'a Value,
    lhs: &'a Term,
    rhs: &'a Term,
    equation: usize,
}

/// `term` (in a context of `level` variables) with each occurrence of
/// `needle` replaced by `with`, in a context of `extra` more variables.
pub(crate) fn abstract_needle(
    g: &Ev,
    term: &Term,
    level: usize,
    needle: &Term,
    extra: usize,
    with: &Term,
) -> Result<Term> {
    let hook = |t: &Term, under: usize| {
        crate::matching::same_shifted(needle, t, under, 0)
            .then(|| with.shift(g, under, 0).ok())
            .flatten()
    };
    crate::lift::replace_with(
        g,
        term,
        level,
        &|l| Ok(Term::Var(level + extra - 1 - l)),
        &hook,
    )
}

/// How deep inside the two types [`Ctx::alias_notes`] looks for an alias
/// that hides their difference.
const ALIAS_NOTE_DEPTH: usize = 4;

/// Whether the two shown types are the same function type but for its
/// result: `Bool` expected, `Prop` found (a lambda `x => x < n` with no
/// type is inferred as returning the proposition).
fn bool_function_found_prop(expected: &str, found: &str) -> bool {
    matches!(
        (expected.rsplit_once(" → "), found.rsplit_once(" → ")),
        (Some((e, "Bool")), Some((f, "Prop"))) if e == f
    )
}

/// Whether the shown types are the same but for `Prop` where `Bool` is
/// expected, as in `List Bool` expected, `List Prop` found: the result of
/// `map (n => 9 < n)`.
fn bool_found_prop(expected: &str, found: &str) -> bool {
    expected.contains("Bool") && found.contains("Prop") && expected.replace("Bool", "Prop") == found
}

/// Whether `term`, a statement as written, is a comparison `a < b` or
/// `a <= b`: the `Bool` comparison being `True`, or the comparison itself
/// (SW-3100).
fn written_comparison(g: &Ev, term: &Term) -> bool {
    let reg = &g.env.registry();
    let is_comparison = |t: &Term| {
        let (head, _) = t.strip_loc().spine();
        let Term::Def(id) = head else {
            return false;
        };
        matches!(
            reg.def_builtin(*id),
            Some(
                Builtin::Leq
                    | Builtin::LessEq
                    | Builtin::LessThan
                    | Builtin::IntLeq
                    | Builtin::IntLess
                    | Builtin::IntLessEq
                    | Builtin::IntLessThan
                    | Builtin::FloatLeq
                    | Builtin::FloatLess
                    | Builtin::FloatLessEq
                    | Builtin::FloatLessThan
            )
        )
    };
    match term.strip_loc() {
        Term::Eq(_, a, b) => {
            matches!(b.strip_loc(), Term::Ctor(d, c, fields)
                if fields.is_empty() && reg.ctor(Builtin::True) == Some((*d, *c)))
                && is_comparison(a)
        }
        other => is_comparison(other),
    }
}

pub(crate) const NE_AS_PROP_NOTE: &str =
    "`!=` here is the proposition `≠`; for the `Bool` test write `((a != b): Bool)`";

/// Whether `value` is a `Bool` test, `e = True` or `e = False`: the form the
/// `!=` note asks the user to write (SW-3125).
fn is_bool_test(cx: &Ctx, value: &Value) -> bool {
    let g = cx.g();
    let Ok(Value::Eq(ty, _, _)) = force(&g, value.clone()) else {
        return false;
    };
    matches!(force(&g, (*ty).clone()), Ok(Value::Data(d, _))
        if g.env.registry().is_data(Builtin::Bool, d))
}

/// Whether the declaration's body goal, as written, is the expected type and
/// has an ASCII `!=` in it: the `!=` note quotes the source, so it is given
/// only where the source wrote `!=` rather than `≠` (SW-3125).
pub(crate) fn goal_wrote_ne(cx: &Ctx, expected: &Value) -> bool {
    let Some((level, goal)) = &cx.goal else {
        return false;
    };
    if *level != cx.level() {
        return false;
    }
    let Ok(value) = cx.eval(goal) else {
        return false;
    };
    if !stitchwort_core::value::conv(&cx.g(), *level, &value, expected).unwrap_or(false) {
        return false;
    }
    goal.subterms()
        .any(|(t, _)| matches!(t, Term::Loc(span, _) if cx.e.decl.wrote_ascii_ne_at(span)))
}

/// Whether the `!=` note applies to this mismatch: the expected type is a
/// proposition `≠`, the found term is the `Bool` test itself (not a written
/// `.read` of one, whose reading is a different proposition), and the body
/// goal as written says `!=` (SW-3125).
fn ne_read_as_prop_here(
    cx: &Ctx,
    expected: &Value,
    found: &Value,
    expected_shown: &str,
    found_shown: &str,
) -> bool {
    expected_shown.contains(" ≠ ")
        && found_is_decided_test(found_shown)
        && is_bool_test(cx, found)
        && !crate::build::is_read(cx)
        && goal_wrote_ne(cx, expected)
}

/// Whether the expected type mentions a proposition `≠` and what was found
/// is a `Bool` test (`Decidable.holds …`, or `….holds`): a `Bool` `!=` that was read as `≠`
/// because it sits beside `=` in a statement. Callers also ask
/// [`goal_wrote_ne`], since the note quotes the source (SW-3125).
pub(crate) fn ne_read_as_prop(expected: &str, found: &str) -> bool {
    expected.contains(" ≠ ") && found_is_decided_test(found)
}

/// Whether the shown type of a `Bool` test is a decided `!=` (as a message
/// writes it, `a != b`) or a `.holds` it couldn't write that way.
fn found_is_decided_test(found: &str) -> bool {
    found.contains("Decidable.holds") || found.contains(".holds") || found.contains(" != ")
}

/// Whether two forced types are built by the same outermost former (the
/// same data type, both functions, both equations, the same stuck head, …),
/// so that they differ only in what's inside.
fn same_type_head(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Sort(_), Value::Sort(_)) => true,
        (Value::Pi(..), Value::Pi(..)) => true,
        (Value::Eq(..), Value::Eq(..)) => true,
        (Value::Data(x, _), Value::Data(y, _)) => x == y,
        (Value::Neutral(x, _), Value::Neutral(y, _)) => x == y,
        _ => false,
    }
}

fn with_span<T>(cx: &mut Ctx, span: Span, f: impl FnOnce(&mut Ctx) -> Result<T>) -> Result<T> {
    let saved = std::mem::replace(&mut cx.span, span);
    stitchwort_core::budget::push_span(span);
    let result = f(cx);
    stitchwort_core::budget::pop_span();
    cx.span = saved;
    result
}

/// An argument in an application.
#[derive(Clone, Copy)]
pub(crate) enum Arg<'a> {
    Explicit(&'a Expr),
    /// `[x := e]`: an implicit or `auto` argument by name.
    Named(&'a AstName, &'a Expr),
    /// `(x := e)`: an explicit argument by name. `named::plan` puts it in
    /// its parameter's place, as an `Explicit`, before it's applied.
    NamedExplicit(&'a AstName, &'a Expr),
    /// The value piped in by `|>`, already elaborated (`pipe.rs`).
    Piped(&'a Piped),
    /// A parameter's default, for a call that leaves it out
    /// (`defaults::apply`): its helper applied to the arguments before it,
    /// put in its place before any later argument is elaborated.
    Default(crate::defaults::DefaultRef),
}

/// An argument as written.
pub(crate) fn arg_of(arg: &Expr) -> Arg<'_> {
    match arg {
        Expr::NamedArg(name, value, _, Bracket::Square) => Arg::Named(name, value),
        Expr::NamedArg(name, value, _, Bracket::Round) => Arg::NamedExplicit(name, value),
        other => Arg::Explicit(other),
    }
}

/// How many arguments a call writes, when every one is positional: what the
/// unknown-name hint compares a library name's arity against (SW-3978).
/// `None` for a call with no arguments written, and for one with a named
/// argument, where the count says nothing about the parameters it fills.
pub(crate) fn call_argument_count(args: &[Arg<'_>]) -> Option<usize> {
    (!args.is_empty() && args.iter().all(|a| matches!(a, Arg::Explicit(_)))).then_some(args.len())
}

/// Where an argument is written, for a label that points at it.
fn argument_span(arg: &Arg) -> Option<Span> {
    match arg {
        Arg::Explicit(e) | Arg::Named(_, e) | Arg::NamedExplicit(_, e) => Some(e.span()),
        Arg::Piped(piped) => Some(piped.span),
        Arg::Default(_) => None,
    }
}

/// The arguments of the application `expr` as written, and its head.
pub(crate) fn spine(expr: &Expr) -> (&Expr, Vec<Arg<'_>>) {
    let mut args = Vec::new();
    let mut head = expr;
    loop {
        match head {
            Expr::App(f, a) => {
                args.push(arg_of(a));
                head = f;
            }
            Expr::Bracketed(call, _) => head = call,
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

/// `(f a) b`, where `f` has parameter defaults: the bracketed call, to be
/// finished (its defaults filled) before it's applied to the arguments
/// after it (docs/proposals/signature-defaults.md §6.3).
fn finished_call<'a>(cx: &Ctx, expr: &'a Expr) -> Option<(&'a Expr, Vec<Arg<'a>>)> {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(arg_of(a));
        head = f;
    }
    let Expr::Bracketed(call, _) = head else {
        return None;
    };
    let Expr::Var(name) = spine(call).0 else {
        return None;
    };
    crate::defaults::of_name(cx, &name.text)?;
    args.reverse();
    Some((call, args))
}

/// The left side of `x |> f`, elaborated, as `f`'s first argument.
#[derive(Clone)]
pub(crate) struct Piped {
    pub term: Term,
    pub ty: Value,
    /// The right side's span: errors about the value not fitting point at
    /// the function it's piped into.
    pub span: Span,
    /// Where the argument came from, which decides how a mismatch is told.
    pub origin: PipeOrigin,
}

/// Where a [`Piped`] argument came from.
#[derive(Clone, Copy)]
pub(crate) enum PipeOrigin {
    /// The left side of `x |> f`.
    Pipe,
    /// A dot call's receiver (`x.f`).
    Dot,
    /// Made by the compiler, never written as a pipe: a mismatch must not
    /// mention `|>`, so the site supplies its own message from the
    /// function's parameter type and the argument's type.
    Made(fn(&Ctx, &Piped, &Value) -> Diagnostic),
}

/// The message for a [`PipeOrigin::Made`] argument whose site has nothing
/// more to say than which compiler step passed it.
pub(crate) fn made_mismatch(cx: &Ctx, piped: &Piped, dom: &Value, step: &str) -> Diagnostic {
    Diagnostic::error("E-TYPE-MISMATCH", format!("type mismatch in {step}")).with_label(
        piped.span,
        format!(
            "the function takes `{}` here, but the argument has type `{}`",
            cx.show(dom),
            cx.show(&piped.ty)
        ),
    )
}

pub fn infer(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    cx.g().machine.budget.nesting(PASS)?;
    let _memo = crate::performs_memo::scope(cx.e, expr);
    let span = expr.span();
    with_span(cx, span, |cx| {
        let (term, ty) = infer_inner(cx, expr)?;
        cx.e.note_expr(cx, span, &ty, false);
        note_map_call(cx, expr, &ty);
        Ok((Term::Loc(span, Rc::new(term)), ty))
    })
}

/// [`infer`] for an expression whose own value is a computation that goes
/// to a place of computation type (a call's argument, a dot call's
/// receiver, a value piped in): its value is the computation, which isn't
/// run, though anything in it that performs is (stage 0 of
/// docs/proposals/effect-polymorphism.md).
pub(crate) fn infer_unrun(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    cx.g().machine.budget.nesting(PASS)?;
    let _memo = crate::performs_memo::scope(cx.e, expr);
    let span = expr.span();
    with_span(cx, span, |cx| {
        let (term, ty) = infer_value(cx, expr)?;
        cx.e.note_expr(cx, span, &ty, false);
        note_map_call(cx, expr, &ty);
        Ok((Term::Loc(span, Rc::new(term)), ty))
    })
}

fn infer_inner(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    // The pieces are elaborated under the whole literal's span, so errors
    // point at all of it; the pieces' own span is still noted.
    if let Expr::Interpolated(text, _) = expr {
        let (term, ty) = infer_inner(cx, text)?;
        cx.e.note_expr(cx, text.span(), &ty, false);
        return Ok((term, ty));
    }
    if let Expr::App(..) = expr
        && let Some(rewritten) = records::brace_arguments(cx, expr)?
    {
        return infer_inner(cx, &rewritten);
    }
    if let Expr::App(..) = expr
        && let Some((d, c, fields)) = records::named_ctor_call(cx, expr)?
    {
        return crate::defaults::ctor_with_defaults(cx, d, c, &fields, None);
    }
    // Code that performs operations, in a pure context: it may only perform
    // what it handles itself.
    if effects::may_perform(cx, expr)? {
        return match pure_first(cx, expr, None, |cx| infer_value(cx, expr))? {
            PureFirst::Done(found) => Ok(found),
            PureFirst::Run(plain_error) => {
                let _noted = plain_error.as_ref().map(crate::progress::retrying);
                run_after_plain(cx, expr, None, plain_error.as_ref())
                    .map_err(|e| PureFirst::error(plain_error, e))
            }
        };
    }
    // `may_perform` reads a dot call's function off its receiver's type
    // without elaborating it, which it can't for every receiver (`(if c then
    // xs else ys).map f`, a `match`). Such a call still comes out in a row
    // nothing has settled, and in a pure context that's the empty one, as
    // `pure_first` settles it for `ks.map f`. Left unknown, a `let` bound to
    // it would be a computation, and each use `runPure` of it, which a proof
    // can't see through (SW-5169).
    let (term, ty) = infer_value(cx, expr)?;
    match effects::unknown_bare_value(cx, &ty)? {
        Some(value) => {
            effects::settle_empty(cx, &ty)?;
            Ok((term, value))
        }
        None => Ok((term, ty)),
    }
}

/// In a pure context, an expression that performs only through calls whose
/// result is in a bare row (`List.map f xs`, whose result is `{e} (List b)`)
/// is first elaborated as plain calls, by `plain`: the row is settled by
/// unification, the empty row when the callbacks are pure (D1123), and the
/// call is the plain function's (docs/proposals/effect-polymorphism.md,
/// stage 3). If that fails, or leaves a computation (a callback with
/// abilities made the row one, D1124), it's undone and `None` is returned:
/// the caller runs the expression in the empty row as before, which says
/// which ability isn't allowed. If that fails too, the plain way's error is
/// the one reported: it's the error the plain function would give. A plain
/// way that fails because a part of the expression performs an ability
/// (`E-ABILITY`) is that error at once, without running.
pub(crate) fn pure_first(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    plain: impl FnOnce(&mut Ctx) -> Result<(Term, Value)>,
) -> Result<PureFirst> {
    if !effects::performs_only_in_bare_rows(cx, expr, expected)? {
        return Ok(PureFirst::Run(None));
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let first_new = cx.e.attempt.row_constraints.borrow().len();
    // The row comparisons the expression put aside are retried before the
    // row is looked at: a callback whose type was blocked (`Answer ?flag`)
    // may have become a computation with abilities once later arguments were
    // checked, which makes the row effectful (D1124) rather than empty
    // (SW-437).
    let found = plain(cx).and_then(|found| {
        while cx.e.retry_rows_from(first_new)? {}
        Ok(found)
    });
    match found {
        Ok((term, ty)) => {
            let effectful = match effects::comp_parts(cx, &ty)? {
                Some(_) => effects::unknown_bare_value(cx, &ty)?.is_none(),
                None => false,
            };
            if !effectful {
                // A row nothing has settled yet is the empty one: the value
                // is used where it stands, and a proof about it (`byComputing` in a
                // `calc` step) needs the plain function now. The type is then
                // the value type: `CompIn Empty T` stays stuck as a value until
                // it's evaluated again.
                let ty = match effects::unknown_bare_value(cx, &ty)? {
                    Some(value) => {
                        effects::settle_empty(cx, &ty)?;
                        value
                    }
                    None => ty,
                };
                return Ok(PureFirst::Done((term, ty)));
            }
            snapshot.restore(cx);
            Ok(PureFirst::Run(None))
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // A part of it that runs performs an ability a pure context can't
        // (found running a nested call, or a callback that turned out to
        // perform, SW-437): running the whole in the empty row runs that
        // part too, so it can only fail the same way. It isn't tried: doing
        // so at every level of nested calls re-elaborated everything below
        // each one (SW-439), and the error names the call that performs.
        Err(e) if e.kind == Kind::Ability => {
            snapshot.restore(cx);
            Err(e)
        }
        Err(e) => {
            snapshot.restore(cx);
            Ok(PureFirst::Run(Some(e)))
        }
    }
}

/// [`effects::run_pure`] after [`pure_first`]'s plain way failed with
/// `plain_error`, counted as a retry (`STITCHWORT_RETRY_METRICS`); with no
/// error (the plain way left a computation) it is the run as before.
fn run_after_plain(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    plain_error: Option<&Diagnostic>,
) -> Result<(Term, Value)> {
    let fired = plain_error.map(|first| {
        crate::retries::fire(crate::retries::Site::PureFirst, Some(expr.span()), first)
    });
    let result = effects::run_pure(cx, expr, expected);
    if let Some(fired) = fired {
        fired.outcome(&result);
    }
    result
}

/// What [`pure_first`] found.
pub(crate) enum PureFirst {
    /// Elaborated as plain calls, with its type.
    Done((Term, Value)),
    /// To be run in the empty row; the plain way's error, if it failed.
    Run(Option<Diagnostic>),
}

impl PureFirst {
    /// The error to report when running the expression failed too: the
    /// plain way's, unless running it found an ability a pure context
    /// can't perform, which is what the plain way's mismatch came from.
    fn error(plain_error: Option<Diagnostic>, run_error: Diagnostic) -> Diagnostic {
        match plain_error {
            Some(plain) if run_error.kind != Kind::Ability => plain,
            _ => run_error,
        }
    }
}

/// [`infer_inner`] once it's known that `expr` isn't run as a whole.
///
/// A nested application or lambda recurses through here at every level,
/// so the arms with bodies of their own are out of line: this frame was
/// 2.6 KiB, sized for every arm, on each level of 2021 day 6's proofs
/// (SW-3180).
pub(crate) fn infer_value(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    if let Some(logic) = crate::logic::classify(cx, expr) {
        return crate::logic::infer(cx, logic);
    }
    match expr {
        Expr::Unit(_) => infer_unit(cx),
        Expr::Tuple(a, b, _) => infer_tuple(cx, a, b),
        Expr::Match { .. } => crate::matching::infer_match(cx, expr),
        Expr::Reify { .. } => crate::reify::infer_reify(cx, expr),
        Expr::Induct { .. } => crate::induct_match::infer_induct(cx, expr),
        Expr::Calc { .. } => crate::calc::infer_calc(cx, expr),
        Expr::Rewrite { .. } => crate::rewrite::infer_rewrite(cx, expr),
        Expr::Omega { .. } => Err(crate::omega::no_goal(cx, expr)),
        Expr::Cases { .. } => Err(crate::cases::no_goal(cx, expr)),
        Expr::Walk(..) => Err(crate::walk::no_goal(cx, expr)),
        Expr::Facts(..) => Err(crate::facts::no_goal(cx, expr)),
        Expr::Ring { .. } => Err(crate::ring::no_goal(cx, expr)),
        Expr::LocalDefs { defs, body, .. } => crate::local::around(cx, defs, |cx| infer(cx, body)),
        Expr::Effect(row, ty) => infer_effect(cx, row, ty),
        Expr::Let {
            name,
            ty,
            value,
            body,
            ..
        } => effects::pure_let(cx, name, ty.as_deref(), value, body, None),
        Expr::Seq(..) | Expr::Handle { .. } => {
            unreachable!("these may perform operations, so they're handled above")
        }
        Expr::Var(_) | Expr::App(..) => infer_call(cx, expr),
        Expr::Bracketed(call, _) => infer(cx, call),
        Expr::Interpolated(text, _) => {
            let (term, ty) = infer_value(cx, text)?;
            cx.e.note_expr(cx, text.span(), &ty, false);
            Ok((term, ty))
        }
        Expr::Pipe(value, f) => {
            let (term, ty) = crate::pipe::infer_pipe(cx, value, f)?;
            if let (Term::Def(id), _) = term.spine() {
                cx.e.note_operator(expr.span(), *id);
            }
            Ok((term, ty))
        }
        Expr::NamedArg(..) | Expr::Spread(..) => Err(out_of_place(cx, expr)),
        // `-k` with nothing expected is an `Int`.
        Expr::Neg(..) => crate::numbers::group(cx, expr, None),
        Expr::Num(n, _) => infer_number(cx, n),
        Expr::Float(text, _) => crate::numbers::infer_decimal(cx, text),
        Expr::Char(c, _) => infer_char(cx, *c),
        Expr::Str(s, _) => infer_text(cx, s),
        Expr::Include(path, span) => infer_include(cx, path, *span),
        Expr::Binary(BinOp::Append, a, b, _) => append(cx, expr.span(), a, b),
        Expr::Binary(op @ (BinOp::Range | BinOp::RangeThrough), a, b, _) => range(cx, *op, a, b),
        Expr::Type(i, span) => infer_universe(*i, *span),
        Expr::Prop(_) => Ok((Term::Sort(Sort::Prop), Value::Sort(Sort::Type(0)))),
        Expr::Hole(_) | Expr::Goal(_) | Expr::Missing(_) => infer_hole(cx, expr),
        Expr::Lam(..) if expr.section_name().is_some() => infer_section(cx, expr),
        // `x => y => b` is inferred as `x y => b` is (SW-910): one function
        // type for all its parameters, so the inner lambda is checked
        // against a function type, not an unknown.
        Expr::Lam(..) => cx.in_lambda(|cx| infer_curried_lambda(cx, expr)),
        Expr::TypedLam(name, mode, ann, body, _) => {
            cx.in_lambda(|cx| infer_typed_lambda(cx, name, *mode, ann, body))
        }
        Expr::Pi { .. } => infer_pi(cx, expr),
        Expr::Arrow(a, b) => infer_arrow(cx, a, b),
        // `x in c`: a proposition, by the type of `c`.
        Expr::Binary(BinOp::In, a, b, op) => crate::membership::infer_member(cx, *op, a, b),
        Expr::Binary(BinOp::Subset, a, b, op) => crate::subset::infer_subset(cx, *op, a, b),
        Expr::Binary(op @ (BinOp::Union | BinOp::Intersect), a, b, _) => {
            crate::set_operators::elaborate(cx, *op, a, b, expr.span(), None)
        }
        // Arithmetic and comparisons: typed a group at a time.
        Expr::Binary(..) => crate::numbers::group(cx, expr, None),
        Expr::If { .. } => infer_if(cx, expr),
        // An `if` line's block has no type yet: its reading is chosen
        // against an unknown, and its nested form inferred.
        Expr::IfLine { .. } => {
            let ty = cx.fresh_meta();
            let ty = cx.eval(&ty)?;
            let row = effects::Row::empty();
            crate::if_line::elaborate(cx, expr, &row, &ty, infer)
        }
        Expr::Ann(e, ty, _) => infer_annotated(cx, e, ty),
        Expr::Record {
            base: None, fields, ..
        } => records::infer_literal(cx, fields),
        Expr::Record {
            base: Some(base),
            fields,
            ..
        } => records::infer_update(cx, base, fields),
        Expr::CtorFields {
            ctor,
            base: None,
            fields,
            span,
            ..
        } => infer_ctor_fields(cx, ctor, fields, *span),
        Expr::CtorFields { .. } => infer_inner(cx, &records::ctor_update(expr)),
        Expr::Field(e, field, id) => crate::dot::infer_call(cx, e, field, id, &[]),
        Expr::List(items, _) => infer_list(cx, expr, items),
    }
}

/// [`infer_value`] of a name or an application.
fn infer_call(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    if let Some((call, args)) = finished_call(cx, expr) {
        let head = infer(cx, call)?;
        return apply_args(cx, head, &args);
    }
    let (head, args) = spine(expr);
    infer_app(cx, head, &args)
}

/// [`infer_value`] of an effect type.
#[inline(never)]
fn infer_effect(
    cx: &mut Ctx,
    row: &stitchwort_syntax::ast::Row,
    ty: &Expr,
) -> Result<(Term, Value)> {
    let (term, sort) = effects::effect_type(cx, row, ty)?;
    Ok((term, Value::Sort(sort)))
}

/// [`infer_value`] of an included file: its text.
#[inline(never)]
fn infer_include(cx: &mut Ctx, path: &str, span: Span) -> Result<(Term, Value)> {
    let text = cx.e.read_include(path, span)?;
    infer(cx, &Expr::Str(text, span))
}

/// [`infer_value`] of `()`: the unit value.
#[inline(never)]
fn infer_unit(cx: &mut Ctx) -> Result<(Term, Value)> {
    let unit = builtin_data(cx, Builtin::UnitType)?;
    Ok((
        Term::Ctor(unit, 0, Vec::new()),
        Value::Data(unit, Vec::new().into()),
    ))
}

/// The error for a named argument or a `..` spread where
/// [`infer_value`] finds one: outside an application or a list.
#[cold]
#[inline(never)]
fn out_of_place(cx: &Ctx, expr: &Expr) -> Diagnostic {
    match expr {
        Expr::NamedArg(_, _, _, Bracket::Square) => cx.error(
            "E-PARSE",
            "a named implicit argument must follow a function",
            "write `f [x := …]`",
        ),
        Expr::NamedArg(_, _, _, Bracket::Round) => cx.error(
            "E-PARSE",
            "a named argument must follow a function",
            "write `f (x := …)`",
        ),
        Expr::Spread(..) => cx.error(
            "E-PARSE",
            "a `..` spread outside a list",
            "`..xs` joins a list into a list literal: write `[x, ..xs]`",
        ),
        _ => unreachable!("only named arguments and spreads are out of place"),
    }
}

/// [`infer_value`] of a number. With nothing expected it waits for its
/// type as a checked one does (K4, D2126): its type is a new unknown,
/// which a later use may say, and which is `Nat` by default. The unknown
/// mentions no variable: a numeral's type is `Nat`, `Int`, `Float`,
/// `SafeNat`, `SafeInt` or `Fin n`, and only `Fin n` could, which an
/// inferred literal never was (it was `Nat` at once). Applied to the
/// variables in scope, a `match` on one of them would substitute into it,
/// and `?0 (Node x kids) = Nat` can't be solved.
#[inline(never)]
fn infer_number(cx: &mut Ctx, n: &num_bigint::BigUint) -> Result<(Term, Value)> {
    let ty = Value::Neutral(Head::Meta(cx.metas().new_meta(cx.span)), Default::default());
    let term = crate::numbers::check_literal(cx, n, false, &ty)?;
    Ok((term, ty))
}

/// [`infer_value`] of a character.
#[inline(never)]
fn infer_char(cx: &mut Ctx, c: char) -> Result<(Term, Value)> {
    let char_data = builtin_data(cx, Builtin::Char)?;
    Ok((char_term(cx, c)?, Value::Data(char_data, Vec::new().into())))
}

/// [`infer_value`] of a text: `"ab"` is `MkText ['a', 'b']`, its
/// characters one compact list when the prelude's `List` and `Char` are
/// registered for it (`stitchwort_core::chars`), and otherwise cons cells.
#[inline(never)]
fn infer_text(cx: &mut Ctx, s: &str) -> Result<(Term, Value)> {
    let (text, mk_text) = builtin_ctor(cx, Builtin::MkText)?;
    let (list, nil) = builtin_ctor(cx, Builtin::Nil)?;
    let (_, cons) = builtin_ctor(cx, Builtin::Cons)?;
    let chars = match cx.g().env.builtins().compact_literals() {
        Some(text_rep) => {
            let buffer: std::rc::Rc<[char]> = s.chars().collect();
            compact::term(text_rep, &Chars::whole(buffer))
        }
        None => {
            let mut chars = Term::Ctor(list, nil, Vec::new());
            for c in s.chars().rev() {
                chars = Term::ctor(list, cons, vec![char_term(cx, c)?, chars]);
            }
            chars
        }
    };
    Ok((
        Term::ctor(text, mk_text, vec![chars]),
        Value::Data(text, Vec::new().into()),
    ))
}

/// [`infer_value`] of `Type i`. `Type MAX_LEVEL` is the top universe:
/// nothing for it to live in (SW-902).
#[inline(never)]
fn infer_universe(i: u32, span: Span) -> Result<(Term, Value)> {
    match Sort::Type(i).succ() {
        Some(above) => Ok((Term::Sort(Sort::Type(i)), Value::Sort(above))),
        None => Err(Diagnostic::error("E-UNIVERSE", format!("`Type {i}` has no type"))
            .with_label(
                span,
                format!("`Type {MAX_LEVEL}` is the largest universe, and no universe holds it"),
            )
            .with_note(format!(
                "`Type n` can be used as a term for `n` up to {}: every term needs a type, and `Type n : Type n` would make the logic inconsistent",
                MAX_LEVEL - 1
            ))),
    }
}

/// [`infer_value`] of a hole, a goal or a gap, where nothing says its type:
/// that's unknown too, and printed as such if nothing works it out.
#[inline(never)]
fn infer_hole(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let ty = cx.fresh_meta();
    let ty = cx.eval(&ty)?;
    match expr {
        Expr::Hole(_) => Ok((cx.fresh_meta_of(&ty), ty)),
        // A gap's type is flagged with it: a message that shows it isn't
        // reported.
        Expr::Missing(_) => Ok((crate::goals::error_hole(cx, &ty), ty)),
        _ => Ok((crate::goals::hole(cx, &ty), ty)),
    }
}

/// [`infer_value`] of a lambda whose parameters' types aren't written.
#[inline(never)]
fn infer_curried_lambda(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let (names, _) = curried_lambda(expr);
    let names: Vec<Name> = names.iter().map(|name| name.text.as_str().into()).collect();
    infer_lambda(cx, expr, &names)
}

/// [`infer_value`] of `(x: A) => body`, `[a: Type] => body`, `[auto h: P]
/// => body`: the parameter's type is written, so the function's type
/// follows from the body's, with the parameter's mode (§4.3 of
/// docs/proposals/lambda-syntax.md).
#[inline(never)]
fn infer_typed_lambda(
    cx: &mut Ctx,
    name: &AstName,
    mode: Mode,
    ann: &Expr,
    body: &Expr,
) -> Result<(Term, Value)> {
    let icit = mode_icit(mode);
    let metas_from = cx.metas().metas.borrow().len();
    let (dom, _) = check_type(cx, ann)?;
    annotation_metas_may_ignore(cx, metas_from);
    let dom = cx.eval(&dom)?;
    let (row, row_value) = inferred_row(cx)?;
    let mark = cx.mark();
    cx.bind(&name.text, dom.clone());
    // A body that may perform abilities is checked against a
    // computation whose row it works out.
    let inferred = effects::may_perform(cx, body).and_then(|performs| {
        if performs {
            let result = cx.fresh_meta();
            let cod = cx.eval(&inferred_comp(cx, &row_value, result)?)?;
            let term = check(cx, body, &cod)?;
            Ok((term, cx.quote_folded(&cod)?, true))
        } else {
            let (term, ty) = infer(cx, body)?;
            let (term, ty) = insert(cx, term, ty)?;
            Ok((term, cx.quote_folded(&ty)?, false))
        }
    });
    cx.reset(mark);
    let (body, cod, performs) = inferred?;
    if performs {
        settle_inferred_row(cx, &row, &row_value)?;
    }
    let x: Name = name.text.as_str().into();
    let lam = Term::Lam(x.clone(), icit, Rc::new(body), ProofMark::Unknown);
    let cod = Closure {
        env: cx.env.as_slice().into(),
        body: Rc::new(cod),
    };
    let pi = Value::Pi(x, icit, Rc::new(dom).into(), cod, ProofMark::Unknown);
    // Annotated for the kernel, which doesn't infer a lambda's type.
    // For an implicit or auto lambda, this shape (an annotation
    // straight around the lambda) is what tells [`insert`] not to
    // apply it to unknowns.
    let ann = Term::Ann(Rc::new(lam), Rc::new(cx.quote_folded(&pi)?));
    Ok((ann, pi))
}

/// [`infer_value`] of a function type with named parameters.
#[inline(never)]
fn infer_pi(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let Expr::Pi {
        name,
        implicit,
        auto,
        dom,
        cod,
        span,
    } = expr
    else {
        unreachable!("called on a function type")
    };
    let names = std::slice::from_ref(name);
    let icit = match (implicit, auto) {
        (_, true) => Icit::Auto,
        (true, false) => Icit::Implicit,
        (false, false) => Icit::Explicit,
    };
    let dom_end = dom.span().end;
    let (dom, s1) = check_type(cx, dom)?;
    if let Ok(written) = cx.eval(&dom) {
        crate::membership::note_foldable(cx, name, &written, cod);
    }
    let mark = cx.mark();
    for (k, name) in names.iter().enumerate() {
        let shifted = Rc::new(dom.shift(&cx.g(), k, 0)?);
        let ty = cx.eval(&shifted)?;
        cx.bind(&name.text, ty);
        // The type as written, so dot notation on this variable
        // starts from an alias (`bank: Bank`), as for a parameter.
        cx.set_written(crate::dot::Written::Here(shifted));
    }
    crate::membership::note_bounded(cx, name, cod);
    let result = check_type(cx, cod);
    // `(x: Nat) -> x + 1` is a function type whose codomain isn't one;
    // written with `=>` it would be the lambda `(x: Nat) => x + 1`. Only
    // say so when the codomain is a value: a comparison mistake such as
    // `(a ≠ b) = !d` isn't a lambda written with the wrong arrow. The
    // error may pass out through several binders, so add the note once.
    const LAMBDA_ARROW: &str = "if this was meant as a lambda, its parameter and body are \
                                 separated by `=>`, not `->`: `(x: Nat) => body`";
    let lambda_note = matches!(
        &result,
        Err(error)
            if error.code == "E-NOT-A-TYPE"
                && !names.is_empty()
                && !error.notes.iter().any(|note| note == LAMBDA_ARROW)
                && codomain_is_value(cx, cod)
    );
    cx.reset(mark);
    let (mut term, s2) = match result {
        Ok(checked) => checked,
        Err(error) if lambda_note => return Err(error.with_note(LAMBDA_ARROW)),
        Err(error) => return Err(error),
    };
    crate::arrow_forall::note(cx, names, *implicit || *auto, dom_end, cod, s1, s2, *span);
    for (k, name) in names.iter().enumerate().rev() {
        term = Term::Pi(
            name.text.as_str().into(),
            icit,
            Rc::new(dom.shift(&cx.g(), k, 0)?),
            Rc::new(term),
            ProofMark::Unknown,
        );
    }
    Ok((term, Value::Sort(Sort::pi(s1, s2))))
}

/// Whether `expr`, a function type's codomain that isn't a type, is a value
/// of data: what a lambda body would be. A `Bool` isn't, nor is a
/// proposition or a comparison mistake such as `(a ≠ b) = !d`.
fn codomain_is_value(cx: &mut Ctx, expr: &Expr) -> bool {
    let mut written = expr;
    while let Expr::Bracketed(inner, _) = written {
        written = inner;
    }
    // A function type's type is a sort, never data. And its error came from
    // its own codomain, where this was already asked: inferring it again
    // would check it again, and ask again inside, at every binder of
    // `∀ (a: A) (b: B) …: body`, so twice as long for each binder (SW-4931).
    if matches!(written, Expr::Pi { .. } | Expr::Arrow(..)) {
        return false;
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let is_value = match infer(cx, expr) {
        Ok((_, ty)) => matches!(
            force(&cx.g(), ty),
            Ok(Value::Data(d, _)) if !cx.g().env.registry().is_data(Builtin::Bool, d)
        ),
        Err(_) => false,
    };
    // Only a question: the instance obligations and solutions it made go.
    snapshot.restore(cx);
    is_value
}

/// [`infer_value`] of `A -> B`.
#[inline(never)]
fn infer_arrow(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    let (a, s1) = check_type(cx, a)?;
    let mark = cx.mark();
    let a_value = cx.eval(&a)?;
    cx.bind_hidden("_".into(), a_value);
    let result = check_type(cx, b);
    cx.reset(mark);
    let (b, s2) = result?;
    Ok((
        Term::Pi(
            "_".into(),
            Icit::Explicit,
            Rc::new(a),
            Rc::new(b),
            ProofMark::Unknown,
        ),
        Value::Sort(Sort::pi(s1, s2)),
    ))
}

/// [`infer_value`] of an `if`. A fresh unknown for the type is right for
/// data. For proofs the branches solve it with a proposition, where a
/// `Type` is expected (an `E-UNIVERSE` raised later, by whoever uses the
/// type), so that outcome is undone and retried with the branches' own
/// proposition. Data takes the first path only.
#[inline(never)]
fn infer_if(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let Expr::If {
        binder,
        cond,
        then,
        otherwise,
        ..
    } = expr
    else {
        unreachable!("called on an `if`")
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let ty = cx.fresh_meta();
    let ty = cx.eval(&ty)?;
    let term = check_if(cx, binder.as_ref(), cond, then, otherwise, &ty, &ty)?;
    if crate::omega::is_prop(cx, &ty)? != Some(true) {
        return Ok((term, ty));
    }
    snapshot.restore(cx);
    match proof_branch_type(cx, then, otherwise)? {
        Some(ty) => {
            let term = check_if(cx, binder.as_ref(), cond, then, otherwise, &ty, &ty)?;
            Ok((term, ty))
        }
        // Not inferable on its own: left as it was.
        None => {
            let ty = cx.fresh_meta();
            let ty = cx.eval(&ty)?;
            let term = check_if(cx, binder.as_ref(), cond, then, otherwise, &ty, &ty)?;
            Ok((term, ty))
        }
    }
}

/// [`infer_value`] of `(e : T)`.
#[inline(never)]
fn infer_annotated(cx: &mut Ctx, e: &Expr, ty: &Expr) -> Result<(Term, Value)> {
    let (ty, _) = check_type(cx, ty)?;
    let ty_value = cx.eval(&ty)?;
    let expected = crate::reading::here_as_written(cx, &ty, &ty_value)?;
    let e = check(cx, e, &expected)?;
    Ok((Term::Ann(Rc::new(e), Rc::new(ty)), ty_value))
}

/// [`infer_value`] of `C { … }`.
#[inline(never)]
fn infer_ctor_fields(
    cx: &mut Ctx,
    ctor: &AstName,
    fields: &[(AstName, Expr)],
    span: Span,
) -> Result<(Term, Value)> {
    match records::ctor_fields(cx, ctor, fields, span, None)? {
        records::Construction::Positional(positional) => infer_inner(cx, &positional),
        records::Construction::Argument(positional, hint) => {
            infer_inner(cx, &positional).map_err(|e| match &hint {
                Some(hint) => hint.apply(e),
                None => e,
            })
        }
        records::Construction::Defaults(d, c) => {
            crate::defaults::ctor_with_defaults(cx, d, c, fields, None)
        }
    }
}

/// [`infer_value`] of a list literal.
#[inline(never)]
fn infer_list(cx: &mut Ctx, expr: &Expr, items: &[Expr]) -> Result<(Term, Value)> {
    warn_range_in_brackets(cx, items);
    let list = builtin_data(cx, Builtin::List)?;
    let ty = Value::Data(list, fresh_params(cx, list)?.into());
    let term = check(cx, expr, &ty)?;
    Ok((annotate(cx, term, &ty)?, ty))
}

/// Infers a function on its own, ready to be applied (a name, without
/// inserting its implicit arguments, or filling its parameters' defaults:
/// the caller applies it to the call's arguments).
pub(crate) fn infer_head(cx: &mut Ctx, head: &Expr) -> Result<(Term, Value)> {
    infer_app_with(cx, head, &[], false)
}

/// Infers an application `head args`.
pub(crate) fn infer_app(cx: &mut Ctx, head: &Expr, args: &[Arg]) -> Result<(Term, Value)> {
    infer_app_with(cx, head, args, true)
}

/// `head` applied to `args`, where `head` is a definition or a local
/// definition: with `fill`, a defaulted parameter `args` don't name gets its
/// default (docs/proposals/signature-defaults.md §6.1). Its name is written
/// at `at`.
pub(crate) fn apply_named_head(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    fill: bool,
    at: Span,
) -> Result<(Term, Value)> {
    match crate::defaults::of_head(cx, &head.0) {
        Some(defaults) if fill => {
            crate::defaults::note_left_out(cx, at, &head, args);
            crate::defaults::apply(cx, head, defaults, args)
        }
        _ => apply_args_named(cx, head, args),
    }
}

/// A nested application recurses through here at every level, on the way
/// to [`apply_named_head`] or [`apply_args`]: the rarer heads and names are
/// out of line, so that this frame stays small (SW-3180).
fn infer_app_with(cx: &mut Ctx, head: &Expr, args: &[Arg], fill: bool) -> Result<(Term, Value)> {
    if let Expr::Field(recv, field, id) = head {
        return crate::dot::infer_call(cx, recv, field, id, args);
    }
    let Expr::Var(name) = head else {
        return infer_unnamed_head_app(cx, head, args);
    };
    if let Some(head) = cx.local(&name.text)? {
        cx.note_local_use(name, &head.1);
        return apply_named_head(cx, head, args, fill, name.span);
    }
    if let Some(level) = cx.lookup(&name.text) {
        let head = (Term::Var(cx.level() - 1 - level), cx.types[level].clone());
        cx.e.note_local(cx, name, &head.1);
        cx.note_text_fixed_use(level, name.span);
        return apply_args_named(cx, head, args);
    }
    if let Some(done) = infer_unusual_name_app(cx, name, args, fill) {
        return done;
    }
    cx.e.note_name(name);
    match cx.e.named(&name.text) {
        None => Err(cx.e.not_found_with(
            name,
            &cx.scope_names(),
            crate::scope::CallSite {
                argc: call_argument_count(args),
                proof: cx.body_wants_proof(),
            },
        )),
        Some((Global::Def(id), _)) => {
            let head = (Term::Def(*id), crate::kernel::def_ty(&cx.g(), *id)?);
            apply_named_head(cx, head, args, fill, name.span).map_err(|e| {
                match cx.e.hidden_by(&name.text) {
                    Some(note) if e.code == "E-TYPE-MISMATCH" => e.with_note(note),
                    _ => e,
                }
            })
        }
        // The parameters, then the indices: one telescope; `auto` parameters
        // are found (docs/proposals/interfaces.md §7.5).
        Some((Global::Data(d), _)) => crate::data_auto::data_app(cx, *d, args),
        Some((global, _)) => infer_other_global_app(cx, name, global, args),
    }
}

/// [`infer_app_with`] of a head that isn't a name.
#[inline(never)]
fn infer_unnamed_head_app(cx: &mut Ctx, head: &Expr, args: &[Arg]) -> Result<(Term, Value)> {
    // `?hole` reads as the hole `?` applied to `hole`, so the error is
    // about an unknown name at `hole`; note that a proof's hole has no
    // name of its own (SW-4274).
    let goal = match head {
        Expr::Goal(span) => Some(*span),
        _ => None,
    };
    let head = match head {
        // A numeral given arguments is never a function, whatever its
        // type turns out to be: decided by its syntax, as a `Nat`, not
        // by the literal waiting for its type while the arguments ask
        // for a function (stage 7, D2126).
        Expr::Num(n, _) => (
            Term::Nat(Rc::new(n.clone())),
            Value::Data(nat(cx)?, Vec::new().into()),
        ),
        // So is a decimal, at its default type.
        Expr::Float(text, _) => {
            let ty = crate::numbers::decimal_default(cx)?;
            (crate::numbers::check_decimal(cx, text, false, &ty)?, ty)
        }
        _ => match in_place_lambda(cx, head, args)? {
            Some(done) => return Ok(done),
            None => infer(cx, head)?,
        },
    };
    match apply_args(cx, head, args) {
        Err(e)
            if e.code == "E-UNKNOWN-NAME"
                && goal.is_some_and(|span| {
                    args.iter().any(|arg| {
                        matches!(arg, Arg::Explicit(Expr::Var(name)) if name.span.start == span.end)
                    })
                }) =>
        {
            Err(e.with_note(
                "holes aren't named in a proof: write `?` alone; a named hole such as `?x` is \
                 only for a search pattern in `stitchwort search`",
            ))
        }
        result => result,
    }
}

/// `head args`, where `head` is a lambda without parameter types called in
/// place, as `(∘)` is in `(∘) double succ 3`: the arguments for its first
/// parameters are elaborated first, and the lambda with those parameters'
/// types known. Elaborated alone, the lambda would have to type `g (f x)`
/// with `g`'s type unknown: a function type whose result depends on
/// `f x`, which can't be solved as the lambda's result (SW-5451). Only
/// for the leading arguments that are names, fields or calls, whose types
/// don't wait for the type expected of them as a literal's do, and that
/// perform nothing. `None` where there are none, or that fails: the
/// lambda is then elaborated alone, as any other head.
#[inline(never)]
fn in_place_lambda(cx: &mut Ctx, head: &Expr, args: &[Arg]) -> Result<Option<(Term, Value)>> {
    let mut lambda = head;
    while let Expr::Bracketed(inner, _) = lambda {
        lambda = inner;
    }
    if !matches!(lambda, Expr::Lam(..)) || lambda.section_name().is_some() {
        return Ok(None);
    }
    let (names, _) = curried_lambda(lambda);
    let mut values = Vec::new();
    for arg in args.iter().take(names.len()) {
        match arg {
            Arg::Explicit(e @ (Expr::Var(_) | Expr::Field(..) | Expr::App(..)))
                if !effects::may_perform(cx, e)? =>
            {
                values.push(*e);
            }
            _ => break,
        }
    }
    if values.is_empty() {
        return Ok(None);
    }
    crate::undo::attempt(cx, |cx| {
        let mut terms = Vec::new();
        let mut types = Vec::new();
        for value in &values {
            let (term, ty) = infer(cx, value)?;
            let (term, ty) = insert(cx, term, ty)?;
            terms.push(term);
            types.push(ty);
        }
        let names: Vec<Name> = names.iter().map(|name| name.text.as_str().into()).collect();
        let (mut term, mut ty) = infer_lambda_given(cx, lambda, &names, &types)?;
        let g = cx.g();
        for arg in terms {
            let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
                unreachable!("the lambda's type has a parameter for each argument")
            };
            ty = cod.apply(&g, cx.eval(&arg)?)?;
            term = Term::App(Rc::new(term), Rc::new(arg), Icit::Explicit);
        }
        match &args[values.len()..] {
            [] => Ok((term, ty)),
            rest => apply_args(cx, (term, ty), rest),
        }
    })
}

/// [`infer_app_with`] of a name that isn't a variable, before it's looked
/// up as a global: the answer, if the name is a member probe, an equation
/// that can't be used, a variable's fields, or a built-in form; otherwise
/// `None`.
#[inline(never)]
fn infer_unusual_name_app(
    cx: &mut Ctx,
    name: &AstName,
    args: &[Arg],
    fill: bool,
) -> Option<Result<(Term, Value)>> {
    if let Some((written, last)) = name.text.rsplit_once('.')
        && last == crate::dot::DUMMY
    {
        let recv = Expr::Var(AstName {
            text: written.into(),
            span: name.span,
        });
        crate::dot::probe_members(cx, &recv, name);
    }
    if let Some(d) = crate::opaque::no_unfold_equation(cx.e, name) {
        return Some(Err(d));
    }
    if let Some(d) = crate::equations::no_equation(cx.e, name) {
        return Some(Err(d));
    }
    if let Some(d) = crate::time::no_time(cx.e, name) {
        return Some(Err(d));
    }
    if let Some(cost) = crate::method_cost::infer(cx, name) {
        return Some(cost.and_then(|head| apply_args(cx, head, args)));
    }
    if let Some(d) = crate::equation_notes::unknown_equation(cx, name) {
        return Some(Err(d));
    }
    if let Some(fields) = as_fields(cx, name) {
        return Some(infer_app_with(cx, &fields, args, fill));
    }
    // The built-ins have no declaration but `Builtins.sw`'s, which
    // navigation is pointed to (SW-1146).
    if matches!(name.text.as_str(), "byComputing" | "J")
        || crate::quot::head_form(cx, &name.text).is_some()
    {
        cx.e.note_builtin(name);
    }
    if let Some(form) = crate::quot::head_form(cx, &name.text) {
        return Some(crate::quot::elaborate(cx, form, args, None));
    }
    match name.text.as_str() {
        "byComputing" => Some(Err(cx
            .error(
                "E-CANNOT-INFER",
                "can't work out what `byComputing` proves here",
                "add a type annotation: `(byComputing: a = b)`",
            )
            .with_kind(Kind::CannotInfer))),
        "J" => {
            let [
                Arg::Explicit(motive),
                Arg::Explicit(base),
                Arg::Explicit(proof),
            ] = args[..]
            else {
                let given = args.len();
                let d = cx.error(
                    "E-ARITY",
                    format!(
                        "`J` takes 3 arguments: a motive, a base case and a proof, but \
                         this call has {given}"
                    ),
                    "here",
                );
                return Some(Err(if given > 3 {
                    d.with_note(
                        "`(J m b p) q` reads as `J m b p q`: brackets don't stop the extra \
                         argument joining the call. Bind the result first: `let r := J m b \
                         p` on its own line, then `r q`, as std's `Bag.sameCounts` does",
                    )
                } else {
                    d
                }));
            };
            Some(infer_j(cx, motive, base, proof))
        }
        _ => None,
    }
}

/// [`infer_app_with`] of a global that isn't a definition or a data type.
#[inline(never)]
fn infer_other_global_app(
    cx: &mut Ctx,
    name: &AstName,
    global: &Global,
    args: &[Arg],
) -> Result<(Term, Value)> {
    match global {
        Global::Def(_) | Global::Data(_) => unreachable!("applied by `infer_app_with`"),
        Global::Unchecked(item) => Err(cx.e.unchecked(name, *item)),
        Global::Failed => Err(cx.e.failed_global(name)),
        Global::Pending(file, _) => Err(cx.e.unloaded(name, *file)),
        Global::Ability(_) => Err(cx
            .error(
                "E-ABILITY",
                format!("`{}` is an ability, not a type or a value", name.text),
                "abilities go in a function type's row: `-> {State s} …`",
            )
            .with_kind(Kind::Ability)),
        Global::Op(a, i) if args.is_empty() => {
            let (term, ty) = effects::op_value(cx, *a, *i)?;
            let ty_term = cx.quote_folded(&ty)?;
            Ok((Term::Ann(Rc::new(term), Rc::new(ty_term)), ty))
        }
        Global::Op(a, _) => {
            let ability = cx.e.tables.abilities[*a].name.clone();
            Err(cx
                .error(
                    "E-ABILITY",
                    format!(
                        "`{}` is an operation of `{ability}`, which isn't allowed here",
                        name.text
                    ),
                    "this function's type has no abilities",
                )
                .with_kind(Kind::Ability)
                .with_note(format!(
                    "add `{ability}` to the function's type: `-> {{{ability} …}} …`"
                )))
        }
        Global::Ctor(d, c) => {
            let explicit = ctor_args(args);
            let missing = ctor_missing(cx, *d, *c, &explicit)?;
            if !missing.is_empty() {
                // A partially applied constructor is a function; unification
                // works out its type. Its parameters keep the fields' names,
                // so they can be given by name (§4.3).
                let expected = fresh_function_type(cx, &missing)?;
                let expected = cx.eval(&expected)?;
                let (term, ty) = ctor_app(cx, *d, *c, &explicit, Some(&expected))?;
                let ann = Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(&ty)?));
                return Ok((ann, ty));
            }
            let (term, ty) = ctor_app(cx, *d, *c, &explicit, None)?;
            Ok((annotate(cx, term, &ty)?, ty))
        }
    }
}

/// `(x1: ?a1) -> … -> (xn: ?an) -> ?b`, with each type a fresh
/// metavariable, for parameters named `names`.
fn fresh_function_type(cx: &mut Ctx, names: &[Name]) -> Result<Term> {
    Ok(fresh_function_type_in(cx, names, None)?.term)
}

/// A function type of unknowns, and whether its result is a computation.
struct FreshFunctionType {
    term: Term,
    result_performs: bool,
}

/// [`fresh_function_type`], for a lambda with body `body` if given: if the
/// body may perform abilities (with the parameters in scope), the result
/// is `CompIn row ?b`.
fn fresh_function_type_in(
    cx: &mut Ctx,
    names: &[Name],
    body: Option<(&Expr, &Value)>,
) -> Result<FreshFunctionType> {
    let Some((name, rest)) = names.split_first() else {
        let result = cx.fresh_meta();
        return Ok(match body {
            Some((body, row)) if effects::may_perform(cx, body)? => FreshFunctionType {
                term: inferred_comp(cx, row, result)?,
                result_performs: true,
            },
            _ => FreshFunctionType {
                term: result,
                result_performs: false,
            },
        });
    };
    let dom = cx.fresh_meta();
    note_param_origin(
        cx,
        &dom,
        name,
        format!("the type of the parameter `{name}`, not worked out"),
    );
    let mark = cx.mark();
    let dom_value = cx.eval(&dom)?;
    // Noted now, not only once the lambda is checked: a case split in its
    // body unpins it from the matched variable ([`unpin_parameter_types`]).
    if let Value::Neutral(Head::Meta(m), _) = force(&cx.g(), dom_value.clone())? {
        cx.e.attempt
            .parameter_metas
            .borrow_mut()
            .insert(m, name.to_string());
    }
    cx.bind_hidden(name.clone(), dom_value);
    let cod = fresh_function_type_in(cx, rest, body);
    cx.reset(mark);
    let cod = cod?;
    Ok(FreshFunctionType {
        term: Term::Pi(
            name.clone(),
            Icit::Explicit,
            Rc::new(dom),
            Rc::new(cod.term),
            ProofMark::Unknown,
        ),
        result_performs: cod.result_performs,
    })
}

/// A row unknown for the result of a lambda whose body may perform
/// abilities, made outside its parameters, as a row doesn't depend on
/// their values.
fn inferred_row(cx: &Ctx) -> Result<(Term, Value)> {
    let row = crate::rows::fresh_row(cx);
    let value = cx.eval(&row)?;
    Ok((row, value))
}

/// `CompIn row result`.
fn inferred_comp(cx: &Ctx, row: &Value, result: Term) -> Result<Term> {
    let comp_in = builtin_def(cx, Builtin::CompIn)?;
    Ok(Term::app(
        Term::app(Term::Def(comp_in), cx.quote_or_written(row)?),
        result,
    ))
}

/// After a lambda's body was checked against a result in `row`: the row
/// is closed at the abilities the body performs, and noted, so that a row
/// still unknown is the empty one if nothing else settles it.
fn settle_inferred_row(cx: &Ctx, row: &Term, value: &Value) -> Result<()> {
    effects::close_inferred_row(cx, value)?;
    let row_type = Value::Data(builtin_data(cx, Builtin::Row)?, Vec::new().into());
    crate::rows::note_row_meta(cx, &row_type, row);
    Ok(())
}

/// A lambda with no expected type: checked against a function type whose
/// parameter and result types are unknowns, for its body, its patterns
/// and its later uses to work out. A body that may perform abilities
/// works out the row of its result too.
fn infer_lambda(cx: &mut Ctx, lambda: &Expr, names: &[Name]) -> Result<(Term, Value)> {
    infer_lambda_given(cx, lambda, names, &[])
}

/// [`infer_lambda`], with the types of its first parameters `given`: the
/// lambda is checked against a function type that takes those, and whose
/// later parameters' and result's types are unknowns that can't depend on
/// them. Called in place, the lambda's given parameters are its arguments,
/// so an unknown that depended on one would be left applied to an
/// argument (`?t double`), which nothing solves (SW-5451).
fn infer_lambda_given(
    cx: &mut Ctx,
    lambda: &Expr,
    names: &[Name],
    given: &[Value],
) -> Result<(Term, Value)> {
    let (row, row_value) = inferred_row(cx)?;
    let body = match lambda {
        Expr::Lam(..) => Some((curried_lambda(lambda).1, &row_value)),
        _ => None,
    };
    let fresh = fresh_function_type_in(cx, &names[given.len()..], body)?;
    let g = cx.g();
    let mut written = match given.len() {
        0 => fresh.term,
        n => fresh.term.shift(&g, n, 0)?,
    };
    for (i, (name, ty)) in names.iter().zip(given).enumerate().rev() {
        let dom = cx.quote_folded(ty)?.shift(&g, i, 0)?;
        written = Term::Pi(
            name.clone(),
            Icit::Explicit,
            Rc::new(dom),
            Rc::new(written),
            ProofMark::Unknown,
        );
    }
    let ty = cx.eval(&written)?;
    let term = check(cx, lambda, &ty)?;
    if fresh.result_performs {
        settle_inferred_row(cx, &row, &row_value)?;
    }
    note_parameter_metas(cx, &ty)?;
    // Annotated for the kernel, which doesn't infer a lambda's type.
    let ann = Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(&ty)?));
    Ok((ann, ty))
}

/// The parameters of `lambda`, a plain lambda, and of each plain lambda
/// that is directly its body, with the innermost body: `x => y z => b`
/// gives `x, y, z` and `b`. A section (`.f`) inside isn't taken in.
fn curried_lambda(lambda: &Expr) -> (Vec<&AstName>, &Expr) {
    let mut names = Vec::new();
    let mut e = lambda;
    while let Expr::Lam(more, body, _) = e
        && (names.is_empty() || e.section_name().is_none())
    {
        names.extend(more.iter());
        e = body;
    }
    (names, e)
}

/// A method section inferred, as in `let g := .drop 1` or `(.length)
/// "abcd"`: a lambda whose argument's type is unknown, so the section waits
/// for it (K3, `dot::Section`). Unlike [`infer_lambda`]'s, its result type
/// doesn't depend on its argument: nothing elaborated says so before the
/// section is resumed, and meanwhile a use can say what it returns, as
/// `(.length) "abcd"` against `Nat` does (`?r` against `Nat`, where
/// `?r "abcd"` would be solved by nothing). A section whose result does
/// depend on its argument is a mismatch at the section when it is resumed.
fn infer_section(cx: &mut Ctx, section: &Expr) -> Result<(Term, Value)> {
    let Expr::Lam(names, body, _) = section else {
        unreachable!("a section is a lambda")
    };
    let name: Name = names[0].text.as_str().into();
    let (row, row_value) = inferred_row(cx)?;
    let dom = cx.fresh_meta();
    note_param_origin(
        cx,
        &dom,
        &name,
        format!("the type of the parameter `{name}`, not worked out"),
    );
    let mark = cx.mark();
    let dom_value = cx.eval(&dom)?;
    cx.bind_hidden(name.clone(), dom_value);
    let performs = effects::may_perform(cx, body);
    cx.reset(mark);
    let performs = performs?;
    let result = cx.fresh_meta();
    let cod = match performs {
        true => inferred_comp(cx, &row_value, result)?,
        false => result,
    };
    let ty = Term::Pi(
        name,
        Icit::Explicit,
        Rc::new(dom),
        Rc::new(cod.shift(&cx.g(), 1, 0)?),
        ProofMark::Unknown,
    );
    let ty = cx.eval(&ty)?;
    let term = check(cx, section, &ty)?;
    if performs {
        settle_inferred_row(cx, &row, &row_value)?;
    }
    note_parameter_metas(cx, &ty)?;
    let ann = Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(&ty)?));
    Ok((ann, ty))
}

/// For the body of a section that is a comparison, `(<)`, `(> 3)` or
/// `(.size <= n)`, whose result type `cod` nothing has fixed yet (SW-930):
/// solves that unknown (or, for a computation `{e} ?t`, its result) with
/// `Bool`, so the comparison is decided, as `a < b` is where a `Bool` is
/// expected. So `xs.zipWith ys (<)` is a `List Bool`, and `xs.map (> 3) |>
/// .count (b => b)` counts. A written lambda's comparison is a proposition
/// there, as before, and so is a section's where a proposition is expected
/// (`List.All (< 5) xs`). `param` is the lambda's last parameter.
fn settle_section_comparison(
    cx: &mut Ctx,
    param: &AstName,
    body: &Expr,
    cod: &Value,
) -> Result<()> {
    // `%right` is the second parameter of a bare operator, `(<)`.
    if !matches!(param.text.as_str(), SECTION | "%right")
        || !matches!(body, Expr::Binary(BinOp::Lt | BinOp::Le, ..))
    {
        return Ok(());
    }
    let result = match crate::effects::comp_parts(cx, cod)? {
        Some((_, result)) => result,
        None => cod.clone(),
    };
    if matches!(
        force(&cx.g(), result.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        let bool_ty = Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into());
        crate::undo::unify(cx, &result, &bool_ty)?;
    }
    Ok(())
}

/// Records each parameter type of `ty` still unknown after checking the
/// lambda, so that if nothing works it out, the error names the parameter.
fn note_parameter_metas(cx: &mut Ctx, ty: &Value) -> Result<()> {
    let g = cx.g();
    let mut level = cx.level();
    let mut rest = force(&g, ty.clone())?;
    while let Value::Pi(name, _, dom, cod, _) = rest {
        if let Value::Neutral(Head::Meta(m), _) = force(&g, (*dom).clone())? {
            cx.e.attempt
                .parameter_metas
                .borrow_mut()
                .insert(m, name.to_string());
        }
        rest = force(&g, cod.apply(&g, Value::var(level))?)?;
        level += 1;
    }
    Ok(())
}

/// Before a case split on variable `level`: the type of each variable in
/// scope that is still the unknown made up for an unannotated lambda's
/// parameter (`x => …`, nothing written) can't depend on `level`, so the
/// split's substitution leaves it as it is (SW-873). Otherwise, in
/// `x => match k with | 0 => g x | …`, `x` would have type `?t k` and, in
/// each arm, `?t 0`, which no type solves when `g x` asks for a `Nat`. The
/// same holds for such an unknown as a parameter type of a variable's
/// function type: `let check := r => …` before `match o with`, used as
/// `check b` in an arm, where `check : ?r o → …` would be `?r (Some x) → …`
/// there, which `b`'s type can't solve (SW-4586). A type written by the
/// user, or one already worked out, is never touched: only an unknown in
/// `parameter_metas`, as the parameter's whole type, is, so dependent
/// matching on a written type works as before. The unknown standing for the
/// pruned one is noted in its place, for a later split and for the message
/// if nothing works it out.
pub(crate) fn unpin_parameter_types(cx: &Ctx, level: usize) -> Result<()> {
    if cx.e.attempt.parameter_metas.borrow().is_empty() {
        return Ok(());
    }
    let g = cx.g();
    let unpin = |ty: &Value| -> Result<()> {
        let Value::Neutral(Head::Meta(m), _) = force(&g, ty.clone())? else {
            return Ok(());
        };
        let Some(name) = cx.e.attempt.parameter_metas.borrow().get(&m).cloned() else {
            return Ok(());
        };
        crate::unify::prune_variable(&cx.u(), ty, level)?;
        if let Value::Neutral(Head::Meta(m2), _) = force(&g, ty.clone())?
            && m2 != m
        {
            cx.e.attempt.parameter_metas.borrow_mut().insert(m2, name);
        }
        Ok(())
    };
    for ty in &cx.types {
        unpin(ty)?;
        // The parameters of a function type, opened at fresh levels past the
        // context's, as the lambda's own were.
        let mut opened = cx.level();
        let mut rest = force(&g, ty.clone())?;
        while let Value::Pi(_, _, dom, cod, _) = rest {
            unpin(&dom)?;
            rest = force(&g, cod.apply(&g, Value::var(opened))?)?;
            opened += 1;
        }
    }
    Ok(())
}

fn ctor_args<'a>(args: &[Arg<'a>]) -> Vec<CtorArg<'a>> {
    args.iter()
        .map(|a| match a {
            Arg::Explicit(e) => CtorArg::Pos(e),
            Arg::Named(n, e) => CtorArg::Named(n, e),
            Arg::NamedExplicit(n, e) => CtorArg::NamedExplicit(n, e),
            Arg::Piped(_) => unreachable!("`|>` applies a constructor as a function"),
            Arg::Default(_) => unreachable!("a constructor's fields aren't filled by default"),
        })
        .collect()
}

/// The data type's parameters, then the fields of constructor `c` of `d`,
/// as a signature for named arguments: `Cons [a := Nat] 1 Nil` names
/// `List`'s parameter `a` (D3514). A parameter is implicit in the
/// constructor whatever its bracket in the type's header, and `auto` stays
/// `auto`. One that an implicit field of the same name shadows, as in the
/// declaration, can't be named, so `[n := …]` still means the field.
fn ctor_signature(cx: &Ctx, d: DataId, c: usize) -> crate::named::Signature {
    let g = cx.g();
    let data = g.data(d);
    let ctor = &data.ctors()[c];
    let implicit = |i: usize| ctor.implicit.get(i).copied().unwrap_or(false);
    let shadowed =
        |name: &Name| (ctor.fields.iter().enumerate()).any(|(i, (f, _))| implicit(i) && f == name);
    let params = data.params().iter().enumerate().map(|(j, (name, _))| {
        let name = match shadowed(name) {
            true => Name::from("%shadowed"),
            false => name.clone(),
        };
        let icit = match data.auto_params().get(j).copied().unwrap_or(false) {
            true => Icit::Auto,
            false => Icit::Implicit,
        };
        (name, icit)
    });
    let fields = ctor.fields.iter().enumerate().map(|(i, (name, _))| {
        let icit = if implicit(i) {
            Icit::Implicit
        } else {
            Icit::Explicit
        };
        (name.clone(), icit)
    });
    crate::named::declared(params.chain(fields).collect::<Vec<_>>())
}

/// What a constructor's arguments give: the data type's parameters named,
/// and each field.
struct CtorGiven<'a> {
    params: Vec<Option<&'a Expr>>,
    fields: Vec<Option<&'a Expr>>,
}

/// What `args` give each field of constructor `c` of `d`, and each of the
/// data type's parameters named (§4.2 rule 1, D1096, D3514), or an error if
/// they don't fit its signature.
fn ctor_fill<'a>(cx: &Ctx, d: DataId, c: usize, args: &[CtorArg<'a>]) -> Result<CtorGiven<'a>> {
    let ctor = &cx.g().data(d).ctors()[c];
    let as_args: Vec<Arg<'a>> = (args.iter())
        .map(|a| match a {
            CtorArg::Pos(e) => Arg::Explicit(e),
            CtorArg::Named(n, e) => Arg::Named(n, e),
            CtorArg::NamedExplicit(n, e) => Arg::NamedExplicit(n, e),
        })
        .collect();
    let sig = ctor_signature(cx, d, c);
    let (assigned, overflow) = crate::named::assign(cx, &sig, &as_args).map_err(|e| {
        // The constructor's own wording for a field it doesn't have.
        if e.code == "E-UNKNOWN-NAME" {
            let mut e = e;
            e.message = format!("`{}` has no such field or type parameter", ctor.name);
            if let Some(label) = e.labels.first_mut() {
                let data = cx.g().data(d).name().clone();
                label.message =
                    format!("not a field of `{}` or a parameter of `{data}`", ctor.name);
            }
            e
        } else {
            e
        }
    })?;
    if !overflow.is_empty() {
        let wanted = sig
            .params
            .iter()
            .filter(|p| p.icit == Icit::Explicit)
            .count();
        let given = (args.iter())
            .filter(|a| !matches!(a, CtorArg::Named(..)))
            .count();
        let mut error = match overflow.iter().find_map(argument_span) {
            Some(span) => {
                let plural = if wanted == 1 { "argument" } else { "arguments" };
                Diagnostic::error(
                    "E-NOT-A-FUNCTION",
                    format!(
                        "`{}` takes {wanted} {plural}, but is given {given}",
                        ctor.name
                    ),
                )
                .with_label(span, "this argument is extra")
            }
            None => cx.error(
                "E-NOT-A-FUNCTION",
                format!("`{}` takes {wanted} argument(s)", ctor.name),
                format!("it's given {given}"),
            ),
        };
        if let Some(note) = args.iter().find_map(|a| match a {
            CtorArg::Pos(e) => negative_argument_note(e),
            _ => None,
        }) {
            error = error.with_note(note);
        }
        // `Nil Nat`, as if the type's parameters were explicit: an extra
        // argument that names a type.
        let names_a_type = |arg: &Arg| {
            let &Arg::Explicit(mut e) = arg else {
                return false;
            };
            while let Expr::App(f, _) = e {
                e = f;
            }
            matches!(e, Expr::Var(name)
                if cx.lookup(&name.text).is_none()
                    && matches!(cx.e.named(&name.text), Some((Global::Data(_), _))))
        };
        let data = cx.g().data(d);
        if overflow.iter().any(names_a_type)
            && let Some((param, _)) = (sig.params.iter().zip(data.params()))
                .find(|(p, _)| p.icit != Icit::Explicit && !p.name.starts_with('%'))
        {
            error = error.with_note(format!(
                "`{}`'s parameters are given by name, if at all: `{} [{} := …]`",
                data.name(),
                ctor.name,
                param.name
            ));
        }
        return Err(match cx.e.hiding_note(&ctor.name) {
            Some(note) => error.with_note(note),
            None => error,
        });
    }
    let mut given: Vec<Option<&Expr>> = (assigned.into_iter())
        .map(|a| match a {
            Some(Arg::Explicit(e) | Arg::Named(_, e)) => Some(e),
            _ => None,
        })
        .collect();
    let fields = given.split_off(cx.g().data(d).params().len());
    Ok(CtorGiven {
        params: given,
        fields,
    })
}

/// The explicit fields of constructor `c` of `d` that `args` leave out: the
/// parameters of the function the application is.
fn ctor_missing(cx: &Ctx, d: DataId, c: usize, args: &[CtorArg]) -> Result<Vec<Name>> {
    let given = ctor_fill(cx, d, c, args)?.fields;
    let ctor = &cx.g().data(d).ctors()[c];
    Ok((ctor.fields.iter().enumerate())
        .filter(|(i, _)| !ctor.implicit.get(*i).copied().unwrap_or(false) && given[*i].is_none())
        .map(|(_, (name, _))| name.clone())
        .collect())
}

/// Applies `head` to `args`, inserting implicit arguments where needed.
pub(crate) fn apply_args(cx: &mut Ctx, head: (Term, Value), args: &[Arg]) -> Result<(Term, Value)> {
    apply_args_with_at(cx, head, args, &mut Supply::new(), false)
}

/// [`apply_args`] for a call whose head is written as the function's name,
/// so that too many arguments can name it.
fn apply_args_named(cx: &mut Ctx, head: (Term, Value), args: &[Arg]) -> Result<(Term, Value)> {
    apply_args_with_at(cx, head, args, &mut Supply::new(), true)
}

/// Implicit arguments made in advance, used in order before any new ones:
/// those [`written_result`] made, so the application is elaborated with the
/// metavariables its expected type has already been compared with.
pub(crate) type Supply = std::collections::VecDeque<Term>;

/// [`apply_args`], taking implicit arguments from `supply` first.
///
/// An argument that is a lambda (or a method section) whose parameter type
/// isn't known yet when it's reached is checked after the later arguments,
/// which may fix that type: `List.map (p => p.name) people`. Only the
/// checking order changes; the term's arguments stay in place. A section is
/// always postponed then, unless a later parameter's type depends on it; a
/// plain lambda, or a section with such a dependent, only if checking it in
/// place fails, so what already worked is elaborated as before. A dependent
/// parameter's type holds a placeholder for the lambda until it's checked,
/// which the argument given may solve, as in `memMapElim (e => e.fst) y xs
/// listed` with `listed: y ∈ xs.map (e => e.fst)`. If the application fails
/// anyway, the error is the one checking it in place gave.
pub(crate) fn apply_args_with(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    apply_args_with_at(cx, head, args, supply, false)
}

/// [`apply_args_with`], also saying whether the head is written as the
/// function's name: only then can too many arguments name it.
fn apply_args_with_at(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let _phase = step_phases().then(|| cx.g().machine.budget.phase(Phase::Apply));
    // The rarer cases are functions of their own, so that this one's frame,
    // which every nested application's argument stands on, holds only what
    // the common path needs.
    if crate::named::any(args) {
        return apply_named_args(cx, head, args, supply, named_head);
    }
    apply_args_in_place(cx, head, args, supply, named_head)
}

/// [`apply_args_with_at`] for arguments all in their parameters' places.
#[inline]
fn apply_args_in_place(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    if (args.iter()).any(|a| matches!(a, Arg::Explicit(value) if numbers_in_list(value))) {
        return apply_args_retrying(cx, head, args, supply, named_head);
    }
    apply_args_once(cx, head, args, supply, named_head)
}

/// [`apply_args_with_at`] for arguments some of which are named: in their
/// parameters' places (`named.rs`).
#[inline(never)]
fn apply_named_args(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let sig = crate::named::signature(cx, &head.1)?;
    // Names behind a type that computes once the arguments are given:
    // `(pick 1) (count := 2)` for `pick 1 (count := 2)`.
    if let Some((first, rest)) = crate::named::split(cx, &sig, args)? {
        let head = apply_args_with_at(cx, head, &first, supply, named_head)?;
        return apply_args_with_at(cx, head, &rest, supply, named_head);
    }
    let slots = crate::named::plan(cx, &sig, args, None)?;
    match crate::named::positional(&slots) {
        Some(positional) => apply_args_in_place(cx, head, &positional, supply, named_head),
        None => crate::named::apply_slots(cx, head, &slots),
    }
}

/// The error of the first argument of an application that failed in place
/// and was held for after the expected type: boxed, as it is rare, and the
/// frames that pass it on are under every nested argument's check.
type FirstError = Option<Box<Diagnostic>>;

/// One go at [`apply_args_postponing`], giving the first argument error kept
/// for after the expected type where one failed in place.
#[inline]
fn apply_args_once(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let mut first_error = None;
    let settled = cx.e.decl.settled.borrow().len();
    match apply_args_postponing(cx, head, args, supply, &mut first_error, named_head) {
        Err(e) if !crate::undo::fatal(&e) => {
            if cx.e.decl.settled.borrow().len() > settled {
                settled_call_failed(cx, settled);
            }
            Err(first_error.map_or(e, |first| *first))
        }
        result => result,
    }
}

/// A list with number literals among the arguments: as written first, and
/// only if that fails with it checked last (`numbers_in_list`).
#[inline(never)]
fn apply_args_retrying(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let saved = supply.clone();
    let (result, left) = retrying(cx, |cx| {
        let mut left = saved.clone();
        apply_args_once(cx, head.clone(), args, &mut left, named_head).map(|result| (result, left))
    })?;
    *supply = left;
    Ok(result)
}

/// Runs `f`, an application; if it fails, once more with an argument that
/// is a list of numbers whose element type isn't known checked after the
/// arguments after it ([`numbers_in_list`]), so what already elaborated is
/// elaborated as before. If that fails too, its error is the one given.
///
/// Kept by stage 5 (docs/proposals/postponement.md, "As built (stage 5)"):
/// two programs still need it, each a gap in what waits. A tuple checked
/// against an unknown infers its parts, so its literals are `Nat` at once
/// (2021 Day17's `[(7, 2), …].map (((dx, dy)) => …)`), and a lambda checked
/// against a type that is an unknown applied to variables fails rather
/// than waiting (`reject/decreasing-lambda-in-data.sw`).
fn retrying<T>(cx: &mut Ctx, f: impl Fn(&mut Ctx) -> Result<T>) -> Result<T> {
    if cx.e.decl.late_literals.get() > 0 {
        return f(cx);
    }
    let first_try = crate::undo::Snapshot::take(cx);
    let result = f(cx);
    let first_error = match &result {
        Err(e) if !crate::undo::fatal(e) => e,
        _ => return result,
    };
    let fired = crate::retries::fire(crate::retries::Site::LateLiterals, None, first_error);
    first_try.restore(cx);
    crate::queue::note_retried(cx.e);
    let second_try = crate::undo::Snapshot::take(cx);
    cx.e.decl.late_literals.set(1);
    let again = f(cx);
    cx.e.decl.late_literals.set(0);
    fired.outcome(&again);
    match again {
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // Its error blames the literal that doesn't fit the type its
        // siblings gave, where the first one blames the siblings for not
        // being the type the literal defaulted to.
        Err(e) => {
            second_try.restore(cx);
            Err(e)
        }
        ok => ok,
    }
}

/// [`apply_args_with`], keeping the error of the first argument that failed
/// in place and was kept for after the expected type. Each kind of argument
/// is applied by a function of its own, so that this loop's frame, which
/// every nested argument's check stands on, holds only what they share.
#[inline(never)]
fn apply_args_postponing<'a>(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg<'a>],
    supply: &mut Supply,
    first_error: &mut FirstError,
    named_head: bool,
) -> Result<(Term, Value)> {
    let mut applied = head;
    let mut held = Held::start(cx, args);
    if let Some(expected) = held.expecting_named.clone() {
        applied = settle_from_expected(cx, applied, args, &expected, supply)?;
    }
    // The argument just passed, when it was a name given as a function.
    let mut function_name: Option<&AstName> = None;
    for (i, arg) in args.iter().enumerate() {
        let previous_function_name = function_name.take();
        applied = match arg {
            Arg::Explicit(value @ Expr::Lam(..)) => {
                let later = &args[i + 1..];
                lambda_arg(cx, applied, value, later, supply, &mut held, first_error)?
            }
            Arg::NamedExplicit(..) => {
                unreachable!("`apply_args_with` puts named arguments in their places")
            }
            Arg::Named(name, value) => named_arg(cx, applied, name, value, supply)?,
            Arg::Piped(piped) => piped_arg(cx, applied, piped, supply)?,
            Arg::Default(default) => default_arg(cx, applied, *default, supply)?,
            Arg::Explicit(value) => {
                let at = Position {
                    value,
                    later: &args[i + 1..],
                    previous_function_name,
                    named_head,
                };
                let (next, name) = explicit_arg(cx, applied, at, supply, &mut held, first_error)?;
                function_name = name;
                next
            }
        };
    }
    let (term, ty) = applied;
    finish_application(cx, term, ty, held, first_error)
}

/// The application `term` of type `ty` to `args`, whose expected type
/// `expected` (unforced) is known, with its leading implicit type arguments
/// given before its arguments are checked. Where the result its type
/// promises is a call of the same definition as `expected`, an implicit
/// type parameter that is an argument of that call on its own (`t` and `b`
/// in `Parse.runsBind`'s `Parse.Runs [t] [b] …`) is given `expected`'s
/// argument there, as `[t := Char]` would give it, if it has the type the
/// definition's parameter there has; the other leading implicits get
/// unknowns, as the first argument would give them. Types mentioning such
/// a parameter (a parser's row, a lambda's result) are then known in
/// everything checked after, rather than holding an unknown solved later,
/// which every comparison reads through its solution: a nested chain of
/// such lemmas took 60% more steps with `t` unknown (SW-3282), and 2020
/// day 2's proofs 30% fewer once `b` was given too (SW-3307). The
/// comparison at the end still checks the whole type. Where the guess was
/// wrong (a call whose type matches `expected` only once unfolded: `Ph Nat
/// 0` against `Ph Char 0`, where `Ph` doesn't use its type parameter), the
/// declaration fails, and is elaborated once more with nothing settled
/// (`Elaborator::settle_retried`).
#[inline(never)]
fn settle_from_expected(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    args: &[Arg],
    expected: &Value,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    if !cx.e.decl.settling.get()
        || !supply.is_empty()
        || !matches!(args.first(), Some(Arg::Explicit(_)))
        || args
            .iter()
            .any(|a| matches!(a, Arg::Named(..) | Arg::NamedExplicit(..)))
    {
        return Ok((term, ty));
    }
    let Some((want, want_spine)) = call_parts(expected) else {
        return Ok((term, ty));
    };
    let g = cx.g();
    let base = cx.level();
    // The leading implicit parameters, whether each is a type, and the
    // result past every parameter the type spells out, without unfolding a
    // call (the result itself may unfold to a function type).
    let mut types: Vec<Option<Value>> = Vec::new();
    let mut leading = true;
    let mut result = force(&g, ty.clone())?;
    let mut level = base;
    while let Value::Pi(_, icit, dom, cod, _) = result {
        leading = leading && icit.is_implicit();
        if leading {
            let sort = force(&g, (*dom).clone())?;
            let is_type = icit == Icit::Implicit && matches!(sort, Value::Sort(_));
            types.push(is_type.then_some(sort));
        }
        result = cod.apply(&g, Value::var(level))?;
        level += 1;
    }
    let implicit = types.len();
    let Some((found, found_spine)) = call_parts(&result) else {
        return Ok((term, ty));
    };
    // `expected` a call of another definition, defined as one of this
    // (`Reads p spec`, which is `ReadsIn any p spec`): that call's
    // arguments.
    let unfolded;
    let (want, want_spine) = if found != want
        && let Value::Call(..) = expected
        && let Value::Call(id, spine, _) =
            stitchwort_core::value::unfold_once(&g, want, want_spine.clone())?
        && id == found
    {
        unfolded = spine;
        (id, &unfolded)
    } else {
        (want, want_spine)
    };
    if found != want || found_spine.len() != want_spine.len() {
        return Ok((term, ty));
    }
    // For each leading implicit parameter, `expected`'s argument where the
    // result has that parameter alone.
    let mut given: Vec<Option<Term>> = vec![None; implicit];
    for (position, (a, b)) in found_spine.iter().zip(want_spine.iter()).enumerate() {
        let (stitchwort_core::value::Elim::App(a, _), stitchwort_core::value::Elim::App(b, _)) =
            (a, b)
        else {
            continue;
        };
        if let Value::Neutral(Head::Var(l, _, _), spine) = force(&g, a.clone())?
            && spine.is_empty()
            && (base..base + implicit).contains(&l)
            && let Some(sort) = &types[l - base]
            && given[l - base].is_none()
            && parameter_type_is(cx, want, want_spine, position, sort)?
        {
            given[l - base] = Some(quote_or_written(&g, base, b)?.0);
        }
    }
    if given.iter().all(Option::is_none) {
        return Ok((term, ty));
    }
    let mut noted = false;
    for value in given {
        let Value::Pi(x, icit, dom, cod, _) = force(&g, ty.clone())? else {
            unreachable!("the leading implicit parameters were counted above");
        };
        let settled = value.is_some();
        let arg = match value {
            Some(arg) => arg,
            None => {
                let call = call_name(cx, &term);
                let meta = supplied_arg(cx, icit, &dom, supply, call);
                note_origin(cx, &meta, &x, &term, Some((icit, &dom)));
                crate::lift::auto_proof_arg(cx, icit, meta, &dom)?
            }
        };
        let value = cx.eval(&arg)?;
        if settled && !std::mem::replace(&mut noted, true) {
            note_settled(cx, args, &x, &value);
        }
        term = Term::app_icit(term, arg, icit);
        ty = cod.apply(&g, value)?;
    }
    Ok((term, ty))
}

/// Notes that the call with `args` was given its type parameter `x` (and
/// perhaps others) the type `given` from its expected type
/// (`Decl::settled`), at the whole call if that is where elaboration is,
/// or else at its arguments.
fn note_settled(cx: &Ctx, args: &[Arg], x: &Name, given: &Value) {
    let Some(at) = args
        .iter()
        .filter_map(|a| match a {
            Arg::Explicit(e) => Some(e.span()),
            _ => None,
        })
        .reduce(Span::to)
    else {
        return;
    };
    let at = if crate::lift::within(cx.span, at) {
        cx.span
    } else {
        at
    };
    cx.e.decl.settled.borrow_mut().push(crate::state::Settled {
        span: at,
        param: x.clone(),
        given: given.clone(),
        given_shown: None,
        note: None,
    });
}

/// After an application given type arguments from its expected type failed
/// (its entry the `index`th of `Decl::settled`): the note its error gets if
/// the body fails with it, printed now, while the unknowns in it are solved.
/// Only the type given: printing the expected type at every failed call,
/// most of them speculative, cost 2020 day 2's proofs 0.4% more steps.
#[inline(never)]
fn settled_call_failed(cx: &Ctx, index: usize) {
    let mut settled = cx.e.decl.settled.borrow_mut();
    let Some(entry) = settled.get_mut(index) else {
        return;
    };
    if entry.note.is_none() {
        let given = cx.show(&entry.given);
        entry.note = Some(format!(
            "`{}` was taken as `{given}` from the expected type",
            entry.param,
        ));
        entry.given_shown = Some(given);
    }
}

/// Whether the parameter at `position` of the definition `id`, applied to
/// `spine`, has type `sort`: a goal's argument given to a type parameter
/// must be a type of that sort, not merely in the same place (`Dep (Type →
/// Type) (b => List b) 0` against a result `Dep Type t n`).
fn parameter_type_is(
    cx: &Ctx,
    id: stitchwort_core::DefId,
    spine: &stitchwort_core::value::Spine,
    position: usize,
    sort: &Value,
) -> Result<bool> {
    let g = cx.g();
    let mut ty = crate::kernel::def_ty(&g, id)?;
    for (i, elim) in spine.iter().enumerate() {
        let (Value::Pi(_, _, dom, cod, _), stitchwort_core::value::Elim::App(arg, _)) =
            (force(&g, ty)?, elim)
        else {
            return Ok(false);
        };
        if i == position {
            return cx.conv_now(&dom, sort);
        }
        ty = cod.apply(&g, arg.clone())?;
    }
    Ok(false)
}

/// The definition `value` calls and the call's spine, if it is a call of a
/// definition, folded or not.
fn call_parts(value: &Value) -> Option<(stitchwort_core::DefId, &stitchwort_core::value::Spine)> {
    match value {
        Value::Call(id, spine, _) | Value::Neutral(Head::Def(id), spine) => Some((*id, spine)),
        _ => None,
    }
}

/// A lambda argument `value` of the application `term` of type `ty`:
/// checked in place, or held for after the expected type.
#[inline(never)]
fn lambda_arg<'a>(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    value: &'a Expr,
    later: &[Arg],
    supply: &mut Supply,
    held: &mut Held<'a>,
    first_error: &mut FirstError,
) -> Result<(Term, Value)> {
    (term, ty) = insert_with(cx, term, ty, supply)?;
    let (dom, cod) = function_parts(cx, &ty)?;
    // A lambda is checked in place: what in it needs a type
    // the later arguments give (a `.field`, a number, a record
    // literal, a `match`) waits in the queue and is resumed at
    // this application's end (W1). Where the application's
    // expected type is known, a lambda whose type has unknowns
    // that fails in place is checked again once the
    // application's type has been compared with it, if no
    // later parameter's type mentions it: a proof found from
    // its goal (postponement.md §5.11, kept).
    let late_able = held.expecting.is_some()
        && only_lambdas_depend_on_it(&cod.body, &[])
        && crate::interfaces::has_unsolved(cx, &dom)?;
    if !late_able {
        // A lambda whose parameter is a proposition not yet known, which
        // it can't take apart (a tuple pattern can't tell `∧` from `∃`),
        // is checked again after the arguments after it, which may say
        // what it is: `applyP ((a, b) => b) h` (proof-tuples.md §4.2).
        let waits = (later.iter()).any(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_)))
            && only_lambdas_depend_on_it(&cod.body, later)
            && matches!(force(&cx.g(), dom.clone())?, Value::Pi(_, _, ref param, _, _)
                if crate::prop_unknown(cx, &force(&cx.g(), (**param).clone())?));
        let snapshot = waits.then(|| crate::undo::Snapshot::take(cx));
        let value = match (check_arg(cx, &term, value, &dom), snapshot) {
            (Ok(value), _) => value,
            (Err(e), Some(snapshot)) if e.kind == Kind::CannotInfer && !crate::undo::fatal(&e) => {
                snapshot.restore(cx);
                let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
                held.deferred()
                    .postponed
                    .push((value, dom, placeholder, id));
                return Ok((term, ty));
            }
            (Err(e), _) => return Err(e),
        };
        ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
        term = Term::app(term, value);
        return Ok((term, ty));
    }
    // Inside another lambda's trial in place, in an application
    // elaborated again after a propagation by `_`s failed, it
    // waits for the expected type at once: tried in place and
    // again after it at every level, a failing proof of n
    // nested lambdas costs 2^n (SW-2638).
    let again = cx.e.decl.no_hole_propagation.get() > 0;
    if held.hold_lambdas || (again && cx.e.decl.in_place_trial.get() > 0) {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        held.after_expected.push((value, dom, placeholder, id));
        return Ok((term, ty));
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let trial = &cx.e.decl.in_place_trial;
    trial.set(trial.get() + usize::from(again));
    // Held if it fails, so a retry inside waits for the check after it.
    let (checked, _) = holes_retry_as(cx, HolesRetry::Deferred, |cx| {
        check_arg(cx, &term, value, &dom)
    });
    let trial = &cx.e.decl.in_place_trial;
    trial.set(trial.get() - usize::from(again));
    match checked {
        Ok(value) => {
            ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
            term = Term::app(term, value);
            Ok((term, ty))
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) => {
            snapshot.restore(cx);
            let failed = crate::retries::enabled().then(|| e.clone());
            first_error.get_or_insert_with(|| Box::new(e));
            let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
            if let Some(e) = failed {
                held.failed_in_place.get_or_insert_default().push((id, e));
            }
            held.after_expected.push((value, dom, placeholder, id));
            Ok((term, ty))
        }
    }
}

/// `[name := value]`, an implicit or `auto` argument by name, of the
/// application `term` of type `ty`.
#[inline(never)]
fn named_arg(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    name: &AstName,
    value: &Expr,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    (term, ty) = insert_until(cx, term, ty, name, supply)?;
    let Value::Pi(_, icit, dom, cod, _) = force(&cx.g(), ty.clone())? else {
        unreachable!("insert_until stops at the named implicit parameter");
    };
    let value_span = value.span();
    let redundant = icit == Icit::Auto && crate::decreasing::auto_finds_given(cx, name, &dom)?;
    let goals = cx.e.pending_goals();
    let value = crate::lift::inside_proof(cx, &dom, |cx| check(cx, value, &dom))?;
    // A `?` written in the proof is there to show its goal: not redundant.
    if redundant && cx.e.pending_goals() == goals {
        cx.e.note_lint_decreasing_redundant(value_span);
    }
    let value = crate::lift::lift_proof(cx, value, &dom)?;
    ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
    term = Term::app_icit(term, value, icit);
    Ok((term, ty))
}

/// The value piped in by `|>`, an argument of the application `term` of
/// type `ty`.
#[inline(never)]
fn piped_arg(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    piped: &Piped,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    (term, ty) = insert_with(cx, term, ty, supply)?;
    let (dom, cod) = function_parts(cx, &ty)?;
    if !cx.unify(&piped.ty, &dom)? {
        return Err(piped_mismatch(cx, piped, &dom));
    }
    ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &piped.term))?;
    term = Term::app(term, piped.term.clone());
    Ok((term, ty))
}

/// A parameter's default, the argument of the application `term` of type
/// `ty` where the call leaves it out.
#[inline(never)]
fn default_arg(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    default: crate::defaults::DefaultRef,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    (term, ty) = insert_with(cx, term, ty, supply)?;
    let (_, cod) = function_parts(cx, &ty)?;
    let value = crate::defaults::helper_call(cx, default, &term)?;
    ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
    term = Term::app(term, value);
    Ok((term, ty))
}

/// An explicit argument other than a lambda, of the application `term` of
/// type `ty`: checked in place, or held back. With the argument's name,
/// if it is a name given as a function.
///
/// Its check, which may recurse to any depth, runs from here; what comes
/// before and after it is out of line, so that this frame holds little more
/// than what they share.
#[inline(never)]
fn explicit_arg<'a>(
    cx: &mut Ctx,
    applied: (Term, Value),
    at: Position<'a, '_>,
    supply: &mut Supply,
    held: &mut Held<'a>,
    first_error: &mut FirstError,
) -> Result<((Term, Value), Option<&'a AstName>)> {
    let value = at.value;
    let ready = match explicit_arg_ready(cx, applied, at, supply, held)? {
        Ready::Held(applied) => return Ok((applied, None)),
        Ready::Check(ready) => ready,
    };
    if let Some(applied) = by_arguments_first(cx, &ready, value, held)? {
        return Ok((applied, None));
    }
    let (checked, deferred) = if ready.snapshot.is_some() {
        holes_retry_as(cx, HolesRetry::Deferred, |cx| {
            check_arg(cx, &ready.term, value, &ready.dom)
        })
    } else {
        (check_arg(cx, &ready.term, value, &ready.dom), false)
    };
    match checked {
        Ok(checked) => explicit_arg_checked(cx, ready, value, checked),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) => explicit_arg_failed(cx, ready, value, (e, deferred), held, first_error)
            .map(|applied| (applied, None)),
    }
}

/// What [`explicit_arg_ready`] made of an explicit argument.
enum Ready {
    /// Held back, with the application as it now is.
    Held((Term, Value)),
    /// To check in place.
    Check(Box<Checking>),
}

/// An explicit argument about to be checked in place, against `dom`, in
/// the application `term` of type `ty`, a function from `dom` to `cod`.
/// Boxed in [`Ready`]: the frame every nested argument's check stands on
/// holds a pointer.
struct Checking {
    term: Term,
    ty: Value,
    dom: Value,
    cod: Closure,
    /// The parameter's name, if the argument is a `_`.
    hole_of: Option<Name>,
    /// Whether `()` follows it.
    next_is_unit: bool,
    /// Where it was checked from, if it may be checked again after the
    /// expected type.
    snapshot: Option<crate::undo::Snapshot>,
}

/// [`explicit_arg`] up to the argument's check.
#[inline(never)]
fn explicit_arg_ready<'a>(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    at: Position<'a, '_>,
    supply: &mut Supply,
    held: &mut Held<'a>,
) -> Result<Ready> {
    let Position {
        value,
        later,
        previous_function_name,
        named_head,
    } = at;
    (term, ty) = insert_with(cx, term, ty, supply)?;
    let hole_of = match (value, force(&cx.g(), ty.clone())?) {
        (Expr::Hole(_), Value::Pi(x, _, _, cod, _)) => {
            note_fixed_later(cx, value, &cod.body, later);
            Some(x)
        }
        _ => None,
    };
    let (dom, cod) = match function_parts(cx, &ty) {
        Ok(parts) => parts,
        Err(e) => {
            return Err(not_a_function_hint(
                cx,
                &term,
                previous_function_name,
                value,
                named_head,
                e,
            )?);
        }
    };
    // A proof search (`arithmetic`, `cases`, `algebra`, `rewrite`, `byComputing`) is
    // checked last, once the other arguments, the application's
    // own waiting checks, the expected type and the instances
    // now findable have fixed its goal (stage 7, rule 1;
    // docs/proposals/postponement.md): checked here, it would
    // fail on the unknowns they fix, or solve them by a guess
    // (`P.ext _ _ cases cases` making the second `_` the first).
    if proof_search(cx, value) && only_lambdas_depend_on_it(&cod.body, later) {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        held.searches.push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    // When retrying, a list of numbers whose element type isn't
    // known is checked last: in `List.map [1, 2] (x => x): List
    // Int` the list comes first (D303), and only the lambda ties
    // its elements to `Int`.
    let more = (later.iter()).any(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_)));
    if more
        && cx.e.decl.late_literals.get() > 0
        && only_lambdas_depend_on_it(&cod.body, later)
        && numbers_in_list(value)
        && crate::interfaces::has_unsolved(cx, &dom)?
    {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        if crate::trace::rows_on() {
            crate::trace::row_value(
                &cx.g(),
                cx.level(),
                "argument held (postponed): its type has unknowns a later argument may fix; expected",
                &dom,
            );
        }
        held.deferred()
            .postponed
            .push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    // A pure function where a function into a row still unknown is
    // expected fits whatever row the later arguments need, so it doesn't
    // decide the row: in `compose double parse`, `parse` makes it `{Fail}`.
    // What it fixes of the types is fixed now; it is checked at the
    // application's end, where the row is the empty one if nothing else
    // settled it (SW-5435). Only when a later parameter's type has the
    // row, and no later lambda performs nothing: checked with the row
    // unknown, such a lambda's term would be built differently from the
    // one it has with the row settled first.
    if more
        && only_lambdas_depend_on_it(&cod.body, later)
        && let Some(row) = unknown_row_of(cx, &dom)?
        && later_parameters_mention(cx, (&dom, &cod), later, row)?
        && later_may_settle_row(cx, later)?
        && pure_into_unknown_row(cx, value, &dom)?
    {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        if crate::trace::rows_on() {
            crate::trace::row_value(
                &cx.g(),
                cx.level(),
                "argument held (open_rows): a pure function where the row is unknown; expected",
                &dom,
            );
        }
        held.deferred()
            .open_rows
            .push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    let next_is_unit = matches!(later.first(), Some(Arg::Explicit(Expr::Unit(_))));
    // An argument that fails in place while its type has
    // unknowns is checked again once the application's type has
    // been compared with the type expected of it, as a lambda is
    // above: a proof found from its goal, as in
    // `Eq.cong Some (arithmetic)` against `Some a = Some b`, or a
    // proof about a `_` that only the expected type fixes, as in
    // `walk _ rest (snocStep moved)` against
    // `P (walk outcome (Cons x rest))`. Whether the type has
    // unknowns is only asked after a failure: it reads the whole
    // type back, which can be large.
    let snapshot = (held.expecting.is_some() && only_lambdas_depend_on_it(&cod.body, &[]))
        .then(|| crate::undo::Snapshot::take(cx));
    Ok(Ready::Check(Box::new(Checking {
        term,
        ty,
        dom,
        cod,
        hole_of,
        next_is_unit,
        snapshot,
    })))
}

/// Whether `value`, a name or a call, is a pure function that fits `dom`, a
/// function type into a bare row `{?e}` still unknown, with the types they
/// share compared ([`effects::pure_fits_unknown_row`]); if not, nothing is
/// changed.
fn pure_into_unknown_row(cx: &mut Ctx, value: &Expr, dom: &Value) -> Result<bool> {
    if !matches!(value, Expr::Var(_) | Expr::Field(..) | Expr::App(..)) {
        return Ok(false);
    }
    let fits = crate::undo::attempt(cx, |cx| {
        crate::undo::transaction(cx, |cx| {
            let (term, found) = infer(cx, value)?;
            let (_, found) = insert(cx, term, found)?;
            Ok(effects::pure_fits_unknown_row(cx, &found, dom)?.then_some(()))
        })
    })?;
    let fits = matches!(fits, Some(Some(())));
    if crate::trace::rows_on() {
        crate::trace::row_value(
            &cx.g(),
            cx.level(),
            if fits {
                "pure_fits_unknown_row: yes, fits whatever the row turns out to be; expected"
            } else {
                "pure_fits_unknown_row: no; expected"
            },
            dom,
        );
    }
    Ok(fits)
}

/// Whether an argument among `later` may settle a row a pure function
/// before them leaves open: one that isn't a lambda, or a lambda whose body
/// may perform abilities; and none is a lambda whose body performs
/// nothing.
fn later_may_settle_row(cx: &Ctx, later: &[Arg]) -> Result<bool> {
    let mut settles = false;
    for arg in later {
        match arg {
            Arg::Explicit(lambda @ (Expr::Lam(..) | Expr::TypedLam(..))) => {
                match effects::lambda_body_reached(lambda, usize::MAX) {
                    Some(body) if effects::may_perform(cx, body)? => settles = true,
                    _ => return Ok(false),
                }
            }
            Arg::Explicit(_) | Arg::Piped(_) => settles = true,
            _ => {}
        }
    }
    Ok(settles)
}

/// The unknown `?e`, if `ty` is a function type whose result, after its
/// explicit parameters, is a computation in a bare row `{?e}` still
/// unknown.
fn unknown_row_of(cx: &mut Ctx, ty: &Value) -> Result<Option<usize>> {
    let g = cx.g();
    let mark = cx.mark();
    let mut ty = force(&g, ty.clone())?;
    let mut any = false;
    let result = (|| -> Result<Option<usize>> {
        while let Value::Pi(x, Icit::Explicit, dom, cod, _) = ty {
            cx.bind_hidden(x, (*dom).clone());
            let v = cx.last_var();
            ty = force(&g, cod.apply(&g, v)?)?;
            any = true;
        }
        if !any || effects::unknown_bare_value(cx, &ty)?.is_none() {
            return Ok(None);
        }
        let tail = effects::comp_parts(cx, &ty)?.and_then(|(row, _)| row.tail);
        Ok(match tail.map(|t| force(&g, t)).transpose()? {
            Some(Value::Neutral(Head::Meta(m), _)) => Some(m),
            _ => None,
        })
    })();
    cx.reset(mark);
    result
}

/// Whether the type of a parameter that the explicit arguments `later`
/// go to, after the parameter of type `dom` before `cod`, mentions the unknown
/// `row`: only such an argument can settle it.
fn later_parameters_mention(
    cx: &mut Ctx,
    (dom, cod): (&Value, &Closure),
    later: &[Arg],
    row: usize,
) -> Result<bool> {
    let mut left = (later.iter())
        .filter(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_)))
        .count();
    let g = cx.g();
    let mark = cx.mark();
    let result = (|| -> Result<bool> {
        cx.bind_hidden(Name::from("_"), dom.clone());
        let mut ty = force(&g, cod.apply(&g, cx.last_var())?)?;
        while left > 0
            && let Value::Pi(x, icit, dom, next, _) = ty
        {
            if icit == Icit::Explicit {
                let written = cx.quote_folded(&dom)?;
                if written
                    .subterms()
                    .any(|(t, _)| matches!(t, Term::Meta(m) if *m == row))
                {
                    return Ok(true);
                }
                left -= 1;
            }
            cx.bind_hidden(x, (*dom).clone());
            ty = force(&g, next.apply(&g, cx.last_var())?)?;
        }
        Ok(false)
    })();
    cx.reset(mark);
    result
}

/// [`explicit_arg`] after the argument `written` checked in place as
/// `value`.
#[inline(never)]
fn explicit_arg_checked<'a>(
    cx: &mut Ctx,
    ready: Box<Checking>,
    written: &'a Expr,
    value: Term,
) -> Result<((Term, Value), Option<&'a AstName>)> {
    let Checking {
        term,
        dom,
        cod,
        hole_of,
        ..
    } = *ready;
    if let Some(x) = &hole_of {
        note_proof_hole_origin(cx, &value, x, &term, &dom);
        note_origin(cx, &value, x, &term, None);
    }
    let mut function_name = None;
    if let Expr::Var(name) = written
        && matches!(
            force(&cx.g(), dom.clone())?,
            Value::Pi(_, Icit::Explicit, ..)
        )
    {
        function_name = Some(name);
    }
    let ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
    Ok(((Term::app(term, value), ty), function_name))
}

/// [`explicit_arg`] after the argument `value` failed in place with `e`, not
/// for lack of resources: held for after the expected type if it may be, or
/// the application's error; inside an argument checked again if it fails,
/// that argument's error ([`HolesRetry::Deferred`]). If it can't be held
/// and `deferred` (a [`holes_by_arguments`] retry or a held argument's check
/// inside was put off for the check after the expected type), it is
/// checked once more with nothing put off.
#[inline(never)]
fn explicit_arg_failed<'a>(
    cx: &mut Ctx,
    ready: Box<Checking>,
    value: &'a Expr,
    (e, deferred): (Diagnostic, bool),
    held: &mut Held<'a>,
    first_error: &mut FirstError,
) -> Result<(Term, Value)> {
    let Checking {
        mut term,
        mut ty,
        dom,
        cod,
        next_is_unit,
        snapshot,
        ..
    } = *ready;
    let Some(snapshot) = snapshot else {
        return Err(unit_call_hint(cx, &term, value, &dom, next_is_unit, e));
    };
    snapshot.restore(cx);
    if !crate::interfaces::has_unsolved(cx, &dom)? {
        if deferred {
            let snapshot = crate::undo::Snapshot::take(cx);
            match holes_retry_as(cx, HolesRetry::Always, |cx| {
                check_arg(cx, &term, value, &dom)
            })
            .0
            {
                Ok(checked) => {
                    let ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &checked))?;
                    return Ok((Term::app(term, checked), ty));
                }
                Err(again) if crate::undo::fatal(&again) => return Err(again),
                Err(_) => snapshot.restore(cx),
            }
        }
        return Err(unit_call_hint(cx, &term, value, &dom, next_is_unit, e));
    }
    // Inside an argument that is itself checked again after its expected
    // type if it fails, the check of this one after its expected type is
    // put off with it, as a retry is: held and checked again at every level,
    // nested calls that each fail in place cost 2^n (AoC 2020 day 16's
    // `runsNotes` elaborated its innermost of nine `Parse.runsBind`s 192
    // times, SW-4582). Not inside a held argument's check after its own
    // expected type within it (`holds_put_off`, cleared there): that check
    // is the one that sees more known, and its success can be what fixes
    // an unknown of the argument around, which the expected type further
    // out can't (`Syntax.GoodItemProofs.readsAtFraction` in tools/fmt: the
    // `Inr` given to `Parse.readsAtDone` in the lambda given to
    // `readsAtThenMoved` waits for `readsAtDone`'s expected type, and only
    // the lambda's success fixes the outer `readsAtThenMoved`'s `j`;
    // SW-4595). If the argument around can't be held after all, it is
    // checked once more with nothing put off. A walk's leaf that waits for
    // an unknown the expected type fixes (`E-WALK`) is still held: put off
    // with the argument around, the walk stopped on `_weaker value valueTwin`
    // (`examples/reject/walk-nested-loop.sw`).
    if cx.e.decl.holds_put_off.get() && e.code != "E-WALK" {
        cx.e.decl.holes_retry_skipped.set(true);
        return Err(e);
    }
    first_error.get_or_insert_with(|| Box::new(e));
    let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
    held.after_expected.push((value, dom, placeholder, id));
    Ok((term, ty))
}

/// In an application whose lambdas wait for its expected type
/// ([`infer_expecting`]), the argument `value`, ready to be checked, by
/// [`by_arguments_in_place`] before it is checked in place: `None`, with
/// nothing changed, if that doesn't apply or doesn't match. Tried first
/// because the in-place check, comparing a lemma's `Parse.Reads (() =>
/// Parse.satisfy ?passes) …` with `Parse.Reads ?p ?first`, unfolds both
/// calls before it fails, which cost most of a `readsThen` chain's steps
/// (SW-3709); where it would fail, the result is the same.
///
/// Also in the application [`holes_by_arguments`] elaborates again, for an
/// argument not written `_`: its type as written says what the `_`s before
/// it are.
#[inline(never)]
fn by_arguments_first(
    cx: &mut Ctx,
    ready: &Checking,
    value: &Expr,
    held: &Held<'_>,
) -> Result<Option<(Term, Value)>> {
    let waiting = held.hold_lambdas && ready.snapshot.is_some();
    let after_holes = held.holes_by_arguments && ready.hole_of.is_none();
    // A `_` inferred has an unknown type, which the comparison just sets
    // to `dom`: what checking it against `dom` makes, without the notes
    // [`hole_against`] keeps for its report (a proof left as `_`).
    if matches!(value, Expr::Hole(_))
        || !(waiting || after_holes)
        || !crate::interfaces::has_unsolved(cx, &ready.dom)?
    {
        return Ok(None);
    }
    by_arguments_in_place(cx, &ready.term, &ready.cod, value, &ready.dom)
}

/// The argument `value` of the application `term`, whose parameter type is
/// `dom` (with unknowns), inferred and compared with `dom` by the arguments
/// of the two calls ([`crate::unify::unify_solving_arguments`]); `None`,
/// with nothing changed, if they don't match so. In an application whose
/// lambdas wait for its expected type ([`infer_expecting`]), this is how an
/// argument fixes the unknowns the type applies: `Parse.readsMark`, of type
/// `Parse.ReadsIn ?inv (() => Parse.mark()) …`, against `Parse.ReadsIn ?inv
/// ?p ?first`, where the plain comparison unfolds both calls to a run stuck
/// on `?p ()`.
#[inline(never)]
fn by_arguments_in_place(
    cx: &mut Ctx,
    term: &Term,
    cod: &Closure,
    value: &Expr,
    dom: &Value,
) -> Result<Option<(Term, Value)>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let inferred = (|| {
        let (arg, found) = infer(cx, value)?;
        insert(cx, arg, found)
    })();
    let (arg, found) = match inferred {
        Ok(inferred) => inferred,
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => {
            snapshot.restore(cx);
            return Ok(None);
        }
    };
    if !crate::undo::unify_solving_arguments(cx, &found, dom)? {
        snapshot.restore(cx);
        return Ok(None);
    }
    let ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &arg))?;
    Ok(Some((Term::app(term.clone(), arg), ty)))
}

/// An explicit argument, where it is in its application.
struct Position<'a, 'b> {
    value: &'a Expr,
    /// The arguments after it.
    later: &'b [Arg<'a>],
    /// The argument before it, when that was a name given as a function.
    previous_function_name: Option<&'a AstName>,
    /// The head of the call is written as the function's name.
    named_head: bool,
}

/// The arguments held to the end of the application, each checked there
/// once the arguments after it have had their say.
///
/// Boxed in [`Held`] and made at the first hold: `Held` sits in the frame of
/// every application on the way down, so a field's bytes are paid at every
/// level of nesting (SW-5453).
#[derive(Default)]
struct Deferred<'a> {
    /// Those whose type a later argument may fix: a lambda whose parameter
    /// is a proposition still unknown (proof-tuples.md §4.2), a list whose
    /// element type is (D303).
    postponed: Vec<(&'a Expr, Value, Value, usize)>,
    /// Pure functions passed where the row is still unknown, checked once
    /// the other arguments have had their say on it (SW-5435).
    open_rows: Vec<(&'a Expr, Value, Value, usize)>,
}

/// The arguments [`apply_args_postponing`] held back, and where the
/// application began.
struct Held<'a> {
    searches: Vec<(&'a Expr, Value, Value, usize)>,
    after_expected: Vec<(&'a Expr, Value, Value, usize)>,
    /// For the held lambdas (by placeholder id) that failed in place, the
    /// error, kept only under `STITCHWORT_RETRY_METRICS` to count the
    /// check after the expected type as a retry. Boxed, being metrics only:
    /// `held_size_is_bounded`.
    #[allow(clippy::box_collection)] // one pointer in Held, not a Vec's three words
    failed_in_place: Option<Box<Vec<(usize, Diagnostic)>>>,
    deferred: Option<Box<Deferred<'a>>>,
    expecting: Option<Value>,
    /// `expecting` before it was forced.
    expecting_named: Option<Value>,
    /// Whether lambdas are held for after `expecting` without a trial in
    /// place ([`infer_expecting`]).
    hold_lambdas: bool,
    /// Whether this is the application [`holes_by_arguments`] elaborates
    /// again.
    holes_by_arguments: bool,
    queued_from: usize,
    metas_from: usize,
}

impl<'a> Held<'a> {
    /// Nothing held yet, for an application of `args` that starts here.
    #[inline(never)]
    fn start(cx: &Ctx, args: &[Arg<'a>]) -> Held<'a> {
        // The checks queued from here on are this application's
        // (`queue.rs`), and so are the unknowns made from here on.
        let queued_from = cx.e.attempt.queue.len();
        let metas_from = cx.metas().metas.borrow().len();
        // Lambdas to check after the application's type is compared with
        // the type expected of it, if `infer_expecting` says what that is.
        let (expecting, expecting_named, hold_lambdas) = match &*cx.e.decl.app_expected.borrow() {
            Some(AppExpected {
                key,
                expected,
                named,
                hold_lambdas,
            }) if args.iter().any(
                |a| matches!(a, Arg::Explicit(e) if std::ptr::from_ref(*e) as usize == *key),
            ) =>
            {
                (Some(expected.clone()), Some(named.clone()), *hold_lambdas)
            }
            _ => (None, None, false),
        };
        let again = cx.e.decl.holes_by_arguments.get();
        let holes_by_arguments = again != 0
            && args
                .iter()
                .any(|a| matches!(a, Arg::Explicit(e) if std::ptr::from_ref(*e) as usize == again));
        Held {
            // Proof searches, checked once the rest of the call has said
            // what their goals are (rule 1 of stage 7).
            searches: Vec::new(),
            after_expected: Vec::new(),
            failed_in_place: None,
            deferred: None,
            expecting,
            expecting_named,
            hold_lambdas,
            holes_by_arguments,
            queued_from,
            metas_from,
        }
    }

    /// The arguments held to this application's end, listed when the first
    /// one is.
    fn deferred(&mut self) -> &mut Deferred<'a> {
        self.deferred.get_or_insert_with(Default::default)
    }
}

/// The end of [`apply_args_postponing`]: the held arguments, checked once
/// the others are. Its own function so that the frame of the loop over the
/// arguments, which each nested argument's check stands on, doesn't hold
/// this part's locals.
#[inline(never)]
fn finish_application(
    cx: &mut Ctx,
    mut term: Term,
    mut ty: Value,
    held: Held<'_>,
    first_error: &mut FirstError,
) -> Result<(Term, Value)> {
    let Held {
        searches,
        after_expected,
        failed_in_place,
        deferred,
        expecting,
        expecting_named,
        queued_from,
        metas_from,
        ..
    } = held;
    let Deferred {
        postponed,
        open_rows,
    } = deferred.map_or_else(Deferred::default, |deferred| *deferred);
    for (value, dom, placeholder, id) in postponed {
        let checked = match check(cx, value, &dom) {
            Ok(checked) => checked,
            // An argument put last by `retrying` sees the types the later
            // arguments gave, so its error is the real one. An earlier
            // in-place error (an argument kept for after the expected
            // type) is kept only when both are can't-infers: then the
            // first names the unknown.
            Err(e) if !crate::undo::fatal(&e) => {
                if e.kind != Kind::CannotInfer
                    || first_error
                        .as_ref()
                        .is_none_or(|f| f.kind != Kind::CannotInfer)
                {
                    *first_error = None;
                }
                return Err(e);
            }
            Err(e) => return Err(e),
        };
        let evaluated = cx.eval(&checked)?;
        if !cx.unify(&evaluated, &placeholder)? {
            return Err(cx.mismatch(&placeholder, &evaluated));
        }
        // The types see the placeholder's solution, a value; the term gets
        // the lambda as it was checked. Reading the value back would write
        // out what its calls unfold to (`r.id == target` on `Text`, with
        // `r`'s type unknown until now, as `Text.decEqFrom … (List.decEq …)`
        // instead of the call `Text.decEq`, which extraction runs natively).
        term = fill_placeholder(&term, id, &checked).unwrap_or(term);
    }
    // Checked as they would have been in place: against the row the
    // other arguments settled (made to fit it by `compare`), or, if none
    // did, settling it as the empty one.
    for (value, dom, placeholder, id) in open_rows {
        if crate::trace::rows_on() {
            crate::trace::row_value(
                &cx.g(),
                cx.level(),
                "held pure argument checked now, against its row as settled (the empty row if nothing did)",
                &dom,
            );
        }
        let head = head_before_placeholder(&term, id).unwrap_or_else(|| term.clone());
        let checked = check_arg(cx, &head, value, &dom)?;
        let evaluated = cx.eval(&checked)?;
        if !cx.unify(&evaluated, &placeholder)? {
            return Err(cx.mismatch(&placeholder, &evaluated));
        }
        term = fill_placeholder(&term, id, &checked).unwrap_or(term);
    }
    // The application's end, before its type is compared with the type
    // expected of it: the checks queued while it was elaborated, and those
    // the values of the `let`s it uses left waiting, are resumed if they
    // can be (W1, scoped; D2014, D3819).
    cx.e.resume_adopting(cx, queued_from, &term)?;
    if !searches.is_empty() {
        let from = (queued_from, metas_from);
        check_searches_last(cx, (&mut term, &mut ty), searches, expecting.as_ref(), from)?;
    }
    if let (false, Some(expected)) = (after_expected.is_empty(), &expecting) {
        // The type as `fallback` will compare it: with no implicit
        // parameters left to insert (they'd be made again there).
        let implicit_next = matches!(
            force(&cx.g(), ty.clone())?,
            Value::Pi(_, Icit::Implicit | Icit::Auto, ..)
        );
        // Unknowns that only the arguments of a call can fix, as the
        // functions in `List.sumBy xs ?f` with its `Add` dictionary still
        // unknown, are solved from them if the plain comparison fails.
        // A comparison stuck only on a literal the queue still has to type
        // (`readsDone { first, second } _ …`, whose record waits for the
        // `Pair` the expected type names) holds what it can and waits for
        // the rest, so the unknowns it does fix reach the lambdas (SW-1406).
        // Last, a dictionary of this call whose type is unknown is chosen
        // from the expected type if exactly one instance makes them equal
        // (`unify_guessing_instance`): `(a + a != n)` has its instance's
        // method applied, so `decide ?d ?x ?y` can't be compared with it.
        if implicit_next
            || !(crate::undo::unify(cx, &ty, expected)?
                || crate::undo::unify_solving_arguments(cx, &ty, expected)?
                || crate::queue::compare_waiting(
                    cx,
                    &ty,
                    expected,
                    crate::queue::Failure::Mismatch,
                )?
                || crate::interfaces::unify_guessing_instance(
                    cx,
                    &ty,
                    expected,
                    &own_dictionaries(&term),
                )?
                || match &expecting_named {
                    Some(named) => crate::undo::unify_abstracting(cx, &ty, named)?,
                    None => false,
                })
        {
            return Err(match first_error.take() {
                // The earlier error is the lambda's, found in place; the
                // call's own type failing to match what is expected is the
                // other half of the story, so say so (SW-4355 blamed the
                // order of elaboration for it). Only a type mismatch has this
                // other half: an arithmetic failure or unknown name is not
                // made clearer by it. Nor is a type whose every part is an
                // unknown (`_ _`) worth printing. No length limit: the
                // continuation cases it is for print types of 140 and 250
                // characters, longer than the `decEq` type of the case it
                // is noise in, so length cannot tell them apart.
                Some(first) => {
                    if first.code == "E-TYPE-MISMATCH" && !crate::numbers::all_unknown(cx, &ty)? {
                        (*first).with_note(format!(
                            "the call's own type `{}` also does not match the expected type `{}`",
                            cx.show(&ty),
                            cx.show_expected(expected)
                        ))
                    } else {
                        *first
                    }
                }
                None => cx.mismatch(expected, &ty),
            });
        }
        // With the expected type compared, a lambda that still fails is
        // blamed against the goal as it now stands, not the in-place one.
        *first_error = None;
        for (value, dom, placeholder, id) in after_expected {
            let head = head_before_placeholder(&term, id).unwrap_or_else(|| term.clone());
            // Held arguments inside are held again, not put off
            // (`explicit_arg_failed`).
            let put_off = cx.e.decl.holds_put_off.replace(false);
            let first = failed_in_place
                .as_deref()
                .and_then(|f| f.iter().find(|(f, _)| *f == id));
            let fired = first.map(|(_, first)| {
                crate::retries::fire(crate::retries::Site::LambdaLate, Some(value.span()), first)
            });
            let checked = check_arg(cx, &head, value, &dom);
            cx.e.decl.holds_put_off.set(put_off);
            if let Some(fired) = fired {
                fired.outcome(&checked);
            }
            let checked = checked?;
            let evaluated = cx.eval(&checked)?;
            if !cx.unify(&evaluated, &placeholder)? {
                return Err(cx.mismatch(&placeholder, &evaluated));
            }
            term = fill_placeholder(&term, id, &checked).unwrap_or(term);
        }
    }
    let own = own_dictionaries(&term);
    Ok((term, found_dictionaries(cx, &own, ty)?))
}

/// Whether `value`, an argument, is a proof search that rule 1 of stage 7
/// checks after the rest of its application: `arithmetic`, `cases`, `algebra` or
/// `rewrite`, or the builtin `byComputing`, bracketed or not.
///
/// `byComputing` is a comparison, not a search, but checked early it chooses as a
/// search does: against a goal whose unknowns the call will fix, it can
/// only solve them by equating its sides, a guess (`Eq.cong (Call o) byComputing`
/// against `Call o f = Call o g` made `g` be `f`), and a goal computed
/// before a `_` was solved stays stuck (SW-1007).
fn proof_search(cx: &Ctx, value: &Expr) -> bool {
    match value {
        Expr::Omega { .. }
        | Expr::Cases { .. }
        | Expr::Facts(..)
        | Expr::Ring { .. }
        | Expr::Rewrite { .. } => true,
        Expr::Var(name) => name.text == "byComputing" && cx.lookup("byComputing").is_none(),
        Expr::Bracketed(inner, _) => proof_search(cx, inner),
        _ => false,
    }
}

/// An explicit argument held back: a placeholder in its place in `term`,
/// and `ty` the rest of the application's type with the placeholder for
/// it, of type `dom`. The placeholder's value and its unknown.
#[inline(never)]
fn hold_argument(
    cx: &mut Ctx,
    term: &mut Term,
    ty: &mut Value,
    dom: &Value,
    cod: &Closure,
) -> Result<(Value, usize)> {
    let meta = cx.fresh_meta_of(dom);
    let placeholder = cx.eval(&meta)?;
    *ty = cod.apply(&cx.g(), placeholder.clone())?;
    let id = match meta.spine().0 {
        Term::Meta(m) => *m,
        _ => unreachable!("a fresh metavariable is headed by one"),
    };
    *term = Term::app(term.clone(), meta);
    Ok((placeholder, id))
}

/// Rule 1 of stage 7 (docs/proposals/postponement.md): the proof searches
/// `searches` of the application `term` of type `ty`, held back by
/// `apply_args_postponing`, checked now that the other arguments are and
/// the application's own waiting checks have been resumed (W1). First, if
/// something is expected of the call and no implicit parameter is left to
/// insert, its type is compared with it, as the after-expected path does
/// (a failure is left for the call's own last comparison to report); then
/// the instances whose types are now known are found and W1 runs again;
/// then each search, in written order, against its goal read afresh, so a
/// call stuck on an unknown solved since computes.
///
/// Only the application's own instances are found here, those made since
/// it began (`metas_from`), as W1 resumes only its own checks (invariant
/// 3). One of a call around it may belong to a lambda whose literal still
/// waits for that call's W1 (`Eq.cong (x => x + 5) (f (Succ k) (arithmetic))`):
/// found now, the outer call's type would compute through it to a value
/// stuck on the literal's placeholder (`Succ (k + ?5)`), which isn't
/// computed again once the literal is filled, and so no longer matches
/// its expected type (`std/Float/Theory.sw`'s `unitsRoundNonpos`).
///
/// If instances were found, `ty` is read afresh too: a value computed while
/// a dictionary was unknown stays stuck on it (`Add.%add [Nat] ?d x y`), and
/// whoever reads the type next may not compute it again. A `rewrite` rule
/// does so only if settling its own checks found something
/// (`rewrite.rs`), which these instances, found here first, no longer are
/// (`examples/accept/scan-layout.sw`).
fn check_searches_last(
    cx: &mut Ctx,
    (term, ty): (&mut Term, &mut Value),
    searches: Vec<(&Expr, Value, Value, usize)>,
    expecting: Option<&Value>,
    (queued_from, metas_from): (usize, usize),
) -> Result<()> {
    if let Some(expected) = expecting {
        let implicit_next = matches!(
            force(&cx.g(), ty.clone())?,
            Value::Pi(_, Icit::Implicit | Icit::Auto, ..)
        );
        if !implicit_next
            && !(crate::undo::unify(cx, ty, expected)?
                || crate::undo::unify_solving_arguments(cx, ty, expected)?)
        {
            // A search's error names the spec, not an unknown, when only
            // another part of the call is wrong. Not if a type clashes: a
            // solution beside it may have the wrong type, and the search
            // would report on terms that can't exist.
            let mark = cx.e.attempt.mark();
            let clashes = crate::unify::unify_what_agrees(&cx.u(), cx.level(), ty, expected);
            if clashes.as_ref().map_or(true, |c| c.types) {
                cx.e.attempt.restore(mark);
            }
            clashes?;
        }
    }
    let own: Vec<usize> = (cx.e.attempt.obligations.borrow().iter())
        .filter_map(|ob| match ob.meta.spine().0 {
            Term::Meta(m) if *m >= metas_from => Some(*m),
            _ => None,
        })
        .collect();
    if !own.is_empty() && cx.e.solve_ready_instances_keeping(&[], Some(&own))? {
        *ty = cx.eval(&cx.quote_folded(ty)?)?;
    }
    cx.e.resume_application(queued_from)?;
    for (value, dom, placeholder, id) in searches {
        let dom = cx.eval(&cx.quote_folded(&dom)?)?;
        let head = head_before_placeholder(term, id).unwrap_or_else(|| term.clone());
        let checked = check_arg(cx, &head, value, &dom)?;
        let evaluated = cx.eval(&checked)?;
        if !cx.unify(&evaluated, &placeholder)? {
            return Err(cx.mismatch(&placeholder, &evaluated));
        }
        if let Some(filled) = fill_placeholder(term, id, &checked) {
            *term = filled;
        }
    }
    cx.e.resume_adopting(cx, queued_from, term)
}

/// Whether `expr` is a number literal or a list of numbers: what it is
/// depends on where it's used.
pub(crate) fn literal_value(expr: &Expr) -> bool {
    crate::numbers::any_literal(expr) || numbers_in_list(expr)
}

/// Whether `expr` is a list literal with a number literal in it: checked
/// against a list type whose element type isn't known yet, the number would
/// settle it as `Nat` before the arguments after it could say otherwise.
fn numbers_in_list(expr: &Expr) -> bool {
    matches!(expr, Expr::List(..)) && crate::numbers::has_number(expr)
}

/// `term`, an application, with its argument that is the metavariable `id`
/// (applied to the variables in scope) replaced by `with`; `None` if it has
/// no such argument.
/// The application `term` up to the argument that is placeholder `id`
/// ([`fill_placeholder`]): the head that argument is passed to.
fn head_before_placeholder(term: &Term, id: usize) -> Option<Term> {
    match term {
        Term::Loc(_, t) => head_before_placeholder(t, id),
        Term::App(f, a, _) => {
            if matches!(a.strip_loc().spine().0, Term::Meta(m) if *m == id) {
                return Some((**f).clone());
            }
            head_before_placeholder(f, id)
        }
        _ => None,
    }
}

fn fill_placeholder(term: &Term, id: usize, with: &Term) -> Option<Term> {
    match term {
        Term::Loc(span, t) => fill_placeholder(t, id, with).map(|t| Term::Loc(*span, Rc::new(t))),
        Term::App(f, a, icit) => {
            if matches!(a.strip_loc().spine().0, Term::Meta(m) if *m == id) {
                return Some(Term::App(f.clone(), Rc::new(with.clone()), *icit));
            }
            fill_placeholder(f, id, with).map(|f| Term::App(Rc::new(f), a.clone(), *icit))
        }
        _ => None,
    }
}

/// The unknowns an application `term` has as `auto` arguments: its own
/// dictionaries (and proofs), not those of the applications in its
/// arguments.
pub(crate) fn own_dictionaries(mut term: &Term) -> Vec<usize> {
    let mut out = Vec::new();
    loop {
        match term {
            Term::Loc(_, t) => term = t,
            Term::App(f, a, icit) => {
                if *icit == Icit::Auto
                    && let Term::Meta(m) = a.strip_loc().spine().0
                {
                    out.push(*m);
                }
                term = f;
            }
            _ => return out,
        }
    }
}

/// After an application with the dictionary obligations `own`, of type `ty`:
/// one whose type its arguments have fixed (`List.sumBy f xs` once
/// `f` is checked) is found now, so the result type computes (its `+` isn't
/// stuck on the dictionary) wherever it's compared next, and `ty` is
/// computed again if it is an equation stuck on one. What's found depends only on the
/// type, so finding it earlier can't change it, unless unification could
/// still solve it (an argument of a type in the result, `Tree k [ord :=
/// ?d]`): those are left (docs/proposals/interfaces.md, "As built (stage
/// 5)").
pub(crate) fn found_dictionaries(cx: &mut Ctx, own: &[usize], ty: Value) -> Result<Value> {
    if own.is_empty() || cx.e.tables.interfaces.is_empty() {
        return Ok(ty);
    }
    Ok(crate::interfaces::find_ready_dictionaries(cx, &ty, Some(own))?.unwrap_or(ty))
}

/// Checks an explicit argument of `head` against its parameter type `dom`.
fn check_arg(cx: &mut Ctx, head: &Term, value: &Expr, dom: &Value) -> Result<Term> {
    let expected = crate::reading::domain_as_written(cx, head, dom)?;
    // A `?` as the argument shows the parameter's type as written
    // (`0 < 1`, not `True = True`), where that is the goal.
    let written = match value {
        Expr::Goal(span) => parameter_statement(cx, head, *span),
        _ => None,
    };
    let saved = std::mem::replace(&mut cx.statement, written.map(Rc::new));
    let saved_arms = std::mem::replace(&mut cx.statement_arms, false);
    let result = crate::queue::framed(
        cx,
        |cx| check(cx, value, &expected),
        |_| ArgFrame {
            head: head.clone(),
            value: value.clone(),
            dom: dom.clone(),
        },
    );
    cx.statement = saved;
    cx.statement_arms = saved_arms;
    result
}

/// The next explicit parameter's type of `head` as `head`'s type writes it,
/// as the statement a `?` at `at` is checked against ([`Ctx::statement`]).
/// Only where the variables it mentions are the ones in scope here.
fn parameter_statement(cx: &Ctx, head: &Term, at: Span) -> Option<Statement> {
    let (ty, env) = crate::dot::written_type_term(cx, head).ok()?.or_else(|| {
        // The type of a variable the statement's lambda bound.
        let Term::Var(ix) = head.strip_loc() else {
            return None;
        };
        let level = cx.level().checked_sub(1 + ix)?;
        let (_, ty) = cx.statement_params.iter().find(|(l, _)| *l == level)?;
        Some((ty.clone(), cx.env[..level].to_vec()))
    })?;
    let Term::Pi(_, Icit::Explicit, dom, _, _) = ty.strip_loc() else {
        return None;
    };
    let g = cx.g();
    let same_scope = env.len() <= cx.level()
        && env
            .iter()
            .zip(&cx.env)
            .all(|(a, b)| stitchwort_core::value::conv(&g, cx.level(), a, b).unwrap_or(false));
    same_scope.then(|| Statement {
        term: dom.clone(),
        level: env.len(),
        at,
        outer: None,
    })
}

/// An explicit argument, as an error frame (D2091): the callback notes of
/// [`check_arg`], also for a check inside it that waits and fails later.
struct ArgFrame {
    head: Term,
    value: Expr,
    dom: Value,
}

impl crate::queue::ErrorFrame for ArgFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        let (head, value, dom) = (&self.head, &self.value, &self.dom);
        match e.code {
            "E-PARTIAL-ESCAPE" => partial_callback(cx, head, value, dom).unwrap_or(e),
            "E-TYPE-MISMATCH" => {
                let e = local_signature(cx, head, e);
                total_callback_note(cx, head, value, dom, e)
            }
            "E-PARTIAL" => {
                let e = total_rows_note(cx, head, e);
                total_lambda_note(cx, head, value, dom, e)
            }
            _ => e,
        }
    }
}

/// `play start ()` is `(play start) ()`: when the argument that doesn't fit is
/// a name of a function from `()` and a `()` follows it, the call was meant to be
/// the argument (`play (start ())`).
#[inline(never)]
fn unit_call_hint(
    cx: &Ctx,
    head: &Term,
    value: &Expr,
    dom: &Value,
    next_is_unit: bool,
    e: Diagnostic,
) -> Diagnostic {
    let (Expr::Var(arg), true, "E-TYPE-MISMATCH") = (value, next_is_unit, e.code) else {
        return e;
    };
    if matches!(force(&cx.g(), dom.clone()), Ok(Value::Pi(..))) {
        return e;
    }
    match called_name(cx, head) {
        Some(function) => e.with_note(unit_call_note(&function, &arg.text)),
        None => e,
    }
}

/// `apply start ()`, where `apply` takes a function and `start` is one: the
/// call to `apply` isn't a function, so the `()` was meant for `start`
/// (`apply (start ())`).
#[inline(never)]
fn not_a_function_hint(
    cx: &Ctx,
    head: &Term,
    previous_function_name: Option<&AstName>,
    value: &Expr,
    named_head: bool,
    e: Diagnostic,
) -> Result<Diagnostic> {
    // `twice start ()` is a call missing its brackets, not one argument too
    // many: keep its hint.
    if let (Some(arg), Expr::Unit(_), "E-NOT-A-FUNCTION") = (previous_function_name, value, e.code)
        && let Some(function) = called_name(cx, head)
    {
        return Ok(e.with_note(unit_call_note(&function, &arg.text)));
    }
    let negative = negative_argument_note(value);
    // A named function given more explicit arguments than it takes: say so,
    // and label the first one that doesn't fit. Only a call written with the
    // name itself counts: a dot call may pass arguments to a function of its
    // own (`h.read x m` is not `Iff.forward` given three).
    if named_head
        && e.code == "E-NOT-A-FUNCTION"
        && let Some((name, wanted)) = head_function_arity(cx, head)?
    {
        let given = explicit_arguments(head) + 1;
        if given > wanted {
            let mut e = e;
            let plural = if wanted == 1 { "argument" } else { "arguments" };
            e.message = format!("`{name}` takes {wanted} {plural}, but is given {given}");
            let label = "this argument is extra";
            match e.labels.first_mut() {
                Some(first) => {
                    first.span = value.span();
                    first.message = label.into();
                }
                None => e = e.with_label(value.span(), label),
            }
            // A failure finding the note keeps the error as it was.
            if let Ok(Some(note)) = unfolded_function_note(cx, head) {
                e = e.with_note(note);
            }
            return Ok(match negative {
                Some(note) => e.with_note(note),
                None => e,
            });
        }
    }
    Ok(match negative {
        Some(note) if e.code == "E-NOT-A-FUNCTION" => e.with_note(note),
        _ => e,
    })
}

/// The note naming the definition whose unfolding gave `head` its function
/// type, for an application of too many arguments: the type as written is a
/// call of one (`Pred`), which unfolds to a function type.
fn unfolded_function_note(cx: &Ctx, head: &Term) -> Result<Option<String>> {
    let g = cx.g();
    let (written, env) = match head.spine().0.strip_loc() {
        Term::Def(id) => (Rc::new(g.def(*id).ty().clone()), Vec::new()),
        Term::Var(ix) => {
            let level = cx.level() - 1 - ix;
            let Some((written, env)) = crate::dot::written_at(cx, level) else {
                return Ok(None);
            };
            (written, env)
        }
        _ => return Ok(None),
    };
    let Term::Def(_) = written.spine().0.strip_loc() else {
        return Ok(None);
    };
    let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &written);
    let unfolded = force(&g, eval(&g, &env, &written)?)?;
    let Some(wanted) = explicit_parameter_count(cx, &unfolded)? else {
        return Ok(None);
    };
    let takes = match wanted {
        0 => "takes no arguments".to_string(),
        1 => "takes 1 argument".to_string(),
        n => format!("takes {n} arguments"),
    };
    Ok(Some(format!(
        "`{shown}` unfolds to `{}`, which {takes}",
        cx.show(&unfolded)
    )))
}

/// The name and number of explicit parameters of the definition or local
/// variable `head` calls, if its type is a function type.
fn head_function_arity(cx: &Ctx, head: &Term) -> Result<Option<(String, usize)>> {
    let (head, _) = head.spine();
    let (name, ty) = match head {
        Term::Def(id) => (
            cx.g().def(*id).name().to_string(),
            kernel::def_ty(&cx.g(), *id)?,
        ),
        Term::Var(ix) => {
            let level = cx.level() - 1 - ix;
            (cx.names[level].to_string(), cx.types[level].clone())
        }
        _ => return Ok(None),
    };
    let Some(wanted) = explicit_parameter_count(cx, &ty)? else {
        return Ok(None);
    };
    Ok(Some((name, wanted)))
}

/// How many explicit parameters a function type `ty` has, or `None` if it
/// isn't a function type at all.
fn explicit_parameter_count(cx: &Ctx, ty: &Value) -> Result<Option<usize>> {
    let g = cx.g();
    let mut ty = ty.clone();
    let mut level = cx.level();
    let mut wanted = 0;
    let mut function = false;
    loop {
        match force(&g, ty)? {
            Value::Pi(_, icit, _, cod, _) => {
                function = true;
                if icit == Icit::Explicit {
                    wanted += 1;
                }
                ty = cod.apply(&g, Value::var(level))?;
                level += 1;
            }
            _ => return Ok(function.then_some(wanted)),
        }
    }
}

/// How many explicit arguments `term` gives: only those count, not the
/// implicit ones inserted for it.
fn explicit_arguments(term: &Term) -> usize {
    let mut term = term.strip_loc();
    let mut given = 0;
    while let Term::App(f, _, icit) = term {
        if *icit == Icit::Explicit {
            given += 1;
        }
        term = f.strip_loc();
    }
    given
}

/// The note for an unbracketed negative argument, `n -1`, where the function
/// it's given to isn't one (D1467). The elaborator has no source text, so it
/// names the argument, not the head.
pub(crate) fn negative_argument_note(arg: &Expr) -> Option<String> {
    let Expr::Neg(inner, _, NegForm::Argument) = arg else {
        return None;
    };
    fn text(e: &Expr) -> Option<String> {
        match e {
            Expr::Num(n, _) => Some(n.to_string()),
            Expr::Float(t, _) => Some(t.clone()),
            Expr::Var(n) => Some(n.text.clone()),
            Expr::Field(e, n, _) => Some(format!("{}.{}", text(e)?, n.text)),
            _ => None,
        }
    }
    let shown = match text(inner) {
        Some(t) => format!("`-{t}`"),
        None => "this `-`".to_string(),
    };
    Some(format!(
        "{shown} here is a negative argument (a space before the `-`, none after it); to \
         subtract, put a space after the `-` as well"
    ))
}

/// The name of the definition or local variable an application calls.
fn called_name(cx: &Ctx, head: &Term) -> Option<String> {
    match head.spine().0.strip_loc() {
        Term::Def(id) => Some(cx.g().def(*id).name().to_string()),
        Term::Var(ix) => Some(cx.names[cx.level() - 1 - ix].to_string()),
        _ => None,
    }
}

/// The note suggesting `function (arg ())` for `function arg ()`.
pub(crate) fn unit_call_note(function: &str, arg: &str) -> String {
    format!(
        "did you mean `{function} ({arg} ())`? Without brackets, `{function} {arg} ()` passes `{arg}` itself to `{function}` and then applies the result to `()`"
    )
}

/// When the function given a partial argument was checked with its
/// row variables total, because its body needs them total (D1215,
/// docs/proposals/partial-stage-3.md §2.2): why it can't take a partial
/// callback, where its signature alone suggests it could.
fn total_rows_note(cx: &Ctx, head: &Term, e: Diagnostic) -> Diagnostic {
    let Term::Def(id) = head.spine().0.strip_loc() else {
        return e;
    };
    let Some(at) = cx.e.tables.total_rows.get(id).copied() else {
        return e;
    };
    let name = cx.g().def(*id).name().to_string();
    e.with_label(
        at,
        format!("`{name}`'s body needs its row to be total here"),
    )
    .with_note(format!(
        "`{name}` takes only total callbacks: its body puts a callback where only total code \
         can go (a field of a data type, say), so its row variable stands for total rows only"
    ))
}

/// When the function with a wrong argument is a local definition, its whole
/// signature: its leading parameters are the variables it uses, in the order
/// they are written (D228), which nobody could guess from the call.
fn local_signature(cx: &Ctx, head: &Term, e: Diagnostic) -> Diagnostic {
    if let Term::Def(id) = head.spine().0 {
        let def = cx.g().def(*id);
        if cx.e.tables.helper_keys.contains_key(def.name().as_ref()) {
            // The telescope with its parameters' names, as a signature.
            let g = cx.g();
            let mut names: Vec<Name> = Vec::new();
            let mut shown = Vec::new();
            let mut ty = def.ty().strip_loc();
            while let Term::Pi(x, icit, dom, cod, _) = ty {
                let dom = pretty::term_for_message_in(&g, cx.e, &names, dom);
                shown.push(match (&**x, icit) {
                    ("" | "_", Icit::Explicit) => dom,
                    (x, Icit::Explicit) => format!("({x}: {dom})"),
                    (x, _) => format!("[{x}: {dom}]"),
                });
                names.push(x.clone());
                ty = cod.strip_loc();
            }
            shown.push(pretty::term_for_message_in(&g, cx.e, &names, ty));
            return e.with_note(format!(
                "`{}` is a local definition with the signature `{}`; its leading parameters \
                 are the variables it uses, in the order they are written (the header's \
                 parameters, then the arm's pattern variables from left to right)",
                def.name(),
                shown.join(" -> ")
            ));
        }
    }
    e
}

/// Binds `ty`'s parameters and calls `result` on what the function returns,
/// swallowing errors (these only shape notes). `false` when `ty` is not a
/// function type.
fn result_after_parameters(
    cx: &mut Ctx,
    ty: &Value,
    result: impl FnOnce(&mut Ctx, &Value) -> Result<bool>,
) -> bool {
    let g = cx.g();
    let mark = cx.mark();
    let outcome = (|| -> Result<bool> {
        let mut ty = force(&g, ty.clone())?;
        if !matches!(ty, Value::Pi(..)) {
            return Ok(false);
        }
        while let Value::Pi(x, _, d, c, _) = ty {
            cx.bind_hidden(x, (*d).clone());
            let v = cx.last_var();
            ty = force(&g, c.apply(&g, v)?)?;
        }
        result(cx, &ty)
    })();
    cx.reset(mark);
    outcome.unwrap_or(false)
}

/// Whether the function type `dom` ends in a result that must finish: not a
/// computation at all, or one in a total row with no divergence index (a
/// bare `{e}` has one, and may be partial).
fn expects_total_result(cx: &mut Ctx, dom: &Value) -> bool {
    result_after_parameters(cx, dom, |cx, ty| {
        Ok(match crate::effects::comp_parts(cx, ty)? {
            Some((row, _)) => !row.partial && row.div.is_none(),
            None => true,
        })
    })
}

/// Whether the function type `dom` ends in a `Delay` over signatures that
/// aren't a row of abilities (`Effect.pfix`'s `Delay (Plus (Rec req) op) …`):
/// the callback builds that computation as a value, so it must finish.
fn builds_delay_value(cx: &mut Ctx, dom: &Value) -> bool {
    let Some(delay) = cx.g().env.builtins().primitive_id(Primitive::Delay) else {
        return false;
    };
    result_after_parameters(cx, dom, |cx, ty| {
        Ok(matches!(ty, Value::Neutral(Head::Def(d), _) if *d == delay)
            && crate::effects::comp_parts(cx, ty)?.is_none())
    })
}

/// Whether `ty` is a function type whose result is a partial computation.
fn gives_partial_result(cx: &mut Ctx, ty: &Value) -> bool {
    result_after_parameters(cx, ty, |cx, ty| {
        Ok(matches!(
            crate::effects::comp_parts(cx, ty)?,
            Some((row, _)) if row.partial
        ))
    })
}

/// The helper a callback is passed to, as the user wrote it, and whether it
/// is in std.
fn helper_name(cx: &Ctx, head: &Term) -> Option<(String, bool)> {
    match head.spine().0 {
        Term::Def(id) => {
            let def = cx.g().def(*id);
            Some((def.name().to_string(), def.path().starts_with("Std.")))
        }
        _ => None,
    }
}

/// Why `helper`, a std function, refuses a partial callback, from its
/// callback's type `param` (shown): with no row there, or a fixed one, the
/// callback must finish. The std functions whose callbacks may be partial
/// say so with a row variable (`a → {e} Bool`), and those take one.
fn std_callback_note(helper: &str, param: &str) -> String {
    let why = if param.contains('}') {
        "whose row is fixed"
    } else {
        "which has no `{e}`"
    };
    format!(
        "`{helper}` doesn't take partial callbacks: its callback has the type `{param}`, \
         {why}, so it must finish"
    )
}

/// A partial function given where the parameter's callback type must finish
/// (`List.sortBy xs partialComparison`): a plain type mismatch, so say why.
fn total_callback_note(
    cx: &mut Ctx,
    head: &Term,
    arg: &Expr,
    dom: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let Expr::Var(name) = arg else {
        return e;
    };
    let Some((helper, in_std)) = helper_name(cx, head) else {
        return e;
    };
    if !expects_total_result(cx, dom) {
        return e;
    }
    let mark = cx.mark();
    let found = infer(cx, arg).map(|(_, ty)| ty);
    let partial = match &found {
        Ok(ty) => gives_partial_result(cx, ty),
        Err(_) => false,
    };
    cx.reset(mark);
    if !partial {
        return e;
    }
    let param = cx.show(dom);
    let note = if in_std {
        format!(
            "{}, and `{}` is partial",
            std_callback_note(&helper, &param),
            name.text
        )
    } else {
        format!(
            "`{helper}`'s parameter has the type `{param}`, which must finish, and `{}` is \
             partial",
            name.text
        )
    };
    e.with_note(note)
}

/// A callback written as a lambda, given where the callback type must
/// finish, and whose body is partial: the enclosing function's type isn't
/// the one to change.
fn total_lambda_note(
    cx: &mut Ctx,
    head: &Term,
    arg: &Expr,
    dom: &Value,
    mut e: Diagnostic,
) -> Diagnostic {
    if !matches!(arg, Expr::Lam(..) | Expr::TypedLam(..)) {
        return e;
    }
    let Some((helper, in_std)) = helper_name(cx, head) else {
        return e;
    };
    if !expects_total_result(cx, dom) {
        return e;
    }
    if builds_delay_value(cx, dom) {
        e.notes.clear();
        return e.with_note(format!(
            "`{helper}`'s callback builds a partial computation and returns it as a value: \
             building it must finish, so the callback can't run anything that might not"
        ));
    }
    if matches!(crate::interfaces::has_unsolved(cx, dom), Ok(true)) {
        return e;
    }
    let param = cx.show(dom);
    e.notes.clear();
    e.with_note(if in_std {
        std_callback_note(&helper, &param)
    } else {
        format!(
            "`{helper}`'s parameter has the type `{param}`, which must finish, so its callback \
             can't run anything partial"
        )
    })
}

/// Whether `ty` is a function type whose parameter's type isn't known yet:
/// a lambda checked against it couldn't use its parameter.
/// Whether the parameters after a postponed lambda, `rest` (the type of the
/// application so far), have types that don't mention it, except where the
/// argument given is a lambda too (which is then postponed with it, as in
/// `List.sortBySorted (a b => …) (a b => …) xs`). The result type may mention
/// it: it holds the placeholder, which the lambda then solves.
fn only_lambdas_depend_on_it(rest: &Term, args: &[Arg]) -> bool {
    let mut explicit = args
        .iter()
        .filter(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_)));
    let mut ty = rest;
    let mut under = 0;
    while let Term::Pi(_, icit, dom, cod, _) = ty.strip_loc() {
        let arg = (*icit == Icit::Explicit).then(|| explicit.next()).flatten();
        if dom.mentions(under) && !matches!(arg, Some(Arg::Explicit(Expr::Lam(..)))) {
            return false;
        }
        ty = cod;
        under += 1;
    }
    true
}

/// The domain and codomain of `ty`, a function type with an explicit
/// parameter (made one, if it's unknown).
pub(crate) fn function_parts(cx: &mut Ctx, ty: &Value) -> Result<(Value, Closure)> {
    let mut ty = ty.clone();
    loop {
        return match force(&cx.g(), ty.clone())? {
            Value::Pi(_, Icit::Explicit, dom, cod, _) => Ok(((*dom).clone(), cod)),
            Value::Neutral(Head::Meta(_), _) => {
                // Unknown type: it must be a function type.
                let dom = cx.fresh_meta();
                let dom = cx.eval(&dom)?;
                let mark = cx.mark();
                cx.bind_hidden("x".into(), dom.clone());
                let cod = cx.fresh_meta();
                cx.reset(mark);
                let cod = Closure {
                    env: cx.env.as_slice().into(),
                    body: Rc::new(cod),
                };
                let pi = Value::Pi(
                    "x".into(),
                    Icit::Explicit,
                    Rc::new(dom.clone()).into(),
                    cod.clone(),
                    ProofMark::Unknown,
                );
                if !cx.unify(&ty, &pi)? {
                    return Err(cx.mismatch(&pi, &ty));
                }
                Ok((dom, cod))
            }
            // A call's result in a row nothing has settled, as
            // `[double, succ].foldRight id (g f => x => g (f x))` gives with the
            // lambda pure: given an argument, it is a function, which a
            // computation isn't, so the row is the empty one (SW-5451).
            other if let Some(value) = effects::unknown_bare_value(cx, &other)? => {
                effects::settle_empty(cx, &other)?;
                ty = value;
                continue;
            }
            other => {
                let error = cx.error(
                    "E-NOT-A-FUNCTION",
                    "this isn't a function",
                    format!(
                        "it's applied to an argument, but its type is `{}`",
                        cx.show(&other)
                    ),
                );
                Err(match crate::reading::applied_fact_note(cx, &other)? {
                    Some(note) => error.with_note(note),
                    None => match crate::reading::cons_step_note(cx, &other)? {
                        Some(note) => error.with_note(note),
                        None => error,
                    },
                })
            }
        };
    }
}

/// `x |> f` or `x.f`, where `x`'s type isn't what `f` takes first.
pub(crate) fn piped_mismatch(cx: &Ctx, piped: &Piped, dom: &Value) -> Diagnostic {
    let dot = match piped.origin {
        PipeOrigin::Made(site) => return site(cx, piped, dom),
        PipeOrigin::Dot => true,
        PipeOrigin::Pipe => false,
    };
    let (message, how, before) = if dot {
        (
            "the value before `.` doesn't fit the function",
            "dot notation",
            "`.`",
        )
    } else {
        (
            "the value piped in doesn't fit the function",
            "`|>`",
            "`|>`",
        )
    };
    Diagnostic::error("E-TYPE-MISMATCH", message).with_label(
        piped.span,
        format!(
            "{how} passes the value as the first argument, which takes `{}`, but the value \
             before {before} has type `{}`",
            cx.show(dom),
            cx.show(&piped.ty)
        ),
    )
}

/// A recursive call of the partial group being described, passed as `arg`
/// to `head`, whose parameter of type `dom` is a function with a fixed row:
/// nothing in `head` can answer its requests (docs/proposals/partial.md
/// §7.3.4).
fn partial_callback(cx: &Ctx, head: &Term, arg: &Expr, dom: &Value) -> Option<Diagnostic> {
    if !matches!(force(&cx.g(), dom.clone()), Ok(Value::Pi(..))) {
        return None;
    }
    let (helper, in_std) = match head.spine().0 {
        Term::Def(id) => {
            let def = cx.g().def(*id);
            (def.name().to_string(), def.path().starts_with("Std."))
        }
        Term::Var(ix) => (cx.names[cx.level() - 1 - ix].to_string(), false),
        _ => return None,
    };
    let members = cx.e.decl.recursion.as_ref()?.names.clone();
    let shown = |n: &String| format!("`{n}`");
    let what = match arg {
        Expr::Var(name) if !name.text.starts_with('%') => format!("`{}`", name.text),
        _ => "this".to_string(),
    };
    let param = cx.show(dom);
    // A row that is already open (`| e`), or whose type isn't solved yet,
    // is not one a signature edit can fix: the row variable stands for total
    // rows only.
    let open = in_std
        || matches!(crate::interfaces::has_unsolved(cx, dom), Ok(true))
        || param.contains('|');
    let mut diagnostic = Diagnostic::error(
        "E-PARTIAL-CALLBACK",
        format!("{what} can't be passed to `{helper}` here"),
    )
    .with_label(
        arg.span(),
        format!(
            "{what} calls {}, so as a value it makes requests that only {}'s own \
             definition can answer",
            members.iter().map(shown).collect::<Vec<_>>().join(", "),
            shown(&members[0]),
        ),
    );
    if in_std {
        diagnostic = diagnostic.with_note(std_callback_note(&helper, &param));
    } else if open {
        diagnostic = diagnostic.with_note(format!(
            "`{helper}`'s parameter has the type `{param}`, whose row variable stands only for \
             total rows here: `{helper}`'s body needs it total, or it's an argument of a data \
             type, so changing `{helper}`'s signature won't help"
        ));
    } else if !param.contains('}') {
        diagnostic = diagnostic.with_note(format!(
            "`{helper}`'s parameter has the type `{param}`, which must finish: give it a \
             `{{Partial | e}}` result and add `| e` to `{helper}`'s own row too"
        ));
    } else {
        // The parameter's type with a row variable added to its last row.
        let suggested = match param.rfind('}') {
            Some(i) => format!("{} | e{}", &param[..i], &param[i..]),
            None => param.clone(),
        };
        diagnostic = diagnostic
            .with_note(format!(
                "`{helper}`'s parameter has the type `{param}`, whose row is fixed"
            ))
            .with_note(format!(
                "make `{helper}` polymorphic in the rest of the row: give the parameter the type \
                 `{suggested}`, and add `| e` to `{helper}`'s own row too"
            ));
    }
    Some(diagnostic)
}

/// Applies `term` to a fresh metavariable for each leading implicit or auto
/// parameter. An auto argument is also recorded as an obligation, to be proved
/// once the declaration has been elaborated (see `auto.rs`).
///
/// A lambda written with an implicit or auto parameter, `[a: Type] => …`,
/// is left as it is: it was written to take that parameter, so it isn't
/// applied to an unknown in its place (as in Agda; the elaboration-zoo's
/// `insert`). An application still applies it ([`insert_with`]).
pub fn insert(cx: &mut Ctx, term: Term, ty: Value) -> Result<(Term, Value)> {
    if binder_lambda(&term) {
        return Ok((term, ty));
    }
    insert_with(cx, term, ty, &mut Supply::new())
}

/// Whether `term` is what [`infer`] makes of a lambda with an implicit or
/// auto parameter: the lambda straight inside its annotation. Elsewhere a
/// lambda in an annotation comes from [`check`], which wraps it in a
/// location first.
fn binder_lambda(term: &Term) -> bool {
    matches!(
        term.strip_loc(),
        Term::Ann(lam, _) if matches!(&**lam, Term::Lam(_, icit, _, _) if icit.is_implicit())
    )
}

/// The kind of function a lambda parameter's mode makes.
pub(crate) fn mode_icit(mode: Mode) -> Icit {
    match mode {
        Mode::Explicit => Icit::Explicit,
        Mode::Implicit => Icit::Implicit,
        Mode::Auto => Icit::Auto,
    }
}

/// [`insert`], taking implicit arguments from `supply` first.
fn insert_with(
    cx: &mut Ctx,
    mut term: Term,
    mut ty: Value,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    while let Value::Pi(x, icit, dom, cod, _) = force(&cx.g(), ty.clone())?
        && icit.is_implicit()
    {
        let call = call_name(cx, &term);
        let meta = supplied_arg(cx, icit, &dom, supply, call);
        note_origin(cx, &meta, &x, &term, Some((icit, &dom)));
        let meta = crate::lift::auto_proof_arg(cx, icit, meta, &dom)?;
        let value = cx.eval(&meta)?;
        term = Term::app_icit(term, meta, icit);
        ty = cod.apply(&cx.g(), value)?;
    }
    Ok((term, ty))
}

/// Whether `ty` is an interface applied to its type.
fn is_interface_type(cx: &Ctx, ty: &Value) -> bool {
    matches!(force(&cx.g(), ty.clone()), Ok(Value::Data(i, _)) if cx.e.is_interface(i))
}

/// Records that unknown `meta` is parameter `param` of the call `callee`
/// (a call, or a name applied to arguments so far), for messages that
/// print it as `?N` ([`stitchwort_core::globals::Meta::origin`]). The first
/// recorded origin stays.
pub(crate) fn note_origin(
    cx: &Ctx,
    meta: &Term,
    param: &Name,
    callee: &Term,
    implicit_ty: Option<(Icit, &Value)>,
) {
    let Term::Meta(m) = meta.spine().0 else {
        return;
    };
    if cx.metas().meta_origin(*m).is_some() {
        return;
    }
    let owner = match callee.spine().0 {
        Term::Def(id) => format!("`{}`'s", cx.g().def(*id).name()),
        _ => "this call's".to_string(),
    };
    let origin = match implicit_ty {
        None => format!("{owner} `_` for `{param}`, not worked out"),
        // A plain implicit is solved only by unification; a dictionary
        // that nothing in the call fixes needs `auto` to be searched for.
        Some((Icit::Implicit, dom)) if is_interface_type(cx, dom) => format!(
            "{owner} implicit `{param}`, not worked out. Its type is an interface, but a plain implicit parameter is never searched for an instance: declare it `[auto {param}: …]` to have the instance found, or give it with `[{param} := …]`"
        ),
        Some(_) => {
            format!("{owner} implicit `{param}`, not worked out; give it with `[{param} := …]`")
        }
    };
    if let Some((_, dom)) = implicit_ty
        && is_interface_type(cx, dom)
    {
        cx.metas().set_meta_instance(*m, dom.clone());
    }
    cx.metas().set_meta_origin(
        *m,
        param.to_string().into(),
        origin.into(),
        meta.spine().1.len(),
    );
}

/// For a proof written `_` as the argument for `param` of the call
/// `callee`, whose type is `dom`: which parameter it is, and what it
/// proves, for the report if nothing fills it in (`Parse.readsThen`'s
/// `readsFirst`, a `Parse.ReadsIn …`). Unlike [`note_origin`], it looks
/// through the place (`Loc`) a written `_` arrives in: other `_`s so
/// wrapped keep the report's own note on how to give one.
fn note_proof_hole_origin(cx: &Ctx, hole: &Term, param: &Name, callee: &Term, dom: &Value) {
    let hole = hole.strip_loc();
    let Term::Meta(m) = hole.spine().0 else {
        return;
    };
    if !cx.e.attempt.proof_holes.borrow().contains(m) || cx.metas().meta_origin(*m).is_some() {
        return;
    }
    let owner = match callee.spine().0 {
        Term::Def(id) => format!("`{}`'s", cx.g().def(*id).name()),
        _ => "this call's".to_string(),
    };
    // A statement too long for a note's line is left to `?`.
    let shown = cx.show(dom);
    let origin = if shown.chars().count() <= 80 {
        format!("{owner} `_` for `{param}`, a proof of `{shown}`, not worked out")
    } else {
        format!("{owner} `_` for `{param}`, a proof, not worked out")
    };
    cx.metas().set_meta_origin(
        *m,
        param.to_string().into(),
        origin.into(),
        hole.spine().1.len(),
    );
}

pub(crate) fn implicit_arg(cx: &mut Ctx, icit: Icit, ty: &Value) -> Term {
    implicit_arg_for_call(cx, icit, ty, None)
}

/// [`implicit_arg`] for the proof field `field`, left out of a record
/// literal, named in a message if its automatic proof fails.
pub(crate) fn proof_field_arg(cx: &mut Ctx, field: &str, ty: &Value) -> Term {
    implicit_arg_in_tree(
        cx,
        Icit::Auto,
        ty,
        Some(crate::auto::Wanted::Field(field.to_string())),
        None,
    )
}

/// [`implicit_arg`] for an automatic argument that belongs to the step
/// budget of the obligation `tree` (a prerequisite of an instance being
/// applied), not to a budget of its own.
pub(crate) fn prerequisite_arg(cx: &mut Ctx, ty: &Value, tree: usize) -> Term {
    implicit_arg_in_tree(cx, Icit::Auto, ty, None, Some(tree))
}

/// [`implicit_arg`] for an argument of the call `call`, named in a message
/// if its automatic proof fails.
pub(crate) fn implicit_arg_for_call(
    cx: &mut Ctx,
    icit: Icit,
    ty: &Value,
    call: Option<String>,
) -> Term {
    implicit_arg_in_tree(cx, icit, ty, call.map(crate::auto::Wanted::Call), None)
}

fn implicit_arg_in_tree(
    cx: &mut Ctx,
    icit: Icit,
    ty: &Value,
    call: Option<crate::auto::Wanted>,
    budget_tree: Option<usize>,
) -> Term {
    let meta = cx.fresh_meta_of(ty);
    crate::rows::note_row_meta(cx, ty, &meta);
    if icit == Icit::Auto {
        let tree = match meta.spine().0 {
            Term::Meta(m) => *m,
            _ => unreachable!("a fresh metavariable"),
        };
        if let Some(ignorable) = ignorable_arguments(cx, ty) {
            cx.metas().set_meta_ignorable(tree, ignorable);
        }
        cx.e.attempt
            .obligations
            .borrow_mut()
            .push(crate::auto::Obligation {
                env: cx.env.0.clone(),
                types: cx.types.0.clone(),
                names: cx.names.0.clone(),
                written: cx.written.0.clone(),
                scope: cx.scope.0.clone(),
                goal: ty.clone(),
                meta: meta.clone(),
                span: cx.span,
                tree: budget_tree.unwrap_or(tree),
                call,
                note: None,
            });
    }
    meta
}

/// The unknowns made while checking a lambda's parameter type (`Box`'s
/// type argument in `(a: Box) (b: Box) => …`), from `metas_from` on: each
/// may be solved ignoring a variable it's applied to that neither its type
/// nor another variable's type mentions, where that argument isn't a
/// variable (`Meta::ignorable`). The unknown in `b`'s type is applied to
/// `a`; once the lambda is applied to `[1]` and `[True]`, `?t [1] = Bool`
/// has no solution of the usual pattern form, but `_ => Bool` is one, and
/// nothing written in `b`'s type asks for more (SW-3890). An unknown whose
/// type isn't recorded, or that was made under binders of the annotation's
/// own, is left alone.
fn annotation_metas_may_ignore(cx: &Ctx, metas_from: usize) {
    let made: Vec<(usize, Value, usize)> = cx.metas().metas.borrow()[metas_from..]
        .iter()
        .enumerate()
        .filter(|(_, meta)| meta.solution.is_none() && meta.ignorable.is_none())
        .filter_map(|(i, meta)| {
            let (ty, arity) = meta.ty.clone()?;
            Some((metas_from + i, ty, arity))
        })
        .collect();
    for (m, ty, arity) in made {
        if let Some(ignorable) = ignorable_arguments(cx, &ty)
            && ignorable.len() == arity
        {
            cx.metas().set_meta_ignorable(m, ignorable);
        }
    }
}

/// For an `auto` argument's unknown proof of `goal`, made by
/// [`Ctx::fresh_meta`]: for each variable it's applied to, whether neither
/// `goal` nor the type of any other variable in scope mentions it (see
/// `Meta::ignorable`). `None` if a type can't be read back.
///
/// Usually a type mentions only earlier variables, but not always: a case
/// split refines the types of earlier variables in terms of the pattern's
/// (in `Int.div`'s `| OfNat m, OfNat (Succ n) => …`, `ok: divisor != OfNat
/// 0` becomes `ok: OfNat (Succ n) != OfNat 0`, which mentions the later
/// `n`). So every type is read back with all `level` variables in scope,
/// and a mention by any of them counts (SW-416).
fn ignorable_arguments(cx: &Ctx, goal: &Value) -> Option<std::rc::Rc<[bool]>> {
    let level = cx.level();
    let mut mentioned = vec![false; level];
    // Read back folded: unfolded, a hypothesis like `h: P20 n` with `P20 x
    // := P19 x ∧ P19 x` is 2^20 nodes, written out at every `auto` argument
    // in its scope (SW-1779). A call's arguments mention every variable its
    // unfolding does, and maybe more, so this can only mark an argument
    // not ignorable where the unfolding would have allowed it.
    let mut mark = |value: &Value| -> Option<()> {
        let term = quote_folded(&cx.g(), level, value).ok()?;
        for (t, binders) in term.subterms() {
            if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
                && *i >= binders
                && *i - binders < level
            {
                mentioned[level - 1 - (*i - binders)] = true;
            }
        }
        Some(())
    };
    mark(goal)?;
    // A variable's own type can't mention it, so marking every type marks
    // each variable only by the others.
    for ty in &cx.types {
        for l in context_type_mentions(cx, ty)?.iter() {
            if *l < level {
                mentioned[*l] = true;
            }
        }
    }
    let ignorable: Vec<bool> = mentioned.iter().map(|m| !m).collect();
    // One entry per argument: the variables `fresh_meta` applies it to.
    Some(
        cx.env
            .iter()
            .enumerate()
            .filter(
                |(l, v)| matches!(v, Value::Neutral(Head::Var(x, _, _), s) if x == l && s.is_empty()),
            )
            .map(|(l, _)| ignorable[l])
            .collect(),
    )
}

/// The levels of the variables the type `ty`, of a variable in `cx`, mentions
/// read back folded, as [`ignorable_arguments`] reads it; `None` if it can't
/// be read back.
///
/// Every `auto` argument reads back every type in scope, and a large one
/// stays in scope for many: in day 7's `equationHolds`, the 37K-node
/// equations `summed` and `same` were read back 142 times, 11M steps of
/// 47M (SW-6337). So the answer for a large type is kept for the
/// declaration (`Decl::context_mentions`) and given again for a type exactly
/// like it ([`stitchwort_core::value::same_value`], which doesn't look
/// through solutions) whose unknowns, and those of their solutions, are
/// solved alike or not at all, as they were ([`unknowns_in`]): the
/// read-back is then the same. (Kept only until any solution is taken
/// back, the store's `meta_epoch`, an answer was never used again: every
/// failed comparison takes some back.)
fn context_type_mentions(cx: &Ctx, ty: &Value) -> Option<std::rc::Rc<[usize]>> {
    use stitchwort_core::value::same_value;
    // Smaller read-backs cost less than looking them up.
    const KEPT_FROM_NODES: usize = 1_000;
    // The types kept at once.
    const KEPT: usize = 64;
    let g = cx.g();
    let still = |(m, was): &(usize, Option<Value>)| match (solution_of(cx, *m), was) {
        (None, None) => true,
        (Some(now), Some(was)) => same_value(&now, was),
        _ => false,
    };
    {
        let mut kept = cx.e.decl.context_mentions.borrow_mut();
        if let Some(at) = kept
            .iter()
            .position(|entry| same_value(&entry.ty, ty) && entry.unknowns.iter().all(still))
        {
            // Last used last, so the one dropped when full is the least
            // recently used.
            let entry = kept.remove(at);
            let levels = entry.levels.clone();
            kept.push(entry);
            return Some(levels);
        }
    }
    let level = cx.level();
    let term = quote_folded(&g, level, ty).ok()?;
    let mut levels = Vec::new();
    let mut nodes = 0usize;
    for (t, binders) in term.subterms() {
        nodes += 1;
        if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
            && *i >= binders
            && *i - binders < level
        {
            levels.push(level - 1 - (*i - binders));
        }
    }
    levels.sort_unstable();
    levels.dedup();
    let levels: std::rc::Rc<[usize]> = levels.into();
    if nodes >= KEPT_FROM_NODES
        && let Some(unknowns) = unknowns_in(cx, ty)
    {
        let mut kept = cx.e.decl.context_mentions.borrow_mut();
        if kept.len() == KEPT {
            kept.remove(0);
        }
        kept.push(crate::state::ContextMentions {
            ty: ty.clone(),
            unknowns,
            levels: levels.clone(),
        });
    }
    Some(levels)
}

/// The unknowns `v` holds, as the head of a stuck computation or in a
/// closure's body, and those their solutions hold, and so on, each with its
/// solution: what reading `v` back can depend on besides `v` itself. A
/// call's unfolding isn't looked at: it is made from the call's arguments,
/// which are. `None` for a captured continuation, which never reaches the
/// checker.
fn unknowns_in(cx: &Ctx, v: &Value) -> Option<Vec<(usize, Option<Value>)>> {
    let mut found: Vec<(usize, Option<Value>)> = Vec::new();
    let mut met: stitchwort_core::collections::HashSet<usize> = Default::default();
    let mut roots = vec![v.clone()];
    while let Some(root) = roots.pop() {
        for m in unknowns_met(&root)? {
            if met.insert(m) {
                let solution = solution_of(cx, m);
                roots.extend(solution.clone());
                found.push((m, solution));
            }
        }
    }
    Some(found)
}

/// The solution of unknown `m`, if it has one; none for the erased
/// placeholder (`ELIDED`) or an unknown since taken back with the
/// attempt that made it, which aren't in the store.
fn solution_of(cx: &Ctx, m: usize) -> Option<Value> {
    if m < cx.metas().metas.borrow().len() {
        cx.g().meta_solution(m)
    } else {
        None
    }
}

/// The unknowns [`unknowns_in`] finds in `v` itself, not looking through
/// solutions. Each shared part is looked at once.
fn unknowns_met(v: &Value) -> Option<Vec<usize>> {
    use stitchwort_core::value::Elim;
    let mut seen: stitchwort_core::collections::HashSet<usize> = Default::default();
    let mut values: Vec<&Value> = vec![v];
    let mut bodies: Vec<&Term> = Vec::new();
    let mut metas = Vec::new();
    let at = |v: &Value| std::ptr::from_ref(v) as usize;
    while let Some(v) = values.pop() {
        if !seen.insert(at(v)) {
            continue;
        }
        if let Value::Neutral(Head::Meta(m), _) = v {
            metas.push(*m);
        }
        match v {
            Value::Sort(_) | Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
            Value::Pi(_, _, dom, cod, _) => {
                values.push(dom);
                values.extend(cod.env.iter());
                bodies.push(&cod.body);
            }
            Value::Lam(_, _, body, _) => {
                values.extend(body.env.iter());
                bodies.push(&body.body);
            }
            Value::Data(_, args) => values.extend(args.iter()),
            Value::Ctor(_, _, fields) => values.extend(fields.iter()),
            Value::NatAdd(_, x) => values.push(x),
            Value::Eq(t, x, y) => values.extend([&**t, &**x, &**y]),
            Value::Resumption(_) => return None,
            Value::Neutral(_, spine) | Value::Call(_, spine, _) => {
                for elim in spine.iter() {
                    match elim {
                        Elim::App(x, _) => values.push(x),
                        Elim::J {
                            motive, base, ends, ..
                        } => {
                            values.extend([&**motive, &**base]);
                            if let Some(ends) = ends {
                                values.extend([&ends.ty, &ends.x, &ends.y]);
                            }
                        }
                        Elim::Proj(..) => {}
                    }
                }
            }
        }
    }
    let mut seen_bodies: stitchwort_core::collections::HashSet<usize> = Default::default();
    for body in bodies {
        if seen_bodies.insert(std::ptr::from_ref(body) as usize) {
            metas.extend(body.subterms().filter_map(|(t, _)| match t {
                Term::Meta(m) => Some(*m),
                _ => None,
            }));
        }
    }
    Some(metas)
}

/// The name of the definition the application `term` calls, for a message
/// about one of its automatic arguments.
fn call_name(cx: &Ctx, term: &Term) -> Option<String> {
    match term.spine().0 {
        Term::Def(id) => Some(cx.g().def(*id).name().to_string()),
        _ => None,
    }
}

/// An implicit argument from `supply`, or a new one. ([`written_result`] records
/// its auto arguments as obligations itself, as `pipe.rs` does with
/// [`implicit_arg`].)
fn supplied_arg(
    cx: &mut Ctx,
    icit: Icit,
    ty: &Value,
    supply: &mut Supply,
    call: Option<String>,
) -> Term {
    match supply.pop_front() {
        Some(arg) => arg,
        None => implicit_arg_for_call(cx, icit, ty, call),
    }
}

/// Inserts implicit arguments up to the implicit parameter called `name`.
fn insert_until(
    cx: &mut Ctx,
    mut term: Term,
    mut ty: Value,
    name: &AstName,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    loop {
        match force(&cx.g(), ty.clone())? {
            Value::Pi(x, icit, _, _, _) if icit.is_implicit() && *x == *name.text => {
                return Ok((term, ty));
            }
            Value::Pi(x, icit, dom, cod, _) if icit.is_implicit() => {
                let call = call_name(cx, &term);
                let meta = supplied_arg(cx, icit, &dom, supply, call);
                note_origin(cx, &meta, &x, &term, Some((icit, &dom)));
                let meta = crate::lift::auto_proof_arg(cx, icit, meta, &dom)?;
                let value = cx.eval(&meta)?;
                term = Term::app_icit(term, meta, icit);
                ty = cod.apply(&cx.g(), value)?;
            }
            _ => {
                return Err(Diagnostic::unknown_name(format!(
                    "no implicit parameter named `{}` here",
                    name.text
                ))
                .with_label(name.span, "not an implicit parameter of this function"));
            }
        }
    }
}

/// A typed lambda's parameter `name: ann`, checked against a function type
/// of the same kind, `dom` to `cod`: the written type must be `dom`.
fn typed_lambda(
    cx: &mut Ctx,
    name: &AstName,
    icit: Icit,
    ann: &Expr,
    body: &Expr,
    dom: &Value,
    cod: &Closure,
) -> Result<Term> {
    let g = cx.g();
    let (written, _) = check_type(cx, ann)?;
    let written = cx.eval(&written)?;
    crate::membership::note_foldable(cx, name, &written, body);
    // Equal now, or once the queue settles what both still wait on (a
    // number literal in each, `Cons 1 ys` against `Cons 1 ys`, SW-1055).
    if !cx.unify(&written, dom)?
        && !with_span(cx, ann.span(), |cx| {
            crate::queue::compare_waiting(cx, &written, dom, crate::queue::Failure::Mismatch)
        })?
    {
        let (expected, found) = (cx.show(dom), cx.show(&written));
        return with_span(cx, ann.span(), |cx| {
            Err(cx.error(
                "E-TYPE-MISMATCH",
                "type mismatch",
                format!(
                    "this parameter is annotated `{found}`, but the function is \
                     expected to take `{expected}`"
                ),
            ))
        });
    }
    let mark = cx.mark();
    cx.bind(&name.text, dom.clone());
    let var = cx.last_var();
    let body_ty = cod.apply(&g, var)?;
    if cx.e.records_steps(name.span) {
        let before = Value::Pi(
            name.text.as_str().into(),
            icit,
            Rc::new(dom.clone()).into(),
            cod.clone(),
            ProofMark::Unknown,
        );
        note_binder_step(cx, StepForm::Lambda, name.span, None, &before, &body_ty);
    }
    let result = check(cx, body, &body_ty);
    cx.reset(mark);
    Ok(Term::Lam(
        name.text.as_str().into(),
        icit,
        Rc::new(result?),
        ProofMark::Unknown,
    ))
}

/// `[a: Type] => body` or `[auto h: P] => body` (`lambda`, with its mode),
/// checked against `expected`: it consumes a function type of its own kind,
/// binding the parameter by name. It never has an implicit parameter
/// introduced in front of it: the first parameter of the expected type must
/// be the one it writes (§4.3 of docs/proposals/lambda-syntax.md, D91).
fn check_binder_lambda(
    cx: &mut Ctx,
    expr: &Expr,
    lambda: (&AstName, Mode, &Expr, &Expr),
    expected: &Value,
) -> Result<Term> {
    let (name, mode, ann, body) = lambda;
    let icit = mode_icit(mode);
    match expected {
        Value::Pi(_, found, dom, cod, _) if *found == icit => {
            typed_lambda(cx, name, icit, ann, body, dom, cod)
        }
        // Not known yet: the lambda's own type settles it.
        Value::Neutral(Head::Meta(_), _) => fallback(cx, expr, expected),
        _ => {
            let takes = match mode {
                Mode::Auto => "an `auto` parameter",
                _ => "an implicit parameter",
            };
            let instead = match expected {
                Value::Pi(_, Icit::Explicit, ..) => "takes an explicit one",
                Value::Pi(_, Icit::Implicit, ..) => "takes an implicit one",
                Value::Pi(_, Icit::Auto, ..) => "takes an `auto` one",
                _ => "isn't a function type",
            };
            let shown = cx.show(expected);
            let error = cx.error(
                "E-TYPE-MISMATCH",
                "type mismatch",
                format!(
                    "this lambda takes {takes} first, but the expected type `{shown}` {instead}"
                ),
            );
            Err(match expected {
                Value::Pi(..) => error.with_note(
                    "a lambda takes its expected type's parameters in order: `[a: …]` takes \
                     `[a: …] -> …`, `[auto h: …]` takes `[auto h: …] -> …`, and `x` or \
                     `(x: …)` takes `(x: …) -> …` (with implicit ones in front of it \
                     introduced for you)",
                ),
                _ => error,
            })
        }
    }
}

/// A probe's step at `head`, a name just bound (the last variable of
/// `cx`): `before` is the goal it was bound under, `after` the goal of what
/// it is in scope for.
pub(crate) fn note_binder_step(
    cx: &Ctx,
    form: StepForm,
    head: Span,
    index: Option<(usize, usize)>,
    before: &Value,
    after: &Value,
) {
    if !cx.e.records_steps(head) {
        return;
    }
    cx.e.note_step(
        cx,
        crate::goals::StepNote {
            form,
            head,
            index,
            before: Some(before.clone()),
            after: after.clone(),
            after_term: None,
            adds: vec![cx.level() - 1],
            rule: None,
            parts: Vec::new(),
            target: None,
            extra: Vec::new(),
        },
    );
}

pub fn check(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    cx.g().machine.budget.nesting(PASS)?;
    let _memo = crate::performs_memo::scope(cx.e, expr);
    let span = expr.span();
    // Every level of a nested expression stands on this frame, so what
    // isn't the check itself is out of line (SW-6776).
    note_before_check(cx, expr, span, expected);
    with_span(cx, span, |cx| {
        if let Some(d) = absurd_for_proposition(cx, expr, expected)? {
            return Err(d);
        }
        let term = match whole_test(cx, expr, expected) {
            Ok(Some(term)) => Ok(term),
            Ok(None) => check_inner(cx, expr, expected),
            Err(e) => Err(e),
        }
        .map_err(|e| explain_check_error(cx, expr, expected, e))?;
        note_after_check(cx, span, &term, expected);
        note_map_call(cx, expr, expected);
        Ok(Term::Loc(span, Rc::new(term)))
    })
}

/// What [`check`] notes before checking `expr`: the goal, for a probe (the
/// check may fail), and the membership lint's candidates.
#[inline(never)]
fn note_before_check(cx: &mut Ctx, expr: &Expr, span: Span, expected: &Value) {
    cx.e.note_probe(cx, span, expected, true);
    if matches!(expr, Expr::App(..) | Expr::Binary(BinOp::Eq, ..)) && cx.e.lints_on() {
        crate::membership::note_for_lint(cx, expr, expected);
    }
}

/// The type of a `xs.map f` call, for the lints (`L-SUM-BY` reads whether
/// it is a list of `Nat`s). Noted wherever the call is inferred or checked,
/// so whichever route elaborated it, the note of the elaboration that
/// stands survives: an undone attempt's notes are taken back with it.
fn note_map_call(cx: &Ctx, expr: &Expr, ty: &Value) {
    if let Expr::App(f, _) = expr
        && let Expr::Field(_, field, _) = &**f
        && field.text == "map"
    {
        cx.e.note_lint_map_element(field.span, ty);
    }
}

/// What [`check`] notes once `expr` checked as `term`.
#[inline(never)]
fn note_after_check(cx: &mut Ctx, span: Span, term: &Term, expected: &Value) {
    cx.e.note_expr(cx, span, expected, true);
    note_value_subject(cx, term, expected);
}

/// The notes [`check`] adds to an error checking `expr` against `expected`.
#[cold]
#[inline(never)]
fn explain_check_error(cx: &mut Ctx, expr: &Expr, expected: &Value, e: Diagnostic) -> Diagnostic {
    let e = crate::numbers::explain_default(cx, e, &[expected]);
    let e = hidden_function_note(cx, expr, expected, e);
    match crate::new_types::mismatch_note(cx, expr, expected, &e) {
        Some(note) => e.with_note(note),
        None => e,
    }
}

/// Notes, for each unknown at the head of `expected`, that it is part of the
/// type of the value `term`: [`E-INSTANCE-UNKNOWN-TYPE`] then suggests
/// annotating that value (`(Set.empty: Set _)`). The term is kept, not
/// rendered, so a checked expression pays only a share and a copy; the text
/// is made when the error is, at the end of the declaration.
fn note_value_subject(cx: &Ctx, term: &Term, expected: &Value) {
    let heads = head_unknowns(cx, expected);
    if heads.is_empty() {
        return;
    }
    for m in heads {
        cx.metas().note_subject(m, term, expected);
    }
}

/// The unsolved unknowns `v` has at its head: `v` itself where it is one, or
/// the arguments of the type it is.
pub(crate) fn head_unknowns(cx: &Ctx, v: &Value) -> Vec<usize> {
    let g = cx.g();
    let mut out = Vec::new();
    match force(&g, v.clone()) {
        Ok(Value::Neutral(Head::Meta(m), _)) => out.push(m),
        Ok(Value::Data(_, args)) => {
            for arg in args.iter() {
                if let Ok(Value::Neutral(Head::Meta(m), _)) = force(&g, arg.clone()) {
                    out.push(m);
                }
            }
        }
        _ => {}
    }
    out
}

/// SW-1498: a type mismatch at a local variable whose name is also that of a
/// function in scope, where the function would have fit: say that the local
/// variable hides the function, since the message would otherwise only show
/// the two types.
fn hidden_function_note(cx: &mut Ctx, expr: &Expr, expected: &Value, e: Diagnostic) -> Diagnostic {
    if e.code != "E-TYPE-MISMATCH" {
        return e;
    }
    let Expr::Var(name) = expr else {
        return e;
    };
    if cx.lookup(&name.text).is_none() {
        return e;
    }
    let Some((id, key, ty)) = (match cx.e.resolve(&name.text) {
        scope::Resolved::Found {
            key,
            rest,
            global: Global::Def(id),
            ..
        } if rest.is_empty() => Some((id, key.to_string(), cx.g().def(id).ty_value().clone())),
        _ => None,
    }) else {
        return e;
    };
    // The function's implicit arguments are inserted as they would be at a
    // use of it, and solving is undone: this only decides whether to say it.
    let fits = crate::undo::attempt(cx, |cx| {
        let (_, ty) = insert(cx, Term::Def(id), ty)?;
        cx.unify(&ty, expected)
    });
    match fits {
        Ok(Some(true)) => e.with_note(format!(
            "`{}` here is a local variable, and it hides the function `{key}`, which would fit \
             here: rename the local variable to use the function",
            name.text
        )),
        _ => e,
    }
}

/// Whether `d` is the library's `NonEmptyList`, which list literals and list
/// patterns also build and match where it is the expected type
/// (docs/proposals/non-empty-lists.md §7). Not bound until its file loads,
/// and a program that hasn't loaded it can't be expecting one.
pub(crate) fn is_non_empty_list(cx: &Ctx, d: DataId) -> bool {
    cx.g().env.registry().loaded_data(Builtin::NonEmptyList) == Some(d)
}

/// Whether `d` is the library's `Vec`, whose `VNil` and `VCons` list
/// literals and list patterns also build and match where it is the expected
/// type (docs/proposals/vec-literals.md). Not bound until its file loads.
pub(crate) fn is_vec(cx: &Ctx, d: DataId) -> bool {
    cx.g().env.registry().loaded_data(Builtin::Vec) == Some(d)
}

/// Whether a list literal's item is a guarded one, `if c => x`, which the
/// parser makes a spread of a list that is empty when `c` is false.
fn guarded_item(item: &Expr) -> bool {
    matches!(item, Expr::Spread(list, _) if matches!(**list, Expr::If { .. }))
}

/// Whether a list literal's item is a comprehension, `for x in xs => e`,
/// which the parser makes a spread of a generator call.
fn generated_item(item: &Expr) -> bool {
    matches!(item, Expr::Spread(list, _) if generator_call(list))
}

/// Whether `e` is what a comprehension `[for x in xs => e]` is made into: a
/// call of one of its generator's methods, which users can't write.
fn generator_call(e: &Expr) -> bool {
    matches!(e, Expr::App(f, _) if matches!(&**f, Expr::Field(_, name, _) if stitchwort_syntax::ast::generator_method(&name.text).is_some()))
}

/// `E-VEC-LITERAL` for a `for` item, or a whole comprehension, at `span`
/// where a `Vec` is expected.
fn vec_for_item(span: Span) -> Diagnostic {
    Diagnostic::error("E-VEC-LITERAL", "a `Vec` literal can't have a `for` item")
        .with_label(
            span,
            "a `Vec`'s length is in its type, and this item's number of items depends on what \
             it runs over",
        )
        .with_note("to keep a vector's length, map over it: `v.map f`")
}

/// The list literal `items` checked against `expected`, a `Vec elem n`, as
/// the constructors it stands for: `[]` is `VNil`, `[x, ..rest]` is `VCons x
/// rest` with `rest` checked as a literal in turn, a final `..v` is `v`, and
/// `[..u, rest]` is `Vec.append u [rest]` ([`vec_append_literal`]).
/// So the term is the one written by hand, checked the same
/// way. Guarded and comprehension items are refused (they make the length
/// depend on a value), as are spreads that aren't a `Vec`.
fn vec_literal(
    cx: &mut Ctx,
    items: &[Expr],
    span: Span,
    vec: DataId,
    expected: &Value,
) -> Result<Term> {
    for item in items {
        let Expr::Spread(source, _) = item else {
            continue;
        };
        if guarded_item(item) {
            return Err(Diagnostic::error(
                "E-VEC-LITERAL",
                "a `Vec` literal can't have a guarded item",
            )
            .with_label(
                item.span(),
                "a `Vec`'s length is in its type, and this item is there only when its \
                 condition holds",
            )
            .with_note(
                "build a `List` and convert it with `Vec.fromList`, whose length is the \
                 list's, or give both cases an item, `if c then x else y`",
            ));
        }
        if generated_item(item) {
            return Err(vec_for_item(item.span()));
        }
        // A nested literal has no type of its own to look at (inferred, it is
        // a `List`): it is checked below as a `Vec` literal, which refuses its
        // own wrong items.
        if matches!(**source, Expr::List(..)) {
            continue;
        }
        // Inferred only to look at the type, and undone: the spread is
        // checked below, in order with the items.
        let before = crate::undo::Snapshot::take(cx);
        let found = match infer(cx, source) {
            Ok((_, ty)) => Some(force(&cx.g(), ty)?),
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => None,
        };
        let shown = found.as_ref().map(|ty| cx.show(ty));
        before.restore(cx);
        if let (Some(Value::Data(d, _)), Some(shown)) = (&found, shown)
            && *d != vec
        {
            return Err(Diagnostic::error(
                "E-VEC-LITERAL",
                format!("a `Vec` literal can only spread a `Vec`, not a `{shown}`"),
            )
            .with_label(source.span(), format!("this is a `{shown}`"))
            .with_note(
                "spread a `Vec`; for a list, `Vec.fromList xs` has length `xs.length`, and \
                 `Vec.ofList n xs` checks it is `n`",
            ));
        }
    }
    vec_length_check(cx, items, expected)?;
    match items {
        [] => Ok(ctor_app(cx, vec, 0, &[], Some(expected))?.0),
        [Expr::Spread(source, _)] => check(cx, source, expected),
        [Expr::Spread(source, _), rest @ ..] => {
            vec_append_literal(cx, source, rest, span, vec, expected)
        }
        [first, rest @ ..] => {
            let tail_span = match rest {
                [] => span,
                [r, ..] => Span {
                    start: r.span().start,
                    ..span
                },
            };
            let tail = Expr::List(rest.to_vec(), tail_span);
            let args = [CtorArg::Pos(first), CtorArg::Pos(&tail)];
            Ok(ctor_app(cx, vec, 1, &args, Some(expected))?.0)
        }
    }
}

/// `[..u, rest]` checked against `expected`, a `Vec elem n`, as
/// `Vec.append u [rest]`: `u` and the literal `[rest]` each against a `Vec
/// elem` of a length still to be found, in that order, then their sum, `k +
/// r`, against `n`. So the term is the hand-written `Vec.append` call's, and
/// lengths are compared as for it: by computation, so `n + Succ m` is `Succ
/// (n + m)` but `n + m` is not `m + n`, which is refused with a note on
/// `Vec.cast`.
fn vec_append_literal(
    cx: &mut Ctx,
    source: &Expr,
    rest: &[Expr],
    span: Span,
    vec: DataId,
    expected: &Value,
) -> Result<Term> {
    let Value::Data(_, params) = expected else {
        return Err(cx.error("E-VEC-LITERAL", "expected a `Vec`", "here"));
    };
    let elem = params[0].clone();
    let nat = Value::Data(builtin_data(cx, Builtin::Nat)?, Vec::new().into());
    let side = |cx: &mut Ctx, expr: &Expr| -> Result<(Term, Term)> {
        let length = cx.fresh_meta_of(&nat);
        let ty = Value::Data(vec, vec![elem.clone(), cx.eval(&length)?].into());
        Ok((check(cx, expr, &ty)?, length))
    };
    let (left, left_length) = side(cx, source)?;
    let tail_span = Span {
        start: rest[0].span().start,
        ..span
    };
    let (right, right_length) = side(cx, &Expr::List(rest.to_vec(), tail_span))?;
    let add = builtin_def(cx, Builtin::Add)?;
    let length = Term::app(
        Term::app(Term::Def(add), left_length.clone()),
        right_length.clone(),
    );
    let found = Value::Data(vec, vec![elem.clone(), cx.eval(&length)?].into());
    if !cx.unify(&found, expected)? {
        let found_shown = cx.show(&found);
        let shown = cx.show(expected);
        return Err(Diagnostic::error(
            "E-VEC-LENGTH",
            format!("this list is a `{found_shown}`, but a `{shown}` is expected"),
        )
        .with_label(span, format!("a `{shown}` is expected here"))
        .with_note(
            "lengths are compared by computing, so `n + m` and `m + n` are equal only by \
             `Nat.addComm`: write the spreads in the order of the expected length, or cast \
             the vector, `v.cast (Nat.addComm n m)` for a `v: Vec a (n + m)`",
        ));
    }
    let append = builtin_def(cx, Builtin::VecAppend)?;
    let mut term = Term::Def(append);
    for implicit in [cx.quote_folded(&elem)?, left_length, right_length] {
        term = Term::app_icit(term, implicit, Icit::Implicit);
    }
    Ok(Term::app(Term::app(term, left), right))
}

/// Refuses a `Vec` literal whose count of items can't be the expected
/// length when that is a known number: exactly that many items, or, with
/// spreads, at most that many besides them.
fn vec_length_check(cx: &mut Ctx, items: &[Expr], expected: &Value) -> Result<()> {
    let Value::Data(_, params) = expected else {
        return Ok(());
    };
    let Some(wanted) = stitchwort_core::native::as_nat(&cx.g(), &params[1])? else {
        return Ok(());
    };
    let spreads = items
        .iter()
        .filter(|item| matches!(item, Expr::Spread(..)))
        .count();
    let spread = spreads > 0;
    let count = items.len() - spreads;
    let count_big = num_bigint::BigUint::from(count);
    let fits = if spread {
        count_big <= wanted
    } else {
        count_big == wanted
    };
    if fits {
        return Ok(());
    }
    let shown = cx.show(expected);
    let items_text = match count {
        1 => "1 item".to_string(),
        n => format!("{n} items"),
    };
    let message = if spreads == 1 && matches!(items.last(), Some(Expr::Spread(..))) {
        format!("this list has {items_text} before its spread, but a `{shown}` has {wanted}")
    } else if spread {
        format!("this list has {items_text} besides its spreads, but a `{shown}` has {wanted}")
    } else {
        format!("this list has {items_text}, but a `{shown}` has {wanted}")
    };
    Err(cx.error(
        "E-VEC-LENGTH",
        message,
        format!("a `{shown}` is expected here"),
    ))
}

/// The list literal `items` checked against `NonEmptyList elem`: the first
/// item that isn't a spread is the `head`, the items after it are the
/// `tail` (a `List` literal, spreads and all), and spreads before it are a
/// list put in front with `NonEmptyList.prependList`. So `[1, 2]` is
/// `{ head = 1, tail = [2] }` and `[x, ..xs]` is `{ head = x, tail = xs }`.
/// With no such item the literal may be empty, and is refused.
fn non_empty_literal(
    cx: &mut Ctx,
    items: &[Expr],
    span: Span,
    non_empty: DataId,
    elem: &Value,
) -> Result<Term> {
    let list_ty = Value::Data(builtin_data(cx, Builtin::List)?, vec![elem.clone()].into());
    let expected = Value::Data(non_empty, vec![elem.clone()].into());
    let Some(first) = items.iter().position(|i| !matches!(i, Expr::Spread(..))) else {
        if items.is_empty() {
            return Err(cx
                .error(
                    "E-NONEMPTY-EMPTY",
                    "a `NonEmptyList` can't be empty",
                    format!(
                        "this is empty, but a `{}` has at least one element",
                        cx.show(&expected)
                    ),
                )
                .with_note("write at least one item, or use a `List`"));
        }
        if let Some(term) = spreads_around_non_empty(cx, items, span, non_empty, elem)? {
            return Ok(term);
        }
        // The spreads are checked as a list's would be, so a mistake in
        // one is reported as it would be there.
        check_inner(cx, &Expr::List(items.to_vec(), span), &list_ty)?;
        let mut error = cx.mismatch(&expected, &list_ty).with_note(
            "every item here is a spread, and the lists spread may all be empty: a \
             `NonEmptyList` literal needs an item of its own, as in `[x, ..xs]`; for a list \
             known not to be empty, write `xs.toNonEmpty`",
        );
        if items.iter().any(guarded_item) {
            error = error.with_note(
                "a guarded item, `if c => x`, counts as a spread here: when `c` is false it \
                 is empty",
            );
        }
        if items.iter().any(generated_item) {
            error = error.with_note(
                "an item `for x in xs => e` counts as a spread here: when `xs` is empty, or \
                 its conditions drop every element, it is empty",
            );
        }
        return Err(error);
    };
    // Checked in the order written, so a number literal in an early item
    // can wait for a later one to say the element type (K4). The
    // synthesized lists are checked without `check`'s location and note,
    // which are the whole literal's.
    let prefix = if first > 0 {
        Some(check_inner(
            cx,
            &Expr::List(items[..first].to_vec(), span),
            &list_ty,
        )?)
    } else {
        None
    };
    let head = check(cx, &items[first], elem)?;
    let tail = check_inner(cx, &Expr::List(items[first + 1..].to_vec(), span), &list_ty)?;
    let built = Term::ctor(non_empty, 0, vec![head, tail]);
    let Some(prefix) = prefix else {
        return Ok(built);
    };
    let prepend = cx
        .g()
        .env
        .registry()
        .loaded_def(Builtin::NonEmptyListPrependList)
        .ok_or_else(|| missing_builtin(cx, Builtin::NonEmptyListPrependList))?;
    let prepend = Term::app_icit(Term::Def(prepend), cx.quote_folded(elem)?, Icit::Implicit);
    Ok(Term::app(Term::app(prepend, prefix), built))
}

/// The spread `..e` in a list literal of type `expected`, a `List elem`:
/// `e` itself if it is such a list, as checked against it, and otherwise
/// the list of its items through its type's `ToList` instance
/// ([`to_list_by_instance`]): `..opt`, `..set`, `..nel`.
fn spread(cx: &mut Ctx, e: &Expr, expected: &Value, elem: &Value) -> Result<Term> {
    let before = crate::undo::Snapshot::take(cx);
    let error = match check(cx, e, expected) {
        Ok(term) => return Ok(term),
        Err(error) if error.code == "E-TYPE-MISMATCH" => error,
        Err(error) => return Err(error),
    };
    before.restore(cx);
    let through = crate::undo::transaction(cx, |cx| match infer(cx, e) {
        Ok((term, ty)) => to_list_by_instance(cx, term, &ty, elem),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(None),
    })?;
    if let Some(term) = through {
        return Ok(term);
    }
    let before = crate::undo::Snapshot::take(cx);
    let ty = match infer(cx, e) {
        Ok((_, ty)) => Some(force(&cx.g(), ty)?),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => None,
    };
    let note = match &ty {
        Some(ty) => not_spread_note(cx, ty, &list_of(cx, elem)?)?,
        None => None,
    };
    before.restore(cx);
    if let Some(note) = note {
        return Err(error.with_note(note));
    }
    let error = error.with_note(format!(
        "after `..` comes a list, a `{}`, or a container whose type has a `ToList` instance \
         (`Option`, `NonEmptyList`, `Array`, `Vec`, `Set`, `Bag`, `Map`), whose items are \
         spread; to add an item to the list, write it without the `..`",
        cx.show(expected)
    ));
    if let Some(ty @ Value::Neutral(Head::Var(..), _)) = &ty {
        // A type variable: the dictionary a caller supplies is a parameter.
        let shown = cx.show(ty);
        return Err(error.with_note(format!(
            "`{shown}` is a type variable, so `..` can't read its items without a `ToList` \
             dictionary in scope; take one as a parameter, `[auto d: ToList {shown} {}]`",
            cx.show(elem)
        )));
    }
    Err(match ty.as_ref().and_then(|ty| own_data(cx, ty)) {
        Some(name) => error.with_note(format!(
            "`{name}` spreads once it has an instance, such as `instance \
             {name}.instToList: ToList {name} Item := {{ toList = … }}`"
        )),
        None => error,
    })
}

/// The name of `ty`'s data type, if it is one declared outside the library:
/// one a program may give an instance of a library interface.
pub(crate) fn own_data(cx: &Ctx, ty: &Value) -> Option<String> {
    let Value::Data(d, _) = ty else {
        return None;
    };
    let key = cx.e.data_key(*d);
    let library = key
        .strip_prefix(crate::scope::STD)
        .is_some_and(|rest| rest.starts_with('.'));
    (!library).then(|| cx.g().data(*d).name().to_string())
}

/// `List elem`.
fn list_of(cx: &Ctx, elem: &Value) -> Result<Value> {
    Ok(Value::Data(
        builtin_data(cx, Builtin::List)?,
        vec![elem.clone()].into(),
    ))
}

/// Why a container of type `ty` (forced) doesn't spread into, or isn't read
/// by a comprehension as, a `wanted` (a `List`), where the general rule
/// would mislead: a `Text`, which has no `ToList` instance on purpose, or a
/// type that has one but lists items of another type. `None` otherwise.
pub(crate) fn not_spread_note(cx: &mut Ctx, ty: &Value, wanted: &Value) -> Result<Option<String>> {
    let Value::Data(d, _) = ty else {
        return Ok(None);
    };
    if cx.g().env.registry().loaded_data(Builtin::Text) == Some(*d) {
        return Ok(Some(
            "a `Text` isn't taken as a list of its characters unasked: write `t.chars` for \
             its `Char`s"
                .to_string(),
        ));
    }
    let Some(to_list) = crate::interfaces::library_interface(cx.e, "Std.ToList") else {
        return Ok(None);
    };
    // A list of other items is the plain mismatch.
    if *d == builtin_data(cx, Builtin::List)?
        || !crate::interfaces::instance_ready(cx.e, to_list, *d)
    {
        return Ok(None);
    }
    Ok(Some(format!(
        "a `{}` gives its items through its `ToList` instance, but they aren't the items of \
         a `{}`",
        cx.show(ty),
        cx.show(wanted)
    )))
}

/// `term`, of type `ty`, as the `List item` of its items, through `ty`'s
/// `ToList` instance (docs/proposals/type-former-interfaces.md, "How this
/// feeds SW-6037"): what a spread `..e` and a comprehension source read
/// where `e` isn't a list. At a global instance this is the type's own
/// function applied (`Set.toList [k] [o] e`, the term `e.toList` gives, so a
/// spread costs no more than writing that); in generic code, `ToList.toList`
/// with the dictionary in scope. `None`, with nothing done, where `ty` is a
/// `List`, isn't known yet, or has no instance.
pub(crate) fn to_list_by_instance(
    cx: &mut Ctx,
    term: Term,
    ty: &Value,
    item: &Value,
) -> Result<Option<Term>> {
    let Some(to_list) = crate::interfaces::library_interface(cx.e, "Std.ToList") else {
        return Ok(None);
    };
    let list = builtin_data(cx, Builtin::List)?;
    let has_instance = match force(&cx.g(), ty.clone())? {
        Value::Data(d, _) if d == list => false,
        Value::Data(d, _) => crate::interfaces::instance_ready(cx.e, to_list, d),
        Value::Neutral(Head::Var(..), _) => crate::interfaces::local_dictionary(cx, to_list)?,
        _ => false,
    };
    if !has_instance {
        return Ok(None);
    }
    let params = [ty.clone(), item.clone()];
    crate::undo::attempt(cx, |cx| {
        crate::interfaces::method_call_at(cx, to_list, "toList", &params, vec![term], None)
    })
}

/// The literal `items`, all spreads, against `NonEmptyList elem`, if one of
/// them is a `NonEmptyList`: it is non-empty whatever the others are, so
/// `[..xs, ..nel, ..ys]` is `NonEmptyList.prependList xs
/// (NonEmptyList.appendList nel ys)`, the spreads around the first
/// `NonEmptyList` checked as a list's. `None`, with nothing done, if none
/// is one; a spread whose type isn't known yet isn't taken to be one.
fn spreads_around_non_empty(
    cx: &mut Ctx,
    items: &[Expr],
    span: Span,
    non_empty: DataId,
    elem: &Value,
) -> Result<Option<Term>> {
    let mut found = None;
    for (i, item) in items.iter().enumerate() {
        let Expr::Spread(e, _) = item else {
            continue;
        };
        // Inferred only to look at the type, and undone: the item is
        // checked again below, in order with the others.
        let before = crate::undo::Snapshot::take(cx);
        let is_non_empty = match infer(cx, e) {
            Ok((_, ty)) => {
                matches!(force(&cx.g(), ty), Ok(Value::Data(d, _)) if d == non_empty)
            }
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => false,
        };
        before.restore(cx);
        if is_non_empty {
            found = Some(i);
            break;
        }
    }
    let Some(k) = found else {
        return Ok(None);
    };
    let Expr::Spread(nel, _) = &items[k] else {
        unreachable!("found among the spreads")
    };
    let list_ty = Value::Data(builtin_data(cx, Builtin::List)?, vec![elem.clone()].into());
    let expected = Value::Data(non_empty, vec![elem.clone()].into());
    let elem_term = cx.quote_folded(elem)?;
    let prefix = match k {
        0 => None,
        _ => Some(check_inner(
            cx,
            &Expr::List(items[..k].to_vec(), span),
            &list_ty,
        )?),
    };
    let mut term = check(cx, nel, &expected)?;
    if k + 1 < items.len() {
        let suffix = check_inner(cx, &Expr::List(items[k + 1..].to_vec(), span), &list_ty)?;
        let append = builtin_def(cx, Builtin::NonEmptyListAppendList)?;
        let append = Term::app_icit(Term::Def(append), elem_term.clone(), Icit::Implicit);
        term = Term::app(Term::app(append, term), suffix);
    }
    if let Some(prefix) = prefix {
        let prepend = builtin_def(cx, Builtin::NonEmptyListPrependList)?;
        let prepend = Term::app_icit(Term::Def(prepend), elem_term, Icit::Implicit);
        term = Term::app(Term::app(prepend, prefix), term);
    }
    Ok(Some(term))
}

/// A piece of a list literal: a run of items, or one `..xs`.
enum ListPart {
    Items(Vec<Term>),
    Spread(Term),
}

fn check_inner(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    if let Expr::Field(_, field, _) = expr
        && field.text == "read"
    {
        cx.e.decl.builds.borrow_mut().wanted = Some((field.span, expected.clone()));
    }
    let forced = match check_special(cx, expr, expected)? {
        Special::Done(term) => return Ok(term),
        Special::Value(forced) => forced,
    };
    // Where a type is expected, a name written as a type is the type, also
    // when its constructor has the same name (a `new` type's argument of
    // another type: `Option (Tagged Nat)`).
    if let Value::Sort(_) = forced {
        let marked = type_names(expr, &mut cx.e.decl.type_names.borrow_mut());
        if marked > 0 {
            let checked = check_value(cx, expr, &forced, expected);
            let kept = cx.e.decl.type_names.borrow().len() - marked;
            cx.e.decl.type_names.borrow_mut().truncate(kept);
            return checked;
        }
    }
    if !effects::comp_headed(cx, &forced) {
        return check_value(cx, expr, &forced, expected);
    }
    check_comp_value(cx, expr, forced, expected)
}

/// What [`check_special`] found.
enum Special {
    /// The expression, checked.
    Done(Term),
    /// The expected type, forced: a plain value is expected, for
    /// [`check_value`].
    Value(Value),
}

/// The forms [`check_inner`] handles before checking a plain value, and
/// the forcing of the expected type. Out of line, so that the frame every
/// nested check stands on doesn't hold their locals.
#[inline(never)]
fn check_special(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Special> {
    if let Expr::Var(name) = expr
        && name.text == crate::equations::PROBE
    {
        return Ok(Special::Done(crate::equations::probe(
            cx, expected, name.span,
        )));
    }
    // Before forcing: a walk reads its family off the goal as written.
    if let Expr::Walk(..) = expr {
        return crate::lift::inside_proof(cx, expected, |cx| {
            crate::walk::check_walk(cx, expr, expected)
        })
        .and_then(|t| crate::lift::lift_proof(cx, t, expected))
        .map(Special::Done);
    }
    if let Expr::Interpolated(text, _) = expr {
        let term = check_inner(cx, text, expected)?;
        cx.e.note_expr(cx, text.span(), expected, true);
        return Ok(Special::Done(term));
    }
    if let Expr::App(..) = expr
        && let Some(rewritten) = records::brace_arguments(cx, expr)?
    {
        return check_inner(cx, &rewritten, expected).map(Special::Done);
    }
    if let Expr::App(..) = expr
        && let Some((d, c, fields)) = records::named_ctor_call(cx, expr)?
    {
        let built = crate::defaults::ctor_with_defaults(cx, d, c, &fields, Some(expected))?;
        return Ok(Special::Done(built.0));
    }
    let g = cx.g();
    let named = expected;
    let expected = force(&g, expected.clone())?;
    // A type's name on its own where a type constructor is expected:
    // `Monad Option`.
    if let Value::Pi(_, Icit::Explicit, dom, ..) = &expected
        && matches!(force(&g, (**dom).clone())?, Value::Sort(_))
        && let Some((term, found)) = crate::data_auto::type_former(cx, expr)?
    {
        return compare(cx, term, &found, &expected).map(Special::Done);
    }
    crate::matching::check_clause_result(cx, expr, &expected)?;
    if cx.e.divergence_case_body() {
        let (term, found) = infer_unrun(cx, expr)?;
        let (term, found) = insert(cx, term, found)?;
        return compare(cx, term, &found, &expected).map(Special::Done);
    }
    if let Some(term) = comp_special(cx, expr, &expected)? {
        return Ok(Special::Done(term));
    }
    if let Some(term) = performing_special(cx, expr, &expected, named)? {
        return Ok(Special::Done(term));
    }
    name_unknown_type(cx, expr, named)?;
    Ok(Special::Value(expected))
}

/// [`check_special`] where a computation in a row of abilities is
/// expected: computation mode, or `None` to check `expr` as a value. Out of
/// line: its locals take stack only where a computation is expected.
#[inline(never)]
fn comp_special(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    // A computation in a row of abilities: computation mode.
    if !matches!(expr, Expr::Hole(_) | Expr::Goal(_) | Expr::Missing(_))
        && let Some((row, t)) = effects::comp_parts(cx, expected)?
    {
        // While its results are unknown (`Comp NoOp ?r Nat`), a computation
        // of its own (`c : Comp NoOp r Nat`) is passed as it is, and decides
        // them; anything else is a computation in the row, whose results
        // are then the row's (SW-851).
        if effects::results_unsettled(cx, expected)?
            && matches!(
                expr,
                Expr::Var(_) | Expr::App(..) | Expr::Field(..) | Expr::Pipe(..)
            )
            && let Some(term) = crate::undo::attempt(cx, |cx| {
                let (term, found) = infer_unrun(cx, expr)?;
                let (term, found) = insert(cx, term, found)?;
                if effects::is_comp_type(cx, &found)? && cx.unify(&found, expected)? {
                    effects::note_passed(cx, &found, expected);
                    Ok(term)
                } else {
                    Err(cx.error("E-TYPE-MISMATCH", "not passed as it is", "here"))
                }
            })?
        {
            return Ok(Some(term));
        }
        if effects::settle_results(cx, expected)? {
            return effects::comp_check_written(cx, expr, &row, &t).map(Some);
        }
    }
    Ok(None)
}

/// [`check_special`] where `expr` may perform operations: passed as it is,
/// or checked as a value first and run if that fails; `None` if it can't
/// perform any.
#[inline(never)]
fn performing_special(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Option<Term>> {
    if effects::may_perform_at(cx, expr, Some(expected))? {
        // A computation where a computation whose row isn't known yet is
        // expected (`Effect.bind c k`'s `c`): passed as it is, not run
        // (stage 0 of docs/proposals/effect-polymorphism.md).
        if matches!(
            expr,
            Expr::Var(_) | Expr::App(..) | Expr::Field(..) | Expr::Pipe(..)
        ) && effects::is_comp_type(cx, expected)?
        {
            let (term, found) = infer_unrun(cx, expr)?;
            let (term, found) = insert(cx, term, found)?;
            return compare(cx, term, &found, expected).map(Some);
        }
        let plain = |cx: &mut Ctx| Ok((check_value(cx, expr, expected, named)?, expected.clone()));
        return match pure_first(cx, expr, Some(expected), plain)? {
            PureFirst::Done((term, _)) => Ok(Some(term)),
            PureFirst::Run(plain_error) => {
                let _noted = plain_error.as_ref().map(crate::progress::retrying);
                run_after_plain(cx, expr, Some(expected), plain_error.as_ref())
                    .map(|(term, _)| Some(term))
                    .map_err(|e| PureFirst::error(plain_error, e))
            }
        };
    }
    Ok(None)
}

/// [`check_value`] against `expected`, a forced `Comp` type, with the
/// computation's error frame.
#[inline(never)]
fn check_comp_value(cx: &mut Ctx, expr: &Expr, expected: Value, named: &Value) -> Result<Term> {
    crate::queue::framed(
        cx,
        |cx| check_value(cx, expr, &expected, named),
        |_| CompFrame {
            expected: expected.clone(),
        },
    )
}

/// A value checked against a `Comp` type, as an error frame (D2091): a
/// `Comp` whose results aren't its row's is a data type, not a computation
/// in the row (SW-851), and a value that didn't fit is told why, also when
/// a check inside it waits and fails later.
struct CompFrame {
    expected: Value,
}

impl crate::queue::ErrorFrame for CompFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        if e.code != "E-TYPE-MISMATCH" {
            return e;
        }
        match effects::foreign_results_notes(cx, &self.expected) {
            Ok(notes) => notes.into_iter().fold(e, |e, n| e.with_note(n)),
            // Out of resources: that is the error, as before.
            Err(fatal) => fatal,
        }
    }
}

/// A variable whose type isn't known yet, checked against a type that names
/// a definition (`free` against `FreeSpace` in `FreeSpace.moveFile free
/// file`, `free` a lambda's parameter): its type is solved with the name
/// before [`check_inner`] forces the expected type to what it unfolds to
/// (`Map Nat (Set Nat)`), so a later `free.moveFile` still looks in
/// `FreeSpace` (SW-846; place 3 of docs/proposals/alias-functions.md). Only
/// for an unknown type: the solution is the same type either way, with its
/// name kept.
fn name_unknown_type(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<()> {
    let Expr::Var(name) = expr else {
        return Ok(());
    };
    if cx.local(&name.text)?.is_some() {
        return Ok(());
    }
    let Some(level) = cx.lookup(&name.text) else {
        return Ok(());
    };
    let g = cx.g();
    let found = cx.types[level].clone();
    if !matches!(
        stitchwort_core::value::force_solved(&g, found.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(());
    }
    let named = stitchwort_core::value::force_solved(&g, expected.clone())?;
    if matches!(named, Value::Call(..)) {
        // Only a better name for the same type: if it doesn't unify, the
        // ordinary check below reports the mismatch.
        crate::undo::attempt(cx, |cx| crate::undo::unify(cx, &found, &named))?;
        return Ok(());
    }
    // An unknown that a name was only noted for (`same counts` against
    // `Counts`): the variable's type gets the note too.
    name_unknown(cx, &found, expected)
}

/// Notes `named`'s name for `found`, a type not known yet, where `named` is
/// an alias (`Counts`) or an unknown with a noted name, before `found` is
/// solved with what that unfolds to (`List Nat`): `same counts` against
/// `Counts` notes it for `same`'s `a`, and then for `counts`'s type, so a
/// lambda parameter of that type still finds `Counts.size` (SW-858). Unlike
/// [`name_unknown_type`], only a note (`Elaborator::meta_names`), read by dot
/// notation: the solution, and so every term, keeps the unfolded type
/// (D2092), so hidden type arguments, hashes and the built-in shape checks
/// are unchanged.
fn name_unknown(cx: &mut Ctx, found: &Value, named: &Value) -> Result<()> {
    let g = cx.g();
    let Value::Neutral(Head::Meta(m), _) = stitchwort_core::value::force_solved(&g, found.clone())?
    else {
        return Ok(());
    };
    let name = match stitchwort_core::value::force_solved(&g, named.clone())? {
        call @ Value::Call(..) => call,
        _ => match crate::dot::meta_name(cx, named)? {
            Some(name) => name,
            None => return Ok(()),
        },
    };
    cx.e.attempt.meta_names.borrow_mut().push((m, name));
    Ok(())
}

/// Adds a note when a lambda's first parameter is named `fun`: Lean writes
/// `fun x => e`, which Stitchwort reads as a two-parameter lambda whose
/// parameters are `fun` and `x`.
fn fun_parameter_note(cx: &Ctx, names: &[AstName], error: Diagnostic) -> Diagnostic {
    if names.len() > 1 && names[0].text == "fun" && cx.lookup("fun").is_none() {
        error.with_note(
            "`fun x => …` is a lambda with parameters `fun` and `x`: in Stitchwort a lambda is \
             written `x => …`, with no `fun`",
        )
    } else {
        error
    }
}

/// A lambda checked against `expected`, which isn't a function type: an
/// error, unless `expected` is a test fact whose reading is a function
/// type and the lambda builds it (`build.rs`). Apart from `check_value`,
/// whose frame every nested expression pays for.
#[inline(never)]
fn lambda_not_function(
    cx: &mut Ctx,
    expr: &Expr,
    names: &[AstName],
    span: Span,
    expected: &Value,
) -> Result<Term> {
    let shadowed = lambda_shadow(cx, names, span)?;
    let error = cx.error(
        "E-TYPE-MISMATCH",
        "type mismatch",
        format!(
            "this is a function, but the expected type is `{}`",
            cx.show(expected)
        ),
    );
    let error = if names.len() == 1 && names[0].text == SECTION {
        // A section inside the body of another section.
        error.with_note(
            "a section's argument is used once, at the start of the expression: to \
                 use it twice, write the lambda, as in `x => x.f || x.g`",
        )
    } else {
        error
    };
    let error = shadow_note(error, shadowed.as_ref());
    if expr.section_name().is_some() {
        return Err(error);
    }
    // A test fact whose reading is a function type, built from the
    // lambda (`build.rs`).
    crate::build::lambda(cx, span, names[0].span, expected, error, |cx, reading| {
        check_inner(cx, expr, reading)
    })
}

/// [`check_inner`] once it's known that `expr` isn't run as a whole, against
/// a forced `expected` that isn't a computation.
pub(crate) fn check_value(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let written = matches!(named, Value::Call(..)).then(|| named.clone());
    let outer = cx.e.decl.written_expected.replace(written);
    // A tactic goes straight to its check, not through
    // [`check_value_against`]'s frame: a `cases` splits by checking `cases`
    // again in every case, so each level of its splits stood on that frame
    // (SW-6809). Only an implicit `Π` takes a tactic elsewhere there (the
    // lints and the `&&`/`||`/`!` forms it tries first are never tactics).
    let tactic = matches!(
        expr,
        Expr::Rewrite { .. }
            | Expr::Omega { .. }
            | Expr::Cases { .. }
            | Expr::Facts(..)
            | Expr::Ring { .. }
    ) && !matches!(expected, Value::Pi(_, icit, ..) if icit.is_implicit());
    let result = if tactic {
        tactic_against(cx, expr, expected, named)
    } else {
        check_value_against(cx, expr, expected, named)
    };
    *cx.e.decl.written_expected.borrow_mut() = outer;
    result
}

/// The lints [`check_value_against`] notes from the expected type: a list
/// that can't be empty, a `Vec`, a set.
#[inline(never)]
fn note_expected_lints(cx: &mut Ctx, expr: &Expr, expected: &Value) {
    let g = cx.g();
    if let (Expr::App(f, _), Value::Data(d, _)) = (expr, expected)
        && matches!(&**f, Expr::Var(n) if n.text.ends_with("singleton"))
        && is_non_empty_list(cx, *d)
    {
        cx.e.note_lint_non_empty_expected(expr.span());
    }
    if let Value::Data(d, params) = expected {
        if matches!(expr, Expr::Var(_) | Expr::App(..)) && params.len() == 2 && is_vec(cx, *d) {
            cx.e.note_lint_vec_expected(expr.span());
        }
        if crate::lint::non_empty_record(expr).is_some() && is_non_empty_list(cx, *d) {
            cx.e.note_lint_non_empty_expected(expr.span());
        }
        if crate::lint::set_operator_parts(expr).is_some() && **g.data(*d).path() == *"Std.Set" {
            cx.e.note_lint_set_expected(expr.span());
        }
    }
}

/// `expr`, a `&&`, `||` or `!` form, checked as one, or `None` if it isn't
/// one.
#[inline(never)]
fn logic_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    match crate::logic::classify(cx, expr) {
        Some(logic) => crate::logic::check_against(cx, logic, expected).map(Some),
        None => Ok(None),
    }
}

/// [`check_value`] with the type as written kept for [`Ctx::mismatch`].
///
/// Every level of a nested expression stands on this function's frame, so
/// the arms that need more than a call are out of line: each one's locals
/// take stack only when that arm runs (the playground's stack is small:
/// WebKit's 192 KiB guard, SW-6776).
#[inline(never)]
fn check_value_against(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    let g = cx.g();
    let expected = expected.clone();
    if let Some(term) = logic_against(cx, expr, &expected)? {
        return Ok(term);
    }
    note_expected_lints(cx, expr, &expected);
    match (expr, &expected) {
        (Expr::Unit(_), Value::Sort(_)) => unit_type(cx, &expected),
        // `()` where a proof of the proposition `Unit` is wanted is its one
        // proof, `Trivial`.
        (Expr::Unit(_), Value::Data(d, _)) if g.env.registry().is_data(Builtin::Unit, *d) => {
            trivial(cx)
        }
        (Expr::Hole(_), _) => hole_against(cx, &expected),
        (Expr::Goal(_), _) => Ok(crate::goals::hole_named(cx, &expected, named)),
        (Expr::Missing(_), _) => Ok(crate::goals::error_hole(cx, &expected)),
        // The body is checked against the goal as written, which `check`
        // forces again, so a `match` at its end still sees a call of a
        // `Prop` definition folded ([`crate::matching::check_match_named`]).
        (Expr::LocalDefs { defs, body, .. }, _) => {
            crate::local::around(cx, defs, |cx| check(cx, body, named))
        }
        (
            Expr::Let {
                name,
                ty,
                value,
                body,
                ..
            },
            _,
        ) => pure_let_term(cx, name, ty.as_deref(), value, body, named),
        // `(A, B)` where a type is expected is `Pair A B`, and `(a, b)` where
        // a pair is expected is `MkPair a b`.
        (Expr::Tuple(a, b, _), Value::Sort(_)) => tuple_type(cx, a, b, &expected),
        (Expr::Tuple(a, b, _), Value::Data(d, params))
            if *d == builtin_data(cx, Builtin::Pair)? =>
        {
            pair_literal(cx, a, b, params)
        }
        // A tuple where a test fact is expected builds what the test reads
        // as, as `Both` does: `(pa, pb, pc)` for `(a && b && c) = True`.
        (Expr::Tuple(..), Value::Eq(..))
            if let Some(term) = tuple_reading(cx, expr, &expected)? =>
        {
            Ok(term)
        }
        // `(p, q)` where a proof of `p ∧ q` or `∃ (x: T) => p x` is wanted
        // is `Both p q` or `Witness p q` (docs/proposals/proof-tuples.md).
        (Expr::Tuple(..), Value::Data(d, _)) if proof_chain(cx, *d).is_some() => {
            proof_tuple(cx, expr, &expected)
        }
        // A tuple can't be a known data type that isn't a pair or a proof.
        // The type is right here, so say so rather than asking which `∃` it
        // proves, and say how that type is written
        // (docs/proposals/proof-tuples.md §6).
        (Expr::Tuple(_, _, span), Value::Data(..)) => Err(tuple_not_pair(cx, *span, &expected)),
        // `[a: Type] => body` and `[auto h: P] => body` take the parameter
        // of the function type they're checked against, rather than having
        // it introduced for them (§4.3 of docs/proposals/lambda-syntax.md).
        (Expr::TypedLam(name, mode, ann, body, _), _) if *mode != Mode::Explicit => {
            check_binder_lambda(cx, expr, (name, *mode, ann, body), &expected)
        }
        // Implicit parameters are introduced automatically.
        (_, Value::Pi(x, icit, dom, cod, _)) if icit.is_implicit() => {
            implicit_lambda(cx, expr, x, *icit, dom, cod)
        }
        // A literal takes its type from what's expected (a `Nat` or an
        // `Int`), and so does arithmetic.
        (Expr::Num(..) | Expr::Neg(..), _) if crate::numbers::literal(expr).is_some() => {
            literal_against(cx, expr, &expected)
        }
        (Expr::Float(..) | Expr::Neg(..), _) if crate::numbers::decimal(expr).is_some() => {
            decimal_against(cx, expr, &expected)
        }
        // A range checked against `List Int` has `Int` ends, numerals too.
        (Expr::Binary(op @ (BinOp::Range | BinOp::RangeThrough), a, b, _), _)
            if is_int_list(cx, &expected)? =>
        {
            int_range_against(cx, *op, a, b, &expected)
        }
        (Expr::Binary(BinOp::In, a, b, op), _) => {
            crate::membership::check_member(cx, *op, a, b, &expected)
        }
        (Expr::Binary(BinOp::Subset, a, b, op), _) => {
            crate::subset::check_subset(cx, *op, a, b, &expected)
        }
        (Expr::Binary(op @ (BinOp::Union | BinOp::Intersect), a, b, _), _) => {
            set_operator_against(cx, *op, a, b, expr.span(), &expected)
        }
        (Expr::Binary(op, ..), _) if crate::numbers::is_arith(*op) => {
            arithmetic_against(cx, expr, &expected)
        }
        (Expr::Neg(..), _) => arithmetic_against(cx, expr, &expected),
        (Expr::Match { .. }, _) => crate::matching::check_match_named(cx, expr, &expected, named),
        (Expr::Reify { .. }, _) => crate::reify::check_reify(cx, expr, &expected),
        (Expr::Induct { .. }, _) => crate::induct_match::check_induct(cx, expr, &expected),
        (Expr::Calc { .. }, _) => crate::calc::check_calc(cx, expr, &expected),
        (
            Expr::Rewrite { .. }
            | Expr::Omega { .. }
            | Expr::Cases { .. }
            | Expr::Facts(..)
            | Expr::Ring { .. },
            _,
        ) => tactic_against(cx, expr, &expected, named),
        (
            Expr::If {
                binder,
                cond,
                then,
                otherwise,
                ..
            },
            _,
        ) => check_if(cx, binder.as_ref(), cond, then, otherwise, &expected, named),
        // Elaborated as the nested form of its reading (`if_line.rs`).
        (Expr::IfLine { .. }, _) => if_line_against(cx, expr, &expected, named),
        (Expr::Lam(names, body, span), Value::Pi(_, Icit::Explicit, dom, cod, _)) => {
            cx.in_lambda(|cx| lambda_against(cx, expr, (names, body, *span), dom, cod, &expected))
        }
        (
            Expr::TypedLam(name, Mode::Explicit, ann, body, _),
            Value::Pi(_, Icit::Explicit, dom, cod, _),
        ) => {
            crate::membership::note_bounded(cx, name, body);
            cx.in_lambda(|cx| typed_lambda(cx, name, Icit::Explicit, ann, body, dom, cod))
        }
        (Expr::Lam(names, _, span), _) => lambda_at_non_function(cx, expr, names, *span, &expected),
        (Expr::Var(name), Value::Eq(_, a, b))
            if name.text == "byComputing" && cx.lookup("byComputing").is_none() =>
        {
            rfl_against_equation(cx, name, (a, b), &expected)
        }
        (Expr::Var(name), _)
            if name.text == "byComputing" && cx.lookup("byComputing").is_none() =>
        {
            rfl_against_other(cx, name, &expected)
        }
        (Expr::List(items, span), Value::Data(d, params)) if is_non_empty_list(cx, *d) => {
            warn_range_in_brackets(cx, items);
            non_empty_literal(cx, items, *span, *d, &params[0])
        }
        (_, Value::Data(d, params))
            if generator_call(expr) && is_vec(cx, *d) && params.len() == 2 =>
        {
            Err(vec_for_item(expr.span()))
        }
        (Expr::List(items, span), Value::Data(d, params))
            if is_vec(cx, *d) && params.len() == 2 =>
        {
            warn_range_in_brackets(cx, items);
            vec_literal(cx, items, *span, *d, &expected)
        }
        (Expr::List(items, _), Value::Data(d, params)) => {
            list_literal(cx, expr, items, (*d, params), &expected, named)
        }
        // A constructor of a proposition where a test fact is expected
        // builds what the test reads as (docs/proposals/bool-as-proposition.md
        // §6.6): `Both x y` for `(a && b) = True`.
        (Expr::Var(_) | Expr::App(..), Value::Eq(..))
            if let Some(term) = ctor_reading(cx, expr, &expected)? =>
        {
            Ok(term)
        }
        (Expr::Var(_) | Expr::App(..), Value::Data(..) | Value::Pi(_, Icit::Explicit, _, _, _)) => {
            match ctor_head_of(cx, expr)? {
                // A constructor where an effectful function is expected
                // (`List.map Succ xs`) is a pure function, made to fit the
                // row by `compare` (SW-393).
                Some(d)
                    if Some(d) != cx.g().env.registry().data(Builtin::Comp)
                        && returns_computation(cx, &expected)? =>
                {
                    fallback_named(cx, expr, &expected, named)
                }
                Some(_) => ctor_head_against(cx, expr, &expected),
                None => fallback_named(cx, expr, &expected, named),
            }
        }
        // A record literal where a test fact is expected builds the record
        // its test reads as (§6.6).
        (Expr::Record { base: None, .. }, Value::Eq(..))
            if let Some(term) = record_reading(cx, expr, &expected)? =>
        {
            Ok(term)
        }
        (Expr::Record { base, fields, .. }, _) => {
            records::check_record(cx, base.as_deref(), fields, &expected)
        }
        (
            Expr::CtorFields {
                ctor,
                base: None,
                fields,
                span,
                ..
            },
            _,
        ) => ctor_fields_against(cx, ctor, fields, *span, &expected),
        (Expr::CtorFields { .. }, _) => check_inner(cx, &records::ctor_update(expr), &expected),
        // A quotient form, with the expected type to find its implicit
        // arguments from.
        (Expr::Var(_) | Expr::App(..), _) if crate::quot::applied(cx, expr).is_some() => {
            quotient_against(cx, expr, &expected)
        }
        // A text literal where a `new` type is expected
        // (docs/proposals/microtypes-2.md, D3829).
        (Expr::Str(s, _), Value::Data(d, _)) if g.data(*d).new_type() => {
            match new_type_text(cx, expr, s, &expected)? {
                Some(term) => Ok(term),
                None => fallback_named(cx, expr, &expected, named),
            }
        }
        _ => fallback_named(cx, expr, &expected, named),
    }
}

/// `fun x y => body` where a function is expected.
#[inline(never)]
fn lambda_against(
    cx: &mut Ctx,
    expr: &Expr,
    (names, body, span): (&[AstName], &Expr, Span),
    dom: &Value,
    cod: &Closure,
    expected: &Value,
) -> Result<Term> {
    if let [name] = names {
        crate::membership::note_bounded(cx, name, body);
    }
    explicit_lambda(cx, expr, (names, body, span), dom, cod, expected)
        .map_err(|error| fun_parameter_note(cx, names, error))
}

/// A lambda where something other than a function is expected.
#[cold]
#[inline(never)]
fn lambda_at_non_function(
    cx: &mut Ctx,
    expr: &Expr,
    names: &[AstName],
    span: Span,
    expected: &Value,
) -> Result<Term> {
    lambda_not_function(cx, expr, names, span, expected)
        .map_err(|error| fun_parameter_note(cx, names, error))
}

/// A tactic (`rewrite`, `omega`, `cases`, `facts`, `ring`), checked as a
/// proof of `expected` and lifted out as one.
#[inline(never)]
fn tactic_against(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    use crate::lift::inside_proof;
    // A closure each, so that one tactic's frame doesn't hold the others'.
    let proof = match expr {
        Expr::Rewrite { .. } => inside_proof(cx, named, |cx| {
            crate::rewrite::check_rewrite(cx, expr, expected)
        }),
        Expr::Omega { .. } => inside_proof(cx, named, |cx| {
            crate::omega::check_omega(cx, expr, expected)
        }),
        Expr::Cases { .. } => inside_proof(cx, named, |cx| {
            crate::cases::check_cases(cx, expr, expected)
        }),
        Expr::Facts(..) => inside_proof(cx, named, |cx| {
            crate::facts::check_facts(cx, expr, expected)
        }),
        Expr::Ring { .. } => {
            inside_proof(cx, named, |cx| crate::ring::check_ring(cx, expr, expected))
        }
        _ => unreachable!("a tactic"),
    }?;
    crate::lift::lift_proof(cx, proof, named)
}

/// `()` where a proof of the proposition `Unit` is wanted: its one proof,
/// `Trivial`.
#[inline(never)]
fn trivial(cx: &mut Ctx) -> Result<Term> {
    let (unit, trivial) = builtin_ctor(cx, Builtin::Trivial)?;
    Ok(Term::Ctor(unit, trivial, Vec::new()))
}

#[inline(never)]
fn pure_let_term(
    cx: &mut Ctx,
    name: &AstName,
    ty: Option<&Expr>,
    value: &Expr,
    body: &Expr,
    named: &Value,
) -> Result<Term> {
    Ok(effects::pure_let(cx, name, ty, value, body, Some(named))?.0)
}

/// A tuple where a test fact is expected: the tuple its test reads as, or
/// `None` if it reads as none.
#[inline(never)]
fn tuple_reading(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    let Some(found) = crate::reading::for_tuple(cx, expected, expr.span())? else {
        return Ok(None);
    };
    let term = check_inner(cx, expr, &found.prop)?;
    found.backward(cx, term).map(Some)
}

/// A constructor of a proposition where a test fact is expected: what the
/// test reads as, or `None` if `expr` isn't one or the fact reads as none.
#[inline(never)]
fn ctor_reading(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    let Some((d, _, _)) = ctor_head(cx, expr)? else {
        return Ok(None);
    };
    let Some(found) = crate::reading::for_ctor(cx, d, expected, expr.span())? else {
        return Ok(None);
    };
    let term = check_inner(cx, expr, &found.prop)?;
    found.backward(cx, term).map(Some)
}

/// A record literal where a test fact is expected: the record its test
/// reads as, or `None` if it reads as none.
#[inline(never)]
fn record_reading(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    let Some(found) = crate::reading::for_record(cx, expected, expr.span())? else {
        return Ok(None);
    };
    let term = check_inner(cx, expr, &found.prop)?;
    found.backward(cx, term).map(Some)
}

/// The data type of the constructor at the head of `expr`, if it is one.
#[inline(never)]
fn ctor_head_of(cx: &Ctx, expr: &Expr) -> Result<Option<DataId>> {
    Ok(ctor_head(cx, expr)?.map(|(d, _, _)| d))
}

/// `expr`, a constructor applied to arguments, checked against `expected`.
#[inline(never)]
fn ctor_head_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (d, c, args) = ctor_head(cx, expr)?.expect("a constructor at the head");
    ctor_against(cx, d, c, &args, expected)
}

/// A tuple where a data type that is neither a pair nor a proof is expected.
#[cold]
#[inline(never)]
fn tuple_not_pair(cx: &Ctx, span: Span, expected: &Value) -> Diagnostic {
    let shown = cx.show(expected);
    let mut e = Diagnostic::error(
        "E-TYPE-MISMATCH",
        format!("expected `{shown}`, but a tuple builds a pair or a proof of `∧` or `∃`"),
    )
    .with_label(span, "this tuple");
    if let Some(note) = tuple_target_note(cx, expected, TupleNote::Value) {
        e = e.with_note(note);
    }
    e
}

#[inline(never)]
fn literal_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (k, negative) = crate::numbers::literal(expr).expect("a number literal");
    crate::numbers::check_literal(cx, k, negative, expected)
}

#[inline(never)]
fn decimal_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (text, negative) = crate::numbers::decimal(expr).expect("a decimal literal");
    crate::numbers::check_decimal(cx, text, negative, expected)
}

/// A range checked against `List Int`: its ends are `Int`s, numerals too.
#[inline(never)]
fn int_range_against(
    cx: &mut Ctx,
    op: BinOp,
    a: &Expr,
    b: &Expr,
    expected: &Value,
) -> Result<Term> {
    let call = range_call(op, a, b, true);
    check(cx, &call, expected).map_err(|e| range_error_note(e, op, a, b, true))
}

#[inline(never)]
fn set_operator_against(
    cx: &mut Ctx,
    op: BinOp,
    a: &Expr,
    b: &Expr,
    span: Span,
    expected: &Value,
) -> Result<Term> {
    Ok(crate::set_operators::elaborate(cx, op, a, b, span, Some(expected))?.0)
}

#[inline(never)]
fn arithmetic_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    Ok(crate::numbers::group(cx, expr, Some(expected))?.0)
}

/// An `if` on one line, elaborated as the nested form of its reading
/// (`if_line.rs`).
#[inline(never)]
fn if_line_against(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    let row = effects::Row::empty();
    crate::if_line::elaborate(cx, expr, &row, expected, |cx, nested| {
        check(cx, nested, named)
    })
}

/// A text literal where a `new` type is expected (docs/proposals/microtypes-2.md,
/// D3829), or `None` if the type doesn't take one.
#[inline(never)]
fn new_type_text(cx: &mut Ctx, expr: &Expr, s: &str, expected: &Value) -> Result<Option<Term>> {
    let shown = format!("{s:?}");
    crate::new_types::literal(cx, expected, &shown, |cx, field| check(cx, expr, field))
}

/// `()` where a type is expected: the type `Unit`.
#[inline(never)]
fn unit_type(cx: &mut Ctx, expected: &Value) -> Result<Term> {
    let unit = builtin_data(cx, Builtin::UnitType)?;
    let found = Value::Sort(Sort::Type(0));
    if cx.unify(&found, expected)? {
        Ok(Term::Data(unit, Vec::new()))
    } else {
        Err(cx.mismatch(expected, &found))
    }
}

/// `_` checked against `expected`: an unknown of that type.
#[inline(never)]
fn hole_against(cx: &mut Ctx, expected: &Value) -> Result<Term> {
    let hole = cx.fresh_meta_of(expected);
    if let Some(log) = cx.e.decl.hole_log.borrow_mut().as_mut() {
        log.push((hole.clone(), cx.level(), expected.clone()));
    }
    if crate::patlet::proposition(cx, expected)?
        && let Term::Meta(m) = hole.spine().0
    {
        cx.e.attempt.proof_holes.borrow_mut().insert(*m);
    }
    Ok(hole)
}

/// `(A, B)` where a type is expected: `Pair A B`.
#[inline(never)]
fn tuple_type(cx: &mut Ctx, a: &Expr, b: &Expr, expected: &Value) -> Result<Term> {
    let (term, ty) = type_tuple(cx, a, b)?;
    if cx.unify(&ty, expected)? {
        Ok(term)
    } else {
        Err(cx.mismatch(expected, &ty))
    }
}

/// Which link of a proof chain the data type `d` is, if either: a proof of
/// `∧` or of `∃`, which a tuple builds and opens.
fn proof_chain(cx: &Ctx, d: DataId) -> Option<Builtin> {
    let g = cx.g();
    let registry = g.env.registry();
    if registry.is_data(Builtin::And, d) {
        Some(Builtin::And)
    } else if registry.is_data(Builtin::Exists, d) {
        Some(Builtin::Exists)
    } else {
        None
    }
}

/// What each of the first `count` parts of a tuple proving `goal` gives,
/// then the rest as one part, for E-TUPLE-PARTS's list: the chain read with
/// its witnesses as the names they're bound to (`n > 2`, not `7 > 2`).
/// `None` if the chain is shorter than `count` read that way.
fn chain_parts(cx: &mut Ctx, goal: &Value, count: usize) -> Result<Option<Vec<String>>> {
    let g = cx.g();
    let mark = cx.mark();
    let mut parts = Vec::new();
    let mut goal = goal.clone();
    let result = (|| {
        for _ in 0..count {
            let Value::Data(d, params) = force(&g, goal.clone())? else {
                return Ok(None);
            };
            goal = match proof_chain(cx, d) {
                Some(Builtin::Exists) => {
                    let x: Name = match force(&g, params[1].clone())? {
                        Value::Lam(x, _, _, _) => x,
                        _ => "x".into(),
                    };
                    parts.push(format!("a value for `{x}`"));
                    cx.bind_hidden(x, params[0].clone());
                    let var = cx.last_var();
                    apply(&g, params[1].clone(), var)?
                }
                Some(_) => {
                    parts.push(format!("a proof of `{}`", cx.show(&params[0])));
                    params[1].clone()
                }
                None => return Ok(None),
            };
        }
        parts.push(format!("a proof of `{}`", cx.show(&goal)));
        Ok(Some(parts))
    })();
    cx.reset(mark);
    result
}

/// The tuple `expr` where a proof of `∧` or `∃` is expected: `Both a b` or
/// `Witness a b`, exactly the term the constructor written out gives, so a
/// proof keeps its hash whichever way it is written. A longer tuple nests to
/// the right, as a chain `∃ x => A ∧ B` does: `(x, a, b)` is
/// `Witness x (Both a b)`. The last part stands for the rest of the chain.
#[inline(never)]
fn proof_tuple(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let g = cx.g();
    let total = tuple_parts(expr);
    // The links walked so far, outermost first: each one's data type and
    // the term of its first part.
    let mut links: Vec<(DataId, Term)> = Vec::new();
    let mut rest = expr;
    let mut goal = expected.clone();
    while let Expr::Tuple(a, b, _) = unbracket(rest) {
        let forced = force(&g, goal.clone())?;
        let Value::Data(d, params) = &forced else {
            break;
        };
        let Some(link) = proof_chain(cx, *d) else {
            break;
        };
        let first = check(cx, a, &params[0])?;
        goal = match link {
            Builtin::Exists => {
                let witness = cx.eval(&first)?;
                apply(&g, params[1].clone(), witness)?
            }
            _ => params[1].clone(),
        };
        links.push((*d, first));
        rest = b;
    }
    let forced = force(&g, goal.clone())?;
    if let Expr::Tuple(..) = unbracket(rest)
        && !matches!(forced, Value::Neutral(Head::Meta(_), _))
        && !matches!(&forced, Value::Pi(_, icit, _, _, _) if icit.is_implicit())
        // A test fact that reads as a chain takes the rest as a tuple too.
        && !matches!(&forced, Value::Eq(..)
            if matches!(crate::reading::for_tuple(cx, &forced, expr.span()), Ok(Some(_))))
    {
        let takes = links.len() + 1;
        let error = cx.error(
            "E-TUPLE-PARTS",
            format!("this gives {total} parts, but the goal takes {takes}"),
            format!("this proves `{}`", cx.show(expected)),
        );
        let Some(parts) = chain_parts(cx, expected, links.len())? else {
            return Err(error);
        };
        let list: String = (parts.iter().enumerate())
            .map(|(i, part)| format!("\n  {}. {part}", i + 1))
            .collect();
        return Err(error.with_note(format!(
            "a tuple proves a chain of `∃` and `∧` one part at a time, from the outside in:{list}"
        )));
    }
    let last_stands_for_rest = matches!(
        &forced,
        Value::Data(d, _) if proof_chain(cx, *d).is_some()
    );
    let mut term = check(cx, rest, &goal).map_err(|error| {
        if last_stands_for_rest && !matches!(unbracket(rest), Expr::Tuple(..)) {
            error.with_note(format!(
                "the last of these {total} parts must prove all of `{}`",
                cx.show(&goal)
            ))
        } else {
            error
        }
    })?;
    for (d, first) in links.into_iter().rev() {
        term = Term::ctor(d, 0, vec![first, term]);
    }
    Ok(term)
}

/// How many parts the tuple `expr` has, nesting to the right: 3 for
/// `(a, b, c)`.
fn tuple_parts(expr: &Expr) -> usize {
    match unbracket(expr) {
        Expr::Tuple(_, b, _) => 1 + tuple_parts(b),
        _ => 1,
    }
}

/// `expr` without the brackets written around it.
fn unbracket(mut expr: &Expr) -> &Expr {
    while let Expr::Bracketed(inner, _) = expr {
        expr = inner;
    }
    expr
}

/// `(a, b)` where a `Pair` with parameters `params` is expected:
/// `MkPair a b`.
#[inline(never)]
fn pair_literal(cx: &mut Ctx, a: &Expr, b: &Expr, params: &[Value]) -> Result<Term> {
    let (pair, mk) = builtin_ctor(cx, Builtin::MkPair)?;
    let a = check(cx, a, &params[0])?;
    let b = check(cx, b, &params[1])?;
    Ok(Term::ctor(pair, mk, vec![a, b]))
}

/// `expr` checked against a function type whose parameter is implicit
/// (`icit`): the parameter is introduced for it.
#[inline(never)]
fn implicit_lambda(
    cx: &mut Ctx,
    expr: &Expr,
    x: &Name,
    icit: Icit,
    dom: &Value,
    cod: &Closure,
) -> Result<Term> {
    let mark = cx.mark();
    cx.bind_hidden(x.clone(), dom.clone());
    let var = cx.last_var();
    let result = check(cx, expr, &cod.apply(&cx.g(), var)?);
    cx.reset(mark);
    Ok(Term::Lam(
        x.clone(),
        icit,
        Rc::new(result?),
        ProofMark::Unknown,
    ))
}

/// The lambda `expr` (`names => body`, at `span`) checked against an
/// explicit function type, `expected`, from `dom` to `cod`.
#[inline(never)]
fn explicit_lambda(
    cx: &mut Ctx,
    expr: &Expr,
    (names, body, span): (&[AstName], &Expr, Span),
    dom: &Value,
    cod: &Closure,
    expected: &Value,
) -> Result<Term> {
    if expr.section_name().is_some() {
        // What the section takes isn't known yet: it waits (K3).
        if let Some(term) = crate::dot::queue_section(cx, expr, dom, expected)? {
            return Ok(term);
        }
        if let Some(term) = crate::dot::section_partial(cx, expr, dom, expected)? {
            return Ok(term);
        }
    }
    let shadowed = lambda_shadow(cx, names, span)?;
    let Some((first, rest)) = names.split_first() else {
        debug_assert!(false, "a lambda has parameters");
        return Err(
            Diagnostic::error("E-INTERNAL", "internal error: a lambda with no parameters")
                .with_label(span, "here")
                .with_note("this is a bug in the compiler, not in your program"),
        );
    };
    let mark = cx.mark();
    let var = cx.fresh_var(dom);
    // A lambda checked against the statement `∀ x, p x` has its body checked
    // against `p x` (`Ctx::statement`).
    let saved_statement = cx.statement.clone();
    let under = (saved_statement.as_ref())
        .filter(|s| s.at == span && s.level == cx.level())
        .and_then(|s| match s.term.strip_loc() {
            Term::Pi(_, Icit::Explicit, written, cod, _) => Some((
                written.clone(),
                Statement {
                    term: cod.clone(),
                    level: s.level + 1,
                    at: if rest.is_empty() { body.span() } else { span },
                    outer: None,
                },
            )),
            _ => None,
        });
    // The parameter's type as the statement writes it, for a `?` that is
    // an argument of a call of it (`parameter_statement`).
    let (written, under) = match under {
        Some((written, under)) => (Some(written), Some(under)),
        None => (None, None),
    };
    let params = cx.statement_params.len();
    if let Some(written) = written {
        cx.statement_params.push((cx.level(), written));
    }
    cx.bind(&first.text, dom.clone());
    cx.statement = under.map(Rc::new);
    let cod = cod.apply(&cx.g(), var)?;
    note_binder_step(cx, StepForm::Lambda, first.span, None, expected, &cod);
    let check_body = |cx: &mut Ctx| {
        let result = if rest.is_empty() {
            settle_section_comparison(cx, first, body, &cod)
                .and_then(|()| check(cx, body, &cod))
                .and_then(|term| {
                    crate::lint::note_composition(cx, expr, dom, &cod)?;
                    Ok(term)
                })
        } else {
            check(
                cx,
                &Expr::Lam(rest.to_vec(), Box::new(body.clone()), span),
                &cod,
            )
        };
        cx.reset(mark);
        cx.statement = saved_statement;
        cx.statement_params.truncate(params);
        result
    };
    let result = match &shadowed {
        None => check_body(cx),
        Some(shadowed) => crate::queue::framed(cx, check_body, |_| ShadowFrame {
            shadowed: shadowed.clone(),
        }),
    };
    Ok(Term::Lam(
        first.text.as_str().into(),
        Icit::Explicit,
        Rc::new(result?),
        ProofMark::Unknown,
    ))
}

/// Whether `a` and `b`, closed (no unknown or variable left in either),
/// compute to the same value as the kernel computes them: evaluated
/// unglued, each call running once. Glued, unification compares calls by
/// their lazily kept unfoldings and can compute the same call many times
/// over: a parser's run against the tree it gives cost 91M steps glued and
/// 2.9M unglued (SW-4536). The kernel checks a closed `byComputing` the
/// same way (`check_defs`, SW-3930), so a `true` here is what it will
/// accept. A `false` leaves the answer, and any message, to unification.
///
/// It must never cost unification its answer (SW-4561). So the sides are
/// read back as written, computing nothing; a side with a variable in it
/// is left to unification, as the kernel checks one glued (`x * count
/// 100000000` against `f x` would compute `count 100000000` unglued); and
/// the comparison is an attempt with the operation's limits, so running
/// out of steps, size or frames is a `false` that leaves the operation's
/// budget as it was. Running out of stack is passed on, as for any attempt.
fn same_unglued(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    // Exactly alike (`countdown 0 100000000` against itself) convert without
    // running anything.
    if stitchwort_core::value::same_value(a, b) {
        return Ok(true);
    }
    let closed = |cx: &Ctx, v: &Value| -> Result<Option<Term>> {
        let term = stitchwort_core::value::quote_as_written(&cx.g(), cx.level(), v)?;
        let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
        let open = term.subterms().any(|(t, binders)| match t {
            Term::Meta(_) => true,
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i >= binders,
            _ => false,
        });
        Ok((!open).then_some(term))
    };
    let (Some(ta), Some(tb)) = (closed(cx, a)?, closed(cx, b)?) else {
        return Ok(false);
    };
    let g = cx.g();
    let budget = &g.machine.budget;
    let was = g.machine.glue.replace(false);
    let same = budget.aside(budget.limits(), || {
        let a = eval(&g, &cx.env, &ta)?;
        let b = eval(&g, &cx.env, &tb)?;
        stitchwort_core::value::conv(&g, cx.level(), &a, &b)
    });
    g.machine.glue.set(was);
    match same {
        // Running out of stack (passed on), being cancelled or passing the
        // deadline leaves the operation without an answer: it is exhausted,
        // or the deadline's error is passed on as it would be found again.
        Err(e) if e != ResourceError::Deadline && budget.exhausted().is_none() => Ok(false),
        same => Ok(same?),
    }
}

/// The builtin `byComputing` checked against the equation `a = b`.
#[inline(never)]
fn rfl_against_equation(
    cx: &mut Ctx,
    name: &AstName,
    (a, b): (&Value, &Value),
    expected: &Value,
) -> Result<Term> {
    cx.e.note_builtin(name);
    if same_unglued(cx, a, b)?
        || crate::undo::unify(cx, a, b)?
        || crate::lift::await_helpers(cx, a, b, crate::lift::Failure::Refl)?
        || refl_after_instances(cx, a, b)?
        || crate::queue::compare_waiting(cx, a, b, crate::queue::Failure::Refl)?
    {
        Ok(Term::Refl)
    } else if let Some(term) = crate::abstract_types::closed_sealed_refl(cx, a, b, expected)? {
        Ok(term)
    } else if let Some(term) = refl_refined_again(cx, expected)? {
        Ok(term)
    } else if cx.e.only_tested() {
        Err(Diagnostic::error(
            "E-REFL",
            "`byComputing` can't prove this",
        ))
    } else {
        // The message shows the sides as the failed comparison left
        // them.
        cx.unify(a, b)?;
        Err(refl_error(cx, a, b))
    }
}

/// `byComputing` after it failed on `a = b`, in an arm of a `match` whose
/// scrutinee is still in it: on the equation rewritten along the `match`'s
/// ([`Ctx::refined_again`]).
fn refl_refined_again(cx: &mut Ctx, expected: &Value) -> Result<Option<Term>> {
    if cx.scrutinees.is_empty() && cx.unread_scrutinees.is_empty() {
        return Ok(None);
    }
    cx.refined_again(expected, &|cx, goal| {
        let g = cx.g();
        match force(&g, goal.clone())? {
            Value::Eq(_, a, b) if crate::undo::unify(cx, &a, &b)? => Ok(Term::Refl),
            _ => Err(Diagnostic::error(
                "E-REFL",
                "`byComputing` can't prove this",
            )),
        }
    })
}

/// The builtin `byComputing` checked against `expected`, which isn't an equation.
/// Against the proposition `Unit` (`expected` is forced, so a call of a `Prop`
/// definition whose arm is `Unit` counts) it is `Unit`'s one value, as `()`
/// is: the `Void`/`Unit` counterpart of proving `True = True` (SW-6847).
#[inline(never)]
fn rfl_against_other(cx: &mut Ctx, name: &AstName, expected: &Value) -> Result<Term> {
    cx.e.note_builtin(name);
    if let Value::Data(d, _) = expected
        && cx.g().env.registry().is_data(Builtin::Unit, *d)
    {
        return trivial(cx);
    }
    // The expected type is a placeholder its check hasn't filled (a
    // number group waiting for its type, stage 4): `byComputing` is `?x = ?x`,
    // compared with it, which waits for it (stage 6).
    if crate::queue::headed_by_pending(cx, expected)? {
        let ty = cx.fresh_meta();
        let ty = cx.eval(&ty)?;
        let x = cx.fresh_meta_of(&ty);
        let x = cx.eval(&x)?;
        let eq = Value::Eq(
            Rc::new(ty).into(),
            Rc::new(x.clone()).into(),
            Rc::new(x).into(),
        );
        return compare(cx, Term::Refl, &eq, expected);
    }
    Err(cx.error(
        "E-TYPE-MISMATCH",
        "type mismatch",
        format!(
            "`byComputing` proves an equation or `Unit`, but the expected type is `{}`",
            cx.show(expected)
        ),
    ))
}

/// The list literal `expr`, with `items`, checked against `expected`, the
/// data type `d` applied to `params` (named `named`).
#[inline(never)]
fn list_literal(
    cx: &mut Ctx,
    expr: &Expr,
    items: &[Expr],
    (d, params): (DataId, &[Value]),
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    warn_range_in_brackets(cx, items);
    let (list, nil) = builtin_ctor(cx, Builtin::Nil)?;
    let (_, cons) = builtin_ctor(cx, Builtin::Cons)?;
    if d != list {
        return fallback_named(cx, expr, expected, named);
    }
    let elem = params[0].clone();
    // In order: a number literal in an item waits while the element
    // type is unknown (K4), so a later item can still say it. A
    // `..xs` item is a list of the same type (docs/proposals/
    // list-spread.md).
    let mut parts: Vec<ListPart> = Vec::new();
    for item in items {
        if let Expr::Spread(list_expr, _) = item {
            let term = spread(cx, list_expr, expected, &elem)?;
            parts.push(ListPart::Spread(term));
        } else {
            let term = check(cx, item, &elem)?;
            match parts.last_mut() {
                Some(ListPart::Items(run)) => run.push(term),
                _ => parts.push(ListPart::Items(vec![term])),
            }
        }
    }
    // A long literal would be a `Cons` chain as deep as it is long,
    // and every pass over terms recurses on that depth (the checker,
    // zonking, lowering, code generation, …): so it's cut into chunks
    // joined by a balanced tree of `append`s, which is as deep as a
    // chunk plus the logarithm of their number (SW-62).
    // Chunking is a fallback: evaluating the `append`s costs about
    // 200 steps an element, so a literal that fits the stack as one
    // chain stays one (SW-332: `byComputing` on a 20,000-element literal got
    // six times dearer).
    let count: usize = parts
        .iter()
        .map(|p| match p {
            ListPart::Items(run) => run.len(),
            ListPart::Spread(_) => 0,
        })
        .sum();
    let chunk = if count <= cx.e.options.limits.stack / LITERAL_BYTES {
        usize::MAX
    } else {
        LITERAL_CHUNK
    };
    let append = |cx: &mut Ctx| -> Result<Term> {
        Ok(Term::app_icit(
            Term::Def(builtin_def(cx, Builtin::Append)?),
            cx.quote_folded(&elem)?,
            Icit::Implicit,
        ))
    };
    // Built from the right: `rest` is what follows the part, none
    // at the end, where a run ends in `Nil` and a spread is the tail
    // itself.
    let mut rest: Option<Term> = None;
    for part in parts.into_iter().rev() {
        rest = Some(match (part, rest) {
            (ListPart::Spread(term), None) => term,
            (ListPart::Spread(term), Some(rest)) => {
                let append = append(cx)?;
                Term::app(Term::app(append, term), rest)
            }
            (ListPart::Items(run), rest) => {
                let mut chunks: Vec<Term> = run
                    .chunks(chunk)
                    .map(|chunk| {
                        let mut term = match (&rest, run.len() <= chunk.len()) {
                            (Some(rest), true) => rest.clone(),
                            _ => Term::Ctor(list, nil, Vec::new()),
                        };
                        for item in chunk.iter().rev() {
                            term = Term::ctor(list, cons, vec![item.clone(), term]);
                        }
                        term
                    })
                    .collect();
                if chunks.len() > 1 {
                    let append = append(cx)?;
                    while chunks.len() > 1 {
                        let mut joined = Vec::with_capacity(chunks.len().div_ceil(2));
                        let mut pairs = chunks.into_iter();
                        while let Some(a) = pairs.next() {
                            joined.push(match pairs.next() {
                                Some(b) => Term::app(Term::app(append.clone(), a), b),
                                None => a,
                            });
                        }
                        chunks = joined;
                    }
                }
                let built = chunks
                    .pop()
                    .unwrap_or_else(|| Term::Ctor(list, nil, Vec::new()));
                match rest {
                    // A run short enough to be one chunk has `rest`
                    // as its tail already.
                    Some(rest) if run.len() > chunk => {
                        let append = append(cx)?;
                        Term::app(Term::app(append, built), rest)
                    }
                    _ => built,
                }
            }
        });
    }
    Ok(rest.unwrap_or_else(|| Term::Ctor(list, nil, Vec::new())))
}

/// Constructor `c` of `d` applied to `args`, checked against `expected`.
#[inline(never)]
fn ctor_against(
    cx: &mut Ctx,
    d: DataId,
    c: usize,
    args: &[CtorArg],
    expected: &Value,
) -> Result<Term> {
    let (term, ty) = ctor_app(cx, d, c, args, Some(expected))?;
    if cx.unify(&ty, expected)? {
        Ok(term)
    } else {
        Err(cx.mismatch(expected, &ty))
    }
}

/// A constructor with its fields named (`Ctor { f = x }`), checked against
/// `expected`.
#[inline(never)]
fn ctor_fields_against(
    cx: &mut Ctx,
    ctor: &AstName,
    fields: &[(AstName, Expr)],
    span: Span,
    expected: &Value,
) -> Result<Term> {
    match records::ctor_fields(cx, ctor, fields, span, Some(expected))? {
        records::Construction::Positional(positional) => check_inner(cx, &positional, expected),
        records::Construction::Argument(positional, hint) => check_inner(cx, &positional, expected)
            .map_err(|e| match &hint {
                Some(hint) => hint.apply(e),
                None => e,
            }),
        records::Construction::Defaults(d, c) => {
            Ok(crate::defaults::ctor_with_defaults(cx, d, c, fields, Some(expected))?.0)
        }
    }
}

/// A quotient form, with the expected type to find its implicit arguments
/// from.
#[inline(never)]
fn quotient_against(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    let (form, args) = crate::quot::applied(cx, expr).expect("just checked");
    let (term, ty) = crate::quot::elaborate(cx, form, &args, Some(expected))?;
    compare(cx, term, &ty, expected)
}

/// `'a'` is `MkChar 97 byComputing`: the kernel checks that 97 is a scalar value by
/// computing `isScalar 97`.
fn char_term(cx: &Ctx, c: char) -> Result<Term> {
    let (char_data, mk_char) = builtin_ctor(cx, Builtin::MkChar)?;
    let code = Term::Nat(Rc::new(u32::from(c).into()));
    Ok(Term::ctor(char_data, mk_char, vec![code, Term::Refl]))
}

/// The longest range the `W-RANGE-IN-BRACKETS` note quotes back; longer ones
/// get the generic wording.
const RANGE_QUOTE_MAX: usize = 40;

/// The code of `W-RANGE-IN-BRACKETS`.
const RANGE_IN_BRACKETS: &str = "W-RANGE-IN-BRACKETS";

/// `W-RANGE-IN-BRACKETS`: a list literal whose only item is a range is a
/// list of one list, which is almost never meant (docs/proposals/ranges.md
/// §5). `[(0 ..< n)]` says it is.
fn warn_range_in_brackets(cx: &Ctx, items: &[Expr]) {
    let [range @ Expr::Binary(BinOp::Range | BinOp::RangeThrough, ..)] = items else {
        return;
    };
    let span = items[0].span();
    let mut seen = cx.e.attempt.lambda_warnings.borrow_mut();
    if seen
        .iter()
        .any(|w| w.code == RANGE_IN_BRACKETS && w.labels.first().is_some_and(|l| l.span == span))
    {
        return;
    }
    // The elaborator has no source text (`negative_argument_note`), so the
    // range is shown from its syntax tree, as `queue::syntax` prints it.
    let written = crate::queue::syntax(range);
    let note = if written.contains('\n') || written.chars().count() > RANGE_QUOTE_MAX {
        "write `0 ..< n` for the numbers, or `[(0 ..< n)]` if a list holding a list is meant"
            .to_string()
    } else {
        format!(
            "write `{written}` for the numbers, or `[({written})]` if a list holding a list is meant"
        )
    };
    seen.push(
        Diagnostic::warning(
            RANGE_IN_BRACKETS,
            "this is a list with one element, the range inside the brackets; a range is already a list, so drop the brackets",
        )
        .with_label(span, "this range is the list's only element")
        .with_note(note),
    );
}

/// `Std.List.range a b`, or `Std.Int.range` when `int`; `b + 1` for `a ..= b`.
fn range_call(op: BinOp, a: &Expr, b: &Expr, int: bool) -> Expr {
    let span = a.span().to(b.span());
    let end = match op {
        BinOp::RangeThrough => Expr::Binary(
            BinOp::Add,
            Box::new(b.clone()),
            Box::new(Expr::Num(1u32.into(), b.span())),
            b.span(),
        ),
        _ => b.clone(),
    };
    Expr::App(
        Box::new(Expr::App(
            Box::new(Expr::Var(AstName {
                text: if int {
                    "Std.Int.range"
                } else {
                    "Std.List.range"
                }
                .to_string(),
                span,
            })),
            Box::new(a.clone()),
        )),
        Box::new(end),
    )
}

/// Whether `ty` is `List Int`: what makes the numeral ends of a range `Int`
/// (SW-5407).
fn is_int_list(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let Some(int) = g.env.registry().loaded_data(Builtin::Int) else {
        return Ok(false);
    };
    let Value::Data(d, params) = force(&g, ty.clone())? else {
        return Ok(false);
    };
    if !g.env.registry().is_data(Builtin::List, d) {
        return Ok(false);
    }
    let Some(elem) = params.first() else {
        return Ok(false);
    };
    Ok(matches!(force(&g, elem.clone())?, Value::Data(e, _) if e == int))
}

/// `a ..< b` is `List.range a b`, and `a ..= b` is `List.range a (b + 1)`
/// (docs/proposals/ranges.md §6.2). They are calls of the definition, not its
/// unfolding, so goals and messages print them back as ranges. On `Int`
/// ends they are `Int.range` (§7), and on a `new` type over `Nat` the `Nat`
/// range mapped through its constructor.
fn range(cx: &mut Ctx, op: BinOp, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    if let Some(ranged) = crate::new_types::range(cx, op, a, b)? {
        return Ok(ranged);
    }
    let int = is_int_range(cx, a, b)?;
    let call = range_call(op, a, b, int);
    infer(cx, &call).map_err(|e| range_error_note(e, op, a, b, int))
}

/// `e`, from elaborating a range, with a note when it is a mismatch at an
/// end. Only an end that isn't a number: a mismatch inside an operand
/// (`xs ++ 0 ..< 2` reads as `(xs ++ 0) ..< 2`) is its own error.
fn range_error_note(e: Diagnostic, op: BinOp, a: &Expr, b: &Expr, int: bool) -> Diagnostic {
    let at_operand = e
        .labels
        .iter()
        .any(|l| l.span == a.span() || l.span == b.span());
    if e.code == "E-TYPE-MISMATCH" && at_operand {
        let symbol = op.symbol();
        e.with_note(if int {
            format!(
                "`{symbol}` with an `Int` end needs both ends `Int`: turn a `Nat` end into one with `.toInt`"
            )
        } else {
            format!(
                "`{symbol}` makes a list of numbers, and ranges exist for `Nat` and `Int` (and `new` types over `Nat`)"
            )
        })
    } else {
        e
    }
}

/// Whether an end of `a ..< b` is an `Int`: a negative numeral, or an
/// expression inferred as one and then forgotten, as
/// `new_types::range_type` does, so the range is elaborated once. A
/// numeral takes its type from the other end; an end that doesn't infer
/// decides nothing (its own error is reported when the range is built).
fn is_int_range(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<bool> {
    let Some(int) = cx.g().env.registry().loaded_data(Builtin::Int) else {
        return Ok(false);
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut found = false;
    for end in [a, b] {
        match crate::numbers::literal(end) {
            Some((_, true)) => {
                found = true;
                break;
            }
            Some((_, false)) => continue,
            None => {}
        }
        let ty = match infer(cx, end) {
            Ok((_, ty)) => ty,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => continue,
        };
        if matches!(force(&cx.g(), ty)?, Value::Data(d, _) if d == int) {
            found = true;
            break;
        }
    }
    snapshot.restore(cx);
    Ok(found)
}

/// `a ++ b`: `textAppend` for texts, `append` for lists, chosen by the type of
/// `a`. What in `a` can't say its type yet (a record literal, a `.field`, a
/// number) waits in the queue, so `a` is always inferred first and `b`
/// checked against it. While that type is an unknown, the choice waits for
/// it as a number group's operator does (stage 7, D2126): `1 ++ 2` is
/// reported once the `1` has taken its default, `Nat`.
fn append(cx: &mut Ctx, at: Span, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    let (a, ty) = infer(cx, a)?;
    let (a, ty) = insert(cx, a, ty)?;
    let b = check(cx, b, &ty)?;
    let joined = Append {
        a,
        b,
        ty: ty.clone(),
        at,
    };
    if let Value::Neutral(Head::Meta(_), _) = force(&cx.g(), ty.clone())? {
        let error = joined.error(cx);
        let term = crate::queue::queue(cx, Rc::new(joined), ty.clone(), ty.clone(), error)?;
        return Ok((term, ty));
    }
    Ok((joined.joined(cx)?, ty))
}

/// `a ++ b`, elaborated, of type `ty`: the call, once `ty` is known, or a
/// check queued until it is ([`append`]).
struct Append {
    a: Term,
    b: Term,
    ty: Value,
    /// The whole operation, where hover on its `++` finds the function.
    at: Span,
}

impl Append {
    /// The call that joins them, chosen by their type.
    fn joined(&self, cx: &Ctx) -> Result<Term> {
        let text = builtin_data(cx, Builtin::Text)?;
        let list = builtin_data(cx, Builtin::List)?;
        let head = match force(&cx.g(), self.ty.clone())? {
            Value::Data(d, _) if d == text => {
                let id = builtin_def(cx, Builtin::TextAppend)?;
                cx.e.note_operator(self.at, id);
                Term::Def(id)
            }
            Value::Data(d, params) if d == list => {
                let elem = cx.quote_folded(&params[0])?;
                let id = builtin_def(cx, Builtin::Append)?;
                cx.e.note_operator(self.at, id);
                Term::app_icit(Term::Def(id), elem, Icit::Implicit)
            }
            _ => return Err(self.error(cx)),
        };
        Ok(Term::app(Term::app(head, self.a.clone()), self.b.clone()))
    }

    /// What they are isn't a text or a list, or (while their type is an
    /// unknown, the error if it stays one) nothing says which.
    fn error(&self, cx: &Ctx) -> Diagnostic {
        if let Ok(Value::Neutral(Head::Meta(_), _)) = force(&cx.g(), self.ty.clone()) {
            return cx
                .error(
                    "E-TYPE-MISMATCH",
                    "`++` joins two texts or two lists",
                    "nothing here says whether this joins texts or lists",
                )
                .with_note("give one side a type: `(xs: List Nat) ++ ys`");
        }
        let other = cx.show(&self.ty);
        cx.error(
            "E-TYPE-MISMATCH",
            "`++` joins two texts or two lists",
            format!("this is {} `{}`", crate::article(&other), other),
        )
    }
}

impl crate::queue::Check for Append {
    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        Ok(crate::queue::Resumed::Done(self.joined(cx)?))
    }

    fn display(&self, cx: &Ctx) -> Option<String> {
        let a = cx.show(&cx.eval(&self.a).ok()?);
        let b = cx.show(&cx.eval(&self.b).ok()?);
        Some(format!("({a} ++ {b})"))
    }
}

/// `if c then a else b` is `ifThenElse c (_ => a) (_ => b)`, and
/// `if h : P then a else b` is `elimDec (decision for P) (h => a) (h => b)`.
/// The branches are functions so only the chosen one is evaluated.
///
/// `if c` with no binder where `c` isn't a `Bool` but a proposition is
/// `if _ : c` (as in Lean): `if x < y`. The `Bool` reading is tried first,
/// exactly as before, so a `Bool` condition elaborates as it always has;
/// only if it fails is everything it did undone and `c` tried as a
/// proposition. If that fails too, the `Bool` reading's error is reported,
/// unless `c` is a proposition with no decision procedure.
///
/// The branches are checked against `named`, the goal as written (`expected`
/// before it was forced), which `check` forces again: a `match` at the end
/// of a branch then sees a call of a `Prop` definition folded
/// ([`crate::matching::check_match_named`]).
pub(crate) fn check_if(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &Expr,
    otherwise: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    // In a `decreasing` definition the name is judged on the elaborated
    // branches, so it is noted after them.
    let decreasing = crate::logic::in_decreasing(cx);
    if let Some(h) = binder
        && !decreasing
    {
        note_if_name(cx, h, cond, then, otherwise, expected)?;
    }
    let term = check_if_branches(cx, binder, cond, then, otherwise, expected, named)?;
    if let Some(h) = binder
        && decreasing
        && cx.e.records_lint_facts()
        && !branches_use_proof(cx, &term)?
    {
        note_if_name(cx, h, cond, then, otherwise, expected)?;
    }
    Ok(term)
}

/// Whether an elaborated `if h:` (`elimDec d (h => a) (h => b)`) may use
/// `h` in a branch where the source doesn't: a recursive call's proof in a
/// `decreasing` definition, or `arithmetic` reading it from scope. The bare
/// `if` would bind that proof as `_`, and a used `_` gives the definition a
/// `%plain` form and states its `unfold` with it (`decreasing/plain.rs`):
/// another hash and other goals. An unsolved metavariable left in a branch
/// counts as a use.
fn branches_use_proof(cx: &mut Ctx, term: &Term) -> Result<bool> {
    let Ok(term) = cx.e.zonk_keeping(term, cx.level(), &|_| true) else {
        return Ok(true);
    };
    let elim = builtin_def(cx, Builtin::ElimDec)?;
    let (head, args) = term.spine();
    if !matches!(head, Term::Def(d) if *d == elim) || args.len() != 5 {
        return Ok(false);
    }
    Ok(args[3..].iter().any(|branch| match branch.strip_loc() {
        Term::Lam(_, _, body, _) => {
            body.mentions(0) || body.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
        }
        _ => true,
    }))
}

/// [`check_if`] after its lint note.
fn check_if_branches(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &Expr,
    otherwise: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    // A probe's steps: `then` and `else`, each with `h` in scope.
    if binder.is_some()
        && cx.e.records_steps(Span {
            end: otherwise.span().end,
            ..cond.span()
        })
    {
        let heads = [
            Span {
                start: cond.span().end,
                end: then.span().start,
                ..cond.span()
            },
            Span {
                start: then.span().end,
                end: otherwise.span().start,
                ..cond.span()
            },
        ];
        fn branch<'a>(
            index: usize,
            head: Span,
            body: &'a Expr,
        ) -> impl FnMut(&mut Ctx, &Value) -> Result<Term> + 'a {
            move |cx, expected| {
                note_binder_step(cx, StepForm::If, head, Some((index, 2)), expected, expected);
                check(cx, body, expected)
            }
        }
        return check_if_with(
            cx,
            binder,
            cond,
            &mut CheckedBranch {
                run: branch(0, heads[0], then),
                hides_proof: false,
            },
            &mut CheckedBranch {
                run: branch(1, heads[1], otherwise),
                hides_proof: false,
            },
            expected,
            named,
        );
    }
    check_if_with(
        cx,
        binder,
        cond,
        &mut { then },
        &mut { otherwise },
        expected,
        named,
    )
}

/// Notes for `L-IF-NAME-UNUSED` that the name of `if h: cond` isn't needed:
/// the branches don't mention it, or only list it in `arithmetic [...]`, and
/// the bare `if cond` would put the condition in scope for `arithmetic`.
fn note_if_name(
    cx: &mut Ctx,
    h: &AstName,
    cond: &Expr,
    then: &Expr,
    otherwise: &Expr,
    expected: &Value,
) -> Result<()> {
    if !cx.e.records_lint_facts() {
        return Ok(());
    }
    let Some(lists) = crate::lint_if_name::if_name_uses(h, then, otherwise) else {
        return Ok(());
    };
    if !lists.is_empty() && !bare_condition_binds_proof(cx, cond, expected)? {
        return Ok(());
    }
    cx.e.note_lint_if_name(h.span);
    Ok(())
}

/// Whether the branches of the bare `if cond` have a proof of `cond` in
/// scope: always for proofs and in a `decreasing` definition; else only where
/// `cond` is read as a proposition (a comparison, a conjunction of them),
/// not as a plain `Bool`. Reading it is undone.
fn bare_condition_binds_proof(cx: &mut Ctx, cond: &Expr, expected: &Value) -> Result<bool> {
    if proof_expected(cx, expected)? || crate::logic::in_decreasing(cx) {
        return Ok(true);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let read = crate::undo::attempt(cx, |cx| {
        Ok(matches!(
            crate::logic::condition(cx, cond, "if")?,
            crate::logic::Condition::Decided { .. } | crate::logic::Condition::Conjunction { .. }
        ))
    });
    snapshot.restore(cx);
    Ok(read?.unwrap_or(false))
}

/// One branch of an `if`: an expression, or for a guarded arm of a `match`
/// (`Tree::Guard`) code that checks the arm or the arms below it.
pub(crate) trait IfBranch {
    fn check(&mut self, cx: &mut Ctx, expected: &Value) -> Result<Term>;

    /// Whether the branch binds the proof of the condition as `_`, out of
    /// reach of the name the other branch has: the arms below a guarded arm
    /// didn't write its `if h: P`.
    fn hides_proof(&self) -> bool {
        false
    }

    /// The branch as written, where it is an expression: what
    /// [`bool_if_as_match`] re-reads when the plain `if` on a `Bool` test
    /// wants the test's fact.
    fn as_expr(&self) -> Option<&Expr> {
        None
    }
}

impl IfBranch for &Expr {
    fn check(&mut self, cx: &mut Ctx, expected: &Value) -> Result<Term> {
        check(cx, self, expected)
    }

    fn as_expr(&self) -> Option<&Expr> {
        Some(self)
    }
}

/// A branch checked by `run`.
pub(crate) struct CheckedBranch<F> {
    pub run: F,
    pub hides_proof: bool,
}

impl<F: FnMut(&mut Ctx, &Value) -> Result<Term>> IfBranch for CheckedBranch<F> {
    fn check(&mut self, cx: &mut Ctx, expected: &Value) -> Result<Term> {
        (self.run)(cx, expected)
    }

    fn hides_proof(&self) -> bool {
        self.hides_proof
    }
}

/// [`check_if`] with its branches given as [`IfBranch`]es, each checked
/// against `named`.
pub(crate) fn check_if_with(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    // `ifThenElse` and `elimDec` return a `Type`; an `if` whose branches
    // prove a proposition is `Decidable.elimProof` instead (SW-1015).
    if proof_expected(cx, expected)? {
        return check_proof_if(cx, binder, cond, then, otherwise, expected, named);
    }
    check_if_in(cx, binder, cond, then, otherwise, expected, named)
}

/// Whether `expected` is known to be a proposition: an equation or a
/// proposition's data type at once, or anything else whose type the kernel
/// infers to be `Prop` (`x ∈ xs`, a `Prop`-valued definition stuck on a
/// variable). Not when that can't be inferred yet (a metavariable).
pub(crate) fn proof_expected(cx: &Ctx, expected: &Value) -> Result<bool> {
    if let Some(known) = crate::omega::is_prop(cx, expected)? {
        return Ok(known);
    }
    let g = cx.g();
    let ty = force(&g, expected.clone())?;
    // An unknown (`let v := if …`) can't be inferred: said before the
    // kernel's context is made, which reads back every variable's value in
    // full (a `let` of a large computation: effect_differential, SW-1051).
    if matches!(ty, Value::Sort(_) | Value::Neutral(Head::Meta(_), _)) {
        return Ok(false);
    }
    let term = cx.quote_folded(&ty)?;
    let mut kcx = crate::rewrite::kernel_context(cx)?;
    // Glued: only whether the sort is `Prop` is kept.
    match crate::kernel::infer(&mut kcx, &term) {
        Ok((_, sort)) => Ok(matches!(force(&g, sort)?, Value::Sort(Sort::Prop))),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// The proposition an `if` with no expected type proves, read off its
/// branches: the first of `then` and `otherwise` that can be inferred on its
/// own (outside the scope of the condition's proof) and has a proposition for
/// its type. A fresh unknown can't stand for it, since it would be solved with
/// a proposition where a `Type` is expected (`E-UNIVERSE`); the other branch
/// is then checked against this type, so a different proposition is a type
/// mismatch. Everything the probe does is undone, and a type that still
/// mentions an unknown the probe made is not used. `None` where neither
/// branch is a proof, or each needs the condition's proof to be inferred.
fn proof_branch_type(cx: &mut Ctx, then: &Expr, otherwise: &Expr) -> Result<Option<Value>> {
    for branch in [then, otherwise] {
        let snapshot = crate::undo::Snapshot::take(cx);
        let found = crate::undo::attempt(cx, |cx| {
            let (_, ty) = infer(cx, branch)?;
            if crate::interfaces::has_unsolved(cx, &ty)? || !proof_expected(cx, &ty)? {
                return Ok(None);
            }
            // Quoted before the undo, so the type doesn't depend on anything
            // the probe solved.
            Ok(Some(cx.quote_folded(&ty)?))
        })?;
        snapshot.restore(cx);
        if let Some(Some(term)) = found {
            return Ok(Some(cx.eval(&term)?));
        }
    }
    Ok(None)
}

/// An `if` whose branches are proofs (SW-1015, before which it was
/// `E-UNIVERSE`, SW-373): `if h: P then a else b` is `Decidable.elimProof d
/// (h => a) (h => b)`, the `Prop` form of `Decidable.elim`, with `h: P` in
/// `a` and `h: Not P` in `b`, as for data. `if c then a else b` on a `Bool`
/// `c` decides `c = True` with `Bool.decTrue c`, and on a decided
/// proposition is `if _: c`. Being a proof, the whole `if` is erased: the
/// decision is never run, and any two such proofs are equal (`elimProof` is
/// an ordinary theorem, matching on the decision, which the kernel checks).
fn check_proof_if(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let (name, prop, decision) = proof_condition(cx, binder, cond)?;
    proof_if(cx, name, prop, decision, then, otherwise, expected, named)
}

/// The condition of an `if` whose branches are proofs: the name its proof
/// is bound by (`_` without `if h:`), the proposition, and a decision of it
/// (`Bool.decTrue c` for a `Bool` `c`).
fn proof_condition<'n>(
    cx: &mut Ctx,
    binder: Option<&'n AstName>,
    cond: &Expr,
) -> Result<(&'n str, Term, Term)> {
    Ok(match binder {
        Some(h) => {
            let (prop, decision) = if_h_condition(cx, h, cond)?;
            (h.text.as_str(), prop, decision)
        }
        None => match crate::logic::condition(cx, cond, "if")?.decided_now(cx, cond.span())? {
            crate::logic::Condition::Decided { prop, decision } => ("_", prop, decision.term(cx)?),
            crate::logic::Condition::Bool(c)
            | crate::logic::Condition::Conjunction { as_bool: c, .. } => {
                let prop = crate::logic::true_prop(cx, c.clone())?;
                let dec_true = builtin_def(cx, Builtin::DecTrue)?;
                ("_", prop, Term::app(Term::Def(dec_true), c))
            }
            crate::logic::Condition::Waiting { .. } => {
                unreachable!("decided_now decides a waiting condition")
            }
        },
    })
}

/// Prints one line about a proof guard the elaborator tried to refine when
/// `STITCHWORT_TRACE_GUARDS` is set: `refined`, `split in place`, or `fell
/// back to the unrefined split`, the last with why.
fn trace_guard(outcome: &str, reason: Option<&str>, span: stitchwort_syntax::Span) {
    let line = match reason {
        Some(reason) => format!("guard: {outcome}: {reason}"),
        None => format!("guard: {outcome}"),
    };
    crate::metrics::trace("STITCHWORT_TRACE_GUARDS", &line, span.start);
}

/// A guarded arm of a `match` (`lib.rs`, `check_guard`), checked as `if
/// h: cond then <the arm> else <the arms below>`. Where the arm proves
/// something, the guard refines the goal and the hypotheses as `match h:
/// cond with | True => … | False => …` does (D3701,
/// docs/proposals/guard-refinement.md), keeping the facts D3699 gives the
/// arms: a `Bool` guard `c` gives `c = True` to the arm and `c = False` to
/// the arms below, a decided proposition `p` gives `p` and `¬p`. Where the
/// goal can't be generalised ([`crate::matching::refined_guard`]), the
/// split is the plain one of an `if` that proves something.
pub(crate) fn check_guard_if(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
) -> Result<Term> {
    if !proof_expected(cx, expected)? {
        return check_if_in(cx, binder, cond, then, otherwise, expected, expected);
    }
    let (name, prop, decision) = proof_condition(cx, binder, cond)?;
    let g = cx.g();
    // A `Bool` test (`c`, `a && b`, or `if h: c = True`) is split on
    // itself, and its facts are the split's equation, `c = True` and `c =
    // False`; any other proposition on its decision's test, its facts made
    // from the equation by `sound` and `refute`.
    let tested = match prop.strip_loc() {
        Term::Eq(_, lhs, rhs)
            if matches!(rhs.strip_loc(), Term::Ctor(d, 1, args)
                if args.is_empty() && Some(*d) == g.env.registry().data(Builtin::Bool)) =>
        {
            Some((**lhs).clone())
        }
        _ => None,
    };
    let scrutinee = match &tested {
        Some(c) => c.clone(),
        None => match crate::bind::comparison_in(&g, &decision) {
            Some(direct) => direct,
            None => Term::app(
                Term::app_icit(
                    Term::Def(builtin_def(cx, Builtin::Holds)?),
                    prop.clone(),
                    Icit::Implicit,
                ),
                decision.clone(),
            ),
        },
    };
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    let refute = builtin_def(cx, Builtin::Refute)?;
    let base = cx.level();
    let span = cond.span();
    let refine = |cx: &mut Ctx,
                  then: &mut dyn IfBranch,
                  otherwise: &mut dyn IfBranch,
                  in_place: bool,
                  proofs_taken: bool|
     -> Result<Option<Term>> {
        let mut arm = |cx: &mut Ctx, holds: bool, goal: &Value, equation: usize| -> Result<Term> {
            let body: &mut dyn IfBranch = if holds { &mut *then } else { &mut *otherwise };
            let name = if body.hides_proof() { "_" } else { name };
            let g = cx.g();
            let eq = Term::Var(cx.level() - 1 - equation);
            let (fact, ty, written) = match &tested {
                Some(_) => (eq, cx.types[equation].clone(), None),
                None => {
                    let shift = |t: &Term| t.shift(&g, cx.level() - base, 0);
                    let (prop, decision) = (shift(&prop)?, shift(&decision)?);
                    let prop_value = cx.eval(&prop)?;
                    if holds {
                        let sound = Term::Proj(decidable, 1, Rc::new(decision));
                        (Term::app(sound, eq), prop_value, Some(prop))
                    } else {
                        let not = builtin_def(cx, Builtin::Not)?;
                        let not_prop = stitchwort_core::value::apply(
                            &g,
                            cx.eval(&Term::Def(not))?,
                            prop_value,
                        )?;
                        let written = Term::app(Term::Def(not), prop.clone());
                        let refuted = Term::app_icit(Term::Def(refute), prop, Icit::Implicit);
                        (
                            Term::app(Term::app(refuted, decision), eq),
                            not_prop,
                            Some(written),
                        )
                    }
                }
            };
            let ty_term = cx.quote_folded(&ty)?;
            let mark = cx.mark();
            // A condition split where it is (a `Bool` variable) leaves the
            // fact `True = True`, which says nothing worth listing.
            let trivial = matches!(&ty, Value::Eq(_, a, b)
                if matches!((&**a, &**b), (Value::Ctor(d, i, xs), Value::Ctor(e, j, ys))
                    if d == e && i == j && xs.is_empty() && ys.is_empty()));
            if name == "_" && !trivial {
                cx.guard_facts.push(cx.level());
                if let Some(written) = written {
                    cx.guard_written.push((cx.level(), Rc::new(written)));
                }
            }
            cx.bind(name, ty);
            let result = body.check(cx, goal);
            cx.reset(mark);
            Ok(Term::let_(name.into(), ty_term, fact, result?))
        };
        crate::matching::refined_guard(
            cx,
            scrutinee.clone(),
            span,
            expected,
            in_place,
            proofs_taken,
            &mut arm,
        )
    };
    let decl = &cx.e.decl;
    if decl.unrefined_guards.get() > 0 {
        return proof_if(
            cx, name, prop, decision, then, otherwise, expected, expected,
        );
    }
    let retry = decl.guard_no_retry.get() == 0;
    let before = crate::undo::Snapshot::take(cx);
    // Why the refined split wasn't used, for the trace: the generalised
    // attempt's arms failed (with the error's code), or the goal couldn't
    // be generalised at all.
    let mut fallback = "the goal could not be generalised".to_string();
    let generalised = match refine(cx, then, otherwise, false, false) {
        Ok(Some(term)) => {
            trace_guard("refined", None, span);
            return Ok(term);
        }
        Ok(None) => false,
        Err(e)
            if !retry || crate::undo::fatal(&e) || cx.g().machine.budget.exhausted().is_some() =>
        {
            return Err(e);
        }
        Err(e) => {
            fallback = format!("the refined arms failed ({})", e.code);
            true
        }
    };
    before.restore(cx);
    // A condition that is a `Bool` variable the arms below don't split is
    // split where it is instead, as `match` splits a variable, so that the
    // arms see it as `True` or `False` under any name: tried second, so a
    // guard that refines generalised keeps its term. The guards inside
    // don't retry, so that each guard of a chain costs a bounded number of
    // attempts.
    if retry {
        let in_place = counted(
            cx,
            |d| &d.guard_no_retry,
            |cx| crate::undo::attempt(cx, |cx| refine(cx, then, otherwise, true, false)),
        )?;
        if let Some(Some(term)) = in_place {
            trace_guard("split in place", None, span);
            return Ok(term);
        }
    }
    // A goal that generalises only with the proofs written in it taken out
    // as variables, as a `match` on the condition would take them (D4085),
    // is refined that way once the unrefined split has failed: last, so
    // that a proof that checks unrefined keeps its term.
    if !generalised && retry && crate::matching::guard_takes_proofs(cx, &scrutinee, span, expected)?
    {
        let unrefined = crate::undo::attempt(cx, |cx| {
            proof_if(
                cx,
                name,
                prop.clone(),
                decision.clone(),
                then,
                otherwise,
                expected,
                expected,
            )
        })?;
        if let Some(term) = unrefined {
            trace_guard(
                "fell back to the unrefined split",
                Some(fallback.as_str()),
                span,
            );
            return Ok(term);
        }
        let taken = counted(
            cx,
            |d| &d.guard_no_retry,
            |cx| crate::undo::attempt(cx, |cx| refine(cx, then, otherwise, false, true)),
        )?;
        if let Some(Some(term)) = taken {
            trace_guard("refined, the goal's proofs taken out", None, span);
            return Ok(term);
        }
    }
    if !generalised {
        trace_guard(
            "fell back to the unrefined split",
            Some(fallback.as_str()),
            span,
        );
        return proof_if(
            cx, name, prop, decision, then, otherwise, expected, expected,
        );
    }
    // Refined, an arm failed: D3688 says a proof that checked unrefined
    // still does (D3701), so the split is tried again without refining,
    // and the guards inside it don't refine either, so that a failing
    // proof costs a bounded number of attempts rather than doubling with
    // each guard of a chain. If that fails too, the refined errors are the
    // ones reported, checked again with no retry inside.
    let unrefined = counted(
        cx,
        |d| &d.unrefined_guards,
        |cx| {
            crate::undo::attempt(cx, |cx| {
                proof_if(
                    cx,
                    name,
                    prop.clone(),
                    decision.clone(),
                    then,
                    otherwise,
                    expected,
                    expected,
                )
            })
        },
    )?;
    if let Some(term) = unrefined {
        trace_guard(
            "fell back to the unrefined split",
            Some(fallback.as_str()),
            span,
        );
        return Ok(term);
    }
    match counted(
        cx,
        |d| &d.guard_no_retry,
        |cx| refine(cx, then, otherwise, false, false),
    )? {
        Some(term) => {
            trace_guard("refined", None, span);
            Ok(term)
        }
        None => {
            trace_guard(
                "fell back to the unrefined split",
                Some(&format!("{fallback}; the unrefined split failed too")),
                span,
            );
            proof_if(
                cx, name, prop, decision, then, otherwise, expected, expected,
            )
        }
    }
}

/// `f`, with the declaration's counter `which` one higher while it runs.
fn counted<T>(
    cx: &mut Ctx,
    which: fn(&crate::state::Decl) -> &std::cell::Cell<usize>,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    let counter = which(&cx.e.decl);
    counter.set(counter.get() + 1);
    let result = f(cx);
    let counter = which(&cx.e.decl);
    counter.set(counter.get() - 1);
    result
}

/// Binds an `if` branch's assumption. Unnamed, it is still a fact `auto`
/// reads, so goals list it as `_: P` ([`Ctx::guard_facts`]); a `Unit` (a
/// `Bool` condition's branch) is no fact.
fn bind_branch_fact(cx: &mut Ctx, name: &str, ty: Value, written: Option<Term>) -> Result<()> {
    if name == "_" {
        let unit = builtin_data(cx, Builtin::Unit)?;
        if !matches!(&ty, Value::Data(d, _) if *d == unit) {
            cx.guard_facts.push(cx.level());
            if let Some(written) = written {
                cx.guard_written.push((cx.level(), Rc::new(written)));
            }
        }
    }
    cx.bind(name, ty);
    Ok(())
}

/// [`check_proof_if`] with its condition elaborated, the branches checked
/// against `named`.
#[allow(clippy::too_many_arguments)]
fn proof_if(
    cx: &mut Ctx,
    name: &str,
    prop: Term,
    decision: Term,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let result_ty = cx.quote_folded(expected)?;
    let prop_value = cx.eval(&prop)?;
    let not = builtin_def(cx, Builtin::Not)?;
    let not_prop =
        stitchwort_core::value::apply(&cx.g(), cx.eval(&Term::Def(not))?, prop_value.clone())?;
    let branch =
        |cx: &mut Ctx, ty: Value, written: Term, body: &mut dyn IfBranch| -> Result<Term> {
            let name = if body.hides_proof() { "_" } else { name };
            let mark = cx.mark();
            bind_branch_fact(cx, name, ty, Some(written))?;
            let result = body.check(cx, named);
            cx.reset(mark);
            Ok(Term::Lam(
                name.into(),
                Icit::Explicit,
                Rc::new(result?),
                ProofMark::Unknown,
            ))
        };
    let written_not = Term::app(Term::Def(not), prop.clone());
    let then = branch(cx, prop_value, prop.clone(), then)?;
    let otherwise = branch(cx, not_prop, written_not, otherwise)?;
    let elim = builtin_def(cx, Builtin::ElimDecProof)?;
    let head = Term::app_icit(
        Term::app_icit(Term::Def(elim), prop, Icit::Implicit),
        result_ty,
        Icit::Implicit,
    );
    Ok(Term::app(
        Term::app(Term::app(head, decision), then),
        otherwise,
    ))
}

/// The proposition of `if h: cond` and a decision for it.
pub(crate) fn if_h_condition(cx: &mut Ctx, h: &AstName, cond: &Expr) -> Result<(Term, Term)> {
    // A chain with a computed middle: decided with the middle bound once.
    if let Some((name, value, body)) = cond.as_chain_let() {
        let ((prop, decision), binding) =
            crate::chain::around(cx, name, value, |cx| if_h_condition(cx, h, body))?;
        return Ok((binding.inline(cx, &prop)?, binding.wrap(decision)));
    }
    // A chain inside a larger proposition (`b != 0 && 1 <= f b <= 9`): the
    // proposition has the middle in place, so deciding it would run the
    // middle once per mention; bind it around the decision instead.
    if let Some((name, value, rest)) = crate::chain::on_spine(cx, cond) {
        let ((prop, decision), binding) =
            crate::chain::around(cx, name, value, |cx| if_h_condition(cx, h, &rest))?;
        return Ok((binding.inline(cx, &prop)?, binding.wrap(decision)));
    }
    // `a ⊆ b` on two sets or two lists: its instance, named (`subset.rs`).
    if let Some(decision) = crate::subset::decision(cx, cond)? {
        let (prop, _) = check_type(cx, cond)?;
        let (decision, _) = infer(cx, &decision)?;
        return Ok((prop, decision));
    }
    let (prop, sort) = check_type(cx, cond).map_err(|e| {
        if is_true_test(cond) {
            e.with_note(format!(
                "in `if {}: …` the guard is already a proposition: write `if {}: a < b then` \
                 for `a < b`, without `= True`",
                h.text, h.text
            ))
        } else {
            e
        }
    })?;
    if sort != Sort::Prop {
        return Err(cx.error(
            "E-TYPE-MISMATCH",
            "`if h: …` needs a proposition",
            "this is a type of data; use `if c then … else …` for a `Bool`",
        ));
    }
    let decision = crate::bind::decide(cx, &prop)?.term(cx)?;
    Ok((prop, decision))
}

fn check_if_in(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let result_ty = cx.quote_folded(expected)?;
    let branch = |cx: &mut Ctx,
                  name: &str,
                  ty: Value,
                  written: Option<Term>,
                  body: &mut dyn IfBranch|
     -> Result<Term> {
        let name = if body.hides_proof() { "_" } else { name };
        let mark = cx.mark();
        bind_branch_fact(cx, name, ty, written)?;
        let result = body.check(cx, named);
        cx.reset(mark);
        Ok(Term::Lam(
            name.into(),
            Icit::Explicit,
            Rc::new(result?),
            ProofMark::Unknown,
        ))
    };
    match binder {
        None => {
            let cond_expr = cond;
            let unit_data = builtin_data(cx, Builtin::Unit)?;
            let condition = crate::logic::condition(cx, cond, "if")?;
            let condition_span = cond.span();
            // On a decided proposition the branches may use its proof, as
            // in `if h:`; where they don't, the term is the plain `if` on
            // the decision's test all the same, by computation
            // (docs/proposals/decidable-record.md §3.1).
            let (prop, decision) = match condition.decided_now(cx, cond.span())? {
                // In a `decreasing` body the branches get `cond = True` (or
                // its negation), so a recursive call under the `if` can use
                // it (docs/proposals/decreasing-with-hypothesis.md, stage 1).
                crate::logic::Condition::Bool(cond) if crate::logic::in_decreasing(cx) => {
                    cx.e.note_lint_bool_condition(condition_span);
                    let prop = crate::logic::true_prop(cx, cond.clone())?;
                    let dec_true = builtin_def(cx, Builtin::DecTrue)?;
                    (prop, Term::app(Term::Def(dec_true), cond))
                }
                crate::logic::Condition::Bool(cond) => {
                    cx.e.note_lint_bool_condition(condition_span);
                    let unit = Value::Data(unit_data, Vec::new().into());
                    let plain = |cx: &mut Ctx,
                                 then: &mut dyn IfBranch,
                                 otherwise: &mut dyn IfBranch|
                     -> Result<Term> {
                        let then = branch(cx, "_", unit.clone(), None, then)?;
                        let otherwise = branch(cx, "_", unit.clone(), None, otherwise)?;
                        let ite = builtin_def(cx, Builtin::IfThenElse)?;
                        let head =
                            Term::app_icit(Term::Def(ite), result_ty.clone(), Icit::Implicit);
                        Ok(Term::app(
                            Term::app(Term::app(head, cond.clone()), then),
                            otherwise,
                        ))
                    };
                    // The branches have no fact of the test. Where they
                    // want one (an `auto` that finds nothing), the `if` is
                    // checked again as `match %if: test with`, whose
                    // branches have it, and that is kept only if every
                    // `auto` made in it is then found. Otherwise the plain
                    // `if` is checked again, so its term and error are
                    // today's. Inside an `if` being checked plainly, this
                    // is left to the outer one (`Decl::plain_bool_ifs`).
                    let retry = then.as_expr().is_some()
                        && otherwise.as_expr().is_some()
                        && cx.e.decl.plain_bool_ifs.get() == 0;
                    if !retry {
                        return plain(cx, then, otherwise);
                    }
                    let queued = cx.e.obligations_queued();
                    let before = crate::undo::Snapshot::take(cx);
                    let first = counted(cx, |d| &d.plain_bool_ifs, |cx| plain(cx, then, otherwise));
                    let wanted = match &first {
                        // An `auto` in a branch is searched for once the
                        // declaration is elaborated: asked now whether it
                        // would find nothing.
                        Ok(_) => cx.e.unprovable_since(queued)?.is_some(),
                        Err(e) => !crate::undo::fatal(e) && wants_test_fact(e),
                    };
                    if !wanted {
                        return first;
                    }
                    before.restore(cx);
                    if let Some(term) =
                        bool_if_as_match(cx, cond_expr, then, otherwise, named, queued)?
                    {
                        return Ok(term);
                    }
                    return counted(cx, |d| &d.plain_bool_ifs, |cx| plain(cx, then, otherwise));
                }
                crate::logic::Condition::Waiting { .. } => {
                    unreachable!("decided_now decides a waiting condition")
                }
                crate::logic::Condition::Decided { prop, decision } => (prop, decision.term(cx)?),
                // `if a && b`: the branches may use its proof, `a ∧ b`.
                crate::logic::Condition::Conjunction { prop, decision, .. } => (prop, decision),
            };
            decided_if(cx, "_", prop, decision, result_ty, &branch, then, otherwise)
        }
        Some(h) => {
            let (prop, decision) = if_h_condition(cx, h, cond)?;
            decided_if(
                cx, &h.text, prop, decision, result_ty, &branch, then, otherwise,
            )
        }
    }
}

/// Whether `e` is an error `auto` gives where a fact of the plain `if`'s
/// test would have helped: a proof field or an `[auto]` argument, or the
/// `auto` term, that found nothing.
fn wants_test_fact(e: &Diagnostic) -> bool {
    matches!(
        e.code,
        "E-RECORD-FIELD" | "E-AUTO-STUCK" | "E-AUTO-NONE" | "E-AUTO-FALSE" | "E-AUTO"
    )
}

/// `if cond then a else b` on a `Bool` `cond` as `match %if: cond with | True
/// => a | False => b`, whose branches have `cond = True` and `cond = False`
/// (which `auto` reads as the test's proposition, `a == b` as `a = b`,
/// `a != b` as `a ≠ b`). `None` where a branch isn't an expression, or this
/// doesn't check, or an `auto` made in it since the `queued`th still finds
/// nothing; what it did is then undone.
fn bool_if_as_match(
    cx: &mut Ctx,
    cond: &Expr,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    named: &Value,
    queued: usize,
) -> Result<Option<Term>> {
    let (Some(then), Some(otherwise)) = (then.as_expr(), otherwise.as_expr()) else {
        return Ok(None);
    };
    let span = cond.span();
    let arm = |ctor: &str, body: &Expr| Alt {
        patterns: vec![Pattern::Ctor(
            AstName {
                text: ctor.to_string(),
                span,
            },
            Vec::new(),
            span,
        )],
        guard: None,
        body: Some(body.clone()),
        span: body.span(),
    };
    let expr = Expr::Match {
        scrutinees: vec![Scrutinee {
            name: Some(AstName {
                text: "%if".to_string(),
                span,
            }),
            expr: cond.clone(),
        }],
        alts: vec![arm("True", then), arm("False", otherwise)],
        span: then.span().to(otherwise.span()),
        kind: MatchKind::Match,
    };
    crate::undo::transaction(cx, |cx| {
        let term = match check(cx, &expr, named) {
            Ok(term) => term,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => return Ok(None),
        };
        Ok(cx.e.unprovable_since(queued)?.is_none().then_some(term))
    })
}

/// Whether `cond` is `… = True`, an `if h:` guard written as a `Bool` test.
fn is_true_test(cond: &Expr) -> bool {
    match cond {
        Expr::Binary(BinOp::Eq, _, rhs, _) => matches!(&**rhs, Expr::Var(x) if x.text == "True"),
        Expr::Bracketed(inner, _) => is_true_test(inner),
        _ => false,
    }
}

/// `elimDec decision (name => then) (name => otherwise)`, where `decision`
/// decides `prop`: `name` is a proof of `prop` in `then` and of `Not prop`
/// in `otherwise`.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn decided_if(
    cx: &mut Ctx,
    name: &str,
    prop: Term,
    decision: Term,
    result_ty: Term,
    branch: &dyn Fn(&mut Ctx, &str, Value, Option<Term>, &mut dyn IfBranch) -> Result<Term>,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
) -> Result<Term> {
    // The branches' assumptions need the proposition's value (that's what
    // a proof in them is about); `Not prop` reuses it rather than
    // computing it again.
    let prop_value = cx.eval(&prop)?;
    let not = builtin_def(cx, Builtin::Not)?;
    let not_prop =
        stitchwort_core::value::apply(&cx.g(), cx.eval(&Term::Def(not))?, prop_value.clone())?;
    let written_not = Term::app(Term::Def(not), prop.clone());
    let then = branch(cx, name, prop_value, Some(prop.clone()), then)?;
    let otherwise = branch(cx, name, not_prop, Some(written_not), otherwise)?;
    let elim = builtin_def(cx, Builtin::ElimDec)?;
    let head = Term::app_icit(
        Term::app_icit(Term::Def(elim), prop, Icit::Implicit),
        result_ty,
        Icit::Implicit,
    );
    Ok(Term::app(
        Term::app(Term::app(head, decision), then),
        otherwise,
    ))
}

/// Checks `expr` by inferring its type and comparing. An application whose
/// result type is known before its arguments are checked is compared with
/// `expected` first, so the arguments are checked knowing more
/// (docs/proposals/syntax-conveniences.md §7).
/// Whether `ty` is a function type whose result, after all its explicit
/// arguments, is a computation (`a -> {e} b`, `a -> b -> {Fail} c`). Not
/// when that is a `CompIn ?e b` whose row is still unknown: the row rule
/// settles it once the constructor's type is compared with it, so the
/// constructor is checked against `b` as any other (`xs.map (Cons { … })`).
fn returns_computation(cx: &mut Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let mark = cx.mark();
    let mut ty = force(&g, ty.clone())?;
    let mut any = false;
    let result = (|| -> Result<bool> {
        while let Value::Pi(x, Icit::Explicit, dom, cod, _) = ty {
            cx.bind_hidden(x, (*dom).clone());
            let v = cx.last_var();
            ty = force(&g, cod.apply(&g, v)?)?;
            any = true;
        }
        Ok(any
            && effects::comp_parts(cx, &ty)?.is_some()
            && effects::unknown_bare_value(cx, &ty)?.is_none())
    })();
    cx.reset(mark);
    result
}

fn fallback(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    fallback_named(cx, expr, expected, expected)
}

/// [`fallback`], where `named` is `expected` before it was forced (`Counts`
/// for its `List Nat`): a result type not known yet is named with it
/// ([`name_unknown`]).
fn fallback_named(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    // `[1, 2] |> List.map (x => x)` is the call `List.map [1, 2] (x => x)`
    // (D304), and checked as one, so a literal on the left takes its type
    // from the expected type and the other arguments as it would there.
    if let Expr::Pipe(value, f) = expr
        && literal_value(value)
        && !matches!(&**f, Expr::Lam(..) | Expr::TypedLam(..))
    {
        return fallback_pipe(cx, value, f, expected, named);
    }
    let retry = holes_retry_key(expr);
    let snapshot = retry.map(|_| crate::undo::Snapshot::take(cx));
    let watched = retry.map(|_| watch_holes(cx, expr));
    let result = (|| {
        if cx.e.decl.no_propagation.get() == 0
            && let Some(found) = propagate(cx, expr, expected, named)?
        {
            return found;
        }
        fallback_inferred(cx, expr, expected, named)
    })();
    let fixed_later = watched.is_some_and(|from| unwatch_holes(cx, from));
    match (result, retry, snapshot) {
        (Err(e), Some(key), Some(snapshot))
            if fixed_later
                && !crate::undo::fatal(&e)
                && cx.e.decl.holes_by_arguments.get() == 0 =>
        {
            if cx.e.decl.holes_retry.get() == HolesRetry::Deferred {
                cx.e.decl.holes_retry_skipped.set(true);
                return Err(e);
            }
            holes_by_arguments(cx, expr, (expected, named), key, snapshot, e)
        }
        (result, ..) => result,
    }
}

/// `E-UNIVERSE` for `Void.absurd v` (or `v.absurd`) where a proposition is
/// expected, with a note that names `Void.impossible`, the same eliminator
/// for propositions. `absurd`'s result type is a `Type`, and without
/// universe polymorphism a proposition can't be one. Unification solves the
/// result's unknown with the proposition without checking its sort, so the
/// kernel would refuse it later, with only a note about `Type: Type`.
#[inline(never)]
fn absurd_for_proposition(cx: &Ctx, expr: &Expr, expected: &Value) -> Result<Option<Diagnostic>> {
    let void = match expr {
        Expr::App(head, arg) => match &**head {
            Expr::Var(n) if n.text.ends_with("absurd") && names_void_absurd(cx, &n.text) => &**arg,
            _ => return Ok(None),
        },
        Expr::Var(n)
            if let Some(("absurd", local)) = n.text.rsplit_once('.').map(|(l, f)| (f, l))
                && local_of_void(cx, local)? =>
        {
            expr
        }
        Expr::Field(recv, f, _)
            if f.text == "absurd"
                && matches!(&**recv, Expr::Var(n) if local_of_void(cx, &n.text)?) =>
        {
            &**recv
        }
        _ => return Ok(None),
    };
    if !crate::patlet::proposition(cx, expected)? {
        return Ok(None);
    }
    let fix = match void {
        Expr::Var(n) if !n.text.starts_with('%') => {
            let local = n.text.strip_suffix(".absurd").unwrap_or(&n.text);
            format!("`{local}.impossible`")
        }
        _ => "`Void.impossible v`".to_string(),
    };
    Ok(Some(
        cx.error(
            "E-UNIVERSE",
            "universe mismatch",
            format!(
                "`Void.absurd` gives a value of a type of data, but `{}` is a proposition",
                cx.show(expected)
            ),
        )
        .with_note(format!(
            "for a proposition, write {fix} (`Void.impossible`)"
        )),
    ))
}

/// Whether `written` names the library's `Void.absurd` here.
fn names_void_absurd(cx: &Ctx, written: &str) -> bool {
    cx.lookup(written).is_none()
        && matches!(
            cx.e.resolve(written),
            scope::Resolved::Found { global: Global::Def(id), .. }
                if cx.g().env.registry().def(Builtin::VoidAbsurd) == Some(id)
        )
}

/// Whether `name` is a local variable of type `Void`.
fn local_of_void(cx: &Ctx, name: &str) -> Result<bool> {
    let Some(level) = cx.lookup(name) else {
        return Ok(false);
    };
    let g = cx.g();
    Ok(matches!(
        force(&g, cx.types[level].clone())?,
        Value::Data(d, _) if g.env.registry().data(Builtin::Void) == Some(d)
    ))
}

/// The key [`holes_by_arguments`] would elaborate `expr` again under (the
/// address of its last written argument), if `expr` is an application with
/// an argument written `_` and an explicit argument after it that isn't.
fn holes_retry_key(expr: &Expr) -> Option<usize> {
    if !matches!(expr, Expr::App(..)) {
        return None;
    }
    let (_, args) = spine(expr);
    let hole = args
        .iter()
        .position(|a| matches!(a, Arg::Explicit(Expr::Hole(_))))?;
    if !args[hole + 1..]
        .iter()
        .any(|a| matches!(a, Arg::Explicit(e) if !matches!(e, Expr::Hole(_))))
    {
        return None;
    }
    match args.last() {
        Some(Arg::Explicit(last) | Arg::NamedExplicit(_, last)) => {
            Some(std::ptr::from_ref(*last) as usize)
        }
        _ => None,
    }
}

/// `f` run with [`holes_by_arguments`]'s retries as `mode` says (`Deferred`
/// doesn't undo an `Always` around it), and whether a retry in it was put
/// off. A retry put off inside an argument held for later is put off for
/// the argument around it too, if that is also one.
fn holes_retry_as<T>(cx: &mut Ctx, mode: HolesRetry, f: impl FnOnce(&mut Ctx) -> T) -> (T, bool) {
    let decl = &cx.e.decl;
    let mode = match (mode, decl.holes_retry.get()) {
        (HolesRetry::Deferred, HolesRetry::Always) => HolesRetry::Always,
        _ => mode,
    };
    let saved = decl.holes_retry.replace(mode);
    let put_off = decl.holds_put_off.replace(mode == HolesRetry::Deferred);
    let skipped_before = decl.holes_retry_skipped.replace(false);
    let result = f(cx);
    let decl = &cx.e.decl;
    decl.holes_retry.set(saved);
    decl.holds_put_off.set(put_off);
    let skipped = decl.holes_retry_skipped.get();
    decl.holes_retry_skipped
        .set(skipped_before || (skipped && saved == HolesRetry::Deferred));
    (result, skipped)
}

/// Watches the arguments of `expr` written `_` while it is elaborated
/// ([`note_fixed_later`]); the length of the watch list before, for
/// [`unwatch_holes`].
fn watch_holes(cx: &Ctx, expr: &Expr) -> usize {
    let mut watched = cx.e.decl.holes_watched.borrow_mut();
    let from = watched.len();
    let (_, args) = spine(expr);
    watched.extend(args.iter().filter_map(|a| match a {
        Arg::Explicit(hole @ Expr::Hole(_)) => Some((std::ptr::from_ref(*hole) as usize, false)),
        _ => None,
    }));
    from
}

/// Ends the watch [`watch_holes`] began at `from`: whether a later
/// argument's parameter type mentioned one of the `_`s.
fn unwatch_holes(cx: &Ctx, from: usize) -> bool {
    let mut watched = cx.e.decl.holes_watched.borrow_mut();
    let fixed = watched[from..].iter().any(|&(_, fixed)| fixed);
    watched.truncate(from);
    fixed
}

/// At the argument `value`, written `_`, of an application whose type after
/// it is `rest` (the parameter is its variable 0) and whose arguments after
/// it are `later`: if `value` is watched ([`watch_holes`]), notes whether a
/// later argument might fix it ([`written_later_mentions_it`]).
fn note_fixed_later(cx: &Ctx, value: &Expr, rest: &Term, later: &[Arg]) {
    let at = std::ptr::from_ref(value) as usize;
    let mut watched = cx.e.decl.holes_watched.borrow_mut();
    if let Some(entry) = watched.iter_mut().rev().find(|(hole, _)| *hole == at)
        && !entry.1
    {
        entry.1 = written_later_mentions_it(rest, later);
    }
}

/// Whether an argument after a `_` that is written (not `_`, not a
/// default) has a parameter type in `rest` (the type after the `_`'s
/// parameter, its variable 0) that mentions the `_`'s parameter, or the
/// parameter of an implicit or `_` argument whose type does. Only such an
/// argument, compared with its parameter type by the arguments of the two
/// calls ([`by_arguments_first`]), can say what the `_` is as written;
/// without one, [`holes_by_arguments`] would elaborate the call the same way
/// again. True where the types can't tell: a later argument given by name,
/// or one the `∀`s written in `rest` don't reach.
fn written_later_mentions_it(rest: &Term, later: &[Arg]) -> bool {
    if later
        .iter()
        .any(|a| matches!(a, Arg::Named(..) | Arg::NamedExplicit(..)))
    {
        return true;
    }
    let mut explicit = later
        .iter()
        .filter(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_)));
    // The parameters that depend on the `_`'s, by level: the `_`'s is 0, and
    // the `n`th `∀` of `rest` binds level `n + 1`.
    let mut depend = vec![0];
    let mut ty = rest;
    let mut under = 0;
    while let Term::Pi(_, icit, dom, cod, _) = ty.strip_loc() {
        let arg = (*icit == Icit::Explicit).then(|| explicit.next()).flatten();
        if depend.iter().any(|&level| dom.mentions(under - level)) {
            match arg {
                None | Some(Arg::Explicit(Expr::Hole(_)) | Arg::Default(_)) => {
                    depend.push(under + 1)
                }
                Some(_) => return true,
            }
        }
        ty = cod;
        under += 1;
    }
    explicit.next().is_some()
}

/// After the application `expr`, with an argument written `_` and an
/// explicit argument after it, failed against `expected` with `failed`,
/// everything put back as at `snapshot`: elaborated again, with each later
/// argument whose type mentions an unknown first inferred and compared
/// with its parameter's type by the arguments of the two calls
/// ([`by_arguments_first`]). The ordinary comparison may solve a `_` with
/// another value that only the definition's unfolding equates with what
/// the argument says: `Pass ?doc pre post` against `Pass (Doc.group x) pre
/// post`, both unfolding to `Joins`, which reads a group as its contents,
/// solves `?doc := x`, and a later comparison that sees the group then
/// fails. Only after a failure, so what was accepted before is elaborated
/// as it was; if this fails too, the error is the first one, and nothing is
/// kept. Not inside another such retry, so that nested failing calls aren't
/// tried twice at every level. Only where a later argument's parameter type
/// mentions a `_` ([`written_later_mentions_it`]), and not in an argument
/// checked in place that is checked again if it fails ([`HolesRetry`]): a
/// retry costs as much as the call, and almost every one fails again.
#[inline(never)]
fn holes_by_arguments(
    cx: &mut Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
    key: usize,
    snapshot: crate::undo::Snapshot,
    failed: Diagnostic,
) -> Result<Term> {
    snapshot.restore(cx);
    let snapshot = crate::undo::Snapshot::take(cx);
    cx.e.decl.holes_by_arguments.set(key);
    let again = fallback_inferred(cx, expr, expected, named);
    cx.e.decl.holes_by_arguments.set(0);
    match again {
        Ok(term) => Ok(term),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Err(failed)
        }
    }
}

/// `value |> f` checked as the call it is ([`fallback_named`]).
#[inline(never)]
fn fallback_pipe(
    cx: &mut Ctx,
    value: &Expr,
    f: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let call = crate::pipe::as_call(value.clone(), f);
    fallback_named(cx, &call, expected, named)
}

/// [`fallback_named`] once its expected type hasn't been propagated into
/// `expr`: inferred, then compared. Out of line, so that the frame a
/// propagated application's arguments stand on doesn't hold its locals.
#[inline(never)]
fn fallback_inferred(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    let (term, found) = infer_expecting(cx, expr, expected, named, false)?;
    inferred_against(cx, expr, (term, found), expected, named)
}

/// [`fallback_inferred`] once `expr` is inferred as `term` of type `found`:
/// compared with `expected`. Out of line, so that the frame an inferred
/// application stands on doesn't hold the comparison's locals.
#[inline(never)]
fn inferred_against(
    cx: &mut Ctx,
    expr: &Expr,
    (term, found): (Term, Value),
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let (term, found) = insert(cx, term, found)?;
    name_unknown(cx, &found, named)?;
    if let Some(term) = decide_to_bool(cx, expr, &term, &found, expected)? {
        return Ok(term);
    }
    if matches!(force(&cx.g(), expected.clone())?, Value::Sort(Sort::Prop))
        && let Some(prop) = bool_as_prop(cx, expr, &term, &found)?
    {
        return Ok(prop);
    }
    if as_named(cx, &found, expected, named)? {
        return Ok(term);
    }
    if !matches!(expr, Expr::App(..)) {
        return compare_named(cx, term, &found, expected, Some(named));
    }
    crate::queue::framed(
        cx,
        |cx| compare_named(cx, term, &found, expected, Some(named)),
        |_| CallFrame {
            expr: expr.clone(),
            found: found.clone(),
            expected: expected.clone(),
        },
    )
}

/// Whether `found` unifies with the expected type as written, `named`,
/// where it didn't with `expected`, `named` computed: `found` a call with
/// an unknown argument and `named` a call of another definition defined as
/// one of the same (`ReadsIn ?inv ?p ?spec` against `Reads starting
/// Written`), whose arguments say what the unknowns are, where the two
/// computed to `∀`s don't (`?inv.holds m` against `Unit`; SW-3534,
/// [`crate::unify::unify_abbreviation`]). Tried only in that case and
/// after `expected` failed, so a comparison that succeeded before solves
/// what it did.
fn as_named(cx: &mut Ctx, found: &Value, expected: &Value, named: &Value) -> Result<bool> {
    if !matches!(named, Value::Call(..))
        || !crate::unify::abbreviation_meets(&cx.u(), found, named)?
        || crate::undo::unify(cx, found, expected)?
    {
        return Ok(false);
    }
    let met = crate::undo::transaction(cx, |cx| {
        let same = crate::unify::unify_abbreviation(&cx.u(), cx.level(), found, named)?;
        Ok(same.unwrap_or(false).then_some(()))
    })?;
    Ok(met.is_some())
}

/// A call's last comparison with its expected type, as an error frame
/// (D2091): the awaiting and negative-argument notes of [`fallback`], also
/// for a comparison that waits and fails later.
struct CallFrame {
    expr: Expr,
    found: Value,
    expected: Value,
}

impl crate::queue::ErrorFrame for CallFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        if e.code != "E-TYPE-MISMATCH" {
            return e;
        }
        let (expr, found, expected) = (&self.expr, &self.found, &self.expected);
        let e = awaiting_note(cx, e, expr, found, expected);
        extra_negative_argument_note(cx, e, expr, found, expected)
    }
}

/// An application whose last argument is an unbracketed negative argument
/// (`k x -1`), checked against a function type, where the application itself
/// isn't a function: the `-1` was meant as a subtraction, or the function has
/// one parameter fewer than the call supposes (D1467). The error is a
/// mismatch at the result, not `E-NOT-A-FUNCTION`, so it gets the same note.
fn extra_negative_argument_note(
    cx: &Ctx,
    e: Diagnostic,
    expr: &Expr,
    found: &Value,
    expected: &Value,
) -> Diagnostic {
    let g = cx.g();
    let is_function =
        |v: &Value| matches!(force(&g, v.clone()), Ok(Value::Pi(_, Icit::Explicit, ..)));
    if !is_function(expected) || is_function(found) {
        return e;
    }
    let Some(Arg::Explicit(last) | Arg::NamedExplicit(_, last)) = spine(expr).1.last().copied()
    else {
        return e;
    };
    match negative_argument_note(last) {
        Some(note) => e.with_note(note),
        None => e,
    }
}

/// [`infer`]s the application `expr`, which is checked against `expected`
/// afterwards: a lambda argument that fails where its type has unknowns is
/// checked again after the application's type is compared with `expected`
/// (`apply_args_postponing`). Its result type may depend on the arguments, so it
/// couldn't be compared first (`propagate`): `List.mapCong _ _ xs (x => …)`
/// against `List.map f xs = List.map g xs`.
///
/// With `hold_lambdas`, every lambda argument whose type still has unknowns
/// is checked after that comparison, not tried in place first: the call's
/// type couldn't be compared before its other arguments fixed the unknowns
/// applied in it ([`applies_unknown`]), and its lambdas need what the
/// comparison then fixes. A call whose last argument is an implicit given
/// by name is only inferred, so it holds nothing (`[j := …]` goes before
/// the explicit arguments).
fn infer_expecting(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
    hold_lambdas: bool,
) -> Result<(Term, Value)> {
    let key = match spine(expr).1.last() {
        Some(Arg::Explicit(last) | Arg::NamedExplicit(_, last)) => {
            std::ptr::from_ref(*last) as usize
        }
        _ => return infer(cx, expr),
    };
    if matches!(
        force(&cx.g(), expected.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return infer(cx, expr);
    }
    // Keyed by address, which is safe because `expr` is borrowed for as
    // long as the key is set: no other syntax can be at that address
    // meanwhile (docs/proposals/syntax-node-ids.md §2).
    let outer = (cx.e.decl.app_expected).replace(Some(AppExpected {
        key,
        expected: expected.clone(),
        named: named.clone(),
        hold_lambdas,
    }));
    let result = infer(cx, expr);
    *cx.e.decl.app_expected.borrow_mut() = outer;
    result
}

/// A call that is still a function where something else is expected (a
/// partial application, or a call with parameters left out): the note
/// names what it's waiting for (docs/proposals/named-arguments.md §6.3).
fn awaiting_note(
    cx: &Ctx,
    e: Diagnostic,
    expr: &Expr,
    found: &Value,
    expected: &Value,
) -> Diagnostic {
    let g = cx.g();
    let is_function =
        |v: &Value| matches!(force(&g, v.clone()), Ok(Value::Pi(_, Icit::Explicit, ..)));
    if !is_function(found)
        || is_function(expected)
        || matches!(
            force(&g, expected.clone()),
            Ok(Value::Neutral(Head::Meta(_), _))
        )
    {
        return e;
    }
    let Ok(sig) = crate::named::signature(cx, found) else {
        return e;
    };
    let explicit: Vec<&crate::named::Param> = (sig.params.iter())
        .filter(|p| p.icit == Icit::Explicit)
        .collect();
    let named: Vec<String> = (explicit.iter())
        .filter(|p| !p.name.is_empty() && &*p.name != "_" && !p.name.starts_with('%'))
        .map(|p| format!("`{}`", p.name))
        .collect();
    let waiting = if named.len() == explicit.len() && !named.is_empty() {
        crate::named::list(named)
    } else if explicit.len() == 1 {
        "one more argument".to_string()
    } else {
        format!("{} more arguments", explicit.len())
    };
    let filled = crate::defaults::filled_by_call(cx, expr);
    let filled = if filled.is_empty() {
        String::new()
    } else {
        format!("; {}", filled.join("; "))
    };
    e.with_note(format!(
        "this expression is a function still waiting for {waiting}{filled}"
    ))
}

/// Where a `Bool` is expected, a proposition with a decision procedure is
/// decided, as Lean's `decide` coercion does: `term : Prop` becomes
/// `Decidable.holds {term} decision`, so `List.filter (n => n <= k) xs`
/// works. `None` (nothing done) unless `expected` is the library's `Bool`
/// and `found` is `Prop`, so other comparisons don't pay for it. A
/// condition (`if c`, `&&` …) whose `Bool` reading is being tried isn't
/// decided here: its proposition reading decides it (`logic::condition`).
///
/// A proposition that holds a queued check's placeholder not filled yet
/// isn't decided until it is (D2035): which procedure decides it depends on
/// what the placeholder turns out to be, so the choice waits, as instance
/// search waits for an unknown (invariant 8, docs/proposals/postponement.md
/// §5.10). In `let check := r => 3 ∈ r.items; check b`, the `.items` waits
/// for `r`'s type, which only `check b` fixes; then `check b` is decided.
fn decide_to_bool(
    cx: &mut Ctx,
    expr: &Expr,
    term: &Term,
    found: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    if cx.e.decl.condition.get() == std::ptr::from_ref(expr) as usize
        || !matches!(force(&cx.g(), found.clone())?, Value::Sort(Sort::Prop))
    {
        return Ok(None);
    }
    if !matches!(force(&cx.g(), expected.clone())?,
        Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d))
    {
        return Ok(None);
    }
    match decide_or_wait(cx, expr.span(), term, expected, Depth::Value) {
        Ok(term) => Ok(Some(term)),
        Err(error) => Err(effectful_equation_note(cx, expr, term, error)?),
    }
}

/// An error from deciding `a = b` (or `a != b`) where the sides are a
/// computation type: `=` compares values, but a computation performs an
/// effect, so the error points at the operator and says to bind it first
/// (SW-6191). Shared with an `if` condition's proposition reading
/// (`logic::decided`).
pub(crate) fn effectful_equation_note(
    cx: &Ctx,
    expr: &Expr,
    term: &Term,
    mut error: Diagnostic,
) -> Result<Diagnostic> {
    let Expr::Binary(op @ (BinOp::Eq | BinOp::Ne(_)), left, right, at) = expr else {
        return Ok(error);
    };
    // `a != b` is `Not (a = b)`, so the equation is under the `Not`.
    let eq = if let eq @ Term::Eq(..) = term.strip_loc() {
        eq
    } else {
        let (head, args) = term.spine();
        match (head, args.as_slice()) {
            (Term::Def(not), [eq]) if Some(*not) == cx.g().env.registry().def(Builtin::Not) => {
                eq.strip_loc()
            }
            _ => return Ok(error),
        }
    };
    let Term::Eq(Some(ty), ..) = eq else {
        return Ok(error);
    };
    let ty = cx.eval(ty)?;
    if !effects::is_comp_type(cx, &ty)? {
        return Ok(error);
    }
    let op = crate::numbers::op_text(*op);
    // The side written as a computation call, so the note can quote it.
    let note = if effects::passed_operand(cx, left)? {
        let side = crate::queue::syntax(left);
        let other = crate::queue::syntax(right);
        format!(
            "`{side}` is a computation (`{}`): it performs an effect, not a value to compare. \
             Bind it first, `let m := {side}`, then compare `m {op} {other}`",
            cx.show(&ty)
        )
    } else if effects::passed_operand(cx, right)? {
        let side = crate::queue::syntax(right);
        let other = crate::queue::syntax(left);
        format!(
            "`{side}` is a computation (`{}`): it performs an effect, not a value to compare. \
             Bind it first, `let m := {side}`, then compare `{other} {op} m`",
            cx.show(&ty)
        )
    } else {
        format!(
            "a side is a computation (`{}`): it performs an effect, not a value to compare. \
             Bind it first, `let m := …`, then compare the bound value",
            cx.show(&ty)
        )
    };
    error.labels.clear();
    Ok(error
        .with_label(*at, format!("this `{op}` compares values"))
        .with_note(note))
}

/// Where [`decision_blocker`] looks for a placeholder.
#[derive(Clone, Copy)]
pub(crate) enum Depth {
    /// In the proposition's value, through its variables and calls (D2035:
    /// `check b`, with `check := r => 3 ∈ r.items`).
    Value,
    /// In the proposition as written: an operand that is itself a
    /// placeholder (a literal waiting for its type). Computes nothing (an
    /// operand's value may be costly: `bananasBySequence 50 buyers`).
    Written,
}

/// The proposition `term`, written at `span`, decided as a `Bool`
/// (`expected`): at once, or, while it holds what its decision can't be
/// made from yet ([`decision_blocker`]), as a queued [`Decide`] that waits
/// for it (D2035; step 4.3).
pub(crate) fn decide_or_wait(
    cx: &mut Ctx,
    span: Span,
    term: &Term,
    expected: &Value,
    depth: Depth,
) -> Result<Term> {
    let Some(blocker) = decision_blocker(cx, term, depth)? else {
        return decided(cx, span, term);
    };
    // Reported only if it is what nothing unblocks, which it never is while
    // the check its placeholder stands for waits (§5.9).
    let error = Diagnostic::cannot_infer("can't decide this proposition yet")
        .with_label(span, "it holds a value whose type isn't known here");
    let decide = Decide {
        span,
        term: term.clone(),
        depth,
    };
    crate::queue::queue(
        cx,
        Rc::new(decide),
        crate::queue::on(blocker),
        expected.clone(),
        error,
    )
}

/// What the decision of the proposition `term` has to wait for, if
/// anything: a placeholder in it that its check hasn't filled (a `.field`
/// or a number literal waiting for its type), or the dictionary of an
/// operator in it that wasn't found where the operator was written and
/// can't be found yet (its type isn't known: a number group built at an
/// unknown type, K4). The decision is chosen from the proposition's form
/// (a relation through a dictionary is decided by its paired decider, a
/// call such as `Nat.lessThan` by the search, and the standard decisions
/// become their comparisons, `Nat.leq (Succ m) n`), so it is made only
/// once that form is the one the operator has when its type is known at
/// once (§5.10, invariant 8). Dictionaries whose types are known by now
/// are found here.
pub(crate) fn decision_blocker(cx: &Ctx, term: &Term, depth: Depth) -> Result<Option<usize>> {
    let placeholder = match depth {
        Depth::Value => crate::queue::unfilled_in(cx, &cx.eval(term)?)?,
        Depth::Written => crate::queue::unfilled_in_term(cx, term)?,
    };
    if let Some(placeholder) = placeholder {
        return Ok(Some(placeholder));
    }
    let e = cx.e;
    // The noted dictionaries are kept once found: none unfound, nothing to
    // look for (and nothing to read back).
    if (e.attempt.operator_dictionaries.borrow().keys()).all(|m| cx.g().meta_solution(*m).is_some())
    {
        return Ok(None);
    }
    // At `Depth::Value`, through the proposition's variables as for the
    // placeholders: in `let big := e => e.snd > 1; … (big x: Bool)`, the
    // `>`'s dictionary is in `big`'s value, not in `big x` as written, and a
    // decision made before it is found goes through it, unknown, as
    // `Ord.decLessThan [?d]`, which isn't the comparison the same `>`
    // written with its type known is decided as (SW-5238).
    let unsolved = || -> Result<Vec<usize>> {
        let zonked = match depth {
            Depth::Value => {
                let value = cx.quote_folded(&cx.eval(term)?)?;
                e.zonk_keeping(&value, cx.level(), &|_| true)?
            }
            Depth::Written => e.zonk_keeping(term, cx.level(), &|_| true)?,
        };
        let noted = e.attempt.operator_dictionaries.borrow();
        Ok(zonked
            .subterms()
            .filter_map(|(t, _)| match t {
                Term::Meta(m) if noted.contains_key(m) && cx.g().meta_solution(*m).is_none() => {
                    Some(*m)
                }
                _ => None,
            })
            .collect())
    };
    let waiting = unsolved()?;
    if waiting.is_empty() {
        return Ok(None);
    }
    e.solve_ready_instances_keeping(&[], Some(&waiting))?;
    Ok(unsolved()?.first().copied())
}

/// A proposition's decision into a `Bool`, waiting for a placeholder in it
/// ([`decide_to_bool`]). It keeps the proposition's term, elaborated before
/// it waited: the term doesn't change with what the placeholder becomes,
/// only the decision does, and the placeholder in it is written as its
/// check's term when the declaration is zonked (invariant 6).
struct Decide {
    span: Span,
    term: Term,
    depth: Depth,
}

impl crate::queue::Check for Decide {
    fn display(&self, cx: &Ctx) -> Option<String> {
        // The proposition, as written where a `Bool` is expected.
        Some(cx.show(&cx.eval(&self.term).ok()?))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        // Something it still can't be decided from: wait on that.
        if let Some(blocker) = decision_blocker(cx, &self.term, self.depth)? {
            return Ok(crate::queue::Resumed::Waiting(crate::queue::on(blocker)));
        }
        // With what it waited for written in (a literal's number, not its
        // placeholder applied), so the decision sees the operands it would
        // have seen had nothing waited: `bind::decide` binds an operand
        // that isn't a literal or a variable. (After the operators are
        // specialised: that reads their dictionaries' unknowns.)
        let term = (cx.e.specialise_operators(&self.term, cx.level())?)
            .unwrap_or_else(|| self.term.clone());
        let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
        Ok(crate::queue::Resumed::Done(decided(cx, self.span, &term)?))
    }
}

/// A decision procedure for the proposition `prop`, written at `span`,
/// where the decision itself is needed as a term (`if`'s branches, or `b`
/// in `a && b`, using its proof): found at once, or, while the proposition
/// holds what its decision can't be made from yet ([`decision_blocker`]),
/// a placeholder of type `Decidable prop` that a queued [`DecideTerm`]
/// fills once it can be (step 4.3).
pub(crate) fn decision_or_wait(
    cx: &mut Ctx,
    span: Span,
    prop: &Term,
    depth: Depth,
) -> Result<crate::bind::Decision> {
    let Some(blocker) = decision_blocker(cx, prop, depth)? else {
        return crate::bind::decide(cx, prop);
    };
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    let ty = Value::Data(decidable, vec![cx.eval(prop)?].into());
    let error = Diagnostic::cannot_infer("can't decide this proposition yet")
        .with_label(span, "it holds a value whose type isn't known here");
    let check = DecideTerm {
        term: prop.clone(),
        depth,
    };
    let placeholder =
        crate::queue::queue(cx, Rc::new(check), crate::queue::on(blocker), ty, error)?;
    Ok(crate::bind::Decision::Plain(placeholder))
}

/// A decision procedure waiting for what its proposition holds
/// ([`decision_or_wait`]), as [`Decide`] waits for its `Bool`.
struct DecideTerm {
    term: Term,
    depth: Depth,
}

impl crate::queue::Check for DecideTerm {
    fn display(&self, cx: &Ctx) -> Option<String> {
        Some(format!(
            "(decision of {})",
            cx.show(&cx.eval(&self.term).ok()?)
        ))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        if let Some(blocker) = decision_blocker(cx, &self.term, self.depth)? {
            return Ok(crate::queue::Resumed::Waiting(crate::queue::on(blocker)));
        }
        let term = (cx.e.specialise_operators(&self.term, cx.level())?)
            .unwrap_or_else(|| self.term.clone());
        let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
        let decision = crate::bind::decide(cx, &term)?.term(cx)?;
        Ok(crate::queue::Resumed::Done(decision))
    }
}

/// [`decide_to_bool`]'s decision of `term`, a proposition written at `span`,
/// as a `Bool`.
///
/// An `E-AUTO-NONE` from deciding it is adjusted for this position: its
/// labels are cleared and its first note overwritten with the one about a
/// `Bool` being expected here, keeping any notes after it (a variable's,
/// added below), and it gets the label at `span`.
fn decided(cx: &mut Ctx, span: Span, term: &Term) -> Result<Term> {
    // Its operators as they are once their dictionaries are known
    // ([`decision_blocker`]).
    let specialised = cx.e.specialise_operators(term, cx.level())?;
    let term = specialised.as_ref().unwrap_or(term);
    let decision = match crate::bind::decide(cx, term) {
        Ok(decision) => decision,
        Err(mut e) if e.code == "E-AUTO-NONE" && !e.notes.is_empty() => {
            e.labels.clear();
            e.notes[0] = "a `Bool` is expected here, and a proposition is turned into one only \
                          if it has a decision procedure: an `instance` returning `Decidable …`"
                .into();
            if let Term::Var(ix) = term.strip_loc()
                && let Some(level) = cx.names.len().checked_sub(ix + 1)
            {
                if cx.names[level].starts_with('%') {
                    // A variable the compiler made (holding what an operation
                    // run first returned) has no name to show.
                    e.message = "no way to decide this proposition".into();
                } else {
                    // A written variable standing for a proposition where a
                    // `Bool` is wanted: usually a lambda's result, left a
                    // `Prop` because nothing annotated it.
                    e = e.with_note(
                        "if this variable comes from a comparison such as `<` in a lambda \
                         written without its result type, it is a `Prop`, since nothing asked \
                         for a `Bool`: annotate it, `n => (9 < n: Bool)`",
                    );
                }
            }
            return Err(e.with_label(span, "this is a proposition, and nothing decides it"));
        }
        Err(e) => return Err(e),
    };
    decision.into_bool(cx, term.clone())
}

/// `term`, of type `found`, where `expected` is expected.
pub(crate) fn compare(cx: &mut Ctx, term: Term, found: &Value, expected: &Value) -> Result<Term> {
    compare_named(cx, term, found, expected, None)
}

/// [`compare`], where `named` is `expected` as written, before it was
/// forced, if the caller has it. Then, when everything else has failed,
/// `found` and `named` that are calls of one definition are compared by
/// their arguments, solving the unknowns that stand for whole arguments
/// ([`crate::unify::unify_by_unknown_arguments`]): `Is ?doc shape`
/// against `Is (Nest 2 x) shape`, with `Is` a `∀` over a computation on
/// `doc`, where `?doc` blocks one unfolding while the other computes, so
/// comparing the unfoldings can't solve it.
fn compare_named(
    cx: &mut Ctx,
    term: Term,
    found: &Value,
    expected: &Value,
    named: Option<&Value>,
) -> Result<Term> {
    let term = compare_as_is(cx, term, found, expected, named)?;
    // A computation given as it is, where one is expected: whatever its row
    // has may run there (`L-UNUSED-ABILITY`).
    effects::note_passed(cx, found, expected);
    Ok(term)
}

/// [`compare_named`], without noting anything for lints.
fn compare_as_is(
    cx: &mut Ctx,
    term: Term,
    found: &Value,
    expected: &Value,
    named: Option<&Value>,
) -> Result<Term> {
    if unifies_with_instances(cx, found, expected)? {
        return Ok(term);
    }
    // An effectful function whose row lists the same abilities in a
    // different order, or a total one where a partial one is expected.
    if let Some(term) =
        crate::undo::transaction(cx, |cx| effects::coerce(cx, &term, found, expected))?
    {
        return Ok(term);
    }
    // A computation type over a row unknown, against a type that may yet
    // compute to a `Comp`: decided later (docs/proposals/effect-polymorphism.md
    // §5.C.1, step 5).
    if crate::rows::postpone(cx, found, expected)? {
        return Ok(term);
    }
    // A `match` not lifted yet, against the same `match` elsewhere (a
    // finished helper's call): compared again once it is lifted.
    if crate::lift::await_helpers(cx, found, expected, crate::lift::Failure::Mismatch)? {
        return Ok(term);
    }
    // A comparison stuck only on what the postponement queue still has to
    // settle (a placeholder not filled yet, an unknown a queued check waits
    // on): it waits for it (docs/proposals/postponement.md, stage 6).
    if crate::queue::compare_waiting(cx, found, expected, crate::queue::Failure::Mismatch)? {
        return Ok(term);
    }
    if let Some(term) = cx.along_match_equation(&term, found, expected)? {
        return Ok(term);
    }
    if let Some(named) = named
        && crate::undo::unify_by_unknown_arguments(cx, found, named)?
    {
        return Ok(term);
    }
    // A function left as `_` and applied in the expected type to a variable
    // that was in scope where it was written (`∀ (kk: k) => ?compareTime key
    // kk ≤ bound`, for a lemma's `cheap` argument): the call it is an
    // argument of (`≤`) is stuck on it, so unfolding the two calls never
    // says what it is, but their arguments do. Last, so that no comparison
    // that succeeded before is solved another way; and only for that shape,
    // which no pattern solves, so that a comparison that fails here and is
    // made again once more is known (a lambda held for later) still is.
    // The function is read off `found` as it computes, so it may be an
    // unfolding (`x => Some (x + 1)`) where the call's arguments as written
    // would have said `next` in a second pass ([`holes_by_arguments`]).
    if (applies_to_own_scope(cx, expected)? || applies_to_own_scope(cx, found)?)
        && crate::undo::unify_reading_arguments(cx, found, expected)?
    {
        return Ok(term);
    }
    compare_failed(cx, term, found, expected)
}

/// Whether `ty` applies an unsolved unknown to a variable of the scope it
/// was made in, as an argument given after it was made (`?f key kk`, for a
/// `_` of function type written with `key` in scope, which is `?f … key …
/// key kk` in full).
fn applies_to_own_scope(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let term = quote_folded(&g, cx.level(), ty)?;
    Ok(term.subterms().any(|(t, _)| {
        let (Term::Meta(m), args) = t.spine() else {
            return false;
        };
        if g.meta_solution(*m).is_some() {
            return false;
        }
        let Some((_, scope)) = cx.metas().meta_type(*m) else {
            return false;
        };
        let variable = |a: &&Term| match a.strip_loc() {
            Term::Var(ix) => Some(*ix),
            _ => None,
        };
        scope < args.len()
            && args[scope..].iter().filter_map(variable).any(|ix| {
                args[..scope]
                    .iter()
                    .filter_map(variable)
                    .any(|own| own == ix)
            })
    }))
}

/// [`compare`] once everything it tries has failed: a test fact built
/// from a proof of its reading, where an earlier attempt at the body
/// failed here (`build.rs`), or else the mismatch. Apart from `compare`,
/// whose frame every nested comparison pays for.
#[inline(never)]
fn compare_failed(cx: &mut Ctx, term: Term, found: &Value, expected: &Value) -> Result<Term> {
    // Where a syntax error left a hole, a mismatch that involves it is no
    // error of the program's: the term becomes another error hole, of the
    // type expected, so what flows on stays well typed (the unifier never
    // solves an error hole; docs/proposals/syntax-error-recovery.md §4.2).
    if cx.e.has_error_holes()
        && (crate::Elaborator::mentions_error_hole(cx, found)
            || crate::Elaborator::mentions_error_hole(cx, expected))
    {
        return Ok(crate::goals::error_hole(cx, expected));
    }
    if let Some(term) = crate::build::build(cx, &term, found, expected)? {
        return Ok(term);
    }
    if let Some(term) = decide_results(cx, &term, found, expected)? {
        return Ok(term);
    }
    let site = crate::build::site(cx, found, expected)?;
    // The message shows the types as the failed comparison left them, as it
    // always has: repeat it, keeping what it solved before failing.
    cx.unify(found, expected)?;
    if let Some(d) = effects::partial_mismatch(cx, found, expected)? {
        return Err(d);
    }
    let d =
        crate::numbers::explain_default(cx, cx.mismatch_of(Some(&term), expected, found), &[found]);
    Err(match site {
        crate::build::Site::At(at, fact) => d.with_build(at, fact),
        crate::build::Site::Note(note) => d.with_note(note),
        crate::build::Site::Nothing => d,
    })
}

/// Where a function returning `Bool` is expected, `term`, a function of the
/// same explicit parameters returning a proposition, is decided at each
/// argument: `x … => term x …`, with `term x …` decided as a `Bool` is
/// wherever one is expected ([`decide_or_wait`]), so a named `big := e =>
/// e.snd > 1` in `xs.filter big` gives the term `xs.filter (e => big e)`
/// does, which decides a `Nat` comparison as `Nat.leq` (D3816, Lean's
/// `Decidable.predToBool`, for any number of parameters). Only where the
/// comparison has failed otherwise, so no accepted program changes. `None`
/// unless the types have that shape, with nothing solved; an error if they
/// do but the proposition has no decision procedure.
#[inline(never)]
fn decide_results(
    cx: &mut Ctx,
    term: &Term,
    found: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    let g = cx.g();
    if !matches!(
        (force(&g, found.clone())?, force(&g, expected.clone())?),
        (
            Value::Pi(_, Icit::Explicit, ..),
            Value::Pi(_, Icit::Explicit, ..)
        )
    ) {
        return Ok(None);
    }
    let span = cx.span;
    let mut undecidable = false;
    // The arm of a `match` decided arm by arm (`decide_match.rs`) that
    // nothing decides, as shown, if that is why the decision failed.
    let mut undecided_arm: Option<String> = None;
    let decided = crate::undo::transaction(cx, |cx| {
        let mark = cx.mark();
        let mut names: Vec<Name> = Vec::new();
        let result = (|| -> Result<Option<Term>> {
            let (mut found, mut expected) = (found.clone(), expected.clone());
            while let (
                Value::Pi(x, Icit::Explicit, d1, c1, _),
                Value::Pi(_, Icit::Explicit, d2, c2, _),
            ) = (force(&g, found.clone())?, force(&g, expected.clone())?)
            {
                if !cx.unify(&d1, &d2)? {
                    return Ok(None);
                }
                cx.bind_hidden(x.clone(), (*d1).clone());
                let v = cx.last_var();
                names.push(x);
                found = c1.apply(&g, v.clone())?;
                expected = c2.apply(&g, v)?;
            }
            if !matches!(force(&g, found.clone())?, Value::Sort(Sort::Prop)) {
                return Ok(None);
            }
            // A result `{e} Bool` whose row is still unknown (`List.filter`'s
            // `p`) is a pure `Bool`, as it is for a function that returns one.
            if let Some(result) = effects::unknown_bare_value(cx, &expected)? {
                effects::settle_empty(cx, &expected)?;
                expected = result;
            }
            if !matches!(force(&g, expected.clone())?,
                Value::Data(d, _) if g.env.registry().is_data(Builtin::Bool, d))
            {
                return Ok(None);
            }
            let n = names.len();
            let mut applied = term.shift(&g, n, 0)?;
            for i in (0..n).rev() {
                applied = Term::app(applied, Term::Var(i));
            }
            match decide_or_wait(cx, span, &applied, &expected, Depth::Value) {
                Ok(decided) => Ok(Some(decided)),
                Err(e) if e.code == "E-AUTO-NONE" => {
                    undecidable = true;
                    undecided_arm = e.undecided_arm().map(str::to_string);
                    Ok(None)
                }
                Err(e) => Err(e),
            }
        })();
        cx.reset(mark);
        let Some(mut decided) = result? else {
            return Ok(None);
        };
        for name in names.into_iter().rev() {
            decided = Term::Lam(name, Icit::Explicit, Rc::new(decided), ProofMark::Unknown);
        }
        Ok(Some(decided))
    })?;
    if undecidable {
        let shown = cx.show_term(term);
        let mut error = cx
            .error(
                "E-TYPE-MISMATCH",
                format!("`{shown}` can't be used as a `Bool` test"),
                format!(
                    "a function returning `Bool` is expected, and this has type `{}`: nothing \
                     decides its proposition",
                    cx.show(found)
                ),
            )
            .with_note(
                "where a function returning `Bool` is expected, one returning a proposition is \
                 decided at each argument, but only if the proposition has a decision \
                 procedure: an `instance` returning `Decidable …`",
            )
            .with_note("write the test as a function returning `Bool` instead");
        // A `match` taken apart arm by arm: annotating its result `Bool`
        // would meet the same arm, so the note names the arm instead. Else,
        // where the `match` itself wasn't taken apart, the annotation.
        if let Some(arm) = undecided_arm {
            error = error.with_note(format!(
                "its result is a `match`, decided arm by arm, and nothing decides one of its \
                 arms: `{arm}`"
            ));
        } else if let Some(note) = let_match_note(cx, term, found, expected) {
            error = error.with_note(note);
        }
        return Err(error);
    }
    Ok(decided)
}

/// A note for a transparent `let` whose value is a `match`, met where a
/// function returning `Bool` is expected: nothing annotated its result, so
/// the `match` — checked where it's written — reads as a proposition, which
/// nothing decides. `None` unless `term` is such a `let` and its value's
/// head, under its lambdas, is a `match`. The suggested type is the wanted
/// one, `expected`, with its result `Bool`; if that still has unknowns, one
/// worked out at this span by another attempt, or else the found type with
/// a `Bool` result, which is what the message shows.
fn let_match_note(cx: &Ctx, term: &Term, found: &Value, expected: &Value) -> Option<String> {
    let Term::Var(ix) = term.strip_loc() else {
        return None;
    };
    let level = cx.names.len().checked_sub(ix + 1)?;
    let def = cx.lets[level].as_ref()?;
    if !let_value_heads_match(cx, &def.value) {
        return None;
    }
    let name = cx.show_term(term);
    let bool_ty = Term::Data(builtin_data(cx, Builtin::Bool).ok()?, Vec::new());
    let suggested = |ty: &Value| {
        let ty = cx.quote_folded(ty).ok()?;
        Some(with_bool_result(&ty, &bool_ty))
    };
    let good = suggested(expected)
        .filter(|ty| !mentions_unknown(ty))
        .map(|ty| cx.show_term(&ty));
    if let Some(shown) = &good {
        cx.e.decl
            .bool_result_hints
            .borrow_mut()
            .insert(cx.span, shown.clone());
    }
    let shown = good
        .or_else(|| cx.e.decl.bool_result_hints.borrow().get(&cx.span).cloned())
        .or_else(|| suggested(found).map(|ty| cx.show_term(&ty)))?;
    Some(format!(
        "annotate `{name}` with a `Bool` result, `let {name}: {shown} := …`: its result is a `match`, \
         which is checked where it's written, so it reads as a proposition here"
    ))
}

/// Whether `term` mentions an unknown still to be solved: such a type is no
/// use as the annotation a message suggests.
fn mentions_unknown(term: &Term) -> bool {
    term.subterms()
        .any(|(term, _)| matches!(term, Term::Meta(_)))
}

/// A function type, `ty`, with its result `Bool`: what a `let` might be
/// annotated with to make it a test.
fn with_bool_result(ty: &Term, bool_ty: &Term) -> Term {
    match ty.strip_loc() {
        Term::Pi(name, icit, dom, body, mark) => Term::Pi(
            name.clone(),
            *icit,
            dom.clone(),
            // Depth: one level per parameter of a type the user wrote.
            Rc::new(with_bool_result(body, bool_ty)),
            *mark,
        ),
        _ => bool_ty.clone(),
    }
}

/// Whether a `let`'s value, under its lambdas, is headed by a `match`: a
/// lifted helper, or the frozen metavariable standing for one before it is
/// lifted.
fn let_value_heads_match(cx: &Ctx, value: &Term) -> bool {
    let mut term = value.strip_loc();
    while let Term::Ann(inner, _) | Term::Lam(_, _, inner, _) = term {
        term = inner.strip_loc();
    }
    let (head, _) = term.spine();
    match head.strip_loc() {
        Term::Def(id) => crate::carry::is_user_match_helper(&cx.g(), *id),
        Term::Meta(m) => {
            cx.e.attempt
                .drafts
                .try_borrow()
                .is_ok_and(|drafts| drafts.iter().any(|d| d.meta == *m && d.local.is_none()))
        }
        _ => false,
    }
}

/// Whether `found` and `expected` unify within [`READ_STEPS`] steps:
/// `None` if that ran out, with nothing solved (as when they don't).
fn unify_within_read_steps(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<Option<bool>> {
    let g = cx.g();
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut steps = READ_STEPS;
    match g
        .machine
        .budget
        .limited(&mut steps, || cx.unify(found, expected))
    {
        Ok(Some(true)) => Ok(Some(true)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        outcome => {
            snapshot.restore(cx);
            outcome
        }
    }
}

/// Whether `found` and `expected` unify once the dictionaries ready to find
/// are found: `false`, with nothing solved, if there are none or they then
/// don't.
fn instances_first(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<bool> {
    Ok(crate::undo::transaction(cx, |cx| {
        if !cx.e.solve_ready_instances()? {
            return Ok(None);
        }
        let found = crate::interfaces::refresh(cx, found)?;
        let expected = crate::interfaces::refresh(cx, expected)?;
        Ok(cx.unify(&found, &expected)?.then_some(()))
    })?
    .is_some())
}

/// Whether `found` and `expected` unify, once the dictionaries they need
/// are found, if that is what was in the way ([`compare`]'s first ways; and
/// a waiting comparison's, resumed, `queue::Comparison`). Nothing is solved
/// if they don't.
pub(crate) fn unifies_with_instances(
    cx: &mut Ctx,
    found: &Value,
    expected: &Value,
) -> Result<bool> {
    match unify_within_read_steps(cx, found, expected)? {
        Some(true) => return Ok(true),
        Some(false) => {}
        // Past the cap, the dictionaries ready to find are found first, if
        // there are any, then the two compared again: a dictionary still to
        // be found, which only search can find, leaves a side stuck on it,
        // and the comparison fails only after reading both sides to the
        // end (day 7's `equationHolds`, SW-6315: `Add.zero` in an
        // `Eq.cong` function, with its type known only by now, against the
        // expected equation computed in full to `Rat` records, 59 M steps
        // to fail, then 1 M with the dictionary found). Only if that fails
        // as well is the comparison done in full, as it was.
        None => {
            if instances_first(cx, found, expected)? {
                return Ok(true);
            }
            if crate::undo::unify(cx, found, expected)? {
                return Ok(true);
            }
        }
    }
    // A dictionary still to be found may be what's in the way (`List.sort xs`
    // against its value for `Nat`): find those whose type is known by now,
    // and compare again (docs/proposals/interfaces.md, "As built (stage 3)").
    // (Read back and computed again: a projection stuck on the dictionary's
    // metavariable takes its step now.)
    // (Or found already, by the application that made it: then a side may
    // still be stuck on it.)
    let ready = cx.e.solve_ready_instances()?;
    if ready
        || (!cx.e.tables.interfaces.is_empty()
            && (crate::interfaces::stuck_on_found(cx, found)?
                || crate::interfaces::stuck_on_found(cx, expected)?))
    {
        let found = crate::interfaces::refresh(cx, found)?;
        let expected = crate::interfaces::refresh(cx, expected)?;
        if crate::undo::unify(cx, &found, &expected)? {
            return Ok(true);
        }
    }
    // A dictionary whose type only this comparison fixes (`List.sumByZero xs`
    // against `List.sumBy xs (x => 0) = 0`: only the expected type says the
    // sum is of `Nat`s). Two calls of one definition are compared by their
    // arguments only if that solves nothing, so the dictionary is compared
    // inside its unfolding (`Add.zero ?add` against `0`), fails, and the
    // types it learnt are undone with the rest. Kept here, they make the
    // dictionary ready to find; all of it is undone unless the comparison
    // then succeeds.
    if !cx.e.tables.interfaces.is_empty()
        && crate::undo::transaction(cx, |cx| {
            cx.unify(found, expected)?;
            if !cx.e.solve_ready_instances()? {
                return Ok(None);
            }
            let found = crate::interfaces::refresh(cx, found)?;
            let expected = crate::interfaces::refresh(cx, expected)?;
            Ok(cx.unify(&found, &expected)?.then_some(()))
        })?
        .is_some()
    {
        return Ok(true);
    }
    Ok(false)
}

/// Checks the application `expr` against `expected`, comparing its result
/// type with `expected` first (§7.2); `None` if that doesn't apply: `expr`
/// isn't an application of a variable or a definition, or its result type
/// depends on the arguments written or isn't known, or doesn't match
/// `expected` (and then nothing has changed). If it applies but the
/// application then fails, everything is undone and the application is
/// elaborated again the old way, with no propagation inside, and that way's
/// result is the answer: so a program rejected before keeps its message
/// (§7.4).
/// `args`, applied to a function of type `ty`, in their parameters' places
/// (`named::plan`), if they match and leave no parameter out: for the
/// speculative walks that elaborate a call as its positional form would be.
pub(crate) fn ordered_args<'a>(
    cx: &Ctx,
    ty: &Value,
    args: &[Arg<'a>],
) -> Result<Option<Vec<Arg<'a>>>> {
    let sig = crate::named::signature(cx, ty)?;
    if crate::named::split(cx, &sig, args)?.is_some() {
        return Ok(None);
    }
    Ok(match crate::named::plan(cx, &sig, args, None) {
        Ok(slots) => crate::named::positional(&slots),
        Err(_) => None,
    })
}

#[inline(never)]
fn propagate(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Option<Result<Term>>> {
    // Planned out of line, and applied out of line, so that this frame,
    // which the arguments' checks stand on, holds little more than a
    // pointer to the plan.
    let mut applies = false;
    let Some(mut plan) = propagation_plan(cx, expr, expected, named, &mut applies)? else {
        if applies {
            return Ok(Some(fallback_holding_lambdas(cx, expr, expected, named)));
        }
        return Ok(None);
    };
    match plan.apply(cx, expr.span(), expected) {
        Ok(term) => Ok(Some(Ok(term))),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // Without that rule the call has no plan: put back as it was, it is
        // elaborated exactly as it would be without the rule, inside too, so
        // the rule never rejects a call the ordinary order accepts. (Not
        // `propagate_failed`, which turns off propagation by `_`s inside,
        // which the ordinary order uses: AoC 2020 day 16's `Parse.runsBind
        // range _ secondRead [] _ after …`.)
        Err(_) if plan.by_variables => {
            let Propagation { snapshot, .. } = *plan;
            snapshot.restore(cx);
            let off = &cx.e.decl.no_variable_propagation;
            off.set(off.get() + 1);
            // Depth: one level, as `no_variable_propagation` keeps the call
            // from being planned this way again.
            let result = match propagate(cx, expr, expected, named) {
                Ok(Some(result)) => result,
                Ok(None) => fallback_inferred(cx, expr, expected, named),
                Err(e) => Err(e),
            };
            let off = &cx.e.decl.no_variable_propagation;
            off.set(off.get() - 1);
            Ok(Some(result))
        }
        Err(_) if plan.by_arguments => {
            let Propagation { snapshot, .. } = *plan;
            snapshot.restore(cx);
            Ok(Some(after_arguments_failed(cx, expr, expected, named)))
        }
        Err(propagated) => {
            let Propagation {
                args,
                pipes,
                snapshot,
                by_holes,
                by_named,
                ..
            } = *plan;
            snapshot.restore(cx);
            let args = with_pipes(&args, &pipes);
            Ok(Some(propagate_failed(
                cx,
                expr,
                (expected, named),
                &args,
                propagated,
                (by_holes, by_named),
            )))
        }
    }
}

/// [`propagate`] for an application whose result type applies one of its
/// unknowns to what another computes ([`applies_unknown`]): inferred, its
/// arguments other than lambdas checked first, then its type compared with
/// `expected`, then its lambdas checked
/// (docs/proposals/parse-proof-library.md §4).
///
/// If that fails, the application is elaborated again the ordinary way,
/// as [`propagate`] would without this rule, with no application inside
/// holding its lambdas: a call this rule doesn't help (a predicate a
/// lambda fixes) is accepted as it was. If both fail, the error is the
/// ordinary way's when the held way's is about the whole call: a first
/// lemma about another parser is then blamed, as it was, rather than the
/// `j` its mistake left unknown.
#[inline(never)]
fn fallback_holding_lambdas(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let held = (|| {
        let (term, found) = infer_expecting(cx, expr, expected, named, true)?;
        inferred_against(cx, expr, (term, found), expected, named)
    })();
    let held_error = match held {
        Ok(term) => return Ok(term),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(e) => e,
    };
    snapshot.restore(cx);
    let off = &cx.e.decl.no_holding;
    off.set(off.get() + 1);
    let ordinary = match propagate(cx, expr, expected, named) {
        Ok(Some(result)) => result,
        Ok(None) => fallback_inferred(cx, expr, expected, named),
        Err(e) => Err(e),
    };
    let off = &cx.e.decl.no_holding;
    off.set(off.get() - 1);
    match ordinary {
        Err(e) if !crate::undo::fatal(&e) && !about_whole(expr, &held_error) => Err(held_error),
        ordinary => ordinary,
    }
}

/// Whether the error `e` is about the whole of `expr`, not a part of it.
fn about_whole(expr: &Expr, e: &Diagnostic) -> bool {
    e.labels.first().is_none_or(|at| at.span == expr.span())
}

/// Whether `ty`, the result type of a call before its arguments are
/// checked, feeds what one of the unknowns made for it (those from
/// `metas_from` on) computes to another: an unknown applied to more than
/// the variables in scope (`?p ()`), as an argument of a call or of an
/// unknown that also has another of the call's unknowns among its
/// arguments, as `Parse.readsThen`'s `Parse.ReadsIn ?inv (() => ?j (?p
/// ())) ?spec`, which is `Effect.bind (?p ()) (x => ?j x)`. Compared with
/// the goal then, that is a problem with many solutions, and the
/// unifier's choice (by the arguments of two calls, after unfolding) need
/// not be the one the arguments mean: `afterMark`, which is `counted
/// (Parse.mark().left + 1)`, splits as `?p` the mark and the sum. Once the
/// arguments have fixed `?p`, it is an ordinary comparison. A predicate
/// applied to a value (`?holds 0`, `?holds ?n`) is not this shape: its
/// lambdas may be what fixes it, tried in place.
fn applies_unknown(cx: &Ctx, ty: &Value, metas_from: usize) -> Result<bool> {
    let term = cx.quote_folded(ty)?;
    let g = cx.g();
    let unknown = |m: &usize| *m >= metas_from && g.meta_solution(*m).is_none();
    let mentions_unknown = |t: &Term, but: usize| {
        t.subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if *m != but && unknown(m)))
    };
    // An unknown of the call applied to more than variables: its own.
    let applied = |t: &Term| {
        let (head, args) = t.spine();
        match head {
            Term::Meta(m) if unknown(m) => args
                .iter()
                .any(|a| !matches!(a.strip_loc(), Term::Var(_)))
                .then_some(*m),
            _ => None,
        }
    };
    Ok(term.subterms().any(|(t, _)| {
        if !matches!(t, Term::App(..)) {
            return false;
        }
        let (head, args) = t.spine();
        args.iter().any(|a| {
            let Some(inner) = applied(a.strip_loc()) else {
                return false;
            };
            matches!(head, Term::Meta(m) if *m != inner && unknown(m))
                || args
                    .iter()
                    .any(|b| !std::ptr::eq(*b, *a) && mentions_unknown(b, inner))
        })
    }))
}

/// Whether a function of type `ty` has an implicit parameter of function
/// type before its result: [`applies_unknown`] can only hold of a call of
/// one.
fn has_implicit_function(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    let mut level = cx.level();
    while let Value::Pi(_, icit, dom, cod, _) = ty {
        if icit == Icit::Implicit && matches!(force(&g, (*dom).clone())?, Value::Pi(..)) {
            return Ok(true);
        }
        ty = force(&g, cod.apply(&g, Value::var(level))?)?;
        level += 1;
    }
    Ok(false)
}

/// The end of [`propagate`]'s application at `span`, `applied`, with the
/// implicit arguments its walk made left in `supply`: compared with
/// `expected`.
#[inline(never)]
fn propagated(
    cx: &mut Ctx,
    (term, found): (Term, Value),
    span: Span,
    mut supply: Supply,
    expected: &Value,
) -> Result<Term> {
    let term = Term::Loc(span, Rc::new(term));
    let (term, found) = insert_with(cx, term, found, &mut supply)?;
    if !supply.is_empty() {
        // The types as elaborated didn't line up with the walk's.
        return Err(Diagnostic::error(
            "E-PROPAGATE",
            "unused implicit arguments",
        ));
    }
    compare(cx, term, &found, expected)
}

/// After [`propagate`] failed for the application `expr`, whose result type
/// matched `expected` only by the arguments of the two calls: put back as it
/// was, `expr` elaborated as it would have been had that comparison failed,
/// inferred and then compared ([`fallback_inferred`]), so its error is the
/// one it would have given. Inside, applications still use their expected
/// types first, all but by arguments.
#[inline(never)]
fn after_arguments_failed(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let off = &cx.e.decl.no_argument_propagation;
    off.set(off.get() + 1);
    let result = fallback_inferred(cx, expr, expected, named);
    let off = &cx.e.decl.no_argument_propagation;
    off.set(off.get() - 1);
    result
}

/// After [`propagate`] failed with `propagated` for the application `expr`
/// of `args`, put back as it was: `expr` elaborated again as it would have
/// been without this propagation: its result, or the error to give if it
/// fails.
#[inline(never)]
fn propagate_failed(
    cx: &mut Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
    args: &[Arg],
    propagated: Diagnostic,
    (by_holes, by_named): (bool, bool),
) -> Result<Term> {
    // Elaborated again as it would have been without this
    // propagation. After one by `_`s, the applications inside still
    // use their expected types, all but those by `_`s, so what was
    // accepted before still is, and a failure isn't tried twice at
    // every level.
    let off = if by_holes {
        &cx.e.decl.no_hole_propagation
    } else {
        &cx.e.decl.no_propagation
    };
    off.set(off.get() + 1);
    let old = (|| {
        let (term, found) = infer(cx, expr)?;
        let (term, found) = insert(cx, term, found)?;
        compare_named(cx, term, &found, expected, Some(named))
    })();
    let off = if by_holes {
        &cx.e.decl.no_hole_propagation
    } else {
        &cx.e.decl.no_propagation
    };
    off.set(off.get() - 1);
    // Both fail inside the same argument: the first knew what the
    // argument must prove, where the second only had unknowns (a
    // `rewrite` in `Eq.trans (List.filterSkip _ _ _ (rewrite …)) e`
    // against a goal of `?p ?x = False`, SW-931). Or the call met its goal
    // only as written ([`as_named`]): the second, compared with the goal
    // computed, fails at the whole call with the implicits the goal's
    // arguments gave left unknown, where the first failed inside an
    // argument, knowing them (SW-3534).
    match old {
        Err(old)
            if !crate::undo::fatal(&old)
                && (in_same_argument(args, &propagated, &old)
                    || by_named && inside_argument(args, &propagated)) =>
        {
            Err(propagated)
        }
        old => old,
    }
}

/// An application [`propagate`] elaborates against its expected type,
/// planned by [`propagation_plan`]: the head, the arguments (those written
/// `_` checked first are in `pipes`), the implicit arguments the walk made,
/// and where to go back to if it fails.
struct Propagation<'a> {
    /// Taken by [`Propagation::apply`].
    head: Option<(Term, Value)>,
    args: Vec<Arg<'a>>,
    pipes: Vec<(usize, Piped)>,
    supply: Supply,
    snapshot: crate::undo::Snapshot,
    by_holes: bool,
    /// Matched only against the expected type as written ([`as_named`], or
    /// by the unknown arguments of two calls of one definition).
    by_named: bool,
    /// Matched not by `_`s but by the arguments of the two calls, the plain
    /// comparison having failed.
    by_arguments: bool,
    /// Matched only because variables the result type mentions were checked
    /// first with the `_`s (SW-5220).
    by_variables: bool,
}

/// `args` with those at the positions in `pipes` (written `_`, and checked
/// first) replaced by their values.
fn with_pipes<'a>(
    args: &'a [Arg<'a>],
    pipes: &'a [(usize, Piped)],
) -> std::borrow::Cow<'a, [Arg<'a>]> {
    if pipes.is_empty() {
        return std::borrow::Cow::Borrowed(args);
    }
    let with_pipes = (args.iter().enumerate())
        .map(|(i, arg)| match pipes.iter().find(|(at, _)| *at == i) {
            Some((_, piped)) => Arg::Piped(piped),
            None => *arg,
        })
        .collect();
    std::borrow::Cow::Owned(with_pipes)
}

impl Propagation<'_> {
    /// The application at `span`, elaborated as planned, as `infer` and
    /// then `insert` would, and compared with `expected`.
    #[inline(never)]
    fn apply(&mut self, cx: &mut Ctx, span: Span, expected: &Value) -> Result<Term> {
        cx.g().machine.budget.nesting(PASS)?;
        let head = self.head.take().expect("applied once");
        let mut supply = std::mem::take(&mut self.supply);
        let args = with_pipes(&self.args, &self.pipes);
        let applied = apply_args_with(cx, head, &args, &mut supply)?;
        propagated(cx, applied, span, supply, expected)
    }
}

/// The first half of [`propagate`]: the application `expr` against
/// `expected` (named `named`), if its result type as written unifies with
/// it before the arguments are checked; `None`, with everything as it was,
/// if not.
///
/// `applies` is set, and `None` returned, if the result type applies an
/// unknown of the call to what another of its unknowns computes
/// ([`applies_unknown`]).
#[inline(never)]
fn propagation_plan<'a>(
    cx: &mut Ctx,
    expr: &'a Expr,
    expected: &Value,
    named: &Value,
    applies: &mut bool,
) -> Result<Option<Box<Propagation<'a>>>> {
    if matches!(
        force(&cx.g(), expected.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(None);
    }
    let (head, mut args) = spine(expr);
    if args.is_empty() && !matches!(head, Expr::Field(..)) {
        return Ok(None);
    }
    let (head, args) = if let Expr::Field(recv, field, id) = head {
        // `recv.f a` is `T.f … recv …` (SW-129).
        let Some((head, full)) = crate::dot::prefix_form(cx, recv, field, id, &args)? else {
            return Ok(None);
        };
        (head, full)
    } else {
        let Some(head) = known_head(cx, head) else {
            return Ok(None);
        };
        // A call that fills defaults is elaborated the ordinary way.
        if crate::defaults::of_head(cx, &head.0).is_some() {
            return Ok(None);
        }
        // Named arguments in their places; a call with a parameter left
        // out (a function) or arguments that don't match is elaborated
        // the ordinary way.
        if crate::named::any(&args) {
            let Some(ordered) = ordered_args(cx, &head.1, &args)? else {
                return Ok(None);
            };
            args = ordered;
        }
        (head, args)
    };
    let mut snapshot = crate::undo::Snapshot::take(cx);
    let metas_from = cx.metas().metas.borrow().len();
    let mut found = written_result(cx, &head.1, &args, false)?;
    // A result type that depends only on arguments written `_` (a lemma's
    // conclusion, as `Parse.readsBind _ _ _ _ reads (x => …)`'s), or on
    // those and variables (`List.countCongMem xs _ _ (x _ => …)`, SW-5220):
    // the unknowns the `_`s get stand for them, so the conclusion is compared
    // with the goal before the arguments are checked, and a lambda among
    // them is checked once, against a known type. Checked first, it would
    // be checked in place, fail, and be checked again after the
    // comparison, and so would every lambda nested in it: twice the work
    // at every level (proofs-about-definitions.md §1.2, D2342).
    let by_holes = found.is_none()
        && cx.e.decl.no_hole_propagation.get() == 0
        && args
            .iter()
            .any(|a| matches!(a, Arg::Explicit(Expr::Hole(_))));
    let mut by_variables = false;
    if by_holes {
        snapshot.restore(cx);
        snapshot = crate::undo::Snapshot::take(cx);
        let mut mentioned = Vec::new();
        found = written_result_with(cx, &head.1, &args, true, &[], &mut mentioned)?;
        // What it still mentions besides the `_`s are variables: checked
        // first too, they say what they are as a `_` would.
        if found.is_none()
            && !mentioned.is_empty()
            && cx.e.decl.variable_propagation.get()
            && cx.e.decl.no_variable_propagation.get() == 0
            && mentioned_variables(cx, &args, &mentioned)?
        {
            snapshot.restore(cx);
            snapshot = crate::undo::Snapshot::take(cx);
            found = written_result_with(cx, &head.1, &args, true, &mentioned, &mut Vec::new())?;
            by_variables = found.is_some();
            let plans = &cx.e.decl.variable_plans;
            plans.set(plans.get() + usize::from(by_variables));
        }
    }
    let Some((written, supply, doms, checked)) = found else {
        // A result that mentions an implicit argument given by name (`[j :=
        // …]` of `Parse.readsThen`) still applies the others' unknowns.
        snapshot.restore(cx);
        if cx.e.decl.no_holding.get() == 0
            && args.iter().any(|a| matches!(a, Arg::Named(..)))
            && has_implicit_function(cx, &head.1)?
        {
            let unnamed: Vec<Arg> = (args.iter().copied())
                .filter(|a| !matches!(a, Arg::Named(..)))
                .collect();
            let snapshot = crate::undo::Snapshot::take(cx);
            let metas_from = cx.metas().metas.borrow().len();
            if let Some((written, ..)) = written_result(cx, &head.1, &unnamed, false)? {
                *applies = applies_unknown(cx, &written, metas_from)?;
            }
            snapshot.restore(cx);
        }
        return Ok(None);
    };
    // `applies_unknown` and `has_implicit_function` evaluate and quote, a
    // few steps a call: a call that made no unknown (`f x`, `f (f x)`, for
    // a `f` with no implicit parameters) has nothing for them to find.
    if cx.metas().metas.borrow().len() > metas_from
        && cx.e.decl.no_holding.get() == 0
        && has_implicit_function(cx, &head.1)?
        && applies_unknown(cx, &written, metas_from)?
    {
        snapshot.restore(cx);
        *applies = true;
        return Ok(None);
    }
    // The arguments written `_`, with the unknowns they got, and the
    // variables checked with them.
    let pipes: Vec<(usize, Piped)> = (checked.into_iter())
        .map(|(i, term)| {
            let span = match args[i] {
                Arg::Explicit(hole) => hole.span(),
                _ => unreachable!("only explicit `_`s and variables are checked first"),
            };
            let piped = Piped {
                term,
                ty: doms[i].clone(),
                span,
                origin: PipeOrigin::Made(|cx, piped, dom| {
                    made_mismatch(cx, piped, dom, "a call's `_` arguments")
                }),
            };
            (i, piped)
        })
        .collect();
    let written_args = with_pipes(&args, &pipes);
    // A result in a bare row not known yet (`List.map`'s `{e} (List b)`):
    // its value type is compared, and the row is left to the arguments, so a
    // callback with abilities makes it effectful (D1124) before the
    // comparison at the end settles it.
    let written = effects::unknown_bare_value(cx, &written)?.unwrap_or(written);
    name_unknown(cx, &written, named)?;
    // As the comparison after a lambda put off is (`finish_application`):
    // if the plain comparison fails, the unknowns may be solved from the
    // arguments of two calls of the same definition (`Reads (() => bind
    // (?p ()) ?j) …` against `Reads twoLetters …`), which only their
    // arguments can say. Left to that later comparison, they stay unknown
    // while the arguments are checked: a lemma's type parameters (an
    // ability's `t` in `Parse.readsThen`) among them, so each argument is
    // checked against a type that can't fail early, and a lambda is checked
    // in place, fails, and is checked again (SW-3281).
    // A call of the same definition as the goal as written, an unknown of
    // the call blocking what its type computes to, meets the goal by its
    // arguments: `lawfulOfPermits _ _ (…)` against `X.Lawful holds`, with
    // `X` a record, computes to a `?p.narrow s c` that no pattern solves
    // from what `X.narrow s c` computes to, but `?p` is `X`. Left to the
    // comparison at the end, the lambda would be checked with `?p` unknown,
    // where a `match` inside it can't refine what mentions `?p`, and `?p`
    // is left unsolved (SW-6253).
    let plain = crate::undo::unify(cx, &written, expected)?;
    let by_named = !plain
        && (as_named(cx, &written, expected, named)?
            || crate::undo::unify_by_unknown_arguments(cx, &written, named)?);
    let plain = plain || by_named;
    let by_arguments = !plain
        && (by_holes || cx.e.decl.no_argument_propagation.get() == 0)
        && crate::undo::unify_solving_arguments(cx, &written, expected)?;
    let matched = plain || by_arguments;
    if !matched {
        snapshot.restore(cx);
        return Ok(None);
    }
    // A variable passed where that unknown is expected (`counts` in `same
    // counts`) gets the name too: checked against the unknown's solution, it
    // couldn't tell the name from there.
    for (arg, dom) in written_args.iter().zip(&doms) {
        if let Arg::Explicit(Expr::Var(name)) = arg
            && cx.local(&name.text)?.is_none()
            && let Some(level) = cx.lookup(&name.text)
        {
            let found = cx.types[level].clone();
            name_unknown(cx, &found, dom)?;
        }
    }
    Ok(Some(Box::new(Propagation {
        head: Some(head),
        args,
        pipes,
        supply,
        snapshot,
        by_holes,
        by_named,
        by_arguments: by_arguments && !by_holes,
        by_variables,
    })))
}

/// Whether the errors `first` and `second` both point inside the same
/// explicit argument among `args`: anywhere in a lambda, and strictly inside
/// any other argument, so in one of its parts (the `rewrite` in
/// `List.filterSkip _ _ _ (rewrite …)`). An error about a whole argument
/// that isn't a lambda (`True` in `chooseFirst 5 True` at `Int`) keeps the
/// second's message, which says how its type was fixed, unless the first
/// isn't a type mismatch: then the argument was checked against what it
/// must be and failed at that (`byComputing` in `Decidable.yes byComputing`, `E-REFL`), where
/// the second only had an unknown to check it against.
fn in_same_argument(args: &[Arg], first: &Diagnostic, second: &Diagnostic) -> bool {
    let whole_ok = first.code != "E-TYPE-MISMATCH";
    let (Some(first), Some(second)) = (first.labels.first(), second.labels.first()) else {
        return false;
    };
    let inside = |outer: Span, inner: Span| {
        outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
    };
    args.iter().any(|arg| match arg {
        Arg::Explicit(lambda @ (Expr::Lam(..) | Expr::TypedLam(..))) => {
            inside(lambda.span(), first.span) && inside(lambda.span(), second.span)
        }
        Arg::Explicit(value) => {
            let whole = value.span();
            let part = |span: Span| inside(whole, span) && (whole_ok || span != whole);
            part(first.span) && part(second.span)
        }
        _ => false,
    })
}

/// Whether the error `e` points inside one of the explicit arguments
/// `args`.
fn inside_argument(args: &[Arg], e: &Diagnostic) -> bool {
    let Some(at) = e.labels.first() else {
        return false;
    };
    args.iter().any(|arg| match arg {
        Arg::Explicit(value) => {
            let whole = value.span();
            whole.file == at.span.file && whole.start <= at.span.start && at.span.end <= whole.end
        }
        _ => false,
    })
}

/// [`propagate`] for an effectful call (`effects::comp_app`): `head`, a
/// function of type `ty`, applied to `args` (already free of operations,
/// and in parameter order), whose result is a computation expected to
/// return an `expected`. That value type is compared with `expected` before
/// the arguments are checked, as a pure call's whole result type is, so
/// `Abort.orElse 0 (() => …)` at `Int` checks the `0` as an `Int` (SW-223). The row isn't compared: the
/// caller fits it to its own by lifting. `None` if that doesn't apply (no
/// arguments, an unknown `expected`, a result type that depends on the
/// arguments or isn't a computation, or a value type that doesn't match), or
/// if the application then fails: everything is undone, and the caller
/// applies the arguments as before, so a rejected program keeps its message.
pub(crate) fn propagate_comp(
    cx: &mut Ctx,
    head: &(Term, Value),
    args: &[Arg],
    expected: &Value,
) -> Result<Option<(Term, Value)>> {
    if args.is_empty()
        || cx.e.decl.no_propagation.get() != 0
        || matches!(
            force(&cx.g(), expected.clone())?,
            Value::Neutral(Head::Meta(_), _)
        )
    {
        return Ok(None);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let Some((written, mut supply, ..)) = written_result(cx, &head.1, args, false)? else {
        snapshot.restore(cx);
        return Ok(None);
    };
    let Some((_, value)) = effects::comp_parts(cx, &written)? else {
        snapshot.restore(cx);
        return Ok(None);
    };
    if !cx.unify(&value, expected)? {
        snapshot.restore(cx);
        return Ok(None);
    }
    let result = (|| -> Result<(Term, Value)> {
        let (term, found) = apply_args_with(cx, head.clone(), args, &mut supply)?;
        let (term, found) = insert_with(cx, term, found, &mut supply)?;
        if !supply.is_empty() {
            // The types as elaborated didn't line up with the walk's.
            return Err(Diagnostic::error(
                "E-PROPAGATE",
                "unused implicit arguments",
            ));
        }
        Ok((term, found))
    })();
    match result {
        Ok(found) => Ok(Some(found)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// `W-LAMBDA-SHADOW` (docs/proposals/lambda-syntax.md §7.2): a lambda with two
/// or more parameters whose first is a plain name that, in the scope around
/// the lambda, is a function: `map x => …` where `map (x => …)` was probably
/// meant. Returns the lambda's first two parameters then, and records the
/// warning (once per lambda). Called for the lambda as written, not for the
/// rest of its parameters that checking peels off one at a time.
fn lambda_shadow(
    cx: &mut Ctx,
    names: &[AstName],
    span: Span,
) -> Result<Option<(AstName, AstName)>> {
    let [first, second, ..] = names else {
        return Ok(None);
    };
    // A pattern parameter is named `%arg…`, and `_` hides nothing; the first
    // parameter is the lambda's first token, unless a typed parameter came
    // before it.
    if first.text.starts_with('%') || first.text == "_" || first.span.start != span.start {
        return Ok(None);
    }
    if !names_a_function(cx, &first.text)? {
        return Ok(None);
    }
    let mut seen = cx.e.attempt.lambda_warnings.borrow_mut();
    if !seen
        .iter()
        .any(|w| w.labels.first().is_some_and(|l| l.span == first.span))
    {
        seen.push(
            Diagnostic::warning(
                "W-LAMBDA-SHADOW",
                format!(
                    "this lambda's first parameter `{}` hides the function `{}`",
                    first.text,
                    hidden_function_name(cx, &first.text)
                ),
            )
            .with_label(first.span, format!("`{}` is a parameter here", first.text))
            .with_note(shadow_advice(first, second)),
        );
    }
    Ok(Some((first.clone(), second.clone())))
}

/// The function `name` names, in full where it's declared outside the
/// module (`Parse.span` for `span`), so a name brought in unqualified says
/// where it's from.
fn hidden_function_name(cx: &Ctx, name: &str) -> String {
    if cx.local(name).ok().flatten().is_some() || cx.lookup(name).is_some() {
        return name.to_string();
    }
    match cx.e.resolve(name) {
        scope::Resolved::Found { key, rest, .. }
            if rest.is_empty()
                && key.strip_prefix(cx.e.unit.namespace_root.as_str()) != Some(name) =>
        {
            scope::display(key).to_string()
        }
        _ => name.to_string(),
    }
}

fn shadow_advice(first: &AstName, second: &AstName) -> String {
    format!(
        "if you meant to pass a lambda to `{0}`, put it in brackets: `{0} ({1} => …)`; \
         otherwise rename the parameter",
        first.text, second.text
    )
}

/// A lambda whose second parameter shadows a function, as an error frame
/// (D2091): `W-LAMBDA-SHADOW`'s advice on an error in its body, also from a
/// check that waits and fails later.
struct ShadowFrame {
    shadowed: (AstName, AstName),
}

impl crate::queue::ErrorFrame for ShadowFrame {
    fn map(&self, _cx: &mut Ctx, d: Diagnostic) -> Diagnostic {
        shadow_note(d, Some(&self.shadowed))
    }
}

/// `d`, with `W-LAMBDA-SHADOW`'s advice added if it was reported inside or at
/// a lambda that shadows a function.
fn shadow_note(d: Diagnostic, shadowed: Option<&(AstName, AstName)>) -> Diagnostic {
    match shadowed {
        Some((first, second)) => {
            let advice = shadow_advice(first, second);
            if d.notes.contains(&advice) {
                d
            } else {
                d.with_note(advice)
            }
        }
        None => d,
    }
}

/// Whether `name`, as seen from where the lambda starts, is a function: a
/// local variable or local definition whose type is one, a definition, or a
/// definition of this module not checked yet that is declared with a function
/// type. An ability's operation counts when its first argument is itself a
/// function: `span (total => …)` could be meant, but `read value => …` can't
/// mean `read (value => …)` when `read` takes a `Path` (SW-3453).
fn names_a_function(cx: &mut Ctx, name: &str) -> Result<bool> {
    let g = cx.g();
    let takes_argument = |ty: &Value| -> Result<bool> { takes_lambda_argument(&g, ty) };
    if let Some((_, ty)) = cx.local(name)? {
        return takes_argument(&ty);
    }
    if let Some(level) = cx.lookup(name) {
        return takes_argument(&cx.types[level]);
    }
    let named = cx.e.named(name).map(|(global, _)| *global);
    match named {
        Some(Global::Def(id)) => takes_argument(g.def(id).ty_value()),
        Some(Global::Op(a, i)) => {
            let (_, ty) = crate::effects::op_value(cx, a, i)?;
            takes_function_argument(&g, &ty)
        }
        Some(Global::Unchecked(item)) => Ok(cx.e.item_is_function(item)),
        // A library name whose file isn't loaded: the index knows its type's shape.
        Some(Global::Pending(file, _)) => Ok(cx.e.pending_is_function(name, file)),
        _ => Ok(false),
    }
}

/// Whether `ty`'s first explicit argument, after implicit and `auto` ones, is
/// itself a function type, so an unbracketed lambda could have been meant for
/// the argument.
fn takes_function_argument(g: &Ev<'_>, ty: &Value) -> Result<bool> {
    let mut ty = force(g, ty.clone())?;
    loop {
        match ty {
            Value::Pi(_, Icit::Implicit | Icit::Auto, _, cod, _) => {
                ty = force(g, cod.apply(g, Value::dummy_var())?)?;
            }
            Value::Pi(_, Icit::Explicit, dom, _, _) => {
                return Ok(matches!(force(g, (*dom).clone())?, Value::Pi(..)));
            }
            _ => return Ok(false),
        }
    }
}

/// Whether `ty` is a function that has an explicit argument a lambda could
/// take: after its implicit and `auto` arguments, a first argument that
/// isn't `()` (`def entry(): T` takes none, so `entry x => …` can't mean
/// `entry (x => …)`).
fn takes_lambda_argument(g: &Ev<'_>, ty: &Value) -> Result<bool> {
    let mut ty = force(g, ty.clone())?;
    loop {
        match ty {
            Value::Pi(_, Icit::Implicit | Icit::Auto, _, cod, _) => {
                // A stand-in for the binder: only the shape of the rest matters.
                ty = force(g, cod.apply(g, Value::dummy_var())?)?;
            }
            Value::Pi(_, Icit::Explicit, dom, _, _) => {
                return Ok(!matches!(force(g, (*dom).clone())?, Value::Data(d, _)
                    if &**g.data(d).path() == "Std.Builtin.UnitType"));
            }
            _ => return Ok(false),
        }
    }
}

/// The function at the head of an application, if it's a variable or a
/// definition, as `infer_app` finds it (without inserting implicit
/// arguments).
pub(crate) fn known_head(cx: &Ctx, head: &Expr) -> Option<(Term, Value)> {
    let Expr::Var(name) = head else {
        return None;
    };
    if let Ok(Some(local)) = cx.local(&name.text) {
        cx.note_local_use(name, &local.1);
        return Some(local);
    }
    if let Some(level) = cx.lookup(&name.text) {
        cx.e.note_local(cx, name, &cx.types[level]);
        return Some((Term::Var(cx.level() - 1 - level), cx.types[level].clone()));
    }
    if as_fields(cx, name).is_some()
        || matches!(name.text.as_str(), "byComputing" | "J")
        || crate::quot::head_form(cx, &name.text).is_some()
    {
        return None;
    }
    match cx.e.named(&name.text) {
        Some((Global::Def(id), _)) => {
            // Propagation elaborates the application from this head without
            // going through `infer_app`, which would note the name.
            cx.e.note_name(name);
            Some((Term::Def(*id), crate::kernel::def_ty(&cx.g(), *id).ok()?))
        }
        _ => None,
    }
}

/// The type of the application of a function of type `ty` to `args`, before
/// they're checked (§7.2): implicit parameters get metavariables, as
/// `apply_args` and then `insert` would give them, returned in order;
/// parameters given by `args` get fresh variables. `None` if the type
/// mentions those variables (it depends on the arguments' values), or isn't
/// known, or an auto parameter is met after an argument (its proposition
/// could mention it) or in the result.
///
/// With `holes`, an argument written `_` whose parameter type doesn't
/// mention the arguments before it is checked here, as it would be in its
/// place, and the type depends on the unknown it gets rather than on a fresh
/// variable; each such argument's place and term are returned
/// (proofs-about-definitions.md §5, option B).
fn written_result(
    cx: &mut Ctx,
    ty: &Value,
    args: &[Arg],
    holes: bool,
) -> Result<Option<WrittenResult>> {
    written_result_with(cx, ty, args, holes, &[], &mut Vec::new())
}

/// [`written_result`], also checking first the arguments at `vars`, each a
/// variable in scope (SW-5220), as a `_` is; and where the result mentions
/// arguments, their places in `mentioned`.
fn written_result_with(
    cx: &mut Ctx,
    ty: &Value,
    args: &[Arg],
    holes: bool,
    vars: &[usize],
    mentioned: &mut Vec<usize>,
) -> Result<Option<WrittenResult>> {
    let g = cx.g();
    let base = cx.level();
    let mut ty = ty.clone();
    let mut supply = Supply::new();
    let mut doms = Vec::new();
    let mut checked = Vec::new();
    let mut written = 0;
    for (i, arg) in args.iter().enumerate() {
        let stop = |x: &Name, icit: Icit| match arg {
            Arg::Named(name, _) => icit.is_implicit() && **x == *name.text,
            Arg::NamedExplicit(..) => icit == Icit::Explicit,
            Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_) => icit == Icit::Explicit,
        };
        let Some(Value::Pi(_, icit, dom, cod, _)) =
            implicits(cx, &mut ty, &mut supply, written, stop)?
        else {
            return Ok(None);
        };
        if icit == Icit::Auto {
            return Ok(None);
        }
        doms.push((*dom).clone());
        let first = match (holes, arg) {
            (true, Arg::Explicit(hole @ Expr::Hole(_))) => Some(hole),
            (_, Arg::Explicit(var @ Expr::Var(_))) if vars.contains(&i) => Some(var),
            _ => None,
        };
        if let Some(early) = first
            && !mentions_any(&g, base + written, &dom, written)?
            && let Some(term) = checked_early(cx, early, &dom)?
        {
            let value = cx.eval(&term)?;
            checked.push((i, term));
            ty = cod.apply(&g, value)?;
        } else {
            ty = cod.apply(&g, Value::var(base + written))?;
        }
        written += 1;
    }
    if implicits(cx, &mut ty, &mut supply, written, |_, _| false)?.is_none() {
        return Ok(None);
    }
    // What's left: an auto parameter anywhere in it rules propagation out.
    let mut rest = ty.clone();
    let mut level = base + written;
    loop {
        match force(&g, rest)? {
            Value::Pi(_, Icit::Auto, _, _, _) => return Ok(None),
            Value::Pi(_, _, _, cod, _) => {
                rest = cod.apply(&g, Value::var(level))?;
                level += 1;
            }
            _ => break,
        }
    }
    let term = quote_folded(&g, base + written, &ty)?;
    mentioned.extend((0..written).filter(|&i| term.mentions(written - 1 - i)));
    if !mentioned.is_empty() {
        return Ok(None);
    }
    Ok(Some((ty, supply, doms, checked)))
}

/// Whether the arguments at `places` among `args` are all variables in
/// scope (a parameter, a lambda's or a pattern's), not local definitions or
/// globals.
fn mentioned_variables(cx: &Ctx, args: &[Arg], places: &[usize]) -> Result<bool> {
    for &i in places {
        let Some(Arg::Explicit(Expr::Var(name))) = args.get(i) else {
            return Ok(false);
        };
        if cx.lookup(&name.text).is_none() || cx.local(&name.text)?.is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `arg`, a `_` or a variable, checked against `dom` before the other
/// arguments by [`written_result`]; `None`, with nothing changed, if a
/// variable doesn't check outright (it has another type, or its comparison
/// would wait for an unknown and could fail later, past the point where the
/// call can still be elaborated the ordinary way).
fn checked_early(cx: &mut Ctx, arg: &Expr, dom: &Value) -> Result<Option<Term>> {
    if matches!(arg, Expr::Hole(_)) {
        return check(cx, arg, dom).map(Some);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let queued = cx.e.attempt.queue.len();
    match check(cx, arg, dom) {
        Ok(term) if cx.e.attempt.queue.len() == queued => Ok(Some(term)),
        Ok(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// [`written_result`]'s answer: the result type, the implicit arguments, the
/// parameter types of `args`, and the arguments written `_` (and variables)
/// checked already.
type WrittenResult = (Value, Supply, Vec<Value>, Vec<(usize, Term)>);

/// Whether `ty`, at `level`, mentions any of the `count` variables just
/// below it.
fn mentions_any(g: &Ev, level: usize, ty: &Value, count: usize) -> Result<bool> {
    // Calls stay folded: reading back their unfoldings can be costly, and a
    // call mentions every variable its unfolding does.
    let term = quote_folded(g, level, ty)?;
    Ok((0..count).any(|i| term.mentions(i)))
}

/// Gives the implicit parameters at the front of `ty` metavariables, added
/// to `supply`, until `stop` says to stop at one: that parameter's function
/// type (or `ty`, forced, if it isn't a function type). An auto parameter
/// met before any argument is written (`Set.fromList [auto ord: Ord k] xs`)
/// gets a metavariable too, recorded as an obligation as `insert` would, so
/// the result type reaches the arguments first (its proposition can't
/// mention an argument). `None` at an auto parameter after `written`
/// arguments.
fn implicits(
    cx: &mut Ctx,
    ty: &mut Value,
    supply: &mut Supply,
    written: usize,
    stop: impl Fn(&Name, Icit) -> bool,
) -> Result<Option<Value>> {
    let g = cx.g();
    loop {
        let forced = force(&g, ty.clone())?;
        match &forced {
            Value::Pi(x, icit, _, _, _) if stop(x, *icit) => return Ok(Some(forced)),
            Value::Pi(_, Icit::Auto, _, _, _) if written > 0 => return Ok(None),
            Value::Pi(_, icit @ (Icit::Implicit | Icit::Auto), dom, cod, _) => {
                let meta = implicit_arg(cx, *icit, dom);
                let value = cx.eval(&meta)?;
                supply.push_back(meta);
                *ty = cod.apply(&g, value)?;
            }
            _ => return Ok(Some(forced)),
        }
    }
}

/// The prelude's data type `b`, which syntax stands for (the built-in
/// registry, docs/proposals/namespaces.md §4.7): by identity, never by what
/// its name means here.
pub fn builtin_data(cx: &Ctx, b: Builtin) -> Result<DataId> {
    cx.g()
        .env
        .registry()
        .data(b)
        .ok_or_else(|| missing_builtin(cx, b))
}

/// The projection of field `i` of the prelude's `Decidable`: 0 is `holds`, 1
/// `sound` and 2 `complete`.
pub fn decidable_field(cx: &Ctx, i: usize) -> Result<stitchwort_core::DefId> {
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    cx.e.tables
        .records
        .get(&decidable)
        .and_then(|r| r.projections.get(i).copied().flatten())
        .ok_or_else(|| missing_builtin(cx, Builtin::Decidable))
}

/// The prelude's constructor `b`: its data type and index.
pub fn builtin_ctor(cx: &Ctx, b: Builtin) -> Result<(DataId, usize)> {
    cx.g()
        .env
        .registry()
        .ctor(b)
        .ok_or_else(|| missing_builtin(cx, b))
}

/// The prelude's definition `b`.
pub fn builtin_def(cx: &Ctx, b: Builtin) -> Result<stitchwort_core::DefId> {
    cx.g()
        .env
        .registry()
        .def(b)
        .ok_or_else(|| missing_builtin(cx, b))
}

/// Only while the prelude loads, before `b`'s declaration is admitted: user
/// code isn't elaborated until every built-in is bound.
fn missing_builtin(cx: &Ctx, b: Builtin) -> Diagnostic {
    Diagnostic::unknown_name(format!("this needs the prelude's `{}`", b.name()))
        .with_needs_prelude()
        .with_label(cx.span, "here")
}

/// A qualified name that's really field access: its first component is a
/// local variable (`P.name`), or it names a declaration followed by
/// components that don't (`Origin.x`).
fn as_fields(cx: &Ctx, name: &AstName) -> Option<Expr> {
    let (first, _) = name.text.split_once('.')?;
    let parts: Vec<&str> = name.text.split('.').collect();
    let taken = if cx.lookup(first).is_some() {
        1
    } else {
        match cx.e.resolve(&name.text) {
            // A type has no fields: `List.chunksOf` is a function of
            // `List`'s, and if there's none, that's the error
            // (`Elaborator::no_member`).
            crate::scope::Resolved::Found { global, .. } if cx.e.is_type_former(global) => {
                return None;
            }
            crate::scope::Resolved::Found { rest, .. } if !rest.is_empty() => {
                parts.len() - rest.len()
            }
            _ => return None,
        }
    };
    let mut expr = Expr::Var(AstName {
        text: parts[..taken].join("."),
        span: name.span,
    });
    for field in &parts[taken..] {
        expr = Expr::Field(
            Box::new(expr),
            AstName {
                text: field.to_string(),
                span: name.span,
            },
            NodeId::fresh(),
        );
    }
    Some(expr)
}

/// If `expr` is a constructor applied to explicit arguments: the constructor
/// and the arguments.
fn ctor_head<'a>(cx: &Ctx, expr: &'a Expr) -> Result<Option<(DataId, usize, Vec<CtorArg<'a>>)>> {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(a.as_ref());
        head = f;
    }
    args.reverse();
    let Expr::Var(name) = head else {
        return Ok(None);
    };
    if cx.lookup(&name.text).is_some() || as_fields(cx, name).is_some() {
        return Ok(None);
    }
    cx.e.note_name(name);
    match cx.e.named(&name.text) {
        Some((Global::Ctor(d, c), _)) => {
            let args = (args.into_iter())
                .map(|a| match a {
                    Expr::NamedArg(n, e, _, Bracket::Square) => CtorArg::Named(n, e),
                    Expr::NamedArg(n, e, _, Bracket::Round) => CtorArg::NamedExplicit(n, e),
                    e => CtorArg::Pos(e),
                })
                .collect();
            Ok(Some((*d, *c, args)))
        }
        _ => Ok(None),
    }
}

/// An argument of a constructor: positional, for an explicit field,
/// `[n := e]`, for an implicit one (docs/proposals/indexed-families.md §7.2),
/// or `(n := e)`, for an explicit one by name (D1096).
#[derive(Clone, Copy)]
pub(crate) enum CtorArg<'a> {
    Pos(&'a Expr),
    Named(&'a AstName, &'a Expr),
    NamedExplicit(&'a AstName, &'a Expr),
}

/// An unknown for each binder of `telescope` (a data type's parameters, say),
/// each of its type given the ones before it.
pub(crate) fn fresh_telescope<'t>(
    cx: &Ctx,
    telescope: impl IntoIterator<Item = &'t (Name, Term)>,
) -> Result<Vec<Value>> {
    let mut params = Vec::new();
    for (_, ty) in telescope {
        let ty = eval(&cx.g(), &params, ty)?;
        let meta = cx.fresh_meta_of(&ty);
        params.push(cx.eval(&meta)?);
    }
    Ok(params)
}

/// [`fresh_telescope`] for the parameters of data type `data`, each
/// unknown recording that it is that parameter of that type, so that a
/// message printing it as `_a` can say where it comes from.
pub(crate) fn fresh_params(cx: &Ctx, data: DataId) -> Result<Vec<Value>> {
    let g = cx.g();
    let owner = g.data(data).name().to_string();
    let owner = owner.rsplit('.').next().unwrap_or(&owner).to_string();
    let mut params = Vec::new();
    for (name, ty) in g.data(data).params() {
        let ty = eval(&g, &params, ty)?;
        let meta = cx.fresh_meta_of(&ty);
        note_param_origin(
            cx,
            &meta,
            name,
            format!("`{owner}`'s type parameter `{name}`, not worked out"),
        );
        params.push(cx.eval(&meta)?);
    }
    Ok(params)
}

/// Records that unknown `meta` stands for `param`, in words `origin`
/// completes ("`_param` is …"), for the note a message gives it. The first
/// recorded origin stays.
pub(crate) fn note_param_origin(cx: &Ctx, meta: &Term, param: &Name, origin: String) {
    let Term::Meta(m) = meta.spine().0 else {
        return;
    };
    if cx.metas().meta_origin(*m).is_some() {
        return;
    }
    cx.metas().set_meta_origin(
        *m,
        param.to_string().into(),
        origin.into(),
        meta.spine().1.len(),
    );
}

/// Elaborates constructor `c` of `d` applied to `args`. The data type's
/// parameters come from `expected` if given, or are left to unification;
/// implicit fields not given by name are left to unification too.
/// A partially applied constructor is a function, which needs `expected`.
fn ctor_app(
    cx: &mut Ctx,
    d: DataId,
    c: usize,
    args: &[CtorArg],
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let g = cx.g();
    let data = g.data(d);
    let ctor = &data.ctors()[c];
    let k = ctor.fields.len();
    let implicit: Vec<bool> = (0..k)
        .map(|i| ctor.implicit.get(i).copied().unwrap_or(false))
        .collect();
    // What each field is given, by position or by name (`named.rs`), and
    // the parameters named.
    let CtorGiven {
        params: named_params,
        fields: given,
    } = ctor_fill(cx, d, c, args)?;
    let missing: Vec<usize> = (0..k)
        .filter(|&i| !implicit[i] && given[i].is_none())
        .collect();

    // Partial application: `x … => C args x …`, checked against a function
    // type, with a parameter for each explicit field not given (§4.2 rule 3).
    let mut missing_types = Vec::new();
    let mut missing_level: Vec<Option<usize>> = vec![None; k];
    let mark = cx.mark();
    // The parameters, if `expected` doesn't fix them, are metavariables made
    // out here, before the parameters of the lambda are bound: a meta made
    // under them would take them into its spine, and would leak them when it
    // solves one of the outer metas of `expected` (`Eq.cong (Call o) p`).
    let fallback_params: Vec<Value> = if missing.is_empty() {
        Vec::new()
    } else {
        fresh_telescope(cx, data.params())?
    };
    let mut target = expected.cloned();
    for &i in &missing {
        match target.as_ref().map(|t| force(&g, t.clone())).transpose()? {
            Some(Value::Pi(_, Icit::Explicit, dom, cod, _)) => {
                let var = cx.fresh_var(&dom);
                let name: Name = ctor.fields[i].0.clone();
                missing_level[i] = Some(cx.level());
                cx.bind_hidden(name.clone(), (*dom).clone());
                missing_types.push(name);
                target = Some(cod.apply(&g, var)?);
            }
            _ => {
                cx.reset(mark);
                return Err(cx
                    .error(
                        "E-CANNOT-INFER",
                        format!("`{}` is missing {} argument(s)", ctor.name, missing.len()),
                        "add the missing arguments, or a type annotation",
                    )
                    .with_kind(Kind::CannotInfer));
            }
        }
    }

    let np = data.params().len();
    // A callback of an effect-polymorphic function whose row isn't known yet
    // (`xs.map (Cons { … })`, a `CompIn ?e (List Hit)` result): the
    // parameters are the value type's. The comparison below settles the row.
    let value_target = match &target {
        Some(t) => effects::unknown_bare_value(cx, t)?.or_else(|| Some(t.clone())),
        None => None,
    };
    // The whole of the expected type, when the parameters come from it.
    let mut expected_args: Option<Vec<Value>> = None;
    let params = match value_target.map(|t| force(&g, t)).transpose()? {
        Some(Value::Data(d2, args)) if d2 == d && args.len() >= np => {
            expected_args = Some(args.to_vec());
            args[..np].to_vec()
        }
        _ if !missing.is_empty() => fallback_params,
        _ => fresh_params(cx, d)?,
    };
    // A parameter given by name, `[a := Nat]`, is checked against its type
    // and must agree with what `expected` says, if anything. A disagreement
    // is reported as a function's is, between the whole types: `List Nat`
    // expected, `List Text` given.
    for (j, given) in named_params.iter().enumerate() {
        let Some(e) = given else { continue };
        let ty = eval(&g, &params[..j], &data.params()[j].1)?;
        let term = check(cx, e, &ty)?;
        let value = cx.eval(&term)?;
        if !cx.unify(&params[j], &value)? {
            let error = match &expected_args {
                Some(args) => {
                    let mut found = args.clone();
                    found[j] = value;
                    let expected = Value::Data(d, args.clone().into());
                    cx.mismatch(&expected, &Value::Data(d, found.into()))
                }
                None => cx.mismatch(&params[j], &value),
            };
            cx.reset(mark);
            return Err(error);
        }
    }
    // A missing field's type is known from `expected` (`List Hit` in
    // `xs.map (Cons { … })`): unify it first, so the parameters it fixes are
    // known when the given arguments are checked, whatever the field order.
    // Only for a type that doesn't depend on earlier fields.
    for (i, (_, field_ty)) in ctor.fields.iter().enumerate() {
        let Some(level) = missing_level[i] else {
            continue;
        };
        if (0..i).any(|j| field_ty.mentions(i - 1 - j)) {
            continue;
        }
        let mut early = params.clone();
        early.extend((0..i).map(|_| unused()));
        let ty = eval(&g, &early, field_ty)?;
        let found = cx.types[level].clone();
        // A mismatch is reported by the pass below.
        cx.unify(&found, &ty)?;
    }
    let mut env = params.clone();
    let mut terms = Vec::new();
    for (i, (_, field_ty)) in ctor.fields.iter().enumerate() {
        let ty = eval(&g, &env, field_ty)?;
        let term = if let Some(level) = missing_level[i] {
            let found = cx.types[level].clone();
            if !cx.unify(&found, &ty)? {
                // Both types may mention the parameters bound above `mark`,
                // so the message is made before they are unbound.
                let error = cx.mismatch(&ty, &found);
                cx.reset(mark);
                return Err(error);
            }
            Term::Var(cx.level() - 1 - level)
        } else {
            match given[i] {
                Some(e) => check(cx, e, &ty)?,
                None => implicit_arg(cx, Icit::Implicit, &ty),
            }
        };
        let needed = kernel::later_types_mention(&ctor.fields, i)
            || ctor.result.iter().any(|r| r.mentions(k - 1 - i));
        env.push(if needed { cx.eval(&term)? } else { unused() });
        terms.push(term);
    }
    let indices = (ctor.result.iter())
        .map(|r| eval(&g, &env, r))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let result_ty = Value::Data(d, params.into_iter().chain(indices).collect());
    if let Some(target) = &target
        && !cx.unify(&result_ty, target)?
    {
        let error = cx.mismatch(target, &result_ty);
        cx.reset(mark);
        return Err(error);
    }
    cx.reset(mark);
    let mut term = Term::ctor(d, c, terms);
    if missing_types.is_empty() {
        return Ok((term, result_ty));
    }
    for name in missing_types.into_iter().rev() {
        term = Term::Lam(name, Icit::Explicit, Rc::new(term), ProofMark::Unknown);
    }
    Ok((term, expected.expect("checked above").clone()))
}

/// Wraps an inferred constructor in a type annotation, so the kernel (which
/// can only check constructors of parameterised types) can infer it too.
fn annotate(cx: &Ctx, term: Term, ty: &Value) -> Result<Term> {
    Ok(match force(&cx.g(), ty.clone())? {
        Value::Data(d, _) if !cx.g().data(d).params().is_empty() => {
            Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(ty)?))
        }
        _ => term,
    })
}

/// `term`, inferred from `expr`, without the annotation [`annotate`] put on
/// a constructor: for a receiver or piped value passed as an explicit
/// argument, where the parameter's type is known, so it elaborates as the
/// same argument checked in prefix form does. An annotation written in the
/// source stays.
pub(crate) fn without_inferred_annotation(expr: &Expr, term: Term) -> Term {
    if matches!(expr, Expr::Ann(..)) {
        return term;
    }
    let span = match &term {
        Term::Loc(span, _) => Some(*span),
        _ => None,
    };
    match term.strip_loc() {
        Term::Ann(inner, _) if matches!(inner.strip_loc(), Term::Ctor(..)) => match span {
            Some(span) => Term::Loc(span, inner.clone()),
            None => (**inner).clone(),
        },
        _ => term,
    }
}

/// Whether a tuple note is for a pattern (which names fields) or a value
/// (whose record literal writes them).
#[derive(Clone, Copy)]
pub(crate) enum TupleNote {
    Pattern,
    Value,
}

/// The tail of a tuple message for `value`: what it is written with, if it
/// is a data type. `None` for anything else (an equation, a variable of
/// proposition type), where the caller's own wording applies.
pub(crate) fn tuple_target_note(cx: &Ctx, value: &Value, note: TupleNote) -> Option<String> {
    let g = cx.g();
    let shown = cx.show(value);
    match value {
        Value::Data(d, _) if g.data(*d).record() => {
            let fields = g.data(*d).ctors()[0]
                .fields
                .iter()
                .map(|(name, _)| match note {
                    TupleNote::Pattern => name.to_string(),
                    TupleNote::Value => format!("{name} = …"),
                })
                .collect::<Vec<_>>()
                .join(", ");
            Some(format!("`{shown}` is a record: write `{{ {fields} }}`"))
        }
        Value::Data(d, _) => {
            let names = g
                .data(*d)
                .ctors()
                .iter()
                .map(|c| format!("`{}`", c.name))
                .collect::<Vec<_>>()
                .join(" or ");
            Some(format!("`{shown}` is built with {names}"))
        }
        _ => None,
    }
}

/// `Pair A B` for `(A, B)`: each component must be a type in `Type`, as
/// `Pair`'s parameters are (a proposition can't be a component).
fn type_tuple(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    let pair = builtin_data(cx, Builtin::Pair)?;
    let mut parts = Vec::new();
    for part in [a, b] {
        let (term, sort) = check_type(cx, part)?;
        if sort != Sort::Type(0) {
            return Err(cx.mismatch(&Value::Sort(Sort::Type(0)), &Value::Sort(sort)));
        }
        parts.push(Rc::new(term));
    }
    Ok((Term::Data(pair, parts), Value::Sort(Sort::Type(0))))
}

/// `(a, b)` with no expected type: a type tuple if the first component's
/// type is a universe, otherwise a value tuple.
fn infer_tuple(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    let (ta, tya) = infer(cx, a)?;
    if let Value::Sort(_) = force(&cx.g(), tya.clone())? {
        return type_tuple(cx, a, b);
    }
    // A pair's parts are never proofs, so a tuple whose first part is one
    // proves `∧` (docs/proposals/proof-tuples.md §4.1).
    if crate::rewrite::is_proof_type(cx, &tya)? {
        let and = builtin_data(cx, Builtin::And)?;
        let (tb, tyb) = infer(cx, b)?;
        if !crate::rewrite::is_proof_type(cx, &tyb)? {
            return Err(
                Diagnostic::error("E-TYPE-MISMATCH", "type mismatch").with_label(
                    b.span(),
                    "the tuple's first part is a proof, so the tuple proves `∧` and this \
                     part must be a proof too",
                ),
            );
        }
        let ty = Value::Data(and, vec![tya, tyb].into());
        let term = annotate(cx, Term::ctor(and, 0, vec![ta, tb]), &ty)?;
        return Ok((term, ty));
    }
    let (tb, tyb) = infer(cx, b)?;
    // A value and a proof about it fit many `∃` statements: which one is
    // meant has to come from the expected type.
    if crate::rewrite::is_proof_type(cx, &tyb)? {
        return Err(cx
            .error(
                "E-CANNOT-INFER",
                "can't tell which statement this tuple proves",
                "a value and then a proof: a proof of an `∃`, but of which one?",
            )
            .with_kind(Kind::CannotInfer)
            .with_note(
                "a witness and a proof fit many `∃` statements: give the type, as in \
                 `(…: ∃ (x: T) => …)`, or use the tuple where the goal is known",
            ));
    }
    // A value's leading implicits are its arguments here, as anywhere a value
    // is inferred: `(Set.empty, [])` holds a `Set ?k`, not the function from
    // `k` (and its `Ord k`) that `Set.empty` is on its own (SW-6588).
    let (ta, tya) = with_span(cx, a.span(), |cx| insert(cx, ta, tya))?;
    let (tb, tyb) = with_span(cx, b.span(), |cx| insert(cx, tb, tyb))?;
    let (pair, mk) = builtin_ctor(cx, Builtin::MkPair)?;
    Ok((
        Term::ctor(pair, mk, vec![ta, tb]),
        Value::Data(pair, vec![tya, tyb].into()),
    ))
}

pub fn check_type(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Sort)> {
    check_type_defaulting(cx, expr, Sort::Type(0))
}

/// [`check_type`], where an expression whose type of types isn't known yet
/// (a method call on a lambda parameter whose type comes later) is taken
/// to be in `default`: `Prop` for an operand of `∧`, `∨` and `¬`.
pub(crate) fn check_type_defaulting(
    cx: &mut Ctx,
    expr: &Expr,
    default: Sort,
) -> Result<(Term, Sort)> {
    let span = expr.span();
    if let Expr::Unit(_) = expr {
        return Ok((
            Term::Data(builtin_data(cx, Builtin::UnitType)?, Vec::new()),
            Sort::Type(0),
        ));
    }
    // A tuple where a type is wanted is a type tuple, whatever its components
    // look like (a function's domain, for one).
    if let Expr::Tuple(a, b, _) = expr {
        let (term, _) = type_tuple(cx, a, b)?;
        return Ok((term, Sort::Type(0)));
    }
    // A numeral is never a type, whatever its own type turns out to be:
    // decided by its syntax, not by the literal waiting for its type and
    // then meeting `Type` (stage 7, D2126).
    let mut written = expr;
    while let Expr::Bracketed(inner, _) = written {
        written = inner;
    }
    if let Expr::Num(..) = written {
        let nat = Value::Data(nat(cx)?, Vec::new().into());
        return Err(not_a_type(cx, span, &nat));
    }
    if let Expr::Float(..) = written {
        return Err(not_a_type(cx, span, &crate::numbers::decimal_default(cx)?));
    }
    if let Some((name, value, body)) = expr.as_chain_let() {
        return crate::chain::check_type(cx, name, value, body);
    }
    // `p && q`, `p || q` and `not p` where a type is wanted are propositions.
    if let Some(logic) = crate::logic::classify(cx, expr) {
        let span = expr.span();
        let term = with_span(cx, span, |cx| crate::logic::as_prop(cx, logic))?;
        return Ok((Term::Loc(span, Rc::new(term)), Sort::Prop));
    }
    let marked = type_names(written, &mut cx.e.decl.type_names.borrow_mut());
    let inferred = infer(cx, expr);
    let kept = cx.e.decl.type_names.borrow().len() - marked;
    cx.e.decl.type_names.borrow_mut().truncate(kept);
    let (term, ty) = match inferred {
        Ok(found) => found,
        // A constructor with arguments missing is inferred as a function whose
        // parameter types are unknown yet, and that can fail on a dependent
        // field with an error about those unknowns; say what's wrong instead.
        Err(error) => match ctor_head(cx, written)? {
            Some((d, c, _)) => {
                let name = cx.g().data(d).ctors()[c].name.clone();
                let error = Diagnostic::error("E-NOT-A-TYPE", "expected a type").with_label(
                    span,
                    format!("`{name}` is a constructor, so it isn't a type"),
                );
                return Err(hidden_note(cx, written, error));
            }
            None => return Err(error),
        },
    };
    // Trailing implicit and `auto` parameters, as in a synonym's
    // `type Set (k: Type) [auto ord: Ord k] = …`: `Set Nat` finds `ord`
    // (docs/proposals/interfaces.md §7.5).
    let (term, ty) = match force(&cx.g(), ty.clone())? {
        Value::Pi(_, icit, _, _, _) if icit.is_implicit() => insert(cx, term, ty)?,
        _ => (term, ty),
    };
    match force(&cx.g(), ty)? {
        Value::Sort(s) => Ok((term, s)),
        ty @ Value::Neutral(Head::Meta(_), _) => {
            // An unknown type of types defaults to `Type`.
            if cx.unify(&ty, &Value::Sort(default))? {
                Ok((term, default))
            } else {
                Err(not_a_type(cx, span, &ty))
            }
        }
        other => match bool_as_prop(cx, expr, &term, &other)? {
            Some(prop) => Ok((prop, Sort::Prop)),
            None => Err(hidden_note(cx, written, not_a_type(cx, span, &other))),
        },
    }
}

/// `error` for the name a written type starts with, with a note if that name
/// hides another meaning (an imported constructor over an imported type of
/// the same name): the type may be the one meant.
fn hidden_note(cx: &Ctx, written: &Expr, error: Diagnostic) -> Diagnostic {
    let mut head = written;
    while let Expr::App(f, _) = head {
        head = f;
    }
    match head {
        Expr::Var(name) if cx.lookup(&name.text).is_none() => {
            cx.e.with_hidden_note(error, &name.text)
        }
        _ => error,
    }
}

/// Pushes onto `out` the short names `ty` writes as a type: its head, and
/// its bare arguments (`List Box`). Returns how many it pushed.
fn type_names(ty: &Expr, out: &mut Vec<String>) -> usize {
    let before = out.len();
    let mut head = ty;
    loop {
        match head {
            Expr::App(f, arg) => {
                if let Expr::Var(name) = &**arg {
                    out.push(name.text.clone());
                }
                head = f;
            }
            Expr::Bracketed(inner, _) => head = inner,
            Expr::Var(name) => {
                out.push(name.text.clone());
                break;
            }
            _ => break,
        }
    }
    out.len() - before
}

/// `term`, a `Bool` `b` written as `expr` where a proposition is expected,
/// as the proposition `b = True` (docs/proposals/bool-as-proposition.md
/// §4): the same term as writing the equation out, so which was written
/// doesn't show in a hash. `None` if `found` isn't `Bool`, or `expr` is a
/// side of an `=` ([`Decl::not_coerced`](crate::state::Decl)).
pub(crate) fn bool_as_prop(
    cx: &Ctx,
    expr: &Expr,
    term: &Term,
    found: &Value,
) -> Result<Option<Term>> {
    let is_bool = matches!(force(&cx.g(), found.clone())?,
        Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d));
    if !is_bool || is_equation_side(cx, expr) {
        return Ok(None);
    }
    // `False` or `True` written as a proposition is nearly always `Void` or
    // `Unit` meant (`L-BOOL-FALSE-PROP`).
    if let Expr::Var(n) = expr
        && matches!(&*n.text, "False" | "True")
    {
        cx.e.note_lint_bool_literal_prop(n.span);
    }
    Ok(Some(crate::logic::true_prop(cx, term.clone())?))
}

fn is_equation_side(cx: &Ctx, expr: &Expr) -> bool {
    let address = std::ptr::from_ref(expr) as usize;
    cx.e.decl.not_coerced.borrow().contains(&address)
}

/// `f`, with a `Bool` not read as a proposition at the expressions whose
/// addresses are `at` ([`Decl::not_coerced`](crate::state::Decl)).
pub(crate) fn without_coercion<T>(
    cx: &mut Ctx,
    at: Vec<usize>,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    if at.is_empty() {
        return f(cx);
    }
    let marked = at.len();
    cx.e.decl.not_coerced.borrow_mut().extend(at);
    let result = f(cx);
    let mut marks = cx.e.decl.not_coerced.borrow_mut();
    let kept = marks.len() - marked;
    marks.truncate(kept);
    result
}

/// The results of `expr`, an `if`, `let` or `match`, through the ones
/// nested in them: where an expected proposition is pushed in.
fn results(expr: &Expr, out: &mut Vec<usize>) {
    // A work list, in the order of a recursive walk: a block of `let`s nests
    // as deeply as it has lines, which a recursion would follow before any
    // stack check had run.
    let address = |e: &Expr| std::ptr::from_ref(e) as usize;
    let mut work: Vec<(&Expr, bool)> = vec![(expr, false)];
    while let Some((expr, is_result)) = work.pop() {
        if is_result {
            out.push(address(expr));
        }
        match expr {
            Expr::Bracketed(inner, _) => work.push((inner, false)),
            Expr::If {
                then, otherwise, ..
            } => work.extend([(&**otherwise, true), (&**then, true)]),
            Expr::Let { body, .. } => work.push((body, true)),
            Expr::Match { alts, .. } => work.extend(
                alts.iter()
                    .rev()
                    .filter_map(|a| Some((a.body.as_ref()?, true))),
            ),
            _ => {}
        }
    }
}

/// `expr`, an `if`, `let` or `match` checked against `Prop`
/// (`expected`): pushed in, as for any type, unless its results are
/// `Bool`s; then it is a test, and the proposition is the whole test being
/// `True`, as where a type is expected ([`check_type`]), not a test per
/// branch (docs/proposals/bool-operators-in-propositions.md §5, rule 2).
/// `None` for any other expression.
#[inline(never)]
fn whole_test(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    // Every check comes here: most expressions have no results to look for,
    // and [`results`]' work list would be an allocation each time.
    if !matches!(
        expr,
        Expr::Bracketed(..) | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
    ) {
        return Ok(None);
    }
    let mut at = Vec::new();
    results(expr, &mut at);
    if at.is_empty() || !matches!(force(&cx.g(), expected.clone())?, Value::Sort(Sort::Prop)) {
        return Ok(None);
    }
    let pushed = without_coercion(cx, at, |cx| {
        crate::undo::attempt(cx, |cx| check_inner(cx, expr, expected))
    })?;
    if let Some(term) = pushed {
        return Ok(Some(term));
    }
    let whole = crate::undo::attempt(cx, |cx| {
        let (term, found) = infer(cx, expr)?;
        match bool_as_prop(cx, expr, &term, &found)? {
            Some(prop) => Ok(prop),
            None => Err(Diagnostic::error("E-TYPE-MISMATCH", "not a test")),
        }
    })?;
    match whole {
        Some(prop) => Ok(Some(prop)),
        // Neither: the error is the one pushing in gives.
        None => check_inner(cx, expr, expected).map(Some),
    }
}

fn not_a_type(cx: &Ctx, span: Span, ty: &Value) -> Diagnostic {
    let error = Diagnostic::error("E-NOT-A-TYPE", "expected a type").with_label(
        span,
        format!("this has type `{}`, so it isn't a type", cx.show(ty)),
    );
    let is_bool = matches!(force(&cx.g(), ty.clone()),
        Ok(Value::Data(d, _)) if cx.g().env.registry().is_data(Builtin::Bool, d));
    if is_bool {
        // A `Bool` is refused only as a side of an `=` ([`bool_as_prop`]).
        error.with_note(
            "a `Bool` stands for the proposition that it is `True`, but not as a side of `=`, \
             where that would make an equation between propositions: write its `= True` out",
        )
    } else {
        error
    }
}

fn infer_j(cx: &mut Ctx, motive: &Expr, base: &Expr, proof: &Expr) -> Result<(Term, Value)> {
    let g = cx.g();
    let (proof, proof_ty) = infer(cx, proof)?;
    let (proof, proof_ty) = insert(cx, proof, proof_ty)?;
    let Value::Eq(ty, x, y) = force(&g, proof_ty.clone())? else {
        if matches!(
            force(&g, proof_ty.clone())?,
            Value::Neutral(Head::Meta(_), _)
        ) {
            // `(byComputing: 0.5 = 0.5)`: the type of a literal waits for
            // the rest of the declaration, so the equation's type isn't
            // known yet, though the argument is written as an equation.
            return Err(cx
                .error(
                    "E-TYPE-MISMATCH",
                    "`J` can't tell what equation its last argument proves",
                    "its type isn't known yet: a literal in it has no type so far",
                )
                .with_note(
                    "a number literal's type waits for the rest of the declaration (a decimal \
                     with nothing saying is a `Rat`), but `J` needs the equation's type now: \
                     ascribe a type to a literal, `(0.5: Float)`",
                ));
        }
        return Err(cx.error(
            "E-TYPE-MISMATCH",
            "`J` needs a proof of an equation",
            format!("its last argument has type `{}`", cx.show(&proof_ty)),
        ));
    };
    let Expr::Lam(names, body, _) = motive else {
        return Err(motive_error(cx));
    };
    let [y_name, p_name] = &names[..] else {
        return Err(motive_error(cx));
    };
    let mark = cx.mark();
    let level = cx.level();
    cx.bind(&y_name.text, (*ty).clone());
    cx.bind(
        &p_name.text,
        Value::Eq(ty.clone(), x.clone(), Rc::new(Value::var(level)).into()),
    );
    let result = check_type(cx, body);
    cx.reset(mark);
    let (body, _) = result?;
    let motive = Term::Lam(
        y_name.text.as_str().into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            p_name.text.as_str().into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    let motive_value = cx.eval(&motive)?;
    let base_ty = apply(
        &g,
        apply(&g, motive_value.clone(), (*x).clone())?,
        Value::Refl,
    )?;
    let base = check(cx, base, &base_ty)?;
    let proof_value = cx.eval(&proof)?;
    let result = apply(&g, apply(&g, motive_value, (*y).clone())?, proof_value)?;
    Ok((
        Term::J(
            Rc::new(motive),
            Rc::new(base),
            Rc::new(proof),
            ProofMark::Unknown,
        ),
        result,
    ))
}

fn motive_error(cx: &Ctx) -> Diagnostic {
    Diagnostic::cannot_infer("the first argument of `J` must be a function of two arguments")
        .with_label(cx.span, "write it as `y p => …`")
}

/// `Nat`, which numbers need.
pub(crate) fn nat(cx: &Ctx) -> Result<DataId> {
    cx.e.kernel.env.builtins().nat.ok_or_else(|| {
        Diagnostic::unknown_name("numbers need the prelude's `Nat`").with_label(cx.span, "here")
    })
}

/// Arguments as written, for [`apply_args`].
pub(crate) fn args_of(exprs: &[Expr]) -> Vec<Arg<'_>> {
    exprs.iter().map(arg_of).collect()
}

/// The two sides of the goal's `=` as they were written, if the type being
/// checked is the definition's declared type (or what remains of it after
/// its parameters) and its sides evaluate to `a` and `b`.
fn written_sides(cx: &Ctx, a: &Value, b: &Value) -> Option<(String, String)> {
    let (level, goal) = cx.goal.as_ref()?;
    if *level != cx.level() {
        return None;
    }
    let Term::Eq(_, ga, gb) = goal.strip_loc() else {
        return None;
    };
    let same = |t: &Term, v: &Value| -> Option<bool> {
        let value = cx.eval(t).ok()?;
        cx.unify(&value, v).ok()
    };
    if !same(ga, a)? || !same(gb, b)? {
        return None;
    }
    // In a `match` arm the goal's term still names the scrutinee the arm
    // refined (`beats m m` in the `Rock` arm), so its sides are shown
    // from their values, which the arm has substituted into.
    let level = cx.level();
    let refined = (0..level).any(|at| {
        cx.lets.get(at).is_some_and(|l| l.is_none())
            && cx
                .env
                .get(at)
                .is_some_and(|v| !matches!(v, Value::Neutral(..)))
            && (ga.mentions(level - 1 - at) || gb.mentions(level - 1 - at))
    });
    if refined {
        let shown = |t: &Term| Some(cx.show_as_written(&cx.eval(t).ok()?));
        return Some((shown(ga)?, shown(gb)?));
    }
    let show = |t: &Term| pretty::term_for_message_in(&cx.g(), cx.e, &cx.shown_names(false), t);
    Some((show(ga), show(gb)))
}

/// Whether `byComputing` proves `a = b` once the dictionaries whose types are known
/// by now are found: a side computed over one still to be found is stuck on
/// it (`List.all Finite.all p = True` in `Finite.check p byComputing x`), as in
/// [`compare`]. Only reached where `byComputing` would otherwise fail.
#[inline(never)]
pub(crate) fn refl_after_instances(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    if cx.e.tables.interfaces.is_empty() || !cx.e.solve_ready_instances()? {
        return Ok(false);
    }
    let a = crate::interfaces::refresh(cx, a)?;
    let b = crate::interfaces::refresh(cx, b)?;
    crate::undo::unify(cx, &a, &b)
}

/// SW-1538: inside a generalised `match`, `a = b` that the `match`'s
/// equation states, where `byComputing` fails because the goal came to mention the
/// scrutinee only after the `match` refined it (after a `rewrite`, say): the
/// equation proves it. Unnamed, the note says to name it.
fn match_equation_note(cx: &Ctx, a: &NoteSide, b: &NoteSide) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    // Compared as normal forms, so that building the note solves nothing.
    let read = |v: &Value| cx.quote_for_note(v);
    let (ta, tb) = (cx.normal_of(a)?, cx.normal_of(b)?);
    let same = crate::matching::same;
    cx.scrutinees
        .iter()
        .rev()
        .find_map(|(base, needle, _, var, equation)| {
            let needle = needle.shift(&g, level - base, 0).ok()?;
            let value = read(cx.env.get(*var)?)?;
            // The sides are the scrutinee and this branch's value of it.
            let forward = same(ta, &needle) && same(tb, &value);
            let backward = same(tb, &needle) && same(ta, &value);
            if !forward && !backward {
                return None;
            }
            let Some(eq) = equation else {
                let value = cx.refined_value(*var)?;
                return Some(format!(
                    "this branch of the `match` knows the scrutinee is `{value}`; name the \
                 `match`'s equation, `match h: … with`, and pass `h`, which says so"
                ));
            };
            let name = &cx.names[*eq];
            Some(match forward {
                true => format!("the `match`'s equation `{name}` proves it: pass `{name}`"),
                false => format!(
                    "the `match`'s equation `{name}` proves it the other way round: pass \
                 `Eq.flipped {name}`"
                ),
            })
        })
}

/// Inside a named `match`, a side of a failed `byComputing` that still
/// holds the scrutinee the `match` replaced (a copy that appeared once the
/// replacement let a definition compute): the `match`'s equation says what it
/// is in this branch, and `rewrite` along it removes the copy (SW-3755).
/// [`match_equation_note`] covers sides that are the scrutinee and its
/// value, and [`match_not_inside_note`] a scrutinee that isn't visible.
fn match_equation_in_side_note(cx: &Ctx, sides: &[NoteSide; 2]) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    // Calls written as calls too: the copy is `spare n`, which computing
    // unfolds.
    let normals: Vec<&Term> = (sides.iter())
        .flat_map(|s| [cx.normal_of(s), cx.shown_of(s)])
        .flatten()
        .collect();
    cx.scrutinees
        .iter()
        .rev()
        .find_map(|(base, needle, _, _, equation)| {
            let eq = (*equation)?;
            let needle = needle.shift(&g, level - base, 0).ok()?;
            if matches!(needle.strip_loc(), Term::Var(_))
                || !normals.iter().any(|t| crate::matching::occurs(&needle, t))
            {
                return None;
            }
            let (name, ty) = (&cx.names[eq], cx.show(&cx.types[eq]));
            let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &needle);
            Some(format!(
                "a side still holds the `match`'s scrutinee after computing (as `{shown}`), \
                 which the `match` didn't replace: its equation `{name}: {ty}` says what it is \
                 in this branch, and `rewrite {name} then …` uses it"
            ))
        })
}

/// Whether `note` is [`stuck_side_note`]'s.
pub(crate) fn is_stuck_side_note(note: &str) -> bool {
    [
        "the left side is stuck on `",
        "the right side is stuck on `",
    ]
    .iter()
    .any(|p| note.starts_with(p))
}

/// The note for sides of an `E-REFL` where a call is stuck on a variable
/// the other side isn't stuck on (`choose b p` against `p`): they differ at
/// the outermost layer, where the first-difference note doesn't look.
fn stuck_side_note(cx: &Ctx, a: &Value, b: &Value) -> Option<String> {
    let g = cx.g();
    // A call stuck on a proof whose index isn't the constructor's: its
    // variable (a record that eta took apart) isn't what it waits for.
    let proof_index = |v: &Value| {
        let (proof, found, built) = stitchwort_core::value::stuck_on_proof_index(&g, v)?;
        let show = |v: &Value| {
            let term = cx.quote_for_note(v)?;
            Some(pretty::term_for_message_in(
                &g,
                cx.e,
                &cx.shown_names(false),
                &term,
            ))
        };
        Some((show(&proof)?, show(&found)?, show(&built)?))
    };
    let note = |side: &str, (proof, found, built): (String, String, String)| {
        format!(
            "the {side} side is stuck on the proof `{proof}`: its `match` takes its branch \
             only where the proof's index is `{built}`, and here it is `{found}`"
        )
    };
    match (proof_index(a), proof_index(b)) {
        (Some(x), None) if stitchwort_core::value::stuck_on_variable(&g, b).is_none() => {
            return Some(note("left", x));
        }
        (None, Some(y)) if stitchwort_core::value::stuck_on_variable(&g, a).is_none() => {
            return Some(note("right", y));
        }
        _ => {}
    }
    let (sa, sb) = (
        stitchwort_core::value::stuck_on_variable(&g, a),
        stitchwort_core::value::stuck_on_variable(&g, b),
    );
    if sa == sb {
        return None;
    }
    let names = cx.shown_names(false);
    // What a side waits for, and whether that is a field read: for a type
    // with eta, a `match` on the variable changes nothing, as the call waits
    // for the field.
    let waits_on = |side: &Value, level: Option<usize>| -> Option<(String, bool, Option<usize>)> {
        if let Some(field) = stitchwort_core::value::stuck_on_field(&g, side) {
            let term = cx.quote_for_note(&field)?;
            return Some((
                pretty::term_for_message_in(&g, cx.e, &names, &term),
                true,
                None,
            ));
        }
        Some((names.get(level?)?.to_string(), false, level))
    };
    let hint = |(v, field, level): &(String, bool, Option<usize>)| {
        if let Some(note) = level.and_then(|l| already_split_note(cx, l, v)) {
            format!("it can't compute further until `{v}` is known; {note}")
        } else if *field {
            format!(
                "it can't compute further until the field `{v}` is known; its type has eta, so \
                 a `match` on the value it is read from changes nothing"
            )
        } else {
            format!(
                "it can't compute further until `{v}` is known; a `match` on `{v}` (or `cases {v}`) splits it"
            )
        }
    };
    match (waits_on(a, sa), waits_on(b, sb)) {
        (Some((x, false, _)), Some((y, false, _))) => Some(format!(
            "the left side is stuck on `{x}` and the right side on `{y}`: neither can compute \
             further until its variable is known; a `match` (or `cases`) on one splits it"
        )),
        (Some(x), Some(y)) => Some(format!(
            "the left side is stuck on `{}` and the right side on `{}`: neither can compute \
             further until that is known",
            x.0, y.0
        )),
        (Some(x), None) if sb.is_none() => {
            Some(format!("the left side is stuck on `{}`: {}", x.0, hint(&x)))
        }
        (None, Some(y)) if sa.is_none() => Some(format!(
            "the right side is stuck on `{}`: {}",
            y.0,
            hint(&y)
        )),
        _ => None,
    }
}

/// What to say instead of "a `match` on `v` splits it" when an enclosing
/// `match` has already split a call on the variable `v` (at `var_level`):
/// splitting `v` again isn't what unsticks the side. Its equation, if
/// the `match` is named, is what to use.
fn already_split_note(cx: &Ctx, var_level: usize, v: &str) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    cx.scrutinees
        .iter()
        .rev()
        .find_map(|(base, needle, _, _, equation)| {
            let needle = needle.shift(&g, level - base, 0).ok()?;
            let (head, args) = needle.strip_loc().spine();
            let Term::Var(i) = head.strip_loc() else {
                return None;
            };
            if args.is_empty() || level.checked_sub(1 + i) != Some(var_level) {
                return None;
            }
            let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &needle);
            Some(match equation {
                Some(eq) => {
                    let name = &cx.names[*eq];
                    format!(
                        "the enclosing `match` split `{shown}`, not `{v}`; its equation `{name}` \
                     says what `{shown}` is in this arm, and only that: use it where `{shown}` \
                     appears"
                    )
                }
                None => format!("the enclosing `match` already split `{shown}`, not `{v}`"),
            })
        })
}

/// SW-3678: a side is stuck on a variable inside a generalised `match` on an
/// expression. The `match` replaces the expression only where the goal shows
/// it, as written or computed; a copy that exists only inside a stuck
/// definition's own `match` (on a part its patterns bind) is out of reach.
fn match_not_inside_note(cx: &Ctx, sides: &[NoteSide; 2]) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    let (base, needle, ..) = cx
        .scrutinees
        .iter()
        .rev()
        .find(|(_, needle, ..)| !matches!(needle.strip_loc(), Term::Var(_)))?;
    let needle = needle.shift(&g, level - base, 0).ok()?;
    // A copy still visible in a computed side was meant to be replaced: the cause
    // is something else.
    if sides
        .iter()
        .filter_map(|s| cx.normal_of(s))
        .any(|t| crate::matching::occurs(&needle, t))
    {
        return None;
    }
    let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &needle);
    Some(format!(
        "the `match` on `{shown}` replaces it only where the goal shows it, as written or \
         computed, not inside a call that is stuck: a record pattern that destructures the \
         value, or a helper lemma taking the matched part as a variable, reaches the inner \
         `match`"
    ))
}

/// SW-1478: the comparison an enclosing `match` split on without naming its
/// equation, as printed (`a < b`), if there is one: the fact it gives
/// is out of scope for `arithmetic` unless the `match` names it.
pub(crate) fn unnamed_comparison_scrutinee(cx: &Ctx) -> Option<String> {
    let g = cx.g();
    let level = cx.level();
    cx.scrutinees
        .iter()
        .chain(&cx.unread_scrutinees)
        .rev()
        .find_map(|(base, needle, _, _, equation)| {
            if equation.is_some() {
                return None;
            }
            let needle = needle.shift(&g, level.checked_sub(*base)?, 0).ok()?;
            let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &needle);
            [" <= ", " < ", " >= ", " > "]
                .iter()
                .any(|op| shown.contains(op))
                .then_some(shown)
        })
}

/// Runs `f`, whose errors are only tested: its caller reads an error's code
/// and message, if anything, and throws the rest away. The errors made
/// meanwhile leave out their labels' read-backs and their notes, and the
/// searches those make ([`crate::state::Decl::only_tested`]).
pub(crate) fn only_tested<'e, T>(cx: &mut Ctx<'e>, f: impl FnOnce(&mut Ctx<'e>) -> T) -> T {
    let depth = &cx.e.decl.only_tested;
    depth.set(depth.get() + 1);
    let out = f(cx);
    let depth = &cx.e.decl.only_tested;
    depth.set(depth.get() - 1);
    out
}

impl crate::Elaborator {
    /// Whether the errors made now are only tested ([`only_tested`]): a
    /// note, and the search it makes, is left out.
    pub(crate) fn only_tested(&self) -> bool {
        self.decl.only_tested.get() > 0
    }
}

/// The `E-REFL` error for sides `a` and `b` that aren't equal (kept out of
/// `check`, whose stack frame is on every recursion).
#[inline(never)]
pub(crate) fn refl_error(cx: &Ctx, a: &Value, b: &Value) -> Diagnostic {
    let (shown_a, shown_b) = (cx.show(a), cx.show(b));
    let sides = [NoteSide::new(a), NoteSide::new(b)];
    // What the sides compute to: their normal forms, calls unfolded.
    let (normal_a, normal_b) = if cx.g().machine.glue.get() {
        (cx.show_unfolded(a), cx.show_unfolded(b))
    } else {
        (shown_a.clone(), shown_b.clone())
    };
    let computed = |sa: &str, sb: &str| match (sa != normal_a, sb != normal_b) {
        (true, true) => Some(format!(
            "computing both sides gives `{normal_a}` and `{normal_b}`"
        )),
        (true, false) => Some(format!("computing the left side gives `{normal_a}`")),
        (false, true) => Some(format!("computing the right side gives `{normal_b}`")),
        (false, false) => None,
    };
    let written = written_sides(cx, a, b);
    let (side_a, side_b) = written.unwrap_or_else(|| (shown_a.clone(), shown_b.clone()));
    let label = format!("`{side_a}` and `{side_b}` aren't equal");
    let computed = computed(&side_a, &side_b);
    // Both sides print the same, and differ only in what the compiler fills
    // in (`Int.modNat x 3 [ok := p]` with two different proofs `p`).
    let (label, hidden) = if shown_a == shown_b || side_a == side_b {
        let (ha, hb) = (cx.show_hidden(a), cx.show_hidden(b));
        if ha != hb && cx.differ_only_in_hidden_in(&sides[0], &sides[1]) {
            (format!("`{ha}` and `{hb}` aren't equal"), true)
        } else {
            (label, false)
        }
    } else {
        (label, false)
    };
    let alike = !hidden && (shown_a == shown_b || normal_a == normal_b || side_a == side_b);
    // Whether a printed pair may hide where the sides differ: the same text,
    // or parts shown as `…`.
    let unclear = |x: &str, y: &str| x == y || x.contains('…') || y.contains('…');
    let difference = !hidden
        && (unclear(&side_a, &side_b) || computed.is_some() && unclear(&normal_a, &normal_b));
    let mut error = cx.error("E-REFL", "`byComputing` can't prove this", label);
    if hidden {
        error = error.with_note(
            "the two sides differ only in arguments the compiler fills in, shown here in \
             `[brackets]` (an implicit or instance argument; proofs are never compared)",
        );
    } else if let Some(computed) = computed {
        error = error.with_note(computed);
    }
    if difference && let Some(note) = cx.first_difference_note(a, b) {
        error = error.with_note(note);
    }
    // Both sides still print the same, as written or computed.
    if alike {
        error = cx.with_alike_updates_note_in(error, &sides);
    }
    if let Some(note) = stuck_side_note(cx, a, b) {
        error = error.with_note(note);
        if let Some(note) = match_not_inside_note(cx, &sides) {
            error = error.with_note(note);
        }
    }
    let error = error.with_generic_note(
        "`byComputing` proves `a = b` only when both sides compute to the same value",
    );
    // A comparison on variables against `True`: it can't compute, but
    // `arithmetic` proves it from the order's laws (`m ≤ m`).
    let comparison = |text: &str| {
        text.chars().any(char::is_alphabetic)
            && [" <= ", " < ", " >= ", " > "]
                .iter()
                .any(|op| text.contains(op))
    };
    let is_truth = |text: &str| text == "True" || text == "False";
    let error = if (comparison(&side_a) && is_truth(&side_b))
        || (comparison(&side_b) && is_truth(&side_a))
    {
        error.with_note(
            "a comparison between variables doesn't compute; `arithmetic` proves it when it \
             follows from the order's laws",
        )
    } else {
        error
    };
    let error = match match_equation_note(cx, &sides[0], &sides[1]) {
        Some(note) => error.with_note(note),
        None => match match_equation_in_side_note(cx, &sides) {
            Some(note) => error.with_note(note),
            None => error,
        },
    };
    let error = cx.with_unused_equation_notes_in(error, &sides);
    // A side stuck on a lifted `match`: its branches' equations.
    let read: Vec<&Term> = sides.iter().filter_map(|s| cx.normal_of(s)).collect();
    let error = match crate::equation_notes::branch_note(cx.e, &read) {
        Some(note) => error.with_note(note),
        None => error,
    };
    cx.with_opaque_notes_in(error, &sides)
}

/// The expected and found sides of a type mismatch `d` made by
/// [`Ctx::mismatch`], as printed: from its label, or from its `expected:`
/// and `found:` rows when the sides were long.
pub(crate) fn mismatch_sides(d: &Diagnostic) -> Option<(&str, &str)> {
    let inline = d
        .labels
        .first()
        .and_then(|l| l.message.strip_prefix("expected `"))
        .and_then(|rest| rest.split_once("`, but this has type `"));
    inline.or_else(|| {
        d.notes
            .iter()
            .find_map(|n| n.strip_prefix(ROWS.0)?.split_once(ROWS.1))
    })
}

/// [`Ctx::first_difference_note`]'s words for `found`.
fn difference_note(found: pretty::Difference) -> String {
    let within = found
        .within
        .map(|call| format!(", in `{call}`"))
        .unwrap_or_default();
    format!(
        "they first differ at `{}` against `{}`{within}",
        found.left, found.right
    )
}

/// How [`Ctx::mismatch_rows`] begins each row.
const ROWS: (&str, &str) = ("expected: ", "\n   found: ");

/// How a message prints an unknown for parameter `param`, the `earlier`-th
/// of that name in it: `_n`, `_n₂`, `_n₃`.
pub(crate) fn unknown_label(param: &str, earlier: usize) -> String {
    if earlier == 0 {
        return format!("_{param}");
    }
    let digits: String = (earlier + 1)
        .to_string()
        .chars()
        .filter_map(|c| c.to_digit(10).and_then(|d| char::from_u32('₀' as u32 + d)))
        .collect();
    format!("_{param}{digits}")
}

/// `text` with each unknown's label `from` replaced by its `to`, all at
/// once, matching whole labels only.
pub(crate) fn relabel_unknowns(text: &str, relabels: &[(String, String)]) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || ('₀'..='₉').contains(&c);
    let mut out = String::new();
    let mut rest = text;
    let mut prev: Option<char> = None;
    while let Some(c) = rest.chars().next() {
        let hit = relabels.iter().find(|(from, _)| {
            rest.starts_with(from.as_str())
                && !prev.is_some_and(word)
                && !rest[from.len()..].chars().next().is_some_and(word)
        });
        if let Some((from, to)) = hit {
            out.push_str(to);
            prev = to.chars().last();
            rest = &rest[from.len()..];
        } else {
            out.push(c);
            prev = Some(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// `value` read back unfolded, for a small term the elaborator made itself
/// (an instance's field, a declared type, a literal) or a read-back that
/// has its own fallback (`.ok()?`, a cheap-limits side budget, a recovery):
/// the elaborator's one raw `value::quote`, with
/// [`quote_unfolded`], so that clippy finds any new direct call (SW-4336).
#[allow(clippy::disallowed_methods)]
pub(crate) fn quote_internal(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<Term, ResourceError> {
    quote(g, level, value)
}

/// `value` read back unfolded where the unfolded form is what the caller
/// needs and the value may be a user's hypothesis or goal, so it can run out
/// of resources (E-RESOURCE size): an occurrence or mention test, a
/// comparison with another unfolded term, a scan for unsolved unknowns.
/// Where the result need only be convertible, use [`quote_or_written`].
#[allow(clippy::disallowed_methods)]
pub(crate) fn quote_unfolded(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<Term, ResourceError> {
    quote(g, level, value)
}

/// The most evaluation steps a read-back of a normal form that has a cheaper
/// fallback may take ([`within_read_steps`]). Node caps alone don't bound
/// such a read: a call whose value is small can take any number of steps to
/// compute, as AoC 2026 day 5's graph search does under a lemma's type
/// (221.6 M steps, SW-6122) or a hypothesis (over 2,000 M, SW-6127).
pub(crate) const READ_STEPS: u64 = 2_000_000;

/// `read` with at most [`READ_STEPS`] steps of its own: `None` where it
/// takes more, for the caller to fall back to a read that computes nothing
/// (calls as written). A note of where an earlier operation ran out is
/// kept.
pub(crate) fn within_read_steps<T, E>(
    g: &Ev,
    read: impl FnOnce() -> std::result::Result<T, E>,
) -> std::result::Result<Option<T>, E> {
    let budget = &g.machine.budget;
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    let mut steps = READ_STEPS;
    let read = budget.limited(&mut steps, read)?;
    if read.is_none() {
        budget.set_ran_out_in(ran_out_in);
    }
    Ok(read)
}

/// `value` read back unfolded, or as written if that is too large or takes
/// more than [`READ_STEPS`] steps to compute (then with `true`): a
/// convertible term, since a call as written computes to the same value.
/// Anything else that fails, running out of the operation's own work
/// included, is passed on, and a value too large to write either way keeps
/// the first error and its note of what was too large.
pub(crate) fn quote_or_written(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<(Term, bool), ResourceError> {
    match within_read_steps(g, || quote_or_written_by_size(g, level, value))? {
        Some(read) => Ok(read),
        None => Ok((
            stitchwort_core::value::quote_as_written(g, level, value)?,
            true,
        )),
    }
}

/// [`quote_or_written`] with no step cap of its own.
fn quote_or_written_by_size(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<(Term, bool), ResourceError> {
    let budget = &g.machine.budget;
    // A read-back that runs over notes where (`ran_out_in`) it ran out; one
    // that finishes, as written or not, leaves the note as it was.
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    match quote_unfolded(g, level, value) {
        Err(e @ ResourceError::Size(_)) if budget.exhausted().is_none() => {
            let noted = budget.take_too_large();
            let noted_in = budget.take_ran_out_in();
            match stitchwort_core::value::quote_as_written(g, level, value) {
                Ok(t) => {
                    budget.set_too_large(noted);
                    budget.set_ran_out_in(ran_out_in);
                    Ok((t, true))
                }
                Err(ResourceError::Size(_)) if budget.exhausted().is_none() => {
                    budget.set_too_large(noted);
                    budget.set_ran_out_in(noted_in);
                    Err(e)
                }
                Err(e) => Err(e),
            }
        }
        read => read.map(|t| (t, false)),
    }
}

/// The most nodes [`quote_folded`] writes out before writing calls as
/// written instead: the read-back size limit's default, which also bounds a
/// read-back outside any operation (printing an open goal), where no limit
/// applies.
const FOLDED_NODES: u64 = 2_000_000;

/// `value::quote_folded`, or, where a call that steps at once computes a
/// value too large to write out (`grow 30 (Leaf x)` in a hypothesis that
/// is only along for the ride) or takes more than [`READ_STEPS`] steps to,
/// every call written as the call (`value::quote_as_written`): a
/// convertible term, so a `rewrite`, a `match` or an open goal that merely
/// carries such a hypothesis doesn't run out, or fill the memory (SW-4091).
/// The node cap alone doesn't bound the memory: what the read forces stays
/// kept in the value's calls, about 1 KB per node of `(count 2^128).length`
/// unfolded `Succ` by `Succ` (2.3 GB for one `rewrite`, SW-7013). Only a
/// value too large that way too is an error, the first one. The
/// elaborator's only: the kernel reads back as it always has.
pub(crate) fn quote_folded(
    g: &Ev,
    level: usize,
    value: &Value,
) -> std::result::Result<Term, ResourceError> {
    use stitchwort_core::value::{quote_as_written, quote_folded_at_most};
    let budget = &g.machine.budget;
    // What a later report names as being unfolded, kept as it was if the
    // fallback succeeds.
    let ran_out_in = budget.take_ran_out_in();
    budget.set_ran_out_in(ran_out_in);
    let read = within_read_steps(g, || quote_folded_at_most(g, level, value, FOLDED_NODES));
    let error = match read.map(Option::flatten) {
        Ok(Some(term)) => return Ok(term),
        Ok(None) => None,
        Err(e @ ResourceError::Size(_)) if budget.exhausted().is_none() => Some(e),
        Err(e) => return Err(e),
    };
    let noted = budget.take_too_large();
    let noted_in = budget.take_ran_out_in();
    match quote_as_written(g, level, value) {
        Ok(term) => {
            budget.set_ran_out_in(ran_out_in);
            Ok(term)
        }
        Err(e @ ResourceError::Size(_)) if budget.exhausted().is_none() => {
            budget.set_too_large(noted);
            budget.set_ran_out_in(noted_in);
            Err(error.unwrap_or(e))
        }
        Err(e) => Err(e),
    }
}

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
            (0..3).map(Value::var).collect(),
            vec![type0(), eq(Value::var(2), Value::var(2)), type0()],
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
            vec![Value::var(0)],
            vec![Value::Sort(Sort::Type(0))],
            vec!["b".into()],
            span(),
        );
        let meta = cx.fresh_meta();
        let Term::Meta(m) = *meta.spine().0 else {
            panic!("an unknown")
        };
        cx.metas().set_meta_instance(m, Value::var(0));
        assert_eq!(cx.show(&cx.eval(&meta).expect("evaluates")), "b");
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
            .position(|l| l.contains("Ok(unify(&self.u(), self.level(), a, b)?)"))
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
