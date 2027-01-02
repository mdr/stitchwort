//! [`MetaStore`]: the elaborator's metavariables, their solutions and the
//! tables kept beside them (docs/proposals/globals-split.md §2.1). A part of
//! the [`Attempt`](super::Attempt): `undo::Snapshot` marks and restores it,
//! and `Attempt::reset` empties it with the rest of a declaration's
//! inference state.
//!
//! The evaluator reads only solutions and the epoch, through
//! [`stitchwort_core::Metas`]; the printer reads the placeholder and label
//! tables through the elaborator's [`stitchwort_core::Shown`]. The kernel's
//! admission never sees the store.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::globals::{PlaceholderSyntax, PrintLabel};
use stitchwort_core::machine::{Transparency, TransparencyGuard};
use stitchwort_core::{BigUint, DefId, Name, Term, Value};
use stitchwort_syntax::Span;

use super::ScopedCell;

/// A metavariable created by the elaborator. Solutions are closed values
/// (functions of the variables in scope where the metavariable was created).
#[derive(Clone)]
pub struct Meta {
    pub solution: Option<Value>,
    /// Where it was created, for "can't work out" errors.
    pub span: Span,
    /// For the unknown proof of an `auto` argument, one entry per argument
    /// it's applied to (the variables in scope where it was made): whether
    /// neither its statement nor the type of a later variable depends on
    /// that one. Unification may solve it ignoring such an argument where
    /// that argument isn't a variable (SW-323: a proof inside a lambda,
    /// once the lambda is applied to a term).
    pub ignorable: Option<Rc<[bool]>>,
    /// Its type, where whoever made it knew it: the type of the unknown
    /// applied to the first `.1` arguments of its spine (the variables in
    /// scope where it was made), in that context. Unification reads it only
    /// to refuse pairing values whose types plainly differ (SW-919), so it
    /// may be missing.
    pub ty: Option<(Value, usize)>,
    /// For an unknown that pruning put in the place of an unknown proposition,
    /// how many arguments it is applied to. Its type isn't recorded in
    /// [`Meta::ty`], which unification reads: only the last check of a body
    /// goes by it ([`crate::prop_unknown`], SW-3673).
    pub pruned_proposition: Option<usize>,
    /// How many variables the context [`Meta::ty`] is a value in has, where
    /// whoever recorded the type said (`Ctx::fresh_meta_of`): the level to
    /// read it back at. It can be more than the arguments counted in `ty`,
    /// since inside a `match` the unknown isn't applied to a variable that the
    /// branch has replaced by a constructor.
    pub ty_depth: Option<usize>,
    /// The levels of the variables in scope where it was made, which are
    /// the first arguments of its spine there, where whoever made it said
    /// (`Ctx::fresh_meta_of`). [`Meta::ty`] is a value in that context, so
    /// a level in it names the same variable as in a spine only while the
    /// spine still begins with these: under a lambda since applied to
    /// something else, it doesn't.
    pub scope: Option<Rc<[usize]>>,
    /// For a message that prints it as `?N`: which argument of which call it
    /// stands for ("the argument `b` of `lem`").
    pub origin: Option<Rc<str>>,
    /// The name of the parameter it stands for, which a message prints it
    /// by (`_n`): set with [`Meta::origin`].
    pub param: Option<Rc<str>>,
    /// The function whose implicit parameter [`Meta::param`] it stands for.
    pub callee: Option<stitchwort_core::DefId>,
    /// How many leading arguments of its spine are the variables in scope
    /// where it was made: set with [`Meta::origin`]. A message leaves those
    /// out and shows any further argument.
    pub context: Option<usize>,
    /// For an instance argument, its type (`Add Int`), which a message
    /// prints it by instead of its parameter's name.
    pub instance: Option<InstanceType>,
    /// Its proof mark as last worked out from [`Meta::ty`], with the
    /// `meta_epoch` and the solution trail's length then
    /// (`unify::meta_mark`).
    pub mark: std::cell::Cell<Option<(u64, usize, stitchwort_core::ProofMark)>>,
    /// Solutions to choose from if nothing else solves it, rather than
    /// report it unsolved, oldest first: arguments of calls that their
    /// unfoldings never read (`unify::fill_arguments`; `unify::fallback`
    /// chooses).
    pub fallbacks: Vec<Fallback>,
    /// The value this unknown is part of the type of, when one was checked
    /// against it: a note for `E-INSTANCE-UNKNOWN-TYPE` says to annotate
    /// that value (`(Set.empty: Set _)`).
    pub subject: Option<MetaSubject>,
}

/// [`Meta::instance`]: a type, and the context it is a value in, since the
/// unknown may be printed in another.
#[derive(Clone)]
pub struct InstanceType {
    pub ty: Value,
    /// How many variables were in scope where the unknown was made.
    pub level: usize,
    /// The levels of those that are the first arguments of its spine there.
    pub scope: Rc<[usize]>,
}

/// [`Meta::subject`]: the value as elaborated, and the type it was checked
/// against (which holds the unknown), both in the context it was checked in.
#[derive(Clone)]
pub struct MetaSubject {
    pub term: Term,
    pub ty: Value,
    /// The names a message shows that context's variables by: it is written
    /// elsewhere, as a lambda's body is noted and its function's argument
    /// reported.
    pub names: Rc<[Name]>,
}

/// One [`MetaStore::field_log`] entry: the metavariable, how many there
/// were when it was written, and the value the field had.
pub enum FieldUndo {
    Type(usize, usize, Option<(Value, usize)>),
    Instance(usize, usize, Option<InstanceType>),
    /// The value being how many [`Meta::fallbacks`] there were.
    Fallback(usize, usize, usize),
}

impl FieldUndo {
    fn made(&self) -> usize {
        match self {
            FieldUndo::Type(_, made, _)
            | FieldUndo::Instance(_, made, _)
            | FieldUndo::Fallback(_, made, _) => *made,
        }
    }
}

/// A [`MetaStore::lifted_calls`] entry: how many variables the call is a
/// function of, the call, and whether it annotates a `let`'s lambda it
/// applies.
pub type LiftedCall = (usize, Rc<Term>, bool);

/// An unknown that is [watched](MetaStore::watch).
struct Watched {
    unknown: usize,
    looked_at: bool,
    solved: bool,
}

pub struct MetaStore {
    /// The metavariables of the declaration being elaborated. The kernel's
    /// admission never reads them; the elaborator's uses of the checker as
    /// a typing oracle do (globals-split.md §3.6).
    pub metas: RefCell<Vec<Meta>>,
    /// Every metavariable solution made, newest last, with what it replaced:
    /// how the elaborator undoes a failed attempt (`undo.rs`). Cleared
    /// with `metas`.
    pub meta_trail: RefCell<Vec<(usize, Option<Value>)>>,
    /// For each entry of `meta_trail`, a number no other entry ever has.
    /// Longer than the trail after an undo: only as many as the trail has
    /// now mean anything ([`MetaStore::solved_state`]).
    trail_stamps: RefCell<Vec<u64>>,
    stamps_given: Cell<u64>,
    /// The stamp of the last solution made
    /// ([`stitchwort_core::Metas::solved`]): `stamps_given`, but after
    /// [`MetaStore::leaving_no_solution`], which puts it back.
    solved_count: Cell<u64>,
    /// The `meta_epoch` in which the last solution was made
    /// ([`MetaStore::epoch_adds_nothing`]).
    solved_in: Cell<u64>,
    /// How many fallbacks have been given ([`MetaStore::add_meta_fallback`]):
    /// they aren't on the trail.
    pub(crate) fallbacks_given: Cell<u64>,
    /// Metavariables standing for a lifted `match` whose helper isn't made
    /// yet (docs/proposals/syntax-conveniences.md §4.10): unification never
    /// solves them, so each is equal only to itself. The elaborator solves
    /// them directly once the helpers are declared. Few, so a list; cleared
    /// with `metas`.
    pub frozen_metas: RefCell<Vec<usize>>,
    /// The metavariables that got a [`Meta::subject`], in order, each with
    /// how many metavariables there were then. The subject's type can only
    /// mention those, so when the store goes back to fewer
    /// ([`MetaStore::restore`]) the subjects noted with more are cleared:
    /// they may name a metavariable that no longer exists. So are those noted
    /// since, whatever they name. Cleared with `metas`.
    pub subject_log: RefCell<Vec<(usize, usize)>>,
    /// What [`Meta::ty`], [`Meta::instance`] and [`Meta::fallbacks`] held before a write to a
    /// metavariable that wasn't the newest, with how many metavariables
    /// there were then: such a value can only mention those, so
    /// [`MetaStore::restore`] to fewer puts back what was there. (A write
    /// to the newest is dropped with it.) Cleared with `metas`.
    pub field_log: RefCell<Vec<FieldUndo>>,
    /// For a frozen metavariable once solved with its helper's call: how many
    /// variables the call is a function of, and the call itself (a term in
    /// them). Zonking puts this term in, instead of reading the solution
    /// value back, which would write out what the arguments of the call
    /// unfold to. The queued checks keep the term each filled its
    /// placeholder with here too, for the same reason; with whether that
    /// term annotates a `let`'s lambda it applies, for zonking to drop where
    /// it folds the lambda back (`queue::placeholder_call`). Cleared with
    /// `metas`.
    pub lifted_calls: RefCell<HashMap<usize, LiftedCall>>,
    /// The solutions zonking read back that mention no variable and no
    /// metavariable, by metavariable: the term, how many variables the
    /// metavariable was applied to, and the [`MetaStore::meta_epoch`] then.
    /// One is read only at that epoch, as it may have used a solution taken
    /// back since, or seen other definitions' bodies. Made and read only
    /// while gluing, without which a read-back is another term. Cleared with
    /// `metas`, and when a solution is replaced.
    closed_solutions: RefCell<HashMap<usize, (Term, usize, u64)>>,
    /// Solutions with nothing of the context in them, such as `Nat` or the
    /// empty row, by how many variables they are a function of and don't use:
    /// each unknown that is one has the same, rather than as many
    /// lambdas of its own as there are variables in scope (SW-9274). At most
    /// [`SOLUTIONS_SHARED`] for a number of variables. Cleared with `metas`.
    shared_solutions: RefCell<HashMap<usize, Vec<(Term, Value)>>>,
    /// What the queue tells the unifier and the printer of its
    /// placeholders ([`QueueMirrors`]). Written only by the queue.
    pub mirrors: QueueMirrors,
    /// How the printer shows calls of local definitions while their owner
    /// is checked (docs/proposals/syntax-conveniences.md §2.5): `go a b`,
    /// not the lifted call with its captures. Cleared with `metas`. Only
    /// affects messages.
    pub print_labels: RefCell<Vec<PrintLabel>>,
    /// Counts the times metavariable solutions were taken back (undone or
    /// cleared), or the bodies that may be used changed (a definition
    /// opened or sealed, a lifted helper defined), from 1: 0 is the epoch of
    /// values made with no metavariables at all
    /// ([`stitchwort_core::Metas::epoch`]). A call's kept unfolding records
    /// the count it was computed at, and is computed again if the count has
    /// moved since: it may have used a solution that's gone, or a body it
    /// can't now, or missed one it can.
    pub meta_epoch: Rc<Epoch>,
    /// Whether unknowns print with subscripts that tell apart those with
    /// the same parameter name (`_n`, `_n₂`). Set only while a type
    /// mismatch is worded, where several are compared and its notes name
    /// them; elsewhere a lone unknown prints as the plain `_n`.
    pub label_subscripts: Cell<bool>,
    /// The unknowns that tries going on have made and [watch](Self::watch),
    /// each with whether anything has looked at it. Cleared with `metas`.
    watched: RefCell<Vec<Watched>>,
    /// Whether there are any, read at each look at an unknown.
    watching: Cell<bool>,
}

impl Default for MetaStore {
    fn default() -> Self {
        MetaStore {
            metas: Default::default(),
            meta_trail: Default::default(),
            trail_stamps: Default::default(),
            stamps_given: Cell::new(0),
            solved_count: Cell::new(0),
            solved_in: Cell::new(0),
            fallbacks_given: Cell::new(0),
            frozen_metas: Default::default(),
            subject_log: Default::default(),
            field_log: Default::default(),
            lifted_calls: Default::default(),
            closed_solutions: Default::default(),
            shared_solutions: Default::default(),
            mirrors: Default::default(),
            print_labels: Default::default(),
            meta_epoch: Default::default(),
            label_subscripts: Cell::new(false),
            watched: Default::default(),
            watching: Cell::new(false),
        }
    }
}

impl stitchwort_core::Metas for MetaStore {
    fn solution(&self, m: usize) -> Option<Value> {
        self.meta_solution(m)
    }

    fn epoch(&self) -> u64 {
        self.meta_epoch.get()
    }

    fn solved(&self) -> u64 {
        self.solved_count.get()
    }
}

/// [`MetaStore::meta_epoch`]: a number that no other epoch of the store ever
/// has, also once [`MetaStore::leaving_no_solution`] has gone back to an
/// earlier one.
pub struct Epoch {
    now: Cell<u64>,
    /// The highest number given.
    given: Cell<u64>,
    /// The last epoch that began with more than an undo to an earlier length
    /// of the trail ([`MetaStore::undone_to_trail`]).
    other: Cell<u64>,
}

impl Default for Epoch {
    fn default() -> Self {
        Epoch {
            now: Cell::new(1),
            given: Cell::new(1),
            other: Cell::new(1),
        }
    }
}

impl Epoch {
    pub fn get(&self) -> u64 {
        self.now.get()
    }

    fn next(&self) {
        self.given.set(self.given.get() + 1);
        self.now.set(self.given.get());
    }

    /// Begins an epoch in which other solutions may be gone than the newest,
    /// or other bodies be in use.
    fn next_other(&self) {
        self.next();
        self.other.set(self.now.get());
    }
}

/// One of [`Meta::fallbacks`].
#[derive(Clone, Debug)]
pub struct Fallback {
    /// Mentions no metavariable.
    pub(crate) solution: Value,
    /// Its type: [`Meta::ty`], in the same context, with the solutions there
    /// were when it was found. They are taken back after, so the unknown may
    /// turn out to be of another type. `None` if the type or its context's
    /// depth isn't recorded, or it mentions a metavariable even then, or is too
    /// large to tell.
    pub(crate) ty: Option<Value>,
}

impl Fallback {
    fn same(&self, other: &Fallback) -> bool {
        use stitchwort_core::value::same_value;
        same_value(&self.solution, &other.solution)
            && match (&self.ty, &other.ty) {
                (Some(a), Some(b)) => same_value(a, b),
                (None, None) => true,
                _ => false,
            }
    }
}

/// How many metavariables there were and how long the trail was: where a
/// [`MetaStore::restore`] goes back to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct MetasMark {
    pub(crate) metas: usize,
    pub(crate) trail: usize,
    /// How many were frozen: a list that only grows, so cut to its length
    /// (a freeze of an older metavariable inside the attempt goes too).
    frozen: u32,
    /// How many subjects were noted ([`MetaStore::subject_log`]). This and
    /// `frozen` are `u32` as a `Snapshot` is kept for each level of a deep
    /// recursion (`undo::tests::snapshot_size_is_bounded`).
    subjects: u32,
}

/// [`MetaStore::shared_solution`].
const SOLUTIONS_SHARED: usize = 32;

/// A list's length as a mark keeps it.
fn length(len: usize) -> u32 {
    u32::try_from(len).expect("fewer than 2^32 unknowns")
}

impl MetaStore {
    /// `m`'s solution. `None` too for one of a declaration that is done,
    /// whose unknowns are gone: an open goal's context is shown after, and
    /// may still hold one (the call of a proof lifted from the body).
    pub fn meta_solution(&self, m: usize) -> Option<Value> {
        if self.watching.get() {
            self.looked_at(m);
        }
        self.metas.borrow().get(m)?.solution.clone()
    }

    /// Notes, until [`MetaStore::unwatch`] is given what this returns,
    /// whether anything looks at one of `unknowns`, or it is solved. Forcing,
    /// reading back and comparing all ask for its solution, which is where a
    /// look is noted; [`MetaStore::unnoted`] is for the few that may not
    /// count. Undoing a try leaves the notes.
    pub(crate) fn watch(&self, unknowns: impl Iterator<Item = usize>) -> usize {
        let mut watched = self.watched.borrow_mut();
        let from = watched.len();
        watched.extend(unknowns.map(|unknown| Watched {
            unknown,
            looked_at: false,
            solved: false,
        }));
        self.watching.set(!watched.is_empty());
        from
    }

    /// Whether a look at one of `unknowns` is noted now ([`MetaStore::watch`]).
    pub(crate) fn watches_any(&self, unknowns: &[usize]) -> bool {
        self.watching.get()
            && (self.watched.borrow().iter()).any(|watched| unknowns.contains(&watched.unknown))
    }

    /// Whether any of those watched since `from` was looked at.
    pub(crate) fn unwatch(&self, from: usize) -> bool {
        self.unwatch_any(from, |w| w.looked_at)
    }

    /// Whether any of those watched since `from` was solved, though that may
    /// be undone since.
    pub(crate) fn unwatch_solved(&self, from: usize) -> bool {
        self.unwatch_any(from, |w| w.solved)
    }

    fn unwatch_any(&self, from: usize, found: impl Fn(&Watched) -> bool) -> bool {
        let mut watched = self.watched.borrow_mut();
        // Gone if the unknowns were cleared meanwhile.
        let any = (watched.get(from..)).is_none_or(|since| since.iter().any(found));
        watched.truncate(from);
        self.watching.set(!watched.is_empty());
        any
    }

    /// While it lives, no look is noted: for one whose answer can't change
    /// what comes of the check, such as whether a type is an unknown or a
    /// computation. Around that look alone, never a check.
    pub(crate) fn unnoted(&self) -> ScopedCell<'_, bool> {
        ScopedCell::set(&self.watching, false)
    }

    #[cold]
    fn looked_at(&self, m: usize) {
        for watched in self.watched.borrow_mut().iter_mut() {
            watched.looked_at |= watched.unknown == m;
        }
    }

    pub fn new_meta(&self, span: Span) -> usize {
        let mut metas = self.metas.borrow_mut();
        metas.push(Meta {
            solution: None,
            span,
            ignorable: None,
            ty: None,
            ty_depth: None,
            origin: None,
            scope: None,
            param: None,
            callee: None,
            context: None,
            instance: None,
            mark: std::cell::Cell::new(None),
            fallbacks: Vec::new(),
            pruned_proposition: None,
            subject: None,
        });
        metas.len() - 1
    }

    /// Records what unknown `m` stands for (see [`Meta::origin`]).
    pub fn set_meta_origin(&self, m: usize, param: Rc<str>, origin: Rc<str>, context: usize) {
        let mut metas = self.metas.borrow_mut();
        metas[m].context = Some(context);
        metas[m].origin = Some(origin);
        metas[m].param = Some(param);
    }

    /// Records `callee` as `m`'s [`Meta::callee`].
    pub fn set_meta_callee(&self, m: usize, callee: stitchwort_core::DefId) {
        self.metas.borrow_mut()[m].callee = Some(callee);
    }

    /// Records that unknown `m` is an instance of `ty`.
    pub fn set_meta_instance(&self, m: usize, ty: InstanceType) {
        let mut metas = self.metas.borrow_mut();
        let made = metas.len();
        let old = metas[m].instance.replace(ty);
        if m + 1 < made {
            self.field_log
                .borrow_mut()
                .push(FieldUndo::Instance(m, made, old));
        }
    }

    /// Adds `fallback` to `m`'s [`Meta::fallbacks`], unless it is the last of
    /// them already.
    pub(crate) fn add_meta_fallback(&self, m: usize, fallback: Fallback) {
        self.fallbacks_given.set(self.fallbacks_given.get() + 1);
        let mut metas = self.metas.borrow_mut();
        let made = metas.len();
        let fallbacks = &mut metas[m].fallbacks;
        if fallbacks.last().is_some_and(|last| last.same(&fallback)) {
            return;
        }
        let old = fallbacks.len();
        fallbacks.push(fallback);
        if m + 1 < made {
            self.field_log
                .borrow_mut()
                .push(FieldUndo::Fallback(m, made, old));
        }
    }

    /// See [`Meta::instance`]. `None` too for an unknown of an attempt that is
    /// over, whose terms a message may still print.
    pub fn meta_instance(&self, m: usize) -> Option<InstanceType> {
        self.metas.borrow().get(m)?.instance.clone()
    }

    /// What a message prints unknown `m` as: `_` and its parameter's name
    /// (`_n`), with a subscript when an earlier unsolved unknown has the
    /// same parameter name, so that two never print alike. `None` for one
    /// without a parameter name, or with one nobody wrote (a section's).
    pub fn meta_param_label(&self, m: usize) -> Option<String> {
        let metas = self.metas.borrow();
        let param = (metas.get(m)?.param.clone()).filter(|param| !param.starts_with('%'))?;
        let earlier = if self.label_subscripts.get() {
            metas[..m]
                .iter()
                .filter(|o| o.solution.is_none() && o.param.as_deref() == Some(&*param))
                .count()
        } else {
            0
        };
        Some(crate::check::unknown_label(&param, earlier))
    }

    /// See [`Meta::context`].
    pub fn meta_context(&self, m: usize) -> Option<usize> {
        self.metas.borrow().get(m)?.context
    }

    /// See [`Meta::origin`].
    pub fn meta_origin(&self, m: usize) -> Option<Rc<str>> {
        self.metas.borrow()[m].origin.clone()
    }

    /// Records that unknown `m` is part of the type of the value `term`,
    /// checked against `ty` in a context of `names()`. The first record stays: an inner check finishes
    /// before the checks around it, and names the value more precisely.
    pub fn note_subject(
        &self,
        m: usize,
        term: &Term,
        ty: &Value,
        names: impl FnOnce() -> Rc<[Name]>,
    ) {
        let noted = |meta: &Meta| meta.subject.is_some();
        if self.metas.borrow().get(m).is_none_or(noted) {
            return;
        }
        let subject = MetaSubject {
            term: term.clone(),
            ty: ty.clone(),
            names: names(),
        };
        let mut metas = self.metas.borrow_mut();
        let made = metas.len();
        metas[m].subject = Some(subject);
        self.subject_log.borrow_mut().push((m, made));
    }

    /// See [`Meta::subject`].
    pub fn meta_subject(&self, m: usize) -> Option<MetaSubject> {
        self.metas.borrow().get(m)?.subject.clone()
    }

    /// Records metavariable `m`'s type (see [`Meta::ty`]): `ty`, the type
    /// of `m` applied to its first `arity` arguments.
    pub fn set_meta_type(&self, m: usize, ty: Value, arity: usize) {
        let mut metas = self.metas.borrow_mut();
        let made = metas.len();
        let old = metas[m].ty.replace((ty, arity));
        metas[m].ty_depth = None;
        if m + 1 < made {
            self.field_log
                .borrow_mut()
                .push(FieldUndo::Type(m, made, old));
        }
        metas[m].mark.set(None);
    }

    /// Records how many variables the context of `m`'s type has (see
    /// [`Meta::ty_depth`]). [`MetaStore::set_meta_type`] forgets it.
    pub(crate) fn set_meta_type_depth(&self, m: usize, depth: usize) {
        self.metas.borrow_mut()[m].ty_depth = Some(depth);
    }

    /// Records the variables in scope where `m` was made (see
    /// [`Meta::scope`]).
    pub fn set_meta_scope(&self, m: usize, scope: Rc<[usize]>) {
        self.metas.borrow_mut()[m].scope = Some(scope);
    }

    /// See [`Meta::scope`].
    pub fn meta_scope(&self, m: usize) -> Option<Rc<[usize]>> {
        self.metas.borrow()[m].scope.clone()
    }

    /// See [`Meta::ty`].
    pub fn meta_type(&self, m: usize) -> Option<(Value, usize)> {
        if self.watching.get() {
            self.looked_at(m);
        }
        self.metas.borrow()[m].ty.clone()
    }

    /// See [`Meta::pruned_proposition`].
    pub(crate) fn pruned_proposition(&self, m: usize) -> Option<usize> {
        self.metas.borrow()[m].pruned_proposition
    }

    /// Records that `m`, just made, is a proposition once applied to `arity`
    /// arguments (see [`Meta::pruned_proposition`]).
    pub(crate) fn set_pruned_proposition(&self, m: usize, arity: usize) {
        self.metas.borrow_mut()[m].pruned_proposition = Some(arity);
    }

    /// Records which arguments metavariable `m` may ignore (see
    /// [`Meta::ignorable`]).
    pub fn set_meta_ignorable(&self, m: usize, ignorable: Rc<[bool]>) {
        self.metas.borrow_mut()[m].ignorable = Some(ignorable);
    }

    /// See [`Meta::ignorable`].
    pub fn meta_ignorable(&self, m: usize) -> Option<Rc<[bool]>> {
        self.metas.borrow()[m].ignorable.clone()
    }

    /// Whether metavariable `m` is frozen (see [`MetaStore::frozen_metas`]).
    pub fn meta_frozen(&self, m: usize) -> bool {
        self.frozen_metas.borrow().contains(&m)
    }

    /// Freezes metavariable `m` (see [`MetaStore::frozen_metas`]).
    pub fn freeze_meta(&self, m: usize) {
        self.frozen_metas.borrow_mut().push(m);
    }

    pub fn solve_meta(&self, m: usize, solution: Value) {
        for watched in self.watched.borrow_mut().iter_mut() {
            if watched.unknown == m {
                (watched.looked_at, watched.solved) = (true, true);
            }
        }
        let old = self.metas.borrow_mut()[m].solution.replace(solution);
        if old.is_some() {
            self.closed_solutions.borrow_mut().clear();
        }
        self.note_on_trail(m, old);
    }

    fn note_on_trail(&self, m: usize, old: Option<Value>) {
        let mut trail = self.meta_trail.borrow_mut();
        let mut stamps = self.trail_stamps.borrow_mut();
        self.stamps_given.set(self.stamps_given.get() + 1);
        stamps.truncate(trail.len());
        stamps.push(self.stamps_given.get());
        self.solved_count.set(self.stamps_given.get());
        trail.push((m, old));
        self.solved_in.set(self.meta_epoch.get());
    }

    /// Whether nothing has been solved since the [`MetaStore::meta_epoch`]
    /// began: then every call's kept unfolding that may be used now was
    /// computed with exactly the solutions there are now. Otherwise a value
    /// taken out of one may be stuck on an unknown solved since.
    pub(crate) fn epoch_adds_nothing(&self) -> bool {
        self.solved_in.get() != self.meta_epoch.get()
    }

    /// Records that the solutions made since some length of the trail have
    /// been taken back, and nothing else ([`MetaStore::metas_taken_back`]).
    pub(crate) fn undone_to_trail(&self) {
        self.meta_epoch.next();
    }

    /// What is solved now: two equal answers, whatever was solved and taken
    /// back between them, mean the same solutions, and the same bodies in
    /// use.
    pub(crate) fn solved_state(&self) -> (u64, u64) {
        (self.meta_epoch.other.get(), self.last_stamp())
    }

    /// The stamp of the newest solution on the trail, 0 with none.
    fn last_stamp(&self) -> u64 {
        let len = self.meta_trail.borrow().len();
        let last = len.checked_sub(1).map(|i| self.trail_stamps.borrow()[i]);
        last.unwrap_or(0)
    }

    /// Runs `f`, which makes a text for a trace. If it takes back all it
    /// solves and makes, as the instance searches of a text do, the epoch
    /// goes back to what it was, so that what was worked out before stays in
    /// use as without the trace. What `f` works out is of an epoch of its
    /// own: it may have used the solutions that are gone.
    pub(crate) fn leaving_no_solution<T>(&self, f: impl FnOnce() -> T) -> T {
        let epoch = &self.meta_epoch;
        let state = || (self.metas.borrow().len(), self.last_stamp());
        let before = state();
        let (now, other) = (epoch.now.get(), epoch.other.get());
        let (solved, solved_in) = (self.solved_count.get(), self.solved_in.get());
        let closed = self.closed_solutions.take();
        epoch.next_other();
        let result = f();
        if state() == before {
            epoch.now.set(now);
            epoch.other.set(other);
            self.solved_count.set(solved);
            self.solved_in.set(solved_in);
            self.closed_solutions.replace(closed);
        } else {
            epoch.next_other();
        }
        result
    }

    /// `m`'s solution as zonking read it back, if it was found to mention
    /// no variable when `m` was applied to `args` variables, and nothing has
    /// been taken back since.
    pub(crate) fn closed_solution(&self, m: usize, args: usize) -> Option<Term> {
        let kept = self.closed_solutions.borrow();
        let (term, taken, epoch) = kept.get(&m)?;
        (*taken == args && *epoch == self.meta_epoch.get()).then(|| term.clone())
    }

    /// Keeps `term` for [`MetaStore::closed_solution`].
    pub(crate) fn keep_closed_solution(&self, m: usize, args: usize, term: Term) {
        let kept = (term, args, self.meta_epoch.get());
        self.closed_solutions.borrow_mut().insert(m, kept);
    }

    /// The solution that is `solution`, which mentions no variable, unknown or
    /// definition, whatever its `variables` arguments: `make`, or what that
    /// gave for the same one before.
    pub(crate) fn shared_solution<E>(
        &self,
        variables: usize,
        solution: &Term,
        make: impl FnOnce() -> Result<Value, E>,
    ) -> Result<Value, E> {
        use stitchwort_core::value::same_term;
        if let Some(kept) = self.shared_solutions.borrow().get(&variables)
            && let Some((_, value)) = kept.iter().find(|(kept, _)| same_term(kept, solution))
        {
            return Ok(value.clone());
        }
        let value = make()?;
        let mut shared = self.shared_solutions.borrow_mut();
        let kept = shared.entry(variables).or_default();
        if kept.len() < SOLUTIONS_SHARED {
            kept.push((solution.clone(), value.clone()));
        }
        Ok(value)
    }

    /// Takes back the solutions of `ms` alone, keeping every other solution
    /// made since (on the trail, so an undo past this point puts back what
    /// was there before, in order).
    pub fn take_back(&self, ms: &[usize]) {
        for &m in ms {
            let old = self.metas.borrow_mut()[m].solution.take();
            self.note_on_trail(m, old);
        }
        self.metas_taken_back();
    }

    /// Exchanges the metavariables and every table beside them with
    /// `other`'s, for [`super::Attempt::without_unknowns`]. The counters stay:
    /// they never repeat, whichever tables are in use.
    pub(super) fn exchange(&self, other: &MetaStore) {
        let MetaStore {
            metas,
            meta_trail,
            trail_stamps,
            frozen_metas,
            subject_log,
            field_log,
            lifted_calls,
            closed_solutions,
            // The same whichever tables are in use.
            shared_solutions: _,
            mirrors,
            print_labels,
            stamps_given: _,
            solved_count: _,
            solved_in: _,
            fallbacks_given: _,
            meta_epoch: _,
            label_subscripts: _,
            watched,
            watching,
        } = self;
        watched.swap(&other.watched);
        watching.swap(&other.watching);
        metas.swap(&other.metas);
        meta_trail.swap(&other.meta_trail);
        trail_stamps.swap(&other.trail_stamps);
        frozen_metas.swap(&other.frozen_metas);
        subject_log.swap(&other.subject_log);
        field_log.swap(&other.field_log);
        lifted_calls.swap(&other.lifted_calls);
        closed_solutions.swap(&other.closed_solutions);
        mirrors.exchange(&other.mirrors);
        print_labels.swap(&other.print_labels);
        self.metas_taken_back();
    }

    /// Records that metavariable solutions have been taken back (see
    /// [`MetaStore::meta_epoch`]).
    pub fn metas_taken_back(&self) {
        self.meta_epoch.next_other();
    }

    /// Opens the opaque definitions `set` (sorted), and seals every other,
    /// until the guard returned is dropped. What was worked out from
    /// solutions before, or under the guard, may have seen other bodies, so
    /// both ends count as [`MetaStore::metas_taken_back`]. The elaborator
    /// changes what is open only through this and the two methods after it
    /// (`scan_tests` checks).
    #[must_use]
    pub(crate) fn open_only(&self, open: &Transparency, set: Rc<[DefId]>) -> Opened {
        self.metas_taken_back();
        Opened {
            guard: Some(open.set(set)),
            epoch: self.meta_epoch.clone(),
        }
    }

    /// Opens `id` too, until the guard in force is dropped.
    pub(crate) fn open_also(&self, open: &Transparency, id: DefId) {
        open.insert(id);
        self.metas_taken_back();
    }

    /// Takes the definitions numbered `defs` and up, which were forgotten,
    /// out of the open ones.
    pub(crate) fn forget_opened_from(&self, open: &Transparency, defs: usize) {
        open.forget_from(defs);
        self.metas_taken_back();
    }

    /// Where the store is now, for [`MetaStore::restore`].
    pub(crate) fn mark(&self) -> MetasMark {
        MetasMark {
            metas: self.metas.borrow().len(),
            trail: self.meta_trail.borrow().len(),
            frozen: length(self.frozen_metas.borrow().len()),
            subjects: length(self.subject_log.borrow().len()),
        }
    }

    /// Takes back the solutions made since `mark` and drops the
    /// metavariables made since, with the entries of the tables keyed by
    /// them. The queue's [`QueueMirrors`] are put back by the queue's own
    /// restore (`Attempt::restore`).
    pub(crate) fn restore(&self, mark: MetasMark) {
        let MetaStore {
            metas,
            meta_trail,
            frozen_metas,
            subject_log,
            field_log,
            lifted_calls,
            print_labels,
            // Not read once the epoch has moved.
            closed_solutions: _,
            // They mention no metavariable.
            shared_solutions: _,
            // Put back by the queue's own restore, item by item
            // (`Queue::restore`, which `Attempt::restore` calls next).
            mirrors: _,
            meta_epoch: _,
            // Told by the trail's length.
            trail_stamps: _,
            stamps_given: _,
            solved_count: _,
            solved_in: _,
            // Only grows.
            fallbacks_given: _,
            label_subscripts: _,
            // Of the tries going on, which take their own out.
            watched: _,
            watching: _,
        } = self;
        let mut metas = metas.borrow_mut();
        let mut trail = meta_trail.borrow_mut();
        // A call's kept unfolding may have used what's taken back here
        // (or a metavariable whose number is about to be reused).
        if trail.len() > mark.trail || metas.len() > mark.metas {
            self.metas_taken_back();
        }
        while trail.len() > mark.trail {
            let (m, old) = trail.pop().expect("longer than the mark's");
            if let Some(meta) = metas.get_mut(m) {
                meta.solution = old;
            }
        }
        // A subject noted since is of a value that the attempt elaborated, and
        // may name a metavariable made since, which is dropped below; one of
        // an older metavariable is cleared here.
        let mut log = subject_log.borrow_mut();
        while log.len() > mark.subjects as usize
            || log.last().is_some_and(|&(_, made)| made > mark.metas)
        {
            let (m, _) = log.pop().expect("one");
            if let Some(meta) = metas.get_mut(m) {
                meta.subject = None;
            }
        }
        // Likewise a type or instance written to an older metavariable.
        let mut fields = field_log.borrow_mut();
        while fields.last().is_some_and(|f| f.made() > mark.metas) {
            match fields.pop().expect("one") {
                FieldUndo::Type(m, _, old) => {
                    if let Some(meta) = metas.get_mut(m) {
                        meta.ty = old;
                        meta.ty_depth = None;
                        meta.mark.set(None);
                    }
                }
                FieldUndo::Instance(m, _, old) => {
                    if let Some(meta) = metas.get_mut(m) {
                        meta.instance = old;
                    }
                }
                FieldUndo::Fallback(m, _, old) => {
                    if let Some(meta) = metas.get_mut(m) {
                        meta.fallbacks.truncate(old);
                    }
                }
            }
        }
        metas.truncate(mark.metas);
        frozen_metas.borrow_mut().truncate(mark.frozen as usize);
        lifted_calls.borrow_mut().retain(|m, _| *m < mark.metas);
        print_labels
            .borrow_mut()
            .retain(|l| !matches!(l.head, Term::Meta(m) if m >= mark.metas));
    }

    /// Forgets every metavariable (and the record of their solutions).
    pub fn clear_metas(&self) {
        let MetaStore {
            metas,
            meta_trail,
            frozen_metas,
            subject_log,
            field_log,
            lifted_calls,
            closed_solutions,
            shared_solutions,
            mirrors,
            print_labels,
            // Bumped: no kept unfolding is trusted after.
            meta_epoch: _,
            trail_stamps: _,
            stamps_given: _,
            solved_count: _,
            solved_in: _,
            fallbacks_given: _,
            label_subscripts: _,
            watched,
            watching,
        } = self;
        self.metas_taken_back();
        watched.borrow_mut().clear();
        watching.set(false);
        metas.borrow_mut().clear();
        frozen_metas.borrow_mut().clear();
        subject_log.borrow_mut().clear();
        field_log.borrow_mut().clear();
        lifted_calls.borrow_mut().clear();
        closed_solutions.borrow_mut().clear();
        shared_solutions.borrow_mut().clear();
        mirrors.clear();
        meta_trail.borrow_mut().clear();
        print_labels.borrow_mut().clear();
    }
}

/// While it lives, the definitions [`MetaStore::open_only`] opened are open.
pub(crate) struct Opened {
    guard: Option<TransparencyGuard>,
    epoch: Rc<Epoch>,
}

impl Drop for Opened {
    fn drop(&mut self) {
        self.guard = None;
        self.epoch.next_other();
    }
}

/// What the queue (`queue.rs`) keeps in the store for the unifier and the
/// printer about its placeholders, one entry per placeholder whose check
/// hasn't filled it. All of it is a function of the queue's items and
/// states, written by `Queue::sync_item` alone and put back by
/// `Queue::restore`, which syncs each item whose state went back and
/// forgets those dropped (globals-split.md step 8f, G2; the tests in
/// `queue.rs` check that an attempt undone leaves each table as it was).
/// The fields are private so that a new table has to say how it is
/// written, forgotten and emptied: [`QueueMirrors::set`], `forget` and
/// `clear` destructure the struct.
#[derive(Default)]
pub struct QueueMirrors {
    /// The placeholders of the queued checks that their checks haven't
    /// filled yet: frozen to unification, as `frozen_metas` are, until
    /// filled (docs/proposals/postponement.md, D2016, stage 6).
    unfilled: RefCell<HashSet<usize>>,
    /// How the printer shows a placeholder of those while it is unfilled:
    /// as the source its check stands for (`r.items`, a record literal),
    /// not as an unknown (D2091), with the names of the variables it is
    /// applied to: it is shown so only while applied to those, which then
    /// aren't shown. Only affects messages.
    syntax: RefCell<HashMap<usize, PlaceholderSyntax>>,
    /// The unfilled placeholders of number literals waiting for their type
    /// (K4, step 4.3): the literal, and the type it waits on. A comparison
    /// meeting one against the same numeral at a known type takes that type
    /// (D2110; `unify`).
    literals: RefCell<HashMap<usize, (Rc<BigUint>, Value)>>,
}

impl QueueMirrors {
    /// Whether placeholder `m` is unfilled.
    pub fn is_unfilled(&self, m: usize) -> bool {
        self.unfilled.borrow().contains(&m)
    }

    /// Whether any placeholder is unfilled.
    pub fn any_unfilled(&self) -> bool {
        !self.unfilled.borrow().is_empty()
    }

    /// How `m` is shown while unfilled, if as source.
    pub fn syntax(&self, m: usize) -> Option<PlaceholderSyntax> {
        self.syntax.borrow().get(&m).cloned()
    }

    /// The literal `m` stands for and the type it waits on.
    pub fn literal(&self, m: usize) -> Option<(Rc<BigUint>, Value)> {
        self.literals.borrow().get(&m).cloned()
    }

    /// Whether `m` is the placeholder of a waiting number literal.
    pub fn is_literal(&self, m: usize) -> bool {
        self.literals.borrow().contains_key(&m)
    }

    /// Notes `m` as unfilled, with how it is shown and the literal it
    /// stands for (replacing what was noted of it).
    pub(crate) fn set(
        &self,
        m: usize,
        syntax: Option<PlaceholderSyntax>,
        literal: Option<(Rc<BigUint>, Value)>,
    ) {
        let QueueMirrors {
            unfilled,
            syntax: shown,
            literals,
        } = self;
        unfilled.borrow_mut().insert(m);
        match syntax {
            Some(syntax) => {
                shown.borrow_mut().insert(m, syntax);
            }
            None => {
                shown.borrow_mut().remove(&m);
            }
        }
        match literal {
            Some(literal) => {
                literals.borrow_mut().insert(m, literal);
            }
            None => {
                literals.borrow_mut().remove(&m);
            }
        }
    }

    /// Notes that `m`'s check is filling it: it is no longer frozen, and
    /// the rest of what is noted stays until the check's state is set
    /// (`Queue::set`), which syncs it.
    pub(crate) fn filling(&self, m: usize) {
        self.unfilled.borrow_mut().remove(&m);
    }

    /// Takes `m` out of every table.
    pub(crate) fn forget(&self, m: usize) {
        let QueueMirrors {
            unfilled,
            syntax,
            literals,
        } = self;
        unfilled.borrow_mut().remove(&m);
        syntax.borrow_mut().remove(&m);
        literals.borrow_mut().remove(&m);
    }

    fn clear(&self) {
        let QueueMirrors {
            unfilled,
            syntax,
            literals,
        } = self;
        unfilled.borrow_mut().clear();
        syntax.borrow_mut().clear();
        literals.borrow_mut().clear();
    }

    /// For [`MetaStore::exchange`].
    fn exchange(&self, other: &QueueMirrors) {
        let QueueMirrors {
            unfilled,
            syntax,
            literals,
        } = self;
        unfilled.swap(&other.unfilled);
        syntax.swap(&other.syntax);
        literals.swap(&other.literals);
    }

    /// Notes what `other` shows its placeholders as, for messages.
    pub(super) fn show_as(&self, other: &QueueMirrors) {
        self.syntax.borrow_mut().clone_from(&other.syntax.borrow());
    }

    /// The keys of the three tables, sorted, for tests.
    #[cfg(test)]
    pub(crate) fn keys(&self) -> [Vec<usize>; 3] {
        let sorted = |mut v: Vec<usize>| {
            v.sort();
            v
        };
        [
            sorted(self.unfilled.borrow().iter().copied().collect()),
            sorted(self.syntax.borrow().keys().copied().collect()),
            sorted(self.literals.borrow().keys().copied().collect()),
        ]
    }
}
