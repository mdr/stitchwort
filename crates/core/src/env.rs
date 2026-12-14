//! The kernel's environment: the declarations admitted so far.

use std::cell::{Cell, RefCell};

use crate::globals::{Data, Def, State};
use crate::native::{Builtins, BuiltinsMark};
use crate::registry::Registry;
use crate::term::{DataId, DefId};

/// What an effect-row eliminator is in a pure use ([`Env::row_glue`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowGlue {
    /// `bindIn row comp next`, `bindDv d row comp next`: `next comp`.
    Bind,
    /// `doneIn row x` and the like: its last argument.
    Last,
}

/// What the kernel and the evaluator read of the declarations admitted so
/// far (docs/proposals/globals-split.md §4): the definitions and data types,
/// the built-ins bound to them, and the prelude identities.
///
/// Every field is private to this crate. Outside it the environment is
/// read through the methods below; the only writers are the kernel's own
/// functions (`check.rs`, `native.rs`, `registry.rs`, ...), which reach the
/// fields through the `pub(crate)` `*_mut` methods. Nothing outside
/// `stitchwort-core` can write a declaration's type, body or state.
#[derive(Default)]
pub struct Env {
    defs: Vec<Def>,
    datas: Vec<Data>,
    builtins: Builtins,
    registry: Registry,
    /// How many of `defs` are [`Def::unproved`]; kept in step with them by
    /// [`Env::set_unproved`], [`Env::truncate`] and the test-bypass copy, so
    /// [`Env::unproved_count`] needn't scan. A count too low would let an
    /// unproved theorem go unseen; debug builds check it against a scan.
    unproved: usize,
    /// The read mark (docs/proposals/cache-end-state.md §4.7, row D): while
    /// a recording is on, the number it has (0 when none is), and each
    /// declaration [`Env::def`] or [`Env::data`] hands out that this
    /// recording hadn't seen yet, in order. Bookkeeping only: nothing the
    /// kernel decides reads these, so they change nothing it accepts.
    reading: Cell<u32>,
    recordings: Cell<u32>,
    read_defs: RefCell<Vec<DefId>>,
    read_datas: RefCell<Vec<DataId>>,
    /// Where the recording first took a slice of every declaration
    /// ([`Env::defs`], [`Env::datas`]): a scan, which no list of single
    /// declarations describes.
    scanned: Cell<Option<&'static std::panic::Location<'static>>>,
}

/// What a recording of reads gathered ([`Env::take_reads`]).
#[derive(Debug, Default)]
pub struct Reads {
    /// The definitions read one at a time, each once, in the order first read.
    pub defs: Vec<DefId>,
    /// The same for data types.
    pub datas: Vec<DataId>,
    /// Where the first slice of every declaration was taken, if one was.
    pub scanned: Option<&'static std::panic::Location<'static>>,
}

impl Env {
    /// Starts recording which declarations are read through [`Env::def`]
    /// and [`Env::data`]. One recording at a time: a nested start would
    /// lose the outer one's reads, so debug builds refuse it (a caller that
    /// sets one aside uses [`Env::pause_reads`]).
    pub fn start_reads(&self) {
        debug_assert_eq!(self.reading.get(), 0, "a read recording is already on");
        let mut n = self.recordings.get().wrapping_add(1);
        if n == 0 {
            // Numbers are reused: no declaration may keep an old one.
            for d in &self.defs {
                d.read.set(0);
            }
            for d in &self.datas {
                d.read.set(0);
            }
            n = 1;
        }
        self.recordings.set(n);
        self.reading.set(n);
        self.read_defs.borrow_mut().clear();
        self.read_datas.borrow_mut().clear();
        self.scanned.set(None);
    }

    /// Ends the recording, if one is on: what it gathered since
    /// [`Env::start_reads`].
    pub fn take_reads(&self) -> Reads {
        self.reading.set(0);
        Reads {
            defs: std::mem::take(&mut *self.read_defs.borrow_mut()),
            datas: std::mem::take(&mut *self.read_datas.borrow_mut()),
            scanned: self.scanned.take(),
        }
    }

    /// Sets the recording aside: whatever it has gathered stays, and reads
    /// until [`Env::resume_reads`] aren't recorded.
    pub fn pause_reads(&self) -> u32 {
        self.reading.replace(0)
    }

    /// Takes up a recording [`Env::pause_reads`] set aside.
    pub fn resume_reads(&self, n: u32) {
        self.reading.set(n);
    }

    /// Whether a recording is on.
    pub fn recording_reads(&self) -> bool {
        self.reading.get() != 0
    }

    /// Every definition's id from `start` on, for a loop that reads each
    /// with [`Env::def`]: a scan, as [`Env::defs`] is, since a list of the
    /// ones it read can't say that one added later would have been read
    /// too. For sizes and marks there is [`Env::def_count`].
    #[track_caller]
    pub fn def_ids_from(&self, start: usize) -> impl DoubleEndedIterator<Item = DefId> {
        self.note_scan();
        (start..self.defs.len()).map(DefId)
    }

    /// Every definition's id: [`Env::def_ids_from`] 0.
    #[track_caller]
    pub fn def_ids(&self) -> impl DoubleEndedIterator<Item = DefId> {
        self.def_ids_from(0)
    }

    /// Every data type's id: a scan, as [`Env::def_ids_from`] is.
    #[track_caller]
    pub fn data_ids(&self) -> impl DoubleEndedIterator<Item = DataId> {
        self.note_scan();
        (0..self.datas.len()).map(DataId)
    }

    /// How many definitions there are: not a read of any of them, so not
    /// for a loop over them (that is [`Env::def_ids`]).
    pub fn def_count(&self) -> usize {
        self.defs.len()
    }

    /// How many data types there are.
    pub fn data_count(&self) -> usize {
        self.datas.len()
    }

    /// Every definition, by [`DefId`]. A lifted `match`'s helper that only
    /// sealed proofs reach is left out of its namespace's interface digest
    /// (docs/proposals/interface-digest-cache.md C.1), as is where a plain
    /// theorem sits in this order: a scan here must not let either change a
    /// result another namespace's check-cache entry keeps. While a recording
    /// of reads is on, taking the slice is recorded as a scan, with where.
    #[track_caller]
    pub fn defs(&self) -> &[Def] {
        self.note_scan();
        &self.defs
    }

    /// Every data type, by [`DataId`]; a scan as [`Env::defs`] is.
    #[track_caller]
    pub fn datas(&self) -> &[Data] {
        self.note_scan();
        &self.datas
    }

    /// The definition with the full logical name `path`, preferring one the
    /// kernel admitted. A body that fails and is elaborated again can leave
    /// the first attempt's declaration of a name in the environment, failed
    /// and bodiless, in front of the one the retry got admitted (SW-6322);
    /// without a final one, this is the first.
    #[track_caller]
    pub fn def_named(&self, path: &str) -> Option<&Def> {
        let mut first = None;
        for def in self.defs().iter().filter(|d| &**d.path() == path) {
            if def.state == State::Final {
                return Some(def);
            }
            first.get_or_insert(def);
        }
        first
    }

    #[track_caller]
    #[inline]
    fn note_scan(&self) {
        if self.reading.get() != 0 && self.scanned.get().is_none() {
            self.scanned.set(Some(std::panic::Location::caller()));
        }
    }

    /// Whether `id` is the glue of an `if` or a comparison, which the runtimes
    /// compile away, so it is no call of its own: what it calls is part of the
    /// call that reached it, as for a lifted helper. That is `Bool.ifThenElse`
    /// and `Decidable.elim` (a branch on the test), `Decidable.holds` (a
    /// decision is stored as its test), `Bool.not` (the opposite test), and a
    /// decision procedure that builds its decision directly, without a case
    /// (`Nat.decLessThan m n := { holds = Nat.leq (Succ m) n, … }`), which the
    /// runtimes inline. So `if n < 3 then a else b` costs the `Nat.leq` and
    /// the branch taken, and `n == 0` costs the `Nat.equal`. One with a case
    /// tree (`Bool.decEq`) stays a call. Shared by the counter and the derived
    /// time functions (`reference::count_calls` and `crates/elab/src/time.rs`), which must agree.
    pub fn is_if_glue(&self, id: DefId) -> bool {
        let registry = self.registry();
        let named = [
            crate::registry::Builtin::IfThenElse,
            crate::registry::Builtin::ElimDec,
            crate::registry::Builtin::Holds,
            crate::registry::Builtin::BoolNot,
        ];
        if named.iter().any(|&b| registry.def(b) == Some(id)) {
            return true;
        }
        let def = self.def(id);
        let Some(decidable) = registry.data(crate::registry::Builtin::Decidable) else {
            return false;
        };
        let Some(body) = def.body() else {
            return false;
        };
        let mut ty = def.ty().strip_loc();
        for _ in 0..def.arity() {
            match ty {
                crate::term::Term::Pi(_, _, _, cod, _) => ty = cod.strip_loc(),
                _ => return false,
            }
        }
        def.arity() > 0
            && matches!(ty, crate::term::Term::Data(d, _) if *d == decidable)
            && !matches!(
                body.peel_lams(def.arity()).strip_loc(),
                crate::term::Term::Case(..) | crate::term::Term::NumCase(..)
            )
    }

    /// What `id` does in a pure use, if it is one of the effect-row
    /// eliminators the runtimes specialise away at the empty row
    /// (`crates/rt/src/specialise.rs`): `bindIn Empty c k` is `k c`, and
    /// `doneIn Empty v`, `liftIn Empty c` and the like are their last
    /// argument. So in a pure use of an effect-polymorphic definition
    /// (`List.map` with a pure `f`) none is a call. `lowerIn` isn't one:
    /// at the empty row it is `runPure`, which runs a computation. Shared by
    /// the counter and the derived time functions, which must agree; the
    /// derivation also checks the row is the empty one.
    pub fn row_glue(&self, id: DefId) -> Option<RowGlue> {
        use crate::registry::Builtin;
        let registry = self.registry();
        let is = |b: Builtin| registry.def(b) == Some(id);
        if is(Builtin::BindIn) || is(Builtin::BindDv) {
            return Some(RowGlue::Bind);
        }
        let last = [
            Builtin::DoneIn,
            Builtin::LiftIn,
            Builtin::WidenIn,
            Builtin::DoneD,
            Builtin::LiftD,
        ];
        last.into_iter().any(is).then_some(RowGlue::Last)
    }

    /// Whether `id` is part of the machinery that sequences a computation
    /// or moves it between rows: `Effect.bind` (what `bindIn` is at a row
    /// with abilities), `bindAlways`, `bindAlwaysIn`, `bindAlwaysD` and
    /// `bindAlwaysDv` (`bind`, `bindIn`, `bindD` and `bindDv` handing on a
    /// proof, which is erased), `translate` (what
    /// `widenIn` is there) and the
    /// signature maps they take. The derived time functions time code at a
    /// row whose abilities can only fail (`Fail`, `Abort`; D3880), where
    /// each is a bounded amount of work per call of the program's own, so
    /// they and the counter both charge none of it, as for the row
    /// eliminators ([`Self::row_glue`]); a count there is right up to a
    /// constant factor. What `next` does in `bind comp next` is still
    /// counted.
    pub fn is_effect_plumbing(&self, id: DefId) -> bool {
        use crate::registry::Builtin;
        let registry = self.registry();
        [
            Builtin::Bind,
            Builtin::BindAlways,
            Builtin::BindAlwaysIn,
            Builtin::BindAlwaysD,
            Builtin::BindAlwaysDv,
            Builtin::Translate,
            Builtin::SigInject,
            Builtin::SigReply,
            Builtin::SigId,
            Builtin::SigCompose,
            Builtin::SigLeft,
            Builtin::SigRight,
            Builtin::SigCase,
            Builtin::SigFromNo,
        ]
        .into_iter()
        .any(|b| registry.def(b) == Some(id))
    }

    /// Definition `id`, marked as read if a recording is on
    /// ([`Env::start_reads`]).
    #[inline]
    pub fn def(&self, id: DefId) -> &Def {
        let def = &self.defs[id.0];
        let n = self.reading.get();
        if n != 0 && def.read.get() != n {
            def.read.set(n);
            self.read_defs.borrow_mut().push(id);
        }
        def
    }

    /// Definition `id` if there is one, marked as read as [`Env::def`] does.
    #[inline]
    pub fn get_def(&self, id: DefId) -> Option<&Def> {
        (id.0 < self.defs.len()).then(|| self.def(id))
    }

    /// Data type `id` if there is one, marked as read as [`Env::data`] does.
    #[inline]
    pub fn get_data(&self, id: DataId) -> Option<&Data> {
        (id.0 < self.datas.len()).then(|| self.data(id))
    }

    /// Data type `id`, marked as read as [`Env::def`] does.
    #[inline]
    pub fn data(&self, id: DataId) -> &Data {
        let data = &self.datas[id.0];
        let n = self.reading.get();
        if n != 0 && data.read.get() != n {
            data.read.set(n);
            self.read_datas.borrow_mut().push(id);
        }
        data
    }

    /// `Nat` and the definitions with native implementations. Not a read
    /// mark: only the library's own declarations bind builtins, so what a
    /// component sees here is fixed by the library it loads (the key's
    /// build and library), never by another component.
    pub fn builtins(&self) -> &Builtins {
        &self.builtins
    }

    /// The prelude declarations the compiler refers to, by identity. Not a
    /// read mark, for the reason [`Env::builtins`] gives.
    pub fn registry(&self) -> &Registry {
        &self.registry
    }

    /// Switches the number natives off (for tests and tools that compare
    /// them with their definitions): a setting, not a declaration.
    pub fn set_disable_natives(&mut self, off: bool) {
        self.builtins.disable_natives = off;
    }

    /// Elaborates text literals as constructors, not compactly (a setting).
    pub fn set_disable_compact_text(&mut self, off: bool) {
        self.builtins.disable_compact_text = off;
    }

    /// Switches the float natives off while the number natives stay on (a
    /// setting).
    pub fn set_disable_float_natives(&mut self, off: bool) {
        self.builtins.disable_float_natives = off;
    }

    /// Lets the float natives fire outside a running program, for the float
    /// gate only (a setting; see [`Builtins::float_natives_outside_runs`]).
    pub fn set_float_natives_outside_runs(&mut self, on: bool) {
        self.builtins.float_natives_outside_runs = on;
    }

    /// Forgets the built-in `b`'s binding, as if the prelude didn't declare
    /// it: for a test of what depends on the registry.
    #[cfg(feature = "test-bypass")]
    pub fn forget_builtin_for_tests(&mut self, b: crate::registry::Builtin) {
        self.registry.forget_for_test(b);
    }

    /// Pushes a copy of definition `from` named `name` with `body`, without
    /// admission, for tests that build deliberately broken states.
    #[cfg(feature = "test-bypass")]
    pub fn push_copy_unchecked_for_tests(
        &mut self,
        from: DefId,
        name: crate::term::Name,
        body: Option<std::rc::Rc<crate::term::Term>>,
    ) {
        let mut def = self.defs[from.0].clone();
        def.name = name;
        def.export = false;
        def.validators = Vec::new();
        def.body = body;
        // The clone is a new declaration: it hasn't been read by anything.
        def.read.set(0);
        self.unproved += usize::from(def.unproved);
        self.defs.push(def);
    }

    /// Mutable access to definition `id`, for tests that build deliberately
    /// broken states through [`Def`]'s `*_unchecked_for_tests` setters.
    #[cfg(feature = "test-bypass")]
    pub fn def_mut_for_tests(&mut self, id: DefId) -> &mut Def {
        &mut self.defs[id.0]
    }

    /// As [`Env::def_mut_for_tests`], for a data type.
    #[cfg(feature = "test-bypass")]
    pub fn data_mut_for_tests(&mut self, id: DataId) -> &mut Data {
        &mut self.datas[id.0]
    }

    /// Binds the compact-text representation without checking the
    /// declarations it names, for unit tests of unification.
    #[cfg(feature = "test-bypass")]
    pub fn set_text_unchecked_for_tests(&mut self, text: crate::chars::CompactText) {
        self.builtins.text = Some(text);
    }

    pub(crate) fn defs_mut(&mut self) -> &mut Vec<Def> {
        &mut self.defs
    }

    /// Marks `id` unproved (or not), keeping the count in step.
    pub(crate) fn set_unproved(&mut self, id: DefId, unproved: bool) {
        let def = &mut self.defs[id.0];
        if def.unproved != unproved {
            def.unproved = unproved;
            if unproved {
                self.unproved += 1;
            } else {
                self.unproved -= 1;
            }
        }
    }

    /// How many definitions are [`Def::unproved`]. Not a read mark: it is
    /// asked by tests, never inside a component.
    pub fn unproved_count(&self) -> usize {
        debug_assert_eq!(
            self.unproved,
            self.defs.iter().filter(|d| d.unproved).count(),
            "the unproved count drifted from the definitions"
        );
        self.unproved
    }

    pub(crate) fn datas_mut(&mut self) -> &mut Vec<Data> {
        &mut self.datas
    }

    pub(crate) fn builtins_mut(&mut self) -> &mut Builtins {
        &mut self.builtins
    }

    pub(crate) fn registry_mut(&mut self) -> &mut Registry {
        &mut self.registry
    }

    /// Removes the definitions from `defs` on and the data types from
    /// `datas` on, with the registry entries bound to them.
    pub(crate) fn truncate(&mut self, defs: usize, datas: usize) {
        if defs < self.defs.len() {
            self.unproved -= self.defs[defs..].iter().filter(|d| d.unproved).count();
        }
        self.defs.truncate(defs);
        self.datas.truncate(datas);
        self.registry.forget_from(defs, datas);
    }

    /// What [`crate::Kernel::forget_since`] does to the environment: lengths and
    /// bindings only.
    pub(crate) fn rewind(&mut self, defs: usize, datas: usize, builtins: &BuiltinsMark) {
        self.truncate(defs, datas);
        self.builtins.rewind(builtins, defs);
    }
}

#[cfg(test)]
mod tests {
    /// The accessors that read declarations, and how each is marked. A new
    /// public function on [`super::Env`] that hands out a declaration
    /// without a read mark would let the cache's read recorder miss a
    /// read (docs/proposals/cache-end-state.md §4.3), so this list fails
    /// until its author says where the mark is.
    const ACCESSORS: &[&str] = &[
        // Marked: one declaration, or a scan.
        "def",
        "get_def",
        "data",
        "get_data",
        "defs",
        "datas",
        "def_ids",
        "def_ids_from",
        "data_ids",
        // Not reads of any declaration (counts, settings, tests' doors).
        "def_count",
        "data_count",
        "start_reads",
        "take_reads",
        "pause_reads",
        "resume_reads",
        "recording_reads",
        "builtins",
        "registry",
        "unproved_count",
        "set_disable_natives",
        "set_disable_compact_text",
        "set_disable_float_natives",
        "set_float_natives_outside_runs",
        "forget_builtin_for_tests",
        "push_copy_unchecked_for_tests",
        "def_mut_for_tests",
        "data_mut_for_tests",
        "set_text_unchecked_for_tests",
        // Read a declaration through `self.def` / `self.data`.
        "is_if_glue",
        "row_glue",
        "is_effect_plumbing",
        // A scan through `self.defs`, marked as one where it is called.
        "def_named",
    ];

    #[test]
    fn every_public_accessor_on_env_is_listed() {
        let source = include_str!("env.rs");
        let source = &source[..source.find("#[cfg(test)]").unwrap()];
        let mut found: Vec<&str> = source
            .lines()
            .filter_map(|l| l.trim_start().strip_prefix("pub fn "))
            .filter_map(|l| l.split(['(', '<']).next())
            .collect();
        found.sort_unstable();
        let mut listed = ACCESSORS.to_vec();
        listed.sort_unstable();
        assert_eq!(
            found, listed,
            "a public `Env` function was added or removed: list it in ACCESSORS, saying how \
             it marks the declarations it reads"
        );
    }
}
