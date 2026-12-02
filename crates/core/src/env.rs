//! The kernel's environment: the declarations admitted so far.

use crate::globals::{Data, Def};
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
}

impl Env {
    /// Every definition, by [`DefId`]. A lifted `match`'s helper that only
    /// sealed proofs reach is left out of its namespace's interface digest
    /// (docs/proposals/interface-digest-cache.md C.1), as is where a plain
    /// theorem sits in this order: a scan here must not let either change a
    /// result another namespace's check-cache entry keeps.
    pub fn defs(&self) -> &[Def] {
        &self.defs
    }

    /// Every data type, by [`DataId`].
    pub fn datas(&self) -> &[Data] {
        &self.datas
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
    /// with abilities), `translate` (what `widenIn` is there) and the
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

    pub fn def(&self, id: DefId) -> &Def {
        &self.defs[id.0]
    }

    pub fn data(&self, id: DataId) -> &Data {
        &self.datas[id.0]
    }

    /// `Nat` and the definitions with native implementations.
    pub fn builtins(&self) -> &Builtins {
        &self.builtins
    }

    /// The prelude declarations the compiler refers to, by identity.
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

    /// How many definitions are [`Def::unproved`].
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
