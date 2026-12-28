//! [`Unit`]: the state of the unit being elaborated (a standard library
//! file, a project namespace, a file on its own, or what is typed in after
//! one). A library file loaded in the middle of another unit is elaborated
//! as a unit of its own: the outer one is set aside whole
//! ([`Unit::nested`], [`Unit::leave`]), so a new field can't be forgotten
//! there.
//!
//! Unlike [`super::Decl`], a unit's state outlives a rewind mark: what the
//! last unit elaborated leaves (its module, its namespace) is what names
//! typed in afterwards are read in (`eval`, the REPL, `search --at`), so a
//! mark keeps a copy of those fields ([`Unit::mark`]).

use std::cell::RefCell;

use stitchwort_core::Name;
use stitchwort_syntax::Diagnostic;

use crate::{cache, module, project};

#[derive(Default)]
pub(crate) struct Unit {
    /// The module being elaborated, and what's being checked in it. Kept
    /// after the module is elaborated (`use_file_scope`, `eval`).
    pub(crate) module: module::ModuleState,
    /// The logical name of the module whose declarations are being made
    /// (`Std` for the prelude, `Main` for a program, empty for a project
    /// namespace, whose names already start with it), which the kernel is
    /// given as a prefix of each declaration's path ([`Unit::path`]). Kept
    /// after the module is elaborated, with `module`.
    pub(crate) module_path: Name,
    /// The current module's key prefix: `Day05.` in namespace `Day05`, empty
    /// for a file without a namespace line. Kept after the module is
    /// elaborated, so names typed in afterwards (`eval`, the REPL, `main`)
    /// are read as in the file.
    pub(crate) namespace_root: String,
    /// While a single file from inside a project is loaded: what to say
    /// when it uses the project (`E-FILE-MODE`). Set by the host.
    pub(crate) file_mode: Option<project::FileModeContext>,
    /// Where in the include root the next file loaded on its own is: set by
    /// the host, and taken by it when it adds the file
    /// (`take_next_include_location`).
    pub(crate) next_include_location: Option<String>,
    /// While the prelude is loaded, its built-in types and natively
    /// implemented definitions are registered with the kernel by name. Set
    /// for every library file, and by hosts and tests that load core-like
    /// source.
    pub(crate) loading_prelude: bool,
    /// Warnings found while elaborating the current declaration. Only
    /// declaration-level code (`&mut self`) adds them, so an attempt undone
    /// by `undo.rs` can't have added any.
    pub(crate) warnings: Vec<Diagnostic>,
    /// While a project namespace that may be cached is elaborated: what it
    /// is compared against at the end (`cache`).
    pub(crate) namespace_capture: Option<cache::Capture>,
    /// The namespace's files were already walked for navigation by a
    /// replay that failed part way (`cache`): don't walk them again.
    pub(crate) skip_navigation_walk: bool,
    /// Whether the module being elaborated loads `arithmetic`'s library, so
    /// `auto` may prove what it can't decide by `arithmetic` (`auto.rs`). Set by
    /// each module after its library files load.
    ///
    /// Cleared when a module starts, so a module that fails before its loads
    /// finish doesn't keep the last one's. A nested load starts with the
    /// outer unit's value and puts it back when it ends, so a library file's value never reaches what is elaborated
    /// after it. The unit's own value outlives it, like its module: a name
    /// typed in afterwards (`eval` after `prepare_expr`, the REPL) is
    /// checked with the value of the last module, or the default (`No`)
    /// before any, and a rewind mark keeps it (SW-1150).
    ///
    /// Elaboration reads it through [`Unit::asked`] only, so the check
    /// cache's read recorder hears of it.
    pub(crate) omega_for_auto: AutoArithmetic,
    /// The files `include` read in the namespace being elaborated, with a
    /// hash of their text, for its cache entry.
    pub(crate) include_trace: RefCell<Vec<(String, cache::Key)>>,
}

/// What a rewind mark keeps of a [`Unit`]: the fields that outlive a unit.
pub(crate) struct Mark {
    module: module::ModuleState,
    module_path: Name,
    namespace_root: String,
    file_mode: Option<project::FileModeContext>,
    next_include_location: Option<String>,
    loading_prelude: bool,
    warnings: Vec<Diagnostic>,
    omega_for_auto: AutoArithmetic,
}

/// Whether `auto` may try `arithmetic` in a module.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum AutoArithmetic {
    /// No: its library isn't loaded for the module.
    #[default]
    No = 0,
    /// Yes: the module writes `arithmetic`, or a tactic that uses it.
    Yes = 1,
    /// Only in the second check of what fails without ([`crate::further`]):
    /// the library is there for something else than a proof that asks for
    /// it, so what checked without keeps its term.
    Further = 2,
}

/// The fields of a [`Unit`] that a component's elaboration reads and that
/// something outside the component's own text can change: each is a
/// question on its read list ([`Unit::asked`]).
pub(crate) struct Asked {
    /// [`crate::reads::Ask::ArithmeticForAuto`]: `Unit::omega_for_auto`.
    pub(crate) arithmetic_for_auto: AutoArithmetic,
}

impl Asked {
    /// [`crate::reads::Ask::ArithmeticForAuto`]'s answer.
    pub(crate) fn arithmetic_for_auto_answer(&self) -> [u8; 32] {
        crate::reads::answer_of([&[self.arithmetic_for_auto as u8][..]])
    }
}

impl Unit {
    /// How the check cache covers each field while a component of a
    /// project namespace is elaborated with a read list
    /// (`cache/shadow.rs`), and the fields that are questions. Every field
    /// is named, so a new one doesn't compile until it is put in one of
    /// three classes:
    ///
    /// - **keyed**: fixed by what the list's key holds
    ///   (`Elaborator::shadow_start`), or the same for every component
    ///   that gets a list (`shadow_possible`);
    /// - **asked**: read through a question whose answer is on the list.
    ///   A plain field of this class goes in [`Asked`], and elaboration
    ///   reads it from there through an accessor that notes the question;
    /// - **not read**: an output, or the host's or the cache's own
    ///   bookkeeping, which no component's result depends on.
    ///
    /// A field that decides a result and is read straight from the unit
    /// is in no key or list: a cached check then passes what a fresh one
    /// rejects (SW-7318).
    pub(crate) fn asked(&self) -> Asked {
        let Unit {
            // Asked: the module's items, files, imports and references
            // are read through `reads.rs`' M and N questions, and its
            // namespace and the component's own text are in the key.
            module: _,
            // Keyed: empty for every project namespace.
            module_path: _,
            // Keyed: the namespace, which the key holds.
            namespace_root: _,
            // Keyed: only set for a file loaded on its own, which gets no
            // list.
            file_mode: _,
            // Not read: the host's, between files.
            next_include_location: _,
            // Keyed: off for every component that gets a list.
            loading_prelude: _,
            // Not read: an output.
            warnings: _,
            // Not read: the cache's own, compared when the namespace ends.
            namespace_capture: _,
            // Not read: taken when the module starts, before any component.
            skip_navigation_walk: _,
            // Asked: `Ask::ArithmeticForAuto`.
            omega_for_auto,
            // Asked: an output that `Ask::File` is answered from.
            include_trace: _,
        } = self;
        Asked {
            arithmetic_for_auto: *omega_for_auto,
        }
    }

    /// The full logical name of a declaration named `name` in the module
    /// being elaborated: what the kernel is given as its path, which is
    /// hashed for a data type (types are nominal).
    pub(crate) fn path(&self, name: &Name) -> Name {
        if self.module_path.is_empty() {
            name.clone()
        } else {
            format!("{}.{name}", self.module_path).into()
        }
    }

    /// The unit a library file loaded inside this one starts with.
    pub(crate) fn nested(&self) -> Unit {
        let Unit {
            module: _,
            module_path: _,
            namespace_root: _,
            file_mode: _,
            next_include_location: _,
            loading_prelude: _,
            warnings: _,
            namespace_capture: _,
            skip_navigation_walk: _,
            omega_for_auto,
            include_trace: _,
        } = self;
        Unit {
            module: module::ModuleState::default(),
            // A library file's own (`elaborate_namespace` sets it again).
            module_path: "Std".into(),
            namespace_root: String::new(),
            file_mode: None,
            next_include_location: None,
            loading_prelude: true,
            warnings: Vec::new(),
            namespace_capture: None,
            skip_navigation_walk: false,
            // Carried in (see the field).
            omega_for_auto: *omega_for_auto,
            include_trace: RefCell::default(),
        }
    }

    /// Back to `outer` once the nested unit is done (`self` is the nested
    /// unit [`Unit::nested`] started).
    pub(crate) fn leave(&mut self, outer: Unit) {
        let Unit {
            // Dropped with the library file: what it reported was returned
            // by its load.
            module: _,
            module_path: _,
            namespace_root: _,
            file_mode: _,
            next_include_location: _,
            loading_prelude: _,
            warnings: _,
            namespace_capture: _,
            skip_navigation_walk: _,
            include_trace: _,
            // The outer unit's comes back with it (see the field).
            omega_for_auto: _,
        } = std::mem::replace(self, outer);
    }

    /// What a rewind mark keeps. Only between units: no namespace is being
    /// captured for the cache.
    pub(crate) fn mark(&self) -> Mark {
        let Unit {
            module,
            module_path,
            namespace_root,
            file_mode,
            next_include_location,
            loading_prelude,
            warnings,
            namespace_capture,
            skip_navigation_walk,
            omega_for_auto,
            // Emptied by a rewind: a namespace empties it before it's read.
            include_trace: _,
        } = self;
        assert!(
            namespace_capture.is_none() && !skip_navigation_walk,
            "a mark in the middle of a unit"
        );
        Mark {
            module: module.clone(),
            module_path: module_path.clone(),
            namespace_root: namespace_root.clone(),
            file_mode: file_mode.clone(),
            next_include_location: next_include_location.clone(),
            loading_prelude: *loading_prelude,
            warnings: warnings.clone(),
            omega_for_auto: *omega_for_auto,
        }
    }

    /// Back to `mark`.
    pub(crate) fn rewind(&mut self, mark: &Mark) {
        let Unit {
            module,
            module_path,
            namespace_root,
            file_mode,
            next_include_location,
            loading_prelude,
            warnings,
            namespace_capture,
            skip_navigation_walk,
            omega_for_auto,
            include_trace,
        } = self;
        *module = mark.module.clone();
        *module_path = mark.module_path.clone();
        *namespace_root = mark.namespace_root.clone();
        *file_mode = mark.file_mode.clone();
        *next_include_location = mark.next_include_location.clone();
        *loading_prelude = mark.loading_prelude;
        *warnings = mark.warnings.clone();
        *omega_for_auto = mark.omega_for_auto;
        *namespace_capture = None;
        *skip_navigation_walk = false;
        include_trace.get_mut().clear();
    }
}
