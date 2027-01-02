//! The standard library's files, its name index, and loading it on demand
//! (docs/proposals/std-library.md).
//!
//! The always-loaded **core** is the files of `std/core/`, joined (`prelude()`). Everything else is a
//! **library file** under `std/`, checked only when a program uses
//! something in it. Lazy loading is an implementation detail (§4.0): a
//! program resolves and elaborates exactly as if every file were loaded.
//! That is by construction:
//!
//! - **The index is part of name resolution.** [`LibraryIndex`] lists every
//!   name each file declares, the generated ones too, and
//!   [`Elaborator::install_library`] enters each as a [`Global::Pending`]
//!   in the one name table. Resolution, imports, the namespace tree,
//!   ambiguity, dot notation and suggestions all read that table, so none of
//!   them can depend on what is loaded, and none of them loads anything.
//!   When a file loads, its names' entries are replaced in place.
//! - **Loading is driven by references.** Before a module is checked, every
//!   reference it makes that resolves to a pending name names a file to
//!   load. A dot call `x.f` names every file with an `f` in a namespace
//!   whose type is in the core, loaded, or loading with it ([`DotTarget`]):
//!   only those can be `x`'s type. Where `x` is a variable whose written
//!   type has a data type `T` at its head, `x.f` names only `T.f`'s file.
//!   A file's own references name the files it needs, found the same way,
//!   once, when the index is built. Files load in a canonical order
//!   (dependency order, ties by path).
//! - **A request for a file that is loading, or that needs one that is, is a
//!   cycle**, reported as an error naming the files, never a hang or a silent
//!   skip.
//!
//! Library files are elaborated as the prelude is: names are written as in
//! `std/core/`, in the namespace they declare into.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
use std::rc::Rc;
use std::sync::{Arc, OnceLock};

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::{DataId, DefId, Term};
use stitchwort_syntax::ast::{Decl, Expr, Import, Module};
use stitchwort_syntax::{
    Diagnostic, FileId, Severity, SourceMap, Span, parse_module_recovering, parse_module_within,
};

use crate::construct_needs::{self, Construct};
use crate::module::{ModuleState, Receiver, Ref, decl_refs, declared_names, expr_refs};
use crate::project::{SourceUnit, grouped};
use crate::scope::{self, Resolved};
use crate::state::{AutoArithmetic, Unit};
use crate::{Elaborator, Global};

mod index_cache;
pub use index_cache::{IndexCache, use_index_cache};

/// What a name the index promises is, as far as resolution cares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PendingKind {
    Def,
    Data,
    Ctor,
    /// An ability's operation: not a default name (SW-134).
    Op,
    Other,
}

/// Which name of the index a declaration that isn't loaded is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PendingAt {
    /// The file that declares it, by its place in the index.
    pub file: usize,
    /// Its place among the file's names ([`IndexedFile::names`]).
    pub name: u32,
}

impl PendingAt {
    pub fn new(file: usize, name: usize) -> PendingAt {
        PendingAt {
            file,
            name: u32::try_from(name).expect("a library file has fewer names"),
        }
    }
}

/// Whether a library name is something a value body means, something a proof
/// body means, or neither (a type, a type synonym, a constructor).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyRole {
    Definition,
    Theorem,
    Other,
}

/// One name a file declares.
#[derive(Clone, Debug)]
pub struct IndexedName {
    pub key: String,
    pub kind: PendingKind,
    /// A constructor or operation: visible wherever its type or ability is.
    pub follower: bool,
    /// A definition declared with a function type, or an operation whose
    /// first argument is a function type (`W-LAMBDA-SHADOW` asks before the
    /// file is loaded).
    pub function: bool,
    pub span: Span,
    /// A name loading the file may not declare, which only loading decides:
    /// a data type's field every constructor has, a shared-field accessor
    /// if its types agree (docs/proposals/variant-fields.md §12.1); a
    /// definition's equations and `f.induct`; a type's `T.iso`.
    pub candidate: bool,
    /// Generated for a field of a data type (`T.f`), or for one of those
    /// (`T.f.update.g`): a name reached through a value or written in full,
    /// not one a bare name should suggest (SW-3445).
    pub accessor: bool,
}

/// One file of the library, parsed once.
pub struct IndexedFile {
    /// Its path under `std/` (`core` for the core).
    pub path: String,
    pub id: FileId,
    pub text: String,
    /// Its parse ([`IndexedFile::module`]): made when the index is built,
    /// or on first use for an index read from its cache.
    pub(crate) parsed: OnceLock<Module>,
    /// The parser's stack budget, for a parse on first use.
    pub(crate) stack: usize,
    /// Its syntax errors, for a library file being edited (`--std-dir`):
    /// the module is what parsed, as for a program's file
    /// ([`stitchwort_syntax::parse_module_recovering`]), and loading the
    /// file reports these with what checking it found. The core always
    /// parses.
    pub parse_errors: Vec<Diagnostic>,
    /// Every name it declares, generated ones included.
    pub names: Vec<IndexedName>,
    /// The files it needs, by index: every reference resolved to its owning
    /// file (dot notation: every file with a function of that name). Never
    /// itself or the core.
    pub edges: Vec<usize>,
    /// The definitions (by key) whose generated equations it names: the
    /// library's and the core's are made on demand (`equations.rs`).
    pub equation_needs: BTreeSet<String>,
}

impl IndexedFile {
    /// The file's module. An index read from its cache parses a file only
    /// when this is first asked for, from the same text, file id and stack
    /// budget as building it does, so it is the same parse.
    pub fn module(&self) -> &Module {
        self.parsed
            .get_or_init(|| parse_module_recovering(self.id, &self.text, self.stack).0)
    }
}

/// A definition of a library file that isn't loaded, as its source has it
/// ([`LibraryIndex::pending_signature`]).
pub(crate) struct PendingSignature<'i> {
    index: &'i LibraryIndex,
    file: &'i IndexedFile,
    key: &'i str,
    ty: &'i Expr,
    /// As `Elaborator::global_kind` would say of it, loaded.
    pub kind: &'static str,
}

impl PendingSignature<'_> {
    /// Whether its first explicit parameter is written as the data type
    /// `owner` (a key), applied to anything. When this is false it may still
    /// take one: through a type alias, say, which only loading unfolds.
    pub fn takes_first(&self, owner: &str) -> bool {
        let mut ty = self.ty;
        let head = loop {
            match ty {
                Expr::Bracketed(inner, _) => ty = inner,
                Expr::Pi {
                    implicit: false,
                    auto: false,
                    dom,
                    ..
                } => break applied(dom).map(|(head, _)| head),
                Expr::Pi { cod, .. } => ty = cod,
                _ => break None,
            }
        };
        let Some(head) = head.filter(|head| *head == last_part(owner)) else {
            return false;
        };
        // An import could give the name another meaning in that file.
        let module = self.file.module();
        if (module.imports.iter())
            .any(|i| i.everything.is_some() || i.items.iter().any(|x| x.local().text == head))
        {
            return false;
        }
        // The nearest namespace round the declaration that has the name.
        let mut around = self.key;
        while let Some((parent, _)) = around.rsplit_once('.') {
            let found = format!("{parent}.{head}");
            if found == owner {
                return true;
            }
            if self.index.owner(&found).is_some() {
                return false;
            }
            around = parent;
        }
        false
    }
}

/// What the library marks `@[audit.byWord]`: what a program that makes or
/// performs one of these says of something outside itself is its author's
/// word ([`Elaborator::by_word`]).
#[derive(Default)]
pub struct ByWord {
    /// The types whose values pair a text sent outside with a meaning.
    pub types: Vec<DataId>,
    /// The interfaces whose instances say how what is outside treats a type.
    pub interfaces: Vec<DataId>,
    /// The definitions whose calls pair a text with a meaning, or make an
    /// instance of a marked interface that nothing checks. One that the
    /// compiler made with a marked type, and that builds a value of it out
    /// of what it is given, is here too: `Sql.Choice.iso.from (columns, shape)`
    /// is `{ columns, shape }`.
    pub functions: Vec<DefId>,
    /// The operations that answer with a value of a marked type, each as its
    /// constructor: `Sql.ask`, which answers what a database sent, or the
    /// model's state. The type itself is then not in `types`: a handler that
    /// makes an answer tells nobody anything, and one that got it from the
    /// database performs the operation.
    pub operations: Vec<(DataId, usize)>,
    /// The interfaces marked `@[audit.given]`: of these, an instance other
    /// than the one the compiler finds is its author's word
    /// ([`Elaborator::given_instances`]).
    pub given: Vec<DataId>,
    /// The definitions marked so: the same of every instance that a call of
    /// one takes.
    pub given_to: Vec<DefId>,
}

/// Every name the core and the library files declare, with the file that
/// owns it. Built once per process ([`LibraryIndex::standard`]).
pub struct LibraryIndex {
    /// The core first, then the library files by path.
    pub files: Vec<IndexedFile>,
    owner: HashMap<String, usize>,
    /// What a dot call `x.name` might mean in the library: every function
    /// whose last name component is the key, as the file it's in and the
    /// file that declares its namespace.
    dots_by_short: HashMap<String, Vec<DotTarget>>,
    /// [`LibraryIndex::moved_loops`], once asked for.
    pub(crate) moved_loops: OnceLock<Vec<(String, usize)>>,
    /// [`LibraryIndex::moved_pure`], once asked for.
    pub(crate) moved_pure: OnceLock<Option<(String, usize)>>,
}

/// A library function `T.f` that a dot call `x.f` might mean.
///
/// `x.f` means `T.f` only when `x`'s type has `T` at its head (or unfolds
/// to one that does, `dot.rs`), and a type can only be built from `T` once
/// the file declaring `T` is loaded: a pending name never reaches the
/// checker. So `x.f` needs `T.f`'s file only when `T`'s file is loaded or
/// is being loaded with it; for a module, only when it is in the module's
/// reach (`set_library_reach`), as its values come from there. That is how
/// a `List` program's `xs.size` stays clear of `Mod.size`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DotTarget {
    /// The file declaring `T`: `None` for the built-in `Eq`, which no file
    /// declares, and then the target counts as always reachable.
    pub namespace: Option<usize>,
    /// The file declaring `T.f`.
    pub file: usize,
}

/// What a module's or an expression's references need from the library:
/// files by name, and the fields of its dot calls, which need files only
/// depending on what else loads ([`LibraryIndex::resolve_needs`]).
#[derive(Clone, Debug, Default)]
pub(crate) struct Needs {
    pub files: BTreeSet<usize>,
    pub dots: BTreeSet<String>,
    /// The definitions (by key) whose generated equations are named
    /// (`f.eq2`): the core's are put off until then (`equations.rs`).
    pub equations: BTreeSet<String>,
}

/// Between a field and the namespaces in a restricted entry of
/// [`Needs::dots`].
const RESTRICTED: char = '@';

/// The namespaces of a list pattern's tail: `[x, ..zs]` matches a `List`
/// and a `Vec` alike.
pub(crate) const TAIL_NAMESPACES: [&str; 2] = ["Std.List", "Std.Vec"];

/// An entry of [`Needs::dots`] for the dot call `x.field` whose receiver is
/// in one of `namespaces`: a soft edge like a plain field's, but only to
/// those namespaces' methods. A soft edge is dropped where it would close a
/// cycle (the index's loop over `edges`), and this one is no more than a
/// plain field's targets, so it can't close one either.
pub(crate) fn restricted_dot(field: &str, namespaces: &[&str]) -> String {
    format!("{field}{RESTRICTED}{}", namespaces.join(","))
}

/// The core files a `lint --std` target names, as their paths under `std/`
/// (`core/Division.sw`): one core file, `core` or `core/` for all of them,
/// and `Std` for all of them too (with the library's). The core isn't a
/// library file to [`Elaborator::library_files_named`]: it is checked as
/// the session starts, so there is nothing to load for it, only lints to
/// pick out.
pub fn core_files_named(target: &str) -> Vec<&'static str> {
    let rest = target
        .strip_prefix("std/")
        .or_else(|| target.strip_prefix("Std."))
        .unwrap_or(target);
    let rest = rest.trim_end_matches('/');
    let all = rest == "Std" || rest == "core";
    crate::core_layout()
        .iter()
        .map(|(path, _)| *path)
        .filter(|path| all || *path == rest)
        .collect()
}

/// Whether the full name `name` is `target` or under it.
fn is_under(name: &str, target: &str) -> bool {
    (name.strip_prefix(target)).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// The namespace of the built-in equality's dot calls (`dot.rs`).
const EQ_NAMESPACE: &str = "Std.Eq";

static STANDARD: OnceLock<Result<Arc<LibraryIndex>, IndexError>> = OnceLock::new();

impl LibraryIndex {
    /// The index of the standard library, made the first time it's asked
    /// for: read from the index cache if [`use_index_cache`] named one and
    /// it has this library's, otherwise built (and then written there).
    /// `stack` bounds the parser's recursion.
    pub fn standard(stack: usize) -> Result<Arc<LibraryIndex>, IndexError> {
        STANDARD
            .get_or_init(|| {
                let (core, files) = (crate::prelude(), crate::library_files());
                match index_cache::configured() {
                    Some(cache) => cache.index(core, files, stack).map(|(index, _)| index),
                    None => LibraryIndex::build(core, files, stack),
                }
                .map(Arc::new)
            })
            .clone()
    }

    /// [`LibraryIndex::standard`], if it has been asked for and could be made.
    pub(crate) fn already_read() -> Option<Arc<LibraryIndex>> {
        STANDARD.get()?.clone().ok()
    }

    /// Tells `marks` which marks the library's interfaces declare. Only a
    /// file that writes `@[mark` is parsed for it.
    pub(crate) fn declare_marks(&self) {
        for file in &self.files {
            // Not `@[mark "`: the formatter may put each attribute on a line.
            if file.text.contains("mark \"") {
                crate::marks::declare(file.module());
            }
        }
    }

    /// The full names of the types, interfaces and definitions the library
    /// marks `marked`, and whether each is an interface. Only a file that writes it is parsed for it.
    pub(crate) fn marked(&self, marked: &str) -> Vec<(String, bool)> {
        (self.files.iter())
            .filter(|file| file.text.contains(marked))
            .flat_map(|file| &file.module().decls)
            .filter_map(|decl| match decl {
                Decl::Data {
                    attrs,
                    name,
                    interface,
                    ..
                } => Some((attrs, name, *interface)),
                Decl::Signature { attrs, name, .. } => Some((attrs, name, false)),
                _ => None,
            })
            .filter(|(attrs, ..)| attrs.iter().any(|a| a.name.text == marked))
            .map(|(_, name, interface)| (format!("Std.{}", name.text), interface))
            .collect()
    }

    /// The equations that a loop is moved by ([`crate::moved_loop`]), by full name,
    /// each with its file.
    pub(crate) fn moved_loops(&self) -> &[(String, usize)] {
        self.moved_loops.get_or_init(|| {
            (self.marked(crate::attributes::LOOP_MOVED).into_iter())
                .filter_map(|(name, _)| Some((self.owner(&name)?, name)))
                .map(|(file, name)| (name, file))
                .collect()
        })
    }

    /// The equation of a program that performs nothing, moved to other
    /// abilities, with its result ([`crate::moved_pure`]), by full name, with its
    /// file.
    pub(crate) fn moved_pure(&self) -> Option<&(String, usize)> {
        let found = self.moved_pure.get_or_init(|| {
            let (name, _) = self
                .marked(crate::attributes::MOVED_PURE)
                .into_iter()
                .next()?;
            let file = self.owner(&name)?;
            Some((name, file))
        });
        found.as_ref()
    }

    /// The index of a core and library files given as text, for tests of
    /// the index and of the loader. Rejects a name declared twice.
    pub fn build(
        core: &str,
        files: &[(&str, &str)],
        stack: usize,
    ) -> Result<LibraryIndex, IndexError> {
        let mut sorted: Vec<(&str, &str)> = files.to_vec();
        sorted.sort_by_key(|(path, _)| *path);
        let mut sources = SourceMap::new();
        let mut parsed: Vec<IndexedFile> = Vec::new();
        for (path, text) in std::iter::once(("core", core)).chain(sorted) {
            let id = sources.add(path, text);
            let (module, parse_errors) = if path == "core" {
                let module = parse_module_within(id, text, stack).map_err(|errors| {
                    let mut report = format!("the library file `{path}` doesn't parse:");
                    for d in errors {
                        report.push_str(&format!("\n  {}: {}", d.code, d.message));
                    }
                    IndexError::broken(report)
                })?;
                (module, Vec::new())
            } else {
                parse_module_recovering(id, text, stack)
            };
            parsed.push(IndexedFile {
                path: path.to_string(),
                id,
                text: text.to_string(),
                parsed: OnceLock::from(module),
                stack,
                parse_errors,
                names: Vec::new(),
                edges: Vec::new(),
                equation_needs: BTreeSet::new(),
            });
        }

        // The names, from a scratch elaborator that reads declarations the
        // way loading them does.
        let mut scratch = Elaborator::new();
        scratch.unit.loading_prelude = true;
        let mut owner: HashMap<String, usize> = HashMap::default();
        for f in 0..parsed.len() {
            let names = file_names(&scratch, &parsed[f]).map_err(IndexError::broken)?;
            for name in &names {
                if let Some(&first) = owner.get(&name.key) {
                    // This file's names aren't stored yet.
                    let first_names = if first == f {
                        &names
                    } else {
                        &parsed[first].names
                    };
                    let first_span = first_names.iter().find(|n| n.key == name.key);
                    let place = |file: usize, span: Option<Span>| {
                        let file = &parsed[file];
                        let line =
                            span.map(|s| file.text[..s.start as usize].matches('\n').count() + 1);
                        match line {
                            Some(line) => format!("`std/{}` line {line}", file.path),
                            None => format!("`std/{}`", file.path),
                        }
                    };
                    return Err(IndexError::duplicate(format!(
                        "`{}` is declared twice in the standard library: at {} and at {}: \
                         remove or rename one",
                        name.key,
                        place(first, first_span.map(|n| n.span)),
                        place(f, Some(name.span)),
                    )));
                }
                owner.insert(name.key.clone(), f);
            }
            parsed[f].names = names;
        }
        congruence_lemmas_beside(&parsed, &owner).map_err(IndexError::broken)?;
        let dots_by_short = dots_by_short(&parsed, &owner);
        let mut index = LibraryIndex {
            files: parsed,
            owner,
            dots_by_short,
            moved_loops: OnceLock::new(),
            moved_pure: OnceLock::new(),
        };

        // The edges: each reference resolved to the file that owns it, by
        // the resolver itself, in a scratch scope where every name is
        // pending.
        for (f, file) in index.files.iter().enumerate() {
            for (n, name) in file.names.iter().enumerate() {
                scratch.scope.insert(
                    &name.key,
                    Global::Pending(PendingAt::new(f, n), name.kind),
                    name.span,
                    name.follower,
                );
            }
        }
        instances_beside(&index, &scratch).map_err(IndexError::broken)?;
        let mut needs: Vec<Needs> = Vec::new();
        // The files that write a range, whose `Int` reading is in a file of
        // its own (`Int/Range.sw`), itself built on files with ranges.
        let mut ranges: Vec<usize> = Vec::new();
        // The files that write `algebra`.
        let mut rings: Vec<usize> = Vec::new();
        for (f, file) in index.files.iter().enumerate() {
            let mut n = Needs::default();
            // The file's own imports are in scope for its references, so a
            // name it imports and writes short still names the file that
            // declares it.
            let outer = scratch.scope.take_imports();
            let mut ignored = Vec::new();
            scratch.add_imports(&file.module().imports, false, &mut ignored);
            scratch.add_imports(&file.module().imports, true, &mut ignored);
            // An equation imported for the compiler, which nothing writes.
            for item in file.module().imports.iter().flat_map(|i| &i.items) {
                let of = Ref::Name(item.local());
                if let Resolved::Found { key, rest, .. } = scratch.resolve(&item.local().text)
                    && rest.is_empty()
                    && index.moved_loops().iter().any(|(name, _)| name == key)
                {
                    scratch.note_library_use(&index, &of, &mut n);
                }
            }
            for (decl, equations) in grouped(&file.module().decls) {
                for (r, _) in decl_refs(decl, equations) {
                    if let Ref::Name(name) = &r
                        && std::ptr::eq(*name, &crate::module::RANGE[1])
                    {
                        ranges.push(f);
                        continue;
                    }
                    if matches!(&r, Ref::Name(name) if std::ptr::eq(*name, &*crate::module::RING_MARKER))
                        && rings.last() != Some(&f)
                    {
                        rings.push(f);
                    }
                    // Library files don't load it for a literal (`dependencies`).
                    if matches!(&r, Ref::Name(name) if std::ptr::eq(*name, &*crate::module::PREPEND_LIST)
                        || std::ptr::eq(*name, &*crate::module::APPEND_LIST))
                    {
                        continue;
                    }
                    scratch.note_library_use(&index, &r, &mut n);
                }
            }
            drop(scratch.scope.take_imports());
            scratch.scope.restore_imports(outer);
            n.files.remove(&f);
            n.files.remove(&0);
            needs.push(n);
        }
        for (file, n) in index.files.iter_mut().zip(&needs) {
            file.edges = n.files.iter().copied().collect();
            file.equation_needs = n.equations.clone();
        }
        // A range's `Int.range` is needed only where that file doesn't need
        // the one writing the range, as for a dot call's target below: the
        // `Nat` ranges of the list files are those `Int.range` is made of.
        // A library file below it that wants an `Int` range can't have one.
        if let Some(int_range) = index.owner("Std.Int.range") {
            let below = index.closure(&BTreeSet::from([int_range]), &|_| false);
            ranges.dedup();
            for f in ranges {
                if !below.contains(&f) && !index.files[f].edges.contains(&int_range) {
                    index.files[f].edges.push(int_range);
                }
            }
        }
        // A file that writes `algebra` and needs a file with a ring
        // instance (`Rat`'s, `Mod`'s) may use it at that type, which needs
        // `Std.Ring.prove`'s file (the program case is `dependencies`). Not
        // a file that file is built on, which would be a cycle: the ring
        // files and the instances' own files (these write `algebra` at
        // `Nat` and `Int` only).
        if let Some(generic) = index.owner("Std.Ring.prove") {
            let below = index.closure(&BTreeSet::from([generic]), &|_| false);
            let instances: BTreeSet<usize> = crate::ring::INSTANCE_NAMES
                .iter()
                .filter_map(|name| index.owner(name))
                .collect();
            for f in rings {
                if below.contains(&f) || index.files[f].edges.contains(&generic) {
                    continue;
                }
                let reach = index.closure(&BTreeSet::from([f]), &|_| false);
                if reach.iter().any(|r| *r != f && instances.contains(r)) {
                    let edges = &mut index.files[f].edges;
                    edges.push(generic);
                    edges.sort_unstable();
                }
            }
        }
        // A file's dot calls need what they can reach given what the file
        // itself needs: the values it makes have types from those files
        // only. Adding an edge can make more reachable, so until nothing
        // changes. The result is fixed per file, whatever else is loaded,
        // so the check cache's keys and the load order can read `edges`.
        loop {
            let mut changed = false;
            for (f, n) in needs.iter().enumerate().skip(1) {
                let reach = index.closure(&BTreeSet::from([f]), &|_| false);
                let mut add = Vec::new();
                for field in &n.dots {
                    for t in index.dot_targets_of(field) {
                        // Not a file that already needs `f`: `f` can't use
                        // it, and the edge would be a cycle. `[1, 2].span p`
                        // in `List/Toolkit.sw` has the target `Nat.span` in
                        // `List/Sort.sw` (the core's `Nat` is always
                        // reachable), and Sort needs the Toolkit (SW-254).
                        if t.file != f
                            && !index
                                .closure(&BTreeSet::from([t.file]), &|_| false)
                                .contains(&f)
                            && !index.files[f].edges.contains(&t.file)
                            && !add.contains(&t.file)
                            && t.namespace.is_none_or(|ns| ns == 0 || reach.contains(&ns))
                        {
                            add.push(t.file);
                        }
                    }
                }
                if !add.is_empty() {
                    changed = true;
                    let edges = &mut index.files[f].edges;
                    edges.extend(add);
                    edges.sort_unstable();
                }
            }
            if !changed {
                break;
            }
        }
        Ok(index)
    }

    /// The files `roots` need that aren't `loaded`, themselves included,
    /// following the edges.
    pub(crate) fn closure(
        &self,
        roots: &BTreeSet<usize>,
        loaded: &dyn Fn(usize) -> bool,
    ) -> BTreeSet<usize> {
        let mut set = BTreeSet::new();
        let mut stack: Vec<usize> = roots.iter().copied().filter(|f| !loaded(*f)).collect();
        while let Some(f) = stack.pop() {
            if !set.insert(f) {
                continue;
            }
            stack.extend(self.files[f].edges.iter().copied().filter(|d| !loaded(*d)));
        }
        set
    }

    /// The files to load for `needs`, given the files already `loaded`:
    /// the files it names, and the target of each dot call whose namespace
    /// is declared in the core, in a loaded file, or in a file loading now
    /// (these, until nothing more is added). When a dot call's namespace
    /// can't be told, its file is loaded.
    pub(crate) fn resolve_needs(
        &self,
        needs: &Needs,
        loaded: &dyn Fn(usize) -> bool,
    ) -> BTreeSet<usize> {
        let mut roots: BTreeSet<usize> = needs
            .files
            .iter()
            .copied()
            .filter(|f| !loaded(*f))
            .collect();
        loop {
            let reach = self.closure(&roots, loaded);
            let before = roots.len();
            for field in &needs.dots {
                for t in self.dot_targets_of(field) {
                    let reachable = t
                        .namespace
                        .is_none_or(|ns| ns == 0 || loaded(ns) || reach.contains(&ns));
                    if reachable && !loaded(t.file) {
                        roots.insert(t.file);
                    }
                }
            }
            if roots.len() == before {
                return roots;
            }
        }
    }

    /// The file that declares `key`, if any (the core is file 0).
    pub fn owner(&self, key: &str) -> Option<usize> {
        self.owner.get(key).copied()
    }

    /// The file that declares the definition with full path `path`, or the
    /// declaration it was generated for (`Std.Map.decEq.%match1` is
    /// `Std.Map.decEq`'s): `None` for a path outside the library.
    ///
    /// Matching by prefix can't take a program's declaration for the
    /// library's: every name here starts `Std.`, and a program can neither
    /// name a namespace `Std` nor declare into one (`E-STD-NAMESPACE`), so
    /// no prefix of a program's path is a library name (SW-6396).
    pub fn owner_of_path(&self, path: &str) -> Option<usize> {
        let mut path = path;
        loop {
            if let Some(f) = self.owner(path) {
                return Some(f);
            }
            path = path.rsplit_once('.')?.0;
        }
    }

    /// The files, but for the core, that may declare a full name that is
    /// `target` or starts with it and a dot.
    pub fn files_under(&self, target: &str) -> BTreeSet<usize> {
        (self.names())
            .filter(|(name, _)| is_under(name, target))
            .map(|(_, f)| f)
            .chain(self.owner_of_path(target))
            .filter(|&f| f != 0)
            .collect()
    }

    /// Every full name the index holds, with its file.
    pub fn names(&self) -> impl Iterator<Item = (&str, usize)> {
        self.owner.iter().map(|(k, f)| (k.as_str(), *f))
    }

    /// How many explicit arguments `key`'s declaration takes, as its written
    /// type says: what tells apart library names that share a short name
    /// when a bare unknown name is called (`print "hi"` fits `IO.print`, not
    /// `Std.Doc.print`, which wants a document and a width; SW-3978).
    ///
    /// `None` when the index has no type for the name (a constructor, say):
    /// a name whose arity isn't known is never ruled out. The count is the
    /// type's leading arrows and explicit binders, so a type written through
    /// a name (`def f: Alias`) reads as taking none.
    pub fn explicit_arity(&self, key: &str) -> Option<usize> {
        let file = &self.files[self.owner(key)?];
        let span = (file.names.iter()).find(|n| n.key == key)?.span;
        let mut ty = written_type(file, span)?;
        let mut arity = 0;
        loop {
            match ty {
                Expr::Arrow(_, cod) => {
                    arity += 1;
                    ty = cod;
                }
                Expr::Pi {
                    implicit: false,
                    cod,
                    ..
                } => {
                    arity += 1;
                    ty = cod;
                }
                Expr::Pi { cod, .. } => ty = cod,
                _ => return Some(arity),
            }
        }
    }

    /// What `key` declares, as far as telling a wanted value from a wanted
    /// proof goes; `None` if the index doesn't know it.
    pub fn body_role(&self, key: &str) -> Option<BodyRole> {
        let file = &self.files[self.owner(key)?];
        let name = file.names.iter().find(|n| n.key == key)?;
        if name.kind != PendingKind::Def {
            return Some(BodyRole::Other);
        }
        // A name with no signature of its own, such as a record's field, is
        // a definition.
        let signature = file.module().decls.iter().find_map(|decl| match decl {
            Decl::Signature {
                name: n,
                theorem,
                synonym,
                ..
            } if n.span == name.span => Some((*theorem, *synonym)),
            _ => None,
        });
        Some(match signature {
            Some((true, _)) => BodyRole::Theorem,
            Some((_, true)) => BodyRole::Other,
            _ => BodyRole::Definition,
        })
    }

    /// What the source of a file that isn't loaded says of the name `at`,
    /// for completion. `None` for a name that has no declaration of its own
    /// there: one the compiler makes may turn out not to exist
    /// ([`IndexedName::candidate`]).
    pub(crate) fn pending_signature(&self, at: PendingAt) -> Option<PendingSignature<'_>> {
        let file = &self.files[at.file];
        let name = file.names.get(at.name as usize)?;
        if name.candidate {
            return None;
        }
        file.module().decls.iter().find_map(|decl| match decl {
            Decl::Signature {
                name: n,
                ty,
                theorem,
                instance,
                ..
            } if n.span == name.span => Some(PendingSignature {
                index: self,
                file,
                key: &name.key,
                ty,
                kind: match (theorem, instance) {
                    (true, _) => "theorem",
                    (_, true) => "instance",
                    _ => "def",
                },
            }),
            _ => None,
        })
    }

    /// Whether `key` is a function (or, without `function`, a constant)
    /// someone wrote: declared with a function type (or another), and no
    /// theorem, instance or alias.
    pub fn is_written(&self, key: &str, function: bool) -> bool {
        let Some(file) = self.owner(key).map(|f| &self.files[f]) else {
            return false;
        };
        let Some(name) = file.names.iter().find(|n| n.key == key) else {
            return false;
        };
        name.kind == PendingKind::Def
            && name.function == function
            && file.module().decls.iter().any(|decl| {
                matches!(
                    decl,
                    Decl::Signature {
                        name: n,
                        theorem: false,
                        synonym: false,
                        instance: false,
                        ..
                    } if n.span == name.span
                )
            })
    }

    /// Whether `key` is a name generated for a data type's field (or for one
    /// of those), which a bare unknown name shouldn't suggest (SW-3445).
    pub fn is_accessor(&self, key: &str) -> bool {
        self.owner(key)
            .and_then(|f| self.files[f].names.iter().find(|n| n.key == key))
            .is_some_and(|n| n.accessor)
    }

    /// Whether `key` is a candidate name (see [`IndexedName::candidate`]):
    /// one generated from another declaration, such as an equation `f.eq.x`
    /// or `T.iso`, which a bare unknown name shouldn't suggest. Answered by
    /// the index, so it doesn't depend on whether the file is loaded.
    pub fn is_candidate(&self, key: &str) -> bool {
        self.owner(key)
            .and_then(|f| self.files[f].names.iter().find(|n| n.key == key))
            .is_some_and(|n| n.candidate)
    }

    /// The candidate names (shared-field accessors, equations, `f.induct`,
    /// `T.iso`): names loading may not declare.
    pub fn candidates(&self) -> impl Iterator<Item = &str> {
        self.files
            .iter()
            .flat_map(|f| &f.names)
            .filter(|n| n.candidate)
            .map(|n| n.key.as_str())
    }

    /// The functions `T.field` someone wrote whose first explicit argument is
    /// a `T`, which `x.field` means for an `x: T`, as a program names them
    /// (`List.filter`): the core's first, each part by name.
    pub fn methods(&self, field: &str) -> Vec<&str> {
        let mut found: Vec<(bool, &str)> = (self.owner.iter())
            .filter_map(|(key, &file)| {
                let path = key.strip_prefix("Std.")?;
                let (namespace, name) = path.rsplit_once('.')?;
                let takes_one = name == field
                    && self.is_written(key, true)
                    && (self.first_explicit_type(key))
                        .is_some_and(|head| last_part(head) == last_part(namespace));
                takes_one.then_some((file != 0, path))
            })
            .collect();
        found.sort_unstable();
        found.into_iter().map(|(_, path)| path).collect()
    }

    /// The error for `written` at `at`, `T.f` or `Std.T.f`, where the library
    /// alone gives names a meaning, if it is a misspelling: with the names it
    /// is near, as [`Elaborator::no_member`] gives it once the library is
    /// loaded. `None` unless no file can declare the name, so also:
    ///
    /// - where `T` is a constructor too: `Less.flipped` is a dot call on it;
    /// - where the name is part of a longer one, or in a namespace of the
    ///   library's own;
    /// - where a file has a syntax error, and may be missing names;
    /// - where nothing is near, or a word of another language is meant: what
    ///   to say then depends on what is loaded.
    pub fn misspelt(&self, written: &str, at: Span) -> Option<Diagnostic> {
        let path = written.strip_prefix("Std.").unwrap_or(written);
        let (namespace, member) = path.split_once('.')?;
        if self.owner(&format!("Std.{path}")).is_some()
            || member.contains('.')
            || self.files.iter().any(|f| !f.parse_errors.is_empty())
        {
            return None;
        }
        let ends = format!(".{path}");
        let inside = format!(".{path}.");
        let declared = |key: &str| key.ends_with(&ends) || key.contains(&inside);
        let constructor = (self.files.iter().flat_map(|f| &f.names))
            .any(|n| n.follower && last_part(&n.key) == namespace);
        if constructor || self.owner.keys().any(|key| declared(key)) {
            return None;
        }
        let key = format!("Std.{namespace}");
        let otherwise_meant = member.starts_with("of")
            || !scope::meaning_suggestions(&key, member, |full| self.owner(full).is_some())
                .is_empty();
        if otherwise_meant {
            return None;
        }
        let candidates: HashSet<&str> = self.candidates().collect();
        let certain = (self.owner.keys().map(String::as_str)).filter(|k| !candidates.contains(k));
        let near: Vec<String> = (scope::near_members(certain, &key, member).iter())
            .map(|m| format!("`{m}`"))
            .collect();
        (!near.is_empty()).then(|| {
            scope::no_function(at, namespace, member)
                .with_note(format!("did you mean {}?", scope::or_list(&near)))
        })
    }

    /// The name at the head of the type of `key`'s first explicit argument,
    /// as written: `List` for `(xs: List a) → …`.
    fn first_explicit_type(&self, key: &str) -> Option<&str> {
        let mut ty = self.type_as_written(key)?;
        let head = loop {
            match ty {
                Expr::Arrow(dom, _) => break dom,
                Expr::Pi {
                    implicit: false,
                    dom,
                    ..
                } => break dom,
                Expr::Pi { cod, .. } => ty = cod,
                _ => return None,
            }
        };
        applied(head).map(|(head, _)| head)
    }

    /// The type of `key` as its declaration writes it.
    fn type_as_written(&self, key: &str) -> Option<&Expr> {
        let file = &self.files[self.owner(key)?];
        let span = (file.names.iter()).find(|n| n.key == key)?.span;
        written_type(file, span)
    }

    /// The functions in the namespace of the type `ty` that make one, or an
    /// `Option` or a `Result` of one, from a `source`: `Std.Date.read` for
    /// `Std.Date` and `Text`. Their names there, sorted.
    pub fn made_from(&self, ty: &str, source: &str) -> Vec<&str> {
        let name = last_part(ty);
        let makes = |key: &str| {
            let mut result = self.type_as_written(key)?;
            while let Expr::Arrow(_, cod) | Expr::Pi { cod, .. } = result {
                result = cod;
            }
            let (head, first) = applied(result)?;
            Some(match head {
                "Option" | "Result" if head != name => applied(first?)?.0 == name,
                _ => head == name,
            })
        };
        let mut found: Vec<&str> = (self.owner.keys())
            .filter_map(|key| Some((key, key.strip_prefix(ty)?.strip_prefix('.')?)))
            .filter(|(key, member)| {
                !member.contains('.')
                    && self.is_written(key, true)
                    && self.first_explicit_type(key) == Some(source)
                    && makes(key) == Some(true)
            })
            .map(|(_, member)| member)
            .collect();
        found.sort_unstable();
        found
    }

    /// The library functions with this last name component.
    pub fn dot_targets(&self, field: &str) -> &[DotTarget] {
        self.dots_by_short.get(field).map_or(&[], Vec::as_slice)
    }

    /// The targets of an entry of [`Needs::dots`]: a plain field's
    /// ([`LibraryIndex::dot_targets`]), or, for one written by
    /// [`restricted_dot`], only those in the namespaces it names.
    pub(crate) fn dot_targets_of(&self, entry: &str) -> Vec<DotTarget> {
        let Some((field, namespaces)) = entry.split_once(RESTRICTED) else {
            return self.dot_targets(entry).to_vec();
        };
        // A target's `namespace` is the file declaring the type, which for
        // `List` and `Text` is the same one (the core), so the namespaces
        // are told apart by the method's full name.
        let all = self.dot_targets(field);
        namespaces
            .split(',')
            .filter_map(|ns| {
                let target = DotTarget {
                    namespace: self.owner(ns),
                    file: self.owner(&format!("{ns}.{field}"))?,
                };
                all.contains(&target).then_some(target)
            })
            .collect()
    }

    /// The order to load `roots` in, with everything they need that isn't
    /// `loaded` yet: dependencies first, and among the files ready, the
    /// first by path. It depends on the set of files only, never on the
    /// order a program mentions things. `Err` is a cycle among the files.
    pub fn load_order(
        &self,
        roots: &BTreeSet<usize>,
        loaded: &dyn Fn(usize) -> bool,
    ) -> Result<Vec<usize>, Vec<usize>> {
        let set = self.closure(roots, loaded);
        let mut waiting: HashMap<usize, usize> = set
            .iter()
            .map(|&f| {
                let n = self.files[f]
                    .edges
                    .iter()
                    .filter(|d| set.contains(d))
                    .count();
                (f, n)
            })
            .collect();
        let mut ready: BinaryHeap<Reverse<usize>> = waiting
            .iter()
            .filter(|(_, n)| **n == 0)
            .map(|(f, _)| Reverse(*f))
            .collect();
        let mut order = Vec::new();
        while let Some(Reverse(f)) = ready.pop() {
            order.push(f);
            for &user in &set {
                if self.files[user].edges.contains(&f) {
                    let n = waiting.get_mut(&user).expect("in the set");
                    *n -= 1;
                    if *n == 0 {
                        ready.push(Reverse(user));
                    }
                }
            }
        }
        if order.len() == set.len() {
            return Ok(order);
        }
        // Whatever is left has a cycle: follow dependencies until one
        // repeats.
        let left: BTreeSet<usize> = set
            .difference(&order.iter().copied().collect())
            .copied()
            .collect();
        let mut path = vec![*left.iter().next().expect("something is left")];
        loop {
            let last = *path.last().expect("not empty");
            let next = self.files[last]
                .edges
                .iter()
                .copied()
                .find(|d| left.contains(d))
                .expect("a file left over depends on another left over");
            if let Some(at) = path.iter().position(|&p| p == next) {
                return Err(path[at..].to_vec());
            }
            path.push(next);
        }
    }

    /// The files by which `from` needs `to`, both included: the shortest
    /// such path, and among those the first by path. `None` if it doesn't.
    fn path_between(&self, from: usize, to: usize) -> Option<Vec<usize>> {
        let mut parent: HashMap<usize, usize> = HashMap::default();
        let mut queue = VecDeque::from([from]);
        while let Some(f) = queue.pop_front() {
            if f == to {
                let mut path = vec![f];
                while path.last() != Some(&from) {
                    path.push(parent[path.last().expect("not empty")]);
                }
                path.reverse();
                return Some(path);
            }
            let mut next = self.files[f].edges.clone();
            next.sort_unstable();
            for d in next {
                if d != from && !parent.contains_key(&d) {
                    parent.insert(d, f);
                    queue.push_back(d);
                }
            }
        }
        None
    }

    /// Words for a cycle of files: "`a` needs `b`, which needs `a`".
    pub fn cycle_message(&self, cycle: &[usize]) -> String {
        let mut message = self.cycle_words(cycle);
        // An edge that no written name makes, only a decimal literal (which
        // may elaborate to a `Float` or a `Rat`, so it needs both files),
        // is easy to miss: say which literal.
        for (i, &from) in cycle.iter().enumerate() {
            let to = cycle[(i + 1) % cycle.len()];
            if let Some(cause) = self.literal_edge(from, to) {
                message.push_str(&format!("; {cause}"));
            }
        }
        message
    }

    /// Why `from` needs `to`, when the only reason is a decimal literal
    /// (the collector makes `Std.Float` and `Std.Rat` references of one:
    /// `decl_refs`): the first such literal, with its declaration and line.
    fn literal_edge(&self, from: usize, to: usize) -> Option<String> {
        let literal_name = if self.owner("Std.Float") == Some(to) {
            &*crate::module::FLOAT_TYPE
        } else if self.owner("Std.Rat") == Some(to) {
            &*crate::module::RAT_TYPE
        } else {
            return None;
        };
        let file = &self.files[from];
        let is_decimal_ref =
            |r: &Ref<'_>| matches!(r, Ref::Name(n) if std::ptr::eq(*n, literal_name));
        for (decl, equations) in grouped(&file.module().decls) {
            if !decl_refs(decl, equations)
                .iter()
                .any(|(r, _)| is_decimal_ref(r))
            {
                continue;
            }
            let start = decl.span().start as usize;
            let end = equations.last().map_or(decl.span(), Decl::span).end as usize;
            let text = file.text.get(start..end)?;
            let (at, literal) = first_decimal(text)?;
            let line = file.text[..start + at].matches('\n').count() + 1;
            let head = text.lines().next().unwrap_or("").trim();
            return Some(format!(
                "`std/{}` needs `std/{}` only through the decimal literal `{literal}` in `{head}` \
                 (line {line}), which may be a `Float` or a `Rat` and so needs both",
                file.path, self.files[to].path
            ));
        }
        None
    }

    fn cycle_words(&self, cycle: &[usize]) -> String {
        let name = |f: usize| format!("`std/{}`", self.files[f].path);
        match cycle {
            [a] => format!("the library file {} needs itself", name(*a)),
            [a, b] => format!(
                "the library files {} and {} need each other",
                name(*a),
                name(*b)
            ),
            [first, rest @ ..] => {
                let mut s = format!("the library file {}", name(*first));
                for f in rest {
                    s.push_str(&format!(" needs {}, which", name(*f)));
                }
                s.push_str(&format!(" needs {}", name(*first)));
                s
            }
            [] => String::new(),
        }
    }
}

/// The first decimal literal (`0.5`) in `text`, with its offset: digits, a
/// point and digits, outside comments and strings and not part of a name or
/// a longer number.
fn first_decimal(text: &str) -> Option<(usize, &str)> {
    let bytes = text.as_bytes();
    let (mut i, mut in_string) = (0, false);
    while i < bytes.len() {
        match bytes[i] {
            b'"' => in_string = !in_string,
            b'\\' if in_string => i += 1,
            b'-' if !in_string && bytes.get(i + 1) == Some(&b'-') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'0'..=b'9' if !in_string => {
                let name_part = i > 0
                    && (bytes[i - 1].is_ascii_alphanumeric()
                        || bytes[i - 1] == b'_'
                        || bytes[i - 1] == b'.');
                let mut j = i;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                if !name_part
                    && bytes.get(j) == Some(&b'.')
                    && bytes.get(j + 1).is_some_and(u8::is_ascii_digit)
                {
                    let mut k = j + 1;
                    while k < bytes.len() && bytes[k].is_ascii_digit() {
                        k += 1;
                    }
                    return Some((i, &text[i..k]));
                }
                i = j;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// What each short name's dot calls might mean ([`LibraryIndex::dot_targets`]),
/// from the files' names and their owners.
fn dots_by_short(
    files: &[IndexedFile],
    owner: &HashMap<String, usize>,
) -> HashMap<String, Vec<DotTarget>> {
    let mut dots_by_short: HashMap<String, Vec<DotTarget>> = HashMap::default();
    for (f, file) in files.iter().enumerate().skip(1) {
        // Not a definition's generated equations (`f.eq2`), which are named in
        // full, never reached by a dot call.
        for name in (file.names.iter())
            .filter(|n| n.kind == PendingKind::Def)
            .filter(|n| !(n.candidate && crate::equations::reserved_suffix(&n.key).is_some()))
        {
            let ns = name.key.rsplit_once('.').map(|(ns, _)| ns);
            let namespace = ns.and_then(|ns| owner.get(ns).copied());
            // A dot call looks in the namespace of a declared type or of
            // the built-in equality: `Ring.lookup`, in a namespace that
            // names no type, is no dot call's target.
            if namespace.is_none() && ns != Some(EQ_NAMESPACE) {
                continue;
            }
            let target = DotTarget { namespace, file: f };
            let targets = dots_by_short.entry(scope::short(&name.key).to_string());
            let targets = targets.or_default();
            if !targets.contains(&target) {
                targets.push(target);
            }
        }
    }
    dots_by_short
}

/// Checks that every congruence lemma of a definition `F` (`FCong`,
/// `FCongMem`, `FCongRange`: `congruence.rs`) is declared in `F`'s own file.
///
/// `rewrite` under a binder and `decreasing` look the lemma up by name
/// once they meet a call of `F`, which is when `F`'s file is loaded; a
/// lemma in another file would be found only when something else happened
/// to load that file, so whether a program checks would depend on what
/// else is in the run (SW-1354). Beside `F`, it is loaded whenever it can
/// be asked for, as if every file were.
fn congruence_lemmas_beside(
    files: &[IndexedFile],
    owner: &HashMap<String, usize>,
) -> Result<(), String> {
    let mut misplaced = Vec::new();
    for (f, file) in files.iter().enumerate() {
        for name in file.names.iter().filter(|n| n.kind == PendingKind::Def) {
            for suffix in crate::congruence::SUFFIXES {
                let lemma = format!("{}{suffix}", name.key);
                if let Some(&g) = owner.get(&lemma)
                    && g != f
                {
                    misplaced.push(format!(
                        "`{lemma}` is declared in `{}`, but as a congruence lemma of `{}` it \
                         must be declared beside it, in `{}`: `rewrite` and `decreasing` find \
                         it only where `{}`'s file is loaded",
                        files[g].path, name.key, file.path, name.key
                    ));
                }
            }
        }
    }
    if misplaced.is_empty() {
        Ok(())
    } else {
        Err(misplaced.join("\n"))
    }
}

/// Checks that every library instance of an interface `I` for a type `T`
/// is declared in `T`'s file or `I`'s file.
///
/// Instance search reads one run-wide table keyed by interface and type,
/// and the library is one owner, so an instance elsewhere would be found
/// only in a run that happened to load its file: whether a program checks
/// would depend on what else is in the run (SW-1362, as SW-1354 for
/// congruence lemmas). `I` and `T` are both loaded wherever the instance
/// can be asked for, so an instance in either file is loaded with them. The
/// core is always loaded, so its instances are exempt; one for core types
/// and a core interface must be in the core. Decision procedures
/// (`Decidable …`) are found by their proposition, not by an interface and
/// a type, and are not checked, also where the proposition is a data type
/// (`∃ (x ∈ xs) => …`): that each is loaded with what it decides is a test
/// (`every_decision_procedure_is_loaded_with_the_propositions_it_decides`).
///
/// `scratch` has every library name in scope as pending.
fn instances_beside(index: &LibraryIndex, scratch: &Elaborator) -> Result<(), String> {
    // The name `e` heads, if it is a type, and the file that declares it.
    let head_file = |e: &Expr| -> Option<(String, usize)> {
        let mut e = e;
        loop {
            match e {
                Expr::App(f, _) => e = f,
                Expr::Bracketed(inner, _) => e = inner,
                Expr::Var(n) => {
                    return match scratch.resolve(&n.text) {
                        Resolved::Found {
                            global: Global::Pending(_, PendingKind::Data),
                            key,
                            rest,
                            ..
                        } if rest.is_empty() => Some((key.to_string(), index.owner(key)?)),
                        _ => None,
                    };
                }
                _ => return None,
            }
        }
    };
    let mut misplaced = Vec::new();
    for (f, file) in index.files.iter().enumerate().skip(1) {
        for decl in &file.module().decls {
            let Decl::Signature {
                name,
                ty,
                instance: true,
                ..
            } = decl
            else {
                continue;
            };
            // The result `I T …`, after the parameters.
            let mut result = ty;
            while let Expr::Pi { cod, .. } | Expr::Arrow(_, cod) = result {
                result = cod;
            }
            // `I T₁ … Tₙ`: the interface and each type it is applied to,
            // so an instance of a multi-parameter interface
            // (`ToList (Array a) a`) is placed by its types, not by the
            // last argument, which may be a variable.
            let mut args = Vec::new();
            let mut interface = result;
            while let Expr::App(f, arg) = interface {
                args.push(&**arg);
                interface = f;
            }
            args.reverse();
            let Some((i, fi)) = head_file(interface) else {
                continue;
            };
            if i == "Std.Decidable" {
                continue;
            }
            let types: Vec<(String, usize)> = args.into_iter().filter_map(&head_file).collect();
            if types.is_empty() || f == fi || types.iter().any(|(_, ft)| *ft == f) {
                continue;
            }
            let (t, _) = &types[0];
            let beside = types
                .iter()
                .map(|(t, ft)| format!("`{}` (which declares `{t}`)", index.files[*ft].path))
                .collect::<Vec<_>>()
                .join(" or ");
            misplaced.push(format!(
                "the instance `{}` of `{i}` for `{t}` is declared in `{}`, but must be in \
                 {beside} or in `{}` (which declares `{i}`): instance search finds it only \
                 where its file is loaded",
                name.text, file.path, index.files[fi].path
            ));
        }
    }
    if misplaced.is_empty() {
        Ok(())
    } else {
        Err(misplaced.join("\n"))
    }
}

/// Every name `file` declares: each declaration's own, the constructors,
/// operations and record fields it generates, and what an ability
/// generates.
pub(crate) fn file_names(
    scratch: &Elaborator,
    file: &IndexedFile,
) -> Result<Vec<IndexedName>, String> {
    let mut out = Vec::new();
    for (decl, equations) in grouped(&file.module().decls) {
        let (main, members) = declared_names(decl);
        let Some(main) = main else { continue };
        let key = scratch
            .declaration_key(&main)
            .map_err(|d| format!("`{}`: {}", file.path, d.message))?;
        // A definition's equations, one for each arm (`equations.rs`): the
        // names the source implies, each a candidate, since elaboration may
        // skip one (naming it is then `E-NO-EQUATION`).
        if let Decl::Signature {
            theorem: false,
            instance: false,
            span,
            ..
        } = decl
        {
            for suffix in crate::equations::source_suffixes(decl, equations, None) {
                out.push(IndexedName {
                    key: Elaborator::member_key(&key, &suffix),
                    kind: PendingKind::Def,
                    follower: false,
                    function: false,
                    span: *span,
                    candidate: true,
                    accessor: false,
                });
            }
            // `f.induct` (stage 2a), for a definition that may call itself:
            // one that names anything of its own short name, generously,
            // since it's a candidate (SW-1077).
            let short = scope::short(&key);
            let recursive = decl_refs(decl, equations).iter().any(|(r, _)| match r {
                Ref::Name(n) => scope::short(&n.text) == short,
                Ref::Dot(_, field, _) => field == short,
            });
            if recursive {
                out.push(IndexedName {
                    key: Elaborator::member_key(&key, "induct"),
                    kind: PendingKind::Def,
                    follower: false,
                    function: false,
                    span: *span,
                    candidate: true,
                    accessor: false,
                });
            }
        }
        let (own, member) = match decl {
            Decl::Data { .. } => (PendingKind::Data, PendingKind::Ctor),
            Decl::Signature { .. } => (PendingKind::Def, PendingKind::Other),
            _ => (PendingKind::Other, PendingKind::Op),
        };
        out.push(IndexedName {
            key: key.clone(),
            kind: own,
            follower: false,
            function: matches!(decl, Decl::Signature { ty, .. } if crate::module::is_function_type(ty)),
            span: main.span,
            candidate: false,
            accessor: false,
        });
        // An interface's fields are its methods: definitions, listed below.
        let interface = matches!(
            decl,
            Decl::Data {
                interface: true,
                ..
            }
        );
        for (name, follower) in members {
            if interface && !follower {
                continue;
            }
            // An operation is a function, but `W-LAMBDA-SHADOW` asks only
            // when its first argument is a function too: `read value => …`
            // can't mean `read (value => …)` for `Files.read` (SW-3453).
            let function = match decl {
                Decl::Ability { ops, .. } => ops
                    .iter()
                    .find(|(op, _)| op.text == name.text)
                    .map_or(follower, |(_, ty)| {
                        crate::module::takes_function_argument(ty)
                    }),
                _ => follower,
            };
            out.push(IndexedName {
                key: Elaborator::member_key(&key, &name.text),
                kind: if follower { member } else { PendingKind::Other },
                follower,
                function,
                span: name.span,
                candidate: false,
                accessor: false,
            });
        }
        // A record's fields are functions in its namespace.
        if let Decl::Data {
            record: true,
            ctors,
            ..
        } = decl
        {
            for binder in ctors.iter().flat_map(|c| &c.fields) {
                let name = &binder.name;
                out.push(IndexedName {
                    key: Elaborator::member_key(&key, &name.text),
                    kind: PendingKind::Def,
                    follower: false,
                    function: true,
                    span: name.span,
                    candidate: false,
                    accessor: true,
                });
                // An interface's own projections, beside its methods.
                if interface {
                    out.push(IndexedName {
                        key: Elaborator::member_key(&key, &format!("%{}", name.text)),
                        kind: PendingKind::Def,
                        follower: false,
                        function: true,
                        span: name.span,
                        candidate: false,
                        accessor: true,
                    });
                }
            }
        }
        // `T.iso`, the isomorphism with the tuple of its fields
        // (`Elaborator::derive_iso`), for a type of one constructor with
        // fields: a candidate, since whether it's generated depends on the
        // fields' types (a proof field, or one depending on another, has
        // none). Not when the type has a field `iso` or the file writes
        // `def T.iso`, which then is `T.iso` itself.
        if let Decl::Data {
            interface: false,
            is_abstract: false,
            ctors,
            ..
        } = decl
            && let [ctor] = ctors.as_slice()
            && !ctor.fields.is_empty()
            && !ctor.fields.iter().any(|b| b.name.text == "iso")
        {
            let member = Elaborator::member_key(&key, "iso");
            if !declares(file, scratch, &member) {
                out.push(IndexedName {
                    key: member,
                    kind: PendingKind::Def,
                    follower: false,
                    function: false,
                    span: main.span,
                    candidate: true,
                    accessor: false,
                });
            }
        }
        // A data type's shared-field accessors (docs/proposals/variant-fields.md
        // §12.1): which fields are shared depends on their types, which the
        // source can't tell, so each field every constructor has explicitly
        // is a candidate, forcing the file to load like any of its names.
        // Loading it confirms the shared ones and removes the rest
        // (`Elaborator::drop_unconfirmed`). A written `T.f` in the file is
        // listed once, as itself.
        if let Decl::Data {
            record: false,
            ctors,
            ..
        } = decl
        {
            let explicit = |c: &stitchwort_syntax::ast::CtorDecl| -> Vec<String> {
                c.fields
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| !c.implicit.get(*k).copied().unwrap_or(false))
                    .map(|(_, b)| b.name.text.clone())
                    .collect()
            };
            let Some((first, rest)) = ctors.split_first() else {
                continue;
            };
            let others: Vec<Vec<String>> = rest.iter().map(explicit).collect();
            for binder in first
                .fields
                .iter()
                .enumerate()
                .filter(|(k, _)| !first.implicit.get(*k).copied().unwrap_or(false))
                .map(|(_, b)| b)
            {
                let name = &binder.name;
                let member = Elaborator::member_key(&key, &name.text);
                if others.iter().all(|o| o.contains(&name.text))
                    && !out.iter().any(|n: &IndexedName| n.key == member)
                    && !declares(file, scratch, &member)
                {
                    out.push(IndexedName {
                        key: member,
                        kind: PendingKind::Def,
                        follower: false,
                        function: true,
                        span: name.span,
                        candidate: true,
                        accessor: true,
                    });
                }
            }
            // Their update lemmas `T.f.update.g` (`update_lemmas.rs`), by
            // the same rule: a candidate for each pair of candidate fields.
            let fields: Vec<&String> = first
                .fields
                .iter()
                .enumerate()
                .filter(|(k, _)| !first.implicit.get(*k).copied().unwrap_or(false))
                .map(|(_, b)| &b.name.text)
                .filter(|f| others.iter().all(|o| o.contains(f)))
                .collect();
            for f in &fields {
                for g in &fields {
                    let member = Elaborator::member_key(&key, &format!("{f}.update.{g}"));
                    if !out.iter().any(|n: &IndexedName| n.key == member) {
                        out.push(IndexedName {
                            key: member,
                            kind: PendingKind::Def,
                            follower: false,
                            function: false,
                            span: decl.span(),
                            candidate: true,
                            accessor: true,
                        });
                    }
                }
            }
        }
    }
    Ok(out)
}

/// Whether `file` declares `key` itself, other than as a field: a written
/// `def T.f` beside a type with a field `f`.
fn declares(file: &IndexedFile, scratch: &Elaborator, key: &str) -> bool {
    grouped(&file.module().decls).into_iter().any(|(decl, _)| {
        matches!(decl, Decl::Signature { .. })
            && declared_names(decl)
                .0
                .and_then(|main| scratch.declaration_key(&main).ok())
                .is_some_and(|k| k == key)
    })
}

/// The type `span` is written with, when `span` names a definition or an
/// ability's operation: the type beside a name in the library source, for
/// [`LibraryIndex::explicit_arity`].
/// The name that a written type applies and its first argument: `Option` and
/// `Date` for `Option Date`.
fn applied(ty: &Expr) -> Option<(&str, Option<&Expr>)> {
    let (mut head, mut first) = (ty, None);
    loop {
        match head {
            Expr::App(f, a) => (head, first) = (f, Some(&**a)),
            Expr::Bracketed(inner, _) => head = inner,
            Expr::Var(name) => return Some((&name.text, first)),
            _ => return None,
        }
    }
}

fn written_type(file: &IndexedFile, span: Span) -> Option<&Expr> {
    for decl in &file.module().decls {
        match decl {
            Decl::Signature { name, ty, .. } if name.span == span => return Some(ty),
            Decl::Ability { ops, .. } => {
                if let Some((_, ty)) = ops.iter().find(|(name, _)| name.span == span) {
                    return Some(ty);
                }
            }
            _ => {}
        }
    }
    None
}

/// The part of a dotted name after its last dot.
fn last_part(name: &str) -> &str {
    name.rsplit_once('.').map_or(name, |(_, last)| last)
}

/// Whether a library file is loaded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoadState {
    NotLoaded,
    Loading,
    Loaded,
}

/// What an elaborator knows about the library: the index, and the state of
/// each file.
#[derive(Clone)]
pub(crate) struct LibraryState {
    pub index: Arc<LibraryIndex>,
    pub state: Vec<LoadState>,
    /// The files being loaded, outermost first.
    pub stack: Vec<usize>,
    /// While a file or a project namespace is elaborated: how many
    /// definitions there were before it (for a namespace, once its library
    /// files had loaded), so those numbered lower aren't its own.
    pub elaborating_from: Option<usize>,
    /// The definitions from before the unit whose time functions (`failTime`
    /// if `true`) it asked for by name, or for those of its own, made by then
    /// or not, in order and as often as it asked (`Elaborator::times_asked`).
    pub times_asked: Vec<(DefId, bool)>,
    /// The files loaded so far, in order.
    pub order: Vec<usize>,
    /// Those of them that have errors, with what loading each gave, which
    /// every later request for it gives again. A file that needs one isn't
    /// loaded, and nothing checked with one of them may be kept as checked
    /// ([`Elaborator::broken_library_file`]).
    pub failed: BTreeMap<usize, Vec<Diagnostic>>,
    /// What the core declared, for making its equations in its own scope.
    pub core: scope::CoreExtent,
    /// The cache keys of the files worked out so far (`cache::Elaborator::
    /// library_keys`). Replaced with the index by `install_library`; shared
    /// by clones, which is safe because it is checked against the modes.
    pub keys: Arc<std::sync::Mutex<KeyMemo>>,
    /// The files whose `test`s are checked as they load though the session
    /// isn't the library test target's
    /// ([`Elaborator::check_library_targets_with_tests`]).
    pub with_tests: BTreeSet<usize>,
    /// Those files and every file that needs one of them. None is read from
    /// the check cache or written to it: an entry holds a file without its
    /// tests, and one written over a file that has them wouldn't be what a
    /// session without them gives.
    pub uncached: BTreeSet<usize>,
}

impl LibraryState {
    /// Whether file `f` is loaded and has no errors.
    fn is_ready(&self, f: usize) -> bool {
        self.state[f] == LoadState::Loaded && !self.failed.contains_key(&f)
    }
}

/// Library file keys already worked out, by the modes they were made under:
/// the session's, and those of the entries that hold more than its own.
#[derive(Default)]
pub(crate) struct KeyMemo {
    pub keys: stitchwort_core::collections::HashMap<
        String,
        stitchwort_core::collections::HashMap<usize, crate::cache::Key>,
    >,
}

/// What a nested load sets aside and puts back: the outer unit
/// ([`Unit::nested`], [`Unit::leave`]), and the parts of its state that
/// live elsewhere so far (docs/proposals/elaborator-state.md §7: the
/// imports move with `Tables`).
struct Outer {
    unit: Unit,
    imports: scope::SavedImports,
    /// The warnings noted where only a shared reference is at hand, which
    /// are drained with [`Unit::warnings`]. In `Attempt`, for its undo
    /// (`W-NO-EFFECT` found in an attempt undone is dropped); set aside
    /// here because a nested load can come while a unit's warnings wait to
    /// be drained.
    lambda_warnings: Vec<Diagnostic>,
    /// The outer unit (`state::Session::owners`).
    unit_id: crate::state::UnitId,
    /// The questions the outer unit has asked of the project's namespace
    /// list so far (`state::project_names`): the nested unit's aren't its.
    project_questions: Option<std::collections::BTreeSet<crate::state::project_names::Question>>,
}

impl Elaborator {
    /// Enters every name the library files declare as pending, once the
    /// core is loaded, and starts tracking the files.
    /// Whether the library name `written`, declared by the file `file` that
    /// isn't loaded, is a definition with a function type.
    pub(crate) fn pending_is_function(&self, written: &str, at: PendingAt) -> bool {
        let (Some(lib), scope::Resolved::Found { key, .. }) =
            (&self.session.library, self.resolve(written))
        else {
            return false;
        };
        lib.index.files[at.file]
            .names
            .iter()
            .any(|n| n.key == key && n.function)
    }

    pub fn install_library(&mut self, index: Arc<LibraryIndex>) {
        stitchwort_core::registry::install_library(&mut self.kernel);
        let mut state = vec![LoadState::NotLoaded; index.files.len()];
        state[0] = LoadState::Loaded;
        for (f, file) in index.files.iter().enumerate().skip(1) {
            for (n, name) in file.names.iter().enumerate() {
                // A name the core already has stays the core's; loading
                // the file then reports the clash.
                if self.scope.has(&name.key) {
                    continue;
                }
                self.scope.insert(
                    &name.key,
                    Global::Pending(PendingAt::new(f, n), name.kind),
                    name.span,
                    name.follower,
                );
            }
        }
        self.session.library = Some(LibraryState {
            index,
            state,
            stack: Vec::new(),
            elaborating_from: None,
            times_asked: Vec::new(),
            order: Vec::new(),
            failed: BTreeMap::new(),
            core: scope::CoreExtent {
                defs: self.kernel.env.def_count(),
                datas: self.kernel.env.data_count(),
                abilities: self.tables.abilities.len(),
                fresh: usize::MAX,
            },
            keys: Default::default(),
            with_tests: BTreeSet::new(),
            uncached: BTreeSet::new(),
        });
    }

    /// Every key in the name table, for tests of the index.
    #[doc(hidden)]
    pub fn scope_keys(&self) -> Vec<String> {
        self.scope.keys().cloned().collect()
    }

    /// The keys of the local definitions made so far (`f.go` for a `def go`
    /// inside `def f`). No index promises them: a file's are in the name
    /// table only once it has loaded, `f.go` is read as `f` and a field until
    /// then, and nothing offers them by name.
    #[doc(hidden)]
    pub fn local_definition_keys(&self) -> Vec<String> {
        self.scope
            .keys()
            .filter(|key| {
                matches!(self.scope.get(key), Some((Global::Def(id), _)) if self.is_local_helper(id))
            })
            .cloned()
            .collect()
    }

    /// The keys that name a library file's declaration that isn't loaded.
    #[doc(hidden)]
    pub fn pending_keys(&self) -> Vec<String> {
        self.scope
            .rows()
            .filter(|(_, (g, _))| matches!(g, Global::Pending(..)))
            .map(|(k, _)| k.clone())
            .collect()
    }

    /// The definitions made since the core was loaded (the library files',
    /// when called before any program is) whose result type is a
    /// `Decidable …`: D58 says there are none, so `auto` never depends on
    /// what's loaded.
    #[doc(hidden)]
    pub fn library_decision_procedures(&self) -> Vec<String> {
        use stitchwort_core::Value;
        use stitchwort_core::registry::Builtin;
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);
        let decidable = g.env.registry().data(Builtin::Decidable);
        let mut found = Vec::new();
        for id in g.env.def_ids_from(self.tables.prelude_defs) {
            let Ok(mut ty) = stitchwort_core::value::force(g, g.def(id).ty_value().clone()) else {
                continue;
            };
            let mut level = 0;
            while let Value::Pi(_, _, _, cod, _) = &ty {
                let Ok(next) = cod
                    .apply(g, Value::var_unmarked(level))
                    .and_then(|v| stitchwort_core::value::force(g, v))
                else {
                    break;
                };
                ty = next;
                level += 1;
            }
            if matches!(ty, Value::Data(d, _) if Some(d) == decidable) {
                found.push(g.def(id).path().to_string());
            }
        }
        found
    }

    /// Whether no library file is loading.
    pub(crate) fn library_stack_is_empty(&self) -> bool {
        self.session
            .library
            .as_ref()
            .is_none_or(|lib| lib.stack.is_empty())
    }

    /// The library index, if there is one.
    pub(crate) fn library_index(&self) -> Option<Arc<LibraryIndex>> {
        self.session.library.as_ref().map(|lib| lib.index.clone())
    }

    /// Loads the library files that declare something named `target` or under
    /// it (`Std.Nat`, `Std.Nat.addComm`), and the files those need: what a
    /// theorem rests on is always loaded with it. What is generated for a
    /// declaration (`T.ext`, `f.eq2`) is in the declaration's file, so for such
    /// a `target` that is the file loaded.
    pub fn load_libraries_under(&mut self, target: &str) -> Result<(), Vec<Diagnostic>> {
        let Some(index) = self.library_index() else {
            return Ok(());
        };
        let files = index.files_under(target);
        self.load_libraries(&files)
    }

    /// Tells `marks` which marks the library declares. Called before an
    /// attribute is looked up, so that whether one is known never depends on
    /// what else the process checked.
    pub(crate) fn declare_marks(&self) {
        if let Some(index) = self.library_index() {
            index.declare_marks();
        }
    }

    /// What the library marks `@[audit.byWord]` or `@[audit.given]` and has
    /// loaded.
    pub fn by_word(&self) -> ByWord {
        let mut found = ByWord::default();
        let marked = |mark| (self.library_index()).map_or(Vec::new(), |i| i.marked(mark));
        for (name, _) in marked(crate::attributes::GIVEN) {
            match self.scope.get(&name) {
                Some((Global::Data(d), _)) => found.given.push(d),
                Some((Global::Def(id), _)) => found.given_to.push(id),
                _ => {}
            }
        }
        for (name, interface) in marked(crate::attributes::BY_WORD) {
            match self.scope.get(&name) {
                Some((Global::Data(d), _)) if interface => found.interfaces.push(d),
                Some((Global::Data(d), _)) => found.types.push(d),
                Some((Global::Def(id), _)) => found.functions.push(id),
                _ => {}
            }
        }
        let g = &self.ev();
        found
            .functions
            .extend((0..g.env.def_count()).map(DefId).filter(|id| {
                let def = g.def(*id);
                let Some(made) = (found.types.iter()).find(|d| g.data(**d).span() == def.span())
                else {
                    return false;
                };
                let builds = def.computing_body().is_some_and(|body| {
                    (body.subterms()).any(|(sub, _)| matches!(sub, Term::Ctor(d, ..) if d == made))
                });
                builds && crate::search::Item::Def(*id).made_with_a_type(g)
            }));
        let mut answers = Vec::new();
        for ability in self.tables.abilities.iter() {
            for op in 0..ability.ops.len() {
                let params = g.data(ability.op_data).params().len();
                let answer = self.operation_answers(ability.res, ability.op_data, params, op);
                if let Ok(Some(answer)) = answer
                    && found.types.contains(&answer)
                {
                    found.operations.push((ability.op_data, op));
                    answers.push(answer);
                }
            }
        }
        found.types.retain(|d| !answers.contains(d));
        found
    }

    /// Whether the core or a library file declares the full name `path`,
    /// loaded or not.
    pub fn library_declares(&self, path: &str) -> bool {
        self.library_index()
            .is_some_and(|index| index.owner(path).is_some())
    }

    /// Whether the library declares something named `target` or under it: a
    /// declaration or a namespace, loaded or not.
    pub fn library_has(&self, target: &str) -> bool {
        self.library_index()
            .is_some_and(|index| index.names().any(|(name, _)| is_under(name, target)))
    }

    /// Whether `path` is a library definition's time function or is named after
    /// it (`Std.List.map.time`). One is made when something asks for it, which
    /// may be in another file than the definition.
    pub fn library_may_time(&self, path: &str) -> bool {
        let Some(index) = self.library_index() else {
            return false;
        };
        let ends = path.match_indices('.').map(|(at, _)| at);
        ends.chain([path.len()]).any(|end| {
            crate::time::owner_path(&path[..end])
                .is_some_and(|(owner, _)| index.owner(owner).is_some())
        })
    }

    /// The library's name that `path` is likely a misspelling of.
    pub fn nearest_library_name(&self, path: &str) -> Option<String> {
        let index = self.library_index()?;
        let names = index.names().map(|(name, _)| name.to_string());
        crate::project::nearest_theorem(names, path)
    }

    /// The full name of the library declaration written `name`, in full or
    /// without its `Std.`, with its file loaded: `None` if there's none.
    pub fn load_library_name(&mut self, name: &str) -> Result<Option<String>, Vec<Diagnostic>> {
        let Some(index) = self.library_index() else {
            return Ok(None);
        };
        for full in [name.to_string(), format!("Std.{name}")] {
            if let Some(f) = index.owner_of_path(&full) {
                self.load_libraries(&BTreeSet::from([f]))?;
                return Ok(Some(full));
            }
        }
        Ok(None)
    }

    /// Whether `auto` may try `arithmetic` in the first check now (the unit's
    /// setting; for tests).
    #[doc(hidden)]
    pub fn omega_for_auto(&self) -> bool {
        self.unit.omega_for_auto == AutoArithmetic::Yes
    }

    /// Whether `auto` may try `arithmetic`, noted as
    /// [`crate::reads::Ask::ArithmeticForAuto`]: the read that decides
    /// something while a component is elaborated.
    pub(crate) fn arithmetic_for_auto(&self) -> AutoArithmetic {
        let asked = self.unit.asked();
        crate::reads::note(
            || crate::reads::Ask::ArithmeticForAuto,
            || asked.arithmetic_for_auto_answer(),
        );
        asked.arithmetic_for_auto
    }

    /// The warnings the library's own files reported as they loaded. They
    /// aren't shown to programs: a test of the library itself reads them.
    pub fn library_warnings(&self) -> &[Diagnostic] {
        &self.library_warnings
    }

    /// The paths of the library files loaded so far, in the order they
    /// loaded.
    pub fn loaded_library_files(&self) -> Vec<String> {
        self.session.library.as_ref().map_or_else(Vec::new, |lib| {
            lib.order
                .iter()
                .map(|&f| lib.index.files[f].path.clone())
                .collect()
        })
    }

    /// The library files each library file names, by path: what loading it
    /// loads first.
    pub fn library_file_needs(&self) -> BTreeMap<String, Vec<String>> {
        let Some(index) = self.library_index() else {
            return BTreeMap::new();
        };
        let path = |f: usize| index.files[f].path.clone();
        (index.files.iter())
            .map(|file| {
                let needs = file.edges.iter().map(|&f| path(f)).collect();
                (file.path.clone(), needs)
            })
            .collect()
    }

    /// The library files in the reach of the module checked last
    /// (`set_library_reach`), by path: what it loads in a session of its
    /// own, whatever this one had loaded.
    #[doc(hidden)]
    pub fn library_files_in_reach(&self) -> BTreeSet<String> {
        match (&self.session.library, &self.unit.module.library_reach) {
            (Some(lib), Some(reach)) => (reach.iter())
                .map(|&f| lib.index.files[f].path.clone())
                .collect(),
            _ => BTreeSet::new(),
        }
    }

    /// Notes the library files a reference needs: the file that owns the
    /// library name it resolves to, and for dot notation the file of
    /// `T.field` where the receiver's written type is the data type `T`, or
    /// else (the type isn't known before checking) the field, which
    /// [`LibraryIndex::resolve_needs`] turns into files.
    ///
    /// A file is noted whether or not it is loaded already, so what a
    /// module needs doesn't depend on what loaded before it: the check
    /// cache keeps a namespace's needs and loads them when it replays the
    /// namespace in another run, where other files may be loaded (SW-255).
    /// Loading skips the files that are loaded.
    pub(crate) fn note_library_use(&self, index: &LibraryIndex, r: &Ref<'_>, needs: &mut Needs) {
        // `f.eq2` names `f`'s equations, which the library and the core
        // make on demand (`equations.rs`); read as a field of `f` too.
        let owner = match r {
            Ref::Name(n) => crate::equations::reserved_suffix(&n.text).map(|(o, _)| o),
            Ref::Dot(n, field, _)
                if field == "induct"
                    || crate::equations::is_equation_name(&format!("f.{field}")) =>
            {
                Some(n.text.as_str())
            }
            _ => None,
        };
        if let Some(owner) = owner
            && let Resolved::Found { key, rest, .. } = self.resolve(owner)
            && rest.is_empty()
        {
            needs.equations.insert(key.to_string());
        }
        let (n, mut fields) = match r {
            Ref::Name(n) => (n, Vec::new()),
            Ref::Dot(n, field, receiver) => {
                let namespace = receiver
                    .as_ref()
                    .and_then(|r| self.receiver_namespace(index, r));
                // `let p <- e` on a type other than `Option` and `Result`
                // (a `List`, say) reads it through the type's `Monad`
                // instance (`arrow_bind.rs`), which `Monad`'s file declares
                // for the library's types.
                if n.text == stitchwort_syntax::ast::BIND
                    && !namespace.as_deref().is_some_and(|ns| {
                        ns == format!("{}.Option", crate::scope::STD)
                            || ns == format!("{}.Result", crate::scope::STD)
                    })
                    && let Some(f) = index.owner(crate::construct_needs::also(
                        crate::construct_needs::Construct::Bind,
                    ))
                {
                    needs.files.insert(f);
                }
                if let Some(namespace) = namespace {
                    // The receiver's type is the data type `T`, whose dot
                    // calls mean `T.field` and nothing else.
                    if let Some(f) = index.owner(&format!("{namespace}.{field}"))
                        && f != 0
                    {
                        needs.files.insert(f);
                    }
                    return;
                }
                if matches!(receiver, Some(Receiver::Tail)) {
                    let entry = restricted_dot(field, &TAIL_NAMESPACES);
                    if !index.dot_targets_of(&entry).is_empty() {
                        needs.dots.insert(entry);
                    }
                    return;
                }
                (n, vec![field.clone()])
            }
        };
        let resolved = if fields.is_empty() {
            self.resolve(&n.text)
        } else {
            Resolved::Missing
        };
        // Names of one file: whichever is meant, it is there.
        if let Resolved::Ambiguous(keys, _) = &resolved {
            let mut files = keys.iter().map(|key| index.owner(key));
            if let Some(Some(f)) = files.next()
                && f != 0
                && files.all(|other| other == Some(f))
            {
                needs.files.insert(f);
            }
        }
        if let Resolved::Found {
            global, rest, key, ..
        } = resolved
        {
            match global {
                Global::Pending(at, _) => {
                    needs.files.insert(at.file);
                }
                // A library file's name that is loaded already (file 0
                // is the core).
                _ => {
                    if let Some(f) = index.owner(key).filter(|&f| f != 0) {
                        needs.files.insert(f);
                    }
                }
            }
            fields = rest;
        }
        for field in fields {
            if !index.dot_targets(&field).is_empty() {
                needs.dots.insert(field);
            }
        }
    }

    /// The key of the data type a dot call's receiver has, where the
    /// declarations say: its written type's head, or, for a dot call
    /// `r.f` itself, the head of the written result type of the library
    /// definition `T.f` (`T` the data type of `r`). That is what lets
    /// `text.toList.everyNth` name `List.everyNth`'s file alone, as
    /// `List.everyNth text.toList` does, not every file with an `everyNth`
    /// (whose speculative edges could close a cycle: SW-5897). Only for a
    /// definition whose declaration names the method in full (inside a
    /// namespace the key is that namespace and the name).
    fn receiver_namespace(&self, index: &LibraryIndex, receiver: &Receiver<'_>) -> Option<String> {
        // A chain `r.f.g` nests as long as it is written, so it is walked
        // in a loop: down to its head, then each call's result type back up.
        let mut calls = Vec::new();
        let mut at = receiver;
        let mut namespace = loop {
            match at {
                Receiver::Type(head) => break self.receiver_data_namespace(head)?,
                Receiver::List => break format!("{}.List", crate::scope::STD),
                Receiver::Dot(inner, field, applied) => {
                    calls.push((*field, *applied));
                    at = inner;
                }
                // A library function `f x y`: its declaration's written
                // result type, as for a method below. That includes a
                // function of the library file being checked, which the
                // index read the same way when it worked out the file's
                // edges: the two must agree on what a `let p <- e` needs
                // (`Construct::Bind`). A program's own definition is in
                // no library file, and is `module.rs`'s to read.
                Receiver::Call(name, applied) => {
                    let Resolved::Found { rest, key, .. } = self.resolve(&name.text) else {
                        return None;
                    };
                    if !rest.is_empty() {
                        return None;
                    }
                    let file = &index.files[index.owner(key)?];
                    let decl = file.module().decls.iter().find(|d| {
                        matches!(d, Decl::Signature { name, .. }
                            if key == name.text || key.ends_with(&format!(".{}", name.text)))
                    })?;
                    let head = crate::module::signature_result_head(decl, *applied)?;
                    break self
                        .scope
                        .without_noting(|| self.receiver_data_namespace(head))?;
                }
                Receiver::Field(..) | Receiver::Tail => return None,
            }
        };
        for (field, applied) in calls.into_iter().rev() {
            let key = format!("{namespace}.{field}");
            let file = &index.files[index.owner(&key)?];
            let decl = file.module().decls.iter().find(|d| {
                matches!(d, Decl::Signature { name, .. }
                    if key == name.text || key.ends_with(&format!(".{}", name.text)))
            })?;
            let head = crate::module::signature_result_head(decl, 1 + applied)?;
            // A name the library's declaration writes, not this file: looking
            // it up here uses none of the file's imports.
            namespace = self
                .scope
                .without_noting(|| self.receiver_data_namespace(head))?;
        }
        Some(namespace)
    }

    /// [`Self::data_namespace`] for a receiver's type, which may be a data
    /// type of the library file being checked: declared and not checked
    /// yet, where the index, working out the file's edges, saw its own
    /// entry for the type. The two must read a receiver the same way, or
    /// checking the file asks for a file its edges don't have (`Monad`'s,
    /// for `let p <- x.f` with `x` of the file's own type: SW-7976). A
    /// program's own types are in no library file, and `module.rs` reads
    /// them.
    fn receiver_data_namespace(&self, head: &stitchwort_syntax::ast::Name) -> Option<String> {
        if self.scope.loading.is_some()
            && let Resolved::Found {
                global: Global::Unchecked(item),
                rest,
                key,
                ..
            } = self.resolve(&head.text)
        {
            let item = self.unit.module.items.get(item)?;
            return (rest.is_empty() && item.kind == crate::module::Kind::Data && !item.synonym)
                .then(|| key.to_string());
        }
        self.data_namespace(head)
    }

    /// The key of the data type `head` names, loaded or not: the namespace
    /// a dot call on a value of that type looks in. `None` for anything
    /// else, a definition of a type say, which dot calls may unfold. Nor for
    /// a computation's type: where a field is wanted of one it is run, and
    /// the call is looked up on its result (SW-8778).
    pub(crate) fn data_namespace(&self, head: &stitchwort_syntax::ast::Name) -> Option<String> {
        match self.resolve(&head.text) {
            Resolved::Found {
                global: Global::Data(_) | Global::Pending(_, PendingKind::Data),
                rest,
                key,
                ..
            } if rest.is_empty() && !is_computation(key) => Some(key.to_string()),
            _ => None,
        }
    }

    /// Loads the module's library reach (`set_library_reach`, from these
    /// `needs`), in canonical order, and the equations its needs name.
    ///
    /// Not what the needs reach given what the session has loaded: a dot
    /// call `x.f` whose `T.f` lives outside the reach, with `T`'s file
    /// loaded by a namespace checked earlier that this one doesn't depend
    /// on, would load `T.f`'s file in a whole-project check and not in a
    /// check of the module alone (SW-6397). No value of the module's can
    /// have type `T` then, so the file could change no result; but what it
    /// declares (an ability, say) would be in the session's tables, and a
    /// read list that asks of them would hit in one order and miss in the
    /// other.
    pub(crate) fn load_reach(&mut self, needs: &Needs) -> Result<(), Vec<Diagnostic>> {
        let Some(lib) = &self.session.library else {
            return Ok(());
        };
        let Some(reach) = &self.unit.module.library_reach else {
            return self.load_needs(needs);
        };
        let roots: BTreeSet<usize> = (reach.iter().copied())
            .filter(|&f| !lib.is_ready(f))
            .collect();
        if !roots.is_empty() {
            self.load_libraries(&roots)?;
        }
        self.ensure_equations(&needs.equations).map_err(|d| vec![d])
    }

    /// Loads what an expression's references need (files, and the files
    /// its dot calls can reach given what will be loaded), and what those
    /// need, in canonical order. A module loads its reach instead
    /// ([`Elaborator::load_reach`]).
    pub(crate) fn load_needs(&mut self, needs: &Needs) -> Result<(), Vec<Diagnostic>> {
        let Some(lib) = &self.session.library else {
            return Ok(());
        };
        let roots = lib.index.resolve_needs(needs, &|f| lib.is_ready(f));
        if !roots.is_empty() {
            self.load_libraries(&roots)?;
        }
        // The equations it names, made on demand once their files load.
        self.ensure_equations(&needs.equations).map_err(|d| vec![d])
    }

    /// Sets the module's `library_reach` from its `needs`: those of the
    /// namespaces it depends on (their values can be the module's), and
    /// the files its needs ask for, with the files those need, its dot
    /// calls resolved against those and nothing else loaded. The same set
    /// however the module is reached, whatever else the session has
    /// loaded. A project namespace's is kept for the namespaces that depend
    /// on it. [`Elaborator::load_reach`] loads exactly this set.
    pub(crate) fn set_library_reach(&mut self, needs: &Needs) {
        let Some(lib) = &self.session.library else {
            self.unit.module.library_reach = None;
            self.unit.module.equation_reach = None;
            return;
        };
        let index = &lib.index;
        let mut theirs = BTreeSet::new();
        let mut equations = needs.equations.clone();
        for namespace in self.unit.module.closure.iter().flatten() {
            if let Some(reach) = self.session.library_reach.get(namespace) {
                theirs.extend(reach.iter().copied());
            }
            if let Some(reach) = self.session.equation_reach.get(namespace) {
                equations.extend(reach.iter().cloned());
            }
        }
        // A dot call reaches `T.f` when `T`'s file is in the module's own
        // reach or a dependency's: a value of `T` can come from either
        // (`a.f` with `a` from a namespace it imports), and from nowhere
        // else.
        let in_theirs = |f: usize| theirs.contains(&f);
        let roots = index.resolve_needs(needs, &in_theirs);
        let mut reach = index.closure(&roots, &in_theirs);
        reach.extend(theirs.iter().copied());
        // With a range and `arithmetic`'s library both there, `auto` may read
        // the one with the other, for which `Int`'s has a file of its own.
        if self.scope.loading.is_none()
            && let (Some(range), Some(lemmas)) = (
                index.owner(construct_needs::row(Construct::Range).refers_to[1]),
                index.owner(construct_needs::also(Construct::Range)),
            )
            && reach.contains(&range)
            && reaches_arithmetic(index, &reach)
        {
            reach.extend(index.closure(&BTreeSet::from([lemmas]), &|_| false));
        }
        for &f in &reach {
            equations.extend(index.files[f].equation_needs.iter().cloned());
        }
        let reach = Rc::new(reach);
        let equations = Rc::new(equations);
        if let Some(namespace) = &self.unit.module.namespace
            && !self.unit.loading_prelude
        {
            Rc::make_mut(&mut self.session.library_reach).insert(namespace.clone(), reach.clone());
            Rc::make_mut(&mut self.session.equation_reach)
                .insert(namespace.clone(), equations.clone());
        }
        self.unit.module.library_reach = Some(reach);
        self.unit.module.equation_reach = Some(equations);
    }

    /// Whether `auto` may try `arithmetic` in the module whose needs these
    /// are: at once if the files they name, with the files those need, declare
    /// everything the proofs `arithmetic` writes use; in a program's module
    /// whose reach ([`Self::set_library_reach`]) has them otherwise, where a
    /// first check failed. It depends on nothing that merely happens to be
    /// loaded, so `auto` proves the same things however the module is reached.
    pub(crate) fn arithmetic_reached(&self, needs: &Needs) -> AutoArithmetic {
        let Some(lib) = &self.session.library else {
            return AutoArithmetic::No;
        };
        let index = &lib.index;
        // A module that needs no files reaches none of omega's.
        if !needs.files.is_empty()
            && reaches_arithmetic(index, &index.closure(&needs.files, &|_| false))
        {
            return AutoArithmetic::Yes;
        }
        match &self.unit.module.library_reach {
            Some(reach) if self.scope.loading.is_none() && reaches_arithmetic(index, reach) => {
                AutoArithmetic::Further
            }
            _ => AutoArithmetic::No,
        }
    }

    /// Loads `needs` and what they need, in canonical order. One that has
    /// errors gives them each time it is asked for.
    pub(crate) fn load_libraries(
        &mut self,
        needs: &BTreeSet<usize>,
    ) -> Result<(), Vec<Diagnostic>> {
        let Some(lib) = &self.session.library else {
            return Ok(());
        };
        let index = lib.index.clone();
        let order = index
            .load_order(needs, &|f| lib.is_ready(f))
            .map_err(|cycle| vec![file_cycle(index.cycle_message(&cycle))])?;
        crate::library_wait::needs(&order);
        for f in order {
            // Between files, so that a host that stops (the server closing)
            // isn't kept waiting for the rest of a cold library; the file
            // that was loading has finished, so nothing partial is left.
            if (self.options.stop.as_ref())
                .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Relaxed))
            {
                return Err(vec![internal(
                    "loading the library was stopped".to_string(),
                )]);
            }
            self.load_library_file(f)?;
            crate::library_wait::ready(f);
        }
        Ok(())
    }

    /// The error for a library file that uses files that aren't loaded: a
    /// file being loaded (a cycle), or one the dependency analysis missed.
    pub(crate) fn unloaded_needs(&self, needs: &BTreeSet<usize>) -> Vec<Diagnostic> {
        let Some(lib) = &self.session.library else {
            return Vec::new();
        };
        let by = lib.stack.last().copied().unwrap_or(0);
        needs
            .iter()
            .filter(|&&f| lib.state[f] != LoadState::Loaded)
            .map(|&f| {
                if lib.state[f] == LoadState::Loading {
                    file_cycle(lib.index.cycle_message(&[by, f]))
                } else {
                    internal(format!(
                        "the library file `std/{}` uses `std/{}`, which isn't loaded",
                        lib.index.files[by].path, lib.index.files[f].path
                    ))
                    .with_note("the loader's reference analysis missed this use")
                }
            })
            .collect()
    }

    /// Whether every library file is loaded (also when the session has no
    /// library: there is nothing to load).
    pub fn all_libraries_loaded(&self) -> bool {
        self.session
            .library
            .as_ref()
            .is_none_or(|lib| (1..lib.index.files.len()).all(|f| lib.state[f] == LoadState::Loaded))
    }

    /// Loads every library file, in canonical order: the test-only "eager
    /// `Std`" mode.
    pub fn load_all_libraries(&mut self) -> Result<(), Vec<Diagnostic>> {
        let Some(lib) = &self.session.library else {
            return Ok(());
        };
        let all: BTreeSet<usize> = (1..lib.index.files.len()).collect();
        self.load_libraries(&all)
    }

    /// Loads those files of the module's reach that need none that has errors,
    /// after one that has stopped [`Elaborator::load_reach`]. Whether the module
    /// can then be checked in part: not where files that `arithmetic`'s proofs
    /// apply are lost, which `auto` may use anywhere.
    pub(crate) fn load_unbroken_reach(&mut self) -> bool {
        let (Some(lib), Some(reach)) = (&self.session.library, &self.unit.module.library_reach)
        else {
            return false;
        };
        let index = lib.index.clone();
        let reach = reach.clone();
        let Ok(order) = index.load_order(&reach, &|_| false) else {
            return false;
        };
        for f in order {
            if self.broken_library_file([f]).is_none() {
                // The errors of another that has some are told once the first
                // file is mended.
                let _ = self.load_libraries(&BTreeSet::from([f]));
            }
        }
        !(crate::omega::LIBRARY.iter())
            .filter_map(|name| index.owner(name))
            .any(|f| reach.contains(&f) && self.broken_library_file([f]).is_some())
    }

    /// Whether `needs`, given what is loaded, has a library file with errors, or
    /// one that needs such a file.
    pub(crate) fn needs_broken_file(&self, needs: &Needs) -> bool {
        let Some(lib) = &self.session.library else {
            return false;
        };
        let files = lib.index.resolve_needs(needs, &|_| false);
        self.broken_library_file(files).is_some()
    }

    /// The path of a library file that loaded with errors, among `files` and
    /// those they need.
    pub(crate) fn broken_library_file(
        &self,
        files: impl IntoIterator<Item = usize>,
    ) -> Option<&str> {
        let lib = self.session.library.as_ref()?;
        if lib.failed.is_empty() {
            return None;
        }
        let needed = lib.index.closure(&files.into_iter().collect(), &|_| false);
        let f = lib.failed.keys().find(|f| needed.contains(f))?;
        Some(&lib.index.files[*f].path)
    }

    /// The library files that declare what `imports` bring by name and that
    /// nobody has checked: not loaded, since nothing uses what they declare,
    /// and with no entry in the check cache, which has one only for a file
    /// without errors. By path. What `import N (..)` brings names no file.
    pub fn unchecked_imports(&self, imports: &[Import]) -> Vec<String> {
        let Some(lib) = &self.session.library else {
            return Vec::new();
        };
        let named: BTreeSet<usize> = (imports.iter())
            .flat_map(|import| {
                (import.items.iter()).map(|item| format!("{}.{}", import.path.text, item.name.text))
            })
            .filter_map(|name| {
                (lib.index.owner(&name)).or_else(|| lib.index.owner(&format!("Std.{name}")))
            })
            .filter(|&f| lib.state[f] == LoadState::NotLoaded && !self.library_file_kept(f))
            .collect();
        (named.into_iter())
            .map(|f| lib.index.files[f].path.clone())
            .collect()
    }

    /// How many library files there are besides the core, which every
    /// session loads as it starts.
    pub fn library_file_count(&self) -> usize {
        (self.session.library.as_ref()).map_or(0, |lib| lib.index.files.len().saturating_sub(1))
    }

    /// Loads library file `f` (from 1 to [`Self::library_file_count`]) and
    /// the files it needs.
    pub fn load_library_number(&mut self, f: usize) -> Result<(), Vec<Diagnostic>> {
        self.load_libraries(&BTreeSet::from([f]))
    }

    /// The library files a `check --std` target names, as indexes into the
    /// index: a path under `std/` (`Nat/Arith.sw`), a folder (`Nat`, every
    /// file below it), or a namespace spelled with dots
    /// (`Std.Nat.Arith`, `Nat.Arith`), which names the same file or folder.
    /// `Std` alone is every file. The core isn't one (it always loads).
    pub fn library_files_named(&self, target: &str) -> Result<Vec<usize>, Diagnostic> {
        let Some(lib) = &self.session.library else {
            return Ok(Vec::new());
        };
        let rest = target
            .strip_prefix("std/")
            .or_else(|| target.strip_prefix("Std."))
            .unwrap_or(target);
        let prefix = match rest.strip_suffix(".sw") {
            Some(file) => file.to_string(),
            None if rest == "Std" => String::new(),
            None => rest.replace('.', "/"),
        };
        let exact = format!("{prefix}.sw");
        let below = format!("{prefix}/");
        let found: Vec<usize> = (1..lib.index.files.len())
            .filter(|&f| {
                let path = &lib.index.files[f].path;
                prefix.is_empty() || *path == exact || path.starts_with(&below)
            })
            .collect();
        if found.is_empty() {
            return Err(Diagnostic::error(
                "E-STD-TARGET",
                format!("there's no standard library file or folder `{target}`"),
            )
            .with_note("name one as `Nat/Arith.sw`, `Nat` or `Std.Nat.Arith`"));
        }
        Ok(found)
    }

    /// Checks the library files `targets` name ([`Self::library_files_named`])
    /// and the files they need, bodies and all, in canonical order. The
    /// check cache answers for a file whose text and dependencies are
    /// unchanged. Returns the paths of the files named.
    pub fn check_library_targets(
        &mut self,
        targets: &[String],
    ) -> Result<Vec<String>, Vec<Diagnostic>> {
        let mut files = BTreeSet::new();
        for target in targets {
            files.extend(self.library_files_named(target).map_err(|d| vec![d])?);
        }
        self.load_libraries(&files)?;
        let Some(lib) = &self.session.library else {
            return Ok(Vec::new());
        };
        Ok(files
            .into_iter()
            .map(|f| lib.index.files[f].path.clone())
            .collect())
    }

    /// The paths of [`Self::library_files_named`], none if it names none.
    pub fn library_paths_named(&self, target: &str) -> Vec<String> {
        let Some(lib) = &self.session.library else {
            return Vec::new();
        };
        let files = self.library_files_named(target).unwrap_or_default();
        (files.into_iter())
            .map(|f| lib.index.files[f].path.clone())
            .collect()
    }

    /// The library files not loaded here that declare one of `names` (each
    /// in full or without its `Std.`) and need one of the files `used` (paths under `std/`), or all that
    /// declare one if `used` is `None`: what an edit of those files, or of
    /// the core, may have changed.
    pub fn library_files_declaring(&self, names: &[&str], used: Option<&[String]>) -> Vec<String> {
        let Some(lib) = &self.session.library else {
            return Vec::new();
        };
        let index = &lib.index;
        let declaring: BTreeSet<usize> = (names.iter())
            .filter_map(|name| (index.owner(name)).or_else(|| index.owner(&format!("Std.{name}"))))
            .filter(|&f| f != 0 && lib.state[f] != LoadState::Loaded)
            .collect();
        let needs_used = |f: usize| {
            used.is_none_or(|used| {
                (index.closure(&BTreeSet::from([f]), &|_| false).iter())
                    .any(|&needed| used.contains(&index.files[needed].path))
            })
        };
        (declaring.into_iter())
            .filter(|&f| needs_used(f))
            .map(|f| index.files[f].path.clone())
            .collect()
    }

    /// [`Self::check_library_targets`], with the `test`s of the files named
    /// checked too (not run): what `check --std` does, so that a file it
    /// passes has tests `test --std` can run. The files they need come from
    /// the check cache as usual; the files named, and any file that needs
    /// one of them, are checked afresh, since the cache keeps a file
    /// without its tests.
    pub fn check_library_targets_with_tests(
        &mut self,
        targets: &[String],
    ) -> Result<Vec<String>, Vec<Diagnostic>> {
        let mut files = BTreeSet::new();
        for target in targets {
            files.extend(self.library_files_named(target).map_err(|d| vec![d])?);
        }
        if let Some(lib) = &mut self.session.library {
            let index = lib.index.clone();
            lib.uncached = (1..index.files.len())
                .filter(|&f| {
                    !index
                        .closure(&BTreeSet::from([f]), &|_| false)
                        .is_disjoint(&files)
                })
                .collect();
            lib.with_tests = files;
        }
        self.check_library_targets(targets)
    }

    /// Whether the `test`s of the library file loading now are checked
    /// though the session isn't the library test target's.
    pub(crate) fn loading_with_tests(&self) -> bool {
        match (&self.session.library, self.scope.loading) {
            (Some(lib), Some(f)) => lib.with_tests.contains(&f),
            _ => false,
        }
    }

    /// Whether library file `f` is kept out of the check cache
    /// ([`LibraryState::uncached`]).
    pub(crate) fn library_file_uncached(&self, f: usize) -> bool {
        (self.session.library.as_ref()).is_some_and(|lib| lib.uncached.contains(&f))
    }

    /// Loads every library file but those in `skip` (paths under `std/`,
    /// `Float/Theory.sw`) and those that need one of them, in canonical
    /// order. The files left out load when something needs them, as in a
    /// lazy session.
    pub fn load_libraries_except(
        &mut self,
        skip: &BTreeSet<String>,
    ) -> Result<(), Vec<Diagnostic>> {
        self.load_libraries(&self.library_files_except(skip))
    }

    /// The files [`Self::load_libraries_except`] loads.
    fn library_files_except(&self, skip: &BTreeSet<String>) -> BTreeSet<usize> {
        let Some(lib) = &self.session.library else {
            return BTreeSet::new();
        };
        let index = &lib.index;
        let skipped: BTreeSet<usize> = (1..index.files.len())
            .filter(|&f| skip.contains(&index.files[f].path))
            .collect();
        (1..index.files.len())
            .filter(|&f| (index.closure(&BTreeSet::from([f]), &|_| false)).is_disjoint(&skipped))
            .collect()
    }

    /// What [`Self::load_libraries_except`] has yet to load, in the order it
    /// would: for a host that loads them one at a time
    /// ([`Self::load_library_number`]).
    pub fn library_files_left(&self, skip: &BTreeSet<String>) -> Vec<usize> {
        let Some(lib) = &self.session.library else {
            return Vec::new();
        };
        let wanted = self.library_files_except(skip);
        (lib.index)
            .load_order(&wanted, &|f| lib.state[f] == LoadState::Loaded)
            .unwrap_or_else(|_| wanted.into_iter().collect())
    }

    /// Loads every library file that checks under this session's limits,
    /// in canonical order, and returns the paths of those that don't and of
    /// those that need one that doesn't: what
    /// [`Elaborator::load_libraries_except`] should leave out for a session
    /// like this one. For a host that checks the library once ahead of time
    /// into a check cache it ships (the playground's).
    pub fn load_libraries_that_check(&mut self) -> BTreeSet<String> {
        let Some(lib) = &self.session.library else {
            return BTreeSet::new();
        };
        let index = lib.index.clone();
        let all: BTreeSet<usize> = (1..index.files.len()).collect();
        let Ok(order) = index.load_order(&all, &|_| false) else {
            return all.iter().map(|&f| index.files[f].path.clone()).collect();
        };
        let mut left_out = BTreeSet::new();
        for f in order {
            // A file that failed stays loaded as far as it got: one that
            // needs it would load on top of that.
            let needs = index.closure(&BTreeSet::from([f]), &|_| false);
            if !needs.is_disjoint(&left_out) || self.load_libraries(&BTreeSet::from([f])).is_err() {
                left_out.insert(f);
            }
        }
        left_out
            .into_iter()
            .map(|f| index.files[f].path.clone())
            .collect()
    }

    /// Loads the files an expression typed in needs (`eval`, the REPL).
    pub fn prepare_expr(&mut self, expr: &Expr) -> Result<(), Diagnostic> {
        let Some(lib) = &self.session.library else {
            return Ok(());
        };
        let index = lib.index.clone();
        let mut needs = Needs::default();
        for r in expr_refs(expr) {
            self.note_library_use(&index, &r, &mut needs);
        }
        self.load_needs(&needs).map_err(|mut ds| ds.swap_remove(0))
    }

    /// Loads the file of `Std.Fail.testOutcome`, which a test that performs
    /// abilities is checked through (`test_outcome_call`). No source
    /// reference names it, and which tests need it is known only once
    /// checking one as a plain `Bool` has failed, so it loads then.
    pub(crate) fn load_test_outcome(&mut self) -> Result<(), Diagnostic> {
        let Some(lib) = &self.session.library else {
            return Ok(());
        };
        let Some(f) = lib.index.owner(crate::TEST_OUTCOME) else {
            return Ok(());
        };
        self.load_libraries(&BTreeSet::from([f]))
            .map_err(|mut ds| ds.swap_remove(0))
    }

    /// Checks one library file, as the prelude is checked, in the middle of
    /// whatever else is being elaborated.
    fn load_library_file(&mut self, f: usize) -> Result<(), Vec<Diagnostic>> {
        let lib = self
            .session
            .library
            .as_mut()
            .expect("a library is installed");
        let index = lib.index.clone();
        match lib.state[f] {
            LoadState::Loaded => return lib.failed.get(&f).cloned().map_or(Ok(()), Err),
            LoadState::Loading => {
                let by = lib.stack.last().copied().unwrap_or(f);
                return Err(vec![file_cycle(index.cycle_message(&[by, f]))]);
            }
            LoadState::NotLoaded => {}
        }
        // A project namespace's files load for its needs before its first
        // component, so no component's read list sees one load. One that
        // did would leave the file's declarations off its list as its own
        // output, and answer their names as before it loaded: to the read
        // recorder it is a scan, whose answer covers the files in reach.
        crate::reads::note_scan();
        // A unit of its own, whether it is elaborated or replayed, for what
        // loading it does outside the file's own elaboration: replaying its
        // entry, dropping the index's entries it didn't declare. So none of
        // it is the write-set of the unit it loads in (§4.8.3), as it isn't
        // the entry's of a namespace it loads inside.
        let outer = self.session.owners.enter(self.ids());
        self.unit_changed();
        // The library is checked under at least the default resource limits:
        // a program's small limit bounds what the program asks for, not the
        // library declarations it happens to need, which would report
        // errors in the library (SW-3711). `stack` stays the session's, as
        // it depends on the thread.
        let user_limits = self.options.limits;
        self.options.limits = user_limits.at_least_default_resources();
        let nav = if self.present.library_unnavigated {
            self.present.nav.take()
        } else {
            None
        };
        let loaded = self.load_library_file_in_unit(f);
        if nav.is_some() {
            self.present.nav = nav;
        }
        self.options.limits = user_limits;
        self.session.owners.leave(self.ids(), outer);
        self.unit_changed();
        loaded
    }

    /// [`Self::load_library_file`], once it is known to load, in the unit
    /// of its own that it begins.
    fn load_library_file_in_unit(&mut self, f: usize) -> Result<(), Vec<Diagnostic>> {
        let lib = self
            .session
            .library
            .as_mut()
            .expect("a library is installed");
        let index = lib.index.clone();
        let file = &index.files[f];
        // The equations of other files it names, before its entry is
        // looked up or written, so they are never part of it.
        let _ = self.ensure_equations(&file.equation_needs);
        // From the check cache, if it has the file (`cache`).
        let cached = self.cache_lookup(f);
        let timed = cached.is_some() && crate::timings::enabled();
        let frame = timed.then(|| crate::timings::begin(&self.ev()));
        let hit = match &cached {
            Some((unit, key)) => self.load_from_cache(f, unit, key),
            None => false,
        };
        if let Some(frame) = frame {
            // A miss is timed again below, as an ordinary load.
            let label = format!(
                "std/{} ({})",
                file.path,
                if hit { "cached" } else { "cache miss" }
            );
            crate::timings::end(frame, &self.ev(), label);
        }
        if hit {
            let lib = self
                .session
                .library
                .as_mut()
                .expect("a library is installed");
            lib.state[f] = LoadState::Loaded;
            lib.order.push(f);
            self.drop_unconfirmed(f);
            return Ok(());
        }
        if self.options.replay_only {
            let path = format!("std/{}", file.path);
            return Err(vec![self.hold(&path)]);
        }
        crate::library_wait::from_source();
        let before = cached.as_ref().map(|_| self.cache_before());
        let defs_before = self.kernel.env.def_count();
        let lib = self
            .session
            .library
            .as_mut()
            .expect("a library is installed");
        lib.state[f] = LoadState::Loading;
        lib.stack.push(f);
        let outer_from = lib.elaborating_from.replace(defs_before);
        let outer_asked = std::mem::take(&mut lib.times_asked);
        let saved = self.enter_nested_unit();
        self.scope.loading = Some(f);
        let name = format!("std/{}", file.path);
        let unit = SourceUnit {
            file: Some(file.id),
            name: &name,
            module: file.module(),
        };
        let mut diagnostics = self.elaborate_namespace(None, &[unit], None);
        if !file.parse_errors.is_empty() {
            // One is among them where the rest of the file uses a name it lost.
            diagnostics.retain(|d| !file.parse_errors.contains(d));
            diagnostics = crate::with_syntax_errors(file.parse_errors.clone(), diagnostics);
        }
        crate::keep_written_arrows(&mut diagnostics, |id| {
            (id == file.id).then_some(file.text.as_str())
        });
        // Programs don't see the library's warnings, but a test of the
        // library itself must (`library_warnings`).
        let lints_too = self.options.library_lints;
        self.library_warnings.extend(
            diagnostics
                .iter()
                .filter(|d| {
                    d.severity == Severity::Warning
                        || (lints_too && crate::lint::by_code(d.code).is_some())
                })
                .cloned(),
        );
        self.scope.loading = None;
        self.leave_nested_unit(saved);
        let lib = self
            .session
            .library
            .as_mut()
            .expect("a library is installed");
        lib.stack.pop();
        lib.elaborating_from = outer_from;
        lib.state[f] = LoadState::Loaded;
        lib.order.push(f);
        // A library file with an open goal (`?`) doesn't check either, nor
        // one with a redundant arm, nor one with a line that does nothing. A
        // lint or a broken doc link is only a warning: `check --std` reports
        // it, and `warning_pins.tsv` keeps new ones out, but it doesn't take
        // the library down for every program.
        let ok = !diagnostics.iter().any(|d| {
            matches!(d.severity, Severity::Error | Severity::Goal)
                || d.code == crate::redundant::CODE
                || d.code == crate::no_effect::CODE
        });
        // A file with a broken doc link, or (when the library is linted, as
        // by `check --std`) any warning or hint, is for its author, so it
        // isn't cached: every `check --std` of it says so again. Other
        // sessions keep caching files whose pinned lints they never show.
        let clean = ok
            && self.broken_library_file([f]).is_none()
            && !diagnostics.iter().any(|d| d.code == crate::doc_links::CODE)
            && !(self.options.library_lints && !diagnostics.is_empty());
        if let (Some(before), Some((unit, key))) = (before, &cached) {
            self.cache_after(f, before, clean, unit, key);
        }
        if let Some(lib) = &mut self.session.library {
            lib.times_asked = outer_asked;
        }
        if !ok {
            // Running out of resources isn't a bug in the file: it's the
            // answer for the program that needed it, as for the core.
            // Nor is a syntax error in a library file being edited.
            if !diagnostics.iter().any(crate::undo::fatal) && file.parse_errors.is_empty() {
                let broken = broken(format!(
                    "the library file `{name}` doesn't check: fix it in the standard library's \
                     source"
                ));
                diagnostics.insert(0, broken);
            }
            if let Some(lib) = &mut self.session.library {
                lib.failed.insert(f, diagnostics.clone());
            }
            return Err(diagnostics);
        }
        self.drop_unconfirmed(f);
        Ok(())
    }

    /// Runs `run` in the scope of library file `f` (the core for 0), loaded
    /// already: as while it loaded, its own imports and the library's
    /// names, whatever module is being checked (or none). For what is made
    /// from a file's source after it loads, the equations made on demand,
    /// so they come out the same whoever asks (SW-1068).
    pub(crate) fn in_library_file<T>(&mut self, f: usize, run: impl FnOnce(&mut Self) -> T) -> T {
        // The file loading is in its own scope already (its own proofs
        // naming its equations), with its later declarations unchecked.
        if self.scope.loading == Some(f) {
            let saved = std::mem::replace(&mut self.unit.module_path, "Std".into());
            let result = run(self);
            self.unit.module_path = saved;
            return result;
        }
        let lib = self
            .session
            .library
            .as_ref()
            .expect("a library is installed");
        let index = lib.index.clone();
        let file = &index.files[f];
        // The core loaded before the library's names were there.
        let core_only = (f == 0).then_some(scope::CoreExtent {
            fresh: self.kernel.env.def_count(),
            ..lib.core
        });
        let saved = self.enter_nested_unit();
        self.unit.module = ModuleState {
            files: vec![crate::module::FileInfo {
                id: Some(file.id),
                name: format!("std/{}", file.path),
                unparsed_imports: Vec::new(),
            }],
            file: Some(0),
            ..ModuleState::default()
        };
        // Errors were reported when the file loaded, and its imports aren't
        // the program's to navigate. (Only here: `clear_metas` flushes what
        // navigation has pending, which needs it in place.)
        let nav = self.present.nav.take();
        let mut errors = Vec::new();
        self.add_imports(&file.module().imports, false, &mut errors);
        self.add_imports(&file.module().imports, true, &mut errors);
        self.present.nav = nav;
        let saved_core_only = std::mem::replace(&mut self.scope.core_only, core_only);
        // Glued as while the file loaded (the library always is), not as the
        // caller's switch happens to be, so the result is the same whoever
        // asks.
        let was = self.kernel.machine.glue.replace(self.gluing());
        let result = run(self);
        self.kernel.machine.glue.set(was);
        self.scope.core_only = saved_core_only;
        self.leave_nested_unit(saved);
        result
    }

    /// Sets the unit being elaborated aside for a library file's, until
    /// [`Self::leave_nested_unit`].
    fn enter_nested_unit(&mut self) -> Outer {
        let inner = self.unit.nested();
        let outer = Outer {
            unit: std::mem::replace(&mut self.unit, inner),
            imports: self.scope.take_imports(),
            lambda_warnings: self.attempt.lambda_warnings.take(),
            unit_id: self.session.owners.enter(self.ids()),
            project_questions: self.session.project.pause(),
        };
        self.unit_changed();
        outer
    }

    /// Back to the unit [`Self::enter_nested_unit`] set aside.
    fn leave_nested_unit(&mut self, outer: Outer) {
        let Outer {
            unit,
            imports,
            lambda_warnings,
            unit_id,
            project_questions,
        } = outer;
        self.session.project.resume(project_questions);
        self.session.owners.leave(self.ids(), unit_id);
        self.unit_changed();
        self.unit.leave(unit);
        self.scope.restore_imports(imports);
        self.attempt.lambda_warnings.replace(lambda_warnings);
    }

    /// Removes the index's entries for file `f` that loading it didn't
    /// declare: candidate shared-field accessors that aren't shared (their
    /// fields' types differ, say), so `T.f` is then unknown, as it would be
    /// with every file loaded (docs/proposals/variant-fields.md §12.1).
    fn drop_unconfirmed(&mut self, f: usize) {
        (self.scope).remove_where(|g| matches!(g, Global::Pending(at, _) if at.file == f));
    }

    /// The error for a reference to a name whose library file isn't
    /// loaded. Usually the files form a cycle: the file is loading, or it
    /// needs the one that is. A dot call to such a file is no edge of the
    /// index (`LibraryIndex::build`), since most such targets aren't what the
    /// call means, so the load order doesn't find this cycle. Otherwise the
    /// dependency analysis missed the reference.
    pub(crate) fn unloaded(
        &self,
        name: &stitchwort_syntax::ast::Name,
        PendingAt { file, .. }: PendingAt,
    ) -> Diagnostic {
        let Some(lib) = &self.session.library else {
            return internal(format!(
                "`{}` is in a library file that isn't loaded",
                name.text
            ));
        };
        let path = format!("std/{}", lib.index.files[file].path);
        let by = lib.stack.last().copied();
        let cycle = if lib.state[file] == LoadState::Loading {
            Some(vec![by.unwrap_or(file), file])
        } else {
            by.and_then(|by| {
                let mut back = lib.index.path_between(file, by)?;
                back.rotate_right(1);
                Some(back)
            })
        };
        if let Some(cycle) = cycle {
            return file_cycle(lib.index.cycle_message(&cycle))
                .with_label(name.span, format!("`{}` is in `{path}`", name.text));
        }
        internal(format!(
            "`{}` is in the library file `{path}`, which isn't loaded",
            name.text
        ))
        .with_label(name.span, "used here")
        .with_note("the loader's reference analysis missed this use: a bug in the compiler")
    }
}

/// Whether `key` is that of the data type of computations. By name, as the
/// index is built before any type is declared.
fn is_computation(key: &str) -> bool {
    key.strip_prefix(crate::scope::STD)
        .and_then(|rest| rest.strip_prefix('.'))
        == Some(stitchwort_core::registry::Builtin::Comp.name())
}

/// Why the library's index couldn't be built. It has no source map to
/// render a diagnostic against (the index is built before one exists), so
/// it carries the code and message, which [`IndexError::into_diagnostic`]
/// turns into the diagnostic a session that can't start reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexError {
    /// `E-DUPLICATE` for a name declared twice, `E-STD-BROKEN` for any
    /// other fault in the library's source.
    pub code: &'static str,
    /// The message as the code's diagnostic says it, without the
    /// "the standard library:" lead an `E-STD-BROKEN` one is given.
    pub message: String,
}

impl IndexError {
    fn duplicate(message: String) -> Self {
        IndexError {
            code: "E-DUPLICATE",
            message,
        }
    }

    fn broken(message: String) -> Self {
        IndexError {
            code: "E-STD-BROKEN",
            message,
        }
    }

    /// The error as a diagnostic.
    pub fn into_diagnostic(self) -> Diagnostic {
        match self.code {
            "E-STD-BROKEN" => {
                Diagnostic::error(self.code, format!("the standard library: {}", self.message))
            }
            code => Diagnostic::error(code, self.message),
        }
    }
}

impl std::fmt::Display for IndexError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for IndexError {}

/// Two library files that need each other, which no load order satisfies: a
/// fault in the library's source, as a cycle between a project's namespaces
/// is in the project's.
fn file_cycle(message: String) -> Diagnostic {
    Diagnostic::error("E-NAMESPACE-CYCLE", message)
        .with_note("move what both need into one library file, or into a third that both use")
}

/// A library file that doesn't check: an ordinary error in the library's
/// source, which its author fixes there; the diagnostics that follow say
/// where.
fn broken(message: String) -> Diagnostic {
    Diagnostic::error("E-STD-BROKEN", message)
        .with_note("this is a fault in the standard library's source, not in your program")
}

/// An internal error: the library is malformed, or the loader has a bug.
fn internal(message: String) -> Diagnostic {
    Diagnostic::error("E-INTERNAL", format!("internal error: {message}"))
        .with_note("this is a bug in the compiler's standard library, not in your program")
}

/// Whether the files `reach` declare everything the proofs `arithmetic` writes
/// use.
fn reaches_arithmetic(index: &LibraryIndex, reach: &BTreeSet<usize>) -> bool {
    let mut files = (crate::omega::LIBRARY.iter())
        .filter_map(|name| index.owner(name).filter(|&f| f != 0))
        .peekable();
    files.peek().is_some() && files.all(|f| reach.contains(&f))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A list pattern's tail is a `List` or a `Vec`: its dot calls link only
    /// those namespaces' methods of the name, not `Text.count`'s.
    #[test]
    fn a_restricted_dot_targets_only_its_namespaces() {
        let index = LibraryIndex::standard(stitchwort_syntax::DEFAULT_STACK)
            .expect("the standard library's index");
        let plain = index.dot_targets("count");
        let restricted = index.dot_targets_of(&restricted_dot("count", &TAIL_NAMESPACES));
        let file = |key: &str| index.owner(key).expect("a method");
        let (list, vec, text) = (
            file("Std.List.count"),
            file("Std.Vec.count"),
            file("Std.Text.count"),
        );
        assert!(plain.iter().any(|t| t.file == text));
        let mut files: Vec<usize> = restricted.iter().map(|t| t.file).collect();
        files.sort_unstable();
        let mut expected = vec![list, vec];
        expected.sort_unstable();
        assert_eq!(files, expected);
        assert!(restricted.iter().all(|t| plain.contains(t)));
        // A method of neither: no edge at all.
        assert!(
            index
                .dot_targets_of(&restricted_dot("trim", &TAIL_NAMESPACES))
                .is_empty()
        );
    }

    /// A library function's spec `fSpec` (`let_facts.rs`), a theorem in
    /// `Effect.Always`, is in the same
    /// file as `f`. A `let` of a call of `f` looks the spec up by name, and
    /// a library file loads only when something names it, so a spec in
    /// another file would give the fact only to programs that happened to
    /// load that file too.
    #[test]
    fn library_specs_are_in_their_functions_files() {
        let index = LibraryIndex::standard(stitchwort_syntax::DEFAULT_STACK)
            .expect("the standard library's index");
        let mut specs = 0;
        let mut apart = Vec::new();
        for (file, indexed) in index.files.iter().enumerate() {
            for name in &indexed.names {
                let Some(f) = name.key.strip_suffix("Spec") else {
                    continue;
                };
                let Some(owner) = index.owner(f) else {
                    continue;
                };
                // Only a statement in `Effect.Always` is a spec a `let`
                // reads; `Set.popMinSpec` is an equation.
                let statement = (indexed.text.get(name.span.end as usize..)).unwrap_or_default();
                let statement = statement.split(":=").next().unwrap_or_default();
                if !statement.contains("Always") {
                    continue;
                }
                specs += 1;
                if owner != file {
                    apart.push(format!(
                        "`{}` is in {}, `{f}` in {}",
                        name.key, indexed.path, index.files[owner].path
                    ));
                }
            }
        }
        assert!(specs >= 6, "only {specs} specs found: the search is wrong");
        assert!(apart.is_empty(), "{}", apart.join("\n"));
    }

    /// The arity a library name is written with tells apart the two `print`s
    /// a bare `print` could mean: `IO.print` takes the text, `Std.Doc.print`
    /// a document and a width (SW-3978).
    #[test]
    fn arity_reads_the_written_type() {
        let index = LibraryIndex::standard(stitchwort_syntax::DEFAULT_STACK)
            .expect("the standard library's index");
        assert_eq!(index.explicit_arity("Std.IO.print"), Some(1));
        assert_eq!(index.explicit_arity("Std.Doc.print"), Some(2));
        assert_eq!(index.explicit_arity("Std.Float.abs"), Some(1));
        assert_eq!(index.explicit_arity("Std.Int.abs"), Some(1));
        // A constructor has no written type in the name index.
        assert_eq!(index.explicit_arity("Std.List.Nil"), None);
    }

    /// The library's index with `probe` added at the end of `Rat/Rat.sw`, and
    /// what loading that file reports (SW-6264).
    fn load_rat_with(probe: &str) -> Result<Vec<usize>, String> {
        let rat = crate::library_files()
            .iter()
            .find(|(path, _)| *path == "Rat/Rat.sw")
            .expect("Rat/Rat.sw")
            .1;
        let text = format!("{rat}\n{probe}\n");
        let files: Vec<(&str, &str)> = crate::library_files()
            .iter()
            .map(|&(path, t)| {
                (
                    path,
                    if path == "Rat/Rat.sw" {
                        text.as_str()
                    } else {
                        t
                    },
                )
            })
            .collect();
        let index = LibraryIndex::build(crate::prelude(), &files, stitchwort_syntax::DEFAULT_STACK)
            .expect("the index");
        let rat = index.owner("Std.Rat").expect("Std.Rat's file");
        index
            .load_order(&BTreeSet::from([rat]), &|_| false)
            .map_err(|cycle| index.cycle_message(&cycle))
    }

    /// A decimal in `Rat.sw` makes a cycle with `Float.sw` (a decimal may be
    /// either), and the error names the literal and where it is; one written
    /// straight at `Rat` needs `Float` for nothing.
    #[test]
    fn a_decimal_cycle_names_the_literal() {
        let message = load_rat_with("test \"probe\" := 0.25 == 0.25").unwrap_err();
        assert!(message.contains("need each other"), "{message}");
        assert!(
            message.contains("the decimal literal `0.25` in `test \"probe\""),
            "{message}"
        );
        assert!(load_rat_with("test \"probe\" := (0.25: Rat) == Rat.fraction 1 4").is_ok());
    }
}
