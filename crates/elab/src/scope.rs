//! Names (docs/proposals/namespaces.md §4): what a name written in a
//! program means.
//!
//! Every declaration has a **key**, its full name: `Std.List.length` for the
//! library's (the prelude's root is `Std`), and the path from the program's
//! root for a program's own (`area`, `Geometry.Shape.area`). A type or
//! ability owns the namespace of the same name, which holds its
//! constructors or operations, and anything declared in it.
//!
//! A short name is looked up at five levels, and the first level where it's
//! found decides (§4.4): local variables (the caller's), then the module's
//! own top-level declarations, then the file's imports by name, then what its
//! `import N (..)` bring, then the default set: what `Std` declares at its
//! root. Constructors and operations come with their
//! type or ability, at the same level, but only while that binding of their
//! type is the one visible. Two different things at one level are
//! ambiguous, which is an error only where the name is used.
//!
//! A qualified name `A.b.c` resolves `A` the same way, or as a namespace (the
//! program's, then the library's), and looks the rest up inside it. `Std.…`
//! always means the library.

use std::collections::{BTreeMap, BTreeSet};

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::pretty::{Declaration, NameScope};
use stitchwort_core::{DataId, DefId};
use stitchwort_syntax::ast::{self, Import};
use stitchwort_syntax::{Diagnostic, Span};

use crate::library::BodyRole;
use crate::reads::{self, Ask};
use crate::state::{Logged, LoggedSet, Logs, Parts};
use crate::{Elaborator, Global, Result, error};

/// The library's root.
pub const STD: &str = "Std";

/// Default names that are aliases of declarations in namespaces: the alias's
/// path under `Std`, and its target's (§4.6).
pub const ALIASES: &[(&str, &str)] = &[("not", "Bool.not")];

/// The prelude: the library's root names a program sees without an import
/// (docs/proposals/prelude-slim.md §3, D266). The types built-in syntax
/// needs, `Option`, the interfaces behind operators and `deriving`, `IO`,
/// and the alias `not`. A prelude type's own declaration comes with it
/// (constructors, record fields, an ability's operations, an interface's
/// methods); the rest of its namespace (`List.map`, `Nat.addComm`) needs
/// `import Std (List)` (D260). Dot notation needs no import (D261).
pub const PRELUDE: &[&str] = &[
    "Nat",
    "Int",
    "Bool",
    "Char",
    "Text",
    "List",
    "Pair",
    "Unit",
    "Void",
    "Not",
    "And",
    "Or",
    "Exists",
    "Decidable",
    "Option",
    "Result",
    "Ordering",
    "DecEq",
    "Ord",
    "Add",
    "Sub",
    "Neg",
    "Mul",
    "Show",
    "Finite",
    "ToList",
    "IO",
    "not",
];

/// The note that `written` means `key` here and hides `hidden`.
pub(crate) fn hides_text(written: &str, key: &str, hidden: &[(Level, &str)]) -> String {
    let list: Vec<String> = hidden
        .iter()
        .map(|(via, other)| match via {
            Level::Import => format!("`{}` (imported by name)", display(other)),
            Level::Wildcard => format!("`{}` (from an `import … (..)`)", display(other)),
            // Written in full, since its short name is the hiding one.
            _ => format!("the default `{other}`"),
        })
        .collect();
    let list = list.join(" and ");
    // An own definition at the file's top level: its full name is the short
    // one, so `x` here means `x` would say nothing.
    let meant = match display(key) {
        shown if shown == written => format!("this file's `{written}`"),
        shown => format!("`{shown}`"),
    };
    format!("`{written}` here means {meant}, which hides {list}; write the full name for the other")
}

/// What a short name means, its level, and the meanings it hides ([`Elaborator::hidden_meanings`]).
pub(crate) type HiddenMeanings = (String, Level, Vec<(String, Level)>);

/// Which level a name was found at.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    /// Written in full, or with a qualifier.
    Qualified,
    /// The module's own top-level declarations.
    Module,
    /// This file's `import N (a, b)`.
    Import,
    /// This file's `import N (..)`.
    Wildcard,
    Default,
}

/// What a written name means. Looking a name up allocates nothing unless
/// it's qualified, ambiguous or followed by field accesses.
/// Before a declaration's key, a name that means exactly that declaration,
/// whatever is in scope: the compiler writes one into code it generates at
/// a use site, where the declaration's own name may mean something else.
/// No one can write it (`%` isn't in names).
pub(crate) const EXACT_KEY: &str = "%key:";

pub enum Resolved<'a> {
    Found {
        global: Global,
        span: Span,
        key: &'a str,
        level: Level,
        /// Components after the longest prefix that names a declaration:
        /// field accesses on it (`Origin.x`).
        rest: Vec<String>,
    },
    /// Two or more different things at the same level: their keys, and
    /// the level.
    Ambiguous(Vec<String>, Level),
    Missing,
}

/// How to add `f` to the type `key` of namespace `owner`, where its short
/// name `ty` starts a namespace of the project, which `ty.f` would mean.
fn renamed_extension(key: &str, owner: &str, ty: &str, f: &str) -> String {
    format!(
        "`{ty}.{f}` means the namespace `{ty}` even where the type is imported: to add `{f}` to \
         the type `{key}`, import it under another name, `import {owner} ({ty} as {ty}Type)`, and \
         write `{ty}Type.{f}`"
    )
}

/// Positions in the logs of the scope's tables keyed by name
/// ([`Scope::names_at`]).
#[derive(Clone, Copy)]
pub(crate) struct NamesAt {
    entries: usize,
    followers: usize,
    namespaces: usize,
    members: usize,
    std_root: usize,
    extensions: usize,
    extended: usize,
}

/// The names the program sees, and the library's.
///
/// The tables that outlive a module are [`Logged`]: a rewind's
/// checkpoint puts them back from their logs (`crate::rewind`; the
/// scope's [`Logs`]), and every write goes through their methods
/// (docs/proposals/elaborator-state.md §4.8.5). The current module's
/// imports, and the flags of a load, are copied by a mark ([`Mark`]).
#[derive(Default)]
pub struct Scope {
    /// Every declaration, by key.
    entries: Logged<String, (Global, Span)>,
    /// Constructors and operations, which are visible by their short names
    /// wherever their type's or ability's short name is: by short name.
    followers: Logged<String, Vec<String>>,
    /// Every proper prefix of a key: the namespaces.
    namespaces: LoggedSet<String>,
    /// Each file of the current module's imports: short name to keys.
    imports: Vec<HashMap<String, Vec<(String, Span)>>>,
    /// Each file's imported qualifiers: an item that is a namespace and
    /// not a declaration (`import Shop (Spec)`, `import Std (Eq)`), by its
    /// short name, to the namespaces' keys. Such an item brings none of the
    /// namespace's names: `Spec.total` means `Shop.Spec.total`.
    qualifiers: Vec<HashMap<String, Vec<(String, Span)>>>,
    /// Each file's items imported under another name (`import M (x as
    /// y)`): the key, to the names this file gives it. Also in `imports`
    /// or `qualifiers`, under those names.
    renamed: Vec<HashMap<String, Vec<String>>>,
    /// Each file's `import N (..)`: short name to keys, each with the span
    /// of the import that brought it. Empty for a program without `(..)`.
    wildcards: Vec<BTreeMap<String, Vec<(String, Span)>>>,
    /// Each file's `(..)` imports of project namespaces, and its imports of
    /// single extensions (`import P (T.f)`): the extensions it sees.
    extenders: Vec<Extenders>,
    /// The files (of the current module) with a `(..)` import that failed
    /// with an error of its own, each with the namespace it names and where
    /// that is written, so the uses of names in them aren't
    /// reported again as unknown.
    pub(crate) wildcard_failed: BTreeMap<usize, (String, Span)>,
    /// The names that imports which failed with an error of their own would
    /// have brought, each with its file (of the current module) and where the
    /// import names it, so the uses of them there aren't reported again as
    /// unknown.
    pub(crate) import_failed: BTreeMap<(usize, String), Span>,
    /// The import items (by the span of the name each has in its file) that
    /// a name lookup has reached since the module's imports were added: the
    /// rest are `L-UNUSED-IMPORT`'s. Every lookup counts, whatever came of
    /// it, so an item not in here was never a candidate for any name; but
    /// not one made under [`Self::without_noting`].
    used_imports: std::cell::RefCell<HashSet<Span>>,
    /// The part of `used_imports` noted since the current component
    /// (a definition or a proof) started, so that a cache record holds
    /// the component's own complete set, whatever an earlier one marked.
    component_uses: std::cell::RefCell<HashSet<Span>>,
    /// How many printers (or name-writing helpers) are running: a lookup
    /// made while text is produced is no use of an import
    /// ([`Self::while_printing`]).
    printing: std::cell::Cell<usize>,
    /// What `Std` declares at its root, and its aliases: short name to key.
    std_root: Logged<String, String>,
    /// The members of a type's, ability's or interface's own declaration:
    /// constructors, operations, record fields and interface methods. A
    /// prelude type's are usable through its default name (D260).
    members: LoggedSet<String>,
    /// Extensions: functions one project namespace adds to another's type
    /// (`def Grid.probe` in `P.Spec`, for `P.Grid`). By the key each would
    /// have in the type's namespace (`P.Grid.probe`), the extensions' own
    /// keys (`P.Spec.Grid.probe`).
    extensions: Logged<String, Vec<String>>,
    /// The reverse: an extension's key to the key it extends, and the
    /// project namespace that declared it. Which namespace that is comes
    /// from the declaration, not from the namespace list, so deciding
    /// which extensions a file sees asks nothing about namespaces it can't
    /// see (SW-6359).
    extended: Logged<String, (String, String)>,
    /// While a library file loads: its own index entries are out of the way,
    /// so it can declare the names the index promised.
    pub(crate) loading: Option<usize>,
    /// While the core's equations are made on demand: what the core
    /// declared, so the library's names (`Std.Empty`) are out of the way,
    /// as they were while the core loaded (SW-1068).
    pub(crate) core_only: Option<CoreExtent>,
    /// While a library file loads for the check cache: each key declared
    /// for the first time, in order, and each member marked (`cache`).
    pub(crate) log: Option<Vec<ScopeOp>>,
}

/// How many definitions, data types and abilities the core declared: those
/// before the library was installed.
#[derive(Clone, Copy, Default)]
pub(crate) struct CoreExtent {
    pub defs: usize,
    pub datas: usize,
    pub abilities: usize,
    /// The definitions from here on are new: the equations being made.
    pub fresh: usize,
}

impl CoreExtent {
    /// Whether `global` is the core's (or one of the equations being made).
    fn has(&self, global: &Global) -> bool {
        match *global {
            Global::Def(d) => d.0 < self.defs || d.0 >= self.fresh,
            Global::Data(d) | Global::Ctor(d, _) => d.0 < self.datas,
            Global::Ability(a) | Global::Op(a, _) => a < self.abilities,
            Global::Unchecked(_) | Global::Failed | Global::Pending(..) => false,
        }
    }
}

/// A change [`Scope::log`] records.
#[derive(Clone)]
pub(crate) enum ScopeOp {
    /// A new key, and whether it was declared as a follower.
    New(String, bool),
    Member(String),
}

/// The extensions a file sees through its imports.
#[derive(Default, Clone)]
pub(crate) struct Extenders {
    /// The project namespaces it imports with `(..)`: all their extensions.
    namespaces: BTreeSet<String>,
    /// The extensions it imports by name: the key each has as a function of
    /// its type's namespace (`P.Grid.probe`, under the name the file gives
    /// it), to the extension's key and the import item's span.
    named: BTreeMap<String, Vec<(String, Span)>>,
}

/// A file's imports, set aside while a library file loads in the middle of
/// checking a module (`library.rs`).
#[derive(Default, Clone)]
pub(crate) struct SavedImports {
    imports: Vec<HashMap<String, Vec<(String, Span)>>>,
    qualifiers: Vec<HashMap<String, Vec<(String, Span)>>>,
    renamed: Vec<HashMap<String, Vec<String>>>,
    wildcards: Vec<BTreeMap<String, Vec<(String, Span)>>>,
    extenders: Vec<Extenders>,
    wildcard_failed: BTreeMap<usize, (String, Span)>,
    import_failed: BTreeMap<(usize, String), Span>,
    used: HashSet<Span>,
    component: HashSet<Span>,
}

/// What the first component of a qualified name means, in order
/// (docs/proposals/multi-file.md §4.5, §4.6): `Std`; a short name (a local
/// variable is the caller's business); a namespace of the module's own; a
/// project namespace; a library namespace. A namespace this file imports
/// as an item (`import Shop (Spec)`) is its own kind of binding: below the
/// module's own declarations and namespaces, and ambiguous with any other
/// meaning the qualifier has here (docs/proposals/import-aliases.md, D2072).
pub(crate) enum Qualifier<S> {
    Std,
    Short(S),
    Own,
    Project,
    Library,
    /// A namespace imported as an item: its key.
    Imported(String),
    /// An imported namespace and some other meaning, or two imported
    /// namespaces: each meaning's key (a namespace's, or a declaration's),
    /// sorted. `None` for a meaning the pre-pass can't name.
    Ambiguous(Vec<Option<String>>),
    Missing,
}

/// The tests [`qualifier`] makes, so that checking and the project
/// analysis decide with one routine.
pub(crate) trait QualifierLevels {
    type Short;
    /// Levels 2-4 (own declarations, this file's imports, the defaults),
    /// without constructors or operations.
    fn short(&self, first: &str) -> Option<Self::Short>;
    /// Whether `found` is one of the module's own declarations.
    fn own_declaration(&self, found: &Self::Short) -> bool;
    fn own_namespace(&self, first: &str) -> bool;
    fn project_namespace(&self, first: &str) -> bool;
    fn library_namespace(&self, first: &str) -> bool;
    /// The namespaces this file imports as items under the name `first`,
    /// without repeats.
    fn imported_namespaces(&self, first: &str) -> Vec<String>;
    /// The key a short name found by `short` means, if it's known.
    fn short_key(&self, first: &str, found: &Self::Short) -> Option<String>;
    /// Every key a short name found by `short` means (several if it's
    /// ambiguous); `None` for one that isn't known.
    fn short_keys(&self, first: &str, found: &Self::Short) -> Vec<Option<String>> {
        vec![self.short_key(first, found)]
    }
    /// Whether anything is declared inside `key`.
    fn holds_names(&self, key: &str) -> bool;
    /// Whether `path`, read as a full name, is a project namespace or lies
    /// inside one.
    fn in_project(&self, path: &str) -> bool;
}

pub(crate) fn qualifier<L: QualifierLevels>(levels: &L, first: &str) -> Qualifier<L::Short> {
    if first == STD {
        return Qualifier::Std;
    }
    let short = levels.short(first);
    let imported = levels.imported_namespaces(first);
    if imported.is_empty() {
        if let Some(s) = short {
            return Qualifier::Short(s);
        }
        if levels.own_namespace(first) {
            return Qualifier::Own;
        }
        if levels.project_namespace(first) {
            return Qualifier::Project;
        }
        if levels.library_namespace(first) {
            return Qualifier::Library;
        }
        return Qualifier::Missing;
    }
    // The module's own names come first, as for any import (an import that
    // they hide is refused where it's written).
    if let Some(s) = short {
        if levels.own_declaration(&s) {
            return Qualifier::Short(s);
        }
        let mut all: Vec<Option<String>> = imported.into_iter().map(Some).collect();
        for key in levels.short_keys(first, &s) {
            if !all.contains(&key) {
                all.push(key);
            }
        }
        return imported_or_ambiguous(levels, first, all);
    }
    if levels.own_namespace(first) {
        return Qualifier::Own;
    }
    imported_or_ambiguous(levels, first, imported.into_iter().map(Some).collect())
}

/// [`qualifier`] for a name some import brings as a namespace: the meanings
/// found so far are `all`, to which a project or library namespace of that
/// name adds one.
fn imported_or_ambiguous<L: QualifierLevels>(
    levels: &L,
    first: &str,
    mut all: Vec<Option<String>>,
) -> Qualifier<L::Short> {
    for (here, key) in [
        (levels.project_namespace(first), first.to_string()),
        (levels.library_namespace(first), format!("{STD}.{first}")),
    ] {
        if here && !all.contains(&Some(key.clone())) {
            all.push(Some(key));
        }
    }
    if let [Some(key)] = all.as_slice() {
        return Qualifier::Imported(key.clone());
    }
    all.sort();
    Qualifier::Ambiguous(all)
}

/// Checking's meaning of each test. The flag says whether this file's imports
/// count (a name being resolved), or not (an import's path, which is never
/// read through another import).
struct CheckingLevels<'e>(&'e Elaborator, bool);

impl<'e> QualifierLevels for CheckingLevels<'e> {
    type Short = Resolved<'e>;

    fn short(&self, first: &str) -> Option<Resolved<'e>> {
        match self.0.resolve_short_in(first, false, self.1) {
            Resolved::Missing => None,
            found => Some(found),
        }
    }

    fn own_namespace(&self, first: &str) -> bool {
        let key = format!("{}{first}", self.0.root());
        // A project namespace below this one is reached by its full name
        // only (nesting is by name, not by scope): it isn't "own".
        let nested = !self.0.root().is_empty() && self.0.session.project.is_prefix(&key);
        !nested && self.0.scope.is_namespace(&key)
    }

    fn project_namespace(&self, first: &str) -> bool {
        !self.0.unit.loading_prelude
            && !self.0.root().is_empty()
            && self.0.is_project_qualifier(first)
    }

    fn own_declaration(&self, found: &Resolved<'e>) -> bool {
        matches!(
            found,
            Resolved::Found {
                level: Level::Module,
                ..
            } | Resolved::Ambiguous(_, Level::Module)
        )
    }

    fn library_namespace(&self, first: &str) -> bool {
        // Elsewhere a library namespace is a qualifier only if it is
        // imported, which `imported_namespaces` finds.
        self.0.unit.loading_prelude && self.0.scope.is_namespace(&format!("{STD}.{first}"))
    }

    fn imported_namespaces(&self, first: &str) -> Vec<String> {
        if !self.1 {
            return Vec::new();
        }
        self.0.imported_namespaces(first)
    }

    fn short_key(&self, _: &str, found: &Resolved<'e>) -> Option<String> {
        match found {
            Resolved::Found { key, .. } => Some(key.to_string()),
            _ => None,
        }
    }

    fn short_keys(&self, _: &str, found: &Resolved<'e>) -> Vec<Option<String>> {
        match found {
            Resolved::Found { key, .. } => vec![Some(key.to_string())],
            Resolved::Ambiguous(keys, _) => keys.iter().cloned().map(Some).collect(),
            Resolved::Missing => Vec::new(),
        }
    }

    fn holds_names(&self, key: &str) -> bool {
        self.0.scope.is_namespace(key)
    }

    fn in_project(&self, path: &str) -> bool {
        self.0.longest_namespace(path, true).is_some()
    }
}

/// The namespace key an import's path names, resolved like a qualifier
/// without the file's imports (docs/proposals/multi-file.md §4.5). `own_root`
/// is the file's namespace as a key prefix (`Day05.`, or nothing). `None` if
/// the path's first component names nothing. One routine for checking and the
/// project pre-pass.
///
/// The path's first component may be both a name here (the namespace's own
/// type `Shop`, say) and the start of a project namespace (`Shop.Schema`).
/// The name here decides if anything is declared inside what the path then
/// means; otherwise the path is the project namespace's full name.
pub(crate) fn import_target<L: QualifierLevels>(
    levels: &L,
    path: &str,
    own_root: &str,
) -> Option<String> {
    if path == STD {
        return Some(STD.to_string());
    }
    let (first, rest) = match path.split_once('.') {
        Some((f, r)) => (f, Some(r)),
        None => (path, None),
    };
    let base = match qualifier(levels, first) {
        Qualifier::Std => STD.to_string(),
        Qualifier::Short(found) => levels.short_key(first, &found)?,
        Qualifier::Missing | Qualifier::Ambiguous(_) => return None,
        Qualifier::Imported(key) => key,
        Qualifier::Own => format!("{own_root}{first}"),
        Qualifier::Project => first.to_string(),
        Qualifier::Library => format!("Std.{first}"),
    };
    let key = match rest {
        Some(rest) => format!("{base}.{rest}"),
        None => base,
    };
    if key != path && !levels.holds_names(&key) && levels.in_project(path) {
        return Some(path.to_string());
    }
    Some(key)
}

/// What `import K (..)` brings, for a file of namespace `own` (docs/proposals/
/// multi-file.md §4.5, §4.6). Shared by checking and the project pre-pass.
pub(crate) enum WildcardSource {
    /// The short names, sorted, deduplicated.
    Names(Vec<String>),
    /// A project namespace whose files didn't parse: names unknown.
    Unknown,
    Refused(Refusal),
}

/// Why `import K (..)` is refused.
pub(crate) enum Refusal {
    /// `Std` itself.
    StdRoot,
    /// The file's own namespace.
    Own,
    /// Something inside the file's own namespace (a type, say).
    PartOfOwn,
    /// Something inside another project namespace.
    PartOf(String),
    /// Only the start of project namespace names.
    Prefix,
}

/// `key`'s last component.
pub fn short(key: &str) -> &str {
    key.rsplit('.').next().unwrap_or(key)
}

/// `key`'s namespace, if it has one.
pub(crate) fn parent(key: &str) -> Option<&str> {
    key.rfind('.').map(|i| &key[..i])
}

/// The key of a declaration with the kernel's `name` and `path`: the name, with
/// `Std.` for the library's.
pub(crate) fn key_from<'a>(name: &'a str, path: &'a str) -> &'a str {
    if path.starts_with("Std.") { path } else { name }
}

/// How a key is written from the program's root: the library's without
/// `Std.`. For messages, and for declarations' names in the kernel.
pub fn display(key: &str) -> &str {
    key.strip_prefix("Std.").unwrap_or(key)
}

impl Scope {
    /// Declares `key`. A constructor or operation is a follower.
    pub fn insert(&mut self, key: &str, global: Global, span: Span, follower: bool) {
        if !self.entries.contains_key(key) {
            if let Some(log) = &mut self.log {
                log.push(ScopeOp::New(key.to_string(), follower));
            }
            let mut prefix = key;
            while let Some(p) = parent(prefix) {
                if !self.namespaces.contains_key(p) {
                    self.namespaces.add(p.to_string());
                }
                prefix = p;
            }
            if follower && !self.members.contains_key(key) {
                self.members.add(key.to_string());
            }
            if follower && !short(key).starts_with('%') {
                let short = short(key);
                if !self
                    .followers
                    .update(short, |keys| keys.push(key.to_string()))
                {
                    self.followers
                        .insert(short.to_string(), vec![key.to_string()]);
                }
            }
            if let Some(path) = key.strip_prefix("Std.") {
                if !path.contains('.') {
                    self.std_root.insert(path.to_string(), key.to_string());
                }
                for (alias, target) in ALIASES {
                    if path == *target {
                        self.std_root.insert(alias.to_string(), key.to_string());
                    }
                }
            }
        }
        self.entries.insert(key.to_string(), (global, span));
    }

    /// The key `key` as stored, and what it names. (Not a name the library
    /// file being loaded declares, which isn't declared until it is.)
    pub(crate) fn entry(&self, key: &str) -> Option<(&str, Global, Span)> {
        self.note(|| Ask::Key(key.to_string()));
        self.entries
            .get_key_value(key)
            .filter(|(_, (g, _))| !self.is_hidden(g))
            .map(|(k, (g, s))| (k.as_str(), *g, *s))
    }

    pub fn get(&self, key: &str) -> Option<(Global, Span)> {
        self.note(|| Ask::Key(key.to_string()));
        self.entries
            .get(key)
            .copied()
            .filter(|(g, _)| !self.is_hidden(g))
    }

    /// Whether `global` is out of the way: an index entry of the file being
    /// loaded, or, while the core's equations are made, a name the core
    /// didn't declare.
    fn is_hidden(&self, global: &Global) -> bool {
        matches!(global, Global::Pending(at, _) if self.loading == Some(at.file))
            || self.core_only.is_some_and(|c| !c.has(global))
    }

    /// Sets the file's imports aside, for a nested load.
    pub(crate) fn take_imports(&mut self) -> SavedImports {
        SavedImports {
            imports: std::mem::take(&mut self.imports),
            qualifiers: std::mem::take(&mut self.qualifiers),
            renamed: std::mem::take(&mut self.renamed),
            wildcards: std::mem::take(&mut self.wildcards),
            extenders: std::mem::take(&mut self.extenders),
            wildcard_failed: std::mem::take(&mut self.wildcard_failed),
            import_failed: std::mem::take(&mut self.import_failed),
            used: std::mem::take(self.used_imports.get_mut()),
            component: std::mem::take(self.component_uses.get_mut()),
        }
    }

    pub(crate) fn restore_imports(&mut self, saved: SavedImports) {
        self.imports = saved.imports;
        self.qualifiers = saved.qualifiers;
        self.renamed = saved.renamed;
        self.wildcards = saved.wildcards;
        self.extenders = saved.extenders;
        self.wildcard_failed = saved.wildcard_failed;
        self.import_failed = saved.import_failed;
        *self.used_imports.get_mut() = saved.used;
        *self.component_uses.get_mut() = saved.component;
    }

    pub fn is_namespace(&self, key: &str) -> bool {
        self.note(|| Ask::Namespace(key.to_string()));
        self.namespaces.contains_key(key)
    }

    /// Whether `x` is a name at the library's root (or an alias of one).
    pub(crate) fn is_std_root(&self, x: &str) -> bool {
        self.note(|| Ask::StdRoot(x.to_string()));
        self.std_root.contains_key(x)
    }

    /// Whether `x` is a default name in a program: a prelude name the
    /// library declares (D266).
    pub(crate) fn is_prelude(&self, x: &str) -> bool {
        self.note(|| Ask::StdRoot(x.to_string()));
        PRELUDE.contains(&x) && self.std_root.contains_key(x)
    }

    /// Records the read `ask` (`crate::reads`, row N of
    /// docs/proposals/cache-end-state.md §4.3) with its answer now, if a
    /// recording is on. Every read of the scope's tables goes through here
    /// or [`crate::reads::note_scan`].
    fn note(&self, ask: impl FnOnce() -> Ask) {
        if reads::on() {
            let ask = ask();
            reads::note(|| ask.clone(), || self.answer(&ask));
        }
    }

    /// Where the logs of the tables keyed by name are now: a component's
    /// start, for [`Scope::answer_before`].
    pub(crate) fn names_at(&self) -> NamesAt {
        NamesAt {
            entries: self.entries.position(),
            followers: self.followers.position(),
            namespaces: self.namespaces.position(),
            members: self.members.position(),
            std_root: self.std_root.position(),
            extensions: self.extensions.position(),
            extended: self.extended.position(),
        }
    }

    /// A question about each name written since `at`: what a component
    /// declared, for the shadow's fingerprint.
    pub(crate) fn asks_written_since(&self, at: &NamesAt) -> Vec<Ask> {
        fn keys<V>(changed: Vec<(&String, Option<&V>)>, ask: fn(String) -> Ask) -> Vec<Ask> {
            changed.into_iter().map(|(k, _)| ask(k.clone())).collect()
        }
        let mut asks = keys(self.entries.changed_since(at.entries), Ask::Key);
        asks.extend(keys(
            self.followers.changed_since(at.followers),
            Ask::Followers,
        ));
        asks.extend(keys(
            self.namespaces.changed_since(at.namespaces),
            Ask::Namespace,
        ));
        asks.extend(keys(self.members.changed_since(at.members), Ask::Member));
        asks.extend(keys(self.std_root.changed_since(at.std_root), Ask::StdRoot));
        for (target, _) in self.extensions.changed_since(at.extensions) {
            let mut by: Vec<&str> = (self.extensions.get(target).into_iter().flatten())
                .filter_map(|k| self.extended.get(k.as_str()).map(|(_, ns)| ns.as_str()))
                .collect();
            by.sort();
            by.dedup();
            asks.extend(
                by.into_iter()
                    .map(|ns| Ask::Extensions(target.clone(), ns.to_string())),
            );
        }
        asks.extend(keys(
            self.extended.changed_since(at.extended),
            Ask::Extended,
        ));
        asks
    }

    /// What name `key` stands for now, as a path: for the shadow's
    /// fingerprint, which compares runs whose ids may differ.
    pub(crate) fn stored_path(&self, key: &str, g: &stitchwort_core::Ev) -> String {
        match self.entries.get(key) {
            Some((Global::Def(id), _)) => g.def(*id).path().to_string(),
            Some((Global::Data(d), _)) => g.data(*d).path().to_string(),
            Some((Global::Ctor(d, c), _)) => {
                format!("{}.{}", g.data(*d).path(), g.data(*d).ctors()[*c].name)
            }
            Some((other, _)) => format!("{other:?}"),
            None => String::new(),
        }
    }

    /// The answer `ask` had at `at`, if what it asks about was written
    /// since; `None` if it wasn't, and the answer now is that one. A
    /// component that declares a name may ask about it before or after
    /// declaring it, and its list must hold what it would be asked before
    /// it starts, as the next check asks it.
    pub(crate) fn answer_before(&self, ask: &Ask, at: &NamesAt) -> Option<[u8; 32]> {
        fn old<'a, V>(changed: Vec<(&String, Option<&'a V>)>, k: &str) -> Option<Option<&'a V>> {
            changed
                .into_iter()
                .find(|(key, _)| key.as_str() == k)
                .map(|(_, v)| v)
        }
        let strs = |v: Option<&Vec<String>>| {
            reads::answer_strs(v.into_iter().flatten().map(String::as_str))
        };
        let flag = |v: Option<&()>| reads::answer_of([&[u8::from(v.is_some())][..]]);
        Some(match ask {
            Ask::Key(k) => {
                let was = old(self.entries.changed_since(at.entries), k)?;
                let kind = was.map(|(g, _)| format!("{:?}", std::mem::discriminant(g)));
                reads::answer_strs(kind.as_deref())
            }
            Ask::Followers(x) => strs(old(self.followers.changed_since(at.followers), x)?),
            Ask::StdRoot(x) => reads::answer_strs(
                old(self.std_root.changed_since(at.std_root), x)?.map(String::as_str),
            ),
            Ask::Namespace(k) => flag(old(self.namespaces.changed_since(at.namespaces), k)?),
            Ask::Member(k) => flag(old(self.members.changed_since(at.members), k)?),
            Ask::Extensions(t, ns) => {
                self.extensions_answer(old(self.extensions.changed_since(at.extensions), t)?, ns)
            }
            Ask::Extended(k) => reads::answer_strs(
                old(self.extended.changed_since(at.extended), k)?.map(|(t, _)| t.as_str()),
            ),
            _ => return None,
        })
    }

    /// The answer the scope gives `ask` now, for the read recorder: what
    /// the read could learn, with declarations by key (a declaration's own
    /// content is its own question, row D). `None` for a question the
    /// scope doesn't answer gets zeros.
    pub(crate) fn answer(&self, ask: &Ask) -> [u8; 32] {
        let strs = |v: Option<&Vec<String>>| {
            reads::answer_strs(v.into_iter().flatten().map(String::as_str))
        };
        let keyed = |v: Option<&Vec<(String, Span)>>| {
            reads::answer_strs(v.into_iter().flatten().map(|(k, _)| k.as_str()))
        };
        let file_table = |t: Option<&HashMap<String, Vec<(String, Span)>>>| {
            let mut rows: Vec<String> = t
                .into_iter()
                .flatten()
                .map(|(x, keys)| {
                    let keys: Vec<&str> = keys.iter().map(|(k, _)| k.as_str()).collect();
                    format!("{x}={}", keys.join(","))
                })
                .collect();
            rows.sort();
            reads::answer_strs(rows.iter().map(String::as_str))
        };
        match ask {
            Ask::Key(key) => {
                let kind = (self.entries.get(key.as_str()))
                    .map(|(g, _)| format!("{:?}", std::mem::discriminant(g)));
                reads::answer_strs(kind.as_deref())
            }
            Ask::Followers(x) => strs(self.followers.get(x.as_str())),
            Ask::StdRoot(x) => {
                reads::answer_strs(self.std_root.get(x.as_str()).map(String::as_str))
            }
            Ask::Namespace(k) => {
                reads::answer_of([&[u8::from(self.namespaces.contains_key(k.as_str()))][..]])
            }
            Ask::Member(k) => {
                reads::answer_of([&[u8::from(self.members.contains_key(k.as_str()))][..]])
            }
            Ask::Extensions(t, ns) => self.extensions_answer(self.extensions.get(t.as_str()), ns),
            Ask::Extended(k) => {
                reads::answer_strs(self.extended.get(k.as_str()).map(|(t, _)| t.as_str()))
            }
            Ask::Import(file, x) => keyed(self.imports.get(*file).and_then(|t| t.get(x))),
            Ask::Wildcard(file, x) => keyed(self.wildcards.get(*file).and_then(|t| t.get(x))),
            Ask::Renamed(file, k) => strs(self.renamed.get(*file).and_then(|t| t.get(k))),
            Ask::Aliases(file) => {
                let mut rows: Vec<String> = (self.renamed.get(*file).into_iter().flatten())
                    .map(|(key, locals)| format!("{key}={}", locals.join(",")))
                    .collect();
                rows.sort();
                reads::answer_strs(rows.iter().map(String::as_str))
            }
            Ask::ImportTable(file) => reads::answer_of([
                &file_table(self.imports.get(*file))[..],
                &file_table(self.qualifiers.get(*file))[..],
            ]),
            Ask::Extenders(file) => {
                let seen = self.extenders.get(*file);
                let named: Vec<String> = (seen.into_iter().flat_map(|e| &e.named))
                    .flat_map(|(target, keys)| {
                        keys.iter().map(move |(k, _)| format!("{target}={k}"))
                    })
                    .collect();
                reads::answer_strs(
                    (seen.into_iter().flat_map(|e| &e.namespaces))
                        .map(String::as_str)
                        .chain(named.iter().map(String::as_str)),
                )
            }
            _ => [0; 32],
        }
    }

    /// A unit's write-set of the declarations' rows and of the members, in
    /// these parts of their logs, as each table's positions pick from them
    /// (for the check cache, §4.8.3): each key logged, with its row before.
    pub(crate) fn writes(&self, parts: impl Fn(fn(&Positions) -> usize) -> Parts) -> Writes<'_> {
        Writes {
            entries: self.entries.changed_in(&parts(|p| p.0[0])),
            members: self.members.changed_in(&parts(|p| p.0[4])),
        }
    }

    /// `key`'s row as stored, even if it is out of the way
    /// ([`Scope::get`] isn't).
    pub(crate) fn stored(&self, key: &str) -> Option<&(Global, Span)> {
        self.note(|| Ask::Key(key.to_string()));
        self.entries.get(key)
    }

    /// Forgets the rows whose global `drop` picks, as [`Scope::remove`].
    pub(crate) fn remove_where(&mut self, mut drop: impl FnMut(&Global) -> bool) {
        self.entries.retain(|_, (g, _)| !drop(g));
    }

    /// Every row, in no particular order, out of the way or not.
    #[track_caller]
    pub(crate) fn rows(&self) -> impl Iterator<Item = (&String, &(Global, Span))> {
        reads::note_scan();
        self.entries.iter()
    }

    /// Whether `key` has a row, even one out of the way.
    pub(crate) fn has(&self, key: &str) -> bool {
        self.note(|| Ask::Key(key.to_string()));
        self.entries.contains_key(key)
    }

    /// Changes what `key` names, keeping its span, if it is declared;
    /// whether it is.
    pub(crate) fn set_global(&mut self, key: &str, f: impl FnOnce(&mut Global)) -> bool {
        self.entries.update(key, |(global, _)| f(global))
    }

    /// Forgets `key`'s row, and `key` is no longer a member of its type or
    /// a follower of its short name either.
    pub(crate) fn forget(&mut self, key: &str) {
        self.entries.remove(key);
        self.members.remove(key);
        self.followers
            .update(short(key), |keys| keys.retain(|k| k != key));
    }

    /// Where `key` is among the followers of its short name, if it is one
    /// (for the check cache, which must add them in the same order).
    pub(crate) fn follower_position(&self, key: &str) -> Option<usize> {
        self.note(|| Ask::Followers(short(key).to_string()));
        self.followers
            .get(short(key))
            .and_then(|keys| keys.iter().position(|k| k == key))
    }

    /// The followers of `key`'s short name added before it, if it is one.
    pub(crate) fn followers_before(&self, key: &str) -> Option<&[String]> {
        self.note(|| Ask::Followers(short(key).to_string()));
        let keys = self.followers.get(short(key))?;
        let at = keys.iter().position(|k| k == key)?;
        Some(&keys[..at])
    }

    /// Records that `key` belongs to its type's own declaration (a record
    /// field, an interface method), like a constructor.
    pub(crate) fn mark_member(&mut self, key: &str) {
        if let Some(log) = &mut self.log {
            log.push(ScopeOp::Member(key.to_string()));
        }
        if !self.members.contains_key(key) {
            self.members.add(key.to_string());
        }
    }

    /// Whether `key` belongs to its type's own declaration.
    pub(crate) fn is_member(&self, key: &str) -> bool {
        self.note(|| Ask::Member(key.to_string()));
        self.members.contains_key(key)
    }

    pub fn clear_imports(&mut self) {
        self.imports.clear();
        self.qualifiers.clear();
        self.renamed.clear();
        self.wildcards.clear();
        self.extenders.clear();
        self.import_failed.clear();
        self.wildcard_failed.clear();
        self.used_imports.get_mut().clear();
    }

    /// Notes that a name lookup reached the import item whose name in its
    /// file is at `item`.
    fn use_import(&self, item: Span) {
        if self.printing.get() > 0 {
            return;
        }
        self.used_imports.borrow_mut().insert(item);
        self.component_uses.borrow_mut().insert(item);
    }

    /// Starts counting the lookups of a new component.
    pub(crate) fn begin_component_uses(&self) {
        self.component_uses.borrow_mut().clear();
    }

    /// The import items reached since [`Self::begin_component_uses`].
    pub(crate) fn component_uses(&self) -> HashSet<Span> {
        self.component_uses.borrow().clone()
    }

    /// Whether file `file` of the module imports a namespace it calls
    /// `first`. For messages only.
    pub(crate) fn imports_qualifier(&self, file: usize, first: &str) -> bool {
        (self.qualifiers.get(file)).is_some_and(|names| names.contains_key(first))
    }

    /// What names the import item at `item` in file `file` of the module,
    /// independent of where it is written: whether it is a qualifier, its
    /// local name and the key it brings.
    pub(crate) fn import_mark(&self, file: usize, item: Span) -> Option<(bool, String, String)> {
        for (qualifier, tables) in [(false, &self.imports), (true, &self.qualifiers)] {
            for (local, keys) in tables.get(file)? {
                if let Some((key, _)) = keys.iter().find(|(_, span)| *span == item) {
                    return Some((qualifier, local.clone(), key.clone()));
                }
            }
        }
        None
    }

    /// Where file `file` of the module now writes the import item
    /// [`Self::import_mark`] named, if it still has it.
    pub(crate) fn import_at(
        &self,
        file: usize,
        qualifier: bool,
        local: &str,
        key: &str,
    ) -> Option<Span> {
        let tables = if qualifier {
            &self.qualifiers
        } else {
            &self.imports
        };
        (tables.get(file)?.get(local)?.iter())
            .find(|(k, _)| k == key)
            .map(|(_, span)| *span)
    }

    /// Notes that a lookup in a proof replayed from a record reached the
    /// import item at `item` (`cache::proof_record`).
    pub(crate) fn note_import_used(&self, item: Span) {
        self.use_import(item);
    }

    /// Whether a name lookup has reached the import item at `item`.
    pub(crate) fn import_used(&self, item: Span) -> bool {
        self.used_imports.borrow().contains(&item)
    }

    /// The registered import items of file `file` of the current module:
    /// the span of each one's name there.
    pub(crate) fn import_items(&self, file: usize) -> HashSet<Span> {
        self.note(|| Ask::ImportTable(file));
        self.note(|| Ask::Extenders(file));
        let extensions = (self.extenders.get(file).into_iter())
            .flat_map(|e| e.named.values().flatten().map(|(_, span)| *span));
        [&self.imports, &self.qualifiers]
            .into_iter()
            .filter_map(|table| table.get(file))
            .flat_map(|names| names.values().flatten().map(|(_, span)| *span))
            .chain(extensions)
            .collect()
    }

    /// What file `file`'s `import N (..)` lines bring, for each short name:
    /// the name, the key it means, and the span of the import.
    pub(crate) fn wildcard_brought(&self, file: usize) -> Vec<(String, String, Span)> {
        let Some(table) = self.wildcards.get(file) else {
            return Vec::new();
        };
        self.note(|| Ask::Wildcard(file, String::new()));
        (table.iter())
            .flat_map(|(x, keys)| {
                keys.iter()
                    .map(move |(k, span)| (x.clone(), k.clone(), *span))
            })
            .collect()
    }

    /// The lookups noted so far, to put back with
    /// [`Self::set_used_imports`]: what registering the imports looks up
    /// along the way is not a use of one.
    pub(crate) fn used_imports(&self) -> HashSet<Span> {
        self.used_imports.borrow().clone()
    }

    pub(crate) fn set_used_imports(&mut self, used: HashSet<Span>) {
        *self.used_imports.get_mut() = used;
    }

    /// Starts a printing region: until [`Self::end_printing`], lookups note
    /// no use of an import. Called by every printer that has a scope
    /// (`NameScope::begin_printing`), so text produced for a hover, a
    /// message or a suggestion never hides an unused import
    /// (`L-UNUSED-IMPORT`), whatever helper it asks.
    pub(crate) fn begin_printing(&self) {
        self.printing.set(self.printing.get() + 1);
    }

    pub(crate) fn end_printing(&self) {
        self.printing.set(self.printing.get() - 1);
    }

    /// Runs `f` as a printing region ([`Self::begin_printing`]).
    pub(crate) fn while_printing<R>(&self, f: impl FnOnce() -> R) -> R {
        self.begin_printing();
        let result = f();
        self.end_printing();
        result
    }

    /// Runs `f`, forgetting the lookups it notes, for lookups of a name that
    /// a library declaration writes, not the file being checked.
    pub(crate) fn without_noting<R>(&self, f: impl FnOnce() -> R) -> R {
        let used = std::mem::take(&mut *self.used_imports.borrow_mut());
        let component = std::mem::take(&mut *self.component_uses.borrow_mut());
        let result = f();
        *self.used_imports.borrow_mut() = used;
        *self.component_uses.borrow_mut() = component;
        result
    }

    /// Every key the default level (`Level::Default`) may find for the
    /// short name `x` in a program: the library root's `x` if it's a
    /// prelude name, and the constructors of the library root's types
    /// named `x`. Whether each type is what its short name means where `x`
    /// is written isn't asked, so this may hold more than a lookup finds,
    /// never less.
    pub(crate) fn default_candidates(&self, x: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        self.note(|| Ask::StdRoot(x.to_string()));
        self.note(|| Ask::Followers(x.to_string()));
        if PRELUDE.contains(&x)
            && let Some(key) = self.std_root.get(x)
        {
            out.push(key.clone());
        }
        for key in self.followers.get(x).into_iter().flatten() {
            let owner = parent(key).unwrap_or("");
            let at_root = owner.strip_prefix("Std.").is_some_and(|p| !p.contains('.'));
            let is_op = matches!(
                self.get(key),
                Some((
                    Global::Op(..) | Global::Pending(_, crate::library::PendingKind::Op),
                    _
                ))
            );
            if at_root && !is_op && !out.contains(key) {
                out.push(key.clone());
            }
        }
        out
    }

    /// The key of the library's root name `x`, or of the alias.
    pub(crate) fn std_root_key(&self, x: &str) -> Option<&str> {
        self.note(|| Ask::StdRoot(x.to_string()));
        self.std_root.get(x).map(String::as_str)
    }

    /// Records that `key` is an extension standing for `target`, a key in
    /// another namespace's type's namespace, declared by project namespace
    /// `extender`.
    pub(crate) fn add_extension(&mut self, key: &str, target: &str, extender: &str) {
        if self.extended.contains_key(key) {
            return;
        }
        self.extended
            .insert(key.to_string(), (target.to_string(), extender.to_string()));
        if !self
            .extensions
            .update(target, |keys| keys.push(key.to_string()))
        {
            self.extensions
                .insert(target.to_string(), vec![key.to_string()]);
        }
    }

    /// The extensions of `target` that namespace `ns` declares, by key,
    /// sorted. A session holds the extensions of every namespace it
    /// loaded, whether or not the reader can see them; asking by
    /// namespace keeps the question to the ones it can.
    pub(crate) fn extensions_by(&self, target: &str, ns: &str) -> Vec<&String> {
        self.note(|| Ask::Extensions(target.to_string(), ns.to_string()));
        self.keys_by(self.extensions.get(target), ns)
    }

    /// Of `keys`, the extensions `ns` declares, sorted.
    fn keys_by<'a>(&'a self, keys: Option<&'a Vec<String>>, ns: &str) -> Vec<&'a String> {
        let mut by: Vec<&String> = (keys.into_iter().flatten())
            .filter(|k| self.extended.get(k.as_str()).is_some_and(|(_, e)| e == ns))
            .collect();
        by.sort();
        by
    }

    /// [`Ask::Extensions`]' answer, from `keys`, a target's extensions.
    fn extensions_answer(&self, keys: Option<&Vec<String>>, ns: &str) -> [u8; 32] {
        reads::answer_strs(self.keys_by(keys, ns).into_iter().map(String::as_str))
    }

    /// Every extension of `target`, by key, with the namespace that
    /// declares it, whatever the reader sees: for an error's suggestions.
    #[track_caller]
    pub(crate) fn all_extensions_of(&self, target: &str) -> Vec<(&String, &str)> {
        reads::note_scan_for_diagnostic();
        (self.extensions.get(target).into_iter().flatten())
            .filter_map(|k| Some((k, self.extended.get(k.as_str())?.1.as_str())))
            .collect()
    }

    /// The key the extension `key` stands for, if it is one.
    pub(crate) fn extended(&self, key: &str) -> Option<&str> {
        self.note(|| Ask::Extended(key.to_string()));
        self.extended.get(key).map(|(t, _)| t.as_str())
    }

    /// Every extension, with the key it stands for and the namespace that
    /// declares it.
    #[track_caller]
    pub(crate) fn all_extended(&self) -> impl Iterator<Item = (&String, &String, &String)> {
        reads::note_scan();
        self.extended.iter().map(|(k, (t, ns))| (k, t, ns))
    }

    /// Every key, for suggestions.
    #[track_caller]
    pub fn keys(&self) -> impl Iterator<Item = &String> {
        reads::note_scan();
        self.entries.keys()
    }

    /// Every key, not noted: for a reader that records its own question
    /// ([`Ask::AliasMembers`]).
    pub(crate) fn keys_unrecorded(&self) -> impl Iterator<Item = &String> {
        self.entries.keys()
    }

    /// Whether `key` was written since `at` with no row before it: the
    /// component's own name, which a question asked before it doesn't see.
    pub(crate) fn new_since(&self, key: &str, at: &NamesAt) -> bool {
        (self.entries.changed_since(at.entries).iter())
            .any(|(k, before)| k.as_str() == key && before.is_none())
    }

    /// What `key` names, not noted and whether out of the way or not.
    pub(crate) fn stored_unrecorded(&self, key: &str) -> Option<&(Global, Span)> {
        self.entries.get(key)
    }

    /// Everything that outlives a module, in a canonical order: for the
    /// check cache's differential test (`cache::dump`).
    pub(crate) fn dump(&self, out: &mut String) {
        use std::fmt::Write;
        let mut lines: Vec<String> = self
            .entries
            .iter()
            .map(|(k, (g, s))| format!("scope {k} {g:?} @{}:{}-{}", s.file.index(), s.start, s.end))
            .collect();
        lines.extend(
            self.followers
                .iter()
                .map(|(k, v)| format!("followers {k} {v:?}")),
        );
        lines.extend(self.namespaces.keys().map(|k| format!("namespace {k}")));
        lines.extend(
            self.std_root
                .iter()
                .map(|(k, v)| format!("std_root {k} {v}")),
        );
        lines.extend(self.members.keys().map(|k| format!("member {k}")));
        lines.extend(
            self.extended
                .iter()
                .map(|(k, (target, _))| format!("extension {k} {target}")),
        );
        lines.sort();
        for line in lines {
            let _ = writeln!(out, "{line}");
        }
    }
}

/// What a rewind mark copies of a [`Scope`]: the current module's imports
/// and a load's flags. Its tables are logged instead ([`Scope`]'s [`Logs`]).
pub(crate) struct Mark {
    imports: SavedImports,
    loading: Option<usize>,
    core_only: Option<CoreExtent>,
    log: Option<Vec<ScopeOp>>,
}

/// Where each of a [`Scope`]'s logged tables' log is, in
/// [`Scope::logged`]'s order.
pub(crate) struct Positions([usize; 7]);

/// A unit's write-set of a [`Scope`] ([`Scope::writes`]).
pub(crate) struct Writes<'a> {
    pub(crate) entries: Vec<(&'a String, Option<&'a (Global, Span)>)>,
    pub(crate) members: Vec<(&'a String, Option<&'a ()>)>,
}

impl Scope {
    pub(crate) fn mark(&self) -> Mark {
        let Scope {
            imports,
            qualifiers,
            renamed,
            wildcards,
            extenders,
            wildcard_failed,
            import_failed,
            used_imports,
            component_uses: _,
            printing: _,
            loading,
            core_only,
            log,
            // Logged.
            entries: _,
            followers: _,
            namespaces: _,
            std_root: _,
            members: _,
            extensions: _,
            extended: _,
        } = self;
        Mark {
            imports: SavedImports {
                imports: imports.clone(),
                qualifiers: qualifiers.clone(),
                renamed: renamed.clone(),
                wildcards: wildcards.clone(),
                extenders: extenders.clone(),
                wildcard_failed: wildcard_failed.clone(),
                import_failed: import_failed.clone(),
                used: used_imports.borrow().clone(),
                component: self.component_uses.borrow().clone(),
            },
            loading: *loading,
            core_only: *core_only,
            log: log.clone(),
        }
    }

    /// Back to `m`; the tables are put back by the journal.
    pub(crate) fn rewind(&mut self, m: &Mark) {
        // A lookup made since the mark stays noted: forgetting one could
        // only call a used import unused.
        let used = std::mem::take(self.used_imports.get_mut());
        let component = std::mem::take(self.component_uses.get_mut());
        self.restore_imports(m.imports.clone());
        self.used_imports.get_mut().extend(used);
        self.component_uses.get_mut().extend(component);
        self.loading = m.loading;
        self.core_only = m.core_only;
        self.log = m.log.clone();
    }

    /// The logged tables, with what each does in [`Logs`]'s methods.
    fn logged(&mut self) -> [&mut dyn Logs<Positions = usize>; 7] {
        let Scope {
            entries,
            followers,
            namespaces,
            std_root,
            members,
            extensions,
            extended,
            // Copied by a mark.
            imports: _,
            qualifiers: _,
            renamed: _,
            wildcards: _,
            extenders: _,
            wildcard_failed: _,
            import_failed: _,
            used_imports: _,
            component_uses: _,
            printing: _,
            loading: _,
            core_only: _,
            log: _,
        } = self;
        [
            entries, followers, namespaces, std_root, members, extensions, extended,
        ]
    }

    fn logged_ref(&self) -> [&dyn Logs<Positions = usize>; 7] {
        [
            &self.entries,
            &self.followers,
            &self.namespaces,
            &self.std_root,
            &self.members,
            &self.extensions,
            &self.extended,
        ]
    }
}

/// The names a language server's checkpoints cover: a copy of them at
/// each mark cost 3 MB and a millisecond on the AoC project (§4.8.7).
impl Logs for Scope {
    type Positions = Positions;

    fn positions(&self) -> Positions {
        Positions(self.logged_ref().map(|t| t.positions()))
    }

    fn undo_to(&mut self, at: &Positions) -> usize {
        self.logged()
            .into_iter()
            .zip(&at.0)
            .map(|(t, at)| t.undo_to(at))
            .sum()
    }

    fn set_generation(&mut self, g: Option<u32>) {
        self.logged().into_iter().for_each(|t| t.set_generation(g));
    }

    fn entries(&self) -> usize {
        self.logged_ref().iter().map(|t| t.entries()).sum()
    }

    fn bytes(&self) -> usize {
        self.logged_ref().iter().map(|t| t.bytes()).sum()
    }

    fn distinct_keys(&self) -> usize {
        self.logged_ref().iter().map(|t| t.distinct_keys()).sum()
    }
}

/// What a call tells about its head when the head is an unknown name.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CallSite {
    /// How many arguments it writes, when every one is positional.
    pub argc: Option<usize>,
    /// Whether the body around it wants a proof (`Some(true)`) or a value
    /// (`Some(false)`), when that is easy to see.
    pub proof: Option<bool>,
    /// Whether the name stands on its own where a value is wanted that isn't
    /// a function: what takes an argument can't be meant.
    pub value: bool,
}

impl Elaborator {
    /// Whether `first` is a library namespace usable as a qualifier here
    /// without being a default name: inside the library itself, or because
    /// this file imports it (`import Std (Eq)`). The default names are
    /// found as short names instead (docs/proposals/namespaces.md §4.6, D50).
    pub(crate) fn library_namespace(&self, first: &str, imports: bool) -> bool {
        let key = format!("Std.{first}");
        self.scope.is_namespace(&key)
            && (self.unit.loading_prelude
                || (imports && self.imported_namespaces(first).contains(&key)))
    }

    /// The namespaces this file imports as items under the name `first`
    /// (`import Shop (Spec)`: `Shop.Spec`), without repeats.
    pub(crate) fn imported_namespaces(&self, first: &str) -> Vec<String> {
        let mut keys: Vec<String> = Vec::new();
        for (key, span) in self
            .scope
            .qualifiers
            .get(self.current_file())
            .and_then(|m| m.get(first))
            .into_iter()
            .flatten()
        {
            self.scope.use_import(*span);
            if !keys.contains(key) {
                keys.push(key.clone());
            }
        }
        keys
    }

    /// The keys the short name `x` means through this module's own
    /// declarations or this file's imports, at the first of those levels
    /// that has any; empty when only the default set (or nothing) has it.
    /// For a line of imports added on top of a file (search's), which
    /// mustn't change what a name there already means (SW-4951).
    pub fn brought_here(&self, x: &str) -> Vec<String> {
        match self.resolve_short(x, false) {
            Resolved::Found { key, level, .. } if level != Level::Default => vec![key.to_string()],
            Resolved::Ambiguous(keys, level) if level != Level::Default => keys,
            _ => Vec::new(),
        }
    }

    /// The `import` items that bring `first` as a namespace here, as
    /// `import P (S)`, with their spans.
    fn qualifier_imports(&self, first: &str) -> Vec<(String, Span)> {
        let found = self
            .scope
            .qualifiers
            .get(self.current_file())
            .and_then(|m| m.get(first))
            .cloned()
            .unwrap_or_default();
        for (_, span) in &found {
            self.scope.use_import(*span);
        }
        found
    }

    /// The current module's root, as a key prefix: `Std.` for the prelude,
    /// `Day05.` for a program in namespace `Day05`, nothing for a program
    /// without a namespace line.
    pub(crate) fn root(&self) -> &str {
        if self.unit.loading_prelude {
            "Std."
        } else {
            &self.unit.namespace_root
        }
    }

    /// A data type's or definition's kernel name (its key, without `Std.`)
    /// as it's written in this module: without the module's root. For source
    /// the elaborator generates itself, which is read like the program's.
    pub(crate) fn relative_to_root(&self, name: &str) -> String {
        if self.unit.loading_prelude {
            name.to_string()
        } else {
            name.strip_prefix(self.root()).unwrap_or(name).to_string()
        }
    }

    /// The namespace of the module last elaborated (its root without the
    /// trailing `.`), if it has one.
    pub fn current_namespace(&self) -> Option<&str> {
        self.root().strip_suffix('.')
    }

    /// Whether no namespace of a program may start with `first`: `Std`,
    /// `Main`, and what the library has.
    pub fn is_reserved_namespace(&self, first: &str) -> bool {
        let std = format!("{STD}.{first}");
        first == STD
            || first == "Main"
            || self.scope.get(&std).is_some()
            || self.scope.is_namespace(&std)
    }

    /// Whether a file's namespace line may be used: not the library's, and
    /// not starting with the name of one of the library's namespaces.
    pub fn check_namespace_name(&self, decl: &ast::NamespaceDecl) -> Result<()> {
        let first = decl.path.text.split('.').next().unwrap_or("");
        if first == STD {
            return Err(Diagnostic::error(
                "E-STD-NAMESPACE",
                "`Std` is the standard library's namespace, which a program can't add to",
            )
            .with_label(decl.path.span, "`Std` always means the standard library")
            .with_note("choose another name for this file's namespace"));
        }
        if first == "Main" {
            return Err(Diagnostic::error(
                "E-NAMESPACE-RESERVED",
                "`Main` is the name of a file without a namespace line",
            )
            .with_label(decl.path.span, "`Main` is reserved")
            .with_note("choose another name for this file's namespace"));
        }
        if self.is_reserved_namespace(first) {
            return Err(Diagnostic::error(
                "E-NAMESPACE-RESERVED",
                format!("`{first}` is a namespace of the standard library"),
            )
            .with_label(decl.path.span, format!("`{first}.…` always means the library's"))
            .with_note(
                "choose another name: a program's namespace can't start with the name of one of the library's",
            ));
        }
        Ok(())
    }

    /// What a written name means, apart from local variables (the caller's).
    /// Outside the library, the library-internal declarations
    /// ([`Elaborator::is_internal`]) aren't found.
    pub(crate) fn resolve(&self, written: &str) -> Resolved<'_> {
        match self.resolve_any(written) {
            Resolved::Found { global, .. }
                if !self.unit.loading_prelude && self.is_internal(global) =>
            {
                Resolved::Missing
            }
            Resolved::Found { global, .. }
                if !self.unit.loading_prelude
                    && self.is_proof_only(global)
                    && self.unit.module.phase == crate::module::Phase::Body
                    && !matches!(self.body_erased(), Ok(Some(true))) =>
            {
                Resolved::Missing
            }
            Resolved::Found { key, .. } if self.proof_private_elsewhere(key).is_some() => {
                Resolved::Missing
            }
            Resolved::Found { global, .. } if self.abstract_global(global).is_some() => {
                Resolved::Missing
            }
            Resolved::Found {
                global: Global::Def(id),
                ..
            } if self.sealed_equation(id).is_some() => Resolved::Missing,
            found => found,
        }
    }

    /// The type whose constructor `written` names, hidden or not: a
    /// constructor's name, or a `new` type's, which is its constructor's too.
    pub(crate) fn ctor_data_named(&self, written: &str) -> Option<DataId> {
        let global = match self.resolve_any(written) {
            Resolved::Found { global, .. } => global,
            Resolved::Ambiguous(keys, _) if self.new_type_pair(&keys) => {
                let (_, ctor_key) = self.type_and_constructor(&keys)?;
                self.scope.stored(ctor_key)?.0
            }
            _ => return None,
        };
        match global {
            Global::Ctor(d, _) => Some(d),
            _ => self.new_type_alone(written),
        }
    }

    /// The `new` type that `written` finds without its constructor of the same
    /// name: one renamed by an import, or named with its namespace. The name
    /// is that constructor's too, anywhere but where a type is written.
    pub(crate) fn new_type_alone(&self, written: &str) -> Option<DataId> {
        match self.resolve_any(written) {
            Resolved::Found {
                global: Global::Data(d),
                rest,
                ..
            } if rest.is_empty() && self.kernel.data(d).new_type() => {
                let as_type = self.decl.type_names.borrow().iter().any(|n| n == written);
                (!as_type).then_some(d)
            }
            _ => None,
        }
    }

    /// The constructor that `written` names where a value is, a
    /// [`Self::new_type_alone`]'s included unless it can't be used here.
    pub(crate) fn ctor_in_value(&self, written: &str) -> Option<(DataId, usize)> {
        match self.named(written) {
            Some((Global::Ctor(d, c), _)) => Some((*d, *c)),
            Some((Global::Data(_), _)) => (self.new_type_alone(written))
                .filter(|d| self.abstract_outside(*d).is_none())
                .map(|d| (d, 0)),
            _ => None,
        }
    }

    /// The abstract type whose representation `global` is, if the
    /// declaration being elaborated is outside its home: one of its
    /// constructors, or one of its fields (`abstract_types.rs`); with what
    /// naming it does. [`Self::resolve`] doesn't find these, and
    /// [`Self::unknown`] says why.
    fn abstract_global(
        &self,
        global: Global,
    ) -> Option<(DataId, crate::abstract_types::Use<'static>)> {
        use crate::abstract_types::Use;
        match global {
            Global::Ctor(d, _) if self.abstract_outside(d).is_some() => Some((d, Use::Build)),
            Global::Def(id) => match self.abstract_field(id) {
                Some((d, _)) if self.abstract_outside(d).is_some() => Some((d, Use::Read(""))),
                _ => match self.abstract_ext(id) {
                    Some(d) if self.abstract_outside(d).is_some() => Some((d, Use::Ext)),
                    _ => None,
                },
            },
            _ => None,
        }
    }

    /// The theorem whose proof defined the local definition `key`, if any
    /// (D3736): what a proof defines (`t.go`, `t.go.inner`, the equations
    /// `t.go.eq1`, and in `def f` the helpers of a local theorem's proof,
    /// `f.lemma.go`) is private to that proof, since the proof is sealed
    /// and nothing outside it sees it. The outermost theorem of the chain
    /// of local definitions `key` is under. A local definition of a `def`
    /// or an `instance` isn't, whatever its type: their bodies compute, so
    /// what they use is part of what they are (`sumTo.go`).
    pub(crate) fn proof_private_owner<'k>(&self, key: &'k str) -> Option<&'k str> {
        if !self.tables.helper_keys.contains_key(key) {
            return None;
        }
        let mut owner = None;
        let mut end = key.len();
        while let Some(dot) = key[..end].rfind('.') {
            let prefix = &key[..dot];
            // Not an equation the compiler made (`f.eq2`, over its branches'
            // `f.eq2.ifTrue`): what a theorem has a proof of is written
            // `theorem`, and no local definition has such a name.
            let last = short(prefix);
            if let Some((Global::Def(id), _)) = self.scope.get(prefix)
                && self.kernel.def(id).theorem()
                && !crate::equations::reserved_local(last)
                && !last.contains('%')
            {
                owner = Some(prefix);
            }
            if !self.tables.helper_keys.contains_key(prefix) {
                break;
            }
            end = dot;
        }
        owner
    }

    /// The theorem whose proof defined the declaration with key `key`, for
    /// a command that names declarations from outside (`axioms`): such a
    /// name is private to that proof (D3736).
    pub fn proof_private_to(&self, key: &str) -> Option<String> {
        self.proof_private_owner(key)
            .map(|o| display(o).to_string())
    }

    /// [`Self::proof_private_owner`] of `key`, unless the declaration being
    /// elaborated is inside that theorem.
    pub(crate) fn proof_private_elsewhere<'k>(&self, key: &'k str) -> Option<&'k str> {
        let owner = self.proof_private_owner(key)?;
        let current = self.decl.owner.borrow().join(".");
        let inside = current
            .strip_prefix(owner)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'));
        (!inside).then_some(owner)
    }

    /// `E-PROOF-PRIVATE` at `span`, where the local definition `key` of the
    /// proof of `owner` is named outside that proof.
    pub(crate) fn proof_private_error(&self, span: Span, key: &str, owner: &str) -> Diagnostic {
        Diagnostic::error(
            "E-PROOF-PRIVATE",
            format!(
                "`{}` is defined inside the proof of `{}` and can be used only there",
                display(key),
                display(owner)
            ),
        )
        .with_label(span, "outside that proof")
        .with_note(
            "a theorem's proof is sealed, so what it defines is private to it; to use it \
             elsewhere, make it a top-level `theorem` or `def`",
        )
    }

    /// Whether `global` may be named only in the library: the constructors
    /// of `Effect.Effects` and the definitions that take a row apart, so that a
    /// program can't build, inspect, compare or branch on an effect-row
    /// parameter (docs/proposals/effect-polymorphism.md §5.C.2, D1122; not
    /// parametricity in the strong sense, as computation differs at the empty
    /// row by design). The type `Effect.Effects` itself can be named, to declare a type
    /// with a row parameter: without its constructors nothing can be done
    /// with a row but pass it on.
    pub(crate) fn is_internal(&self, global: Global) -> bool {
        use stitchwort_core::registry::Builtin;
        let registry = &self.kernel.env.registry();
        match global {
            Global::Ctor(d, _) => {
                registry.is_data(Builtin::Row, d) || registry.is_data(Builtin::Divergence, d)
            }
            // Whether a bare row may be partial is the elaborator's to say
            // (docs/proposals/partial-stage-3.md).
            Global::Data(d) => registry.is_data(Builtin::Divergence, d),
            Global::Def(id) => [
                Builtin::CompD,
                Builtin::DoneD,
                Builtin::BindDv,
                Builtin::BindAlwaysDv,
                Builtin::LiftD,
                Builtin::DelayD,
                Builtin::FoldCompD,
                Builtin::TranslateD,
                Builtin::CallD,
                Builtin::RowOp,
                Builtin::RowRes,
                Builtin::CompIn,
                Builtin::DoneIn,
                Builtin::BindIn,
                Builtin::BindAlwaysIn,
                Builtin::AlwaysIn,
                Builtin::LiftIn,
                Builtin::LowerIn,
                Builtin::WidenIn,
            ]
            .into_iter()
            .any(|b| registry.is_def(b, id)),
            _ => false,
        }
    }

    /// Whether `global` takes a computation apart: the constructors of
    /// `Effect.Comp` and the definitions that match on them. Outside the
    /// library they may be named only in a declaration whose result is erased
    /// (a proof or a type), so that no program depends on how a computation
    /// is represented (docs/proposals/proof-reification.md, D1145, stage R2).
    pub(crate) fn is_proof_only(&self, global: Global) -> bool {
        use stitchwort_core::registry::Builtin;
        let registry = &self.kernel.env.registry();
        match global {
            Global::Ctor(d, _) => registry.is_data(Builtin::Comp, d),
            Global::Def(id) => [
                Builtin::FoldComp,
                Builtin::Bind,
                Builtin::BindAlways,
                Builtin::BindAlwaysD,
                Builtin::Translate,
                Builtin::RunPure,
            ]
            .into_iter()
            .any(|b| registry.is_def(b, id)),
            _ => false,
        }
    }

    /// [`Elaborator::resolve`], finding library-internal declarations too.
    pub(crate) fn resolve_any(&self, written: &str) -> Resolved<'_> {
        // A name the compiler wrote for a declaration it has already found
        // (a shared-field update's constructors): exactly that key.
        if let Some(key) = written.strip_prefix(EXACT_KEY) {
            return match self.scope.entry(key) {
                Some((key, global, span)) => Resolved::Found {
                    global,
                    span,
                    key,
                    level: Level::Qualified,
                    rest: Vec::new(),
                },
                None => Resolved::Missing,
            };
        }
        let Some((first, after)) = written.split_once('.') else {
            return self.resolve_short(written, true);
        };
        let rest: Vec<&str> = after.split('.').collect();
        // A prelude type found as a default name, not imported: only its
        // own declaration's members are reached through it (D260).
        let mut members_only = false;
        let base: String = match qualifier(&CheckingLevels(self, true), first) {
            Qualifier::Std => STD.to_string(),
            Qualifier::Short(Resolved::Found { key, level, .. }) => {
                members_only = level == Level::Default;
                key.to_string()
            }
            Qualifier::Short(Resolved::Ambiguous(keys, level)) => {
                return Resolved::Ambiguous(keys, level);
            }
            Qualifier::Short(Resolved::Missing) => return Resolved::Missing,
            // A constructor, as a value of its type, followed by dot calls
            // (`Red.backFromRed` is `Color.backFromRed Red`). Only where
            // nothing else is called `first`: a namespace, type or
            // definition of that name is read as before. And only where the
            // type has the member: `False.elim` stays an unknown name, whose
            // notes say what to write (`h.impossible`), not a missing field
            // of `Bool`.
            Qualifier::Missing => {
                return match self.resolve_short(first, true) {
                    Resolved::Found {
                        global: global @ Global::Ctor(data, _),
                        span,
                        key,
                        level,
                        ..
                    } if {
                        let member = Self::member_key(&self.data_key(data), rest[0]);
                        self.scope.entry(&member).is_some()
                            || matches!(self.visible_extension(&member), Extension::Found(_))
                    } =>
                    {
                        Resolved::Found {
                            global,
                            span,
                            key,
                            level,
                            rest: rest.iter().map(|s| s.to_string()).collect(),
                        }
                    }
                    // The same, for a constructor of a type of this module that
                    // isn't checked yet: the dependencies are found before
                    // anything is, so `Red.back` has to link the use to
                    // `Color.back`, or the use may be checked first.
                    Resolved::Found {
                        global: global @ Global::Unchecked(item),
                        span,
                        key,
                        level,
                        ..
                    } if let Some(owner) = parent(key)
                        && self.unit.module.items[item].kind == crate::module::Kind::Data
                        && matches!(self.scope.entry(owner), Some((_, Global::Unchecked(o), _)) if o == item)
                        && {
                            let member = Self::member_key(owner, rest[0]);
                            self.scope.entry(&member).is_some()
                                || matches!(self.visible_extension(&member), Extension::Found(_))
                        } =>
                    {
                        Resolved::Found {
                            global,
                            span,
                            key,
                            level,
                            rest: rest.iter().map(|s| s.to_string()).collect(),
                        }
                    }
                    _ => Resolved::Missing,
                };
            }
            // An extension declared here, `def Grid.triple` for an imported
            // `Board as Grid`, makes `App.Board` a namespace of this module
            // from there on. A name that isn't in it means what it did
            // before that: a name in the project's `Board`, or an imported one.
            Qualifier::Own => {
                let own = format!("{}{first}", self.root());
                let found = self.resolve_in(&own, &rest, false);
                let beyond = || {
                    let levels = CheckingLevels(self, true);
                    let imported = levels.imported_namespaces(first).into_iter().map(Some);
                    match imported_or_ambiguous(&levels, first, imported.collect()) {
                        Qualifier::Imported(key) => self.resolve_in(&key, &rest, false),
                        _ => Resolved::Missing,
                    }
                };
                return match found {
                    Resolved::Missing => beyond(),
                    found => found,
                };
            }
            Qualifier::Project => first.to_string(),
            Qualifier::Library => format!("Std.{first}"),
            Qualifier::Imported(key) => key,
            // Each meaning of the qualifier, with the rest of the name.
            Qualifier::Ambiguous(keys) => {
                let keys = keys
                    .into_iter()
                    .flatten()
                    .map(|k| format!("{k}.{after}"))
                    .collect();
                return Resolved::Ambiguous(keys, Level::Import);
            }
        };
        self.resolve_in(&base, &rest, members_only)
    }

    /// The longest part of `rest` that names a declaration in `base`, or
    /// `base` itself; only its own members if `members_only`.
    fn resolve_in(&self, base: &str, rest: &[&str], members_only: bool) -> Resolved<'_> {
        for k in (0..rest.len()).rev() {
            let key = format!("{base}.{}", rest[..=k].join("."));
            let key = alias_target(&key).unwrap_or(key);
            if let Some((key, global, span)) = self.scope.entry(&key) {
                if members_only && (k > 0 || !self.scope.is_member(key)) {
                    return Resolved::Missing;
                }
                return Resolved::Found {
                    global,
                    span,
                    key,
                    level: Level::Qualified,
                    rest: rest[k + 1..].iter().map(|s| s.to_string()).collect(),
                };
            }
            // A function another namespace adds to the type, as `x.f` finds
            // it.
            match self.visible_extension(&key) {
                Extension::Found(ext) => {
                    if let Some((key, global, span)) = self.scope.entry(&ext) {
                        return Resolved::Found {
                            global,
                            span,
                            key,
                            level: Level::Qualified,
                            rest: rest[k + 1..].iter().map(|s| s.to_string()).collect(),
                        };
                    }
                }
                Extension::Ambiguous(keys) => return Resolved::Ambiguous(keys, Level::Qualified),
                Extension::Missing => {}
            }
        }
        // Nor a namespace inside it (`Nat.Divides…`).
        if members_only && self.scope.is_namespace(&format!("{base}.{}", rest[0])) {
            return Resolved::Missing;
        }
        match self.scope.entry(base) {
            Some((key, global, span)) => Resolved::Found {
                global,
                span,
                key,
                level: Level::Qualified,
                rest: rest.iter().map(|s| s.to_string()).collect(),
            },
            None => Resolved::Missing,
        }
    }

    /// The keys of the constructors and operations named `x`, whatever
    /// owns them.
    pub(crate) fn followers_named(&self, x: &str) -> impl Iterator<Item = &String> {
        self.scope.note(|| Ask::Followers(x.to_string()));
        self.scope.followers.get(x).into_iter().flatten()
    }

    /// A short name, at the first level that has it. Constructors and
    /// operations are found only with `followers`.
    pub(crate) fn resolve_short(&self, x: &str, followers: bool) -> Resolved<'_> {
        self.resolve_short_in(x, followers, true)
    }

    /// [`resolve_short`](Self::resolve_short), with or without this file's
    /// imports: an import's own path is read without them.
    ///
    /// Something internal to the library ([`Self::is_internal`]) is what `x`
    /// means only where nothing else is called that: `import Std.Effect
    /// (Effects)` brings an `Empty` no program can use.
    fn resolve_short_in(&self, x: &str, followers: bool, imports: bool) -> Resolved<'_> {
        if x.starts_with('%') {
            return Resolved::Missing;
        }
        let mut internal: Option<(&str, Global, Span, Level)> = None;
        for level in [
            Level::Module,
            Level::Import,
            Level::Wildcard,
            Level::Default,
        ] {
            if !imports && matches!(level, Level::Import | Level::Wildcard) {
                continue;
            }
            // The first candidate, and any others that are different things
            // (the same thing reached twice isn't ambiguous).
            let mut first: Option<(&str, Global, Span)> = None;
            let mut others: Vec<&str> = Vec::new();
            self.candidates(level, x, followers, &mut |key| {
                let Some((key, global, span)) = self.scope.entry(key) else {
                    return;
                };
                if !self.unit.loading_prelude && self.is_internal(global) {
                    internal.get_or_insert((key, global, span, level));
                    return;
                }
                match first {
                    None => first = Some((key, global, span)),
                    Some((_, g, _)) if g == global => {}
                    Some(_) => {
                        if !others
                            .iter()
                            .any(|k| self.scope.entry(k).is_some_and(|(_, g, _)| g == global))
                        {
                            others.push(key);
                        }
                    }
                }
            });
            match first {
                None => continue,
                Some((key, global, span)) if others.is_empty() => {
                    return Resolved::Found {
                        global,
                        span,
                        key,
                        level,
                        rest: Vec::new(),
                    };
                }
                Some((key, ..)) => {
                    let mut keys: Vec<String> = std::iter::once(key)
                        .chain(others)
                        .map(str::to_string)
                        .collect();
                    keys.sort();
                    return Resolved::Ambiguous(keys, level);
                }
            }
        }
        match internal {
            Some((key, global, span, level)) => Resolved::Found {
                global,
                span,
                key,
                level,
                rest: Vec::new(),
            },
            None => Resolved::Missing,
        }
    }

    /// The constructors of the short name `x` that this file's imports or
    /// the prelude bring, at the first of those levels that has any: what
    /// a constructor of this file named `x` hides.
    pub(crate) fn imported_constructors(&self, x: &str) -> Vec<String> {
        for level in [Level::Import, Level::Wildcard, Level::Default] {
            let mut keys: Vec<String> = Vec::new();
            self.candidates(level, x, true, &mut |key| {
                let is_ctor = matches!(
                    self.scope.get(key),
                    Some((
                        Global::Ctor(..) | Global::Pending(_, crate::library::PendingKind::Ctor),
                        _
                    ))
                );
                if is_ctor && !keys.iter().any(|k| k == key) {
                    keys.push(key.to_string());
                }
            });
            if !keys.is_empty() {
                keys.sort();
                return keys;
            }
        }
        Vec::new()
    }

    /// What the short name `x` means here, and what it would have meant at
    /// a later level, which the first hides: the meaning's key and level,
    /// then each hidden key with the namespace whose `import … (..)` or
    /// prelude brings it. Empty when nothing is hidden or `x` is ambiguous.
    pub(crate) fn hidden_meanings(&self, x: &str) -> Option<HiddenMeanings> {
        let Resolved::Found { key, level, .. } = self.resolve_short(x, true) else {
            return None;
        };
        let order = [
            Level::Module,
            Level::Import,
            Level::Wildcard,
            Level::Default,
        ];
        let at = order.iter().position(|l| *l == level)?;
        let mut hidden: Vec<(String, Level)> = Vec::new();
        for later in &order[at + 1..] {
            self.candidates(*later, x, true, &mut |k| {
                let internal = || {
                    let named = self.scope.get(k);
                    named.is_some_and(|(global, _)| self.is_internal(global))
                };
                if k != key && !hidden.iter().any(|(h, _)| h == k) && !internal() {
                    hidden.push((k.to_string(), *later));
                }
            });
        }
        hidden.sort();
        (!hidden.is_empty()).then(|| (key.to_string(), level, hidden))
    }

    /// The note for `x`, a constructor where a field's type was written,
    /// when it is also the name of a library type: which `x` means here,
    /// and how the type is written.
    pub(crate) fn constructor_hides_type_note(&self, x: &str) -> Option<String> {
        let (key, _, hidden) = self.hidden_meanings(x)?;
        let (library, _) = hidden.iter().find(|(k, _)| {
            k.starts_with("Std.") && matches!(self.scope.get(k), Some((Global::Data(_), _)))
        })?;
        Some(format!(
            "`{x}` here means the constructor `{}`, declared in this file; for the type, \
             write `{library}`",
            display(&key)
        ))
    }

    /// The note for `Eq`, which means nothing here, where another language
    /// has the interface that Stitchwort calls `DecEq`, or the type of
    /// equations. Not in [`OTHER_SYSTEMS`], since `Std.Eq` is a namespace, and
    /// not where a namespace of the project declares an `Eq` to import.
    pub(crate) fn comparing_interface(&self, word: &str) -> Option<String> {
        let own = |key: &str| short(key) == word && !key.starts_with("Std.");
        // From the project's index too: whether another namespace is loaded
        // depends on the run.
        let declared = || {
            self.scope.keys().any(|key| own(key))
                || !self.session.project.declaring(word).is_empty()
        };
        (matches!(word, "Eq" | "Std.Eq") && !declared()).then(|| {
            "the interface of the types whose values `==` compares is `DecEq`, and a function \
             asks for it with a parameter, `[auto decEq: DecEq a]`; an equation is written `x = y`"
                .to_string()
        })
    }

    /// `d`, with a note saying what the short name `x` means here when that
    /// hides another meaning at a later level, and how to reach the hidden
    /// one: for an error whose cause may be that the other was meant.
    pub(crate) fn with_hidden_note(&self, d: Diagnostic, x: &str) -> Diagnostic {
        let Some((key, level, hidden)) = self.hidden_meanings(x) else {
            return d;
        };
        let comes_with_owner = |k: &str| {
            matches!(
                self.scope.get(k),
                Some((Global::Ctor(..) | Global::Op(..), _))
            )
        };
        // The namespace and item an import of `k` names: a constructor
        // comes with its type, and an operation with its ability.
        let source = |k: &str| {
            let item = if comes_with_owner(k) {
                parent(k).unwrap_or(k)
            } else {
                k
            };
            (
                parent(item).unwrap_or("").to_string(),
                short(item).to_string(),
            )
        };
        let how = |k: &str, level: Level| {
            let (namespace, item) = source(k);
            match level {
                Level::Module => "declared in this module".to_string(),
                Level::Import => format!("from `import {namespace} ({item})`"),
                Level::Wildcard => format!("from `import {namespace} (..)`"),
                _ => "a default name".to_string(),
            }
        };
        let hidden_list: Vec<String> = hidden
            .iter()
            .map(|(k, level)| format!("`{}` ({})", display(k), how(k, *level)))
            .collect();
        let mut d = d.with_note(format!(
            "`{x}` here means `{}` ({}), which hides {}",
            display(&key),
            how(&key, level),
            hidden_list.join(" and ")
        ));
        // A name shown as `x` itself is written by its whole key
        // (`Std.Nat`): `x` is what means something else here.
        let write: Vec<String> = (hidden.iter())
            .map(|(k, _)| if display(k) == x { k } else { display(k) })
            .map(|k| format!("`{k}`"))
            .collect();
        d = d.with_note(format!(
            "to mean the hidden one, write {} in full, or narrow an import list so that only one import brings `{x}`",
            write.join(" or "),
        ));
        d
    }

    /// Calls `found` with the key of each candidate for short name `x` at
    /// `level`.
    fn candidates<'a>(
        &'a self,
        level: Level,
        x: &str,
        followers: bool,
        found: &mut dyn FnMut(&'a str),
    ) {
        if reads::on() {
            let file = self.current_file();
            let x = x.to_string();
            if followers {
                self.scope.note(|| Ask::Followers(x.clone()));
            }
            match level {
                Level::Module | Level::Default => self.scope.note(|| Ask::StdRoot(x)),
                // What a follower's owner is imported as is read from the
                // whole table.
                Level::Import => {
                    self.scope.note(|| Ask::Import(file, x));
                    self.scope.note(|| Ask::ImportTable(file));
                }
                Level::Wildcard => self.scope.note(|| Ask::Wildcard(file, x)),
                Level::Qualified => {}
            }
        }
        let followed = || {
            followers
                .then(|| self.scope.followers.get(x))
                .flatten()
                .into_iter()
                .flatten()
        };
        match level {
            // The module's own: a declaration at its root, or a constructor
            // or operation of a type or ability at its root.
            Level::Module => {
                let root = self.root();
                if root.is_empty() {
                    if let Some((key, ..)) = self.scope.entry(x) {
                        found(key);
                    }
                } else if self.unit.loading_prelude
                    && let Some(key) = self.scope.std_root.get(x)
                    && key.strip_prefix("Std.") == Some(x)
                {
                    found(key);
                } else if !self.unit.loading_prelude
                    && let Some((key, ..)) = self.scope.entry(&format!("{root}{x}"))
                {
                    found(key);
                }
                for key in followed() {
                    let owner = parent(key).unwrap_or("");
                    if owner.strip_prefix(root).is_some_and(|p| !p.contains('.')) {
                        found(key);
                    }
                }
            }
            Level::Import => {
                let imports = self.scope.imports.get(self.current_file());
                for (key, span) in imports.and_then(|t| t.get(x)).into_iter().flatten() {
                    self.scope.use_import(*span);
                    found(key);
                }
                let renamed = self.scope.renamed.get(self.current_file());
                for key in followed() {
                    let owner = parent(key).unwrap_or("");
                    // The type's or ability's own import is what brings its
                    // constructor or operation, under whatever name.
                    for (k, span) in imports.into_iter().flat_map(|t| t.values().flatten()) {
                        if k == owner {
                            self.scope.use_import(*span);
                        }
                    }
                    let imported = imports
                        .and_then(|t| t.get(short(owner)))
                        .is_some_and(|v| v.iter().any(|(k, _)| k == owner));
                    // A type imported under another name brings its
                    // constructors under their own names.
                    let renamed = || {
                        let file = self.current_file();
                        self.scope.note(|| Ask::Renamed(file, owner.to_string()));
                        renamed.and_then(|r| r.get(owner)).is_some_and(|locals| {
                            locals.iter().any(|l| self.visible_as_named(owner, l))
                        })
                    };
                    if (imported && self.visible_as(owner)) || renamed() {
                        found(key);
                    }
                }
            }
            Level::Wildcard => {
                let Some(table) = self.scope.wildcards.get(self.current_file()) else {
                    return;
                };
                if table.is_empty() {
                    return;
                }
                for (key, _) in table.get(x).into_iter().flatten() {
                    found(key);
                }
                for key in followed() {
                    let owner = parent(key).unwrap_or("");
                    let file = self.current_file();
                    self.scope
                        .note(|| Ask::Wildcard(file, short(owner).to_string()));
                    let brought = table
                        .get(short(owner))
                        .is_some_and(|v| v.iter().any(|(k, _)| k == owner));
                    if brought && self.visible_as(owner) {
                        found(key);
                    }
                }
            }
            // The default set, in a program: what `Std` declares at its
            // root, and its aliases.
            Level::Default if !self.unit.loading_prelude => {
                if let Some(key) = self.scope.std_root.get(x)
                    && PRELUDE.contains(&x)
                {
                    found(key);
                }
                for key in followed() {
                    let owner = parent(key).unwrap_or("");
                    let at_root = owner.strip_prefix("Std.").is_some_and(|p| !p.contains('.'));
                    // A library ability's operations aren't default: they
                    // are written `IO.print`, or imported (SW-134).
                    let is_op = matches!(
                        self.scope.get(key),
                        Some((
                            Global::Op(..) | Global::Pending(_, crate::library::PendingKind::Op),
                            _
                        ))
                    );
                    if at_root && !is_op && self.visible_as(owner) {
                        found(key);
                    }
                }
            }
            Level::Default | Level::Qualified => {}
        }
    }

    /// Whether the type or ability `owner` is what its short name means
    /// here, so its constructors or operations are visible (decision 6).
    fn visible_as(&self, owner: &str) -> bool {
        self.visible_as_named(owner, short(owner))
    }

    /// Whether the type or ability `owner` is what `local` means here.
    fn visible_as_named(&self, owner: &str, local: &str) -> bool {
        match self.resolve_short(local, false) {
            Resolved::Found { key, .. } => key == owner,
            // Constructors of each of two types that share a name are
            // ambiguous too, not unknown.
            Resolved::Ambiguous(keys, _) => keys.iter().any(|k| k == owner),
            Resolved::Missing => false,
        }
    }

    /// The key a declaration written `written` gets in the current module.
    /// Its qualifier is resolved like a name: into a type or namespace of
    /// the module's, or a new namespace. The library's namespaces can't be
    /// added to from a program (`E-STD-NAMESPACE`).
    pub(crate) fn declaration_key(&self, name: &ast::Name) -> Result<String> {
        let written = &name.text;
        let root = self.root();
        let Some((first, rest)) = written.split_once('.') else {
            return Ok(format!("{root}{written}"));
        };
        let refuse = |owner: &str| {
            let label = if owner == STD {
                "`Std` always means the standard library".to_string()
            } else {
                format!("`{first}` here means `{owner}`")
            };
            Diagnostic::error(
                "E-STD-NAMESPACE",
                format!(
                    "`{}` is a namespace of the standard library, which a program can't add to",
                    parent(written).unwrap_or(first)
                ),
            )
            .with_label(name.span, label)
            .with_note(format!(
                "define it in your own namespace, or without one: `{}`",
                short(written)
            ))
        };
        if first == STD {
            if self.unit.loading_prelude {
                return Ok(written.clone());
            }
            return Err(refuse(STD));
        }
        // A function for another project namespace's type is an extension,
        // declared in this namespace under the type's short name.
        if let Some(target) = self.extension_target(name) {
            let ty = &target[..target.len() - rest.len() - 1];
            return Ok(format!("{root}{}.{rest}", short(ty)));
        }
        // In a namespace, a declaration can't go in another's
        // (docs/proposals/multi-file.md §4.8, §11 P8), nor use its own
        // namespace's name as a qualifier.
        if !self.unit.loading_prelude && !root.is_empty() {
            let ns = self.current_namespace().unwrap_or("");
            match self.resolve_short(first, false) {
                Resolved::Found { key, .. }
                    if !key.starts_with(root) && !key.starts_with("Std.") =>
                {
                    let owner = self
                        .session
                        .project
                        .iter()
                        .filter(|q| key.starts_with(&format!("{q}.")))
                        .max_by_key(|q| q.len())
                        .map(String::as_str)
                        .or_else(|| parent(key))
                        .unwrap_or(key);
                    return Err(Diagnostic::error(
                        "E-FOREIGN-NAMESPACE",
                        format!("`{first}` belongs to namespace {owner}, and {ns} can't add to it"),
                    )
                    .with_label(name.span, format!("`{first}` here means `{key}`"))
                    .with_note(format!(
                        "name it in {ns} without the `{first}.` prefix, e.g. `{}`",
                        short(written)
                    )));
                }
                Resolved::Missing
                    if self.session.project.is_prefix(first)
                        || ns == first
                        || ns.starts_with(&format!("{first}.")) =>
                {
                    return Err(Diagnostic::error(
                        "E-FOREIGN-NAMESPACE",
                        format!(
                            "`{first}` is a namespace {}, and {ns} can't add to it",
                            if self.session.project.is_prefix(first) {
                                "of the project"
                            } else {
                                "of this file"
                            }
                        ),
                    )
                    .with_label(
                        name.span,
                        format!("`{first}` here means the namespace `{first}`"),
                    )
                    .with_note(self.unqualified_advice(written, first, rest)));
                }
                _ => {}
            }
        }
        // A library namespace is always available as a qualifier (§4.6), so
        // `Text.foo` means the library's `Text`, even without a type `Text`.
        let base = match self.resolve_short(first, false) {
            Resolved::Found { key, .. } => key.to_string(),
            _ if self.library_namespace(first, true) => format!("Std.{first}"),
            _ => format!("{root}{first}"),
        };
        if !self.unit.loading_prelude && base.starts_with("Std.") {
            return Err(refuse(&base));
        }
        // Two or more names of the library's: whichever is meant.
        if !self.unit.loading_prelude
            && let Resolved::Ambiguous(keys, _) = self.resolve_short(first, false)
            && let Some((last, others)) = keys.split_last()
            && keys.iter().all(|key| key.starts_with("Std."))
        {
            return Err(refuse(&format!("{}` or `{last}", others.join("`, `"))));
        }
        Ok(format!("{base}.{rest}"))
    }

    /// For a declaration written with a namespace's full name (`def
    /// P.Grid.probe` in `P.Spec`), how to write it instead: for a function
    /// on a type, the type's short name and the function's (imported first
    /// if this file doesn't see the type by that name); otherwise without
    /// the namespace.
    fn unqualified_advice(&self, written: &str, first: &str, rest: &str) -> String {
        let Some((within, last)) = rest.rsplit_once('.') else {
            // A type named like its namespace is meant as often as not.
            let ty = format!("{first}.{}", short(first));
            if self.current_namespace() != Some(first)
                && matches!(self.scope.get(&ty), Some((global, _)) if self.is_type_former(global))
            {
                return format!(
                    "{}; for a function of this file's own namespace, write `{rest}`",
                    renamed_extension(&ty, first, short(first), rest)
                );
            }
            return format!("declarations go in the file's own namespace: write `{rest}`");
        };
        let ty_written = &written[..written.len() - last.len() - 1];
        if let Resolved::Found {
            key, global, rest, ..
        } = self.resolve(ty_written)
            && rest.is_empty()
            && self.is_type_former(global)
        {
            let ty = short(key);
            let owner = self.longest_namespace(key, false);
            let sees = matches!(
                self.resolve_short(ty, false),
                Resolved::Found { key: k, .. } if k == key
            );
            return match owner {
                Some(owner)
                    if self.session.project.is_prefix(ty)
                        && owner.as_str() != self.current_namespace().unwrap_or("") =>
                {
                    renamed_extension(key, &owner, ty, last)
                }
                Some(owner)
                    if !sees && owner.as_str() != self.current_namespace().unwrap_or("") =>
                {
                    format!(
                        "to add `{last}` to `{key}`, import the type with `import {owner} ({ty})` \
                         and write `{ty}.{last}`"
                    )
                }
                _ => format!("write `{ty}.{last}`"),
            };
        }
        if self.scope.is_namespace(&format!("{}{within}", self.root())) {
            return format!("declarations go in the file's own namespace: write `{rest}`");
        }
        format!("declarations go in the file's own namespace: write `{last}`")
    }

    /// The key that a declaration written `T.f` stands for, if it adds `f`
    /// to a type `T` of another project namespace (docs/proposals/
    /// extending-types.md §6): `T.f`'s key in `T`'s namespace. Such a
    /// declaration is an extension, declared in this file's namespace.
    pub(crate) fn extension_target(&self, name: &ast::Name) -> Option<String> {
        if self.unit.loading_prelude || self.root().is_empty() {
            return None;
        }
        let (first, rest) = name.text.split_once('.')?;
        let Resolved::Found { key, global, .. } = self.resolve_short(first, false) else {
            return None;
        };
        if key.starts_with("Std.") || !self.is_type_former(global) {
            return None;
        }
        let owner = self.longest_namespace(key, false)?;
        (Some(owner.as_str()) != self.current_namespace()).then(|| format!("{key}.{rest}"))
    }

    /// Whether `decl`, written `name`, may add `target` to another project
    /// namespace's type: it's a function or theorem, and the type's own
    /// namespace has no `f` (that one always wins, so the clash is an error
    /// here, where the type's namespace is already checked).
    pub(crate) fn check_extension(
        &self,
        decl: &ast::Decl,
        name: &ast::Name,
        target: &str,
    ) -> Result<()> {
        let ns = self.current_namespace().unwrap_or("");
        let (first, _) = name.text.split_once('.').unwrap_or((&name.text, ""));
        let ty = &target[..target.len() - (name.text.len() - first.len())];
        let owner = self.longest_namespace(ty, false).unwrap_or_default();
        if !matches!(decl, ast::Decl::Signature { .. }) {
            return Err(Diagnostic::error(
                "E-FOREIGN-NAMESPACE",
                format!(
                    "`{first}` belongs to namespace {owner}, and {ns} can add only functions to it"
                ),
            )
            .with_label(name.span, format!("`{first}` here means `{ty}`"))
            .with_note(format!(
                "a namespace can add functions and theorems to another namespace's type, \
                 but not types; name it in {ns} without the `{first}.` prefix, e.g. `{}`",
                short(&name.text)
            )));
        }
        if let Some((_, span)) = self.scope.get(target) {
            let mut d = Diagnostic::error(
                "E-EXTENSION-CLASH",
                format!("`{ty}` already has `{}`", short(target)),
            )
            .with_label(
                name.span,
                format!("this would add a second `{first}.{}`", short(target)),
            )
            .with_note(match self.made_with_its_type(target) {
                Some(made) => format!(
                    "{made}: give this one another name, or declare it beside the type, in {owner}"
                ),
                None => format!(
                    "`{target}` is declared in namespace {owner}, and a type's own functions come \
                     first: give this one another name"
                ),
            });
            if span.file == name.span.file {
                d = d.with_label(span, "declared here");
            }
            return Err(d);
        }
        Ok(())
    }

    /// Where nobody wrote the function `key`, `T.f`, since the compiler made
    /// it with the type `T`: how `T` comes to have it, for a message about
    /// the name.
    pub(crate) fn made_with_its_type(&self, key: &str) -> Option<String> {
        let ty = parent(key)?;
        let (Some((Global::Def(_), at)), Some((Global::Data(_), of))) =
            (self.scope.get(key), self.scope.get(ty))
        else {
            return None;
        };
        // What is written has a place of its own; what is made has the
        // whole of its type's declaration, or the type's name in it.
        if at.file != of.file || at.start > of.start || at.end < of.end {
            return None;
        }
        let member = short(key);
        Some(if crate::derive_index::NAMES.contains(&member) {
            format!(
                "every type whose constructors have no fields has `index`, `before`, `after` and \
                 some others by itself, so `{}` is written nowhere (`stitchwort doc {}` shows it)",
                display(key),
                display(key)
            )
        } else {
            format!(
                "the compiler makes `{member}` for `{}`, so it is written nowhere \
                 (`stitchwort doc {}` shows it)",
                display(ty),
                display(key)
            )
        })
    }

    /// The extension `T.f` means here, `target` being `T.f`'s key in `T`'s
    /// namespace (docs/proposals/extending-types.md §6): this namespace's
    /// own, else the one from a namespace this file imports with `(..)`
    /// (imports aren't passed on). Two of those are ambiguous.
    pub(crate) fn visible_extension(&self, target: &str) -> Extension {
        if self.unit.loading_prelude {
            return Extension::Missing;
        }
        if let Some(own) = self.current_namespace()
            && let Some(key) = self.scope.extensions_by(target, own).first()
        {
            return Extension::Found((*key).clone());
        }
        let file = self.current_file();
        self.scope.note(|| Ask::Extenders(file));
        let Some(imported) = self.scope.extenders.get(file) else {
            return Extension::Missing;
        };
        let mut seen: Vec<String> = (imported.namespaces.iter())
            .flat_map(|ns| self.scope.extensions_by(target, ns))
            .cloned()
            .collect();
        for (key, item) in imported.named.get(target).into_iter().flatten() {
            self.scope.use_import(*item);
            if !seen.contains(key) {
                seen.push(key.clone());
            }
        }
        match seen.len() {
            0 => Extension::Missing,
            1 => Extension::Found(seen.remove(0)),
            _ => {
                seen.sort();
                Extension::Ambiguous(seen)
            }
        }
    }

    /// The namespaces that add `target` to its type and that this file
    /// doesn't see, for suggesting an import.
    ///
    /// In a project, what the session has loaded depends on what else the
    /// run checks, so only the module's own namespace and those it depends
    /// on (loaded whatever the run) are taken from it; any other comes from
    /// the project's index, which is the same checked alone or whole: a
    /// definition written `T.f` in a namespace that doesn't declare `T`,
    /// whose `T` is the target's type ([`Question::Extends`]), in a
    /// namespace the module could import ([`Self::may_import`]).
    ///
    /// [`Question::Extends`]: crate::state::project_names::Question::Extends
    pub(crate) fn hidden_extenders(&self, target: &str) -> Vec<String> {
        let module = &self.unit.module;
        let Some(closure) = module.closure.as_deref() else {
            return self.loaded_extenders(target, |_| true);
        };
        let own = module.namespace.as_deref();
        let mut out = self.loaded_extenders(target, |ns| {
            Some(ns) == own || closure.iter().any(|c| c == ns)
        });
        for (ns, _) in self.session.project.extends(target) {
            if self.may_import(&ns) {
                out.push(ns);
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// For an unknown `T.f` or `x.f`, `target` being `T.f`'s key in `T`'s
    /// namespace: where a namespace this file doesn't import adds it, the
    /// note saying so, with the namespace and the item to import (`..` where
    /// only all of it can be: an import by name takes a function whose own
    /// name starts with a small letter, so not `Db.Homed`, a proposition).
    pub(crate) fn hidden_extender_note(&self, target: &str) -> Option<(String, String, String)> {
        let ns = self.hidden_extenders(target).into_iter().next()?;
        let (ty, member) = target.rsplit_once('.')?;
        let item = format!("{}.{member}", short(ty));
        if !stitchwort_syntax::extension_item(&item) {
            let note = format!(
                "`{ns}` adds `{item}`; import all of `{ns}` with `import {ns} (..)`: only a \
                 function whose name starts with a small letter can be imported from there by itself"
            );
            return Some((note, ns, "..".to_string()));
        }
        let note = format!(
            "`{ns}` adds `{item}`; import just it with `import {ns} ({item})`, or all of `{ns}` with `import {ns} (..)`"
        );
        Some((note, ns, item))
    }

    /// For an unknown `first.member` whose `first` names nothing here: the
    /// type `first` is, if this file sees a function another namespace adds
    /// to that type under the name `member` (by its imports of that
    /// namespace, as a dot call finds it) and only lacks the type's name.
    fn visible_extension_type(&self, first: &str, member: &str) -> Option<String> {
        let mut types: Vec<&str> = (self.scope.all_extended())
            .filter_map(|(_, target, _)| parent(target))
            .filter(|ty| short(ty) == first)
            .collect();
        types.sort_unstable();
        types.dedup();
        types
            .into_iter()
            .find(|ty| {
                !matches!(
                    self.visible_extension(&format!("{ty}.{member}")),
                    Extension::Missing
                )
            })
            .map(str::to_string)
    }

    /// For an ambiguous `T.f` (`keys`, at `level`), where `T` is a type and
    /// also, imported by name, the namespace holding the functions another
    /// namespace adds to that type (`import B (T)`, `B` declaring no `T`):
    /// the type's key, that namespace's key, and one of those functions
    /// (`f` itself if it is one).
    fn imported_additions(
        &self,
        name: &ast::Name,
        keys: &[String],
        level: Level,
    ) -> Option<(String, String, String)> {
        let (first, after) = name.text.split_once('.')?;
        if level != Level::Import {
            return None;
        }
        let imported = self.imported_namespaces(first);
        let suffix = format!(".{after}");
        let prefixes: Vec<&str> = (keys.iter())
            .filter_map(|k| k.strip_suffix(&suffix))
            .collect();
        let ns = *prefixes.iter().find(|k| imported.iter().any(|i| i == *k))?;
        let ty = *(prefixes.iter()).find(|k| **k != ns && self.scope.get(k).is_some())?;
        let (in_ns, in_ty) = (format!("{ns}."), format!("{ty}."));
        reads::for_diagnostic(|| {
            let mut members: Vec<&str> = (self.scope.all_extended())
                .filter_map(|(extension, target, _)| {
                    let member = extension.strip_prefix(&in_ns)?;
                    (target.strip_prefix(&in_ty) == Some(member)).then_some(member)
                })
                .collect();
            members.sort_unstable();
            let member = (members.iter().find(|m| **m == after)).or(members.first())?;
            Some((ty.to_string(), ns.to_string(), member.to_string()))
        })
    }

    /// [`Self::hidden_extenders`] from what the session has loaded, in the
    /// namespaces `keep` keeps.
    fn loaded_extenders(&self, target: &str, keep: impl Fn(&str) -> bool) -> Vec<String> {
        let mut out: Vec<String> = (self.scope.all_extensions_of(target).into_iter())
            .filter(|(_, ns)| keep(ns))
            .map(|(_, ns)| ns.to_string())
            .collect();
        out.sort();
        out.dedup();
        out
    }
}

/// What `T.f` means as an extension ([`Elaborator::visible_extension`]).
pub(crate) enum Extension {
    Found(String),
    Ambiguous(Vec<String>),
    Missing,
}

impl Elaborator {
    /// The key of data type `d`.
    pub(crate) fn data_key(&self, d: stitchwort_core::DataId) -> String {
        let data = self.kernel.data(d);
        if data.path().starts_with("Std.") {
            data.path().to_string()
        } else {
            data.name().to_string()
        }
    }

    /// Data type `d` as the compiler writes it in a declaration it
    /// generates: by its key, which no name of the program's can catch.
    pub(crate) fn exact_type(&self, d: stitchwort_core::DataId) -> String {
        format!("{EXACT_KEY}{}", self.data_key(d))
    }

    /// The key of `member` (a constructor, an operation, or a generated
    /// name) of the type or ability whose key is `owner`.
    pub(crate) fn member_key(owner: &str, member: &str) -> String {
        format!("{owner}.{member}")
    }

    /// Whether `global` is a type, a function returning one (`List`, a
    /// `def Grid: Type`), or an ability. A value of one has no fields, so
    /// `T.f` after it names a member of its namespace, not a field access.
    pub(crate) fn is_type_former(&self, global: Global) -> bool {
        match global {
            Global::Data(_) | Global::Ability(_) => true,
            Global::Def(id) => {
                let mut ty = self.kernel.def(id).ty().strip_loc();
                while let stitchwort_core::Term::Pi(_, _, _, cod, _) = ty {
                    ty = cod.strip_loc();
                }
                matches!(ty, stitchwort_core::Term::Sort(_))
            }
            _ => false,
        }
    }

    /// Whether the declaration named `key` is a proof: declared with
    /// `theorem`, or of a propositional type. Such a name proves something
    /// rather than being a value or function to use (SW-7213).
    pub(crate) fn is_proof_name(&self, key: &str) -> bool {
        match self.scope.get(key) {
            Some((Global::Def(id), _)) => {
                let def = self.kernel.def(id);
                def.theorem() || def.proof()
            }
            Some((Global::Pending(..), _)) => self
                .library_index()
                .is_some_and(|index| index.body_role(key) == Some(BodyRole::Theorem)),
            _ => false,
        }
    }

    /// Filters suggestion candidates by the kind of name wanted: a value
    /// (`Some(false)`) drops proofs, a proof (`Some(true)`) prefers proofs
    /// when any candidate is one, and an unknown kind (`None`) leaves the
    /// candidates as they were (SW-7213).
    pub(crate) fn filter_by_wanted<T>(
        &self,
        candidates: Vec<T>,
        key: impl Fn(&T) -> String,
        wanted: Option<bool>,
    ) -> Vec<T> {
        match wanted {
            Some(false) => self.without_proofs(candidates, key),
            Some(true) => self.prefer_proofs(candidates, key),
            None => candidates,
        }
    }

    fn select_by_wanted<T>(
        candidates: Vec<T>,
        is_proof: impl Fn(&T) -> bool,
        wanted: Option<bool>,
    ) -> Vec<T> {
        match wanted {
            Some(false) => candidates.into_iter().filter(|c| !is_proof(c)).collect(),
            Some(true) => {
                if candidates.iter().any(&is_proof) {
                    candidates.into_iter().filter(|c| is_proof(c)).collect()
                } else {
                    candidates
                }
            }
            None => candidates,
        }
    }

    /// Drops every proof candidate from `candidates`: the suggestions for an
    /// unknown name where a value or function is needed (SW-7213).
    pub(crate) fn without_proofs<T>(
        &self,
        candidates: Vec<T>,
        key: impl Fn(&T) -> String,
    ) -> Vec<T> {
        Self::select_by_wanted(candidates, |c| self.is_proof_name(&key(c)), Some(false))
    }

    /// Drops non-proof candidates from `candidates` when a proof candidate is
    /// present: the suggestions for an unknown name in a proof body more
    /// likely mean a lemma (SW-7213). With only non-proofs close, they are
    /// kept.
    pub(crate) fn prefer_proofs<T>(
        &self,
        candidates: Vec<T>,
        key: impl Fn(&T) -> String,
    ) -> Vec<T> {
        Self::select_by_wanted(candidates, |c| self.is_proof_name(&key(c)), Some(true))
    }

    /// The longest namespace prefix of `key` followed by `rest`, when one
    /// is longer than `key` alone and leaves a member after it:
    /// `("Std.Float.Theory", ["unitz"])` for `Std.Float` + `["Theory",
    /// "unitz"]`. `None` when the base itself is the last namespace.
    fn namespace_prefix<'rest>(
        &self,
        key: &str,
        rest: &'rest [String],
    ) -> Option<(String, &'rest [String])> {
        let mut prefix = key.to_string();
        let mut found = None;
        for (i, part) in rest.iter().enumerate() {
            prefix.push('.');
            prefix.push_str(part);
            if i + 1 < rest.len() && self.scope.is_namespace(&prefix) {
                found = Some((prefix.clone(), &rest[i + 1..]));
            }
        }
        found
    }

    /// `E-UNKNOWN-FIELD` for `T.member` where the type (or namespace) `key`
    /// has no `member`, with near misses among its members as suggestions.
    /// (One that exists but needs an import never gets here: `resolve`
    /// doesn't find the type's prefix for it, and `unknown` says what to
    /// import.)
    pub(crate) fn no_member(&self, name: &ast::Name, key: &str, member: &str) -> Diagnostic {
        let shown = if self.scope.stored(key).is_none() && self.scope.is_namespace(key) {
            self.written_namespace(key)
        } else {
            self.written(key)
        };
        let mut d = no_function(name.span, &shown, member);
        // A project and its main type often share a name: `Shop.Orders.first`
        // beside an imported type `Shop`.
        if let Some(namespace) = self.longest_namespace(&name.text, false)
            && let Some((first, _)) = name.text.split_once('.')
            && self.session.project.is_namespace(&namespace)
            && namespace != key
        {
            let written = &name.text[namespace.len() + 1..];
            let item = written.split('.').next().unwrap_or(written);
            // By another name where this file has one of that name.
            let taken = !matches!(self.resolve_short(item, true), Resolved::Missing);
            let (import, written) = match self.import_renamed(&format!("{namespace}.{item}")) {
                Some((import, renamed)) if taken => {
                    (import, format!("{renamed}{}", &written[item.len()..]))
                }
                _ => (format!("import {namespace} ({item})"), written.to_string()),
            };
            return d.with_note(format!(
                "`{namespace}` is a namespace of this project, but `{first}` is the type \
                 `{key}` in this file, which comes first: add `{import}` and write `{written}`",
            ));
        }
        let near = near_members(self.scope.keys().map(String::as_str), key, member);
        let meant = meaning_suggestions(key, member, |full| self.scope.get(full).is_some());
        let mut suggestions: Vec<String> = self.conversion_suggestions(key, member);
        if !meant.is_empty() {
            suggestions.extend(meant.iter().map(|m| format!("`{shown}.{m}`")));
        } else {
            suggestions.extend(near.iter().map(|m| format!("`{m}`")));
        }
        if suggestions.is_empty() {
            suggestions = (self.otherwise_named(key, member, None).iter())
                .map(|m| format!("`{shown}.{m}`"))
                .collect();
        }
        if !suggestions.is_empty() {
            d = d.with_note(format!("did you mean {}?", or_list(&suggestions)));
        } else if let Some(note) = reads::for_diagnostic(|| self.members_note(key, &shown, member))
        {
            d = d.with_note(note);
        }
        // Why the generated `T.iso` isn't there (D4016).
        if member == "iso"
            && let Some((Global::Data(data), _)) = self.scope.get(key)
            && let Some(why) = self.iso_refusal(data).filter(|w| !w.is_empty())
        {
            d = d.with_note(format!(
                "`{shown}` has no generated `iso` (its isomorphism with the tuple of its \
                 fields): {why}. Declare `def {shown}.iso` to give it one"
            ));
        }
        // Why the generated `T.ext` isn't there.
        if member == "ext"
            && let Some((Global::Data(data), _)) = self.scope.get(key)
            && let Some(note) = self.ext_refusal(data, &shown)
        {
            d = d.with_note(note);
        }
        // A function another namespace adds to the type, not imported here.
        if let Some((note, ns, item)) = self.hidden_extender_note(&format!("{key}.{member}")) {
            d = d.with_note(note).with_import(ns, item);
        }
        d
    }

    /// For an unknown `key.member` that no name there is a misspelling of,
    /// what it is likely to mean, three at most:
    /// - the same name with `Text` for another language's `String`;
    /// - for a conversion, named after what it takes (`ofText`, `fromText`)
    ///   or a `parse`, the functions that make the type from that
    ///   (`Date.read`);
    /// - the names that share the most words with it: `sound` for `eqSound`,
    ///   `callOrFail` for `orFailWith`. Two words, or all of a name's own:
    ///   one of several in common says little.
    ///
    /// `wanted` is [`Self::filter_by_wanted`]'s.
    pub(crate) fn otherwise_named(
        &self,
        key: &str,
        member: &str,
        wanted: Option<bool>,
    ) -> Vec<String> {
        const NAMED: usize = 3;
        let ours = with_text_for_string(member);
        if let Some(ours) = &ours
            && self.scope.get(&format!("{key}.{ours}")).is_some()
        {
            return vec![ours.clone()];
        }
        let member = ours.as_deref().unwrap_or(member);
        let source = match member {
            "parse" => Some("Text"),
            _ => (member.strip_prefix("of"))
                .or_else(|| member.strip_prefix("from"))
                .filter(|source| source.starts_with(|c: char| c.is_ascii_uppercase())),
        };
        if let Some(source) = source
            && let Some(index) = self.library_index()
        {
            let made = index.made_from(key, source);
            if (1..=NAMED).contains(&made.len()) {
                return made.into_iter().map(str::to_string).collect();
            }
        }
        let asked = name_words(member);
        let prefix = format!("{key}.");
        let mut alike: Vec<(usize, usize, &str)> = (self.scope.keys())
            .filter_map(|k| k.strip_prefix(&prefix))
            .filter(|m| !m.contains('.') && !m.starts_with('%'))
            .filter_map(|m| {
                let words = name_words(m);
                let shared = words.iter().filter(|w| asked.contains(w)).count();
                let telling = words.iter().any(|w| w.len() > 3 && asked.contains(w));
                (telling && (shared >= 2 || shared == words.len()))
                    .then(|| (asked.len() - shared.min(asked.len()), words.len(), m))
            })
            .collect();
        alike.sort_unstable();
        let alike = self.filter_by_wanted(alike, |(_, _, m)| format!("{prefix}{m}"), wanted);
        let best = alike.first().map(|(missing, ..)| *missing);
        let mut alike: Vec<_> = (alike.into_iter())
            .filter(|(missing, ..)| Some(*missing) == best)
            .collect();
        // `orFail`, and not the theorem `orFailSpec` about it as well.
        let functions = self.without_proofs(alike.clone(), |(_, _, m)| format!("{prefix}{m}"));
        if wanted.is_none() && !functions.is_empty() {
            alike = functions;
        }
        (alike.into_iter())
            .take(NAMED)
            .map(|(_, _, m)| m.to_string())
            .collect()
    }

    /// For an unknown `key.member` that no name there is a misspelling of:
    /// the names that have all its words (`lengthAppend` for
    /// `appendLength`), or else what functions there are, where they are few
    /// enough to read.
    fn members_note(&self, key: &str, shown: &str, member: &str) -> Option<String> {
        let prefix = format!("{key}.");
        let mut members: Vec<&str> = (self.scope.keys())
            .filter_map(|k| k.strip_prefix(&prefix))
            .filter(|m| !m.contains('.') && !m.starts_with('%'))
            .collect();
        members.sort_unstable();
        let asked = name_words(member);
        let mut alike: Vec<(usize, &str)> = (members.iter())
            .map(|m| (name_words(m), *m))
            .filter(|(words, _)| asked.iter().all(|w| w.len() > 2 && words.contains(w)))
            .map(|(words, m)| (words.len(), m))
            .collect();
        alike.sort_unstable();
        if !alike.is_empty() {
            let alike: Vec<String> = (alike.iter().take(3))
                .map(|(_, m)| format!("`{m}`"))
                .collect();
            return Some(format!("did you mean {}?", or_list(&alike)));
        }
        // One more than is listed: asking it of every name of a large namespace
        // takes milliseconds.
        let written = |function: bool, listed: usize| -> Vec<String> {
            (members.iter())
                .filter(|m| self.is_written(key, m, function))
                .take(listed + 1)
                .map(|m| format!("`{m}`"))
                .collect()
        };
        let functions = written(true, FUNCTIONS_LISTED);
        let note = match &functions[..] {
            [] => None,
            [one] => Some(format!("the one function in `{shown}` is {one}")),
            [init @ .., last] if init.len() < FUNCTIONS_LISTED => Some(format!(
                "the functions in `{shown}` are {} and {last}",
                init.join(", ")
            )),
            _ => None,
        }?;
        Some(match &written(false, CONSTANTS_LISTED)[..] {
            [one] => format!("{note}, and its one constant is {one}"),
            [init @ .., last] if init.len() < CONSTANTS_LISTED => format!(
                "{note}, and its constants are {} and {last}",
                init.join(", ")
            ),
            _ => note,
        })
    }

    /// Whether `key.member` is a function (or, without `function`, a
    /// constant) someone wrote: not a theorem, an instance, a field, a
    /// constructor, or what a type's declaration generates.
    fn is_written(&self, key: &str, member: &str, function: bool) -> bool {
        let full = format!("{key}.{member}");
        let field = || {
            matches!(self.scope.get(key), Some((Global::Data(d), _))
            if self.kernel.data(d).ctors().iter().any(|c| {
                c.fields.iter().any(|(f, _)| **f == *member)
            }))
        };
        match self.scope.get(&full) {
            Some((Global::Def(id), _)) => {
                let def = self.kernel.def(id);
                let owner = match self.scope.get(key) {
                    Some((Global::Data(d), _)) => Some(self.kernel.data(d).span()),
                    _ => None,
                };
                !self.is_proof_name(&full)
                    && !def.instance()
                    && owner != Some(def.span())
                    && matches!(def.ty().strip_loc(), stitchwort_core::Term::Pi(..)) == function
                    && !field()
            }
            Some((Global::Pending(..), _)) => {
                self.library_index()
                    .is_some_and(|index| index.is_written(&full, function))
                    && !field()
            }
            Some((Global::Unchecked(i), _)) => {
                let item = &self.unit.module.items[i];
                item.function == function
                    && item.kind == crate::module::Kind::Def
                    && !item.synonym
                    && !item.theorem
                    && !item.instance
            }
            _ => false,
        }
    }

    /// The other direction's name for a missing conversion `T.ofX`: the
    /// library spells `Int.ofNat` `Nat.toInt` (SW-3346). Empty when no
    /// `X.toT` is declared.
    fn conversion_suggestions(&self, key: &str, member: &str) -> Vec<String> {
        let Some(source) = member.strip_prefix("of").filter(|s| !s.is_empty()) else {
            return Vec::new();
        };
        let target = format!("to{}", short(key));
        for prefix in ["Std.", ""] {
            let full = format!("{prefix}{source}.{target}");
            if self.scope.get(&full).is_some() {
                return vec![format!("`{}`", display(&full))];
            }
        }
        Vec::new()
    }

    /// What `written` names, if it names one declaration exactly.
    pub(crate) fn named(&self, written: &str) -> Option<&(Global, Span)> {
        match self.resolve(written) {
            Resolved::Found { key, rest, .. } if rest.is_empty() => self.scope.stored(key),
            // Where a type is written, a type and constructors of its name
            // mean the type: no constructor can be one. A `new` type's name
            // anywhere else is its constructor
            // (docs/proposals/microtypes-2.md §4 (a)).
            Resolved::Ambiguous(keys, _) => {
                if self.decl.type_names.borrow().iter().any(|n| n == written)
                    && let Some(type_key) = self.only_type(&keys)
                {
                    return self.scope.stored(type_key);
                }
                let (type_key, ctor_key) = self.type_and_constructor(&keys)?;
                match self.scope.stored(type_key) {
                    Some((Global::Data(d), _)) if self.kernel.data(*d).new_type() => {
                        self.scope.stored(ctor_key)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether `keys`, an ambiguity, are a `new` type and its constructor,
    /// which [`Self::named`] tells apart by where the name is written.
    pub(crate) fn new_type_pair(&self, keys: &[String]) -> bool {
        self.type_and_constructor(keys)
            .is_some_and(|(type_key, _)| {
                matches!(self.scope.stored(type_key),
                Some((Global::Data(d), _)) if self.kernel.data(*d).new_type())
            })
    }

    /// For a definition `written` (a short name) finds, the declarations of
    /// the same name it hides: ones this file's `import`s and `(..)`
    /// imports would otherwise bring, or, for the namespace's own, the
    /// default (D3671: the file's own win, and a type mismatch says so).
    pub(crate) fn hidden_by(&self, written: &str) -> Option<String> {
        let (key, hidden) = self.hidden_definitions(written)?;
        Some(hides_text(written, key, &hidden))
    }

    /// The key of the declaration `written` (a short name) finds, and those
    /// [`Self::hidden_by`] says it hides, if any.
    pub(crate) fn hidden_definitions(&self, written: &str) -> Option<(&str, Vec<(Level, &str)>)> {
        if written.contains('.') {
            return None;
        }
        let Resolved::Found {
            key, level, global, ..
        } = self.resolve_short(written, false)
        else {
            return None;
        };
        let mut hidden: Vec<(Level, &str)> = Vec::new();
        for lower in [Level::Import, Level::Wildcard] {
            if lower <= level {
                continue;
            }
            self.candidates(lower, written, false, &mut |other| {
                if other != key && !hidden.iter().any(|(_, k)| *k == other) {
                    hidden.push((lower, other));
                }
            });
        }
        // A default name only an own definition hides (SW-6388): one
        // imported by name over it was asked for, so isn't a surprise, and
        // an own type named like a default one (`Pair`, `Result`) is common
        // enough that noting it on every error that uses it would be noise.
        if level == Level::Module && matches!(global, Global::Def(_)) {
            self.candidates(Level::Default, written, false, &mut |other| {
                if other != key && !hidden.iter().any(|(_, k)| *k == other) {
                    hidden.push((Level::Default, other));
                }
            });
        }
        (!hidden.is_empty()).then_some((key, hidden))
    }

    /// Which declaration `written` found, where, and the other
    /// declarations of that short name (a library one it hides, or
    /// constructors of other types).
    pub(crate) fn hiding_note(&self, written: &str) -> Option<String> {
        let Resolved::Found { key, .. } = self.resolve(written) else {
            return None;
        };
        let x = short(key);
        let library = self.scope.std_root_key(x).filter(|other| *other != key);
        let mut others: Vec<String> = self
            .scope
            .followers
            .get(x)
            .into_iter()
            .flatten()
            .filter(|other| *other != key)
            .map(|other| format!("`{}`", display(other)))
            .collect();
        others.dedup();
        if library.is_none() && others.is_empty() {
            return None;
        }
        let place = match parent(key) {
            Some(namespace) => format!(", declared in `{}`", display(namespace)),
            None => String::new(),
        };
        let mut note = format!("`{written}` here means `{}`{place}", display(key));
        if let Some(library) = library {
            note.push_str(&format!(
                "; it hides the library's `{}`, which is written `Std.{}`",
                display(library),
                display(library)
            ));
        }
        if !others.is_empty() {
            note.push_str(&format!(
                "; other constructors named `{x}`: {}",
                others.join(", ")
            ));
        }
        Some(note)
    }

    /// Why `name` doesn't name one declaration: it's ambiguous, followed by
    /// something its declaration doesn't have, or unknown.
    pub(crate) fn not_found(&self, name: &ast::Name) -> Diagnostic {
        self.not_found_in_call(name, CallSite::default())
    }

    /// [`Self::not_found`], with how many arguments the call around `name`
    /// writes when every one is positional ([`Self::unknown`]).
    fn not_found_in_call(&self, name: &ast::Name, call: CallSite) -> Diagnostic {
        match self.resolve_exact_in_call(name, call) {
            Err(d) if self.lacks_for_good(name) => d.with_certain(),
            Err(d) => d,
            Ok(_) => self.unknown_in_call(name, call),
        }
    }

    /// Whether `name`, which isn't found, is written `T.member` where nothing
    /// binds `T`, and is so of a type or a namespace that has no such member.
    /// As with a name that means nothing ([`Self::means_nothing_anywhere`]), no
    /// other way of checking the declaration gives it a meaning: tried under
    /// nested calls, `List.nosuch` was looked for five times more often a level,
    /// each time with what it may be a misspelling of (SW-9288).
    fn lacks_for_good(&self, name: &ast::Name) -> bool {
        self.unit.module.unbound.contains(&name.span)
            && match self.resolve(&name.text) {
                Resolved::Found {
                    global, key, rest, ..
                } => {
                    !rest.is_empty()
                        && (self.is_type_former(global)
                            || self.namespace_prefix(key, &rest).is_some())
                }
                _ => false,
            }
    }

    /// [`Elaborator::not_found`] for an expression's name, with a "did you
    /// mean" among `locals` and the unqualified names this file can write
    /// (imports included) when one is within the distance [`near_miss`]
    /// allows (docs/proposals/helpful-errors.md §5 rank 6). Only
    /// names already in scope are suggested; when the name needs an import,
    /// the import note says so instead. `argc` is the call's positional
    /// argument count, when the name is a call's head.
    pub(crate) fn not_found_with(
        &self,
        name: &ast::Name,
        locals: &[String],
        call: CallSite,
    ) -> Diagnostic {
        let d = self.not_found_in_call(name, call);
        // A note already says something better about this name (where the
        // library has it, how to import it, another language's word): a
        // spelling guess would be noise on top.
        if d.kind != stitchwort_syntax::Kind::UnknownName
            || name.text.contains('.')
            || !d.notes.is_empty()
        {
            return d;
        }
        let Some(best) = self.nearest_visible_name(&name.text, locals, call.proof) else {
            return d;
        };
        d.with_note(format!("did you mean `{best}`?"))
    }

    /// The nearest in-scope name `written` may be a misspelling of: a local
    /// in `locals`, or a short name this file can write (imports included),
    /// within the distance [`near_miss`] allows, the same rule as the field
    /// suggestion. The closest, then alphabetically, when several, and only
    /// of the kind `wanted` asks for when it is known. Only called on the
    /// error path.
    fn nearest_visible_name(
        &self,
        written: &str,
        locals: &[String],
        wanted: Option<bool>,
    ) -> Option<String> {
        let visible = reads::for_diagnostic(|| self.short_names_visible());
        let mut near: Vec<(usize, &str, bool)> = locals
            .iter()
            .map(|name| (name.as_str(), false))
            .chain(
                visible
                    .iter()
                    .map(|(name, key, ..)| (name.as_str(), self.is_proof_name(key))),
            )
            .filter(|(name, _)| *name != written && !name.starts_with('%'))
            .map(|(name, proof)| (edit_distance(name, written), name, proof))
            .filter(|&(distance, ..)| near_miss(distance, written))
            .collect();
        near.sort_unstable();
        near.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        let near = Self::select_by_wanted(near, |(_, _, is_proof)| *is_proof, wanted);
        near.first().map(|&(_, name, _)| name.to_string())
    }

    /// The meaning of `name`, which must name a declaration exactly: an
    /// error if it's unknown, ambiguous, or followed by field accesses.
    pub(crate) fn resolve_exact(&self, name: &ast::Name) -> Result<(Global, Span, String)> {
        self.resolve_exact_in_call(name, CallSite::default())
    }

    /// [`Self::resolve_exact`], with the call's positional argument count
    /// when `name` is an application's head, for the unknown-name hint.
    fn resolve_exact_in_call(
        &self,
        name: &ast::Name,
        call: CallSite,
    ) -> Result<(Global, Span, String)> {
        match self.resolve(&name.text) {
            Resolved::Found {
                global,
                span,
                key,
                rest,
                ..
            } if rest.is_empty() => Ok((global, span, key.to_string())),
            Resolved::Found {
                global, key, rest, ..
            } if self.is_type_former(global) => {
                let (key, rest) = self
                    .namespace_prefix(key, &rest)
                    .unwrap_or_else(|| (key.to_string(), &rest));
                Err(self.no_member(name, &key, &rest[0]))
            }
            Resolved::Found { key, rest, .. } => {
                if let Some((key, rest)) = self.namespace_prefix(key, &rest) {
                    return Err(self.no_member(name, &key, &rest[0]));
                }
                let message = format!("`{}` has no `{}`", display(key), rest.join("."));
                Err(Diagnostic::unknown_member(message.clone()).with_label(name.span, message))
            }
            // A `new` type's name, in a value or a pattern: its constructor.
            Resolved::Ambiguous(keys, _) if self.new_type_pair(&keys) => {
                let (_, ctor_key) = self
                    .type_and_constructor(&keys)
                    .expect("a `new` type's pair");
                let (global, span) = self.scope.stored(ctor_key).expect("in scope");
                if let Some((d, what)) = self.abstract_global(*global) {
                    return Err(self.abstract_error(d, name.span, what));
                }
                Ok((*global, *span, ctor_key.to_string()))
            }
            Resolved::Ambiguous(keys, level) => Err(self.ambiguous(name, &keys, level)),
            Resolved::Missing => Err(self.unknown_in_call(name, call)),
        }
    }

    /// How `key` is written here: by the name this file imports it under,
    /// if it has one (`import M (x as y)`); else without `Std.` unless that
    /// would mean something else.
    pub(crate) fn written(&self, key: &str) -> String {
        self.scope.while_printing(|| self.written_lookup(key))
    }

    fn written_lookup(&self, key: &str) -> String {
        for alias in self.aliases(key) {
            if matches!(
                self.resolve_any(&alias),
                Resolved::Found { key: k, rest, .. } if k == key && rest.is_empty()
            ) {
                return alias;
            }
        }
        self.written_in_full(key)
    }

    /// How `key` is written here, shortest first: its last name, or more of
    /// its path, as long as that means `key` here; else [`Self::written`].
    pub(crate) fn shortest_written(&self, key: &str) -> String {
        self.scope
            .while_printing(|| self.shortest_written_lookup(key))
    }

    fn shortest_written_lookup(&self, key: &str) -> String {
        let parts: Vec<&str> = display(key).split('.').collect();
        for k in (0..parts.len()).rev() {
            let short = parts[k..].join(".");
            if matches!(
                self.resolve_any(&short),
                Resolved::Found { key: found, rest, .. } if found == key && rest.is_empty()
            ) {
                return short;
            }
        }
        self.written(key)
    }

    /// Whether this file can write a name of the project in full, one that
    /// begins with `path`'s first part: not where that means something else
    /// here, as `Shop.Reminders.ask` in a file that has a type `Shop`.
    pub(crate) fn full_names_reach(&self, path: &str) -> bool {
        let first = path.split('.').next().unwrap_or(path);
        self.scope.while_printing(|| {
            matches!(
                qualifier(&CheckingLevels(self, true), first),
                Qualifier::Project | Qualifier::Std
            )
        })
    }

    /// The import that brings the namespace the project's `key` is declared
    /// in, and `key` as it is then written: `import Shop (Reminders)` and
    /// `Reminders.Nat.ask`, for a file in which `Shop` means something else
    /// ([`Self::full_names_reach`]). `None` if the namespace is in no other, or
    /// the file has another `Reminders`.
    pub(crate) fn import_of_namespace(&self, key: &str) -> Option<(String, String)> {
        let namespace = self.session.project.owner(key)?;
        let (parent, last) = namespace.rsplit_once('.')?;
        let free = matches!(self.resolve_short(last, true), Resolved::Missing);
        let written = &key[parent.len() + 1..];
        free.then(|| (format!("import {parent} ({last})"), written.to_string()))
    }

    /// The import that brings the project's `key` under a name of its own, and
    /// that name, for a file that already has another `ask`: `import
    /// Shop.Reminders (ask as remindersAsk)`. `None` for one inside a type.
    pub(crate) fn import_renamed(&self, key: &str) -> Option<(String, String)> {
        let (namespace, name) = key.rsplit_once('.')?;
        if !self.session.project.is_namespace(namespace) {
            return None;
        }
        let capital = |word: &str| {
            let mut letters = word.chars();
            (letters.next()).map(|c| c.to_uppercase().chain(letters).collect::<String>())
        };
        let last = short(namespace);
        let renamed = match name.starts_with(char::is_uppercase) {
            true => format!("{last}{name}"),
            false => {
                let mut letters = last.chars();
                let last: String = letters.next()?.to_lowercase().chain(letters).collect();
                format!("{last}{}", capital(name)?)
            }
        };
        Some((format!("import {namespace} ({name} as {renamed})"), renamed))
    }

    /// [`Self::written`], ignoring the names this file gives imports: for
    /// saying where a declaration is.
    fn written_in_full(&self, key: &str) -> String {
        self.scope
            .while_printing(|| self.written_in_full_lookup(key))
    }

    fn written_in_full_lookup(&self, key: &str) -> String {
        let short = display(key);
        match self.resolve_any(short) {
            Resolved::Found { key: k, rest, .. } if k == key && rest.is_empty() => {
                short.to_string()
            }
            _ => key.to_string(),
        }
    }

    /// How the namespace `key`, which has no declaration row of its own, is
    /// written here: its nearest declared prefix as [`Self::written`]
    /// followed by the namespace's remaining segments (`Std.Float.Theory`
    /// is `Float.Theory` under `import Std (Float)`).
    fn written_namespace(&self, key: &str) -> String {
        let mut dot = key.rfind('.');
        while let Some(i) = dot {
            let prefix = &key[..i];
            if self.scope.stored(prefix).is_some() {
                return format!("{}{}", self.written(prefix), &key[i..]);
            }
            dot = prefix.rfind('.');
        }
        key.to_string()
    }

    /// The key of definition `id`, as [`Self::declaration_key_of`].
    pub(crate) fn def_key(&self, id: DefId) -> String {
        self.declaration_key_of(Declaration::Def(id))
    }

    /// The key of `declaration`: its kernel name, with `Std.` for the
    /// library's.
    fn declaration_key_of(&self, declaration: Declaration) -> String {
        let (name, path) = match declaration {
            Declaration::Def(id) => {
                let def = self.kernel.def(id);
                (def.name(), def.path())
            }
            Declaration::Data(d) => {
                let data = self.kernel.data(d);
                (data.name(), data.path())
            }
        };
        key_from(name, path).to_string()
    }

    /// The data type among `keys`, if there is one and every other is a
    /// constructor or an operation.
    pub(crate) fn only_type<'a>(&self, keys: &'a [String]) -> Option<&'a str> {
        let mut types = keys
            .iter()
            .filter(|k| matches!(self.scope.get(k), Some((Global::Data(_), _))));
        let (type_key, None) = (types.next()?, types.next()) else {
            return None;
        };
        let member = |k: &String| match self.scope.get(k) {
            Some((Global::Ctor(..) | Global::Op(..), _)) => true,
            // Not checked yet: what is named under a type is its member.
            Some((Global::Unchecked(_), _)) => parent(k).is_some(),
            _ => false,
        };
        (keys.iter())
            .all(|k| k == type_key || member(k))
            .then_some(type_key)
    }

    /// The type and constructor among `keys`, if exactly two candidates are
    /// a type and one of its constructors with the same name: `type YUp =
    /// | YUp`. The type first.
    pub(crate) fn type_and_constructor<'a>(
        &self,
        keys: &'a [String],
    ) -> Option<(&'a str, &'a str)> {
        let [a, b] = keys else {
            return None;
        };
        let (ga, _) = self.scope.get(a)?;
        let (gb, _) = self.scope.get(b)?;
        // While its group is being declared a type has no constructors yet,
        // and its one, named like it (`T.T`), is a name of an unchecked item.
        let pending_ctor = |ty: &str, ctor: &str, g: Global| {
            matches!(g, Global::Unchecked(_))
                && ctor.strip_prefix(ty).and_then(|r| r.strip_prefix('.')) == Some(short(ty))
        };
        match (ga, gb) {
            (Global::Data(d), Global::Ctor(e, _)) if d == e => Some((a, b)),
            (Global::Ctor(e, _), Global::Data(d)) if d == e => Some((b, a)),
            (Global::Data(_), g) if pending_ctor(a, b, g) => Some((a, b)),
            (g, Global::Data(_)) if pending_ctor(b, a, g) => Some((b, a)),
            _ => None,
        }
    }

    /// Whether every one of `keys` is a constructor.
    fn all_constructors(&self, keys: &[String]) -> bool {
        keys.iter()
            .all(|k| matches!(self.scope.get(k), Some((Global::Ctor(..), _))))
    }

    /// Whether the key's declaration is in the file being checked.
    fn declared_in_file(&self, key: &str, file: stitchwort_syntax::FileId) -> bool {
        self.scope
            .get(key)
            .is_some_and(|(_, span)| span.file == file)
    }

    /// `E-AMBIGUOUS`, where an ambiguous name is used.
    pub(crate) fn ambiguous(&self, name: &ast::Name, keys: &[String], level: Level) -> Diagnostic {
        self.ambiguous_matching(name, keys, level, None)
    }

    /// [`Self::ambiguous`] for the constructor pattern `ctor` on a value of
    /// the data type `matched`, if `ctor` is ambiguous between constructors
    /// and one of them is `matched`'s: the error proposes that one.
    pub(crate) fn ambiguous_in_pattern(
        &self,
        ctor: &str,
        span: Span,
        matched: DataId,
    ) -> Option<Diagnostic> {
        let Resolved::Ambiguous(keys, level) = self.resolve(ctor) else {
            return None;
        };
        if !self.all_constructors(&keys) {
            return None;
        }
        let key = keys
            .iter()
            .find(|k| matches!(self.scope.get(k), Some((Global::Ctor(d, _), _)) if d == matched))?;
        let name = ast::Name {
            text: ctor.to_string(),
            span,
        };
        Some(self.ambiguous_matching(&name, &keys, level, Some(key)))
    }

    /// The shortest spelling of `key` that means it here, by its own path or
    /// by the name this file imports its type under.
    fn proposed_spelling(&self, key: &str) -> String {
        let imported = self.written(key);
        let own = self.shortest_written(key);
        if imported.len() < own.len() {
            imported
        } else {
            own
        }
    }

    /// [`Self::ambiguous`]. `matched` is the constructor, one of `keys`, of
    /// the type the name's pattern matches, when that is known.
    fn ambiguous_matching(
        &self,
        name: &ast::Name,
        keys: &[String],
        level: Level,
        matched: Option<&str>,
    ) -> Diagnostic {
        let shown: Vec<String> = keys
            .iter()
            .map(|k| format!("`{}`", self.written(k)))
            .collect();
        let same_named = self.type_and_constructor(keys);
        let additions = self.imported_additions(name, keys, level);
        let mut d = Diagnostic::error(
            "E-AMBIGUOUS",
            match &additions {
                Some((ty, ns, _)) => format!(
                    "`{}` in `{}` could mean `{ty}` or the namespace `{ns}`",
                    name.text.split('.').next().unwrap_or(&name.text),
                    name.text
                ),
                None => {
                    let meanings = format!("`{}` could mean {}", name.text, or_list(&shown));
                    // The type is in the message, not only in the label: of
                    // the errors with one message a file reports the first,
                    // and a use on another type needs another spelling.
                    match matched.and_then(parent) {
                        Some(ty) => format!(
                            "{meanings}; this one matches a value of type `{}`",
                            self.proposed_spelling(ty)
                        ),
                        None => meanings,
                    }
                }
            },
        );
        d = match same_named {
            Some((type_key, ctor_key)) => {
                let type_shown = self.written(type_key);
                let ctor_shown = self.written(ctor_key);
                d.with_label(
                    name.span,
                    format!("`{}` is both a type and its constructor", name.text),
                )
                .with_note(format!(
                    "`{type_shown}` names both the type and its constructor `{ctor_shown}`; \
                     where a type is written it means the type, and here a value is wanted, \
                     so write the constructor as `{ctor_shown}`, or rename it, as in \
                     `| Mk{ctor_short}`",
                    ctor_short = short(ctor_key),
                ))
            }
            None if self.all_constructors(keys) => {
                let own = keys
                    .iter()
                    .any(|k| self.declared_in_file(k, name.span.file));
                let proposed: Vec<String> = match matched {
                    Some(ctor) => vec![format!("`{}`", self.proposed_spelling(ctor))],
                    None => (keys.iter())
                        .map(|k| format!("`{}`", self.proposed_spelling(k)))
                        .collect(),
                };
                d.with_label(name.span, format!("write {}", or_list(&proposed)))
                    .with_note(if own {
                        "a constructor name means one thing in a file: qualify it with its type, \
                         or rename one of them. Types that share constructor names are best kept \
                         in separate files, so that only code that uses both has to import both"
                    } else {
                        "a constructor name means one thing in a file, also where the type is \
                         known: in a file that imports both types, write it with its type"
                    })
            }
            // Only the meanings that are declared: the type needn't have
            // the function its namespace's additions have.
            None if additions.is_some() => {
                let declared: Vec<String> = (keys.iter())
                    .filter(|k| self.scope.get(k).is_some())
                    .map(|k| format!("`{}`", self.written(k)))
                    .collect();
                let full = if declared.is_empty() {
                    &shown
                } else {
                    &declared
                };
                d.with_label(name.span, format!("write {} in full", or_list(full)))
            }
            // A full name wouldn't be read as one.
            None if let Some(key) = keys
                .iter()
                .find(|k| self.session.project.owner(k).is_some() && !self.full_names_reach(k)) =>
            {
                let d = d.with_label(name.span, "two imports bring this name");
                match self.import_renamed(key) {
                    Some((import, renamed)) => d.with_note(format!(
                        "import one of them under another name, `{import}`, and write `{renamed}`"
                    )),
                    None => d,
                }
            }
            None => d.with_label(name.span, format!("write {} in full", or_list(&shown))),
        };
        for key in keys {
            if let Some((_, span)) = self.scope.get(key)
                && span.file == name.span.file
            {
                d = d.with_label(span, format!("`{}` is declared here", display(key)));
            }
        }
        // A qualifier that an import brings as a namespace, and that means
        // something else here too.
        if let Some((first, after)) = name.text.split_once('.')
            && level == Level::Import
            && !self.qualifier_imports(first).is_empty()
        {
            let imported = self.imported_namespaces(first);
            let meanings: Vec<String> = keys
                .iter()
                .filter_map(|k| k.strip_suffix(&format!(".{after}")))
                .map(|k| {
                    if imported.iter().any(|i| i == k) {
                        format!("the namespace `{k}` (imported by name)")
                    } else if self.scope.get(k).is_some() {
                        format!("`{k}`")
                    } else {
                        format!("the namespace `{k}`")
                    }
                })
                .collect();
            d = d.with_note(match &additions {
                Some((ty, ns, member)) => {
                    let extender = parent(ns).unwrap_or(ns);
                    let item = format!("{}.{member}", short(ty));
                    let import = match stitchwort_syntax::extension_item(&item) {
                        true => format!(
                            "import them by name, `import {extender} ({item})`, or all of \
                             `{extender}`, `import {extender} (..)`,"
                        ),
                        false => {
                            format!("import all of `{extender}`, `import {extender} (..)`,")
                        }
                    };
                    format!(
                        "importing `{ns}` by name makes `{first}` a qualifier for the functions \
                         `{extender}` adds to `{ty}`, and an imported namespace never hides \
                         another meaning; to call them as `{first}.{member}` and with a dot, \
                         {import} in place of that item"
                    )
                }
                None => format!(
                    "`{first}` here could be {}; an imported namespace never hides another \
                     meaning, so write the full name, or import only one `{first}`",
                    or_list(&meanings)
                ),
            });
            for (_, span) in self.qualifier_imports(first) {
                if span.file == name.span.file {
                    d = d.with_label(span, format!("`{first}` imported here"));
                }
            }
        }
        if level == Level::Wildcard {
            // What to import by name: the name's first component (a type
            // used as a qualifier), or the type a constructor belongs to.
            let key = keys.first().map_or("", String::as_str);
            let follower = self
                .scope
                .followers
                .get(short(key))
                .is_some_and(|f| f.iter().any(|k| k == key));
            let (namespace, item) = if follower {
                let owner = parent(key).unwrap_or("");
                (parent(owner).unwrap_or(""), short(owner))
            } else {
                (
                    parent(key).unwrap_or(""),
                    name.text.split('.').next().unwrap_or(&name.text),
                )
            };
            d = d.with_note(format!(
                "both come in through `(..)` imports; to choose one, import it by name, e.g. `import {} ({item})`",
                display(namespace),
            ));
        }
        d
    }

    /// `E-UNKNOWN-NAME`, with the library's declarations of that short name
    /// as suggestions. `argc` is how many arguments the call around a bare
    /// name writes, when every one is positional: enough to tell apart
    /// library names of different arities (SW-3978).
    pub(crate) fn unknown(&self, name: &ast::Name, argc: Option<usize>) -> Diagnostic {
        self.unknown_in_call(
            name,
            CallSite {
                argc,
                ..CallSite::default()
            },
        )
    }

    /// [`Self::unknown`], with what the call site tells about the name.
    fn unknown_in_call(&self, name: &ast::Name, call: CallSite) -> Diagnostic {
        // Often built by a lookup that is only a guess and thrown away: its
        // scans for suggestions count only if the error is reported.
        let d = reads::for_diagnostic(|| self.unknown_in_call_worded(name, call));
        match self.means_nothing_anywhere(name, &d) {
            true => d.with_certain(),
            false => d,
        }
    }

    /// Whether `d`, the error for `name`, ends the tries: the program wrote
    /// `name` where nothing binds it, nothing in scope has it, and it isn't
    /// the name of a constructor, which the expected type may bring. No
    /// other way of checking the declaration gives it a meaning then, and
    /// trying them took a minute for a proof of 25 lines (SW-8667).
    fn means_nothing_anywhere(&self, name: &ast::Name, d: &Diagnostic) -> bool {
        d.kind == stitchwort_syntax::Kind::UnknownName
            && d.unknown_name_data() == Some(name.text.as_str())
            && self.is_unknown(name)
    }

    /// Whether nothing binds or declares `name`, as it is written there.
    pub(crate) fn is_unknown(&self, name: &ast::Name) -> bool {
        self.unit.module.unbound.contains(&name.span)
            && matches!(self.resolve(&name.text), Resolved::Missing)
            && !crate::RESERVED.contains(&name.text.as_str())
            && !self.scope.followers.contains_key(name.text.as_str())
    }

    fn unknown_in_call_worded(&self, name: &ast::Name, call: CallSite) -> Diagnostic {
        let CallSite { argc, proof, value } = call;
        if let Resolved::Found { global, key, .. } = self.resolve_any(&name.text)
            && !self.unit.loading_prelude
            && self.is_internal(global)
        {
            let d = Diagnostic::error(
                "E-STD-INTERNAL",
                format!("`{}` is internal to the standard library", display(key)),
            )
            .with_label(name.span, "only the standard library can name this")
            .with_note(
                "effect rows are made by the compiler from `{e}` and `{A | e}` in types; a program \
                 can pass an effect-row parameter on, but not build or inspect one",
            );
            // `Empty`, meant as the library's empty type, which isn't imported.
            return match self.scope.is_std_root(&name.text) {
                true => d.with_note(format!(
                    "if you meant `Std.{0}`, add `import Std ({0})`, or write `Std.{0}`",
                    name.text
                )),
                false => d,
            };
        }
        if let Resolved::Found { global, key, .. } = self.resolve_any(&name.text)
            && !self.unit.loading_prelude
            && self.is_proof_only(global)
        {
            return Diagnostic::error(
                "E-PROOF-ONLY",
                format!(
                    "`{}` takes a computation apart, so it can only be used in a proof",
                    display(key)
                ),
            )
            .with_label(
                name.span,
                "this declaration computes data, so this would run",
            )
            .with_note(
                "`Effect.Comp`'s constructors and eliminators may be used in a `theorem`, or a \
                 `def` whose type ends in `Prop` or a type: what it computes is never run",
            )
            .with_note(
                "a program passes computations as thunks `() -> {Fail} a` and observes them \
                 with a handler such as `Fail.toResult` or `Fail.orElse`",
            );
        }
        if let Resolved::Found { key, .. } = self.resolve_any(&name.text)
            && let Some(owner) = self.proof_private_elsewhere(key)
        {
            return self.proof_private_error(name.span, key, owner);
        }
        if let Resolved::Found {
            global: Global::Def(id),
            ..
        } = self.resolve_any(&name.text)
            && let Some((f, home)) = self.sealed_equation(id)
        {
            return self.unfold_sealed_error(f, &home, name.span);
        }
        if let Resolved::Found { global, .. } = self.resolve_any(&name.text)
            && let Some((d, what)) = self.abstract_global(global)
        {
            return match (what, global) {
                (crate::abstract_types::Use::Read(_), Global::Def(id)) => {
                    let field = self.abstract_field(id).map(|(_, f)| f).unwrap_or_default();
                    self.abstract_error(d, name.span, crate::abstract_types::Use::Read(&field))
                }
                _ => self.abstract_error(d, name.span, what),
            };
        }
        if let Some(context) = &self.unit.file_mode
            && name.text.contains('.')
            && let Some(d) = context.diagnostic(&name.text, name.span)
        {
            return d;
        }
        let mut d =
            Diagnostic::bare_unknown_name(name.text.clone()).with_label(name.span, "not in scope");
        if let Some(note) = other_systems_word(&name.text) {
            return d.with_note(note);
        }
        if let Some(d) = self.lost_to_a_syntax_error(&name.text, &d) {
            return d;
        }
        if let Some(note) = self.comparing_interface(&name.text) {
            return d.with_note(note);
        }
        if let Some(ours) = with_text_for_string(&name.text)
            && !name.text.contains('.')
            && (self.scope.keys()).any(|key| key.starts_with("Std.") && short(key) == ours)
        {
            d = d.with_note(format!(
                "did you mean `{ours}`? A string is a `Text` in Stitchwort"
            ));
        }
        // A constructor followed by a member of its type (`BirthYear.valid`
        // for `Key.valid`), where something else called `BirthYear` (a
        // namespace without `valid`) takes the name first, so the
        // constructor reading isn't tried: give the two forms that work.
        if let Some((prefix, member)) = name.text.split_once('.')
            && !member.contains('.')
            && let Resolved::Found {
                global: Global::Ctor(data, _),
                rest,
                ..
            } = self.resolve(prefix)
            && rest.is_empty()
        {
            let owner = self.data_key(data);
            if self
                .scope
                .entry(&Self::member_key(&owner, member))
                .is_some()
            {
                let owner = self.written(&owner);
                d = d.with_note(format!(
                    "`{prefix}` is {}: write `{owner}.{member} {prefix}` or `{prefix} |> .{member}`",
                    crate::a_type(&owner)
                ));
            }
        }
        // A library namespace that isn't a default name needs an import (D50),
        // and so does a prelude type's namespace beyond its own declaration
        // (D260).
        // A name of this module's own that starts a namespace the project
        // has below this one (`P.Own.Parse.Deep`, for `Parse.one` in
        // `P.Own`) is that namespace's, not the library's (SW-6320).
        let hiding = name.text.split_once('.').and_then(|(first, _)| {
            let key = format!("{}{first}", self.root());
            (!self.unit.loading_prelude
                && !self.root().is_empty()
                && self.scope.is_namespace(&format!("Std.{first}"))
                && self.session.project.is_prefix(&key))
            .then_some((first, key))
        });
        if let Some((first, key)) = hiding {
            d = d.with_note(format!(
                "`{key}` is now a namespace of this project, which hides the library's `{first}` \
                 here; write `Std.{first}…` in full for the library's, or rename the project's"
            ));
        } else if let Some((first, member)) = name.text.split_once('.')
            && !self.unit.loading_prelude
            && first != STD
            && self.scope.is_namespace(&format!("Std.{first}"))
        {
            let imported = self.imported_namespaces(first);
            if !imported.is_empty() {
                // The namespace is already here, so the name is what's wrong:
                // suggest its near misses instead of the import it has.
                let mut near: Vec<(usize, String, String)> = Vec::new();
                for key in &imported {
                    let prefix = format!("{key}.");
                    for m in self.scope.keys().filter_map(|k| k.strip_prefix(&prefix)) {
                        if m.contains('.') || m.starts_with('%') {
                            continue;
                        }
                        let distance = edit_distance(m, member);
                        if near_miss(distance, member) {
                            near.push((distance, format!("{first}.{m}"), format!("{key}.{m}")));
                        }
                    }
                }
                near.sort_unstable();
                near.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
                let near = self.filter_by_wanted(near, |(_, _, full)| full.clone(), proof);
                let meant: Vec<(String, String)> = imported
                    .iter()
                    .flat_map(|key| {
                        meaning_suggestions(key, member, |full| self.scope.get(full).is_some())
                            .into_iter()
                            .map(move |m| (format!("{first}.{m}"), format!("{key}.{m}")))
                    })
                    .collect();
                let meant = self.filter_by_wanted(meant, |(_, full)| full.clone(), proof);
                let near: Vec<String> = if meant.is_empty() {
                    near.iter()
                        .take(3)
                        .map(|(_, shown, _)| format!("`{shown}`"))
                        .collect()
                } else {
                    meant
                        .into_iter()
                        .map(|(shown, _)| format!("`{shown}`"))
                        .collect()
                };
                if !near.is_empty() {
                    d = d.with_note(format!("did you mean {}?", or_list(&near)));
                }
            } else {
                let full = format!("Std.{}", name.text);
                let prelude = matches!(
                    self.resolve_short(first, false),
                    Resolved::Found { level: Level::Default, key, .. } if key == format!("Std.{first}")
                );
                d = if self.deeper_library_name(&name.text).is_some() {
                    // `Path.from` is `Std.Http.Path`'s, not `Std.Path`'s,
                    // which has no `from`: said below.
                    d
                } else if prelude
                    && (self.scope.get(&full).is_some() || self.scope.is_namespace(&full))
                {
                    d.with_note(format!(
                        "`{}` needs `import Std ({first})`, or write it in full: `{full}`",
                        name.text
                    ))
                    // Why `IO.print` works without the import and `IO.simulate`
                    // doesn't (D260, docs/proposals/prelude-slim.md §3).
                    .with_note(format!(
                        "the prelude's `{first}` comes with its own constructors, fields and \
                         operations; the functions and theorems in its namespace need the import"
                    ))
                    .with_import(STD, first)
                } else {
                    d.with_note(format!(
                        "`{first}` is `Std.{first}`; add `import Std ({first})`, or write `{full}`"
                    ))
                    .with_import(STD, first)
                };
            }
        }
        // The name of something this file imports under another name.
        let mut has_other_name = false;
        if !self.unit.loading_prelude
            && let Some(renamed) = {
                reads::note_scan();
                self.scope.renamed.get(self.current_file())
            }
        {
            let (first, rest) = match name.text.split_once('.') {
                Some((first, rest)) => (first, format!(".{rest}")),
                None => (name.text.as_str(), String::new()),
            };
            let mut keys: Vec<(&String, &Vec<String>)> =
                renamed.iter().filter(|(k, _)| short(k) == first).collect();
            keys.sort();
            let shown: Vec<String> = keys
                .iter()
                .map(|(key, locals)| {
                    let local = format!("{}{rest}", locals[0]);
                    // `Board.size` where the type `Board` has no `size`.
                    let rest = match self.resolve(&local) {
                        Resolved::Found { rest: left, .. } if left.is_empty() => rest.as_str(),
                        _ => "",
                    };
                    format!("`{}{rest}` as `{}{rest}`", display(key), locals[0])
                })
                .collect();
            if !shown.is_empty() {
                has_other_name = true;
                d = d.with_note(format!(
                    "this file imports {}: write the name it has here",
                    or_list(&shown).replacen(" or ", " and ", 1)
                ));
            }
        }
        // The project's own comes before the library's: only it can be the
        // line `try:` offers. A library import beside the project's namespace
        // of the same name would clash with it.
        let mut in_project = false;
        // A namespace imported as a qualifier names nothing on its own.
        if !name.text.contains('.') && !self.unit.loading_prelude {
            let imported = self.imported_namespaces(&name.text);
            if let Some(key) = imported.first() {
                d = d.with_note(format!(
                    "`{}` is the namespace `{}`, imported as a qualifier: write `{}.x` for a name `x` in it",
                    name.text,
                    key,
                    name.text
                ));
                in_project = imported
                    .iter()
                    .any(|key| self.session.project.is_namespace(key));
            }
        }
        // A function another namespace adds to a type, which this file sees,
        // written through the type's name, which it doesn't import.
        if let Some((first, rest)) = name.text.split_once('.')
            && !self.unit.loading_prelude
            && d.import_data().is_none()
            && matches!(
                qualifier(&CheckingLevels(self, true), first),
                Qualifier::Missing
            )
            && let Some(ty) =
                self.visible_extension_type(first, rest.split('.').next().unwrap_or(rest))
            && let Some(owner) = self.longest_namespace(&ty, false)
        {
            d = d
                .with_note(format!(
                    "`{first}` is `{ty}`, which this file doesn't import: add `import {owner} ({first})`"
                ))
                .with_import(owner, first);
        }
        // A project namespace written by its last name, not imported.
        if let Some((first, _)) = name.text.split_once('.')
            && !self.unit.loading_prelude
            && matches!(
                qualifier(&CheckingLevels(self, true), first),
                Qualifier::Missing
            )
        {
            let suffix = format!(".{first}");
            let own = self.current_namespace().unwrap_or("");
            // Those sharing the most leading components with this one first.
            let mut found: Vec<(usize, &String)> = self
                .session
                .project
                .iter()
                .filter(|q| q.ends_with(&suffix))
                .map(|q| {
                    let shared = q
                        .split('.')
                        .zip(own.split('.'))
                        .take_while(|(a, b)| a == b)
                        .count();
                    (usize::MAX - shared, q)
                })
                .collect();
            found.sort();
            // `Desk.Schema` may be where `Schema.current` is declared, under
            // that whole name: then its `Schema` is what to import, and the
            // note below says so.
            let member = &name.text[first.len() + 1..];
            let deeper = member.split('.').next().unwrap_or(member);
            let elsewhere = !found.iter().any(|(_, q)| {
                self.declares_member(q, member)
                    || self.session.project.is_prefix(&format!("{q}.{deeper}"))
            }) && self.declared_elsewhere_note(&name.text).is_some();
            if !elsewhere && let Some((_, q)) = found.first() {
                let parent = &q[..q.len() - suffix.len()];
                let mut note =
                    format!("`{first}` is the namespace `{q}`: add `import {parent} ({first})`");
                if self.full_names_reach(q) {
                    note.push_str(&format!(", or write `{q}.{member}`"));
                }
                if found.len() > 1 {
                    let others: Vec<String> = found[1..]
                        .iter()
                        .take(2)
                        .map(|(_, q)| format!("`{q}`"))
                        .collect();
                    note.push_str(&format!(
                        " (other namespaces named `{first}`: {})",
                        others.join(", ")
                    ));
                }
                d = d.with_note(note).with_import(parent, first);
            }
        }
        if let Some(note) = self.beside_imported_note(&name.text) {
            d = d.with_note(note);
        }
        if d.import_data().is_none()
            && let Some((note, import)) = self.declared_elsewhere_note(&name.text)
        {
            d = d.with_note(note);
            if let Some((ns, first)) = import {
                d = d.with_import(ns, first);
            }
        }
        // A library name below its first level, `Client.overNet`, which is
        // `Std.Http.Client`'s.
        if d.import_data().is_none()
            && d.notes.is_empty()
            && let Some((note, import)) = self.deeper_library_name(&name.text)
        {
            d = d.with_note(note);
            if let Some((namespace, first)) = import {
                d = d.with_import(namespace, first);
            }
        }
        if !has_other_name && let Some((note, import)) = self.declared_in_project_note(&name.text) {
            in_project = true;
            d = d.with_note(note);
            if let Some((ns, item)) = import {
                d = d.with_import(ns, item);
            }
        }
        // A library type outside the prelude (D266).
        if !name.text.contains('.')
            && !self.unit.loading_prelude
            && self.scope.is_std_root(&name.text)
            && !self.scope.is_prelude(&name.text)
        {
            d = d.with_note(format!(
                "`{0}` is `Std.{0}`, which isn't in the prelude; add `import Std ({0})`, or write `Std.{0}`",
                name.text
            ));
            if !in_project {
                d = d.with_import(STD, name.text.clone());
            }
        }
        // A letter that nothing binds is a type variable or a parameter that
        // was left out, never a library name of one letter.
        let letter = matches!(name.text.as_bytes(), [b'a'..=b'z']);
        if !name.text.contains('.') && !letter {
            let mut keys: Vec<&String> = self
                .scope
                .keys()
                .filter(|k| {
                    k.starts_with("Std.")
                        && short(k) == name.text
                        && parent(k).is_some_and(|p| p.contains('.'))
                        // A local definition (`f.go`) is in the table only
                        // once its file has loaded, and no import brings it.
                        && !self.tables.helper_keys.contains_key(k.as_str())
                        && self.suggests_bare(k)
                        && !self.scope.get(k).is_some_and(|(global, _)| self.is_internal(global))
                })
                .collect();
            keys.sort_by_key(|k| self.written_in_full(k));
            if value && let Some(index) = self.library_index() {
                // A type isn't meant as a value with or without its
                // arguments, so they say nothing of it.
                keys.retain(|k| {
                    index.explicit_arity(k).is_none_or(|arity| arity == 0)
                        || index.body_role(k) == Some(BodyRole::Other)
                });
            }
            // Where the call stands tells a definition from a theorem: a
            // proof is wanted in a theorem's body, a value in a definition's
            // (`split ',' line` is `Text.split`, not the theorem
            // `DecEq.split`). Only among definitions and theorems: a type
            // could be meant in either, so its presence leaves the list
            // whole. And only when that leaves some candidate.
            if let Some(proof) = proof
                && let Some(index) = self.library_index()
            {
                let wanted = if proof {
                    BodyRole::Theorem
                } else {
                    BodyRole::Definition
                };
                let roles: Vec<Option<BodyRole>> =
                    keys.iter().map(|k| index.body_role(k)).collect();
                if roles
                    .iter()
                    .all(|r| matches!(r, Some(BodyRole::Definition | BodyRole::Theorem)))
                    && roles.contains(&Some(wanted))
                {
                    keys = keys
                        .into_iter()
                        .zip(roles)
                        .filter_map(|(k, r)| (r == Some(wanted)).then_some(k))
                        .collect();
                }
            }
            // A call's arguments tell apart the library names of different
            // arities (`print "hi"` fits `IO.print`, not `Std.Doc.print`,
            // which wants a document and a width): keep only the ones that
            // can take the arguments written. Only when every candidate's
            // written arity is known and exactly one matches, so a list is
            // never narrowed on a guess (SW-3978).
            if let Some(argc) = argc
                && keys.len() > 1
                && let Some(index) = self.library_index()
            {
                let mut fits: Vec<&String> = Vec::new();
                let mut unknown = false;
                for key in &keys {
                    match index.explicit_arity(key) {
                        Some(arity) if arity == argc => fits.push(key),
                        Some(_) => {}
                        None => unknown = true,
                    }
                }
                if !unknown && fits.len() == 1 {
                    keys = fits;
                }
            }
            let found: Vec<String> = keys.iter().map(|k| self.written_in_full(k)).collect();
            if let Some(first_key) = keys.first() {
                // The import path names the namespace in full: `written`
                // may drop the `Std.` that it needs (SW-403).
                let namespace = parent(first_key).unwrap_or(first_key);
                let first = &found[0];
                let shown: Vec<String> = found.iter().map(|k| format!("`{k}`")).collect();
                // A constructor of a library type outside the prelude comes
                // with its type (D266).
                let ty = namespace.strip_prefix("Std.").filter(|t| {
                    found.len() == 1
                        && !t.contains('.')
                        && !self.scope.is_prelude(t)
                        && self.scope.is_member(first)
                });
                if found.len() == 1 && !in_project {
                    d = d.with_import(namespace, name.text.clone());
                }
                d = d.with_note(match ty {
                    Some(t) => format!(
                        "the library has {}: write it in full, or `import Std ({t})`, or `import {namespace} ({})`",
                        or_list(&shown),
                        name.text
                    ),
                    None => format!(
                        "the library has {}: write it in full, or `import {namespace} ({})`",
                        or_list(&shown),
                        name.text
                    ),
                });
                // A dot call on a function looks in `Function` (D3859).
                if found.len() == 1 && namespace == "Std.Function" {
                    d = d.with_note(format!(
                        "on a function `f`, the dot call `f.{}` needs no import",
                        name.text
                    ));
                }
            }
        }
        d
    }

    /// For an unknown `T.f…` whose `T` means nothing here: the project
    /// namespace that declares `T.f`, with the note saying so, and, if there
    /// is only one, the import: the namespace and `T`, its item. `T` needn't
    /// be a type there: `def Items.table` alone makes `Items` a name that
    /// `import N (Items)` brings.
    fn declared_elsewhere_note(&self, name: &str) -> Option<(String, Option<(String, String)>)> {
        let (first, _) = name.split_once('.')?;
        if self.unit.loading_prelude
            || !matches!(
                qualifier(&CheckingLevels(self, true), first),
                Qualifier::Missing
            )
        {
            return None;
        }
        // `Items.first.id` reads a field of `Items.first`.
        let (declared, mut found) = std::iter::successors(Some(name), |n| parent(n))
            .take_while(|n| n.contains('.'))
            .find_map(|n| {
                let mut found = self.session.project.declaring(n);
                found.retain(|(ns, _)| self.brings(ns));
                (!found.is_empty()).then_some((n, found))
            })?;
        let (ns, _) = found.remove(0);
        let mut note = format!("`{ns}` declares `{declared}`: add `import {ns} ({first})`");
        let file = self.current_file();
        let everything = (self.unit.module.namespace.is_some())
            .then(|| self.scope.extenders.get(file))
            .flatten()
            .is_some_and(|e| e.namespaces.contains(&ns));
        if everything {
            note.push_str(&format!(
                ", since `import {ns} (..)` brings only names declared without a dot"
            ));
        }
        if !found.is_empty() {
            let others: Vec<String> = found
                .iter()
                .take(2)
                .map(|(q, _)| format!("`{q}`"))
                .collect();
            note.push_str(&format!(" (also declared in {})", others.join(", ")));
        }
        Some((note, found.is_empty().then(|| (ns, first.to_string()))))
    }

    /// Whether project namespace `ns` declares `member`, or `a` of a member
    /// `a.b`.
    fn declares_member(&self, ns: &str, member: &str) -> bool {
        std::iter::successors(Some(member), |n| parent(n)).any(|n| {
            (self.session.project.declaring(n).iter()).any(|(q, declared)| q == ns && declared == n)
        })
    }

    /// For an unknown `F.x` where this file imports a namespace `F`, and a
    /// definition is named like the namespace it is in (`def F.x` in `N.F`,
    /// so `N.F.F.x`): which of the two imports, `N (F)` and `N.F (F)`, the
    /// name needs. Both at once are ambiguous, so the note says to write one
    /// for the other.
    fn beside_imported_note(&self, name: &str) -> Option<String> {
        let (first, member) = name.split_once('.')?;
        if self.unit.loading_prelude {
            return None;
        }
        self.imported_namespaces(first).iter().find_map(|key| {
            if self.session.project.is_namespace(key) && self.declares_member(key, name) {
                let from = parent(key)?;
                return Some(format!(
                    "`{key}` declares `{name}`, and `{first}` here is `{key}` itself: write \
                     `import {key} ({first})` in place of `import {from} ({first})`, or write \
                     `{key}.{name}`"
                ));
            }
            let outer = parent(key)?;
            (short(outer) == first
                && self.session.project.is_namespace(outer)
                && self.declares_member(outer, member))
            .then(|| {
                format!(
                    "`{first}` here is only the names of `{outer}` that start `{first}.`: write \
                     `{outer}.{member}`"
                )
            })
        })
    }

    /// Whether the first part of `name` means nothing in this file, so that
    /// an import could bring it.
    pub(crate) fn means_nothing(&self, name: &str) -> bool {
        let first = name.split('.').next().unwrap_or(name);
        matches!(
            qualifier(&CheckingLevels(self, true), first),
            Qualifier::Missing
        )
    }

    /// For the ability `name` of a row, which means nothing here: the
    /// project namespaces that declare it, as [`Self::declared_in_project_note`]
    /// says it of any name.
    pub(crate) fn project_ability(&self, name: &str) -> Option<(String, Option<(String, String)>)> {
        let mut found = self.session.project.declaring(name);
        found.retain(|(ns, _)| self.session.project.declares_ability(ns, name) && self.brings(ns));
        let first = name.split('.').next().unwrap_or(name);
        let (ns, _) = found.first()?;
        if found.len() == 1 {
            let note = format!("`{ns}` declares `{name}`: add `import {ns} ({first})`");
            return Some((note, Some((ns.clone(), first.to_string()))));
        }
        let shown: Vec<String> = (found.iter().take(3))
            .map(|(ns, _)| format!("`{ns}`"))
            .collect();
        let note = format!(
            "`{name}` is declared in {}: import the one you mean, as in `import {ns} ({first})`",
            or_list(&shown).replacen(" or ", " and ", 1)
        );
        Some((note, None))
    }

    /// Whether `import ns (…)` in this file would import from project
    /// namespace `ns`: it makes no cycle, and the path doesn't mean
    /// something of this namespace's own.
    pub(crate) fn brings(&self, ns: &str) -> bool {
        self.makes_no_cycle(ns)
            && import_target(&CheckingLevels(self, false), ns, self.root()).as_deref() == Some(ns)
    }

    /// For an unknown `name` without a dot: the project namespaces that
    /// declare it, or a type with a constructor of that name, with the note
    /// saying so, and the import (namespace and item) if there is only one.
    /// Only namespaces this file could import from ([`Self::brings`]).
    fn declared_in_project_note(&self, name: &str) -> Option<(String, Option<(String, String)>)> {
        if name.contains('.') || self.unit.loading_prelude || self.only_tested() {
            return None;
        }
        let mut found = self.session.project.declaring(name);
        found.retain(|(ns, _)| self.brings(ns));
        // Importing a type brings its constructors.
        let item = |declared: &str| parent(declared).unwrap_or(declared).to_string();
        if let [(ns, declared)] = &found[..] {
            let item = item(declared);
            let note = format!("`{ns}` declares `{declared}`: add `import {ns} ({item})`");
            return Some((note, Some((ns.clone(), item))));
        }
        let (ns, declared) = found.first()?;
        let shown: Vec<String> = (found.iter().take(3))
            .map(|(ns, declared)| format!("`{declared}` in `{ns}`"))
            .collect();
        let more = match found.len() - shown.len() {
            0 => String::new(),
            n => format!(" ({n} more not shown)"),
        };
        let note = format!(
            "the project declares {}{more}: import the one you mean, as in `import {ns} ({})`",
            or_list(&shown).replacen(" or ", " and ", 1),
            item(declared)
        );
        Some((note, None))
    }

    /// Whether a bare unknown name is worth suggesting the library name
    /// `key` for (SW-3445). A generated field accessor `T.f` is reached
    /// through a value (`a.f`) or written in full (`T.f`), so it is noise
    /// where a bare name was meant; likewise a definition living in the
    /// namespace of a type that isn't at the library's root, such as
    /// `Parse.OperatorTree.highest`; and a name generated from another
    /// declaration (an equation `f.eq.x`, `T.iso`). Constructors and types
    /// are always worth naming.
    fn suggests_bare(&self, key: &str) -> bool {
        if matches!(
            self.scope.get(key),
            Some((
                Global::Ctor(..)
                    | Global::Data(..)
                    | Global::Pending(_, crate::library::PendingKind::Ctor)
                    | Global::Pending(_, crate::library::PendingKind::Data),
                _,
            ))
        ) {
            return true;
        }
        // From the index, not the scope: whether a file is loaded mustn't
        // change which names a note lists (SW-7289).
        if self
            .library_index()
            .is_some_and(|index| index.is_accessor(key) || index.is_candidate(key))
        {
            return false;
        }
        parent(key)
            .is_none_or(|p| !self.is_data_key(p) || !p.trim_start_matches("Std.").contains('.'))
    }

    /// Whether `key` names a data type (including one this module declares
    /// and hasn't checked yet).
    fn is_data_key(&self, key: &str) -> bool {
        match self.scope.get(key) {
            Some((Global::Data(..) | Global::Pending(_, crate::library::PendingKind::Data), _)) => {
                true
            }
            Some((Global::Unchecked(i), _)) => {
                self.unit
                    .module
                    .items
                    .get(i)
                    .is_some_and(|item| item.kind == crate::module::Kind::Data)
                    && !self.scope.is_member(key)
            }
            _ => false,
        }
    }

    /// Whether `key` names a constructor (including one this module declares
    /// and hasn't checked yet).
    fn is_ctor_key(&self, key: &str) -> bool {
        match self.scope.get(key) {
            Some((Global::Ctor(..), _)) => true,
            Some((Global::Pending(_, crate::library::PendingKind::Ctor), _)) => true,
            Some((Global::Unchecked(i), _)) => {
                self.unit
                    .module
                    .items
                    .get(i)
                    .is_some_and(|item| item.kind == crate::module::Kind::Data)
                    && self.scope.is_member(key)
            }
            _ => false,
        }
    }

    /// The constructors of types declared directly in `namespace` whose short
    /// name is `name`, sorted: what `import N (name)` imports when no
    /// declaration of `namespace` has that name (D3503).
    fn constructors_named(&self, namespace: &str, name: &str) -> Vec<String> {
        let prefix = format!("{namespace}.");
        let suffix = format!(".{name}");
        let mut keys: Vec<String> = self
            .scope
            .keys()
            .filter_map(|key| {
                let owner = key.strip_prefix(&prefix)?.strip_suffix(&suffix)?;
                (!owner.contains('.') && self.is_ctor_key(key)).then_some(key)
            })
            .cloned()
            .collect();
        keys.sort_unstable();
        keys
    }

    /// `E-AMBIGUOUS`: `import N (x)` names a constructor `x` of more than one
    /// type in `N`, so it names no one thing.
    fn ambiguous_import_ctor(&self, item: &ast::Name, keys: &[String]) -> Diagnostic {
        let shown: Vec<String> = keys.iter().map(|k| format!("`{}`", display(k))).collect();
        let types: Vec<String> = keys
            .iter()
            .filter_map(|k| parent(k))
            .map(short)
            .map(|t| format!("`{t}`"))
            .collect();
        let namespace = keys
            .first()
            .and_then(|k| parent(k))
            .and_then(parent)
            .map(display)
            .unwrap_or_default();
        Diagnostic::error(
            "E-AMBIGUOUS",
            format!("`{}` could mean {}", item.text, or_list(&shown)),
        )
        .with_label(item.span, "it is a constructor of more than one type")
        .with_note(format!(
            "`{}` is a constructor of {}: import the type you mean, as in `import {namespace} ({})`",
            item.text,
            or_list(&types),
            short(parent(&keys[0]).unwrap_or(&keys[0])),
        ))
    }

    /// Resolves the module's imports. An import of the library's is
    /// resolved before the module's qualified declarations are registered
    /// (`own: false`), and one of the module's own namespaces after them.
    pub(crate) fn add_imports(
        &mut self,
        imports: &[Import],
        own: bool,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let used = self.scope.used_imports();
        self.add_imports_noting(imports, own, diagnostics);
        self.scope.set_used_imports(used);
    }

    fn add_imports_noting(
        &mut self,
        imports: &[Import],
        own: bool,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        for import in imports {
            let namespace = match self.import_namespace(&import.path) {
                Some(namespace) => namespace,
                None if own => {
                    if let Some(context) = &self.unit.file_mode
                        && let Some(d) = context.diagnostic(&import.path.text, import.path.span)
                    {
                        diagnostics.push(d);
                        self.items_failed(import);
                        self.wildcard_failed(import);
                        continue;
                    }
                    // A namespace with syntax errors may have lost every
                    // name it declares, so the path itself isn't in scope:
                    // say why, once per imported name, rather than that
                    // there is no such namespace (§4.2).
                    if let Some(found) = self.import_unparsed_path(import) {
                        diagnostics.extend(found);
                        self.items_failed(import);
                        self.wildcard_failed(import);
                        continue;
                    }
                    let mut d = error(
                        "E-IMPORT-UNKNOWN",
                        import.path.span,
                        format!("there's no namespace `{}`", import.path.text),
                    )
                    .with_note("`import` takes a namespace, such as `List` or `Text`");
                    // The first component may be a name this file imports:
                    // an import's path isn't read through another import.
                    let first = import.path.text.split('.').next().unwrap_or_default();
                    let example = import.items.first().map_or("..", |i| i.name.text.as_str());
                    if !self.unit.loading_prelude
                        && first != STD
                        && self.scope.is_namespace(&format!("Std.{first}"))
                    {
                        d = d.with_note(format!(
                            "`{first}` is `Std.{first}`, which isn't a default name: write `import Std.{} ({example})`",
                            import.path.text
                        ));
                    } else if let Some(source) = imports
                        .iter()
                        .find(|i| i.items.iter().any(|n| n.local().text == first))
                    {
                        d = d.with_note(format!(
                            "`{first}` is imported in this file, but an import's namespace is never found through another import: write it in full, e.g. `import {}.{} ({example})`",
                            source.path.text, import.path.text
                        ));
                    } else if let Some(source) = imports
                        .iter()
                        .filter(|i| i.everything.is_some())
                        .find(|i| self.wildcard_brings(i, first))
                    {
                        d = d.with_note(format!(
                            "`{first}` comes in through `import {} (..)` in this file, but an import's namespace is never found through another import: write it in full, e.g. `import {}.{} ({example})`",
                            source.path.text, source.path.text, import.path.text
                        ));
                    }
                    diagnostics.push(d);
                    self.items_failed(import);
                    self.wildcard_failed(import);
                    continue;
                }
                None => continue,
            };
            // The prelude's namespaces are all its own.
            let is_own =
                self.unit.loading_prelude || !(namespace == STD || namespace.starts_with("Std."));
            if is_own != own {
                // A library namespace imported as a qualifier was added
                // before the module's qualified declarations: now that they
                // are, one of the module's own namespaces may hide it.
                if own {
                    self.own_namespace_clashes(import, &namespace, diagnostics);
                }
                continue;
            }
            if import.everything.is_some() {
                self.add_wildcard(import, &namespace, diagnostics);
                continue;
            }
            // The types this import names: each brings its constructors, so
            // naming one beside its type is accepted and adds nothing.
            let types: Vec<String> = import
                .items
                .iter()
                .filter_map(|whole| {
                    let key = format!("{namespace}.{}", whole.name.text);
                    self.is_data_key(&key).then_some(key)
                })
                .collect();
            let mut told_left_out = false;
            for whole in &import.items {
                let (name, item) = (&whole.name, whole.local());
                if name.text.contains('.') {
                    self.add_extension_import(&namespace, whole, diagnostics);
                    continue;
                }
                let mut key = format!("{namespace}.{}", name.text);
                // An item may be a namespace that declares no name of its
                // own (`import Std (Eq)`).
                if name.text.starts_with('%') {
                    diagnostics.push(self.import_unknown(&namespace, name));
                    continue;
                }
                if self.scope.get(&key).is_none() && !self.scope.is_namespace(&key) {
                    // A constructor by its short name, as a type brings its
                    // constructors: `import N (S)` imports just `S` (D3503).
                    match self.constructors_named(&namespace, &name.text).as_slice() {
                        [] => {
                            // What uses the name waits for this error, so it
                            // isn't reported again as unknown (§4.2).
                            self.item_failed(item);
                            match self.import_unparsed_at(&namespace, name) {
                                Some(d) => {
                                    diagnostics.push(d);
                                    self.item_failed(name);
                                }
                                None if let Some(d) =
                                    self.left_out_of_file_mode(import, &namespace) =>
                                {
                                    if !told_left_out {
                                        diagnostics.push(d);
                                    }
                                    told_left_out = true;
                                    self.item_failed(name);
                                }
                                None => {
                                    let mut d = self.import_unknown(&namespace, name);
                                    if let Some(note) =
                                        self.hides_project_namespace(import, &namespace)
                                    {
                                        d = d.with_note(note);
                                    }
                                    diagnostics.push(d);
                                }
                            }
                            continue;
                        }
                        [only] => {
                            let owner = parent(only).unwrap_or("");
                            if types.iter().any(|t| t == owner) {
                                // The type, named in this import, already
                                // brings it.
                                self.note_import(name, only);
                                continue;
                            }
                            key = only.clone();
                        }
                        many => {
                            diagnostics.push(self.ambiguous_import_ctor(name, many));
                            self.item_failed(item);
                            continue;
                        }
                    }
                }
                // A declaration of the module's own with this name would hide
                // the import completely.
                if let Resolved::Found {
                    level: Level::Module,
                    span,
                    ..
                } = self.resolve_short(&item.text, true)
                {
                    let imported = match &whole.alias {
                        Some(_) => format!("`{}` is imported as `{}`", name.text, item.text),
                        None => format!("`{}` is imported", item.text),
                    };
                    let message = match self.current_namespace() {
                        Some(namespace) if span.file != item.span.file => format!(
                            "{imported}, but `{}` is also defined in another file of namespace {namespace}",
                            item.text
                        ),
                        _ => format!("{imported}, but this file also defines `{}`", item.text),
                    };
                    // Written in full (`Std.List.length`): a full name works
                    // whatever the file imports, where `List.length` needs
                    // `import Std (List)`.
                    let write = if self.scope.get(&key).is_none() {
                        format!("`{key}.x` for a name `x` in that namespace")
                    } else {
                        format!("`{key}` where you mean that one")
                    };
                    diagnostics.push(
                        error("E-IMPORT-CLASH", item.span, message)
                            .with_label(span, "defined here, which would hide the import")
                            .with_note(format!("remove the import, and write {write}")),
                    );
                    continue;
                }
                // A namespace and not a declaration: a qualifier
                // (docs/proposals/import-aliases.md, D2072).
                let qualifier = self.scope.get(&key).is_none();
                if qualifier && own && self.own_namespace_clash(item, &key, diagnostics) {
                    continue;
                }
                self.note_import(name, &key);
                let file = self.current_file();
                if let Some(alias) = &whole.alias {
                    self.note_import(alias, &key);
                    if alias.text != name.text {
                        if self.scope.renamed.len() <= file {
                            self.scope.renamed.resize_with(file + 1, HashMap::default);
                        }
                        let locals = self.scope.renamed[file].entry(key.clone()).or_default();
                        if !locals.contains(&alias.text) {
                            locals.push(alias.text.clone());
                        }
                    }
                }
                let table = if qualifier {
                    &mut self.scope.qualifiers
                } else {
                    &mut self.scope.imports
                };
                if table.len() <= file {
                    table.resize_with(file + 1, HashMap::default);
                }
                let entry = table[file].entry(item.text.clone()).or_default();
                if entry.iter().any(|(k, _)| *k == key) {
                    diagnostics.push(
                        Diagnostic::warning(
                            "L-IMPORT-TWICE",
                            format!("`{}` is imported twice", display(&key)),
                        )
                        .with_label(item.span, "imported again here"),
                    );
                    continue;
                }
                entry.push((key, item.span));
            }
        }
    }

    /// `E-IMPORT-CLASH` if the namespace `key`, imported as the qualifier
    /// `item`, is hidden by a namespace of the module's own of that name
    /// (from `def Spec.f` in this module): the module's own names come
    /// first, as for any import.
    fn own_namespace_clash(
        &self,
        item: &ast::Name,
        key: &str,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> bool {
        if self.unit.loading_prelude || !CheckingLevels(self, true).own_namespace(&item.text) {
            return false;
        }
        let own = format!("{}{}", self.root(), item.text);
        let mut d = error(
            "E-IMPORT-CLASH",
            item.span,
            format!(
                "`{}` is imported as a namespace, but this module has its own `{}.…`",
                item.text, item.text
            ),
        );
        // Where the module's own namespace comes from: a declaration in it.
        let prefix = format!("{own}.");
        if let Some(span) = self
            .scope
            .entries
            .iter()
            .filter(|(k, _)| k.starts_with(&prefix))
            .map(|(_, (_, span))| *span)
            .min_by_key(|s| (s.file.index(), s.start))
        {
            d = d.with_label(
                span,
                format!(
                    "declared in `{}`, which would hide the import",
                    display(&own)
                ),
            );
        }
        diagnostics.push(d.with_note(format!(
            "`{0}.x` here means `{1}.x`; remove the import and write `{2}.x` for the imported one",
            item.text,
            display(&own),
            key
        )));
        true
    }

    /// [`Self::own_namespace_clash`] for the namespace items of a library
    /// import, which were added before the module's own namespaces were
    /// known: a clashing one is taken out again.
    fn own_namespace_clashes(
        &mut self,
        import: &Import,
        namespace: &str,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let file = self.current_file();
        for whole in &import.items {
            let item = whole.local();
            let key = format!("{namespace}.{}", whole.name.text);
            if !self.imported_namespaces(&item.text).contains(&key)
                || !self.own_namespace_clash(item, &key, diagnostics)
            {
                continue;
            }
            if let Some(entry) = self
                .scope
                .qualifiers
                .get_mut(file)
                .and_then(|t| t.get_mut(&item.text))
            {
                entry.retain(|(k, _)| *k != key);
            }
        }
    }

    /// The namespace an import's path names, resolved like a qualifier.
    /// Read without this file's imports, so import order never matters
    /// (docs/proposals/multi-file.md §4.5).
    pub(crate) fn import_namespace(&self, path: &ast::Name) -> Option<String> {
        import_target(&CheckingLevels(self, false), &path.text, self.root())
            .filter(|k| k == STD || self.scope.is_namespace(k))
    }

    /// What to say of an import that found nothing in `namespace`, one of
    /// this namespace's own names, where its path is a project namespace's
    /// full name too: with a type `Shop` here, `import Shop (x)` looks in
    /// the type.
    fn hides_project_namespace(&self, import: &Import, namespace: &str) -> Option<String> {
        let path = &import.path.text;
        if namespace == path || !self.session.project.is_namespace(path) {
            return None;
        }
        Some(format!(
            "`{path}` here is `{}`, not the project's namespace `{path}`: an import's path starts \
             from this namespace's own names, so give that another name to import from the namespace",
            display(namespace)
        ))
    }

    /// `E-FILE-MODE` for an import that found nothing in `namespace`, where
    /// this file is on its own and its path is a namespace of the project the
    /// file is in. That a file says `namespace Shop.Till` makes `Shop` a
    /// namespace here, with none of its names.
    fn left_out_of_file_mode(&self, import: &Import, namespace: &str) -> Option<Diagnostic> {
        let context = self.unit.file_mode.as_ref()?;
        let path = &import.path;
        (namespace == path.text)
            .then(|| context.diagnostic(&path.text, path.span))
            .flatten()
    }

    /// Records that `import`, if it's a `(..)`, failed with an error of its
    /// own.
    fn wildcard_failed(&mut self, import: &Import) {
        if import.everything.is_some() {
            let file = self.current_file();
            (self.scope.wildcard_failed.entry(file))
                .or_insert_with(|| (import.path.text.clone(), import.path.span));
        }
    }

    /// Notes that the current file's import of `local`, the name it has there,
    /// failed.
    fn item_failed(&mut self, local: &ast::Name) {
        let file = self.current_file();
        let name = (file, local.text.clone());
        self.scope.import_failed.insert(name, local.span);
    }

    /// [`Self::item_failed`] for each name that `import` lists.
    fn items_failed(&mut self, import: &Import) {
        for item in &import.items {
            self.item_failed(item.local());
        }
    }

    /// Whether the `(..)` import `wildcard` brings the short name `x`.
    fn wildcard_brings(&self, wildcard: &Import, x: &str) -> bool {
        let Some(k) = self.import_namespace(&wildcard.path) else {
            return false;
        };
        matches!(
            self.wildcard_source(&k, self.current_namespace()),
            Some(WildcardSource::Names(names)) if names.iter().any(|n| n == x)
        )
    }

    /// Adds what `import K (..)` brings to this file's wildcard table.
    fn add_wildcard(&mut self, import: &Import, k: &str, diagnostics: &mut Vec<Diagnostic>) {
        let own = self.current_namespace().map(str::to_string);
        let file = self.current_file();
        let dots = import.everything.unwrap_or(import.span);
        let source = match self.wildcard_source(k, own.as_deref()) {
            // It didn't parse. What did of it was checked before this file,
            // and is imported, as by name; a name it lost is unknown.
            Some(WildcardSource::Unknown) => Some(WildcardSource::Names(self.names_in(k))),
            source => source,
        };
        match source {
            Some(WildcardSource::Names(names)) => {
                if self.scope.wildcards.len() <= file {
                    self.scope.wildcards.resize_with(file + 1, BTreeMap::new);
                }
                if self.session.project.is_namespace(k) {
                    if self.scope.extenders.len() <= file {
                        self.scope
                            .extenders
                            .resize_with(file + 1, Extenders::default);
                    }
                    self.scope.extenders[file].namespaces.insert(k.to_string());
                }
                let table = &mut self.scope.wildcards[file];
                let twice = names.first().is_some_and(|x| {
                    let key = format!("{k}.{x}");
                    table
                        .get(x)
                        .is_some_and(|v| v.iter().any(|(k, _)| *k == key))
                });
                if twice {
                    diagnostics.push(
                        Diagnostic::warning(
                            "L-IMPORT-TWICE",
                            format!("`import {} (..)` is written twice", display(k)),
                        )
                        .with_label(dots, "written again here"),
                    );
                    return;
                }
                for x in names {
                    let key = format!("{k}.{x}");
                    if self.scope.has(&key) {
                        let keys = self.scope.wildcards[file].entry(x).or_default();
                        if let Err(at) = keys.binary_search_by(|(k, _)| k.as_str().cmp(&key)) {
                            keys.insert(at, (key, import.span));
                        }
                    }
                }
            }
            Some(WildcardSource::Refused(refusal)) => {
                let mut d = self.refused_wildcard(&refusal, k, &import.path);
                if let Some(note) = self.hides_project_namespace(import, k) {
                    d = d.with_note(note);
                }
                diagnostics.push(d);
                (self.scope.wildcard_failed.entry(file))
                    .or_insert_with(|| (import.path.text.clone(), import.path.span));
            }
            Some(WildcardSource::Unknown) => {}
            None => {
                let unknown = || {
                    error(
                        "E-IMPORT-UNKNOWN",
                        import.path.span,
                        format!("there's no namespace `{}`", import.path.text),
                    )
                    .with_note("`import` takes a namespace, such as `List` or `Text`")
                };
                diagnostics.push(
                    self.left_out_of_file_mode(import, k)
                        .unwrap_or_else(unknown),
                );
                (self.scope.wildcard_failed.entry(file))
                    .or_insert_with(|| (import.path.text.clone(), import.path.span));
            }
        }
    }

    /// The names that namespace `k` itself has, of what is loaded, sorted.
    fn names_in(&self, k: &str) -> Vec<String> {
        let prefix = format!("{k}.");
        let mut names: Vec<String> = self
            .scope
            .keys()
            .filter_map(|key| key.strip_prefix(&prefix))
            .filter(|x| !x.contains('.') && !x.starts_with('%'))
            .map(str::to_string)
            .collect();
        names.sort_unstable();
        names.dedup();
        names
    }

    /// What `import k (..)` brings, for a file of namespace `own`. `None` if
    /// `k` is no namespace this can import from at all.
    pub(crate) fn wildcard_source(&self, k: &str, own: Option<&str>) -> Option<WildcardSource> {
        if k == STD {
            return Some(WildcardSource::Refused(Refusal::StdRoot));
        }
        if k.starts_with("Std.") && self.scope.is_namespace(k) {
            return Some(WildcardSource::Names(self.names_in(k)));
        }
        if own == Some(k) {
            return Some(WildcardSource::Refused(Refusal::Own));
        }
        if self.session.project.is_namespace(k) {
            return Some(match self.session.project.names_of(k) {
                Some(names) => WildcardSource::Names(names.iter().cloned().collect()),
                None => WildcardSource::Unknown,
            });
        }
        let in_own = match own {
            None => !k.starts_with("Std."),
            Some(own) => k.starts_with(&format!("{own}.")),
        };
        if in_own {
            return Some(WildcardSource::Refused(Refusal::PartOfOwn));
        }
        if let Some(q) = self.longest_namespace(k, false) {
            return Some(WildcardSource::Refused(Refusal::PartOf(q)));
        }
        if self.session.project.is_prefix(k) {
            return Some(WildcardSource::Refused(Refusal::Prefix));
        }
        None
    }

    /// `E-IMPORT-WILDCARD`: `import k (..)` names something that can't be
    /// imported whole.
    fn refused_wildcard(&self, refusal: &Refusal, k: &str, path: &ast::Name) -> Diagnostic {
        let shown = display(k);
        // A name inside `k` to use as an example, if there is one.
        let example = || {
            let prefix = format!("{k}.");
            self.scope
                .keys()
                .filter_map(|key| key.strip_prefix(&prefix))
                .filter(|x| !x.contains('.') && !x.starts_with('%'))
                // A record's generated `ext` lemma is a poor example of its
                // names: prefer anything else.
                .min_by_key(|x| (*x == "ext", *x))
        };
        let (message, label, note) = match refusal {
            Refusal::StdRoot => (
                "`Std`'s own names are visible already".to_string(),
                "`import Std (..)` would add nothing".to_string(),
                "import one of the library's namespaces instead, such as `import List (..)`"
                    .to_string(),
            ),
            Refusal::Own => (
                format!("`{shown}` is this file's own namespace, so its names are visible already"),
                format!("`import {shown} (..)` would add nothing"),
                "remove this import".to_string(),
            ),
            Refusal::PartOfOwn => {
                let rel = k.strip_prefix(self.root()).unwrap_or(k);
                let note = match example() {
                    Some(x) => format!(
                        "write its names in full, `{rel}.{x}`, or import them by name: `import {rel} ({x})`"
                    ),
                    None => format!(
                        "write its names in full, or import them by name: `import {rel} (…)`"
                    ),
                };
                (
                    format!(
                        "`(..)` imports a whole namespace, and `{rel}` is part of this file's namespace"
                    ),
                    format!("`{rel}` is declared in this file's namespace"),
                    note,
                )
            }
            Refusal::PartOf(q) => {
                let owner = short(k);
                let note = match example() {
                    Some(x) => format!(
                        "import the names you need, `import {shown} ({x})`, or import `{owner}` from {q} and write `{owner}.{x}`"
                    ),
                    None => format!(
                        "import the names you need, `import {shown} (…)`, or import `{owner}` from {q} and write its names after `{owner}.`"
                    ),
                };
                (
                    format!(
                        "`(..)` imports a whole namespace, and `{shown}` is part of namespace {q}"
                    ),
                    format!("`{shown}` is declared in {q}"),
                    note,
                )
            }
            Refusal::Prefix => {
                let prefix = format!("{k}.");
                let mut inside: Vec<String> = self
                    .session
                    .project
                    .iter()
                    .filter(|q| q.starts_with(&prefix))
                    .take(4)
                    .map(|q| format!("`{q}`"))
                    .collect();
                let more = inside.len() > 3;
                inside.truncate(3);
                let mut list = inside.join(", ");
                if more {
                    list.push_str(", …");
                }
                (
                    format!(
                        "`{shown}` declares nothing itself: it's only the start of namespace names"
                    ),
                    format!("there's no namespace `{shown}` of its own"),
                    format!("import from one of its namespaces: {list}"),
                )
            }
        };
        Diagnostic::error("E-IMPORT-WILDCARD", message)
            .with_label(path.span, label)
            .with_note(note)
    }

    /// `E-USES-FAILED` for an import whose namespace isn't in scope at all
    /// (it lost every declaration): one per item, or one for the whole
    /// namespace when it imports `(..)`.
    fn import_unparsed_path(&self, import: &Import) -> Option<Vec<Diagnostic>> {
        if import.everything.is_some() {
            let error_at = self.session.project.syntax_error(&import.path.text)?;
            let mut d = Diagnostic::error(
                "E-USES-FAILED",
                format!(
                    "`{}` has a syntax error, so its names can't be found",
                    import.path.text
                ),
            )
            .with_label(import.path.span, "its declarations are missing");
            if let Some(span) = error_at {
                d = d.with_label(span, "the syntax error is here");
            }
            return Some(vec![d]);
        }
        let found: Vec<Diagnostic> = (import.items.iter())
            .filter_map(|whole| self.import_unparsed_at(&import.path.text, &whole.name))
            .collect();
        (!found.is_empty()).then_some(found)
    }

    /// `E-USES-FAILED` for an import of `item` from `namespace`, which no
    /// longer declares it because its file has a syntax error
    /// (docs/proposals/tests-with-errors.md §4.2): `None` when the
    /// namespace has no syntax error, so the name is simply unknown.
    fn import_unparsed_at(&self, namespace: &str, item: &ast::Name) -> Option<Diagnostic> {
        let error_at = self.session.project.syntax_error(namespace)?;
        let mut d = Diagnostic::error(
            "E-USES-FAILED",
            format!(
                "`{}` has a syntax error, so `{}` can't be found",
                display(namespace),
                item.text
            ),
        )
        .with_label(item.span, format!("`{}` can't be found here", item.text));
        if let Some(span) = error_at {
            d = d.with_label(span, "the syntax error is here");
        }
        Some(d)
    }

    /// `import N (T.f)`: makes the extension `T.f` that project namespace
    /// `namespace` declares visible to this file (`x.f` and `T.f x`), and
    /// nothing else from `namespace`. Under `as g`, as `x.g` and `T.g x`.
    fn add_extension_import(
        &mut self,
        namespace: &str,
        whole: &ast::ImportItem,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let (name, item) = (&whole.name, whole.local());
        let key = format!("{namespace}.{}", name.text);
        let Some(target) = self.scope.extended(&key).map(str::to_string) else {
            diagnostics.push(self.import_not_extension(namespace, name));
            return;
        };
        let local = format!(
            "{}.{}",
            parent(&target).unwrap_or_default(),
            short(&item.text)
        );
        let file = self.current_file();
        if self.scope.extenders.len() <= file {
            self.scope
                .extenders
                .resize_with(file + 1, Extenders::default);
        }
        let keys = self.scope.extenders[file].named.entry(local).or_default();
        if keys.iter().any(|(k, _)| *k == key) {
            diagnostics.push(
                Diagnostic::warning(
                    "L-IMPORT-TWICE",
                    format!("`{}` is imported twice", display(&key)),
                )
                .with_label(item.span, "imported again here"),
            );
            return;
        }
        keys.push((key, item.span));
    }

    /// `E-IMPORT-UNKNOWN` for `import N (T.f)` when `N` declares no
    /// extension `T.f`: `T` is no type, or `N` adds no `f` to it.
    fn import_not_extension(&self, namespace: &str, name: &ast::Name) -> Diagnostic {
        let (ty, method) = name.text.split_once('.').unwrap_or((&name.text, ""));
        // `def T.f` in `N`, where `N` has neither a type nor a namespace `T`,
        // is a name of `N`'s own, whatever types are called `T` elsewhere.
        let own = format!("{namespace}.{ty}");
        // From the project's index too: whether a namespace that this one
        // doesn't use is loaded depends on the run.
        let elsewhere = (self.scope.keys()).any(|k| short(k) == ty && self.is_data_key(k))
            || (self.session.project.declaring(ty).iter())
                .any(|(ns, declared)| declared == ty && self.session.project.declares_type(ns, ty));
        let known = elsewhere
            && (self
                .scope
                .get(&format!("{namespace}.{}", name.text))
                .is_none()
                || self.is_data_key(&own)
                || self.session.project.is_namespace(&own));
        if !known {
            return error(
                "E-IMPORT-UNKNOWN",
                name.span,
                if elsewhere {
                    format!("`{}` has no type `{ty}`", display(namespace))
                } else {
                    format!("there's no type `{ty}`")
                },
            )
            .with_note(if self.scope.get(&format!("{namespace}.{}", name.text)).is_some() {
                let ns = display(namespace);
                format!(
                    "`{ns}` declares `{}`, but `{ty}` isn't a type: write `import {ns} ({ty})`, \
                     which brings every name that starts `{ty}.`",
                    name.text
                )
            } else {
                "`import N (T.f)` imports the function `f` that namespace `N` adds to the type `T`"
                    .to_string()
            });
        }
        let mut d = error(
            "E-IMPORT-UNKNOWN",
            name.span,
            format!("`{}` adds no `{}` to a type", display(namespace), name.text),
        );
        if self
            .scope
            .get(&format!("{namespace}.{}", name.text))
            .is_some()
        {
            d = d.with_note(format!(
                "`{method}` is declared in namespace `{ty}`, not added to a type from outside: \
                 write `import {}.{ty} ({method})`",
                display(namespace)
            ));
        } else {
            d = d.with_note(format!(
                "`import N (T.f)` imports a function `f` that project namespace `N` adds to the \
                 type `T`, as `def {}` does",
                name.text
            ));
        }
        d
    }

    fn import_unknown(&self, namespace: &str, item: &ast::Name) -> Diagnostic {
        // A name the language itself gives a meaning is in no namespace,
        // and reads as if `Std` should have it: `Partial` sits in a row
        // beside `IO` and `Fail`, which are imported.
        if crate::RESERVED.contains(&item.text.as_str()) {
            let d = error(
                "E-IMPORT-UNKNOWN",
                item.span,
                format!(
                    "`{}` is part of the language and needs no import",
                    item.text
                ),
            );
            return if item.text == "Partial" {
                d.with_note(
                    "leave it out of the import: `Partial` is written in a row with nothing \
                     imported for it, as in `def main(): {IO, Partial} ()`",
                )
            } else {
                d.with_note(format!(
                    "leave it out of the import: `{}` means the same in every file, and no \
                     namespace declares it",
                    item.text
                ))
            };
        }
        let mut d = error(
            "E-IMPORT-UNKNOWN",
            item.span,
            format!("`{}` has no `{}`", display(namespace), item.text),
        );
        // `import Std.Key (Key)`: the namespace is the item's own.
        if short(namespace) == item.text
            && let Some(parent) = parent(namespace)
            && self.scope.get(namespace).is_some()
        {
            return d.with_note(format!(
                "`{}` itself is declared in `{parent}`: write `import {parent} ({1})`, which \
                 brings every name that starts `{1}.` too",
                display(namespace),
                item.text
            ));
        }
        let prefix = format!("{namespace}.");
        // An operation is the ability's, as `State.get` is.
        let mut of_ability: Vec<&str> = (self.scope.keys())
            .filter_map(|k| k.strip_prefix(&prefix)?.strip_suffix(&item.text))
            .filter_map(|ability| ability.strip_suffix('.'))
            .filter(|ability| {
                let key = format!("{prefix}{ability}.{}", item.text);
                !ability.contains('.')
                    && matches!(self.scope.stored(&key), Some((Global::Op(..), _)))
            })
            .collect();
        of_ability.sort_unstable();
        if let Some(ability) = of_ability.first() {
            let (ns, op) = (display(namespace), &item.text);
            return d.with_note(format!(
                "`{op}` is an operation of the ability `{ability}`: write `import {ns} ({ability})` \
                 and call it as `{ability}.{op}`, or import it by its own name with `import \
                 {ns}.{ability} ({op})`"
            ));
        }
        let mut near: Vec<&str> = self
            .scope
            .keys()
            .filter_map(|k| k.strip_prefix(&prefix))
            .filter(|m| !m.contains('.') && !m.starts_with('%'))
            .filter(|m| near_miss(edit_distance(m, &item.text), &item.text))
            .collect();
        near.sort_unstable();
        let ours = with_text_for_string(&item.text)
            .filter(|ours| self.scope.get(&format!("{prefix}{ours}")).is_some());
        if let Some(m) = ours.as_deref().or(near.first().copied()) {
            d = d.with_note(format!("did you mean `{m}`?"));
        } else if let Some(m) = reserved_near(&item.text) {
            d = d.with_note(format!(
                "did you mean `{m}`? It is part of the language and needs no import"
            ));
        }
        d
    }
}

/// The name with a built-in meaning that `written` is a misspelling of, if
/// it is one: such a name is in no namespace, so a search of one misses it.
pub(crate) fn reserved_near(written: &str) -> Option<&'static str> {
    (crate::RESERVED.iter())
        .map(|name| (edit_distance(name, written), *name))
        .filter(|(distance, _)| *distance > 0 && near_miss(*distance, written))
        .min()
        .map(|(_, name)| name)
}

/// Printed terms name declarations as the module being checked would write
/// them, from its namespace and the current file's imports. The one that
/// breaks the rule is the type a decimal literal defaults to, which a file
/// may never have named (see the last arm of [`NameScope::names`]).
///
/// Every lookup made here is made only to print, so none is noted as a use
/// of an import: the printer says so (`begin_printing`) for as long as it
/// runs, so an import that only a hover's or a message's type names, a
/// constructor in it included, is still unused, and `lint --fix`
/// (navigation on) finds what `lint` does. The name-writing helpers
/// ([`Elaborator::written`], [`Elaborator::shortest_written`],
/// [`Elaborator::ctor_written`]) that other code calls without a printer
/// do the same themselves.
impl NameScope for Elaborator {
    fn names(&self, written: &str, declaration: Declaration) -> bool {
        let (global, key, rest) = match self.resolve_any(written) {
            Resolved::Found {
                global, key, rest, ..
            } => (global, key, rest),
            // A `new` type's name also names its constructor; a printed
            // declaration is a type, and where a type is written the name
            // means the type.
            Resolved::Ambiguous(keys, _) => {
                let Declaration::Data(d) = declaration else {
                    return false;
                };
                return self.new_type_pair(&keys)
                    && self.type_and_constructor(&keys).is_some_and(|(type_key, _)| {
                        matches!(self.scope.stored(type_key), Some((Global::Data(t), _)) if *t == d)
                    });
            }
            _ => {
                // The type a decimal literal defaults to is the compiler's,
                // not the file's: `0.5` is a `Rat` though the file never
                // imported `Rat`, so a message shows it as `Rat`
                // (`numbers.rs`, `DECIMAL_DEFAULT`).
                return match declaration {
                    Declaration::Data(d) => crate::numbers::decimal_default_named(self, written, d),
                    _ => false,
                };
            }
        };
        if !rest.is_empty() {
            return false;
        }
        match (global, declaration) {
            (Global::Def(a), Declaration::Def(b)) => a == b,
            (Global::Data(a), Declaration::Data(b)) => a == b,
            (Global::Def(_) | Global::Data(_), _) => false,
            // Not checked yet, or not loaded: by key.
            _ => key == self.declaration_key_of(declaration),
        }
    }

    fn full_name(&self, declaration: Declaration) -> String {
        self.declaration_key_of(declaration)
    }

    fn aliases(&self, full: &str) -> Vec<String> {
        Elaborator::aliases(self, full)
    }

    fn method(&self, projection: DefId) -> Option<(DefId, String)> {
        Elaborator::method_of(self, projection)
    }

    fn ctor_name(&self, d: stitchwort_core::DataId, c: usize) -> Option<String> {
        self.ctor_qualified(d, c)
    }

    fn begin_printing(&self) {
        self.scope.begin_printing();
    }

    fn end_printing(&self) {
        self.scope.end_printing();
    }

    /// As in a goal ([`crate::goals::GoalScope`]), so that a message writes
    /// `c == 'a'` where a goal does.
    fn reported(&self) -> bool {
        self.present.reported.get()
    }

    fn eq_decision(&self, ty: &stitchwort_core::Term) -> Option<stitchwort_core::Term> {
        crate::goals::GoalScope {
            e: self,
            span: Span::NOWHERE,
        }
        .eq_decision(ty)
    }

    fn is_default_dictionary(
        &self,
        data: stitchwort_core::DataId,
        param: usize,
        earlier: &[&stitchwort_core::Term],
        arg: &stitchwort_core::Term,
    ) -> bool {
        crate::goals::GoalScope {
            e: self,
            span: Span::NOWHERE,
        }
        .is_default_dictionary(data, param, earlier, arg)
    }
}

impl Elaborator {
    /// How the key `full` can be written through a name this file imports
    /// under another name: `y` for `M.x` after `import M (x as y)`, `T.f`
    /// for `M.Tree.f` after `import M (Tree as T)`. Nothing checks here that
    /// the spelling means `full`.
    pub(crate) fn aliases(&self, full: &str) -> Vec<String> {
        let file = self.current_file();
        self.scope.note(|| Ask::Aliases(file));
        let Some(renamed) = self.scope.renamed.get(self.current_file()) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (key, locals) in renamed {
            let rest = if full == key {
                Some("")
            } else {
                full.strip_prefix(key.as_str())
                    .filter(|r| r.starts_with('.'))
            };
            if let Some(rest) = rest {
                out.extend(locals.iter().map(|local| format!("{local}{rest}")));
            }
        }
        out.sort();
        out
    }

    /// Every short name the current file can write, with the key it
    /// resolves to, what that is and the level that decides it: the
    /// candidates for completing a name. A name that is ambiguous here is
    /// left out, as is one only the compiler writes (`%…`).
    pub(crate) fn short_names_visible(&self) -> Vec<(String, String, Global, Level)> {
        reads::note_scan();
        let mut shorts: BTreeSet<&str> = BTreeSet::new();
        let root = self.root();
        for key in self.scope.entries.keys() {
            let rest = if root.is_empty() {
                Some(key.as_str())
            } else {
                key.strip_prefix(root)
            };
            if let Some(rest) = rest.filter(|r| !r.contains('.')) {
                shorts.insert(rest);
            }
        }
        let file = self.current_file();
        if let Some(table) = self.scope.imports.get(file) {
            shorts.extend(table.keys().map(String::as_str));
        }
        if let Some(table) = self.scope.wildcards.get(file) {
            shorts.extend(table.keys().map(String::as_str));
        }
        shorts.extend(
            PRELUDE
                .iter()
                .copied()
                .filter(|x| self.scope.std_root.contains_key(*x)),
        );
        shorts.extend(self.scope.followers.keys().map(String::as_str));
        shorts
            .into_iter()
            .filter(|x| !x.is_empty() && !x.starts_with('%'))
            .filter_map(|x| match self.resolve_short(x, true) {
                Resolved::Found {
                    global, key, level, ..
                } => Some((x.to_string(), key.to_string(), global, level)),
                _ => None,
            })
            .collect()
    }
}

impl Elaborator {
    /// The library's names one import would bring here, by short name, as
    /// the unknown-name error suggests them: a root name outside the
    /// prelude (`import Std (Map)`), or the one declaration of the
    /// library's namespaces with that short name (`import Std.List
    /// (replicate)`). A short name several namespaces declare
    /// (`List.replicate`, `Array.replicate`) is listed once for each, since
    /// each import brings a different declaration. Each with its key, what
    /// it is, and the import's path.
    pub(crate) fn importable_names(&self) -> Vec<(String, String, Global, String)> {
        if self.unit.loading_prelude {
            return Vec::new();
        }
        let mut by_short: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        reads::note_scan();
        for key in self.scope.entries.keys() {
            let Some(path) = key.strip_prefix("Std.") else {
                continue;
            };
            let name = short(key);
            if name.starts_with('%') {
                continue;
            }
            if !path.contains('.') {
                if !self.scope.is_prelude(name) {
                    by_short.entry(name).or_default().insert(0, STD);
                }
            } else if parent(key).is_some_and(|p| p.contains('.')) {
                by_short.entry(name).or_default().push(key);
            }
        }
        by_short
            .into_iter()
            .flat_map(|(name, keys)| {
                keys.into_iter().filter_map(move |key| {
                    let (path, key) = match key {
                        STD => (STD.to_string(), format!("{STD}.{name}")),
                        key => (parent(key)?.to_string(), key.to_string()),
                    };
                    let (global, _) = self.scope.get(&key)?;
                    Some((name.to_string(), key, global, path))
                })
            })
            .collect()
    }

    /// The members of the namespace written `written` (`List`, `Std`,
    /// `Shop.Spec`) that it reaches here: each as written after it, with
    /// its key and what it is, then the namespaces under it that are no
    /// declaration (`(name, key, None)`). Empty if `written` isn't a
    /// namespace here.
    pub(crate) fn namespace_members(&self, written: &str) -> Vec<(String, String, Option<Global>)> {
        let (first, rest) = match written.split_once('.') {
            Some((first, rest)) => (first, format!(".{rest}")),
            None => (written, String::new()),
        };
        let mut prefixes: BTreeSet<String> = [
            format!("{}{written}.", self.root()),
            format!("{written}."),
            format!("{STD}.{written}."),
        ]
        .into_iter()
        .collect();
        prefixes.extend(
            self.imported_namespaces(first)
                .into_iter()
                .map(|q| format!("{q}{rest}.")),
        );
        let mut out: Vec<(String, String, Option<Global>)> = Vec::new();
        reads::note_scan();
        for key in self.scope.entries.keys() {
            for prefix in &prefixes {
                let Some(member) = key.strip_prefix(prefix.as_str()) else {
                    continue;
                };
                if member.contains('.') || member.starts_with('%') {
                    continue;
                }
                if let Resolved::Found {
                    key: found,
                    global,
                    rest,
                    ..
                } = self.resolve_any(&format!("{written}.{member}"))
                    && found == key
                    && rest.is_empty()
                    && !out.iter().any(|(m, ..)| m == member)
                {
                    out.push((member.to_string(), key.clone(), Some(global)));
                }
            }
        }
        for ns in self.scope.namespaces.keys() {
            for prefix in &prefixes {
                if let Some(member) = ns.strip_prefix(prefix.as_str())
                    && !member.contains('.')
                    && !out.iter().any(|(m, ..)| m == member)
                {
                    out.push((member.to_string(), ns.clone(), None));
                }
            }
        }
        out
    }
}

/// The target of the alias `key`, if it is one.
fn alias_target(key: &str) -> Option<String> {
    let path = key.strip_prefix("Std.")?;
    ALIASES
        .iter()
        .find(|(alias, _)| *alias == path)
        .map(|(_, target)| format!("Std.{target}"))
}

/// Names other languages use for what std calls something else, per
/// namespace: `(namespace, [aliases], [std names])`. Aliases compare
/// ignoring case; a std name is only ever suggested when it exists.
const MEANING_TABLE: &[(&str, &[&str], &[&str])] = &[
    (
        "Char",
        &["isLower", "isLowerCase", "isLowercase"],
        &["isAsciiLowercase"],
    ),
    (
        "Char",
        &["isUpper", "isUpperCase", "isUppercase"],
        &["isAsciiUppercase"],
    ),
    (
        "Char",
        &["isAlpha", "isLetter", "isAlphabetic"],
        &["isAsciiLetter"],
    ),
    (
        "Char",
        &["isSpace", "isBlank"],
        &["isWhitespace", "isAsciiSpace"],
    ),
    (
        "Char",
        &["isAlphaNum", "isAlnum", "isAlphanumeric"],
        &["isAsciiAlphanumeric"],
    ),
    // Case is ASCII's only: the library has no Unicode case conversion.
    (
        "Char",
        &[
            "toUpper",
            "toUpperCase",
            "toUppercase",
            "upper",
            "uppercase",
        ],
        &["toAsciiUpper"],
    ),
    (
        "Char",
        &[
            "toLower",
            "toLowerCase",
            "toLowercase",
            "lower",
            "lowercase",
        ],
        &["toAsciiLower"],
    ),
    ("Char", &["ord", "code", "toInt", "toCode"], &["toNat"]),
    ("Char", &["chr", "ofNat"], &["fromNat"]),
    ("List", &["size", "len", "count"], &["length"]),
    ("List", &["at", "nth", "elementAt"], &["get"]),
    ("Array", &["at", "nth", "elementAt"], &["get"]),
    ("Eq", &["symm", "sym", "symmetry"], &["flipped"]),
    (
        "List",
        &["includes", "has", "member", "isMember"],
        &["contains"],
    ),
    ("List", &["fold", "foldl", "reduce"], &["foldLeft"]),
    ("List", &["foldr"], &["foldRight"]),
    ("List", &["flatten"], &["concat"]),
    ("List", &["each", "foreach", "for_each"], &["forEach"]),
    ("List", &["first", "car"], &["head"]),
    ("List", &["reversed"], &["reverse"]),
    ("List", &["uniq", "nub", "distinct"], &["unique"]),
    // `List.dedup` was renamed (SW-5138): it drops only adjacent repeats, which
    // people took for all of them.
    ("List", &["dedup"], &["unique", "dedupAdjacent"]),
    ("List", &["dedupAfter"], &["dedupAdjacentAfter"]),
    ("NonEmptyList", &["dedup"], &["dedupAdjacent"]),
    ("List", &["max"], &["maximum"]),
    ("List", &["min"], &["minimum"]),
    ("List", &["exists", "some"], &["any"]),
    ("List", &["forall", "every"], &["all"]),
    ("List", &["empty", "null", "isNull"], &["isEmpty"]),
    ("List", &["push", "add", "concatenate"], &["append"]),
    ("Text", &["size", "len"], &["length"]),
    (
        "Text",
        &[
            "toUpper",
            "toUpperCase",
            "toUppercase",
            "upper",
            "uppercase",
        ],
        &["toAsciiUpper"],
    ),
    (
        "Text",
        &[
            "toLower",
            "toLowerCase",
            "toLowercase",
            "lower",
            "lowercase",
        ],
        &["toAsciiLower"],
    ),
    ("Text", &["includes", "has"], &["contains"]),
    ("Text", &["strip"], &["trim"]),
    ("Text", &["parseInt"], &["toInt", "toNat"]),
    ("Text", &["parseNat"], &["toNat"]),
    ("Text", &["empty", "null"], &["isEmpty"]),
    ("Text", &["splitBy"], &["split"]),
    ("Text", &["chars"], &["toList"]),
    ("Text", &["startswith", "hasPrefix"], &["startsWith"]),
    ("Text", &["hasSuffix"], &["endsWith"]),
    ("Option", &["isDefined", "isPresent"], &["isSome"]),
    ("Option", &["isEmpty"], &["isNone"]),
    (
        "Option",
        &["unwrapOr", "getOr", "withDefault", "valueOr"],
        &["getOrElse"],
    ),
    ("Option", &["bind", "andThen", "then"], &["flatMap"]),
    ("Map", &["length", "len", "count"], &["size"]),
    (
        "Map",
        &["has", "containsKey", "hasKey", "member"],
        &["contains"],
    ),
    ("Map", &["put", "set", "add"], &["insert"]),
    ("Map", &["delete", "erase"], &["remove"]),
    ("Map", &["modify", "update"], &["adjust", "alter"]),
    ("Map", &["entries", "items", "toArray"], &["toList"]),
    ("Map", &["getOrDefault", "findWithDefault"], &["getOr"]),
    ("Nat", &["plus", "sum"], &["add"]),
    ("Nat", &["minus", "subtract"], &["sub"]),
    ("Nat", &["times", "multiply"], &["mul"]),
    ("Nat", &["divide"], &["div"]),
    ("Nat", &["modulo", "rem", "remainder"], &["mod"]),
    ("Nat", &["power", "exp"], &["pow"]),
    ("Nat", &["maximum"], &["max"]),
    ("Nat", &["minimum"], &["min"]),
    ("Nat", &["toString"], &["toText"]),
];

/// The members of namespace `key` (written `Std.Char` or `Char`) that
/// `member` is another language's name for, as std spells them. `exists`
/// says whether `key.name` is declared, so only real names come back.
pub fn meaning_suggestions(key: &str, member: &str, exists: impl Fn(&str) -> bool) -> Vec<String> {
    let namespace = key.rsplit('.').next().unwrap_or(key);
    let mut found: Vec<String> = Vec::new();
    for (ns, aliases, targets) in MEANING_TABLE {
        if *ns == namespace && aliases.iter().any(|a| a.eq_ignore_ascii_case(member)) {
            for t in *targets {
                if exists(&format!("{key}.{t}")) && !found.iter().any(|f| f == t) {
                    found.push((*t).to_string());
                }
            }
        }
    }
    found
}

/// `E-UNKNOWN-FIELD` for `shown.member`, written at `at`, where the type or
/// namespace `shown` has no `member`.
pub(crate) fn no_function(at: Span, shown: &str, member: &str) -> Diagnostic {
    Diagnostic::unknown_member(format!("no function `{member}` in `{shown}`"))
        .with_label(at, format!("`{shown}` has no `{member}`"))
}

/// The names in namespace `key`, of the full names `keys`, that `member` is
/// likely a misspelling of: the nearest first, three at most.
pub(crate) fn near_members<'k>(
    keys: impl Iterator<Item = &'k str>,
    key: &str,
    member: &str,
) -> Vec<&'k str> {
    let mut near: Vec<(usize, &str)> = keys
        .filter_map(|k| k.strip_prefix(key)?.strip_prefix('.'))
        .filter(|m| !m.contains('.') && !m.starts_with('%'))
        .map(|m| (edit_distance(m, member), m))
        .filter(|&(distance, _)| near_miss(distance, member))
        .collect();
    near.sort_unstable();
    near.dedup();
    near.into_iter().take(3).map(|(_, m)| m).collect()
}

pub fn or_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} or {last}", init.join(", ")),
    }
}

/// Whether `distance` edits from `written` is close enough to suggest a
/// correction: at most 2 for names longer than 4 characters, at most 1 for
/// shorter ones, and never as many as the name's length. Two edits on a
/// short name aren't evidence of a typo: `foo` is two edits from `Bool`, but
/// nobody typing `foo` meant it. The field suggestion and
/// [`Elaborator::nearest_visible_name`] share this rule
/// (docs/proposals/helpful-errors.md §5 rank 6).
pub fn near_miss(distance: usize, written: &str) -> bool {
    let length = written.chars().count();
    let limit = if length <= 4 { 1 } else { 2 };
    distance <= limit && distance < length
}

/// How many of a namespace's functions, less one, an error about an unknown
/// one lists: a type's own few, and not `List`'s hundreds.
const FUNCTIONS_LISTED: usize = 10;

/// The same of its constants, which are listed beside its functions.
const CONSTANTS_LISTED: usize = 20;

/// The words of a camel-case name, in lower case: `len`, `of` and `append`
/// for `lenOfAppend`.
fn name_words(name: &str) -> Vec<String> {
    let mut words: Vec<String> = Vec::new();
    for c in name.chars() {
        match words.last_mut() {
            Some(word) if !c.is_uppercase() => word.push(c),
            _ => words.push(c.to_lowercase().collect()),
        }
    }
    words
}

/// Whether `name` is `written` and one or more words after it: `joinWith` is
/// `join` said in full.
pub(crate) fn continues_name(name: &str, written: &str) -> bool {
    (name.strip_prefix(written)).is_some_and(|rest| rest.starts_with(|c: char| c.is_uppercase()))
}

/// `written` with `Text` where another language's name has `String`: `JText`
/// for `JString`. `None` where it has none.
fn with_text_for_string(written: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = written;
    while let Some(at) = rest.find("String") {
        let after = &rest[at + "String".len()..];
        let whole = !after.starts_with(|c: char| c.is_lowercase());
        out.push_str(&rest[..at]);
        out.push_str(if whole { "Text" } else { "String" });
        rest = after;
    }
    out.push_str(rest);
    (out != written).then_some(out)
}

/// The edit distance between two names, counting a swap of two adjacent
/// letters as one edit (optimal string alignment): `nmae` is one edit from
/// `name`, not two. Two independent edits of the same letter aren't allowed,
/// which is all a suggestion needs.
pub fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    // `row` is the row for `a[..i]`, `prev` the row before it (`a[..i-1]`),
    // whose entries the transposition case needs.
    let mut prev: Vec<usize> = Vec::new();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, &ca) in a.iter().enumerate() {
        let mut cur = Vec::with_capacity(b.len() + 1);
        cur.push(i + 1);
        for (j, &cb) in b.iter().enumerate() {
            let mut distance = (row[j + 1] + 1)
                .min(cur[j] + 1)
                .min(row[j] + usize::from(ca != cb));
            if i > 0 && j > 0 && ca == b[j - 1] && a[i - 1] == cb {
                distance = distance.min(prev[j - 1] + 1);
            }
            cur.push(distance);
        }
        prev = std::mem::replace(&mut row, cur);
    }
    row[b.len()]
}

/// Words from other proof systems, and Stitchwort's own earlier spellings,
/// with what Stitchwort writes instead (docs/proposals/proof-vocabulary.md
/// §6): agents and people arriving from Lean, Rocq, Agda, Idris or Isabelle
/// write these from habit. Only consulted when the name is unknown, so a
/// user's own `ring` or `sym` is never second-guessed.
const OTHER_SYSTEMS: &[(&[&str], &str)] = &[
    (
        &["by"],
        "a proof is written where it goes, with no tactic block: use `byComputing`, `arithmetic`, \
         `algebra` or `cases`, or a `match` over the parameters",
    ),
    (
        &["simp", "simp_all", "simpa"],
        "there's no automatic simplifier: prove by computing (`byComputing`), rewriting \
         (`rewrite …`) or arithmetic (`arithmetic`)",
    ),
    (&["fun"], "a lambda is written `x => body`, with no `fun`"),
    (
        &["rfl", "refl", "Refl", "reflexivity", "Eq.refl"],
        "a proof that both sides compute to the same value is written `byComputing`",
    ),
    (
        &["omega", "lia", "linarith", "Nat.omega"],
        "linear arithmetic over `Nat` and `Int` is proved by `arithmetic`, or `arithmetic [h1, h2]` with extra facts",
    ),
    (
        &["ring", "ring_nf", "nlinarith"],
        "an equation that holds by multiplying out both sides is proved by `algebra`",
    ),
    (
        &["exfalso", "False.elim", "Void.exfalso", "contradiction"],
        "anything follows from a proof `h` of `Void`: write `h.impossible` (or `Void.impossible (…)`)",
    ),
    (
        &["absurd"],
        "from `h` and `nh: ¬p`, write `(nh h).impossible`",
    ),
    (
        &["Eq.symm", "Eq.sym", "symm", "sym", "symmetry", "eq_sym"],
        "an equation's two sides swap with `h.flipped` (or `Eq.flipped h`)",
    ),
    (
        &["trans", "Eq.chain", "eq_trans"],
        "two equations chain with `Eq.trans ab bc`",
    ),
    (
        &["congrArg", "congr_arg", "congr", "cong", "f_equal"],
        "`f x = f y` from `h: x = y` is `Eq.cong f h`",
    ),
    (
        &["Or.inl", "inl", "inj₁", "Left"],
        "the left side of an `∨` is proved with `Inl`",
    ),
    (
        &["Or.inr", "inr", "inj₂", "Right"],
        "the right side of an `∨` is proved with `Inr`",
    ),
    (
        &["decide"],
        "a decidable proposition is proved by evaluating it with `byDecision`",
    ),
    (&["trivial", "True.intro"], "`Unit`'s proof is `Trivial`"),
    (
        &["S", "suc", "succ"],
        "the number after `n` is `Succ n`, in a pattern too",
    ),
];

/// The note for `word` if it's another system's word in [`OTHER_SYSTEMS`].
fn other_systems_word(word: &str) -> Option<String> {
    OTHER_SYSTEMS
        .iter()
        .find(|(words, _)| words.contains(&word))
        .map(|(_, ours)| format!("`{word}` isn't a Stitchwort name: {ours}"))
}

#[cfg(test)]
mod tests {
    use super::{edit_distance, meaning_suggestions, near_miss};

    #[test]
    fn edit_distance_counts_an_adjacent_transposition_once() {
        assert_eq!(edit_distance("nmae", "name"), 1);
        assert_eq!(edit_distance("cuont", "count"), 1);
        assert_eq!(edit_distance("lenght", "length"), 1);
    }

    #[test]
    fn edit_distance_is_otherwise_levenshtein() {
        assert_eq!(edit_distance("foo", "Bool"), 2);
        assert_eq!(edit_distance("kitten", "sitting"), 3);
        assert_eq!(edit_distance("", "ab"), 2);
        assert_eq!(edit_distance("same", "same"), 0);
    }

    #[test]
    fn case_conversion_by_another_name_is_the_ascii_one() {
        for (namespace, written, meant) in [
            ("Std.Text", "toUpper", "toAsciiUpper"),
            ("Std.Text", "toLowerCase", "toAsciiLower"),
            ("Std.Char", "toUpper", "toAsciiUpper"),
            ("Char", "toLower", "toAsciiLower"),
        ] {
            assert_eq!(
                meaning_suggestions(namespace, written, |_| true),
                [meant],
                "{namespace}.{written}"
            );
        }
        assert_eq!(
            meaning_suggestions("Std.Map", "modify", |_| true),
            ["adjust", "alter"]
        );
        // Only a name that is declared is suggested.
        assert!(meaning_suggestions("Std.Text", "toUpper", |_| false).is_empty());
    }

    #[test]
    fn near_miss_is_stricter_on_short_names() {
        assert!(!near_miss(2, "foo"), "two edits on a 3-letter name");
        assert!(near_miss(1, "foo"));
        assert!(!near_miss(2, "fo"), "two edits on a 2-letter name");
        assert!(near_miss(1, "fo"));
        assert!(!near_miss(1, "f"), "an edit as long as the name");
        assert!(near_miss(2, "cuont"));
        assert!(near_miss(2, "lenght"));
    }
}
