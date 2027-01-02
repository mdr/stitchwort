//! The pieces of a module that is more than one file, and of a project of
//! several modules (docs/proposals/multi-file.md §4.4, §4.6): the files
//! [`Elaborator::elaborate_namespace`] takes, and the pre-pass that finds
//! which namespaces a namespace uses.

use std::collections::{BTreeMap, BTreeSet};

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_syntax::ast::{Decl, Module};
use stitchwort_syntax::{Diagnostic, FileId, Span};

use crate::Elaborator;
use crate::module::{Ref, decl_refs};

#[cfg(test)]
mod edges_tests;
mod sketch;
use crate::scope::{Qualifier, QualifierLevels, STD, WildcardSource, import_target, qualifier};
pub use sketch::{FileSketch, ImportSketch, KeyKind, declared_in};

/// One file of a module: its display name (project-relative path, for
/// messages) and its syntax.
pub struct SourceUnit<'a> {
    /// `None` only from `elaborate_module`, which isn't told its file.
    pub file: Option<FileId>,
    pub name: &'a str,
    pub module: &'a Module,
}

/// What a single file loaded from inside a project, or beside the files it
/// imports, needs to know to say why it can't use them (`E-FILE-MODE`,
/// docs/proposals/multi-file.md §4.3, §7).
#[derive(Clone, Debug)]
pub struct FileModeContext {
    /// The file's display name.
    pub file: String,
    /// What's being done to it: "run", "checked", "linted", "tested" or
    /// "built".
    pub verb: &'static str,
    /// The namespaces it can't use, each with what it is, as "a namespace
    /// of the project shop/".
    pub namespaces: std::collections::BTreeMap<String, String>,
    /// The file's own namespace, if it has a namespace line: a name in it
    /// is the file's, not the project's.
    pub own: Option<String>,
    /// What to do instead.
    pub note: String,
}

// ---- `include "file"` (docs/proposals/multi-file.md §10) ---------------

/// Where `include` reads files from: the files of the project (or, for a
/// file on its own, of its folder), by path within it, components joined
/// by `/`.
pub trait IncludeFiles {
    fn read(&self, path: &str) -> std::io::Result<String>;
}

/// Where a source file is in the include root, and the BLAKE3 hash of its
/// text: what a check cache entry holding a position in the file records
/// of it (`cache::Elaborator::foreign_file_hash`).
#[derive(Clone, Debug)]
pub(crate) struct IncludeLocation {
    pub(crate) path: String,
    pub(crate) text: crate::cache::Key,
}

/// The path an `include` written in the file at `from` names, relative to
/// the include root, or `None` if it leaves the root. `from` is that file's
/// own path in the root, so the path is relative to its folder.
pub fn resolve_include(from: &str, path: &str) -> Option<String> {
    if path.starts_with('/') || path.contains('\\') {
        return None;
    }
    let mut parts: Vec<&str> = from.split('/').collect();
    parts.pop();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            part => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

impl Elaborator {
    /// Lets `include` read from `files`.
    pub fn set_include_files(&mut self, files: std::rc::Rc<dyn IncludeFiles>) {
        self.session.include_files = Some(files);
    }

    /// The next file loaded on its own is at `path` in the include root.
    pub fn set_next_include_location(&mut self, path: String) {
        self.unit.next_include_location = Some(path);
    }

    pub fn take_next_include_location(&mut self) -> Option<String> {
        self.unit.next_include_location.take()
    }

    /// Records that source file `file`, with `text`, is at `path` in the
    /// include root, so an `include` in it is relative to there.
    pub fn set_include_location(&mut self, file: FileId, path: String, text: &str) {
        let text = *blake3::hash(text.as_bytes()).as_bytes();
        (self.session.include_locations).insert(file, IncludeLocation { path, text });
    }

    /// The text of the file that `include "path"` at `span` names, read now
    /// and so hashed as the text literal it becomes.
    pub(crate) fn read_include(&self, path: &str, span: Span) -> Result<String, Diagnostic> {
        let unavailable = || {
            Diagnostic::error("E-INCLUDE-UNAVAILABLE", "`include` can't read files here")
                .with_label(span, "there is no folder to read from")
                .with_note(
                    "`include` works when `stitchwort` runs on files; the playground has none",
                )
        };
        let (Some(files), Some(from)) = (
            &self.session.include_files,
            self.session.include_locations.get(&span.file),
        ) else {
            return Err(unavailable());
        };
        let outside = || {
            Diagnostic::error(
                "E-INCLUDE-OUTSIDE",
                format!("`include \"{path}\"` is outside the project folder"),
            )
            .with_label(span, "this path leaves the folder")
            .with_note(
                "an included file must be inside the project folder (for a file on its own, \
                 the file's folder); the path is relative to the file that includes it",
            )
        };
        let Some(full) = resolve_include(&from.path, path) else {
            return Err(outside());
        };
        let read = files.read(&full);
        if let Ok(text) = &read {
            // For the check cache: an entry is only good while the files
            // it read are unchanged.
            self.unit
                .include_trace
                .borrow_mut()
                .push((full.clone(), *blake3::hash(text.as_bytes()).as_bytes()));
        }
        read.map_err(|err| {
            if err.kind() == std::io::ErrorKind::PermissionDenied {
                // A symlink in the folder that leads out of it.
                outside()
            } else if err.kind() == std::io::ErrorKind::InvalidData {
                Diagnostic::error("E-INCLUDE-NOT-TEXT", format!("`{full}` is not UTF-8 text"))
                    .with_label(span, "included here")
            } else {
                let what = if err.kind() == std::io::ErrorKind::NotFound {
                    format!("there is no file `{full}`")
                } else {
                    format!("can't read `{full}`: {err}")
                };
                Diagnostic::error("E-INCLUDE-MISSING", what)
                    .with_label(span, "included here")
                    .with_note(
                        "the path is relative to the file that includes it, and the name shown \
                         is the one tried, from the project folder",
                    )
            }
        })
    }
}

impl FileModeContext {
    /// The one of [`Self::namespaces`] that `path` is, or starts with (by
    /// components), if any: the longest; and what it is.
    fn namespace_of(&self, path: &str) -> Option<(&str, &str)> {
        self.namespaces
            .iter()
            .filter(|(ns, _)| path == ns.as_str() || path.starts_with(&format!("{ns}.")))
            .max_by_key(|(ns, _)| ns.len())
            .map(|(ns, what)| (ns.as_str(), what.as_str()))
    }

    /// `E-FILE-MODE` for the name or path `written` at `span`, if it is of
    /// one of those namespaces.
    pub(crate) fn diagnostic(
        &self,
        written: &str,
        span: Span,
    ) -> Option<stitchwort_syntax::Diagnostic> {
        let (namespace, what) = self.namespace_of(written)?;
        if self.own.as_deref() == Some(namespace) {
            return None;
        }
        Some(
            stitchwort_syntax::Diagnostic::error(
                "E-FILE-MODE",
                format!(
                    "`{}` is {} as a single file, so it can use only the standard library",
                    self.file, self.verb
                ),
            )
            .with_label(span, format!("`{namespace}` is {what}"))
            .with_note(self.note.clone()),
        )
    }
}

/// A namespace's files, as syntax.
pub struct NamespaceSyntax<'a> {
    pub name: String,
    pub files: Vec<SourceUnit<'a>>,
}

/// A use of another namespace: which, and the first place that uses it.
#[derive(Clone, Debug)]
pub struct Edge {
    pub target: String,
    pub span: Span,
}

impl Elaborator {
    /// Whether `first` can start a qualified name as a project namespace
    /// (a namespace, or the start of one), from the project's namespace
    /// list, never from what is loaded. Dependency finding and checking
    /// both ask this, so they can't disagree about what `A.x` refers to
    /// (SW-6319). A single file loaded on its own has no list, and no
    /// dependencies to find: there the namespaces loaded stand in for it.
    pub(crate) fn is_project_qualifier(&self, first: &str) -> bool {
        if self.session.project.for_doc_links().is_empty() {
            return self.scope.is_namespace(first);
        }
        self.session.project.is_prefix(first)
    }

    /// Whether the project has a namespace of the full name `name`, loaded or
    /// not.
    pub fn is_project_namespace(&self, name: &str) -> bool {
        self.session.project.is_namespace(name)
    }

    /// Tells the elaborator which namespaces the project has (call before
    /// the pre-pass and before checking).
    pub fn set_project_namespaces(&mut self, names: impl IntoIterator<Item = String>) {
        self.session
            .project
            .set_namespaces(names.into_iter().collect());
    }

    /// What `import N (..)` brings from each project namespace (call after
    /// [`Self::set_project_namespaces`], before the pre-pass and checking).
    /// A namespace whose files didn't parse has no entry.
    pub fn set_project_names(&mut self, names: BTreeMap<String, BTreeSet<String>>) {
        self.session.project.set_names(names);
    }

    /// Where each project namespace's first syntax error is, if it has one:
    /// an import from it of a name it no longer declares says the syntax
    /// error is why (docs/proposals/tests-with-errors.md §4.2). Call with
    /// [`Self::set_project_namespaces`].
    pub fn set_project_syntax_errors(
        &mut self,
        errors: BTreeMap<String, Option<stitchwort_syntax::Span>>,
    ) {
        self.session.project.set_syntax_errors(errors);
    }

    /// The names each namespace with a syntax error seems to declare and
    /// doesn't ([`crate::lost_names`]): a use of one leads to the syntax error.
    /// The name of a file on its own without a namespace line is empty.
    pub fn set_lost_names(
        &mut self,
        lost: BTreeMap<String, Vec<(String, stitchwort_syntax::Span)>>,
    ) {
        self.session.project.set_lost_names(lost);
    }

    /// The keys each project namespace whose files parsed declares, with
    /// what each names ([`sketch::declared_in`], with the namespace), for
    /// doc links and the hints of an unknown field (call with
    /// [`Self::set_project_names`]).
    pub fn set_project_declared(
        &mut self,
        declared: BTreeMap<String, stitchwort_core::collections::HashMap<String, KeyKind>>,
    ) {
        self.session.project.set_declared(declared);
    }

    /// The definitions each project namespace whose files parsed declares
    /// with a written type headed by a name ([`sketch::typed_in`], keys
    /// with the namespace): what a missing instance's note offers from a
    /// namespace the module doesn't import (call with
    /// [`Self::set_project_names`]).
    pub fn set_project_typed(&mut self, typed: BTreeMap<String, Vec<(String, String)>>) {
        self.session.project.set_typed(typed);
    }

    /// The project namespaces each one uses directly ([`Self::namespace_edges`]'s
    /// targets): so a note never suggests importing a namespace that uses
    /// the module's, which would make a cycle (call once the edges are
    /// found, before checking).
    pub fn set_project_uses(&mut self, uses: BTreeMap<String, BTreeSet<String>>) {
        self.session.project.set_uses(uses);
    }

    /// The type each project namespace's functions added to another
    /// namespace's type extend ([`Self::namespace_extensions_of`], for
    /// every namespace whose files parsed), by key: so an unknown field's
    /// note offers only those of the type looked in (call with
    /// [`Self::set_project_declared`]).
    pub fn set_project_extended(&mut self, extended: BTreeMap<String, Option<String>>) {
        self.session.project.set_extended(extended);
    }

    /// Up to three of `found` (`(namespace, key)` from the project's index,
    /// sorted by key) in a project namespace other than the module's own
    /// that the module doesn't depend on, and that doesn't depend on it
    /// (importing it would make a cycle). Unlike what the session has
    /// loaded, the index is the same whether the module is checked alone or
    /// with the whole project, so a note built from these is too.
    pub(crate) fn unimported(&self, found: Vec<(String, String)>) -> Vec<(String, String)> {
        (found.into_iter())
            .filter(|(ns, _)| self.may_import(ns))
            .take(3)
            .collect()
    }

    /// Whether project namespace `ns` is one the module could start to
    /// import: not its own, not one it depends on already, and not one
    /// that depends on it (importing it would make a cycle).
    pub(crate) fn may_import(&self, ns: &str) -> bool {
        let closure = self.unit.module.closure.as_deref().unwrap_or(&[]);
        !closure.iter().any(|c| c == ns) && self.makes_no_cycle(ns)
    }

    /// Whether an import from project namespace `ns` could be written in
    /// the module: `ns` isn't its own, and doesn't depend on it.
    pub(crate) fn makes_no_cycle(&self, ns: &str) -> bool {
        (self.unit.module.namespace.as_deref())
            .is_some_and(|own| ns != own && !self.reaches(ns, own))
    }

    /// Whether project namespace `from` uses `to`, directly or not.
    fn reaches(&self, from: &str, to: &str) -> bool {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut todo = vec![from.to_string()];
        while let Some(ns) = todo.pop() {
            if !seen.insert(ns.clone()) {
                continue;
            }
            for next in self.session.project.uses(&ns) {
                if next == to {
                    return true;
                }
                todo.push(next);
            }
        }
        false
    }

    /// What the project pre-pass says `import N (..)` brings from namespace
    /// `ns`, if its files parsed.
    pub fn project_names(&self, ns: &str) -> Option<&BTreeSet<String>> {
        self.session.project.names_of(ns)
    }

    /// The project namespaces `ns` uses directly, each with the first place
    /// (by file, then position) that uses it. Never `ns` itself. Sorted by
    /// target.
    pub fn namespace_edges(&self, ns: &NamespaceSyntax) -> Vec<Edge> {
        let sketches: Vec<FileSketch> = ns.files.iter().map(|u| FileSketch::of(u.module)).collect();
        self.namespace_edges_of(&ns.name, &sketches.iter().collect::<Vec<_>>())
    }

    /// [`Self::namespace_edges`], from the sketches of the namespace's
    /// files.
    pub fn namespace_edges_of(&self, ns_name: &str, files: &[&FileSketch]) -> Vec<Edge> {
        self.namespace_edges_with(ns_name, files, Self::longest_namespace)
    }

    /// [`Self::namespace_edges_of`] with the longest-namespace lookup given,
    /// so that a test can run it with the straightforward one.
    fn namespace_edges_with(
        &self,
        ns_name: &str,
        files: &[&FileSketch],
        longest_namespace: impl Fn(&Self, &str, bool) -> Option<String>,
    ) -> Vec<Edge> {
        let (declared, qualified) = declared_parts(files);
        let targets = self.import_targets(ns_name, files, &declared, &qualified);
        // The names each file imports by name, and the namespaces it
        // imports as qualifiers (`import Shop (Spec)` for `Shop.Spec`).
        let mut imported: Vec<HashSet<&str>> = vec![HashSet::default(); files.len()];
        let mut qualifiers: Vec<HashMap<&str, Vec<String>>> = vec![HashMap::default(); files.len()];
        for (f, unit) in files.iter().enumerate() {
            for (import, target) in unit.imports.iter().zip(&targets[f]) {
                for (item, local) in &import.items {
                    match target {
                        Some(k)
                            if self
                                .session
                                .project
                                .is_prefix(&format!("{k}.{}", item.text)) =>
                        {
                            qualifiers[f]
                                .entry(local.as_str())
                                .or_default()
                                .push(format!("{k}.{}", item.text));
                        }
                        _ => {
                            imported[f].insert(local.as_str());
                        }
                    }
                }
            }
        }

        // What each file's `(..)` imports bring: read like checking does,
        // from the import's path and the same names routine. A file that
        // imports everything from a namespace whose files didn't parse is
        // blind: its names are unknown.
        let mut wildcard: Vec<HashSet<String>> = vec![HashSet::default(); files.len()];
        let mut blind = vec![false; files.len()];
        for (f, unit) in files.iter().enumerate() {
            for (import, target) in unit.imports.iter().zip(&targets[f]) {
                if !import.everything {
                    continue;
                }
                let Some(k) = target else {
                    continue;
                };
                match self.wildcard_source(k, Some(ns_name)) {
                    Some(WildcardSource::Names(names)) => wildcard[f].extend(names),
                    Some(WildcardSource::Unknown) => blind[f] = true,
                    Some(WildcardSource::Refused(_)) | None => {}
                }
            }
        }

        let mut edges: BTreeMap<String, Span> = BTreeMap::new();
        for (f, unit) in files.iter().enumerate() {
            let levels = PrePass {
                e: self,
                files,
                declared: &declared,
                qualified: &qualified,
                imported: &imported,
                qualifiers: &qualifiers,
                wildcard: &wildcard,
                file: f,
                imports: true,
                ns: ns_name,
            };
            let mut found = |target: String, span: Span| {
                edges.entry(target).or_insert(span);
            };
            for (import, target) in unit.imports.iter().zip(&targets[f]) {
                // Read as a project namespace's full name, not as something
                // inside a name declared here.
                if target.as_deref() == Some(import.path.text.as_str())
                    && let Some(q) = longest_namespace(self, &import.path.text, true)
                    && q != ns_name
                {
                    found(q, import.path.span);
                }
                // An item that is a project namespace is used by importing
                // it, so it is checked first, whatever the order of names.
                for (item, _) in &import.items {
                    if let Some(k) = target {
                        let key = format!("{k}.{}", item.text);
                        if self.session.project.is_namespace(&key) && key != ns_name {
                            found(key, item.span);
                        }
                    }
                }
            }
            if blind[f] {
                continue;
            }
            for n in &unit.refs {
                let Some((first, rest)) = n.text.split_once('.') else {
                    continue;
                };
                let full = match qualifier(&levels, first) {
                    Qualifier::Project => n.text.clone(),
                    // Through a namespace imported as a qualifier:
                    // what it is a prefix of, if it isn't one itself.
                    Qualifier::Imported(key) => format!("{key}.{rest}"),
                    _ => continue,
                };
                if let Some(q) = longest_namespace(self, &full, false)
                    && q != ns_name
                {
                    found(q, n.span);
                }
            }
        }
        edges
            .into_iter()
            .map(|(target, span)| Edge { target, span })
            .collect()
    }

    /// Each import's namespace in each of a namespace's files, read without
    /// any imports, as checking reads it.
    fn import_targets(
        &self,
        ns_name: &str,
        files: &[&FileSketch],
        declared: &HashSet<&str>,
        qualified: &[(&str, usize)],
    ) -> Vec<Vec<Option<String>>> {
        let own_root = format!("{ns_name}.");
        let no_names: Vec<HashSet<&str>> = vec![HashSet::default(); files.len()];
        let no_qualifiers: Vec<HashMap<&str, Vec<String>>> = vec![HashMap::default(); files.len()];
        let none: Vec<HashSet<String>> = vec![HashSet::default(); files.len()];
        (files.iter().enumerate())
            .map(|(f, unit)| {
                let path_levels = PrePass {
                    e: self,
                    files,
                    declared,
                    qualified,
                    imported: &no_names,
                    qualifiers: &no_qualifiers,
                    wildcard: &none,
                    file: f,
                    imports: false,
                    ns: ns_name,
                };
                (unit.imports.iter())
                    .map(|i| import_target(&path_levels, &i.path.text, &own_root))
                    .collect()
            })
            .collect()
    }

    /// The functions and theorems project namespace `ns_name` (with these
    /// files) adds to another namespace's type, written `T.f` for a `T` it
    /// doesn't declare, each as its key with the full name of the type `T`
    /// is: the project type the file imports as `T`, by name or with
    /// `(..)`, or `None` when no project import brings a `T` (a std type).
    /// What an unknown field's note matches against the type looked in, so
    /// it never offers another type's function of the same short name.
    pub fn namespace_extensions_of(
        &self,
        ns_name: &str,
        files: &[&FileSketch],
    ) -> Vec<(String, Option<String>)> {
        let (declared, qualified) = declared_parts(files);
        let targets = self.import_targets(ns_name, files, &declared, &qualified);
        let own: HashSet<&str> = (files.iter())
            .flat_map(|s| &s.declared)
            .map(|(k, _)| k.as_str())
            .collect();
        let mut out = Vec::new();
        for (unit, targets) in files.iter().zip(&targets) {
            for (key, kind) in &unit.declared {
                if !matches!(kind, KeyKind::Definition | KeyKind::Theorem) {
                    continue;
                }
                let Some((ty, f)) = key.split_once('.') else {
                    continue;
                };
                if f.contains('.') || own.contains(ty) {
                    continue;
                }
                let by_name = (unit.imports.iter().zip(targets)).find_map(|(import, target)| {
                    let (item, _) = import.items.iter().find(|(_, local)| local == ty)?;
                    Some(format!("{}.{}", target.as_ref()?, item.text))
                });
                let by_everything = || {
                    (unit.imports.iter().zip(targets)).find_map(|(import, target)| {
                        let k = target.as_ref().filter(|_| import.everything)?;
                        let names = self.session.project.names_of(k)?;
                        names.contains(ty).then(|| format!("{k}.{ty}"))
                    })
                };
                out.push((format!("{ns_name}.{key}"), by_name.or_else(by_everything)));
            }
        }
        out
    }

    /// The longest project namespace `Q` with `path == Q` (if `equal`) or
    /// `path` starting with `Q.`.
    pub(crate) fn longest_namespace(&self, path: &str, equal: bool) -> Option<String> {
        if equal && self.session.project.is_namespace(path) {
            return Some(path.to_string());
        }
        self.session.project.owner(path)
    }
}

/// The names `import N (..)` brings from namespace `ns`: what its files
/// declare without a qualifier (types, abilities, definitions, theorems,
/// synonyms), sorted. A qualified declaration such as `def Range.size` lands
/// under `Range`, never directly in `ns`; tests and equations declare no
/// name.
pub fn direct_names(ns: &NamespaceSyntax) -> BTreeSet<String> {
    ns.files
        .iter()
        .flat_map(|unit| unit.module.decls.iter())
        .map(written)
        .filter(|text| !text.is_empty() && !text.contains('.'))
        .map(str::to_string)
        .collect()
}

/// The text of the name a declaration declares, as written.
fn written(decl: &Decl) -> &str {
    match decl {
        Decl::Data { name, .. }
        | Decl::Ability { name, .. }
        | Decl::Signature { name, .. }
        | Decl::Rules { name, .. } => &name.text,
        Decl::Test { .. } | Decl::Equation { .. } => "",
    }
}

/// A file's declarations, each signature with its equations.
pub(crate) fn grouped(decls: &[Decl]) -> Vec<(&Decl, &[Decl])> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < decls.len() {
        match &decls[i] {
            Decl::Signature { name, .. } => {
                let mut end = i + 1;
                while let Some(Decl::Equation { name: n, .. }) = decls.get(end)
                    && n.text == name.text
                {
                    end += 1;
                }
                out.push((&decls[i], &decls[i + 1..end]));
                i = end;
            }
            Decl::Equation { .. } => i += 1,
            decl => {
                out.push((decl, &decls[..0]));
                i += 1;
            }
        }
    }
    out
}

/// What the pre-pass knows about names, reading one file of a namespace
/// (docs/proposals/multi-file.md §4.6): the same routine as checking, over
/// what can be known before anything is checked.
/// What a namespace's files declare unqualified, and the first part of
/// each qualified declaration with its file: what [`PrePass`] reads names
/// against.
fn declared_parts<'a>(files: &[&'a FileSketch]) -> (HashSet<&'a str>, Vec<(&'a str, usize)>) {
    let mut declared: HashSet<&str> = HashSet::default();
    let mut qualified: Vec<(&str, usize)> = Vec::new();
    for (f, unit) in files.iter().enumerate() {
        for text in &unit.names {
            match text.split_once('.') {
                None => {
                    declared.insert(text.as_str());
                }
                Some((first, _)) => qualified.push((first, f)),
            }
        }
    }
    (declared, qualified)
}

struct PrePass<'e, 'a> {
    e: &'e Elaborator,
    /// The namespace's files.
    files: &'e [&'a FileSketch],
    /// The unqualified names the namespace declares, in any file.
    declared: &'e HashSet<&'a str>,
    /// The first component and file of each qualified declaration.
    qualified: &'e [(&'a str, usize)],
    /// The names each file imports.
    imported: &'e [HashSet<&'a str>],
    /// The project namespaces each file imports as qualifiers, by name.
    qualifiers: &'e [HashMap<&'a str, Vec<String>>],
    /// The names each file's `(..)` imports bring.
    wildcard: &'e [HashSet<String>],
    file: usize,
    /// Whether the file's imports count: not for an import's own path.
    imports: bool,
    /// The namespace being read.
    ns: &'e str,
}

impl PrePass<'_, '_> {
    fn short_in(&self, first: &str, file: usize) -> bool {
        self.declared.contains(first)
            || (self.imports
                && (self.imported[file].contains(first) || self.wildcard[file].contains(first)))
            || self.e.scope.is_prelude(first)
    }
}

impl QualifierLevels for PrePass<'_, '_> {
    /// Whether the name is one the namespace declares.
    type Short = bool;

    fn short(&self, first: &str) -> Option<bool> {
        self.short_in(first, self.file)
            .then(|| self.declared.contains(first))
    }

    fn own_declaration(&self, declared: &bool) -> bool {
        *declared
    }

    fn imported_namespaces(&self, first: &str) -> Vec<String> {
        if !self.imports {
            return Vec::new();
        }
        let mut keys: Vec<String> = Vec::new();
        for key in self.qualifiers[self.file].get(first).into_iter().flatten() {
            if !keys.contains(key) {
                keys.push(key.clone());
            }
        }
        keys
    }

    fn own_namespace(&self, first: &str) -> bool {
        first != STD
            && !self.e.session.project.is_prefix(first)
            && !self.library_namespace(first)
            && self
                .qualified
                .iter()
                .any(|(q, file)| *q == first && !self.short_in(first, *file))
    }

    fn project_namespace(&self, first: &str) -> bool {
        self.e.is_project_qualifier(first)
    }

    fn library_namespace(&self, _: &str) -> bool {
        // Only default names (found as short names) and imported ones
        // (likewise, through `imported`) work as qualifiers (D50).
        false
    }

    fn short_key(&self, first: &str, _: &bool) -> Option<String> {
        if self.declared.contains(first) {
            Some(format!("{}.{first}", self.ns))
        } else {
            self.e.scope.std_root_key(first).map(str::to_string)
        }
    }

    fn holds_names(&self, key: &str) -> bool {
        let inside = |key: &str, prefix: &str| {
            key.strip_prefix(prefix)
                .is_some_and(|rest| rest.starts_with('.'))
        };
        let own = key
            .strip_prefix(self.ns)
            .and_then(|rest| rest.strip_prefix('.'));
        let declared = own.is_some_and(|own| {
            (self.files.iter())
                .flat_map(|file| &file.declared)
                .any(|(name, _)| inside(name, own))
        });
        declared || self.e.session.project.is_prefix(key) || self.e.scope.is_namespace(key)
    }

    fn in_project(&self, path: &str) -> bool {
        self.e.longest_namespace(path, true).is_some()
    }
}

// ---- Checking only some theorems ---------------------------------------

/// A namespace's syntax, for [`plan_theorems`]; or a file's on its own, for
/// [`plan_known_theorems`].
pub struct PlanNamespace<'a> {
    /// Empty for a file on its own with no namespace line, whose theorems'
    /// full names are as written.
    pub name: &'a str,
    pub modules: Vec<&'a Module>,
    /// Whether the theorems nothing needs are left out: the namespaces the
    /// command named (the others are what those use, checked in full).
    pub pruned: bool,
}

impl PlanNamespace<'_> {
    /// The full name of what is written `written` here.
    fn full_name(&self, written: &str) -> String {
        if self.name.is_empty() {
            written.to_string()
        } else {
            format!("{}.{written}", self.name)
        }
    }

    /// How the declaration `full` would be written here, if it could be
    /// this namespace's.
    pub fn written<'n>(&self, full: &'n str) -> Option<&'n str> {
        if self.name.is_empty() {
            return Some(full);
        }
        full.strip_prefix(self.name)?.strip_prefix('.')
    }

    /// The full names of its theorems, in the order they are written.
    pub fn theorems(&self) -> impl Iterator<Item = String> {
        (self.modules.iter())
            .flat_map(|m| &m.decls)
            .filter_map(theorem_name)
            .map(|written| self.full_name(written))
    }
}

/// Which theorems a check of only some of them leaves unchecked.
#[derive(Debug, Default)]
pub struct TheoremPlan {
    /// For each namespace with any: the names of its theorems left out, as
    /// written in the namespace (`Proofs.foo` is written `foo`, or
    /// `List.foo` for a theorem declared under `List`).
    pub skip: BTreeMap<String, BTreeSet<String>>,
    /// The theorems of the namespaces pruned, and how many of them are
    /// checked.
    pub total: usize,
    pub checked: usize,
}

/// `E-PROOF-PRIVATE` if a proper prefix of `full` names a top-level theorem:
/// everything under a theorem's name is what its proof defines (D3736). A
/// local theorem's prefix (`f.lemma`) would need a walk of the syntax.
fn proof_private_prefix(namespaces: &[PlanNamespace], full: &str) -> Option<Diagnostic> {
    full.rmatch_indices('.').find_map(|(i, _)| {
        let prefix = &full[..i];
        let theorem = (namespaces.iter()).any(|ns| ns.theorems().any(|name| name == prefix));
        theorem.then(|| {
            Diagnostic::error(
                "E-PROOF-PRIVATE",
                format!(
                    "`{full}` is defined inside the proof of `{prefix}` and can be used only there"
                ),
            )
            .with_note(
                "a theorem's proof is sealed, so what it defines is private to it; to use it \
                 elsewhere, make it a top-level `theorem` or `def`",
            )
        })
    })
}

/// The name of a theorem's declaration, as written.
fn theorem_name(decl: &Decl) -> Option<&str> {
    match decl {
        Decl::Signature {
            name,
            theorem: true,
            ..
        } => Some(name.text.as_str()),
        _ => None,
    }
}

/// [`crate::module::WALK_MARKER`]'s text.
const WALK_REF: &str = "%walk";

/// Whether a declaration is tagged `@[walk]`, `@[walk.bind]`, `@[walk.done]`
/// or `@[walk.weaken]`.
fn is_walk_lemma(decl: &Decl) -> bool {
    matches!(decl, Decl::Signature { attrs, .. }
        if attrs.iter().any(|a| a.name.text == "walk" || a.name.text.starts_with("walk.")))
}

/// The last segment of a written name.
fn last_segment(text: &str) -> &str {
    text.rsplit('.').next().unwrap_or(text)
}

/// The qualified names of the theorems, in `namespaces`, that end in
/// `.{full}`: what a name in `only` may have left out. For a file with no
/// namespace line, also those `full` ends in: traces and run-time messages
/// call its theorem `total` `Main.total`. At most three, sorted and without repeats.
fn theorems_ending_with(namespaces: &[PlanNamespace], full: &str) -> Vec<String> {
    let ends = |long: &str, short: &str| {
        (long.strip_suffix(short)).is_some_and(|rest| rest.ends_with('.'))
    };
    let mut found: BTreeSet<String> = BTreeSet::new();
    for ns in namespaces {
        found.extend(
            ns.theorems()
                .filter(|name| ends(name, full) || (ns.name.is_empty() && ends(full, name))),
        );
    }
    let mut found: Vec<String> = found.into_iter().collect();
    found.truncate(3);
    found
}

/// The one of `theorems` (full names) that `full` is likely a misspelling
/// of: the nearest, if it is within what [`crate::scope::near_miss`] allows
/// for the last part of the name. The parts before it are longer, and would
/// allow two edits of a short name (`Day.foo`, `Day.bar`).
pub fn nearest_theorem(theorems: impl Iterator<Item = String>, full: &str) -> Option<String> {
    theorems
        .map(|name| (crate::scope::edit_distance(&name, full), name))
        .filter(|(distance, _)| crate::scope::near_miss(*distance, last_segment(full)))
        .min()
        .map(|(_, name)| name)
}

/// `did you mean`'s list: `` `a` ``, `` `a` or `b` ``, or
/// `` `a`, `b` or `c` ``.
fn quoted_list(items: &[String]) -> String {
    match items {
        [one] => format!("`{one}`"),
        [a, b] => format!("`{a}` or `{b}`"),
        [a, b, c] => format!("`{a}`, `{b}` or `{c}`"),
        _ => items
            .iter()
            .map(|i| format!("`{i}`"))
            .collect::<Vec<_>>()
            .join(", "),
    }
}

/// Which theorems of the pruned namespaces must still be checked for
/// `only` (full names) to be: the named ones; and every theorem that a
/// declaration kept refers to, by name, in its own namespace or in a
/// namespace after it. Every declaration that isn't a theorem is kept (and
/// so what it refers to), as are all the declarations of the namespaces not
/// pruned. `namespaces` are in canonical order (each after what it uses).
///
/// This is worked out from the names written alone, without resolving
/// them, so it errs towards keeping: a theorem is kept if any kept
/// declaration writes a name with the same last segment, or a dot call to a
/// method with that name. What it can't see is a theorem that checking
/// would use without writing its name, which no part of the language does
/// for the theorems a project declares. Should one be skipped that was
/// needed, the use fails (the name is unchecked), never passes.
///
/// A walk does use theorems without writing them: the `@[walk]`,
/// `@[walk.bind]`, `@[walk.done]` and `@[walk.weaken]` lemmas of its
/// namespace and those it depends on. So a theorem so tagged is kept when
/// any kept declaration, in its namespace or a later one, contains a walk
/// ([`WALK_MARKER`]). This keeps every tagged lemma of the earlier
/// namespaces, which is a superset of the ones the walk can see.
///
/// `Err` says why each name in `only` that isn't a theorem of a namespace
/// pruned isn't one.
pub fn plan_theorems(
    namespaces: &[PlanNamespace],
    only: &[String],
) -> Result<TheoremPlan, Vec<NotATheorem>> {
    // Every name in `only` must be a theorem of a pruned namespace; each
    // that isn't is reported, so a batch with one bad name says so for all.
    let errors: Vec<NotATheorem> = (only.iter())
        .filter_map(|full| not_a_theorem(namespaces, full, "the namespaces being checked"))
        .collect();
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(plan_known_theorems(namespaces, only))
}

/// A name given to `--only` that isn't a theorem.
pub struct NotATheorem {
    /// The name, as given.
    pub name: String,
    /// Whether nothing of that name was found, rather than something else.
    pub undeclared: bool,
    pub error: Diagnostic,
}

/// Why `full`, named with `--only`, isn't a theorem of a pruned namespace of
/// `namespaces`; `None` if it is one. `place` says where it was looked for.
pub fn not_a_theorem(namespaces: &[PlanNamespace], full: &str, place: &str) -> Option<NotATheorem> {
    let because = |undeclared: bool, error: Diagnostic| {
        Some(NotATheorem {
            name: full.to_string(),
            undeclared,
            error,
        })
    };
    let unknown = |undeclared: bool, message: String| {
        because(undeclared, Diagnostic::error("E-UNKNOWN-THEOREM", message))
    };
    let mut found: Option<(&str, bool, bool)> = None;
    for ns in namespaces {
        let Some(written) = ns.written(full) else {
            continue;
        };
        for decl in ns.modules.iter().flat_map(|m| &m.decls) {
            match decl {
                Decl::Signature { name, theorem, .. } if name.text == written => {
                    found = Some((ns.name, ns.pruned, *theorem));
                }
                Decl::Data { name, .. } | Decl::Ability { name, .. } if name.text == written => {
                    found = Some((ns.name, ns.pruned, false));
                }
                _ => {}
            }
        }
    }
    match found {
        None => {
            if let Some(private) = proof_private_prefix(namespaces, full) {
                return because(false, private);
            }
            let mut message = format!("there's no theorem `{full}` in {place}");
            let mut suggestions = theorems_ending_with(namespaces, full);
            if suggestions.is_empty() {
                let theorems = namespaces.iter().flat_map(PlanNamespace::theorems);
                suggestions.extend(nearest_theorem(theorems, full));
            }
            if !suggestions.is_empty() {
                message.push_str(&format!("; did you mean {}?", quoted_list(&suggestions)));
            }
            unknown(true, message)
        }
        Some((_, _, false)) => unknown(false, format!("`{full}` is not a theorem")),
        Some((ns, false, true)) => unknown(
            false,
            format!(
                "theorem `{full}` is in namespace {ns}, which is only checked as what \
                 others use; name {ns} too"
            ),
        ),
        Some((_, true, true)) => None,
    }
}

/// [`plan_theorems`] once the names in `only` are known to be theorems. For
/// files each on its own, one is planned at a time, and a name may be
/// another file's.
pub fn plan_known_theorems(namespaces: &[PlanNamespace], only: &[String]) -> TheoremPlan {
    let only: BTreeSet<&str> = only.iter().map(String::as_str).collect();
    let mut plan = TheoremPlan::default();
    // Last segments of the names that kept declarations of later
    // namespaces write.
    let mut wanted: BTreeSet<String> = BTreeSet::new();
    for ns in namespaces.iter().rev() {
        let groups: Vec<(&Decl, &[Decl])> =
            ns.modules.iter().flat_map(|m| grouped(&m.decls)).collect();
        let refs: Vec<BTreeSet<String>> = groups
            .iter()
            .map(|(decl, equations)| {
                decl_refs(decl, equations)
                    .into_iter()
                    .flat_map(|(r, _)| match r {
                        Ref::Name(n) => vec![last_segment(&n.text).to_string()],
                        Ref::Dot(n, field, _) => {
                            vec![last_segment(&n.text).to_string(), field]
                        }
                    })
                    .collect()
            })
            .collect();
        let mut kept: Vec<bool> = groups
            .iter()
            .map(|(decl, _)| match theorem_name(decl) {
                None => true,
                Some(written) => {
                    !ns.pruned
                        || (is_walk_lemma(decl) && wanted.contains(WALK_REF))
                        || only.contains(ns.full_name(written).as_str())
                        || wanted.contains(last_segment(written))
                }
            })
            .collect();
        loop {
            let mut changed = false;
            let used: BTreeSet<&String> = refs
                .iter()
                .zip(&kept)
                .filter(|(_, k)| **k)
                .flat_map(|(r, _)| r)
                .collect();
            for (i, (decl, _)) in groups.iter().enumerate() {
                if !kept[i]
                    && let Some(written) = theorem_name(decl)
                    && (used.contains(&last_segment(written).to_string())
                        || (is_walk_lemma(decl) && used.contains(&WALK_REF.to_string())))
                {
                    kept[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (i, (decl, _)) in groups.iter().enumerate() {
            if let Some(written) = theorem_name(decl)
                && ns.pruned
            {
                plan.total += 1;
                if kept[i] {
                    plan.checked += 1;
                } else {
                    plan.skip
                        .entry(ns.name.to_string())
                        .or_default()
                        .insert(written.to_string());
                }
            }
            if kept[i] {
                wanted.extend(refs[i].iter().cloned());
            }
        }
    }
    plan
}
