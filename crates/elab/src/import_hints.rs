//! Hints that an import would bring a name that means nothing in a file, for
//! names that [`crate::scope`]'s own hints miss: an ability in a row, a
//! library name below the library's first level written from its last
//! namespace, `Client.overNet` for `Std.Http.Client.overNet` (SW-8651), and
//! the record type a literal's fields are of (SW-8667).

use std::collections::BTreeSet;

use stitchwort_syntax::ast::Decl;

use crate::Elaborator;
use crate::library::LibraryIndex;

impl LibraryIndex {
    /// The full names of the library's abilities.
    pub fn abilities(&self) -> BTreeSet<String> {
        (self.files.iter())
            .filter(|file| file.text.contains("ability "))
            .flat_map(|file| &file.module().decls)
            .filter_map(|decl| match decl {
                Decl::Ability { name, .. } => Some(format!("Std.{}", name.text)),
                _ => None,
            })
            .collect()
    }

    /// The full names of the library's record types with exactly `fields`.
    fn records_with(&self, fields: &BTreeSet<&str>) -> Vec<String> {
        let mut found: Vec<String> = (self.files.iter())
            .filter(|file| fields.iter().all(|f| file.text.contains(f)))
            .flat_map(|file| &file.module().decls)
            .filter_map(|decl| match decl {
                Decl::Data {
                    name,
                    ctors,
                    record: true,
                    interface: false,
                    ..
                } => {
                    let has: BTreeSet<&str> = (ctors.iter().flat_map(|c| &c.fields))
                        .map(|f| &*f.name.text)
                        .collect();
                    (has == *fields).then(|| format!("Std.{}", name.text))
                }
                _ => None,
            })
            .collect();
        found.sort();
        found
    }
}

impl Elaborator {
    /// For a record literal of `fields` whose type nothing says, where no
    /// record type in scope has exactly those: the types of the project that
    /// do, or else of the library, with the import if there is only one.
    pub(crate) fn record_elsewhere(
        &self,
        fields: &[&str],
    ) -> Option<(String, Option<(String, String)>)> {
        let written: BTreeSet<&str> = fields.iter().copied().collect();
        if self.unit.loading_prelude || written.is_empty() || written.len() != fields.len() {
            return None;
        }
        crate::reads::for_diagnostic(|| {
            let sorted: Vec<&str> = written.iter().copied().collect();
            let mut found = self.session.project.records_with(sorted.join(" "));
            found.retain(|(ns, _)| self.brings(ns));
            if found.is_empty() {
                found = (self.library_index()?.records_with(&written).into_iter())
                    .filter_map(|key| Some((key.rsplit_once('.')?.0.to_string(), key)))
                    .collect();
            }
            let (ns, key) = found.first()?;
            let item = |ns: &str, key: &str| key[ns.len() + 1..].to_string();
            let first = item(ns, key);
            if found.len() == 1 {
                let note = format!("`{key}` has them: add `import {ns} ({first})`");
                return Some((note, Some((ns.clone(), first))));
            }
            let shown: Vec<String> = (found.iter().take(3))
                .map(|(_, key)| format!("`{key}`"))
                .collect();
            let more = match found.len() - shown.len() {
                0 => String::new(),
                n => format!(" ({n} more not shown)"),
            };
            let note = format!(
                "{}{more} have them: import the one you mean, as in `import {ns} ({first})`",
                crate::scope::or_list(&shown).replacen(" or ", " and ", 1)
            );
            Some((note, None))
        })
    }

    /// Whether the library's name `key` is an ability's: `Std.Entry` is a
    /// type, and importing it wouldn't help a row.
    pub(crate) fn is_library_ability(&self, key: &str) -> bool {
        (self.library_index()).is_some_and(|index| index.abilities().contains(key))
    }

    /// For the ability `name` of a row, which means nothing here: where the
    /// library or the project declares an ability of that name, with the
    /// import that brings it, if there is only one. Not where the name's
    /// first part means something else here, which the import would clash
    /// with.
    pub(crate) fn ability_elsewhere(
        &self,
        name: &str,
    ) -> Option<(String, Option<(String, String)>)> {
        crate::reads::for_diagnostic(|| {
            if self.unit.loading_prelude || !self.means_nothing(name) {
                return None;
            }
            if let Some(found) = self.project_ability(name) {
                return Some(found);
            }
            let index = self.library_index()?;
            let keys: Vec<String> = (index.abilities().into_iter())
                .filter(|key| key.ends_with(&format!(".{name}")))
                .collect();
            self.library_import_note(name, &keys)
        })
    }

    /// Library declarations below the library's first level that the dotted
    /// `name`, whose first part means nothing here, may be short for:
    /// `Std.Http.Client.overNet` for `Client.overNet`. `None` if one at the
    /// first level fits.
    pub(crate) fn deeper_library_name(
        &self,
        name: &str,
    ) -> Option<(String, Option<(String, String)>)> {
        if self.unit.loading_prelude || !name.contains('.') || !self.means_nothing(name) {
            return None;
        }
        let index = self.library_index()?;
        // `Client.overNet.x` may read a field of what `Client.overNet` is.
        let fits = |key: &str, short: &str| {
            (key.strip_suffix(short)).is_some_and(|k| k.starts_with("Std.") && k.ends_with('.'))
                && !index.is_candidate(key)
                && !self.tables.helper_keys.contains_key(key)
        };
        let mut short = name;
        loop {
            let mut keys: Vec<String> = (index.names())
                .map(|(key, _)| key)
                .filter(|key| fits(key, short))
                .map(str::to_string)
                .collect();
            keys.sort();
            if keys.iter().any(|key| *key == format!("Std.{short}")) {
                return None;
            }
            if !keys.is_empty() {
                return self.library_import_note(short, &keys);
            }
            short = short.rsplit_once('.')?.0;
            if !short.contains('.') {
                return None;
            }
        }
    }

    /// The note that the library has `keys`, each `name` in some namespace,
    /// and for a single one the import of `name`'s first part from there.
    fn library_import_note(
        &self,
        name: &str,
        keys: &[String],
    ) -> Option<(String, Option<(String, String)>)> {
        let first = name.split('.').next()?;
        let from = |key: &str| Some(key.strip_suffix(name)?.strip_suffix('.')?.to_string());
        let shown: Vec<String> = (keys.iter().take(3))
            .map(|key| format!("`{}`", self.shortest_written(key)))
            .collect();
        let namespace = from(keys.first()?)?;
        let note = format!(
            "the library has {}: write it in full, or `import {namespace} ({first})`",
            crate::scope::or_list(&shown)
        );
        let import = (keys.len() == 1).then(|| (namespace, first.to_string()));
        Some((note, import))
    }
}
