//! Hints that an import would bring a name that means nothing in a file, for
//! names that [`crate::scope`]'s own hints miss: an ability in a row, and a
//! library name below the library's first level written from its last
//! namespace, `Client.overNet` for `Std.Http.Client.overNet` (SW-8651).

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
}

impl Elaborator {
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
