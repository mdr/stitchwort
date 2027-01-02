//! `L-IMPORT-SHADOW`: a declaration of the module that takes the name an
//! `import N (..)` of the same file also brings.
//!
//! The module's own names come before a `(..)` import's (docs/proposals/
//! namespaces.md §4.4), so in this file the short name means the declaration, not the import's,
//! with nothing to say so, though what the file calls `name` may have been
//! meant for the other one. A named import (`import N (x)`)
//! beside such a declaration is `E-IMPORT-CLASH` already; this is the
//! wildcard's counterpart, which must stay accepted (it may be on purpose).
//! An `import Std… (..)` is not looked at: your own `size` beside
//! `import Std.Map (..)` is ordinary, and `m.size` and `Map.size` still
//! reach the library's. A library file is not looked at: its "module" is the prelude's root, which
//! every library file shares, so its names are not the file's own.
//! The warning is at the declaration when it is in the file with the
//! `import`, at the `import` when another file of the namespace declares it.

use stitchwort_syntax::Diagnostic;

use crate::Elaborator;
use crate::lint::IMPORT_SHADOW;
use crate::project::SourceUnit;
use crate::scope::{Level, Resolved, display};

impl Elaborator {
    /// The `L-IMPORT-SHADOW` warnings of a module's files, once everything
    /// in them has been checked.
    pub(crate) fn import_shadows(&mut self, files: &[SourceUnit]) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        if !self.lints_on()
            || self.unit.loading_prelude
            || files
                .iter()
                .any(|f| !f.module.failed.is_empty() || !f.module.failed_imports.is_empty())
        {
            return found;
        }
        for (file, unit) in files.iter().enumerate() {
            // A session's imports aren't of what is typed into it, where a
            // declaration is meant to take a name over.
            if unit.module.imports.is_empty() {
                continue;
            }
            let saved = self.unit.module.file.replace(file);
            for (name, key, import) in self.scope.wildcard_brought(file) {
                let Resolved::Found {
                    level: Level::Module,
                    key: own,
                    span,
                    ..
                } = self.resolve_short(&name, true)
                else {
                    continue;
                };
                if own == key {
                    continue;
                }
                let library = key == "Std" || key.starts_with("Std.");
                if library {
                    continue;
                }
                let from = display(crate::scope::parent(&key).unwrap_or(&key));
                // The warning is put at the declaration when it is in the
                // `import`'s file, and at the `import` when it isn't.
                let declaration = (span, format!("`{name}` means this declaration"));
                let brings = (import, format!("`{from}` also declares `{name}`"));
                let (first, second) = if span.file == import.file {
                    (declaration, brings)
                } else {
                    (brings, declaration)
                };
                let way = match self.import_renamed(&key) {
                    Some((import, renamed)) if !self.full_names_reach(&key) => {
                        format!("add `{import}` and write `{renamed}`")
                    }
                    _ => format!("write `{}` in full", display(&key)),
                };
                let d = Diagnostic::warning(
                    IMPORT_SHADOW,
                    format!(
                        "`{name}` here means this declaration, not `{}` from `import {from} (..)`",
                        display(&key),
                    ),
                )
                .with_label(first.0, first.1)
                .with_label(second.0, second.1)
                .with_note(format!(
                    "{way} to mean the imported one, or rename this declaration"
                ));
                found.push(d);
            }
            self.unit.module.file = saved;
        }
        found
    }
}
