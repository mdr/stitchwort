//! `L-UNUSED-IMPORT`: a name an `import` lists that nothing in the file
//! uses.
//!
//! "Uses" is decided by the checker itself, not by reading the text: the
//! scope notes every import item a name lookup reaches while the module is
//! checked (`Scope::use_import`), whatever came of the lookup, and an item
//! never reached is unused. So a written `Set` or `Set.empty`, a
//! constructor or operation the item's type brings, a name in a signature,
//! a pattern, a tactic's argument or a doc link resolved through the import
//! all count, and so does a lookup that lost to another meaning. A lookup
//! made in a declaration that is rewound and checked again stays noted, so
//! a recheck can only find fewer unused names, never more. A dot call (`xs.toSet`), a pipe
//! section and an instance are found from types, never through an import,
//! so they don't count: that is the case the lint is for. Nor does a lookup
//! made only to print a name (a type in a message, or the editor's hovers,
//! which `check` doesn't make), so the editor and `lint --fix` find what
//! `lint` does; nor the loader's reading of a library method's written
//! result type, to find which files a chain of dot calls needs.
//!
//! A library file's `test` declarations aren't elaborated (they run under
//! the library test target), so the names written in them are looked up
//! once the module is checked instead (`test_names`), and count as uses.
//! A dot call on a local in them is not found, as in a program.
//!
//! Left alone (docs/syntax.md, "Lints"): `import N (..)`; an item that
//! didn't register (an error, a repeat, a constructor listed beside its
//! type); a constructor imported on its own; and, for a project namespace,
//! an item that is itself a namespace and an `import` none of whose names
//! is used, since those are what make the file's namespace depend on the
//! other, and its instances and extension functions come with that. Nothing
//! is said of a module with an error, a syntax error or an open goal.

use stitchwort_syntax::Diagnostic;

use crate::lint::UNUSED_IMPORT;
use crate::project::SourceUnit;
use crate::scope::STD;
use crate::{Elaborator, Global};

impl Elaborator {
    /// The `L-UNUSED-IMPORT` hints of a module's files, once everything in
    /// them has been checked and their doc links resolved.
    pub(crate) fn unused_imports(&mut self, files: &[SourceUnit]) -> Vec<Diagnostic> {
        let mut found = Vec::new();
        if !self.lints_on()
            || files
                .iter()
                .any(|f| !f.module.failed.is_empty() || !f.module.failed_imports.is_empty())
        {
            return found;
        }
        for (file, unit) in files.iter().enumerate() {
            let registered = self.scope.import_items(file);
            let saved = self.unit.module.file.replace(file);
            for import in &unit.module.imports {
                if import.everything.is_some() {
                    continue;
                }
                let Some(namespace) = self.import_namespace(&import.path) else {
                    continue;
                };
                let library = namespace == STD || namespace.starts_with("Std.");
                let unused: Vec<_> = (import.items.iter())
                    .filter(|item| {
                        let at = item.local().span;
                        let key = format!("{namespace}.{}", item.name.text);
                        let declared =
                            !matches!(self.scope.get(&key), None | Some((Global::Failed, _)));
                        registered.contains(&at)
                            && !self.scope.import_used(at)
                            && !(library && self.is_moved_loop(&key))
                            && (declared || (library && self.scope.is_namespace(&key)))
                    })
                    .collect();
                if !library && unused.len() == import.items.len() {
                    continue;
                }
                for item in unused {
                    let local = &item.local().text;
                    found.push(
                        Diagnostic::hint(
                            UNUSED_IMPORT,
                            format!("`{local}` is imported but not used"),
                        )
                        .with_label(
                            item.name.span.to(item.local().span),
                            format!("nothing in this file uses `{local}`"),
                        )
                        .with_note(
                            "dot calls (`xs.toSet`), pipe sections (`|> .size`) and instances \
                             are found from types and need no import",
                        ),
                    );
                }
            }
            self.unit.module.file = saved;
        }
        found
    }
}
