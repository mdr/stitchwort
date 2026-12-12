//! `L-REDUNDANT-BRACKETS`: brackets round one piece, `f (x) y`. The lowering
//! finds them, since they leave no trace in the expressions
//! ([`stitchwort_syntax::ast::Module::redundant_brackets`]); this reports
//! them, once the namespace has checked, except in a declaration that
//! allows the lint (`@[allow "redundant-brackets"]`).

use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{Attribute, Decl};

use crate::Elaborator;
use crate::lint::{REDUNDANT_BRACKETS, by_name, redundant_brackets_diagnostic};
use crate::project::SourceUnit;

impl Elaborator {
    /// The `L-REDUNDANT-BRACKETS` hints of a module's files.
    pub(crate) fn redundant_brackets(&self, files: &[SourceUnit]) -> Vec<Diagnostic> {
        if !self.lints_on() {
            return Vec::new();
        }
        let mut found = Vec::new();
        for unit in files {
            if unit.module.redundant_brackets.is_empty() {
                continue;
            }
            // Where each declaration starts, and whether its group allows
            // the lint: equations follow their signature.
            let mut owners: Vec<(u32, bool)> = Vec::new();
            let mut allowed = false;
            for decl in &unit.module.decls {
                allowed = match decl {
                    Decl::Signature { attrs, .. } => allows(attrs),
                    Decl::Equation { .. } => allowed,
                    _ => false,
                };
                owners.push((decl.span().start, allowed));
            }
            for span in &unit.module.redundant_brackets {
                let owner = owners.partition_point(|(start, _)| *start <= span.start);
                let allowed = owner.checked_sub(1).is_some_and(|i| owners[i].1);
                if !allowed {
                    found.push(redundant_brackets_diagnostic(*span));
                }
            }
        }
        found
    }
}

fn allows(attrs: &[Attribute]) -> bool {
    (attrs.iter())
        .filter(|a| a.name.text == "allow")
        .filter_map(|a| a.arg.as_ref())
        .any(|(name, _)| by_name(name).is_some_and(|l| l.code == REDUNDANT_BRACKETS))
}
