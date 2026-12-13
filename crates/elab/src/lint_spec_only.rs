//! Hints whose case is efficiency (`L-SUM-BY`, `L-PRODUCT-BY`) stay quiet in a definition
//! that only theorems, `Prop` definitions and tests use (SW-6839): nothing
//! runs it, so how long it takes doesn't matter, and the form its proofs
//! unfold is the one to keep.
//!
//! Read from the namespace's own declarations, found by name, once
//! everything is checked, like `L-ARBITRARY-FUEL`; a use from another
//! namespace isn't seen. A definition nothing uses is a program as far as
//! this goes.

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::Decl;

use crate::Elaborator;
use crate::lint::{PRODUCT_BY, SUM_BY, result_is_prop};
use crate::module::{Ref, free_names_of};
use crate::project::SourceUnit;

fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

impl Elaborator {
    /// Drops the efficiency hints among `diagnostics` that lie in a
    /// definition only spec code uses.
    pub(crate) fn drop_spec_only_hints(
        &self,
        files: &[SourceUnit],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        if !diagnostics
            .iter()
            .any(|d| d.code == SUM_BY || d.code == PRODUCT_BY)
        {
            return;
        }
        let decls: Vec<&Decl> = files.iter().flat_map(|f| &f.module.decls).collect();
        // What each declaration names, by last segment; `spec` marks theorems,
        // `Prop` definitions and tests.
        let mut spec: HashSet<&str> = HashSet::default();
        let mut mentions: HashMap<&str, HashSet<String>> = HashMap::default();
        let mut tests: HashSet<String> = HashSet::default();
        for decl in &decls {
            match decl {
                Decl::Signature {
                    name, ty, theorem, ..
                } => {
                    if *theorem || result_is_prop(ty) {
                        spec.insert(&name.text);
                    }
                }
                Decl::Equation {
                    name, rhs, guard, ..
                } => {
                    let entry = mentions.entry(&name.text).or_default();
                    for e in rhs.iter().chain(guard.iter().map(|g| &g.cond)) {
                        entry.extend(refs(e));
                    }
                }
                Decl::Test { expr, .. } => tests.extend(refs(expr)),
                _ => {}
            }
        }
        // A definition is spec-only when something uses it and every user is
        // spec code, or spec-only itself.
        let names: Vec<&str> = mentions.keys().copied().collect();
        let mut only: HashSet<&str> = HashSet::default();
        loop {
            let mut grown = false;
            for &name in &names {
                if only.contains(name) || spec.contains(name) {
                    continue;
                }
                let key = last(name);
                let users: Vec<&str> = (names.iter().copied())
                    .filter(|u| *u != name && mentions[u].contains(key))
                    .collect();
                let used_by_test = tests.contains(key);
                if (!users.is_empty() || used_by_test)
                    && users.iter().all(|u| spec.contains(u) || only.contains(u))
                {
                    only.insert(name);
                    grown = true;
                }
            }
            if !grown {
                break;
            }
        }
        if only.is_empty() {
            return;
        }
        // Where each such definition is written.
        let mut spans = Vec::new();
        for decl in &decls {
            if let Decl::Equation { name, span, .. } = decl
                && only.contains(name.text.as_str())
            {
                spans.push(*span);
            }
        }
        diagnostics.retain(|d| {
            (d.code != SUM_BY && d.code != PRODUCT_BY)
                || !d.labels.first().is_some_and(|l| {
                    spans.iter().any(|s| {
                        s.file == l.span.file && s.start <= l.span.start && l.span.end <= s.end
                    })
                })
        });
    }
}

/// The last segments of the names `expr` uses, as calls or dot calls.
fn refs(expr: &stitchwort_syntax::ast::Expr) -> Vec<String> {
    free_names_of(expr)
        .iter()
        .map(|r| match r {
            Ref::Name(n) => last(&n.text).to_string(),
            Ref::Dot(_, field, _) => last(field).to_string(),
        })
        .collect()
}
