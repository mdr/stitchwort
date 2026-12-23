//! Hints whose case is efficiency (`L-SUM-BY`, `L-PRODUCT-BY`, `L-FLAT-MAP`) stay quiet in a definition
//! that only theorems, `Prop` definitions and tests use (SW-6839): nothing
//! runs it, so how long it takes doesn't matter, and the form its proofs
//! unfold is the one to keep.
//!
//! Read from the namespace's own declarations, found by name, once
//! everything is checked, like `L-ARBITRARY-FUEL`; a use from another
//! namespace isn't seen, and a use is a name in a declaration's type or in
//! the right-hand sides and guards of its equations, a theorem's statement
//! and proof alike. A definition nothing uses is a program as far as this
//! goes.

use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_syntax::ast::{Attribute, Decl};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Elaborator;
use crate::lint::{
    ALLOW, ALLOW_UNUSED, FLAT_MAP, PRODUCT_BY, SUM_BY, allow_unused, by_name, result_is_prop,
};
use crate::module::{Ref, free_names_of};
use crate::project::SourceUnit;

fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn is_efficiency_hint(code: &str) -> bool {
    matches!(code, SUM_BY | PRODUCT_BY | FLAT_MAP)
}

/// Whether `attrs` allows one of the efficiency hints: the hints this pass may
/// drop, whose allows it then has to judge.
fn allows_an_efficiency_hint(attrs: &[Attribute]) -> bool {
    (attrs.iter()).any(|a| {
        a.name.text == ALLOW
            && a.arg
                .as_ref()
                .is_some_and(|(name, _)| by_name(name).is_some_and(|l| is_efficiency_hint(l.code)))
    })
}

impl Elaborator {
    /// Drops the efficiency hints among `diagnostics` that lie in a
    /// definition only spec code uses.
    pub(crate) fn drop_spec_only_hints(
        &self,
        files: &[SourceUnit],
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let decls: Vec<&Decl> = files.iter().flat_map(|f| &f.module.decls).collect();
        // Run for an allow of one of them too: the hint's own diagnostic was
        // what made the allow look used, and this pass is about to drop it
        // (SW-6851).
        let hinted = diagnostics.iter().any(|d| is_efficiency_hint(d.code));
        let allowed = decls.iter().any(|decl| {
            matches!(decl, Decl::Signature { attrs, .. } if allows_an_efficiency_hint(attrs))
        });
        if !hinted && !allowed {
            return;
        }
        // What each declaration names, in its signature type and its
        // equations, by last segment; `spec` marks theorems, `Prop`
        // definitions and tests.
        let mut spec: HashSet<&str> = HashSet::default();
        let mut mentions: HashMap<&str, HashSet<String>> = HashMap::default();
        let mut tests: HashSet<String> = HashSet::default();
        for decl in &decls {
            match decl {
                Decl::Signature {
                    name, ty, theorem, ..
                } => {
                    let entry = mentions.entry(&name.text).or_default();
                    entry.extend(refs(ty));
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
        // Where each such definition is written, and the allows on its
        // signature.
        let mut spans = Vec::new();
        let mut allows: Vec<(&str, Span)> = Vec::new();
        for decl in &decls {
            match decl {
                Decl::Signature { name, attrs, .. } if only.contains(name.text.as_str()) => {
                    for attr in attrs {
                        if attr.name.text == ALLOW
                            && let Some((allowed, _)) = &attr.arg
                            && by_name(allowed).is_some_and(|l| is_efficiency_hint(l.code))
                        {
                            allows.push((allowed.as_str(), attr.span));
                        }
                    }
                }
                Decl::Equation { name, span, .. } if only.contains(name.text.as_str()) => {
                    spans.push(*span);
                }
                _ => {}
            }
        }
        diagnostics.retain(|d| {
            !is_efficiency_hint(d.code)
                || !d.labels.first().is_some_and(|l| {
                    spans.iter().any(|s| {
                        s.file == l.span.file && s.start <= l.span.start && l.span.end <= s.end
                    })
                })
        });
        // An allow of a hint dropped here silences nothing: report it unless
        // the allow audit already did (it saw the hint fire) (SW-6851).
        if self.lints_on() {
            for (name, span) in allows {
                let reported = diagnostics.iter().any(|d| {
                    d.code == ALLOW_UNUSED && d.labels.first().is_some_and(|l| l.span == span)
                });
                if !reported {
                    diagnostics.push(allow_unused(name, span));
                }
            }
        }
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
