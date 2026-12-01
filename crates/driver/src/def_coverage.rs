//! `stitchwort audit --coverage` (SW-5447, docs/research/agent-languages.md
//! idea 8): for each written definition, whether a theorem is about it,
//! only a test or an example is, or nothing is.
//!
//! "About" is a mention in the statement, the checked type, not the proof:
//! a theorem whose proof merely uses a definition says nothing about it.
//! A theorem named `…Example` is an example (it pins one case), so it only
//! makes a definition tested. A test counts when its body mentions the
//! definition.

use std::collections::BTreeSet;

use serde::Serialize;
use stitchwort_core::DefId;
use stitchwort_core::assumption::{Decl, mentions};
use stitchwort_core::term::Term;

use crate::audit::Generated;
use crate::driver::Session;

/// How well a definition is covered, from best to worst.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Level {
    /// A theorem's statement mentions it.
    Proved,
    /// Only tests or examples mention it.
    Tested,
    /// Nothing mentions it.
    Untouched,
}

impl Level {
    pub fn name(self) -> &'static str {
        match self {
            Level::Proved => "proved",
            Level::Tested => "tested",
            Level::Untouched => "untouched",
        }
    }
}

/// One definition's coverage.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DefCoverage {
    pub name: String,
    pub level: Level,
    pub file: String,
    pub line: usize,
}

/// A namespace's counts.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct NamespaceCounts {
    pub namespace: String,
    pub proved: usize,
    pub tested: usize,
    pub untouched: usize,
}

/// The report: the definitions, untouched first, and the counts by
/// namespace.
#[derive(Clone, Debug, Serialize)]
pub struct CoverageReport {
    pub version: u32,
    pub namespaces: Vec<NamespaceCounts>,
    pub total: NamespaceCounts,
    pub definitions: Vec<DefCoverage>,
}

/// The owner of a lifted helper (`f.%match1` is `f`'s).
fn owner(path: &str) -> &str {
    path.split_once(".%").map_or(path, |(head, _)| head)
}

impl Session {
    /// The coverage of the written definitions whose namespace is under one
    /// of `scope` (or, with `scope` empty, outside the library), judged
    /// against everything the session has loaded.
    pub fn def_coverage(&self, scope: &[String]) -> CoverageReport {
        let g = self.elab.ev();
        let made = Generated::new(&g);
        let n = g.env.defs().len();
        let tests: BTreeSet<DefId> = self.elab.tests().iter().map(|t| t.def).collect();
        let test_paths: BTreeSet<String> =
            tests.iter().map(|t| g.def(*t).path().to_string()).collect();
        let mut proved = BTreeSet::new();
        let mut tested = BTreeSet::new();
        for i in 0..n {
            let id = DefId(i);
            let def = g.def(id);
            let path = def.path().to_string();
            if made.contains(&g, id) || def.assumption().is_some() {
                continue;
            }
            if tests.contains(&id) || test_paths.contains(owner(&path)) {
                mentions(&g, Decl::Def(id), &mut |d| {
                    if let Decl::Def(used) = d {
                        tested.insert(used);
                    }
                });
            } else if def.theorem() && !path.contains('%') {
                let into = if path.ends_with("Example") {
                    &mut tested
                } else {
                    &mut proved
                };
                for (sub, _) in def.ty().subterms() {
                    if let Term::Def(used) = sub {
                        into.insert(*used);
                    }
                }
            }
        }
        let in_scope = |namespace: &str| {
            if scope.is_empty() {
                !(namespace == "Std" || namespace.starts_with("Std."))
            } else {
                scope.iter().any(|s| {
                    namespace == s
                        || namespace
                            .strip_prefix(s.as_str())
                            .is_some_and(|r| r.starts_with('.'))
                })
            }
        };
        let mut definitions = Vec::new();
        for i in 0..n {
            let id = DefId(i);
            let def = g.def(id);
            let path = def.path().to_string();
            let namespace = path.rsplit_once('.').map_or("", |(ns, _)| ns);
            if def.theorem()
                || def.instance()
                || def.assumption().is_some()
                || def.param_default()
                || path.contains('%')
                || tests.contains(&id)
                || made.contains(&g, id)
                || !in_scope(namespace)
            {
                continue;
            }
            let level = if proved.contains(&id) {
                Level::Proved
            } else if tested.contains(&id) {
                Level::Tested
            } else {
                Level::Untouched
            };
            let span = def.span();
            let file = self.sources.get(span.file);
            let before = &file.text[..(span.start as usize).min(file.text.len())];
            definitions.push(DefCoverage {
                name: path,
                level,
                file: file.name.clone(),
                line: before.matches('\n').count() + 1,
            });
        }
        // Untouched first, then tested, then proved; by place within each.
        definitions.sort_by(|a, b| {
            (b.level, &a.file, a.line, &a.name).cmp(&(a.level, &b.file, b.line, &b.name))
        });
        let mut by_namespace: std::collections::BTreeMap<String, NamespaceCounts> =
            Default::default();
        let mut total = NamespaceCounts {
            namespace: "total".to_string(),
            ..Default::default()
        };
        for d in &definitions {
            let ns = d.name.rsplit_once('.').map_or("", |(ns, _)| ns).to_string();
            let counts = by_namespace
                .entry(ns.clone())
                .or_insert_with(|| NamespaceCounts {
                    namespace: ns,
                    ..Default::default()
                });
            for c in [&mut *counts, &mut total] {
                match d.level {
                    Level::Proved => c.proved += 1,
                    Level::Tested => c.tested += 1,
                    Level::Untouched => c.untouched += 1,
                }
            }
        }
        CoverageReport {
            version: 1,
            namespaces: by_namespace.into_values().collect(),
            total,
            definitions,
        }
    }
}
