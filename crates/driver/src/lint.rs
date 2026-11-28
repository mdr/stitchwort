//! A project's lint settings (`lint:` in `stitchwort.yaml`,
//! docs/proposals/lint.md §4), applied to the diagnostics when they are
//! reported. The checker gives each lint its default level and the check
//! cache keeps it so; the levels and the excluded files are applied here,
//! so changing them re-reports without re-checking.

use std::collections::BTreeMap;

use stitchwort_elab::lint::{self, Level};
use stitchwort_syntax::{Diagnostic, SourceMap};

/// `lint:` in `stitchwort.yaml`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LintConfig {
    /// The level of each lint named, by its code (`L-MATCH-SOME`).
    pub levels: BTreeMap<&'static str, Level>,
    /// Files no lint reports on, relative to the project folder.
    pub exclude: Vec<String>,
}

impl LintConfig {
    /// Reads `levels` (lint name to level) and `exclude`, or says what's
    /// wrong: an unknown lint (with the nearest name) or level.
    pub fn new(
        levels: BTreeMap<String, String>,
        exclude: Vec<String>,
    ) -> Result<LintConfig, (String, Option<String>)> {
        let mut out = LintConfig {
            levels: BTreeMap::new(),
            exclude,
        };
        for (name, level) in levels {
            let Some(found) = lint::by_name(&name) else {
                let note = match lint::nearest(&name) {
                    Some(near) => format!("did you mean `{near}`? The lints are {}", lint::names()),
                    None => format!("the lints are {}", lint::names()),
                };
                return Err((
                    format!("`lint: levels:` names `{name}`, which isn't a lint"),
                    Some(note),
                ));
            };
            let Some(level) = Level::parse(&level) else {
                return Err((
                    format!("`lint: levels: {name}:` is `{level}`, which isn't a level"),
                    Some("the levels are `error`, `warning`, `hint` and `off`".to_string()),
                ));
            };
            out.levels.insert(found.code, level);
        }
        Ok(out)
    }

    /// Whether the file named `name` (as the source map names it) is one
    /// `exclude` lists.
    pub fn excluded(&self, name: &str) -> bool {
        self.exclude.iter().any(|path| {
            let path = path.trim_start_matches("./");
            name == path || name.ends_with(&format!("/{path}"))
        })
    }

    /// Applies the levels to the lints among `diagnostics`: each gets its
    /// level's severity, and those `off` or in an excluded file are left
    /// out. Other diagnostics are left as they are.
    pub fn apply(&self, sources: &SourceMap, diagnostics: &mut Vec<Diagnostic>) {
        if self.levels.is_empty() && self.exclude.is_empty() {
            return;
        }
        diagnostics.retain_mut(|d| {
            let Some(found) = lint::by_code(d.code) else {
                return true;
            };
            if !self.exclude.is_empty()
                && let Some(first) = d.labels.first()
                && self.excluded(&sources.get(first.span.file).name)
            {
                return false;
            }
            let level = self.levels.get(found.code).copied().unwrap_or(found.level);
            match level.severity() {
                Some(severity) => {
                    d.severity = severity;
                    true
                }
                None => false,
            }
        });
    }
}

/// Whether `d` is a lint.
pub fn is_lint(d: &Diagnostic) -> bool {
    lint::by_code(d.code).is_some()
}
