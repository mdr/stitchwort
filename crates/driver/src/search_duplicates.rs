//! `stitchwort search --duplicates NAMESPACE` (SW-2185; Isabelle's
//! `solve_direct`): for each theorem of a namespace, the library's lemmas
//! (and the project's, outside the namespace) that already state it, so the
//! theorem is a restatement of an existing one.
//!
//! One search per theorem. Its statement is the pattern, its leading
//! implicit parameters holes and the rest as written
//! ([`stitchwort_elab::Elaborator::statement_pattern`]), compared only
//! against each lemma's whole statement ([`Pattern::whole_only`]): a lemma
//! with more premises, a conjunct or a subterm of one is not a restatement.
//! A hit counts when the lemma is at least as general as the theorem (the
//! `instance` relation: only the lemma's variables took structure from the
//! theorem), is finished, and its variables didn't swallow the whole
//! statement. The comparison is unification of the two types under the
//! search's step budget; no proof is checked and nothing is elaborated
//! beyond the statements the loaded files already have.

use serde::Serialize;
use stitchwort_elab::search::{
    Candidate, Item, Kind, Mode, Opts, Place, Relation, Rows, SearchTier,
};
use stitchwort_syntax::Diagnostic;

use crate::driver::Session;
use crate::search::{DocCache, Result1, Scope, hidden, in_namespaces, partial_helpers};

/// A theorem of the namespace and the lemmas that already state it.
#[derive(Serialize, Debug)]
pub struct Duplicate {
    pub theorem: String,
    pub file: String,
    pub line: usize,
    /// Best match first.
    pub lemmas: Vec<Result1>,
}

#[derive(Serialize, Debug)]
pub struct DuplicatesReport {
    pub version: u32,
    pub namespace: String,
    /// The theorems of the namespace that were searched.
    pub theorems: usize,
    /// The lemmas they were compared with.
    pub lemmas: usize,
    pub duplicates: Vec<Duplicate>,
    /// Comparisons that ran out of their step budget: possible misses.
    #[serde(rename = "outOfBudget")]
    pub out_of_budget: usize,
}

impl Session {
    /// For each theorem in `namespace` (or under it), the lemmas outside it
    /// that state the same. An error if the namespace declares no theorem.
    pub fn search_duplicates(
        &mut self,
        namespace: &str,
        scope: &Scope,
    ) -> Result<DuplicatesReport, Diagnostic> {
        stitchwort_core::budget::within(self, |session| {
            session.search_duplicates_inner(namespace, scope)
        })
    }

    fn search_duplicates_inner(
        &mut self,
        namespace: &str,
        scope: &Scope,
    ) -> Result<DuplicatesReport, Diagnostic> {
        self.elab.generate_deferred_equations()?;
        let g = &self.elab.ev();
        let helpers = partial_helpers(g);
        let within = [namespace.to_string()];
        let finished_theorem = |item: Item, path: &str| {
            item.kind(g) == Kind::Theorem
                && !item.generated_equation(g)
                && !hidden(path)
                && !helpers.contains(path)
        };
        let mine = self.elab.search_candidates(&|item, path| {
            matches!(item, Item::Def(_))
                && finished_theorem(item, path)
                && in_namespaces(path, &within)
        });
        if mine.is_empty() {
            return Err(Diagnostic::error(
                "E-SEARCH-QUERY",
                format!("no theorem in the namespace `{namespace}`"),
            ));
        }
        let lemmas = self.elab.search_candidates(&|item, path| {
            finished_theorem(item, path) && !in_namespaces(path, &within)
        });
        let opts = Opts {
            mode: Mode::Subset,
            anywhere: false,
            iff: None,
            filter: true,
            deadline: None,
        };
        let mut out_of_budget = 0;
        let mut found: Vec<(Item, Vec<stitchwort_elab::search::Hit>)> = Vec::new();
        for theorem in &mine {
            let Item::Def(id) = theorem.item else {
                continue;
            };
            let Some(pattern) = self.elab.statement_pattern(id) else {
                continue;
            };
            let g = &self.elab.ev();
            let run = self.elab.search_passes(
                std::slice::from_ref(&pattern),
                &lemmas,
                &opts,
                &|_: &Candidate| true,
                false,
                Rows::Written,
            );
            out_of_budget += run.stats.out_of_budget;
            // The relaxed pass, which compares everything, isn't run; a
            // pattern that names nothing is searched unfiltered, and its
            // matches are as good.
            debug_assert!(run.tier != SearchTier::Relaxed);
            // A pattern with explicit parameters is a function type and
            // matches a whole type; one without matches a conclusion.
            let whole = if pattern_is_function(&theorem.ty) {
                Place::Whole
            } else {
                Place::Conclusion
            };
            let mut hits: Vec<_> = (run.hits.into_iter())
                .filter(|h| {
                    h.relation == Relation::Instance
                        && h.place == whole
                        && !h.absorbs
                        && !h.open
                        && h.item.part().is_none()
                        && h.item != theorem.item
                })
                .collect();
            hits.sort_by_cached_key(|h| (h.key(g), h.item.path(g)));
            if !hits.is_empty() {
                found.push((theorem.item, hits));
            }
        }
        let mut docs = DocCache::default();
        let mut duplicates: Vec<Duplicate> = found
            .iter()
            .map(|(item, hits)| {
                let g = &self.elab.ev();
                let (file, line) = crate::render::location(&self.sources, item.span(g));
                Duplicate {
                    theorem: item.path(g),
                    file,
                    line,
                    lemmas: hits
                        .iter()
                        .map(|h| self.result(h, true, false, scope, &mut docs))
                        .collect(),
                }
            })
            .collect();
        duplicates.sort_by(|a, b| (&a.file, a.line).cmp(&(&b.file, b.line)));
        Ok(DuplicatesReport {
            version: 1,
            namespace: namespace.to_string(),
            theorems: mine.len(),
            lemmas: lemmas.len(),
            duplicates,
            out_of_budget,
        })
    }
}

/// Whether a theorem's type has an explicit parameter after its leading
/// implicit ones.
fn pattern_is_function(ty: &stitchwort_core::Term) -> bool {
    use stitchwort_core::{Icit, Term};
    let mut t = ty.strip_loc();
    while let Term::Pi(_, icit, _, cod, _) = t {
        if *icit != Icit::Implicit {
            return matches!(icit, Icit::Explicit);
        }
        t = cod.strip_loc();
    }
    false
}
