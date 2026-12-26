//! `check --only THEOREM file.sw`: which theorems of files on their own are
//! left unchecked, as [`crate::project::Target::Theorems`] is for a project's
//! namespaces.

use stitchwort_elab::project::{
    NotATheorem, PlanNamespace, TheoremPlan, not_a_theorem, plan_known_theorems,
};
use stitchwort_syntax::ast::Module;
use stitchwort_syntax::{Diagnostic, SourceMap, parse_module_recovering};

use crate::project::{may_be_hidden, nothing_checked};

/// What `check --only` does with one file.
#[derive(Default)]
pub struct FilePlan {
    /// What it leaves out: its `skip` is for
    /// [`stitchwort_elab::Options::skip_theorems`].
    pub plan: TheoremPlan,
    /// The names asked for that are this file's, whether they parse or not.
    pub asked: Vec<String>,
}

/// What to check of each of `files` (path and text) for only the theorems
/// named in `only`, in the same order. A name may be a theorem of any of the
/// files.
///
/// `Err` says which names are no file's theorem. A named declaration that
/// doesn't parse is one, whose syntax errors the check reports; they are here
/// if no name asked for parses, or beside those that are no theorem. The files
/// are added to `sources`, for showing them.
pub fn plan_files(
    sources: &mut SourceMap,
    files: &[(String, String)],
    only: &[String],
    stack: usize,
) -> Result<Vec<FilePlan>, Vec<Diagnostic>> {
    let parsed: Vec<(Module, Vec<Diagnostic>)> = files
        .iter()
        .map(|(path, text)| {
            let id = sources.add(path.as_str(), text.as_str());
            parse_module_recovering(id, text, stack)
        })
        .collect();
    let plans: Vec<PlanNamespace> = parsed
        .iter()
        .map(|(module, _)| PlanNamespace {
            name: (module.namespace.as_ref()).map_or("", |n| n.path.text.as_str()),
            modules: vec![module],
            pruned: true,
        })
        .collect();
    let place = match files {
        [(path, _)] => format!("`{path}`"),
        _ => "the files being checked".to_string(),
    };
    let mut unknown = Vec::new();
    // Whether there is anything to check: a name that parses.
    let mut any = false;
    let mut unparsed = vec![false; files.len()];
    let mut asked = vec![Vec::new(); files.len()];
    for full in only {
        // Each file is on its own, so what another declares under the same
        // name says nothing about this one's theorem.
        let mut found = false;
        for (plan, asked) in plans.iter().zip(&mut asked) {
            if not_a_theorem(std::slice::from_ref(plan), full, &place).is_none() {
                asked.push(full.clone());
                found = true;
            }
        }
        if found {
            any = true;
            continue;
        }
        let failed = (parsed.iter().zip(&plans)).position(|((module, _), plan)| {
            (plan.written(full)).is_some_and(|w| module.failed.iter().any(|f| f.name.text == w))
        });
        if let Some(file) = failed {
            unparsed[file] = true;
            asked[file].push(full.clone());
        } else if let Some(NotATheorem { mut error, .. }) = not_a_theorem(&plans, full, &place) {
            let prefix = format!("{full}.");
            if let Some(example) = (plans.iter())
                .flat_map(PlanNamespace::theorems)
                .find(|name| name.starts_with(&prefix))
            {
                error =
                    error.with_note(format!("`--only` takes theorem names, such as `{example}`"));
            }
            if let Some(syntax) = parsed.iter().find_map(|(_, found)| found.first()) {
                error = may_be_hidden(error, syntax);
            }
            unknown.push(error);
        }
    }
    if unknown.is_empty() && any {
        return Ok(plans
            .iter()
            .zip(asked)
            .map(|(p, asked)| FilePlan {
                plan: plan_known_theorems(std::slice::from_ref(p), only),
                asked,
            })
            .collect());
    }
    let mut errors = nothing_checked(unknown, only.len());
    for ((_, found), unparsed) in parsed.iter().zip(&unparsed) {
        if *unparsed {
            errors.extend(found.iter().cloned());
        }
    }
    Err(errors)
}
