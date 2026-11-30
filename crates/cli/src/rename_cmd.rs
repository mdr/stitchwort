//! `stitchwort rename TARGET NEW-NAME` (SW-2630, docs/proposals/refactoring.md):
//! renames a local, hypothesis, function, theorem, type, constructor,
//! field, operation or namespace of the project, and moves the files named
//! after a renamed namespace.
//!
//! The part of the project the rename can change is checked
//! ([`LiveProject::rename_plan_scoped`]), the rename's edits made by
//! [`stitchwort_driver::rename`] and tried on it ([`LiveProject::trial`]). Clean, the files are written. With problems
//! nothing is written, unless `--anyway`: then the edits go in and the
//! problems are listed as what is left to fix by hand (D3467).
//!
//! `--anyway` also overrides the refusals where the edits can still be made
//! textually (SW-5345): a name a local can't have, a site that can't be
//! found, a project that can't be checked or has a file that doesn't parse.
//! Those are written without the trial, or with it for what can be tried,
//! and listed. It cannot override a target that isn't found, a new name that
//! isn't one identifier, a kind of name not supported, or edits to the
//! standard library: there is nothing coherent to write.
//!
//! Exit status: 0 renamed cleanly (or, with `--dry-run`, would be);
//! 1 problems found and nothing written; 2 refused or not understood, nothing
//! written (`--anyway` overrides only the refusals that say so); 3 written
//! with problems or refusals left to fix, `--anyway`.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde_json::{Value, json};
use stitchwort_cli::project::project_sources;
use stitchwort_driver::live::{Edit, LiveProject, Place, TrialOutcome};
use stitchwort_driver::rename::{Caveat, RenamePlan, Target};
use stitchwort_syntax::{Severity, SourceMap};

use super::{CacheArgs, live_fill_ahead, locate_project, new_live_session, use_cache};

pub(super) struct Args<'a> {
    pub target: &'a str,
    pub new_name: &'a str,
    pub anyway: bool,
    pub dry_run: bool,
    pub json: bool,
    pub project: Option<&'a Path>,
    pub cache: &'a CacheArgs,
}

const CLEAN: u8 = 0;
const PROBLEMS: u8 = 1;
const REFUSED: u8 = 2;
const APPLIED_WITH_PROBLEMS: u8 = 3;

#[inline(never)]
pub(super) fn rename(args: &Args) -> ExitCode {
    ExitCode::from(run(args))
}

/// A refusal: said on standard error, or as JSON on standard output.
/// `overridable` says which of the messages `--anyway` would override.
fn refused(args: &Args, messages: Vec<String>) -> u8 {
    refused_with(args, messages.into_iter().map(|m| (m, false)).collect())
}

fn refused_with(args: &Args, messages: Vec<(String, bool)>) -> u8 {
    if args.json {
        let refusals: Vec<Value> = messages
            .iter()
            .map(|(m, o)| json!({ "message": m, "overridable": o }))
            .collect();
        print_json(json!({
            "version": 1,
            "status": "refused",
            "applied": false,
            "refusals": refusals,
        }));
    } else {
        for (m, _) in &messages {
            eprintln!("error: {m}");
        }
        if messages.iter().all(|(_, o)| *o) {
            eprintln!(
                "nothing was written; to rename anyway and fix these by hand, add `--anyway`"
            );
        } else if args.anyway {
            eprintln!("`--anyway` can't override this: there is nothing coherent to write");
        }
    }
    REFUSED
}

fn print_json(value: Value) {
    println!("{}", serde_json::to_string_pretty(&value).expect("JSON"));
}

fn run(args: &Args) -> u8 {
    let Some(project) = locate_project(args.project, "rename in", "rename Foo.bar baz") else {
        return REFUSED;
    };
    // The library's name index and the core from the cache, as `check`
    // reads them, rather than made again: a third of a second.
    super::use_index_cache(args.cache, &project.dir);
    let mut session = new_live_session(&project.dir);
    use_cache(&mut session, args.cache, &project.dir);
    let mut sources = SourceMap::new();
    let files: std::collections::BTreeMap<String, String> =
        match project_sources(&project.files, &project.name, &mut sources) {
            Ok(files) => files.into_iter().collect(),
            Err(errors) => {
                let messages = errors.iter().map(|d| d.message.clone()).collect();
                return refused(args, messages);
            }
        };
    // Each file's sketch from `check`'s scan: the files outside the scope
    // are then not parsed.
    let scan = session.scan_cached(
        &project.name,
        (files.iter())
            .map(|(p, t)| (p.clone(), t.clone()))
            .collect(),
    );
    let config = std::fs::read_to_string(project.dir.join("stitchwort.yaml")).ok();
    // Dropping the checked project would take a second, for nothing: the
    // process ends after this.
    let mut live = std::mem::ManuallyDrop::new(LiveProject::new_loading_on_demand(
        session,
        &project.name,
        config,
        files,
    ));
    if let Some(scan) = &scan {
        live.use_scan(scan);
    }
    live.fill_ahead_with(live_fill_ahead(args.cache, &project.dir));
    let target = parse_target(args.target, &project.dir);
    let planned = live.rename_plan_scoped(&target, args.new_name);
    let plan = match planned {
        Err(_) => return refused(args, vec!["the check was cancelled".to_string()]),
        Ok(Ok(plan)) => plan,
        Ok(Err(e)) => {
            let mut message = e.describe();
            if matches!(
                e,
                stitchwort_driver::rename::RenameError::NoSuchName(_)
                    | stitchwort_driver::rename::RenameError::NothingAt { .. }
            ) && live
                .answers()
                .values()
                .flat_map(|f| &f.diagnostics)
                .any(|d| d.severity == Severity::Error)
            {
                message.push_str(
                    " (the project has errors, which can hide names: run `stitchwort check`)",
                );
            }
            return refused(args, vec![message]);
        }
    };
    let doing = format!("renaming `{}` to `{}`", plan.old, plan.new);
    // What `--anyway` overrides, and lists as left to fix.
    let mut overridden: Vec<String> = plan.caveats.iter().map(Caveat::describe).collect();
    if !overridden.is_empty() && !args.anyway {
        let messages = overridden.into_iter().map(|m| (m, true)).collect();
        return refused_with(args, messages);
    }
    let mut untried: Option<std::collections::BTreeMap<String, String>> = None;
    let problems = match live.trial(&plan.edits, &plan.promise) {
        Ok(TrialOutcome::Checked(trial)) => trial.problems.clone(),
        Ok(TrialOutcome::Refused(refusals)) => {
            let can = refusals
                .iter()
                .all(stitchwort_driver::live::Refusal::overridable);
            if !(can && args.anyway) {
                let messages = refusals
                    .iter()
                    .map(|r| (r.describe(&doing), r.overridable()))
                    .collect();
                return refused_with(args, messages);
            }
            match live.edited_files(&plan.edits) {
                Ok(texts) => untried = Some(texts),
                Err(r) => return refused(args, vec![r.describe(&doing)]),
            }
            overridden.extend(refusals.iter().map(|r| r.describe(&doing)));
            overridden.push(format!(
                "{doing} was not checked: what it would break is unknown"
            ));
            Default::default()
        }
        Err(_) => return refused(args, vec!["the check was cancelled".to_string()]),
    };
    let mut messages = problems.describe(&doing);
    let clean = problems.is_empty() && overridden.is_empty();
    let write = !args.dry_run && (clean || args.anyway);
    let mut written = Vec::new();
    let mut moved: Vec<(String, String)> = Vec::new();
    if write {
        let mut paths: Vec<&str> = plan
            .edits
            .iter()
            .filter_map(|e| match &e.place {
                Place::Program(p) => Some(p.as_str()),
                Place::Library(_) => None,
            })
            .collect();
        paths.dedup();
        for path in paths {
            let text = match &untried {
                Some(texts) => texts[path].clone(),
                None => live.text(path).expect("an edited file").to_string(),
            };
            let full = path
                .split('/')
                .fold(project.dir.clone(), |dir, part| dir.join(part));
            if let Err(e) = std::fs::write(&full, text) {
                eprintln!("error: can't write {}: {e}", full.display());
                return REFUSED;
            }
            written.push(path.to_string());
        }
        // A renamed namespace's files that are named after it move with it.
        // A plain move: version control sees a file deleted and one added,
        // until the two are staged together.
        let full = |path: &str| {
            path.split('/')
                .fold(project.dir.clone(), |dir, part| dir.join(part))
        };
        for (from, to) in &plan.moves {
            let (from_full, to_full) = (full(from), full(to));
            if to_full.exists() {
                eprintln!(
                    "error: can't move {from} to {to}: {to} exists; the file is renamed in place"
                );
                continue;
            }
            if let Some(parent) = to_full.parent()
                && let Err(e) = std::fs::create_dir_all(parent)
            {
                eprintln!("error: can't make {}: {e}", parent.display());
                return REFUSED;
            }
            if let Err(e) = std::fs::rename(&from_full, &to_full) {
                eprintln!("error: can't move {from} to {to}: {e}");
                return REFUSED;
            }
            // The folder it leaves, if that is now empty.
            if let Some(parent) = from_full.parent() {
                let _ = std::fs::remove_dir(parent);
            }
            moved.push((from.clone(), to.clone()));
        }
    }
    messages.extend(overridden.iter().cloned());

    let status = if args.dry_run {
        "dry-run"
    } else if clean {
        "applied"
    } else if args.anyway {
        "applied-with-problems"
    } else {
        "not-applied"
    };
    let code = if clean {
        CLEAN
    } else if write {
        APPLIED_WITH_PROBLEMS
    } else {
        PROBLEMS
    };
    if args.json {
        print_json(result_json(
            &plan,
            status,
            write,
            &problems,
            &messages,
            &overridden,
        ));
    } else {
        print_text(&plan, status, &problems, &messages, &written, &moved, args);
    }
    code
}

fn parse_target(text: &str, dir: &Path) -> Target {
    let mut parts = text.rsplitn(3, ':');
    if let (Some(column), Some(line), Some(path)) = (parts.next(), parts.next(), parts.next())
        && let (Ok(line), Ok(column)) = (line.parse::<u32>(), column.parse::<u32>())
        && line >= 1
        && column >= 1
    {
        return Target::At {
            path: project_path(path, dir),
            line: line - 1,
            column: column - 1,
        };
    }
    Target::Name(text.to_string())
}

/// A file as the project names it (relative to its folder, with `/`): the
/// path may be given from the current folder or from the project's.
pub(super) fn project_path(path: &str, dir: &Path) -> String {
    let given = PathBuf::from(path);
    let from_cwd = given.canonicalize().ok();
    let root = dir.canonicalize().ok();
    if let (Some(full), Some(root)) = (from_cwd, root)
        && let Ok(relative) = full.strip_prefix(&root)
    {
        return relative
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
    }
    path.to_string()
}

fn edit_path(edit: &Edit) -> &str {
    match &edit.place {
        Place::Program(p) | Place::Library(p) => p,
    }
}

fn result_json(
    plan: &RenamePlan,
    status: &str,
    written: bool,
    problems: &stitchwort_driver::live::Problems,
    messages: &[String],
    overridden: &[String],
) -> Value {
    let edits: Vec<Value> = plan
        .edits
        .iter()
        .map(|e| {
            json!({
                "file": edit_path(e),
                "line": e.range[0] + 1,
                "column": e.range[1] + 1,
                "endLine": e.range[2] + 1,
                "endColumn": e.range[3] + 1,
                "newText": e.new_text,
            })
        })
        .collect();
    let mut list = Vec::new();
    for (d, message) in problems.diagnostics.iter().zip(messages) {
        list.push(json!({
            "kind": match d.severity { Severity::Error => "error", _ => "warning" },
            "file": d.path,
            "line": d.range[0] + 1,
            "column": d.range[1] + 1,
            "declaration": d.declaration,
            "code": d.code,
            "message": message,
        }));
    }
    for (c, message) in problems
        .changed
        .iter()
        .zip(&messages[problems.diagnostics.len()..])
    {
        list.push(json!({
            "kind": "changed-meaning",
            "file": c.path,
            "line": c.range.map(|r| r[0] + 1),
            "column": c.range.map(|r| r[1] + 1),
            "declaration": c.name,
            "uses": c.uses,
            "message": message,
        }));
    }
    json!({
        "version": 1,
        "status": status,
        "applied": written,
        "name": plan.name,
        "kind": plan.kind,
        "old": plan.old,
        "new": plan.new,
        "edits": edits,
        "problems": list,
        "overridden": overridden,
        "notes": plan.notes,
        "moves": plan.moves.iter().map(|(from, to)| json!({ "from": from, "to": to })).collect::<Vec<_>>(),
        "refusals": [],
    })
}

fn print_text(
    plan: &RenamePlan,
    status: &str,
    problems: &stitchwort_driver::live::Problems,
    messages: &[String],
    written: &[String],
    moved: &[(String, String)],
    args: &Args,
) {
    let places = plan.edits.len();
    let plural = |n: usize, one: &str, many: &str| {
        if n == 1 {
            one.to_string()
        } else {
            many.to_string()
        }
    };
    let mut files: Vec<&str> = plan.edits.iter().map(edit_path).collect();
    files.dedup();
    let summary = format!(
        "`{}` to `{}`: {places} {} in {} {}",
        plan.old,
        plan.new,
        plural(places, "place", "places"),
        files.len(),
        plural(files.len(), "file", "files"),
    );
    match status {
        "applied" => println!("renamed {summary}"),
        "applied-with-problems" => println!("renamed {summary}, with problems left to fix"),
        "dry-run" => println!("would rename {summary}"),
        _ => println!("did not rename {summary}"),
    }
    if status == "dry-run" || args.dry_run {
        for e in &plan.edits {
            println!("  {}:{}:{}", edit_path(e), e.range[0] + 1, e.range[1] + 1);
        }
        for (from, to) in &plan.moves {
            println!("  would move {from} to {to}");
        }
    } else if !written.is_empty() {
        for file in written {
            println!("  wrote {file}");
        }
        for (from, to) in moved {
            println!("  moved {from} to {to}");
        }
    }
    let _ = problems;
    for note in &plan.notes {
        println!("note: {note}");
    }
    if !messages.is_empty() {
        println!();
        println!(
            "{} {}:",
            messages.len(),
            plural(messages.len(), "problem", "problems")
        );
        for m in messages {
            println!("  {m}");
        }
        if status == "not-applied" || (status == "dry-run") {
            println!();
            println!("nothing was written; to rename anyway and fix these by hand, add `--anyway`");
        }
    }
}
