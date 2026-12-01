//! `stitchwort lint --fix` (docs/proposals/lint.md §3): applies the lints'
//! fixes, each checked by a trial with the promise its class makes
//! ([`stitchwort_driver::lint_fix`]), and writes only what every trial
//! accepted.
//!
//! `--fix` applies the fixes of the warning-level lints of the classes
//! that keep meaning by construction or by conversion (same term, same
//! statement, convertible); `--fix=NAME` applies one lint's, of any level
//! and class, proved-equal ones included. `--dry-run` prints the diff and
//! writes nothing; `--json` prints the result as JSON (version 1).
//!
//! Exit status: 0 done, or nothing to fix; 1 a problem no fix accounts for
//! (nothing written); 2 refused or not understood.

use std::path::Path;
use std::process::ExitCode;

use serde_json::{Value, json};
use stitchwort_driver::lint_fix::{self, FixError, Fixed, Report, Selection};
use stitchwort_driver::live::{Progress, Scope};

use super::CacheArgs;

const CLEAN: u8 = 0;
const PROBLEMS: u8 = 1;
const REFUSED: u8 = 2;

pub(super) struct Args<'a> {
    pub targets: &'a [String],
    /// Each `--fix` given: `--fix=NAME`'s lint, or empty for a bare `--fix`.
    pub only: &'a [String],
    pub dry_run: bool,
    pub json: bool,
    pub project: Option<&'a Path>,
    pub cache: &'a CacheArgs,
}

fn print_json(value: Value) {
    println!("{}", serde_json::to_string_pretty(&value).expect("JSON"));
}

pub(super) fn refused(json: bool, message: String) -> ExitCode {
    if json {
        print_json(json!({ "version": 1, "status": "refused", "message": message }));
    } else {
        eprintln!("error: {message}");
    }
    ExitCode::from(REFUSED)
}

/// Whether `target` names a file rather than a namespace, as `check`
/// tells them apart.
fn is_file(target: &str) -> bool {
    target.ends_with(".sw") || target.contains('/')
}

/// The fixes `--fix` asks for, or what is wrong with the options.
pub(super) fn selection(only: &[String]) -> Result<Selection, String> {
    match only {
        [] => unreachable!("`--fix` was given"),
        [name] if name.is_empty() => Ok(Selection::Unasked),
        [name] => lint_fix::named(name).map(|lint| Selection::Named(lint.name)),
        _ => Err(
            "`--fix` takes one lint at a time: `--fix=NAME`, not a list or repeated; \
                  run it again for another lint"
                .to_string(),
        ),
    }
}

pub(super) fn fix(args: &Args) -> ExitCode {
    let selection = match selection(args.only) {
        Ok(selection) => selection,
        Err(message) => return refused(args.json, message),
    };
    let (what, example) = ("fix the lints of", "lint --fix");
    let opened = if args.targets.is_empty() {
        super::trial_cmd::load(args.project, args.cache, what, example)
    } else {
        super::trial_cmd::open(args.project, args.cache, what, example)
    };
    let (project, mut live) = match opened {
        Ok(opened) => opened,
        Err(messages) => return refused(args.json, messages.join("; ")),
    };
    live.read_files();
    let mut files: Vec<String> = Vec::new();
    let mut namespaces: Vec<&str> = Vec::new();
    for target in args.targets {
        if is_file(target) {
            match super::sweep_cmd::relative(Path::new(target), &project.dir) {
                Some(path) if live.text(&path).is_some() => files.push(path),
                _ => {
                    return refused(
                        args.json,
                        format!("{target} is not one of the project's files"),
                    );
                }
            }
        } else {
            namespaces.push(target);
        }
    }
    // The namespace of each file, read before the run borrows the project.
    let of: std::collections::BTreeMap<String, String> = live
        .paths()
        .filter_map(|p| Some((p.to_string(), live.namespace_of(p)?.to_string())))
        .collect();
    let in_namespaces = |path: &str| {
        of.get(path).is_some_and(|ns| {
            namespaces
                .iter()
                .any(|n| ns == n || ns.strip_prefix(n).is_some_and(|rest| rest.starts_with('.')))
        })
    };
    let wanted = |path: &str| {
        (files.is_empty() && namespaces.is_empty())
            || files.iter().any(|f| f == path)
            || in_namespaces(path)
    };
    // Only the targets, what uses them (which a fix's trial compares) and
    // what those use are checked: a namespace that can't reach a fix can't
    // stop it, nor cost the time to check it (SW-5417).
    if !args.targets.is_empty() {
        let scope = Scope {
            namespaces: Default::default(),
            files: of.keys().filter(|p| wanted(p)).cloned().collect(),
        };
        live.set_scope(Some(scope));
        while let Ok(Progress::Checked { .. }) = live.step() {}
    }
    let report = match lint_fix::fix(&mut live, selection, &wanted) {
        Ok(report) => report,
        Err(FixError::Refused(messages)) => return refused(args.json, messages.join("; ")),
        Err(FixError::Cancelled) => return refused(args.json, "the check was cancelled".into()),
    };
    let clean = report.clean();
    let write = clean && !args.dry_run;
    if write {
        for (path, text) in &report.after {
            // Excluded files are never candidates; this is the last guard.
            if live.lint_excluded(path) {
                continue;
            }
            let full = project.dir.join(path);
            if let Err(e) = std::fs::write(&full, text) {
                return refused(args.json, format!("can't write {}: {e}", full.display()));
            }
        }
    }
    print_report(args.json, args.dry_run, &report, write);
    ExitCode::from(if clean { CLEAN } else { PROBLEMS })
}

fn fixed_json(f: &Fixed) -> Value {
    let mut v = json!({
        "lint": f.lint,
        "class": f.class.name(),
        "file": f.path,
        "line": f.line,
        "declaration": f.declaration,
    });
    if !f.reason.is_empty() {
        v["reason"] = f.reason.clone().into();
    }
    v
}

fn where_(f: &Fixed) -> String {
    match &f.declaration {
        Some(d) => format!("{}:{} (`{d}`)", f.path, f.line),
        None => format!("{}:{}", f.path, f.line),
    }
}

pub(super) fn print_report(json: bool, dry_run: bool, report: &Report, written: bool) {
    let status = if !report.clean() {
        "problems"
    } else if written {
        "written"
    } else if dry_run {
        "dry-run"
    } else {
        "clean"
    };
    if json {
        let diffs: Vec<Value> = report
            .after
            .iter()
            .map(|(path, after)| {
                json!({
                    "file": path,
                    "diff": lint_fix::diff(path, &report.before[path], after),
                })
            })
            .collect();
        print_json(json!({
            "version": 1,
            "status": status,
            "applied": report.applied.iter().map(fixed_json).collect::<Vec<_>>(),
            "refused": report.refused.iter().map(fixed_json).collect::<Vec<_>>(),
            "skipped": report.skipped.iter().map(fixed_json).collect::<Vec<_>>(),
            "unaccounted": report.leftover,
            "rounds": report.rounds,
            "files": diffs,
        }));
        return;
    }
    if dry_run {
        for (path, after) in &report.after {
            print!("{}", lint_fix::diff(path, &report.before[path], after));
        }
    }
    for f in &report.applied {
        println!("fixed {} ({}): {}", f.lint, f.class.name(), where_(f));
    }
    for f in &report.refused {
        println!("refused {}: {}: {}", f.lint, where_(f), f.reason);
    }
    for f in &report.skipped {
        println!("skipped {}: {}: {}", f.lint, where_(f), f.reason);
    }
    for l in &report.leftover {
        eprintln!("unaccounted for: {l}");
    }
    let plural = |n: usize, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "es" });
    let files = report.after.len();
    let verb = if files == 0 {
        "nothing to write"
    } else if written {
        "written"
    } else if report.clean() {
        "not written (--dry-run)"
    } else {
        "nothing written"
    };
    println!(
        "{}, {} refused, {} skipped, in {} file{}: {verb}",
        plural(report.applied.len(), "fix"),
        report.refused.len(),
        report.skipped.len(),
        files,
        if files == 1 { "" } else { "s" },
    );
}
