//! `stitchwort lint --fix` (docs/proposals/lint.md §3): applies the lints'
//! fixes, each checked by a trial with the promise its class makes
//! ([`stitchwort_driver::lint_fix`]), and writes each round's fixes as its
//! trial accepts them.
//!
//! `--fix` applies the fixes of the warning-level lints of the classes
//! that keep meaning by construction or by conversion (same term, same
//! statement, convertible); `--fix=NAME` applies one lint's, of any level
//! and class, proved-equal ones included. `--dry-run` prints the diff and
//! writes nothing; `--json` prints the result as JSON (version 1).
//!
//! Exit status: 0 done, or nothing to fix; 1 a problem no fix accounts for
//! (what earlier rounds kept stays written); 2 refused or not understood.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde_json::{Value, json};
use stitchwort_cli::project::DiskFiles;
use stitchwort_driver::lint_fix::{self, FixError, Fixed, Report, Selection};
use stitchwort_driver::live::{ErrorFound, LiveProject, Progress, Scope};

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
        [name] if name.is_empty() => return Ok(Selection::Unasked),
        _ => {}
    }
    if only.iter().any(|name| name.is_empty()) {
        return Err(
            "a bare `--fix` can't be combined with `--fix=NAME`: name every lint, \
             `--fix=NAME,NAME`"
                .to_string(),
        );
    }
    let mut names: Vec<&'static str> = Vec::new();
    for list in only {
        for lint in lint_fix::named_list(list)? {
            if !names.contains(&lint.name) {
                names.push(lint.name);
            }
        }
    }
    Ok(match names[..] {
        [name] => Selection::Named(name),
        // The selection lives as long as the run.
        _ => Selection::Listed(Box::leak(names.into_boxed_slice())),
    })
}

/// Whether every target is a file and there is no project to open: a lone
/// file works as it does for `lint` and `check`, which read it on its own
/// rather than refusing it for want of a `stitchwort.yaml`. A `--project`
/// still asks for the project, and its error if it has none.
fn lone_files(args: &Args) -> bool {
    if args.project.is_some() || args.targets.is_empty() {
        return false;
    }
    if !args.targets.iter().all(|target| is_file(target)) {
        return false;
    }
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    stitchwort_cli::project::find_project(&cwd).is_none()
}

/// The files `args` names as a project of their own: no `stitchwort.yaml`,
/// so a check of them is a check of those files and the library. A file
/// without a namespace line gets one (`LiveProject` is a project's, whose
/// files declare theirs), and the names of those files are returned so the
/// prefix is taken off again before anything is reported or written.
fn lone_project(
    args: &Args,
) -> Result<(super::Project, LiveProject, BTreeSet<String>), Vec<String>> {
    let mut paths = Vec::new();
    for target in args.targets {
        let path = PathBuf::from(target);
        let canonical = path
            .canonicalize()
            .map_err(|e| vec![format!("can't read {target}: {e}")])?;
        if !canonical.is_file() {
            return Err(vec![format!("{target} is not a file")]);
        }
        paths.push(canonical);
    }
    let Some(first) = paths.first() else {
        return Err(Vec::new());
    };
    let mut root = first.parent().unwrap_or(Path::new(".")).to_path_buf();
    while !paths.iter().all(|path| path.starts_with(&root)) {
        let Some(parent) = root.parent() else {
            break;
        };
        root = parent.to_path_buf();
    }
    let mut files = BTreeMap::new();
    let mut prefixes = BTreeSet::new();
    for path in &paths {
        let relative = path
            .strip_prefix(&root)
            .unwrap_or(path)
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
        let mut text = std::fs::read_to_string(path)
            .map_err(|e| vec![format!("can't read {}: {e}", path.display())])?;
        if !text.lines().any(|line| line.starts_with("namespace ")) {
            let name = format!("Alone{}", files.len());
            text = format!("namespace {name}\n{text}");
            prefixes.insert(relative.clone());
        }
        files.insert(relative, text);
    }
    let name = super::project_name(&root);
    super::use_index_cache(args.cache, &root);
    let mut session = super::new_live_session(&root);
    super::use_cache(&mut session, args.cache, &root);
    let mut live = LiveProject::new_loading_on_demand(session, &name, None, files);
    live.fill_ahead_with(super::live_fill_ahead(args.cache, &root));
    let project = super::Project {
        dir: root.clone(),
        name,
        files: DiskFiles { root },
    };
    Ok((project, live, prefixes))
}

/// Removes the namespace line [`lone_project`] added from what a report
/// names, so its lines and diff are the file's own.
fn undo_prefixes(report: &mut Report, prefixes: &BTreeSet<String>) {
    let strip = |text: &mut String| {
        if let Some(end) = text.find('\n') {
            text.drain(..=end);
        }
    };
    for path in prefixes {
        if let Some(text) = report.before.get_mut(path) {
            strip(text);
        }
        if let Some(text) = report.after.get_mut(path) {
            strip(text);
        }
    }
    for fixed in report
        .applied
        .iter_mut()
        .chain(report.refused.iter_mut())
        .chain(report.skipped.iter_mut())
    {
        if prefixes.contains(&fixed.path) {
            fixed.line = fixed.line.saturating_sub(1);
        }
    }
}

/// Why a target that is a file of the library's source folder can't be fixed
/// here, if one is: without `--std` it is read as a project's file, which it
/// isn't, and finds nothing (SW-5405).
fn library_file(targets: &[String]) -> Option<String> {
    let root = super::sweep_cmd::default_std_root()?.canonicalize().ok()?;
    targets.iter().find_map(|target| {
        let path = Path::new(target);
        if !is_file(target) || !path.is_file() {
            return None;
        }
        let relative = path
            .canonicalize()
            .ok()?
            .strip_prefix(&root)
            .ok()?
            .to_path_buf();
        Some(format!(
            "{target} is a file of the standard library: fix its lints with \
             `stitchwort lint --std --fix[=NAME] {}`",
            relative.display()
        ))
    })
}

pub(super) fn fix(args: &Args) -> ExitCode {
    let selection = match selection(args.only) {
        Ok(selection) => selection,
        Err(message) => return refused(args.json, message),
    };
    if let Some(message) = library_file(args.targets) {
        return refused(args.json, message);
    }
    let (what, example) = ("fix the lints of", "lint --fix");
    let opened = if args.targets.is_empty() {
        super::trial_cmd::load(args.project, args.cache, what, example)
            .map(|(project, live)| (project, live, BTreeSet::new()))
    } else if lone_files(args) {
        lone_project(args)
    } else {
        super::trial_cmd::open(args.project, args.cache, what, example)
            .map(|(project, live)| (project, live, BTreeSet::new()))
    };
    let (project, mut live, prefixes) = match opened {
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
    // A namespace that names nothing (nor a parent of anything) would make
    // the run find nothing to fix and say so as if all were well.
    let known: BTreeSet<String> = of.values().cloned().collect();
    for name in &namespaces {
        let names_something = known
            .iter()
            .any(|ns| ns == name || ns.strip_prefix(name).is_some_and(|r| r.starts_with('.')));
        if !names_something {
            let d = stitchwort_driver::project::unknown_namespace(&project.name, name, &known, &of);
            let mut message = d.message.clone();
            for note in &d.notes {
                message.push_str(&format!(" ({note})"));
            }
            return refused(args.json, message);
        }
    }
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
    // Each round's accepted fixes are written as soon as the trial keeps
    // them, so a run that is interrupted, or stopped by a problem no fix
    // accounts for, leaves what it had kept (SW-5200). A dry run writes
    // nothing.
    let find = |live: &LiveProject| lint_fix::lint_candidates(live, &wanted);
    let wrote = std::cell::Cell::new(0usize);
    let result = {
        let excluded: BTreeSet<String> = live
            .paths()
            .filter(|p| live.lint_excluded(p))
            .map(str::to_string)
            .collect();
        let mut save = |path: &str, text: &str| -> Result<(), String> {
            if args.dry_run {
                return Ok(());
            }
            // Excluded files are never candidates; this is the last guard.
            if excluded.contains(path) {
                return Ok(());
            }
            let mut text = text;
            if prefixes.contains(path)
                && let Some(end) = text.find('\n')
            {
                text = &text[end + 1..];
            }
            let full = project.dir.join(path);
            std::fs::write(&full, text)
                .map_err(|e| format!("can't write {}: {e}", full.display()))?;
            wrote.set(wrote.get() + 1);
            eprintln!("  wrote {path}");
            Ok(())
        };
        lint_fix::fix_saving(&mut live, selection, &find, &mut save)
    };
    let mut report = match result {
        Ok(report) => report,
        Err(FixError::Refused(messages)) => return refused(args.json, messages.join("; ")),
        Err(FixError::Cancelled) => return refused(args.json, "the check was cancelled".into()),
    };
    undo_prefixes(&mut report, &prefixes);
    // A namespace with an error has no lints, so a fix in it is never
    // found: say so, as `lint` does, rather than report "0 fixes".
    let errors = live.errors();
    let clean = report.clean() && errors.is_empty();
    let write = wrote.get() > 0;
    // What a bare `--fix` leaves: hints, which `--fix=NAME` applies.
    let hints = match selection {
        Selection::Unasked => lint_fix::hints_left(&live, &wanted),
        Selection::Named(_) | Selection::Listed(_) => BTreeMap::new(),
    };
    let rendered = live.errors_rendered(super::color_on_stderr());
    print_report(
        args.json,
        args.dry_run,
        &report,
        write,
        &Leftovers {
            errors: &errors,
            rendered: &rendered,
            hints: &hints,
        },
        &prefixes,
    );
    ExitCode::from(if clean { CLEAN } else { PROBLEMS })
}

fn fixed_json(f: &Fixed) -> Value {
    let mut v = json!({
        "lint": f.lint,
        "class": f.class.name(),
        "file": f.path,
        "line": f.line,
        "column": f.column,
        "declaration": f.declaration,
    });
    if !f.reason.is_empty() {
        v["reason"] = f.reason.clone().into();
    }
    v
}

fn where_(f: &Fixed) -> String {
    match &f.declaration {
        Some(d) => format!("{}:{}:{} (`{d}`)", f.path, f.line, f.column),
        None => format!("{}:{}:{}", f.path, f.line, f.column),
    }
}

/// An error of the project as one line, `file:line: [CODE] message`.
fn error_line(e: &ErrorFound, prefixes: &BTreeSet<String>) -> String {
    let line = e.range[0] + 1 - u32::from(prefixes.contains(&e.path) && e.range[0] > 0);
    format!("{}:{line}: [{}] {}", e.path, e.code, e.message)
}

/// What a run leaves that no fix accounts for.
pub(super) struct Leftovers<'a> {
    /// The project's errors: no lints are found in what doesn't check.
    pub errors: &'a [ErrorFound],
    /// Each error as `check` prints it, in the same order; empty to print
    /// the one-line form.
    pub rendered: &'a [String],
    /// Hint-level lints with fixes that a bare `--fix` doesn't apply, and
    /// how many places each was found in.
    pub hints: &'a BTreeMap<&'static str, usize>,
}

pub(super) fn print_report(
    json: bool,
    dry_run: bool,
    report: &Report,
    written: bool,
    left: &Leftovers,
    prefixes: &BTreeSet<String>,
) {
    let errors = left.errors;
    let status = if !report.clean() || !errors.is_empty() {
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
            "errors": errors.iter().map(|e| error_line(e, prefixes)).collect::<Vec<_>>(),
            "hints_not_fixed": left.hints,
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
    for path in &report.header_unformatted {
        println!("not formatted: {path}: its imports weren't formatted before the fix");
    }
    for (path, line, name) in &report.unit_unformatted {
        println!("not formatted: {path}:{line}: `{name}` wasn't formatted before the fix");
    }
    for l in &report.leftover {
        eprintln!("unaccounted for: {l}");
    }
    for (i, e) in errors.iter().enumerate() {
        // A lone file is checked with a namespace line added above it, so
        // the rendering's line numbers would be one too many.
        match left.rendered.get(i) {
            Some(text) if !prefixes.contains(&e.path) => eprint!("{text}"),
            _ => eprintln!("error: {}", error_line(e, prefixes)),
        }
    }
    if !errors.is_empty() {
        eprintln!(
            "fixes in a declaration that doesn't check weren't found ({} error{}); fix the errors, \
             then run `lint --fix` again",
            errors.len(),
            if errors.len() == 1 { "" } else { "s" },
        );
    }
    if !left.hints.is_empty() {
        let total: usize = left.hints.values().sum();
        let names: Vec<String> = left
            .hints
            .iter()
            .map(|(name, n)| format!("--fix={name} ({n})"))
            .collect();
        println!(
            "{total} hint{} with fixes not fixed (a bare --fix leaves hints alone; \
             name a lint to fix its hints): {}",
            if total == 1 { "" } else { "s" },
            names.join(", "),
        );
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
