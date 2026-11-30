//! `stitchwort lint --std` (SW-5342): the lints of the standard library's
//! own files, which programs never see (the library's are pinned), listed
//! as `lint` lists a project's; and with `--fix` applied.
//!
//! The library is read once per process, so the fix tries each round's
//! edits on a copy of it that a child process (`lint --std --json
//! --std-dir COPY`) reads, and compares its declaration hashes with the
//! round before's, as `sweep theorem-binders --std` does. That is a weaker
//! trial than a project's, which can ask the kernel whether an old and a
//! new body are convertible: a fix that moves a hash the class's promise
//! doesn't allow without that question is refused, and a proved-equal fix,
//! which may move any hash, is judged only when the run loads the whole
//! library, so that nothing that uses it goes unchecked.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use serde_json::{Value, json};
use stitchwort_driver::declhash::{self, DeclHash};
use stitchwort_driver::lint_fix::{self, Candidate, FixError, FixHost};
use stitchwort_driver::live::{ChangedMeaning, LintFinding, NewDiagnostic, Problems};
use stitchwort_elab::lint::FixClass;
use stitchwort_syntax::Severity;

use super::{CacheArgs, lint_cmd, sweep_cmd, trial_cmd};

pub(super) struct Args<'a> {
    pub targets: &'a [String],
    /// Each `--fix` given, as for a project.
    pub fix: &'a [String],
    pub dry_run: bool,
    pub json: bool,
    pub std_root: Option<&'a Path>,
    pub cache: &'a CacheArgs,
}

pub(super) fn run(args: &Args) -> ExitCode {
    let targets: Vec<String> = if args.targets.is_empty() {
        vec!["Std".to_string()]
    } else {
        args.targets.to_vec()
    };
    if args.fix.is_empty() {
        list(&targets, args.json, args.cache)
    } else {
        fix(args, &targets)
    }
}

/// Lints the library files `targets` name, with what they need loaded, and
/// prints the lints of the files named.
fn list(targets: &[String], json: bool, cache: &CacheArgs) -> ExitCode {
    super::LINT_MODE.store(true, std::sync::atomic::Ordering::Relaxed);
    super::use_index_cache(cache, Path::new("."));
    // No check cache: a file it answers for has no lints to give.
    let mut session = super::new_session(false);
    session.elab.options.library_lints = true;
    let files = match session.elab.check_library_targets(targets) {
        Ok(files) => files,
        Err(diagnostics) => {
            super::report(&session.sources, &diagnostics);
            super::discard(session);
            return ExitCode::FAILURE;
        }
    };
    let named = |name: &str| {
        name.strip_prefix("std/")
            .is_some_and(|path| files.iter().any(|n| n == path))
    };
    let mut all = session.library_warning_report(&named);
    all.retain(|d| {
        stitchwort_cli::lint::is_lint(d)
            && d.primary_span()
                .is_some_and(|s| named(&session.sources.get(s.file).name))
    });
    all.sort_by_key(|d| {
        d.primary_span().map_or((String::new(), 0), |s| {
            (session.sources.get(s.file).name.clone(), s.start)
        })
    });
    all.dedup();
    let failed = all
        .iter()
        .any(|d| matches!(d.severity, Severity::Warning | Severity::Error));
    if json {
        let lints: Vec<Value> = all
            .iter()
            .filter_map(|d| {
                let span = d.primary_span()?;
                let source = session.sources.get(span.file);
                let from = stitchwort_driver::at::position_at(&source.text, span.start as usize);
                let to = stitchwort_driver::at::position_at(&source.text, span.end as usize);
                Some(json!({
                    "file": source.name.strip_prefix("std/").unwrap_or(&source.name),
                    "range": [from.0, from.1, to.0, to.1],
                    "code": d.code,
                    "severity": format!("{:?}", d.severity).to_lowercase(),
                    "message": d.message,
                    "data": stitchwort_elab::lint::fix_data(d),
                }))
            })
            .collect();
        let declarations: Vec<Value> = declhash::session_hashes(&session, (0, 0))
            .iter()
            .map(|d| trial_cmd::decl_json(d, true))
            .collect();
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "version": 1,
                "files": files,
                "lints": lints,
                "declarations": declarations,
            }))
            .expect("JSON")
        );
        super::discard(session);
        return ExitCode::SUCCESS;
    }
    super::report(&session.sources, &all);
    let mut counts: BTreeMap<(String, String), usize> = BTreeMap::new();
    for d in &all {
        let file = d.primary_span().map_or_else(
            || "?".to_string(),
            |s| session.sources.get(s.file).name.clone(),
        );
        *counts.entry((d.code.to_string(), file)).or_default() += 1;
    }
    println!("code\tfile\tcount");
    for ((code, file), n) in &counts {
        println!("{code}\t{file}\t{n}");
    }
    let plural = |n: usize, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
    let count = |severity: Severity| all.iter().filter(|d| d.severity == severity).count();
    eprintln!(
        "lints: {}, {}, {} in {}",
        plural(count(Severity::Error), "error"),
        plural(count(Severity::Warning), "warning"),
        plural(count(Severity::Hint), "hint"),
        plural(files.len(), "library file"),
    );
    super::discard(session);
    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// What a child process found in a copy of the library.
struct Found {
    findings: Vec<LintFinding>,
    hashes: Vec<DeclHash>,
}

/// `lint --std --json` of `targets`, run on the library in `dir`. The error
/// is what the child said when the library didn't load.
fn found_in(dir: &Path, targets: &[String]) -> Result<Found, String> {
    let exe = std::env::current_exe().map_err(|e| format!("can't find myself: {e}"))?;
    let output = Command::new(exe)
        .arg("--std-dir")
        .arg(dir)
        .args(["lint", "--std", "--json"])
        .args(targets)
        .output()
        .map_err(|e| format!("can't run the lint: {e}"))?;
    let value: Value = serde_json::from_slice(&output.stdout)
        .map_err(|_| String::from_utf8_lossy(&output.stderr).trim().to_string())?;
    let findings = value
        .get("lints")
        .and_then(Value::as_array)
        .ok_or("can't read the library's lints")?
        .iter()
        .filter_map(|l| {
            let lint = stitchwort_elab::lint::by_code(l.get("code")?.as_str()?)?;
            let r = l.get("range")?.as_array()?;
            let at = |i: usize| Some(r.get(i)?.as_u64()? as u32);
            Some(LintFinding {
                path: l.get("file")?.as_str()?.to_string(),
                range: [at(0)?, at(1)?, at(2)?, at(3)?],
                lint,
                level: lint.level,
                data: l.get("data").and_then(Value::as_str).map(str::to_string),
            })
        })
        .collect();
    let hashes = value
        .get("declarations")
        .and_then(Value::as_array)
        .and_then(|d| d.iter().map(trial_cmd::decl_from_json).collect())
        .ok_or("can't read the library's hashes")?;
    Ok(Found { findings, hashes })
}

/// The library as a copy on disk, with what a child found in it.
struct StdHost {
    copy: PathBuf,
    targets: Vec<String>,
    found: Found,
}

impl FixHost for StdHost {
    type Attempt = (Vec<(String, String)>, Option<Found>);

    fn text(&self, path: &str) -> Option<String> {
        std::fs::read_to_string(self.copy.join(path)).ok()
    }

    fn excluded(&self, _path: &str) -> bool {
        false
    }

    fn convertible_reason(&self) -> &'static str {
        "its hash moved, and the library's trial can't tell whether the new term is convertible \
         with the old"
    }

    fn unjudged(&self, class: FixClass) -> Option<&'static str> {
        // A convertible fix is judged by its hashes being kept; a
        // proved-equal one may move them, so a declaration outside the
        // targets that uses it would go unchecked.
        let whole = self.targets.iter().any(|t| t == "Std");
        match class {
            FixClass::ProvedEqual if !whole => Some(
                "a proved-equal fix can break a proof in a file this run doesn't load: \
                 run it on the whole library",
            ),
            _ => None,
        }
    }

    fn attempt(
        &mut self,
        files: &[(String, String)],
        class: FixClass,
    ) -> Result<(Problems, Self::Attempt), FixError> {
        let mut before = Vec::new();
        for (path, new) in files {
            let old = self
                .text(path)
                .ok_or_else(|| FixError::Refused(vec![format!("can't read {path}")]))?;
            std::fs::write(self.copy.join(path), new)
                .map_err(|e| FixError::Refused(vec![format!("can't write the copy: {e}")]))?;
            before.push((path.clone(), old));
        }
        let mut problems = Problems::default();
        let found = match found_in(&self.copy, &self.targets) {
            Err(report) => {
                // The edited library doesn't load: the report names files
                // and lines.
                for (path, new) in files {
                    for (line, error) in sweep_cmd::lines_named(&report, path) {
                        problems.diagnostics.push(NewDiagnostic {
                            path: path.clone(),
                            range: [line.saturating_sub(1), 0, line.saturating_sub(1), 0],
                            severity: Severity::Error,
                            code: "E-STD",
                            message: error.to_string(),
                            declaration: lint_fix::declaration_at(new, line.saturating_sub(1)),
                        });
                    }
                }
                if problems.is_empty() {
                    problems.diagnostics.push(NewDiagnostic {
                        path: String::new(),
                        range: [0; 4],
                        severity: Severity::Error,
                        code: "E-STD",
                        message: report,
                        declaration: None,
                    });
                }
                None
            }
            Ok(found) => {
                let diff = declhash::compare(
                    &self.found.hashes,
                    &found.hashes,
                    &lint_fix::promise_of(class),
                );
                let names: Vec<(String, Vec<String>)> = files
                    .iter()
                    .map(|(path, new)| (path.clone(), lint_fix::declaration_names(new)))
                    .collect();
                // Declarations are named as the files write them, so a fix is
                // blamed for the one it is in.
                let written = |decl: &str| decl.strip_prefix("Std.").unwrap_or(decl).to_string();
                let file_of = |decl: &str| {
                    let decl = decl.strip_prefix("Std.").unwrap_or(decl);
                    names
                        .iter()
                        .find(|(_, ns)| {
                            ns.iter().any(|n| {
                                decl == n
                                    || decl
                                        .strip_prefix(n.as_str())
                                        .is_some_and(|rest| rest.starts_with('.'))
                            })
                        })
                        .map(|(path, _)| path.clone())
                };
                for c in &diff.changed {
                    let path = file_of(&c.name);
                    problems.changed.push(ChangedMeaning {
                        namespace: path.clone().unwrap_or_default(),
                        name: written(&c.name),
                        path,
                        range: None,
                        uses: c.uses.clone(),
                        reproved: c.reproved.clone(),
                        difference: None,
                        undecided: c.undecided,
                    });
                }
                for n in diff.added.iter().chain(&diff.removed) {
                    problems.diagnostics.push(NewDiagnostic {
                        path: file_of(n).unwrap_or_default(),
                        range: [0; 4],
                        severity: Severity::Error,
                        code: "E-STD",
                        message: format!("`{n}` was added or removed"),
                        declaration: Some(written(n)),
                    });
                }
                Some(found)
            }
        };
        Ok((problems, (before, found)))
    }

    fn progress(&self, message: &str) {
        eprintln!("{message}");
    }

    fn keep(&mut self, (_, found): Self::Attempt) {
        if let Some(found) = found {
            self.found = found;
        }
    }

    fn restore(&mut self, (before, _): Self::Attempt) -> Result<(), FixError> {
        for (path, old) in before {
            std::fs::write(self.copy.join(&path), old)
                .map_err(|e| FixError::Refused(vec![format!("can't write the copy: {e}")]))?;
        }
        Ok(())
    }
}

fn fix(args: &Args, targets: &[String]) -> ExitCode {
    let refused = |message: String| lint_cmd::refused(args.json, message);
    let selection = match lint_cmd::selection(args.fix) {
        Ok(selection) => selection,
        Err(message) => return refused(message),
    };
    let Some(root) = args
        .std_root
        .map(Path::to_path_buf)
        .or_else(sweep_cmd::default_std_root)
    else {
        return refused("can't find the library's source: give --std-root".to_string());
    };
    let copy = std::env::temp_dir().join(format!("stitchwort-lint-std-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&copy);
    if let Err(e) = sweep_cmd::copy_dir(&root, &copy) {
        return refused(format!("can't copy the library: {e}"));
    }
    let found = match found_in(&copy, targets) {
        Ok(found) => found,
        Err(report) => {
            let _ = std::fs::remove_dir_all(&copy);
            return refused(format!("the library doesn't load as it is: {report}"));
        }
    };
    let mut host = StdHost {
        copy: copy.clone(),
        targets: targets.to_vec(),
        found,
    };
    let result = lint_fix::fix_host(&mut host, selection, &|host: &StdHost| -> Vec<Candidate> {
        lint_fix::candidates_from(
            host.found.findings.clone(),
            &|path| host.text(path),
            &|_| true,
        )
    });
    let _ = std::fs::remove_dir_all(&copy);
    let report = match result {
        Ok(report) => report,
        Err(FixError::Refused(messages)) => return refused(messages.join("; ")),
        Err(FixError::Cancelled) => return refused("the check was cancelled".to_string()),
    };
    let clean = report.clean();
    let write = clean && !args.dry_run;
    if write {
        for (path, text) in &report.after {
            let full = root.join(path);
            if let Err(e) = std::fs::write(&full, text) {
                return refused(format!("can't write {}: {e}", full.display()));
            }
        }
    }
    lint_cmd::print_report(args.json, args.dry_run, &report, write);
    ExitCode::from(if clean { 0 } else { 1 })
}
