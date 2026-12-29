//! `stitchwort lint --std` (SW-5342): the lints of the standard library's
//! own files, which programs never see (the library's are pinned), listed
//! as `lint` lists a project's; and with `--fix` applied.
//!
//! The library is read once per process, so the fix tries each round's
//! edits on a copy of it that a child process (`lint --std --json
//! --std-dir COPY`) reads, and compares its declaration hashes with the
//! round before's, as `sweep theorem-binders --std` does. A convertible
//! fix may move hashes (SW-5348): the moved declarations' old terms are
//! written out by a child that reads the library as the last kept round
//! left it (`--terms-of`), and read back by one that reads the edited copy,
//! which asks the kernel whether each is convertible with its new
//! declaration (`--old-terms`), as a project's trial does. A hash moved
//! otherwise, or a conversion that can't be decided in the limits, is
//! refused. A proved-equal fix, which may move any hash, is judged only
//! when the run loads the whole library, so that nothing that uses it goes
//! unchecked. A fix that makes its file load more of the library is refused
//! too: every program that uses the file would pay for it.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use serde_json::{Value, json};
use stitchwort_cli::driver::Session;
use stitchwort_driver::declhash::{self, DeclHash};
use stitchwort_driver::lint_fix::{self, Candidate, FixError, FixHost};
use stitchwort_driver::live::{AddedLoads, ChangedMeaning, LintFinding, NewDiagnostic, Problems};
use stitchwort_driver::std_terms;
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
    /// Add the old terms of the declarations this file names (see
    /// [`stitchwort_driver::std_terms::dump`]) to the `--json` listing.
    pub terms_of: Option<&'a Path>,
    /// Add whether the old terms in this file are convertible with the
    /// library's ([`stitchwort_driver::std_terms::judge`]) to it.
    pub old_terms: Option<&'a Path>,
}

pub(super) fn run(args: &Args) -> ExitCode {
    let targets: Vec<String> = if args.targets.is_empty() {
        vec!["Std".to_string()]
    } else {
        args.targets.to_vec()
    };
    if args.fix.is_empty() {
        list(&targets, args)
    } else {
        fix(args, &targets)
    }
}

/// Lints the library files `targets` name, with what they need loaded, and
/// prints the lints of the files named.
fn list(targets: &[String], args: &Args) -> ExitCode {
    let (json, cache) = (args.json, args.cache);
    super::LINT_MODE.store(true, std::sync::atomic::Ordering::Relaxed);
    super::use_index_cache(cache, Path::new("."));
    // No check cache: a file it answers for has no lints to give. The
    // core is checked as the session starts, so it is made with the lints
    // on, and the targets only pick out whose lints are listed.
    let mut session = super::started(Session::try_linting_library_for_stack(super::STACK));
    let core: Vec<&str> = targets
        .iter()
        .flat_map(|t| stitchwort_elab::core_files_named(t))
        .collect();
    let library_targets: Vec<String> = targets
        .iter()
        .filter(|t| t.as_str() == "Std" || stitchwort_elab::core_files_named(t).is_empty())
        .cloned()
        .collect();
    let mut files = match session.elab.check_library_targets(&library_targets) {
        Ok(files) => files,
        Err(diagnostics) => {
            super::report(&session.sources, &diagnostics);
            super::discard(session);
            return ExitCode::FAILURE;
        }
    };
    files.extend(core.iter().map(|p| p.to_string()));
    files.sort();
    files.dedup();
    let named = |name: &str| {
        name.strip_prefix("std/")
            .is_some_and(|path| files.iter().any(|n| n == path))
    };
    // A core file's lint is in the core's joined text: its file's name, and
    // where that file starts in it.
    let placed = |span: stitchwort_syntax::Span| -> (String, usize) {
        let file = session.sources.get(span.file);
        if file.name == "<prelude>" {
            let (path, start, _) = stitchwort_elab::core_file_at(span.start as usize);
            return (format!("std/{path}"), start);
        }
        (file.name.clone(), 0)
    };
    let mut all = session.library_warning_report(&|name: &str| name != "<prelude>" && named(name));
    all.retain(|d| {
        stitchwort_cli::lint::is_lint(d) && d.primary_span().is_some_and(|s| named(&placed(s).0))
    });
    all.sort_by_key(|d| {
        d.primary_span().map_or((String::new(), 0), |s| {
            let (name, start) = placed(s);
            (name, s.start as usize - start)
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
                let (name, base) = placed(span);
                let text = &source.text[base..];
                let from = stitchwort_driver::at::position_at(text, span.start as usize - base);
                let to = stitchwort_driver::at::position_at(text, span.end as usize - base);
                Some(json!({
                    "file": name.strip_prefix("std/").unwrap_or(&name),
                    "range": [from.0, from.1, to.0, to.1],
                    "code": d.code,
                    "severity": format!("{:?}", d.severity).to_lowercase(),
                    "message": d.message,
                    "data": stitchwort_elab::lint::fix_data(d),
                }))
            })
            .collect();
        let hashes = declhash::session_hashes(&session, (0, 0));
        let declarations: Vec<Value> = hashes
            .iter()
            .map(|d| trial_cmd::decl_json(d, true))
            .collect();
        let mut listing = json!({
            "version": 1,
            "files": files,
            "lints": lints,
            "declarations": declarations,
            "made": declhash::made_names(&session),
            "needs": session.elab.library_file_needs(),
        });
        let read = |path: &Path| -> Result<Value, String> {
            let text = std::fs::read_to_string(path)
                .map_err(|e| format!("can't read {}: {e}", path.display()))?;
            serde_json::from_str(&text).map_err(|e| format!("can't read {}: {e}", path.display()))
        };
        if let Some(path) = args.terms_of {
            let names: Vec<String> = match read(path).map(serde_json::from_value) {
                Ok(Ok(names)) => names,
                _ => {
                    eprintln!("error: can't read the names in {}", path.display());
                    super::discard(session);
                    return ExitCode::from(2);
                }
            };
            let mut terms = std_terms::dump(&session, &names);
            // Each entry carries the hash it has here, so a later run that
            // reads these as old terms judges only the declarations whose
            // hash moved.
            if let Some(entries) = terms.as_object_mut() {
                for d in &hashes {
                    if let Some(entry) = entries.get_mut(&d.name) {
                        entry["hash"] = json!(declhash::show(d.hash));
                    }
                }
            }
            listing["terms"] = terms;
        }
        if let Some(path) = args.old_terms {
            match read(path) {
                Ok(mut old) => {
                    // A declaration whose hash is what it was is the same
                    // term: not judged.
                    let mut unmoved = Vec::new();
                    if let Some(entries) = old.as_object_mut() {
                        let now: BTreeMap<&str, String> = hashes
                            .iter()
                            .map(|d| (d.name.as_str(), declhash::show(d.hash)))
                            .collect();
                        entries.retain(|name, entry| {
                            let then = entry.get("hash").and_then(Value::as_str);
                            let same = then.is_some_and(|h| {
                                h != "-" && now.get(name.as_str()).is_some_and(|n| n == h)
                            });
                            if same {
                                unmoved.push(name.clone());
                            }
                            !same
                        });
                    }
                    let (mut convertible, ran_out) = std_terms::judge(&session, &old);
                    convertible.extend(unmoved.into_iter().map(|name| (name, true)));
                    listing["convertible"] = json!(convertible);
                    listing["ran_out"] = json!(ran_out);
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    super::discard(session);
                    return ExitCode::from(2);
                }
            }
        }
        println!("{}", serde_json::to_string_pretty(&listing).expect("JSON"));
        super::discard(session);
        return ExitCode::SUCCESS;
    }
    super::report(&session.sources, &all);
    let mut counts: BTreeMap<(String, String), usize> = BTreeMap::new();
    for d in &all {
        let file = d
            .primary_span()
            .map_or_else(|| "?".to_string(), |s| placed(s).0);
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
    /// The declarations the compiler made for others (`f.eq1`).
    made: BTreeSet<String>,
    /// The terms the child dumped (`--terms-of`), with their hashes.
    terms: Value,
    /// Whether each old term the child was given (`--old-terms`) whose hash
    /// moved is convertible with the library it read, and those whose
    /// comparison ran out of steps.
    convertible: BTreeMap<String, bool>,
    ran_out: Vec<String>,
    /// The library files each library file names, by path.
    needs: BTreeMap<String, Vec<String>>,
}

impl Found {
    /// Whether the compiler made `name`, or made it for one it made.
    fn made(&self, name: &str) -> bool {
        self.made.contains(name) || self.made.contains(declhash::owner(name))
    }

    /// The library files that loading `path` loads, itself included.
    fn loaded_by(&self, path: &str) -> BTreeSet<&str> {
        let mut loaded = BTreeSet::new();
        let mut todo: Vec<&str> = self
            .needs
            .get_key_value(path)
            .map(|(p, _)| &**p)
            .into_iter()
            .collect();
        while let Some(path) = todo.pop() {
            if loaded.insert(path) {
                todo.extend(
                    self.needs
                        .get(path)
                        .into_iter()
                        .flatten()
                        .map(String::as_str),
                );
            }
        }
        loaded
    }

    /// What `path`, as `after` has it, loads that it didn't here, if it
    /// names a new file itself: a file that loads more only through another
    /// is that one's to answer for.
    fn added_loads(&self, after: &Found, path: &str) -> Option<AddedLoads> {
        let before = self.loaded_by(path);
        let names_new = (after.needs.get(path)?.iter()).any(|n| !before.contains(n.as_str()));
        names_new.then(|| AddedLoads {
            path: path.to_string(),
            files: (after.loaded_by(path).difference(&before))
                .map(|p| p.to_string())
                .collect(),
        })
    }
}

/// `lint --std --json` of `targets`, run on the library in `dir`. The error
/// is what the child said when the library didn't load.
fn found_in(dir: &Path, targets: &[String]) -> Result<Found, String> {
    found_from(&listing_of(dir, targets, &[])?)
}

/// What `lint --std --json` of `targets`, run on the library in `dir` with
/// the further arguments `extra`, printed.
fn listing_of(dir: &Path, targets: &[String], extra: &[(&str, &Path)]) -> Result<Value, String> {
    let exe = std::env::current_exe().map_err(|e| format!("can't find myself: {e}"))?;
    let output = Command::new(exe)
        .arg("--std-dir")
        .arg(dir)
        .args(["lint", "--std", "--json"])
        .args(
            extra
                .iter()
                .flat_map(|(flag, file)| [OsStr::new(flag), file.as_os_str()]),
        )
        .args(targets)
        .output()
        .map_err(|e| format!("can't run the lint: {e}"))?;
    // A library that doesn't load fails with an `{"ok": false, "error": …}`
    // object on stdout whose message only points at standard error, where
    // the report naming files and lines is.
    let report = || String::from_utf8_lossy(&output.stderr).trim().to_string();
    if !output.status.success() {
        return Err(report());
    }
    serde_json::from_slice(&output.stdout).map_err(|_| report())
}

fn found_from(value: &Value) -> Result<Found, String> {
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
    let made = value
        .get("made")
        .and_then(|m| serde_json::from_value(m.clone()).ok())
        .ok_or("can't read which of the library's declarations are generated")?;
    let terms = value.get("terms").cloned().unwrap_or(Value::Null);
    let convertible = value
        .get("convertible")
        .and_then(|c| serde_json::from_value(c.clone()).ok())
        .unwrap_or_default();
    let ran_out = value
        .get("ran_out")
        .and_then(|c| serde_json::from_value(c.clone()).ok())
        .unwrap_or_default();
    let needs = value
        .get("needs")
        .and_then(|n| serde_json::from_value(n.clone()).ok())
        .ok_or("can't read which files the library's files load")?;
    Ok(Found {
        findings,
        hashes,
        made,
        terms,
        convertible,
        ran_out,
        needs,
    })
}

/// The library as a copy on disk, with what a child found in it.
struct StdHost {
    copy: PathBuf,
    /// The library as the last kept round left it: what a convertible fix's
    /// old terms are read from.
    kept: PathBuf,
    targets: Vec<String>,
    found: Found,
    /// The library's own source folder, where a kept round's files are
    /// written as it ends (unless `--dry-run`), so a stopped run keeps its
    /// work.
    root: PathBuf,
    write: bool,
    /// The terms of the declarations of the files that have findings, as
    /// the last kept round left them (an object, empty before the first
    /// kept round), with their hashes. The child that reads a round's edited
    /// copy judges them against it, and dumps the copy's own for the next
    /// round, so a round loads the library once.
    old_terms: Value,
}

impl StdHost {
    /// The child's reading of the edited copy, which also judges the kept
    /// round's terms against it and dumps the copy's own.
    fn found_in_copy(&self) -> Result<Found, String> {
        // The declarations a convertible fix may be in: next round's
        // trial judges these against the terms dumped now. One that isn't
        // here is judged by the two-children route.
        let mut names: Vec<String> = Vec::new();
        for finding in &self.found.findings {
            if finding.lint.class != FixClass::Convertible {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(self.kept.join(&finding.path)) else {
                continue;
            };
            if let Some(name) = lint_fix::declaration_at(&text, finding.range[0]) {
                names.push(format!("Std.{name}"));
            }
        }
        names.sort_unstable();
        names.dedup();
        let scratch = self.copy.with_extension("terms");
        std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
        let (wanted, old) = (scratch.join("wanted.json"), scratch.join("kept.json"));
        std::fs::write(&wanted, json!(names).to_string()).map_err(|e| e.to_string())?;
        std::fs::write(&old, self.old_terms.to_string()).map_err(|e| e.to_string())?;
        let combined = listing_of(
            &self.copy,
            &self.targets,
            &[("--terms-of", &wanted), ("--old-terms", &old)],
        )
        .and_then(|listing| found_from(&listing));
        let _ = std::fs::remove_dir_all(&scratch);
        // Terms nested too deeply to read back leave a child's listing
        // unreadable: the edited copy is then read without them, and its
        // changes judged by the two-children route.
        combined.or_else(|_| found_in(&self.copy, &self.targets))
    }

    /// Drops from `diff.changed` the declarations a convertible fix may
    /// move: those the kernel finds convertible with the declaration the
    /// last kept round had. A declaration whose conversion can't be
    /// decided, or whose old or new hash ran out, stays changed, as does
    /// every one if a child fails.
    fn accept_convertible(&self, diff: &mut declhash::HashDiff, found: &Found) {
        let moved: Vec<&str> = diff
            .changed
            .iter()
            .filter(|c| !c.undecided)
            .map(|c| c.name.as_str())
            .collect();
        if moved.is_empty() {
            return;
        }
        // The copy's child judged those it had old terms for; for the
        // rest, one child reads the kept library and another judges.
        let held = |n: &&str| self.old_terms.get(*n).is_some();
        let names: Vec<&str> = moved.iter().copied().filter(|n| !held(n)).collect();
        let mut judged_here = BTreeMap::new();
        let mut ran_here = Vec::new();
        for n in &moved {
            if held(n) {
                judged_here.insert(
                    n.to_string(),
                    found.convertible.get(*n).copied().unwrap_or(false),
                );
            }
        }
        ran_here.extend(found.ran_out.iter().cloned());
        let (verdicts, ran_out) = if names.is_empty() {
            (BTreeMap::new(), Vec::new())
        } else {
            self.judge_by_children(&names)
        };
        let mut verdicts = verdicts;
        verdicts.extend(judged_here);
        let mut ran_out = ran_out;
        ran_out.extend(ran_here);
        // A comparison that ran out of steps is undecided, as on a project's
        // trial (SW-5219), not "isn't convertible".
        for c in &mut diff.changed {
            if ran_out.contains(&c.name) {
                c.undecided = true;
            }
        }
        diff.changed
            .retain(|c| c.undecided || !verdicts.get(&c.name).copied().unwrap_or(false));
    }

    /// The verdicts on `names`, and those that ran out of steps, from two
    /// children: one reads the library as the last kept round left it and
    /// writes the names' old terms, the other reads the edited copy and
    /// judges them. All are "not convertible" if a child fails.
    fn judge_by_children(&self, names: &[&str]) -> (BTreeMap<String, bool>, Vec<String>) {
        let scratch = self.copy.with_extension("terms");
        let Ok(()) = std::fs::create_dir_all(&scratch) else {
            return Default::default();
        };
        let (verdicts, ran_out) = (|| -> Result<(BTreeMap<String, bool>, Vec<String>), String> {
            let wanted = scratch.join("names.json");
            std::fs::write(&wanted, json!(names).to_string()).map_err(|e| e.to_string())?;
            let old = listing_of(&self.kept, &self.targets, &[("--terms-of", &wanted)])?;
            let old_file = scratch.join("old.json");
            std::fs::write(
                &old_file,
                old.get("terms").unwrap_or(&Value::Null).to_string(),
            )
            .map_err(|e| e.to_string())?;
            let judged = listing_of(&self.copy, &self.targets, &[("--old-terms", &old_file)])?;
            let verdicts =
                serde_json::from_value(judged.get("convertible").cloned().unwrap_or(Value::Null))
                    .map_err(|e| e.to_string())?;
            let ran_out =
                serde_json::from_value(judged.get("ran_out").cloned().unwrap_or(json!([])))
                    .map_err(|e| e.to_string())?;
            Ok((verdicts, ran_out))
        })()
        .unwrap_or_default();
        let _ = std::fs::remove_dir_all(&scratch);
        (verdicts, ran_out)
    }
}

impl FixHost for StdHost {
    /// The files' old texts, what the edited copy found, and the files'
    /// new texts.
    type Attempt = (Vec<(String, String)>, Option<Found>, Vec<(String, String)>);

    fn text(&self, path: &str) -> Option<String> {
        std::fs::read_to_string(self.copy.join(path)).ok()
    }

    fn excluded(&self, _path: &str) -> bool {
        false
    }

    fn unjudged(&self, class: FixClass, path: &str) -> Option<&'static str> {
        // The core is checked as a whole before any trial's hashes are read,
        // and its natives and pins are tied to its terms: a fix there is
        // made by hand.
        if path.starts_with("core/") {
            return Some("core: fix by hand (the core's natives and pins are not trial-checked)");
        }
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
        let found = match self.found_in_copy() {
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
                let mut diff = declhash::compare(
                    &self.found.hashes,
                    &found.hashes,
                    &lint_fix::promise_of(class),
                );
                if class == FixClass::Convertible {
                    self.accept_convertible(&mut diff, &found);
                }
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
                // A library definition's equations come and go with the
                // proofs that name them (SW-9078).
                let added = diff.added.iter().filter(|n| !found.made(n));
                let removed = diff.removed.iter().filter(|n| !self.found.made(n));
                for n in added.chain(removed) {
                    problems.diagnostics.push(NewDiagnostic {
                        path: file_of(n).unwrap_or_default(),
                        range: [0; 4],
                        severity: Severity::Error,
                        code: "E-STD",
                        message: format!("`{n}` was added or removed"),
                        declaration: Some(written(n)),
                    });
                }
                problems.loads = (files.iter())
                    .filter_map(|(path, _)| self.found.added_loads(&found, path))
                    .collect();
                Some(found)
            }
        };
        Ok((problems, (before, found, files.to_vec())))
    }

    fn progress(&self, message: &str) {
        eprintln!("{message}");
    }

    fn uses(&self, declaration: &str) -> Vec<String> {
        let full = format!("Std.{declaration}");
        self.found
            .hashes
            .iter()
            .filter(|h| h.name == full)
            .flat_map(|h| &h.uses)
            .filter_map(|u| u.strip_prefix("Std.").map(str::to_string))
            .collect()
    }

    fn keep(&mut self, (_, found, files): Self::Attempt) {
        if let Some(mut found) = found {
            self.old_terms = match std::mem::take(&mut found.terms) {
                terms @ Value::Object(_) => terms,
                _ => json!({}),
            };
            self.found = found;
        }
        for (path, new) in files {
            // A failed write leaves the old text, so a later round's old
            // terms are the library's as of an earlier one: its trial
            // refuses what it can't tell, never accepts it.
            let _ = std::fs::write(self.kept.join(path), new);
        }
    }

    fn kept_files(&mut self, files: &[(String, String)]) -> Result<(), FixError> {
        if !self.write {
            return Ok(());
        }
        for (path, text) in files {
            let full = self.root.join(path);
            std::fs::write(&full, text).map_err(|e| {
                FixError::Refused(vec![format!("can't write {}: {e}", full.display())])
            })?;
            eprintln!("  wrote {path}");
        }
        Ok(())
    }

    fn restore(&mut self, (before, _, _): Self::Attempt) -> Result<(), FixError> {
        for (path, old) in before {
            std::fs::write(self.copy.join(&path), old)
                .map_err(|e| FixError::Refused(vec![format!("can't write the copy: {e}")]))?;
        }
        Ok(())
    }
}

/// A target written as the path of a file that exists, read as the library
/// file it is: `Set/Operators.sw`, relative to the library's source folder
/// `root` (SW-5405). A path that exists but is outside `root` is refused,
/// where it would otherwise be looked for in the library and not found; a
/// name that isn't a file here is left to be read as the library's.
fn library_relative(target: &str, root: &Path) -> Result<Option<String>, String> {
    let path = Path::new(target);
    if !target.ends_with(".sw") || !path.is_file() {
        return Ok(None);
    }
    let canonical = path
        .canonicalize()
        .map_err(|e| format!("can't read {target}: {e}"))?;
    let root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    match canonical.strip_prefix(&root) {
        Ok(relative) => Ok(Some(
            relative
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/"),
        )),
        Err(_) => Err(format!(
            "{target} is not a file of the library ({}): `lint --std` fixes the library's \
             files; to fix a project's file, leave out `--std`",
            root.display()
        )),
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
    let mut targets = targets.to_vec();
    for target in &mut targets {
        match library_relative(target, &root) {
            Ok(Some(relative)) => *target = relative,
            Ok(None) => {}
            Err(message) => return refused(message),
        }
    }
    let targets = &targets[..];
    let copy = std::env::temp_dir().join(format!("stitchwort-lint-std-{}", std::process::id()));
    let kept = copy.with_extension("kept");
    let remove_copies = || {
        let _ = std::fs::remove_dir_all(&copy);
        let _ = std::fs::remove_dir_all(&kept);
    };
    remove_copies();
    for dir in [&copy, &kept] {
        if let Err(e) = sweep_cmd::copy_dir(&root, dir) {
            remove_copies();
            return refused(format!("can't copy the library: {e}"));
        }
    }
    let found = match found_in(&copy, targets) {
        Ok(found) => found,
        Err(report) => {
            remove_copies();
            return refused(format!("the library doesn't load as it is: {report}"));
        }
    };
    let mut host = StdHost {
        copy: copy.clone(),
        kept: kept.clone(),
        targets: targets.to_vec(),
        found,
        root: root.clone(),
        write: !args.dry_run,
        old_terms: json!({}),
    };
    let result = lint_fix::fix_host(&mut host, selection, &|host: &StdHost| -> Vec<Candidate> {
        lint_fix::candidates_from(
            host.found.findings.clone(),
            &|path| host.text(path),
            &|_| true,
        )
    });
    remove_copies();
    let report = match result {
        Ok(report) => report,
        Err(FixError::Refused(messages)) => return refused(messages.join("; ")),
        Err(FixError::Cancelled) => return refused("the check was cancelled".to_string()),
    };
    let clean = report.clean();
    let write = !args.dry_run && !report.after.is_empty();
    lint_cmd::print_report(
        args.json,
        args.dry_run,
        &report,
        write,
        &lint_cmd::Leftovers {
            errors: &[],
            rendered: &[],
            hints: &BTreeMap::new(),
        },
        &BTreeSet::new(),
    );
    ExitCode::from(if clean { 0 } else { 1 })
}
