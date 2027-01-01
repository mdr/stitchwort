//! `stitchwort trial-edits EDITS.json` and `stitchwort hash` (SW-2648,
//! SW-2647): developer tools for sweeps that rewrite many declarations and
//! must show each kept its meaning (docs/proposals/theorem-binders.md §5).
//!
//! `trial-edits` tries arbitrary edits on the checked project
//! ([`LiveProject::trial`]) and reports the new diagnostics and the
//! declarations whose content hash moved, JSON with `--json`. It writes
//! nothing unless `--apply`, and then only if nothing was found (or with
//! `--anyway`). With `--std-dir DIR` it checks an edited copy of the
//! standard library instead: this process loads `DIR`, a child process
//! loads the library as it was (`--std-before`, else what the environment
//! would pick), and every declaration's hashes are compared, since a process
//! reads the library only once.
//!
//! Exit status: 0 nothing found; 1 problems found; 2 refused or not
//! understood.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::{Command, ExitCode};

use serde_json::{Value, json};
use stitchwort_cli::project::{Load, Target, project_sources};
use stitchwort_driver::declhash::{self, DeclHash, DeclKind, HashDiff};
use stitchwort_driver::driver::Session;
use stitchwort_driver::live::{Edit, LiveProject, Place, Progress, Promise, TrialOutcome};
use stitchwort_syntax::{Severity, SourceMap};

use super::{CacheArgs, STACK, locate_project_or, new_session, use_cache};

const CLEAN: u8 = 0;
const PROBLEMS: u8 = 1;
const REFUSED: u8 = 2;

pub(super) struct TrialArgs<'a> {
    pub edits: Option<&'a Path>,
    pub same_statement: bool,
    /// The `ProofsOnly` promise (`--proofs-only`).
    pub proofs_only: bool,
    pub apply: bool,
    pub anyway: bool,
    pub json: bool,
    pub std_before: Option<&'a Path>,
    /// Whether `--std-dir` was given: this process reads the edited library.
    pub std_mode: bool,
    pub project: Option<&'a Path>,
    pub cache: &'a CacheArgs,
}

pub(super) struct HashArgs<'a> {
    pub names: &'a [String],
    pub std: bool,
    pub json: bool,
    /// With `json`: list what each definition mentions.
    pub uses: bool,
    /// With `std` and `json`: also list the library's warnings, with their
    /// files and lines (the theorem-binders sweep drops the arms they name).
    pub warnings: bool,
    pub project: Option<&'a Path>,
    pub cache: &'a CacheArgs,
}

fn promise(args: &TrialArgs) -> Promise {
    let renames = BTreeMap::new();
    if args.proofs_only {
        Promise::ProofsOnly { renames }
    } else if args.same_statement {
        Promise::SameStatement { renames }
    } else {
        Promise::SameMeaning { renames }
    }
}

pub(super) fn promise_name(promise: &Promise) -> &'static str {
    match promise {
        Promise::SameMeaning { .. } => "same-meaning",
        Promise::SameMeaningRenamed { .. } => "same-meaning-renamed",
        Promise::SameStatement { .. } => "same-statement",
        Promise::ProofsOnly { .. } => "proofs-only",
        Promise::Convertible { .. } => "convertible",
        Promise::NoNewDiagnostics => "no-new-diagnostics",
    }
}

fn print_json(value: Value) {
    println!("{}", serde_json::to_string_pretty(&value).expect("JSON"));
}

/// A refusal: on standard error, or as JSON on standard output.
fn refused(json: bool, mode: &str, messages: Vec<String>) -> ExitCode {
    if json {
        let refusals: Vec<Value> = messages.iter().map(|m| json!({ "message": m })).collect();
        print_json(json!({
            "ok": false,
            "version": 1,
            "mode": mode,
            "status": "refused",
            "applied": false,
            "diagnostics": [],
            "changed": [],
            "error": {"code": "E-REFUSED", "message": messages.join("; ")},
            "refusals": refusals,
        }));
    } else {
        for m in &messages {
            eprintln!("error: {m}");
        }
    }
    ExitCode::from(REFUSED)
}

/// Checks the project fully. `note` says what works for a file outside a
/// project (`super::locate_project_or`).
pub(super) fn load(
    project_flag: Option<&Path>,
    cache: &CacheArgs,
    note: &str,
) -> Result<(super::Project, LiveProject), Vec<String>> {
    let Some(project) = locate_project_or(project_flag, note) else {
        return Err(Vec::new());
    };
    // The library's name index and the core from the cache, as `check`
    // reads them, rather than made again: a third of a second.
    super::use_index_cache(cache, &project.dir);
    let mut session = super::new_live_session(&project.dir);
    use_cache(&mut session, cache, &project.dir);
    let mut sources = SourceMap::new();
    let files = match project_sources(&project.files, &project.name, &mut sources) {
        Ok(files) => files.into_iter().collect(),
        Err(errors) => return Err(errors.iter().map(|d| d.message.clone()).collect()),
    };
    let config = std::fs::read_to_string(project.dir.join("stitchwort.yaml")).ok();
    let mut live = LiveProject::new(session, &project.name, config, files);
    live.fill_ahead_with(super::live_fill_ahead(cache, &project.dir));
    while let Ok(Progress::Checked { .. }) = live.step() {}
    Ok((project, live))
}

/// The project, not checked yet, for a command that checks only part of it
/// ([`LiveProject::set_scope`]): library files load as a namespace needs
/// them, and each file's sketch comes from `check`'s scan, so the files
/// outside the part are not parsed.
pub(super) fn open(
    project_flag: Option<&Path>,
    cache: &CacheArgs,
    note: &str,
) -> Result<(super::Project, LiveProject), Vec<String>> {
    let Some(project) = locate_project_or(project_flag, note) else {
        return Err(Vec::new());
    };
    super::use_index_cache(cache, &project.dir);
    let mut session = super::new_live_session(&project.dir);
    use_cache(&mut session, cache, &project.dir);
    let mut sources = SourceMap::new();
    let files: BTreeMap<String, String> =
        match project_sources(&project.files, &project.name, &mut sources) {
            Ok(files) => files.into_iter().collect(),
            Err(errors) => return Err(errors.iter().map(|d| d.message.clone()).collect()),
        };
    let scan = session.scan_cached(
        &project.name,
        (files.iter())
            .map(|(p, t)| (p.clone(), t.clone()))
            .collect(),
    );
    let config = std::fs::read_to_string(project.dir.join("stitchwort.yaml")).ok();
    let mut live = LiveProject::new_loading_on_demand(session, &project.name, config, files);
    if let Some(scan) = &scan {
        live.use_scan(scan);
    }
    live.fill_ahead_with(super::live_fill_ahead(cache, &project.dir));
    Ok((project, live))
}

pub(super) fn trial_edits(args: &TrialArgs) -> ExitCode {
    if args.std_mode {
        if args.apply || args.edits.is_some() {
            return refused(
                args.json,
                "std",
                vec![
                    "with --std-dir the edits are the edited copy itself: give no edits file \
                     and no --apply"
                        .to_string(),
                ],
            );
        }
        return std_trial(args);
    }
    if args.std_before.is_some() {
        return refused(
            args.json,
            "project",
            vec!["--std-before goes with --std-dir".to_string()],
        );
    }
    let mode = "project";
    let Some(edits_path) = args.edits else {
        return refused(
            args.json,
            mode,
            vec!["give the edits file, or --std-dir for an edited library".to_string()],
        );
    };
    let (project, mut live) = match load(args.project, args.cache, super::PROJECT_ONLY) {
        Ok(loaded) => loaded,
        Err(messages) if messages.is_empty() => return ExitCode::from(REFUSED),
        Err(messages) => return refused(args.json, mode, messages),
    };
    let edits = match read_edits(edits_path, &live, &project.dir) {
        Ok(edits) => edits,
        Err(message) => return refused(args.json, mode, vec![message]),
    };
    let doing = "the edits";
    let trial = match live.trial(&edits, &promise(args)) {
        Ok(TrialOutcome::Checked(trial)) => trial,
        Ok(TrialOutcome::Refused(refusals)) => {
            return refused(
                args.json,
                mode,
                refusals.iter().map(|r| r.describe(doing)).collect(),
            );
        }
        Err(_) => return refused(args.json, mode, vec!["the check was cancelled".to_string()]),
    };
    let problems = trial.problems.clone();
    let proofs_changed = trial.proofs_changed.clone();
    let proofs_only = trial.proofs_only.clone();
    let messages = problems.describe(doing);
    let clean = problems.is_empty();
    let write = args.apply && (clean || args.anyway);
    let mut written = Vec::new();
    if write {
        let mut paths: Vec<&str> = edits
            .iter()
            .filter_map(|e| match &e.place {
                Place::Program(p) => Some(p.as_str()),
                Place::Library(_) => None,
            })
            .collect();
        paths.sort();
        paths.dedup();
        for path in paths {
            let text = live.text(path).expect("an edited file").to_string();
            let full = path
                .split('/')
                .fold(project.dir.clone(), |dir, part| dir.join(part));
            if let Err(e) = std::fs::write(&full, text) {
                eprintln!("error: can't write {}: {e}", full.display());
                return ExitCode::from(REFUSED);
            }
            written.push(path.to_string());
        }
    }
    // Nothing is left applied in the checked project that isn't on disk.
    let _ = live.restore(trial);

    if args.json {
        let diagnostics: Vec<Value> = problems
            .diagnostics
            .iter()
            .map(|d| {
                json!({
                    "severity": match d.severity { Severity::Error => "error", _ => "warning" },
                    "file": d.path,
                    "line": d.range[0] + 1,
                    "column": d.range[1] + 1,
                    "declaration": d.declaration,
                    "code": d.code,
                    "message": d.message,
                })
            })
            .collect();
        let changed: Vec<Value> = problems
            .changed_told(doing, None)
            .into_iter()
            .map(|told| {
                let c = told.change;
                json!({
                    "namespace": c.namespace,
                    "name": told.name,
                    "file": c.path,
                    "line": c.range.map(|r| r[0] + 1),
                    "column": c.range.map(|r| r[1] + 1),
                    "uses": told.uses,
                    "difference": c.difference.as_ref().map(|d| json!({
                        "old": d.old,
                        "new": d.new,
                        "at": d.at,
                    })),
                })
            })
            .collect();
        print_json(json!({
            "ok": clean,
            "version": 1,
            "mode": mode,
            "promise": promise_name(&promise(args)),
            "status": if clean { "clean" } else { "problems" },
            "applied": write,
            "written": written,
            "diagnostics": diagnostics,
            "changed": changed,
            "proofsChanged": proofs_changed,
            "proofsOnly": proofs_only,
            "messages": messages,
            "refusals": [],
        }));
    } else {
        for m in &messages {
            println!("{m}");
        }
        if !proofs_changed.is_empty() {
            println!(
                "{} proof(s) changed with the statement kept",
                proofs_changed.len()
            );
        }
        for name in &proofs_only {
            println!("only proofs changed in {name}");
        }
        if clean {
            println!("nothing found: every declaration is as promised");
        }
        for file in &written {
            println!("wrote {file}");
        }
        if !clean && !write {
            println!("nothing was written");
        }
    }
    ExitCode::from(if clean { CLEAN } else { PROBLEMS })
}

/// The edits file: a list of edits, or an object with an `edits` list (as
/// `rename --dry-run --json` prints). An edit is `{file, line, column,
/// endLine, endColumn, newText}` (from 1, columns in UTF-16 units), or
/// `{file, text}` to replace the whole file.
fn read_edits(path: &Path, live: &LiveProject, dir: &Path) -> Result<Vec<Edit>, String> {
    let text =
        std::fs::read_to_string(path).map_err(|e| format!("can't read {}: {e}", path.display()))?;
    let value: Value =
        serde_json::from_str(&text).map_err(|e| format!("{}: not JSON: {e}", path.display()))?;
    let list = match &value {
        Value::Array(list) => list,
        Value::Object(map) => map
            .get("edits")
            .and_then(Value::as_array)
            .ok_or("the edits file is an object without an `edits` list")?,
        _ => return Err("the edits file is neither a list nor an object".to_string()),
    };
    let mut edits = Vec::new();
    for (i, item) in list.iter().enumerate() {
        let bad = |what: &str| format!("edit {}: {what}", i + 1);
        let file = item
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| bad("no `file`"))?;
        let file = super::rename_cmd::project_path(file, dir);
        let place = Place::Program(file.clone());
        if let Some(new_text) = item.get("text").and_then(Value::as_str) {
            let old = live
                .text(&file)
                .ok_or_else(|| bad(&format!("`{file}` is not a file of the project")))?;
            let lines = old.split('\n').count() as u32 - 1;
            let last = old.rsplit('\n').next().unwrap_or("");
            let column = last.encode_utf16().count() as u32;
            edits.push(Edit {
                place,
                range: [0, 0, lines, column],
                new_text: new_text.to_string(),
            });
            continue;
        }
        let number = |key: &str| {
            item.get(key)
                .and_then(Value::as_u64)
                .filter(|n| *n >= 1)
                .map(|n| n as u32 - 1)
                .ok_or_else(|| bad(&format!("no `{key}` (a number from 1)")))
        };
        let new_text = item
            .get("newText")
            .and_then(Value::as_str)
            .ok_or_else(|| bad("no `newText` (or `text` for a whole file)"))?;
        edits.push(Edit {
            place,
            range: [
                number("line")?,
                number("column")?,
                number("endLine")?,
                number("endColumn")?,
            ],
            new_text: new_text.to_string(),
        });
    }
    Ok(edits)
}

pub(super) fn decl_json(d: &DeclHash, uses: bool) -> Value {
    let mut v = json!({
        "kind": d.kind.word(),
        "name": d.name,
        "hash": d.hash.map(|h| h.hex()),
        "typeHash": d.type_hash.map(|h| h.hex()),
        "prooflessHash": d.proofless.map(|h| h.hex()),
    });
    if d.ran_out {
        v["ranOut"] = json!(true);
    }
    if uses {
        v["uses"] = json!(d.uses);
        v["statementUses"] = json!(d.statement_uses);
    }
    v
}

pub(super) fn decl_from_json(v: &Value) -> Option<DeclHash> {
    let kind = match v.get("kind")?.as_str()? {
        "data" => DeclKind::Data,
        "def" => DeclKind::Def,
        "theorem" => DeclKind::Theorem,
        _ => return None,
    };
    let hash = |key: &str| v.get(key)?.as_str().and_then(declhash::parse_hash);
    Some(DeclHash {
        kind,
        name: v.get("name")?.as_str()?.to_string(),
        hash: hash("hash"),
        type_hash: hash("typeHash"),
        proofless: hash("prooflessHash"),
        ran_out: v.get("ranOut").and_then(Value::as_bool).unwrap_or(false),
        uses: v
            .get("uses")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|u| u.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default(),
        statement_uses: v
            .get("statementUses")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(|u| u.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default(),
    })
}

/// `--std-dir`: the edited library (this process) against the library as it
/// was (a child process).
fn std_trial(args: &TrialArgs) -> ExitCode {
    let mode = "std";
    let after = match declhash::library_hashes(STACK) {
        Ok(after) => after,
        Err(report) => {
            // An edited library that doesn't load is the new diagnostic.
            return std_report(args, &HashDiff::default(), Some(report), false);
        }
    };
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(e) => return refused(args.json, mode, vec![format!("can't find myself: {e}")]),
    };
    let mut child = Command::new(exe);
    if let Some(dir) = args.std_before {
        child.arg("--std-dir").arg(dir);
    }
    child.args(["hash", "--std", "--json"]);
    // Whatever the edited run was told, the child decides for itself.
    let output = match child.output() {
        Ok(output) => output,
        Err(e) => {
            return refused(
                args.json,
                mode,
                vec![format!("can't run the original: {e}")],
            );
        }
    };
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return refused(
            args.json,
            mode,
            vec![format!(
                "the library as it was doesn't load: {}",
                stderr.trim()
            )],
        );
    }
    let before: Option<Vec<DeclHash>> = serde_json::from_slice::<Value>(&output.stdout)
        .ok()
        .and_then(|v| {
            v.get("declarations")?
                .as_array()?
                .iter()
                .map(decl_from_json)
                .collect()
        });
    let Some(before) = before else {
        return refused(
            args.json,
            mode,
            vec!["can't read the original library's hashes".to_string()],
        );
    };
    let diff = declhash::compare(&before, &after, &promise(args));
    std_report(args, &diff, None, true)
}

fn std_report(
    args: &TrialArgs,
    diff: &HashDiff,
    load_error: Option<String>,
    loaded: bool,
) -> ExitCode {
    let clean = diff.is_empty() && load_error.is_none();
    if args.json {
        let changed: Vec<Value> = diff
            .changed
            .iter()
            .map(|c| {
                json!({
                    "name": c.name,
                    "kind": c.kind.word(),
                    "was": c.was.map(|h| h.hex()),
                    "now": c.now.map(|h| h.hex()),
                })
            })
            .collect();
        let diagnostics: Vec<Value> = load_error
            .iter()
            .map(|m| json!({ "severity": "error", "message": m }))
            .collect();
        print_json(json!({
            "ok": clean,
            "version": 1,
            "mode": "std",
            "promise": promise_name(&promise(args)),
            "status": if clean { "clean" } else { "problems" },
            "applied": false,
            "diagnostics": diagnostics,
            "changed": changed,
            "proofsChanged": diff.proofs_changed,
            "proofsOnly": diff.proofs_only,
            "added": diff.added,
            "removed": diff.removed,
            "reordered": diff.reordered,
            "refusals": [],
        }));
    } else {
        if let Some(report) = &load_error {
            println!("the edited library doesn't load:\n{report}");
        }
        for c in &diff.changed {
            println!("changed: {} {}", c.kind.word(), c.name);
        }
        for n in &diff.added {
            println!("added: {n}");
        }
        for n in &diff.removed {
            println!("removed: {n}");
        }
        if !diff.proofs_changed.is_empty() {
            println!(
                "{} proof(s) changed with the statement kept",
                diff.proofs_changed.len()
            );
        }
        for name in &diff.proofs_only {
            println!("only proofs changed in {name}");
        }
        if clean && loaded {
            println!("nothing found: every declaration is as promised");
        }
    }
    ExitCode::from(if clean { CLEAN } else { PROBLEMS })
}

/// Whether `name` is `under` or is declared under it.
fn is_under(name: &str, under: &str) -> bool {
    name.strip_prefix(under)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// Whether one of `names` asks for the declaration `name`. A name asks for
/// what is declared under it too, and may be a namespace, which has no
/// declaration of its own.
fn is_asked_for(names: &[String], name: &str) -> bool {
    names.iter().any(|asked| is_under(name, asked))
}

/// The declarations [`hash`] prints, and the names that nothing goes by.
struct Asked {
    declarations: Vec<DeclHash>,
    missing: Vec<String>,
}

impl Asked {
    /// What `names` ask for among `all`: everything, if there are none.
    fn among(mut all: Vec<DeclHash>, names: &[String]) -> Asked {
        let missing = (names.iter())
            .filter(|n| !all.iter().any(|d| is_under(&d.name, n)))
            .cloned()
            .collect();
        all.retain(|d| names.is_empty() || is_asked_for(names, &d.name));
        Asked {
            declarations: all,
            missing,
        }
    }
}

/// `hash --std NAME…`: loads the library files that declare something a name
/// asks for, and those they use. A name nothing goes by may be a file, as
/// `check --std` takes it (`Nat/Arith.sw`, `Std.Nat.Arith`): it asks for what
/// the file declares. A definition's equations are made when some file needs
/// them, so there may be fewer than with the whole library loaded.
fn library_hashes_of(names: &[String], cache: &CacheArgs) -> Result<Asked, ExitCode> {
    let mut session = new_session(false);
    use_cache(&mut session, cache, Path::new("."));
    let stack = session.elab.options.limits.stack;
    let index = stitchwort_elab::LibraryIndex::standard(stack).map_err(|e| {
        eprintln!("error: {e}");
        ExitCode::from(REFUSED)
    })?;
    let (mut under, mut missing) = (Vec::new(), Vec::new());
    let (mut whole_files, mut needed) = (BTreeSet::new(), BTreeSet::new());
    for name in names {
        let mut owners: BTreeSet<usize> = (index.names())
            .filter(|(key, _)| is_under(key, name))
            .map(|(_, file)| file)
            .collect();
        if owners.is_empty()
            && let Ok(files) = session.elab.library_files_named(name)
        {
            needed.extend(files.iter().copied());
            whole_files.extend(files);
            continue;
        }
        // Something generated for a declaration (`Std.f.%match1`), perhaps.
        owners.extend(index.owner_of_path(name));
        if owners.is_empty() {
            missing.push(name.clone());
        } else {
            under.push(name.clone());
            needed.extend(owners);
        }
    }
    // File 0 is the core, which every session has loaded.
    let paths: Vec<String> = (needed.into_iter().filter(|file| *file != 0))
        .map(|file| index.files[file].path.clone())
        .collect();
    if let Err(diagnostics) = session.elab.check_library_targets(&paths) {
        super::report(&session.sources, &diagnostics);
        super::discard(session);
        return Err(ExitCode::from(REFUSED));
    }
    let declarations = declhash::session_hashes_where(&session, (0, 0), |name| {
        is_asked_for(&under, name)
            || (!whole_files.is_empty()
                && (index.owner_of_path(name)).is_some_and(|file| whole_files.contains(&file)))
    });
    super::discard(session);
    let nothing_under = |name: &String| !declarations.iter().any(|d| is_under(&d.name, name));
    missing.extend(under.into_iter().filter(nothing_under));
    Ok(Asked {
        declarations,
        missing,
    })
}

/// The namespaces with everything `names` ask for: those a name is or is
/// above, else the one it is in. `None` for no names, or a project whose
/// namespaces can't be told: then all of it is checked, which says why. A
/// name in no namespace is left out: nothing in the project goes by it.
fn namespaces_asked_for(
    session: &mut Session,
    project: &super::Project,
    names: &[String],
) -> Option<Vec<String>> {
    if names.is_empty() {
        return None;
    }
    let files = project_sources(&project.files, &project.name, &mut session.sources).ok()?;
    let analysis = session.analyse_cached(&project.name, files);
    if !analysis.diagnostics.is_empty() {
        return None;
    }
    let all: Vec<&String> = analysis.namespaces.iter().map(|n| &n.name).collect();
    let mut asked = BTreeSet::new();
    for name in names {
        // What is declared under `A.B` is in `A.B` where that is a namespace,
        // never in `A` (`E-NAMESPACE-CLASH`).
        let own = (all.iter().filter(|n| is_under(name, n))).max_by_key(|n| n.len());
        let below = all.iter().filter(|n| is_under(n, name));
        asked.extend(below.chain(own).map(|n| n.to_string()));
    }
    Some(asked.into_iter().collect())
}

/// `hash`'s note where there is no project.
const LONE_FILE: &str = "`stitchwort hash` takes the names of a project's declarations, not a \
                         file: `stitchwort dev hashes hello.sw` prints the hashes of a single \
                         file's, and `stitchwort hash --std` the library's";

/// `hash NAME…` in a project, or all of it. Names are answered from their own
/// namespaces and what those use: a declaration's hash is the same however
/// much else is checked (`a_namespace_checked_alone_has_the_same_hashes`).
fn project_hashes(args: &HashArgs) -> Result<Asked, ExitCode> {
    // A project that doesn't check has no hashes to give: report its
    // errors as `check` does, and fail with its status. Checking first
    // also keeps the hash load (which loads the whole library) out of
    // the way of a project that won't get that far.
    let Some(project) = locate_project_or(args.project, LONE_FILE) else {
        return Err(ExitCode::FAILURE);
    };
    let mut session = new_session(false);
    use_cache(&mut session, args.cache, &project.dir);
    let asked = namespaces_asked_for(&mut session, &project, args.names);
    let (target, load_as) = match &asked {
        Some(namespaces) => (Target::Namespaces(namespaces.clone()), Load::Everything),
        None => (Target::Everything, Load::Diagnostics),
    };
    let loaded = session.load_project_for(&project.files, &project.name, &target, load_as);
    let (diagnostics, checked) = match loaded {
        Ok(loaded) => (std::mem::take(&mut session.warnings), Some(loaded.checked)),
        Err(diagnostics) => (diagnostics, None),
    };
    let goals = diagnostics.iter().any(|d| d.severity == Severity::Goal);
    let Some(checked) = checked.filter(|_| !goals) else {
        super::report(&session.sources, &diagnostics);
        super::report_goals(&session, &diagnostics);
        super::discard(session);
        return Err(super::exit(false));
    };
    if asked.is_some() {
        // The library is in the session too, and isn't the project's.
        let wanted = |name: &str| {
            is_asked_for(args.names, name) && checked.iter().any(|n| is_under(name, n))
        };
        let mut found = declhash::session_hashes_where(&session, (0, 0), wanted);
        super::discard(session);
        // Namespace by namespace, as for the whole project.
        found.sort_by_key(|d| {
            (checked.iter().enumerate())
                .filter(|(_, namespace)| is_under(&d.name, namespace))
                .max_by_key(|(_, namespace)| namespace.len())
                .map(|(place, _)| place)
        });
        return Ok(Asked::among(found, args.names));
    }
    super::discard(session);
    match load(Some(&project.dir), args.cache, LONE_FILE) {
        Ok((_, live)) => Ok(Asked::among(live.declaration_hashes(), args.names)),
        Err(messages) => {
            for m in &messages {
                eprintln!("error: {m}");
            }
            Err(ExitCode::from(REFUSED))
        }
    }
}

/// `stitchwort hash`: the content hashes of declarations.
pub(super) fn hash(args: &HashArgs) -> ExitCode {
    let mut warnings: Option<Vec<declhash::LocatedWarning>> = None;
    let broken = |report: String| {
        eprintln!("error: the library doesn't load:\n{report}");
        ExitCode::from(REFUSED)
    };
    let asked = if !args.std {
        project_hashes(args)
    } else if args.warnings {
        (declhash::library_hashes_and_warnings(STACK, None).map_err(broken)).map(|library| {
            let (all, found) = (library.declarations, library.warnings);
            warnings = Some(found);
            Asked::among(all, args.names)
        })
    } else if args.names.is_empty() {
        (declhash::library_hashes(STACK).map_err(broken)).map(|all| Asked::among(all, &[]))
    } else {
        library_hashes_of(args.names, args.cache)
    };
    let Asked {
        declarations: shown,
        missing,
    } = match asked {
        Ok(asked) => asked,
        Err(code) => return code,
    };
    if args.json {
        let mut out = json!({
            "ok": missing.is_empty(),
            "version": 1,
            "declarations": shown.iter().map(|d| decl_json(d, args.uses)).collect::<Vec<_>>(),
            "missing": missing,
        });
        if let Some(warnings) = &warnings {
            out["warnings"] = json!(
                warnings
                    .iter()
                    .map(|w| json!({
                        "file": w.file,
                        "line": w.line,
                        "code": w.code,
                        "message": w.message,
                    }))
                    .collect::<Vec<_>>()
            );
        }
        print_json(out);
    } else {
        for d in &shown {
            println!(
                "{} {} {} {}{}",
                declhash::show(d.hash),
                declhash::show(d.type_hash),
                d.kind.word(),
                d.name,
                if d.ran_out { " (ran out)" } else { "" }
            );
        }
        for n in &missing {
            eprintln!("error: no declaration or namespace `{n}`");
        }
    }
    ExitCode::from(if missing.is_empty() { CLEAN } else { PROBLEMS })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// SW-4770: a dumped list is the "before" of a later `trial-edits`, so a
    /// declaration whose hashes ran out must read back as one that did, or
    /// `None == None` against the same on the other side reads as kept.
    #[test]
    fn a_dumped_declaration_whose_hashes_ran_out_is_not_kept() {
        let ran_out = DeclHash {
            kind: DeclKind::Def,
            name: "Std.f".to_string(),
            hash: None,
            type_hash: None,
            proofless: None,
            ran_out: true,
            uses: Vec::new(),
            statement_uses: Vec::new(),
        };
        let read = decl_from_json(&decl_json(&ran_out, false)).expect("reads back");
        assert!(read.ran_out, "{read:?}");
        let promise = Promise::SameMeaning {
            renames: BTreeMap::new(),
        };
        let diff = declhash::compare(&[read], &[ran_out], &promise);
        assert_eq!(diff.changed.len(), 1, "{diff:?}");
    }
}
