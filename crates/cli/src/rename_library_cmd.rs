//! `stitchwort dev rename-library OLD NEW…` (SW-5145): renames declarations of
//! the standard library in the library's own files and in what uses it in this
//! repository. For the library's maintainers: `stitchwort rename` and the
//! editor refuse a library's name, since the compiler's sources and the
//! registry name library declarations too (docs/proposals/refactoring.md §4).
//! What this can't edit it lists instead.
//!
//! The edits are the user's rename's ([`rename::plan_rename`]), planned over
//! the library and the programs as one project ([`rename::as_program_files`]).
//! A process reads the library once, so two compare the repository before and
//! after: this one, and a child that reads an edited copy of the library and
//! is given the programs' edited texts. Nothing may have a new error or
//! warning, and every declaration must hash as it did, but for the renamed
//! name ([`Promise::reversed`]).
//!
//! Several functions and theorems are renamed as one (`OLD NEW OLD NEW`): most of
//! the time goes on checking the library before and after.
//!
//! Only the programs that write a word of the rename, old or new, are read and
//! compared: in the others no name can mean another thing.
//!
//! Exit status: 0 renamed (or would be, with `--dry-run`); 1 problems found
//! and 2 refused, nothing written.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::rc::Rc;

use serde_json::{Value, json};
use stitchwort_driver::declhash::{self, DeclHash};
use stitchwort_driver::driver::Session;
use stitchwort_driver::live::{
    Answers, Edit, FileAnswers, LiveFile, LiveProject, Place, Progress, Promise, Scope,
    answers_from, apply_edits,
};
use stitchwort_driver::nav::index_data;
use stitchwort_driver::rename::{self, RenamePlan, Target};
use stitchwort_syntax::ast::Import;
use stitchwort_syntax::{FileId, Severity, docs};

use super::{CacheArgs, DiskFiles, STACK, sweep_cmd, trial_cmd};

pub(super) struct Args<'a> {
    /// Each declaration's full name, then its new one.
    pub names: &'a [String],
    pub dry_run: bool,
    /// The repository: the folder with `crates/elab/src/std`.
    pub root: Option<&'a Path>,
    /// In the child: the programs' edited texts, a JSON object by path.
    pub after: Option<&'a Path>,
}

const STD: &str = "crates/elab/src/std";

/// The folders whose programs are edited. Others keep programs of the time
/// they were written, or are read by the compiler's tests.
const PROGRAMS: [&str; 10] = [
    "advent-of-types/",
    "aoc/",
    "apps/",
    "book/",
    "docs/guide/",
    "docs/syntax-crib/",
    "examples/",
    "games/",
    "sf/",
    "tools/",
];

/// Where the apps and programs of reviews are, which must go on checking
/// (`task check:trials`), among what is only history.
const REVIEWS: &str = "docs/reviews/";

/// Whether the file `path` is of a program that is edited. A review's probes are
/// not: they show what a compiler did when they were written.
fn is_program(path: &str) -> bool {
    PROGRAMS.iter().any(|folder| path.starts_with(folder))
        || path.strip_prefix(REVIEWS).is_some_and(|path| {
            (path.ends_with(".sw"))
                && !(path.split('/')).any(|part| part == "probes" || part.ends_with("-probes"))
        })
}

/// Where a name is only history, but in a program ([`is_program`]).
const HISTORY: [&str; 6] = [
    "board/",
    "docs/agent-feedback/",
    "docs/performance/",
    "docs/proposals/",
    REVIEWS,
    "docs/worklog/",
];

impl Args<'_> {
    fn renames(&self) -> impl Iterator<Item = (&str, &str)> {
        let (pairs, _) = self.names.as_chunks::<2>();
        pairs.iter().map(|[old, new]| (old.as_str(), new.as_str()))
    }
}

pub(super) fn run(args: &Args) -> ExitCode {
    let done = match args.after {
        Some(overlay) => after(args, overlay).map(|()| ExitCode::SUCCESS),
        None => rename(args),
    };
    done.unwrap_or_else(|why| {
        eprintln!("error: {why}");
        if args.after.is_none() {
            eprintln!("nothing was written");
        }
        ExitCode::from(2)
    })
}

/// The programs that write a word of the rename.
#[derive(Default)]
struct Programs {
    /// By project folder: its files.
    projects: BTreeMap<String, Vec<String>>,
    /// Files outside any project.
    files: Vec<String>,
}

/// The repository's files at the paths git tracks, as text.
struct Repository {
    root: PathBuf,
    /// Every tracked path.
    tracked: Vec<String>,
}

impl Repository {
    fn at(root: Option<&Path>) -> Result<Repository, String> {
        let root = match root {
            Some(root) => root.to_path_buf(),
            None => (sweep_cmd::default_std_root())
                .and_then(|std| Some(std.ancestors().nth(4)?.to_path_buf()))
                .ok_or(format!("no `{STD}` in this folder or above: give --root"))?,
        };
        let root = (root.canonicalize()).map_err(|e| format!("{}: {e}", root.display()))?;
        let read = stitchwort_elab::std_text().dir.as_ref();
        let read = read.and_then(|dir| dir.canonicalize().ok());
        if read.as_ref() != Some(&root.join(STD)) {
            return Err(format!(
                "this process reads another library: give `--std-dir {}` before `dev`",
                root.join(STD).display()
            ));
        }
        let listed = Command::new("git")
            .args(["ls-files", "-z"])
            .current_dir(&root)
            .output()
            .map_err(|e| format!("can't run git: {e}"))?;
        if !listed.status.success() {
            return Err(String::from_utf8_lossy(&listed.stderr).trim().to_string());
        }
        let tracked = (String::from_utf8_lossy(&listed.stdout).split('\0'))
            .filter(|path| !path.is_empty())
            .map(str::to_string)
            .collect();
        Ok(Repository { root, tracked })
    }

    fn read(&self, path: &str) -> Option<String> {
        std::fs::read_to_string(self.root.join(path)).ok()
    }

    /// The tracked `.sw` files that are `wanted` and write one of `words`.
    fn writing(&self, wanted: &dyn Fn(&str) -> bool, words: &BTreeSet<String>) -> Vec<String> {
        (self.tracked.iter())
            .filter(|path| path.ends_with(".sw"))
            .filter(|path| wanted(path))
            .filter(|path| {
                (self.read(path)).is_some_and(|text| words.iter().any(|w| writes_word(&text, w)))
            })
            .cloned()
            .collect()
    }

    fn programs(&self, words: &BTreeSet<String>) -> Programs {
        let folders: Vec<&str> = (self.tracked.iter())
            .filter_map(|path| path.strip_suffix("/stitchwort.yaml"))
            .collect();
        let mut programs = Programs::default();
        for path in self.writing(&is_program, words) {
            let project = (folders.iter())
                .filter(|folder| under(&path, folder).is_some())
                .max_by_key(|folder| folder.len());
            match project {
                Some(folder) => (programs.projects.entry(folder.to_string()))
                    .or_default()
                    .push(path),
                None => programs.files.push(path),
            }
        }
        programs
    }
}

/// `path` within `folder`.
fn under<'a>(path: &'a str, folder: &str) -> Option<&'a str> {
    path.strip_prefix(folder)?.strip_prefix('/')
}

fn in_a_name(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'')
}

/// The columns (in bytes) where `line` writes `word`, not as a part of a
/// longer name.
fn words_in<'a>(line: &'a str, word: &'a str) -> impl Iterator<Item = usize> + 'a {
    line.match_indices(word).map(|(at, _)| at).filter(|&at| {
        !line[..at].ends_with(in_a_name) && !line[at + word.len()..].starts_with(in_a_name)
    })
}

/// A full name's last part.
fn last(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn writes_word(text: &str, word: &str) -> bool {
    words_in(text, word).next().is_some()
}

/// The words a program could write the renamed name with, before or after: a
/// constructor's equations are named after it in lower case.
fn words_of<'a>(names: impl IntoIterator<Item = &'a str>) -> BTreeSet<String> {
    (names.into_iter())
        .flat_map(|name| {
            let lower: String = (name.chars().take(1).flat_map(char::to_lowercase))
                .chain(name.chars().skip(1))
                .collect();
            [name.to_string(), lower]
        })
        .collect()
}

/// An error or warning: its file, line, code and message.
type Said = (String, u32, String, String);

/// What is compared of it: not its message, which may name the renamed
/// declaration.
fn compared((path, line, code, _): &Said) -> (&str, u32, &str) {
    (path, *line, code)
}

/// What the comparison reads of one project, or of one file on its own.
struct Checked {
    declarations: Vec<DeclHash>,
    said: Vec<Said>,
}

/// Which hashes to take, and from where.
struct Reading<'a> {
    repository: &'a Repository,
    /// The texts to read in place of the disk's, by path.
    edited: &'a BTreeMap<String, String>,
    /// Before a rename of a name that is hashed: the promise back.
    reversed: Option<&'a Promise>,
    /// The names that renamed abilities sort by in a row, by their own
    /// (`Options::row_names`).
    row_names: &'a BTreeMap<String, String>,
}

impl Reading<'_> {
    fn text(&self, path: &str) -> Option<String> {
        (self.edited.get(path).cloned()).or_else(|| self.repository.read(path))
    }

    fn cache(&self) -> CacheArgs {
        CacheArgs {
            no_cache: false,
            // A theorem from the cache has the hash it was given there, not
            // one with other names.
            no_project_cache: self.reversed.is_some_and(|p| p.renaming().is_some()),
            cache_dir: None,
        }
    }

    /// The part of the project `folder` that `files` are in.
    fn project(&self, folder: &str, files: &[String]) -> Result<LiveProject, String> {
        let dir = self.repository.root.join(folder);
        let (_, mut live) = trial_cmd::open(Some(&dir), &self.cache(), super::PROJECT_ONLY)
            .map_err(|why| format!("{folder}: {}", why.join("; ")))?;
        live.session.elab.options.row_names = self.row_names.clone();
        for (path, text) in self.edited {
            if let Some(path) = under(path, folder) {
                live.set_text(path, Some(text.clone()));
            }
        }
        live.skip_library_answers();
        live.set_scope(Some(Scope {
            namespaces: BTreeSet::new(),
            files: (files.iter())
                .filter_map(|path| under(path, folder))
                .map(str::to_string)
                .collect(),
        }));
        while let Progress::Checked { .. } = live.step().map_err(|_| "cancelled")? {}
        Ok(live)
    }

    fn checked_project(&self, live: &LiveProject, folder: &str, answers: &Answers) -> Checked {
        let renaming = self.reversed.and_then(Promise::renaming);
        Checked {
            declarations: live.declaration_hashes_renamed(renaming.as_ref()),
            said: said(answers, &|path| format!("{folder}/{path}")),
        }
    }

    /// What is found of each project and file, by its folder or path.
    fn programs(&self, programs: &Programs) -> Result<BTreeMap<String, Checked>, String> {
        let mut found = BTreeMap::new();
        for (folder, files) in &programs.projects {
            let mut live = self.project(folder, files)?;
            let answers = live.answers();
            let checked = self.checked_project(&live, folder, &answers);
            found.insert(folder.clone(), checked);
        }
        self.files(&programs.files, &mut |path, _, checked| {
            found.insert(path.to_string(), checked);
        })?;
        Ok(found)
    }

    /// Checks each file of `files` alone, and hands on what was found of it.
    fn files(
        &self,
        files: &[String],
        found: &mut dyn FnMut(&str, Answers, Checked),
    ) -> Result<(), String> {
        let cache = self.cache();
        let mut session = super::new_live_session(&self.repository.root);
        session.elab.options.row_names = self.row_names.clone();
        super::use_cache(&mut session, &cache, &self.repository.root);
        let base = session.mark();
        for path in files {
            let text = self.text(path).ok_or(format!("can't read {path}"))?;
            let full = self.repository.root.join(path);
            let root = full.parent().unwrap_or(&self.repository.root).to_path_buf();
            let name = full.file_name().unwrap_or_default().to_string_lossy();
            let include = Some((Rc::new(DiskFiles { root }) as Rc<_>, name.into_owned()));
            let first = {
                let g = session.elab.ev();
                (g.env.datas().len(), g.env.defs().len())
            };
            let mut live = LiveFile::new(session, path, text, include);
            live.step().map_err(|_| "cancelled")?;
            let answers = live.answers();
            let renaming = self.reversed.and_then(Promise::renaming);
            // A library file loaded for this one is in the session too.
            let own = |name: &str| !live.session.elab.library_declares(declhash::owner(name));
            let checked = Checked {
                declarations: declhash::session_hashes_renamed(
                    &live.session,
                    first,
                    own,
                    renaming.as_ref(),
                ),
                said: said(&answers, &str::to_string),
            };
            found(path, answers, checked);
            session = live.session;
            session.rewind(&base);
        }
        Ok(())
    }
}

fn said(answers: &Answers, path_of: &dyn Fn(&str) -> String) -> Vec<Said> {
    let of = |at: &Place, file: &FileAnswers| -> Vec<Said> {
        let Place::Program(path) = at else {
            return Vec::new();
        };
        (file.diagnostics.iter())
            .filter(|d| matches!(d.severity, Severity::Error | Severity::Warning))
            .map(|d| {
                let (line, code) = (d.range[0] + 1, d.code.to_string());
                (path_of(path), line, code, d.message.clone())
            })
            .collect()
    };
    let mut all: Vec<Said> = answers.iter().flat_map(|(at, file)| of(at, file)).collect();
    all.sort();
    all
}

/// What is said now and wasn't, each as often as it is new.
fn newly_said(before: &[Said], now: &[Said]) -> Vec<Said> {
    let mut left = before.to_vec();
    (now.iter())
        .filter(
            |one| match left.iter().position(|was| compared(was) == compared(one)) {
                Some(at) => {
                    left.swap_remove(at);
                    false
                }
                None => true,
            },
        )
        .cloned()
        .collect()
}

/// The library's hashes and warnings, loaded from source, and whether the names
/// of `reversed` are in some hash.
fn checked_library(reversed: Option<&Promise>) -> Result<(Checked, bool), String> {
    let renaming = reversed.and_then(Promise::renaming);
    let library = declhash::library_hashes_and_warnings(STACK, renaming.as_ref())?;
    let checked = Checked {
        declarations: library.declarations,
        said: (library.warnings.into_iter())
            .map(|w| (w.file, w.line, w.code, w.message))
            .collect(),
    };
    Ok((checked, library.names_move))
}

fn to_json(checked: &Checked) -> Value {
    let declarations: Vec<Value> = (checked.declarations.iter())
        .map(|d| trial_cmd::decl_json(d, false))
        .collect();
    json!({ "declarations": declarations, "said": checked.said })
}

fn from_json(value: &Value) -> Option<Checked> {
    let declarations = value.get("declarations")?.as_array()?.iter();
    Some(Checked {
        declarations: declarations
            .map(trial_cmd::decl_from_json)
            .collect::<Option<_>>()?,
        said: serde_json::from_value(value.get("said")?.clone()).ok()?,
    })
}

/// The child: checks the edited library, which this process reads, and the
/// programs with their edited texts, and prints what it found of each.
fn after(args: &Args, overlay: &Path) -> Result<(), String> {
    let read =
        |path: &Path| std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    let asked: Value = serde_json::from_str(&read(overlay)?).map_err(|e| e.to_string())?;
    let part = |key: &str| asked.get(key).cloned().unwrap_or_default();
    let malformed = |e: serde_json::Error| e.to_string();
    let edited = serde_json::from_value(part("edited")).map_err(malformed)?;
    let projects: BTreeMap<String, Vec<String>> =
        serde_json::from_value(part("projects")).map_err(malformed)?;
    let files: Vec<String> = serde_json::from_value(part("files")).map_err(malformed)?;
    let repository = Repository {
        root: args.root.ok_or("no --root")?.to_path_buf(),
        tracked: Vec::new(),
    };
    let row_names: BTreeMap<String, String> =
        serde_json::from_value(part("row_names")).map_err(malformed)?;
    let programs = Programs { projects, files };
    let as_named = BTreeMap::new();
    let mut reading = Reading {
        repository: &repository,
        edited: &edited,
        reversed: None,
        row_names: &as_named,
    };
    let mut found = BTreeMap::from([("std".to_string(), checked_library(None)?.0)]);
    found.extend(reading.programs(&programs)?);
    if !row_names.is_empty() {
        // A row's order is in the hashes, and is in part by name: they are
        // compared with the ability where it was.
        reading.row_names = &row_names;
        let mut sorted = reading.programs(&programs)?;
        let declarations = declhash::library_hashes_with_rows(STACK, &row_names)?;
        let said = Vec::new();
        sorted.insert("std".to_string(), Checked { declarations, said });
        for (name, checked) in &mut found {
            if let Some(sorted) = sorted.remove(name) {
                checked.declarations = sorted.declarations;
            }
        }
    }
    let found = (found.iter()).map(|(name, checked)| (name.clone(), to_json(checked)));
    println!("{}", Value::Object(found.collect()));
    Ok(())
}

/// The answers about a program's own files, by their paths in the repository.
fn of_programs(mut answers: Answers, folder: Option<&str>) -> Answers {
    answers.retain(|at, _| matches!(at, Place::Program(_)));
    in_repository(answers, folder)
}

fn in_repository(answers: Answers, folder: Option<&str>) -> Answers {
    rename::as_program_files(answers, &|at| match (at, folder) {
        (Place::Library(path), _) => format!("{STD}/{path}"),
        (Place::Program(path), Some(folder)) => format!("{folder}/{path}"),
        (Place::Program(path), None) => path.clone(),
    })
}

/// The library's files `files`, and those they need, as the editor knows them.
fn library_answers(
    repository: &Repository,
    files: &[String],
) -> Result<(Session, Answers), String> {
    let files: Vec<String> = (files.iter())
        .filter_map(|path| under(path, STD))
        // The core is loaded with every session.
        .filter(|path| !path.starts_with("core/"))
        .map(str::to_string)
        .collect();
    let mut session = super::new_session(true);
    let cache = CacheArgs {
        no_cache: false,
        no_project_cache: false,
        cache_dir: None,
    };
    super::use_cache(&mut session, &cache, &repository.root);
    if let Err(diagnostics) = session.elab.check_library_targets(&files) {
        super::report(&session.sources, &diagnostics);
        return Err("the library doesn't check".to_string());
    }
    let index = index_data(&session, "", &[]);
    let answers = answers_from(&index, &BTreeSet::new(), "");
    Ok((session, answers))
}

fn rename(args: &Args) -> Result<ExitCode, String> {
    let repository = Repository::at(args.root)?;
    if !args.names.len().is_multiple_of(2) {
        return Err("give each declaration's full name, then its new one".to_string());
    }
    let words = words_of((args.renames()).flat_map(|(old, new)| [last(old), new]));
    let programs = repository.programs(&words);
    let count = programs.files.len() + programs.projects.values().map(Vec::len).sum::<usize>();
    eprintln!("note: reading the library and {count} files that write one of the names");

    let library = repository.writing(&|path| under(path, STD).is_some(), &words);
    let (session, answers) = library_answers(&repository, &library)?;
    let mut answers = in_repository(answers, None);
    let unedited = BTreeMap::new();
    let as_named = BTreeMap::new();
    let as_is = Reading {
        repository: &repository,
        edited: &unedited,
        reversed: None,
        row_names: &as_named,
    };
    for (folder, files) in &programs.projects {
        let found = as_is.project(folder, files)?.answers();
        answers.extend(of_programs(found, Some(folder)));
    }
    as_is.files(&programs.files, &mut |_, found, _| {
        answers.extend(of_programs(found, None));
    })?;

    let texts: BTreeMap<String, String> = (library.into_iter())
        .filter_map(|path| Some((path.clone(), repository.read(&path)?)))
        .collect();
    rename::outline_library(&mut answers, &texts, STACK);

    let plans = (args.renames())
        .map(|(old, new)| plan(&answers, &repository, old, new))
        .collect::<Result<Vec<_>, _>>()?;
    let all = Renames::of(&plans)?;
    let edited = apply_edits(&all.edits, &|path| repository.read(path))
        .map_err(|why| why.describe("the rename"))?;
    for plan in &plans {
        let places = edits_by_file(plan);
        println!(
            "`{}` to `{}`: {} places in {} files",
            plan.name,
            plan.new,
            plan.edits.len(),
            places.len()
        );
        for (path, places) in places {
            println!("  {path} ({places})");
        }
    }

    // Told here, since the check of the library takes minutes (SW-9439).
    let lost: Vec<String> = (texts.iter())
        .flat_map(|(path, before)| {
            let after = edited.get(path).unwrap_or(before);
            lost_links(&session, &all.promise, path, before, after)
        })
        .collect();
    if !lost.is_empty() {
        println!("\nproblems:");
        lost.iter().for_each(|link| println!("  {link}"));
        println!("\nnothing was written");
        return Ok(ExitCode::FAILURE);
    }
    drop(session);

    eprintln!("note: checking the library and the files, before and after");
    let problems = compare(&repository, &programs, &all, &edited, args)?;
    let written = problems.is_empty() && !args.dry_run;
    if written {
        for (path, text) in &edited {
            std::fs::write(repository.root.join(path), text)
                .map_err(|e| format!("can't write {path}: {e}"))?;
        }
    }
    for plan in &plans {
        for note in &plan.notes {
            println!("note: {note}");
        }
        print_left(&repository, &edited, plan);
    }
    if !problems.is_empty() {
        println!("\nproblems:");
        for problem in &problems {
            println!("  {problem}");
        }
    }
    println!(
        "\n{}",
        match (problems.is_empty(), written) {
            (true, true) => "renamed: no new error or warning, and every hash is what it was",
            (true, false) => "nothing was written (--dry-run): the rename would be clean",
            (false, _) => "nothing was written",
        }
    );
    Ok(ExitCode::from(u8::from(!problems.is_empty())))
}

/// What the renames change, as one.
struct Renames {
    edits: Vec<Edit>,
    promise: Promise,
    /// As [`Reading::row_names`], for a renamed ability.
    row_names: BTreeMap<String, String>,
}

impl Renames {
    fn of(plans: &[RenamePlan]) -> Result<Renames, String> {
        if let [plan] = plans {
            let sorted_as = (plan.promise.renamed(&plan.name), plan.name.clone());
            return Ok(Renames {
                edits: plan.edits.clone(),
                promise: plan.promise.clone(),
                row_names: (plan.kind == "ability")
                    .then_some(sorted_as)
                    .into_iter()
                    .collect(),
            });
        }
        let mut edits = Vec::new();
        let mut all = BTreeMap::new();
        for plan in plans {
            let Promise::SameMeaning { renames } = &plan.promise else {
                return Err(format!(
                    "`{}` is a {}: only functions and theorems are renamed together, so \
                     rename it alone",
                    plan.name, plan.kind
                ));
            };
            edits.extend(plan.edits.iter().cloned());
            all.extend(renames.clone());
        }
        Ok(Renames {
            edits,
            promise: Promise::SameMeaning { renames: all },
            row_names: BTreeMap::new(),
        })
    }
}

fn plan(
    answers: &Answers,
    repository: &Repository,
    old: &str,
    new: &str,
) -> Result<RenamePlan, String> {
    let target = Target::Name(old.to_string());
    let plan = rename::plan_rename(answers, &|path| repository.read(path), &target, new)
        .map_err(|why| why.describe())?;
    if !matches!(&plan.place, Place::Program(path) if path.starts_with(STD)) {
        return Err(format!("`{}` isn't the library's", plan.name));
    }
    if plan.kind == "namespace" {
        return Err(format!(
            "`{}` is a namespace: only a declaration is renamed here",
            plan.name
        ));
    }
    if !plan.caveats.is_empty() {
        let caveats = plan.caveats.iter().map(rename::Caveat::describe);
        return Err(caveats.collect::<Vec<_>>().join("\n  "));
    }
    Ok(plan)
}

/// The doc links of the library's file `path` that name something before the
/// rename, in the text `before`, and surely nothing after it, in `after`: each
/// in a line. `session` has the library as it is. One that isn't sure is left
/// to the check of the edited library.
fn lost_links(
    session: &Session,
    promise: &Promise,
    path: &str,
    before: &str,
    after: &str,
) -> Vec<String> {
    let (Promise::SameMeaning { renames } | Promise::SameMeaningRenamed { renames, .. }) = promise
    else {
        return Vec::new();
    };
    let namespace = Some("Std");
    let file = FileId::SCRATCH;
    let imports = |text: &str| docs::file_imports(file, text, STACK);
    let named =
        |link: &str, imports: &[Import]| (session.elab).doc_link_target(link, namespace, imports);
    let renamed = |key: &str| {
        (renames.keys()).any(|old| {
            (key.strip_prefix(old.as_str()))
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        })
    };
    let new = words_of(renames.values().map(|new| last(new)));
    let (was, is) = (imports(before), imports(after));
    let mut dead: BTreeSet<String> = (docs::links(file, before).into_iter())
        .filter(|link| named(&link.name, &was).is_none())
        .map(|link| link.name)
        .collect();
    let mut lost = Vec::new();
    for link in docs::links(file, after) {
        let stands = link.name.split('.').any(|part| new.contains(part))
            || named(&link.name, &is).is_some_and(|key| !renamed(&key))
            || (docs::link_candidates_with_imports(&link.name, namespace, &is).iter())
                .any(|key| !renamed(key) && named(key, &[]).is_some_and(|key| !renamed(&key)));
        if stands || !dead.insert(link.name.clone()) {
            continue;
        }
        let line = after[..link.span.start as usize].matches('\n').count() + 1;
        lost.push(format!(
            "{path}:{line}: the doc link `{}` would name nothing, in {}",
            link.name,
            doc_of(after, link.span.start as usize)
        ));
    }
    lost
}

/// Whose doc the comment at the byte `at` of `text` is: the first words of the
/// line after it.
fn doc_of(text: &str, at: usize) -> String {
    let below = (text[at..].lines().skip(1)).find(|line| {
        let line = line.trim_start();
        !line.starts_with("--") && !line.starts_with("@[")
    });
    match below.map(str::trim).filter(|line| !line.is_empty()) {
        Some(line) => {
            let words: Vec<&str> = line.split_whitespace().take(2).collect();
            format!("the doc of `{}`", words.join(" ").trim_end_matches(':'))
        }
        None => "a comment of the file".to_string(),
    }
}

fn edits_by_file(plan: &RenamePlan) -> BTreeMap<&str, usize> {
    let mut files = BTreeMap::new();
    for edit in &plan.edits {
        if let Place::Program(path) = &edit.place {
            *files.entry(path.as_str()).or_default() += 1;
        }
    }
    files
}

/// A folder that goes when this does.
struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What the edits would break, each in a line.
fn compare(
    repository: &Repository,
    programs: &Programs,
    plan: &Renames,
    edited: &BTreeMap<String, String>,
    args: &Args,
) -> Result<Vec<String>, String> {
    let scratch = std::env::temp_dir().join(format!("stitchwort-rename-{}", std::process::id()));
    let scratch = Scratch(scratch);
    let failed = |e: std::io::Error| format!("{}: {e}", scratch.0.display());
    let std = scratch.0.join("std");
    sweep_cmd::copy_dir(&repository.root.join(STD), &std).map_err(failed)?;
    let mut overlay = BTreeMap::new();
    for (path, text) in edited {
        match under(path, STD) {
            Some(path) => std::fs::write(std.join(path), text).map_err(failed)?,
            None => {
                overlay.insert(path, text);
            }
        }
    }
    let asked = scratch.0.join("after.json");
    let request = json!({
        "edited": overlay,
        "projects": programs.projects,
        "files": programs.files,
        "row_names": plan.row_names,
    });
    std::fs::write(&asked, request.to_string()).map_err(failed)?;
    let exe = std::env::current_exe().map_err(|e| format!("can't find myself: {e}"))?;
    // Not both checks at once: each holds the whole library (about 2 GB).
    let output = (Command::new(exe).arg("--std-dir").arg(&std))
        .args(["dev", "rename-library"])
        .args(args.names)
        .arg("--root")
        .arg(&repository.root)
        .arg("--after")
        .arg(&asked)
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .output()
        .map_err(|e| format!("can't run the check after: {e}"))?;
    if !output.status.success() {
        return Ok(vec![
            "the edited library doesn't check: its errors are above".to_string(),
        ]);
    }
    let before = before(repository, programs, &plan.promise.reversed())?;
    let after: BTreeMap<String, Value> =
        serde_json::from_slice(&output.stdout).map_err(|e| format!("the check after: {e}"))?;

    let mut problems = Vec::new();
    for (name, before) in &before {
        let after = (after.get(name).and_then(from_json))
            .ok_or(format!("the check after says nothing of {name}"))?;
        for (path, line, code, message) in newly_said(&before.said, &after.said) {
            problems.push(format!("{path}:{line}: a new {code}: {message}"));
        }
        let diff = declhash::compare(&before.declarations, &after.declarations, &plan.promise);
        for change in &diff.changed {
            problems.push(match change.undecided {
                true => format!("{name}: hashing `{}` ran out", change.name),
                false => format!("{name}: `{}` would mean something else", change.name),
            });
        }
        let gone = diff.removed.iter().map(|d| (d, "would be gone"));
        for (declaration, what) in gone.chain(diff.added.iter().map(|d| (d, "would be new"))) {
            problems.push(format!("{name}: `{declaration}` {what}"));
        }
    }
    Ok(problems)
}

/// Everything compared, by the project's folder or the file's path, as it is.
fn before(
    repository: &Repository,
    programs: &Programs,
    reversed: &Promise,
) -> Result<BTreeMap<String, Checked>, String> {
    let (library, names_move) = checked_library(Some(reversed))?;
    // Where the name is in no hash, the programs are read from their caches.
    let hashed = names_move || !matches!(reversed, Promise::SameMeaning { .. });
    let unedited = BTreeMap::new();
    let reading = Reading {
        repository,
        edited: &unedited,
        reversed: hashed.then_some(reversed),
        row_names: &BTreeMap::new(),
    };
    let mut found = reading.programs(programs)?;
    found.insert("std".to_string(), library);
    Ok(found)
}

/// Lists where the old name is still written: with its owner (`Int.signCases`),
/// each place; alone, how often in each file, since it may be another name.
/// A snapshot is recorded again, not edited, so it is a file to name.
fn print_left(repository: &Repository, edited: &BTreeMap<String, String>, plan: &RenamePlan) {
    let mut parts = plan.name.rsplit('.');
    let (old, owner) = (parts.next().unwrap_or_default(), parts.next());
    let mut named = Vec::new();
    let mut alone = Vec::new();
    let mut snapshots = Vec::new();
    for path in &repository.tracked {
        if HISTORY.iter().any(|folder| path.starts_with(folder)) && !is_program(path) {
            continue;
        }
        let Some(text) = (edited.get(path).cloned()).or_else(|| repository.read(path)) else {
            continue;
        };
        if path.ends_with(".snap") {
            if writes_word(&text, old) {
                snapshots.push(path);
            }
            continue;
        }
        let mut others = 0;
        for (i, line) in text.lines().enumerate() {
            for at in words_in(line, old) {
                match owner {
                    Some(owner) if is_named(&line[..at], owner) => {
                        named.push(format!("{path}:{}: {}", i + 1, excerpt(line, at)));
                    }
                    _ => others += 1,
                }
            }
        }
        if others > 0 {
            alone.push(format!("{path} ({others})"));
        }
    }
    if !named.is_empty() {
        println!("\n`{}` is left to rename by hand:", plan.name);
        named.iter().for_each(|place| println!("  {place}"));
    }
    if !snapshots.is_empty() {
        println!("\nsnapshots to record again:");
        snapshots.iter().for_each(|path| println!("  {path}"));
    }
    if !alone.is_empty() {
        println!("\n`{old}` is also written in these, perhaps as another name:");
        alone.iter().for_each(|place| println!("  {place}"));
    }
}

/// Whether `before`, the text before a name, ends with its owner and a dot.
fn is_named(before: &str, owner: &str) -> bool {
    (before.strip_suffix('.'))
        .and_then(|before| before.strip_suffix(owner))
        .is_some_and(|before| !before.ends_with(in_a_name))
}

/// Some of `line` round the byte `at`.
fn excerpt(line: &str, at: usize) -> String {
    let start = line[..at]
        .char_indices()
        .rev()
        .nth(39)
        .map_or(0, |(i, _)| i);
    let shown: String = line[start..].chars().take(100).collect();
    shown.trim().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_word_is_a_whole_name() {
        let found: Vec<usize> =
            words_in("dedup xs.dedup dedup' dedupBy (dedup)", "dedup").collect();
        assert_eq!(found, [0, 9, 31]);
        assert!(is_named("see `Std.List.", "List"));
        assert!(!is_named("see `MyList.", "List"));
        assert!(!is_named("xs.", "List"));
    }

    #[test]
    fn a_review_s_app_is_edited_and_its_probes_are_not() {
        assert!(is_program(
            "docs/reviews/library-loans/src/Village/Rules.sw"
        ));
        assert!(is_program("docs/reviews/service-newcomer-trial/rooms.sw"));
        assert!(!is_program("docs/reviews/SW-5215-probes/a.sw"));
        assert!(!is_program("docs/reviews/library-loans.md"));
        assert!(!is_program("docs/proposals/a.sw"));
    }

    #[test]
    fn a_constructor_is_also_written_in_lower_case() {
        let words: Vec<String> = words_of(["Planned", "due"]).into_iter().collect();
        assert_eq!(words, ["Planned", "due", "planned"]);
    }

    /// Told before the check of the library, which takes minutes, with the link and
    /// whose doc it is in (SW-9439).
    #[test]
    fn a_link_that_a_rename_leaves_with_nothing_is_named() {
        let session = Session::for_stack(STACK);
        let text = "--| As [`List.headOr`], not [`List.nope`].\ndef f: Nat := 1\n\n\
                    --| See [`Iff.refl`],\n--| [`List.headOr`] and [`List.firstOr`].\n\
                    @[simp]\ntheorem List.g: 1 = 1 := Refl\n";
        let renames = [(
            "Std.List.headOr".to_string(),
            "Std.List.firstOr".to_string(),
        )];
        let promise = Promise::SameMeaning {
            renames: renames.into(),
        };
        let lost = |after: &str| lost_links(&session, &promise, "a.sw", text, after);
        // Left as it was, it names nothing. What named nothing before isn't new,
        // and the new name is there.
        assert_eq!(
            lost(text),
            ["a.sw:1: the doc link `List.headOr` would name nothing, in the doc of `def f`"]
        );
        let renamed = text.replace("List.headOr", "List.firstOr");
        assert_eq!(lost(&renamed), Vec::<String>::new());
        let wrong = renamed.replace("Iff.refl", "Iff.refk");
        assert_eq!(
            lost(&wrong),
            ["a.sw:4: the doc link `Iff.refk` would name nothing, in the doc of `theorem List.g`"]
        );
    }

    #[test]
    fn only_what_is_said_more_often_is_new() {
        let worded = |line, message: &str| {
            let code = "W-X".to_string();
            ("a.sw".to_string(), line, code, message.to_string())
        };
        let one = |line| worded(line, "`old`");
        let before = [one(1), one(2)];
        assert_eq!(newly_said(&before, &[one(2), one(2), one(1)]), [one(2)]);
        assert_eq!(newly_said(&before, &[one(1), worded(2, "`new`")]), []);
    }
}
