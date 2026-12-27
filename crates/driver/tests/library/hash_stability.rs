//! Pins the content hash of every declaration in the prelude and in each
//! `examples/accept` and `examples/extract` file, so a change to the
//! elaborator can be shown to leave every existing declaration's hash
//! unchanged. One snapshot per source, one line per declaration (`data` types
//! first, then definitions), in declaration order. For examples only the declarations the file added are listed.
//!
//! A file that no longer loads fails the test: its hashes can't be compared.
//! The broad and all tiers check every file and project; the
//! quick tier and the lanes check a fixed quarter of them (`tier_sample_by`),
//! and `EXAMPLES` keeps exactly the names matching its comma-separated
//! substrings. A part that matches no example or project is an error, so a
//! typo can't pass by sweeping nothing.

use std::path::{Path, PathBuf};

use stitchwort_core::hash::{ContentHash, data_hash, def_hash};
use stitchwort_core::{DataId, DefId};
use stitchwort_driver::driver::{
    Session, Tier, par_map, par_map_with_at_most, test_std_cache_dir, tier, tier_sample_by,
    with_session,
};
use stitchwort_driver::project::{DiskFiles, Target};
use stitchwort_driver::rewind::Mark;

/// Stack for the worker threads that load examples.
const STACK: usize = 16 * 1024 * 1024;

fn show(h: stitchwort_core::budget::Result<Option<ContentHash>>) -> String {
    match h {
        Ok(Some(h)) => h.hex(),
        _ => "<none>".to_string(),
    }
}

/// Whether `name` matches `filter`: unset or empty means every one, otherwise
/// only those whose name contains one of its comma-separated substrings.
fn matches(filter: &str, name: &str) -> bool {
    filter.is_empty()
        || filter
            .split(',')
            .map(str::trim)
            .any(|part| !part.is_empty() && name.contains(part))
}

/// Whether the example called `name` should run: `EXAMPLES` unset or empty
/// means every example, otherwise only those whose name contains one of its
/// comma-separated substrings.
fn wanted(name: &str) -> bool {
    std::env::var("EXAMPLES").map_or(true, |filter| matches(&filter, name))
}

#[test]
fn examples_filter_takes_a_comma_separated_list() {
    assert!(matches("parse", "parse-basics.sw"));
    assert!(!matches("parse", "safe-fields.sw"));
    assert!(matches("parse,safe-fields", "safe-fields.sw"));
    assert!(matches("safe-fields, parse", "parse-basics.sw"));
    assert!(!matches("other,none", "parse-basics.sw"));
    assert!(
        matches("", "anything.sw"),
        "an empty filter keeps everything"
    );
}

/// A part that matches nothing fails, and a part that matches still counts
/// beside one that needs no match.
#[test]
fn a_filter_part_that_matches_nothing_is_an_error() {
    let names = vec!["ranges.sw".to_string(), "safe-fields.sw".to_string()];
    assert!(filter_error("ranges,safe-fields", &names).is_none());
    assert!(filter_error("", &names).is_none());
    let message = filter_error("examples", &names).unwrap();
    assert!(
        message.contains("EXAMPLES=examples matches no example (did you mean"),
        "{message}"
    );
    assert!(
        message.contains("EXAMPLES filters by example file name"),
        "{message}"
    );
    let message = filter_error("ranges,examples", &names).unwrap();
    assert!(
        message.contains("part that matches no example: `examples`"),
        "{message}"
    );
}

/// How many workers a sweep uses. Each has a whole library loaded, which
/// costs seconds of CPU where it's checked from source, for a few
/// milliseconds of examples, so in the quick tier and the lanes, with their
/// quarter sample and every core already busy, two repeat the load least; the
/// broad and all tiers check everything and use them all.
fn workers() -> usize {
    match tier() {
        Tier::Quick | Tier::Lane => 2,
        _ => usize::MAX,
    }
}

/// A worker's eager session (every library file loaded), marked so that each
/// example can be checked in it and then rewound: as a fresh eager session,
/// without loading the library again for every example. The rewind tests
/// check that rewinding gives exactly what a fresh session does.
///
/// Except in the all tier the library is replayed from the test std cache:
/// `prelude` checks it from source in the same run and holds every hash of it
/// to its snapshot, and an example's hashes come out the same only if the
/// library it uses does. The all tier checks it from source in every worker,
/// as a second guard.
fn eager_worker() -> (Session, Mark) {
    let mut session = match tier() {
        Tier::All => Session::eager_from_source_for_stack(STACK),
        _ => Session::eager_for_stack(STACK),
    };
    let mark = session.mark();
    (session, mark)
}

/// A sweep worker's sessions, each made when first needed.
#[derive(Default)]
struct Worker {
    named: Option<(Session, Mark)>,
    eager: Option<(Session, Mark)>,
}

impl Worker {
    /// The lines of the declarations `load` adds to a session with every
    /// library file loaded, or what it gives if it fails.
    ///
    /// When `EXAMPLES` picks the examples (and outside the all tier) the
    /// answer comes from [`Worker::named_lines`] where it can, which loads
    /// only the library files the example uses.
    fn lines<T, E>(&mut self, load: impl Fn(&mut Session) -> Result<T, E>) -> Result<String, E> {
        if filtering()
            && tier() != Tier::All
            && let Some(lines) = self.named_lines(&load)?
        {
            return Ok(lines);
        }
        let (session, mark) = self.eager.get_or_insert_with(eager_worker);
        // Every library file loaded first, so the lines are the program's own.
        session.rewind(mark);
        added_lines(session, load)
    }

    /// [`Worker::lines`] without the rest of the library, whose check from
    /// source is minutes where a small example's files are seconds: loads the
    /// program to see which library files it uses, then rewinds, loads those,
    /// and loads it again. The library files come from the test std cache
    /// where it has them; the program itself is always checked.
    ///
    /// `None` where this could differ from the whole library's answer: a
    /// library or core declaration made on demand (`List.filter.eq1`,
    /// `Nat.decLessThan.time`) is among the lines. Some library file the
    /// program doesn't use may make it too, and then it isn't the program's.
    /// With none among them there is none in the whole library's answer
    /// either: what these files haven't made, the program would have to.
    ///
    /// Otherwise the program's own declarations, and whether it loads, are
    /// the same (`std_library`'s `lazy_loading_changes_nothing_for_…`).
    fn named_lines<T, E>(
        &mut self,
        load: impl Fn(&mut Session) -> Result<T, E>,
    ) -> Result<Option<String>, E> {
        let (session, mark) = self.named.get_or_insert_with(|| {
            let mut session = Session::for_stack(STACK);
            // The folder `eager_worker`'s sessions use too: they name it by
            // the session's limit, not the thread's stack.
            let folder = test_std_cache_dir(session.elab.options.limits.stack);
            session.use_library_check_cache(&folder);
            let mark = session.mark();
            (session, mark)
        });
        session.rewind(mark);
        load(session)?;
        let used = session.elab.loaded_library_files();
        session.rewind(mark);
        if let Err(errors) = session.elab.check_library_targets(&used) {
            panic!("the library files the program loaded don't load alone: {errors:#?}");
        }
        let lines = added_lines(session, load)?;
        let own = |line: &str| !line.contains("Std.");
        Ok(lines.lines().all(own).then_some(lines))
    }
}

/// The lines of the declarations `load` adds to `session`.
fn added_lines<T, E>(
    session: &mut Session,
    load: impl Fn(&mut Session) -> Result<T, E>,
) -> Result<String, E> {
    let (d, f) = (
        session.elab.kernel.env.datas().len(),
        session.elab.kernel.env.defs().len(),
    );
    load(session)?;
    Ok(lines(session, d, f))
}

/// The `examples/` folder [`examples`] and [`projects`] read:
/// `STITCHWORT_EXAMPLES_DIR`, or this checkout's. The variable lets a binary
/// built in another checkout record this one's hashes (`dev/run-test`).
fn examples_root() -> PathBuf {
    std::env::var_os("STITCHWORT_EXAMPLES_DIR").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples"),
        PathBuf::from,
    )
}

/// Whether `EXAMPLES` is filtering the examples.
fn filtering() -> bool {
    std::env::var("EXAMPLES").is_ok_and(|filter| !filter.is_empty())
}

/// Every name `EXAMPLES` can match: the `.sw` files in every folder under
/// `examples/` (except `examples/projects`), and every project folder under
/// `examples/projects/*/`.
///
/// Every test binary checks the same set, so a part that only names an
/// example another binary sweeps still counts, and only a part naming nothing
/// anywhere is an error.
fn all_names() -> Vec<String> {
    let root = examples_root();
    let mut names = Vec::new();
    sw_files(&root, &mut names);
    let Ok(kinds) = std::fs::read_dir(root.join("projects")) else {
        return names;
    };
    for kind in kinds {
        let kind = kind.expect("readable directory entry").path();
        let Ok(projects) = std::fs::read_dir(kind) else {
            continue;
        };
        names.extend(
            projects
                .map(|entry| entry.expect("readable directory entry").path())
                .filter(|path| path.is_dir())
                .map(|path| path.file_name().unwrap().to_string_lossy().into_owned()),
        );
    }
    names
}

/// Whether the snapshot named `name` (the part after `library__hash_stability__`)
/// has no example file or project folder behind it.
fn hash_snapshot_is_orphaned(name: &str, examples: &Path) -> bool {
    let exists = if name == "prelude" {
        true
    } else if let Some(project) = name.strip_prefix("project-") {
        examples.join("projects/accept").join(project).is_dir()
    } else if let Some(stem) = name.strip_prefix("extract-") {
        examples.join("extract").join(format!("{stem}.sw")).is_file()
            // A file named `extract-…` in `accept` would share the name.
            || examples.join("accept").join(format!("{name}.sw")).is_file()
    } else {
        examples.join("accept").join(format!("{name}.sw")).is_file()
    };
    !exists
}

/// The mapping catches a name whose example or project is gone, not just the
/// current set's empty result.
#[test]
fn a_hash_snapshot_without_its_example_is_orphaned() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    assert!(!hash_snapshot_is_orphaned(
        "abbreviation-meets-call",
        &examples
    ));
    assert!(!hash_snapshot_is_orphaned("extract-app-types", &examples));
    assert!(!hash_snapshot_is_orphaned(
        "project-alias-dot-across-import",
        &examples
    ));
    assert!(hash_snapshot_is_orphaned("no-such-example", &examples));
    assert!(hash_snapshot_is_orphaned(
        "project-no-such-project",
        &examples
    ));
}

/// Fails listing every `library__hash_stability__*.snap` whose example or
/// project no longer exists. Insta only notices snapshots a test asked for,
/// so a renamed or deleted example would leave its snapshot behind silently;
/// this maps each name back the way [`examples`] and [`projects`] write them.
#[test]
fn no_hash_snapshots_are_orphaned() {
    let snapshots = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/library/snapshots");
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut orphans = Vec::new();
    let mut checked = 0;
    for entry in std::fs::read_dir(&snapshots).expect("readable snapshots folder") {
        let path = entry.expect("readable directory entry").path();
        let Some(file) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let Some(name) = file
            .strip_prefix("library__hash_stability__")
            .and_then(|name| name.strip_suffix(".snap"))
        else {
            continue;
        };
        checked += 1;
        if hash_snapshot_is_orphaned(name, &examples) {
            orphans.push(file.to_string());
        }
    }
    assert!(
        checked > 0,
        "found no hash snapshots in {}",
        snapshots.display()
    );
    orphans.sort();
    assert!(
        orphans.is_empty(),
        "these hash snapshots name no example or project (delete them):\n{}",
        orphans.join("\n")
    );
}

/// Adds the `.sw` file names under `dir` to `names`, recursively, skipping
/// `examples/projects` (projects match by folder name instead).
fn sw_files(dir: &Path, names: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries {
        let path = entry.expect("readable directory entry").path();
        if path.is_dir() {
            if path.file_name().is_some_and(|name| name == "projects") {
                continue;
            }
            sw_files(&path, names);
        } else if path.extension().is_some_and(|ext| ext == "sw") {
            names.push(path.file_name().unwrap().to_string_lossy().into_owned());
        }
    }
}

/// `EXAMPLES` parts that match no example, beside parts that do. The test
/// runs what the others name, then fails here for these, when it returns: a
/// passing test's output isn't shown, so a warning alone would be missed.
#[must_use = "the test fails for the unknown names when this is dropped"]
struct UnknownNames(Option<String>);

impl Drop for UnknownNames {
    fn drop(&mut self) {
        if let Some(message) = self.0.take()
            && !std::thread::panicking()
        {
            panic!("{message}\nNothing else failed in this test.");
        }
    }
}

/// Fails when `EXAMPLES` is set and a part matches none of the names this
/// binary checks: such a part runs no examples, silently, and a snapshot
/// run writes nothing. At once if no part matches, otherwise when the result
/// is dropped, so keep it to the end of the test.
fn check_examples_filter() -> UnknownNames {
    let filter = std::env::var("EXAMPLES").unwrap_or_default();
    let names = all_names();
    let message = filter_error(&filter, &names);
    if let Some(message) = &message {
        let some_match = names.iter().any(|name| matches(&filter, name));
        assert!(some_match, "{message}");
        // Said now too: a failing example ends the test before the drop.
        eprintln!("{message}");
    }
    UnknownNames(message)
}

/// The message to fail with when an `EXAMPLES` part matches none of `names`,
/// or `None` when every non-empty part matches at least one. A filter of
/// commas and spaces alone would pick nothing, so it's an error too.
fn filter_error(filter: &str, names: &[String]) -> Option<String> {
    if !filter.is_empty() && filter.split(',').all(|part| part.trim().is_empty()) {
        return Some(format!("EXAMPLES={filter:?} names no example"));
    }
    let missing: Vec<&str> = filter
        .split(',')
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .filter(|part| !names.iter().any(|name| name.contains(part)))
        .collect();
    if missing.is_empty() {
        return None;
    }
    let suggestion = |part: &str| {
        let nearest = nearest_names(part, names);
        if nearest.is_empty() {
            String::new()
        } else {
            format!(" (did you mean {}?)", quoted(&nearest))
        }
    };
    let what = match missing.as_slice() {
        [part] if filter.trim() == *part => {
            format!("EXAMPLES={filter} matches no example{}", suggestion(part))
        }
        [part] => format!(
            "EXAMPLES={filter} has a part that matches no example: `{part}`{}",
            suggestion(part)
        ),
        parts => {
            let clauses: Vec<String> = parts
                .iter()
                .map(|part| format!("`{part}`{}", suggestion(part)))
                .collect();
            format!(
                "EXAMPLES={filter} has parts that match no example: {}",
                clauses.join(", ")
            )
        }
    };
    Some(format!(
        "{what}; EXAMPLES filters by example file name (or project folder name)"
    ))
}

/// The `names` closest to `part`, nearest first.
fn nearest_names<'a>(part: &str, names: &'a [String]) -> Vec<&'a str> {
    let mut ranked: Vec<(&str, usize)> = names
        .iter()
        .map(|name| (name.as_str(), distance(part, name)))
        .collect();
    ranked.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(b.0)));
    ranked.into_iter().map(|(name, _)| name).take(3).collect()
}

/// The edit distance between `a` and `b`, in characters.
fn distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut previous: Vec<usize> = (0..=b.len()).collect();
    let mut current = vec![0; b.len() + 1];
    for (i, ca) in a.iter().enumerate() {
        current[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let substitution = previous[j] + usize::from(ca != cb);
            current[j + 1] = (previous[j + 1] + 1).min(current[j] + 1).min(substitution);
        }
        std::mem::swap(&mut previous, &mut current);
    }
    previous[b.len()]
}

/// `` `a`, `b` or `c` ``, for a message.
fn quoted(names: &[&str]) -> String {
    match names {
        [] => String::new(),
        [only] => format!("`{only}`"),
        [first, second] => format!("`{first}` or `{second}`"),
        _ => {
            let (last, rest) = names.split_last().unwrap();
            let rest: Vec<String> = rest.iter().map(|name| format!("`{name}`")).collect();
            format!("{} or `{last}`", rest.join(", "))
        }
    }
}

/// A sweep's share of the examples or projects in this tier: all of them when
/// `EXAMPLES` picks some by name, otherwise `tier_sample_by`'s fixed sample
/// chosen by name (every one in the broad and all tiers, about every fourth
/// in quick and lane).
fn share<T>(items: Vec<T>, key: impl Fn(&T) -> &str) -> Vec<T> {
    if filtering() {
        items
    } else {
        tier_sample_by(items, 1, key)
    }
}

fn lines(session: &Session, first_data: usize, first_def: usize) -> String {
    let g = &session.elab.ev();
    let mut out = String::new();
    for i in first_data..g.env.datas().len() {
        let h = show(data_hash(g, DataId(i)));
        out += &format!("data {} {h}\n", g.env.datas()[i].path());
    }
    for i in first_def..g.env.defs().len() {
        let h = show(def_hash(g, DefId(i)));
        out += &format!("{} {h}\n", g.env.defs()[i].path());
    }
    out
}

/// No helper is made twice under one name: a `match` or lifted proof admitted
/// early keeps its name when the body is retried.
fn no_helper_twice(name: &str, lines: &str) {
    let mut names: Vec<&str> = lines
        .lines()
        .filter_map(|l| Some(l.rsplit_once(' ')?.0))
        .filter(|n| n.contains(".%"))
        .collect();
    names.sort_unstable();
    let twice: Vec<&str> = names
        .windows(2)
        .filter(|w| w[0] == w[1])
        .map(|w| w[0])
        .collect();
    assert!(twice.is_empty(), "{name}: declared twice: {twice:?}");
}

/// The core and every library file, with every declaration's hash, sorted by
/// name (the library's files load after the core, so declaration order is no
/// longer the prelude's source order). Moving a declaration between files
/// leaves this unchanged (docs/proposals/std-library.md §4.8).
#[test]
fn prelude() {
    // The snapshot is of the library this run reads (`STITCHWORT_STD_DIR`).
    eprintln!("hash_stability: {}", stitchwort_elab::std_text().mode());
    let text = with_session(STACK, Session::eager_from_source_for_stack, |session| {
        lines(session, 0, 0)
    });
    no_helper_twice("prelude", &text);
    let mut sorted: Vec<&str> = text.lines().collect();
    sorted.sort_by_key(|l| {
        (
            !l.starts_with("data "),
            l.strip_prefix("data ").unwrap_or(l).to_string(),
        )
    });
    insta::assert_snapshot!("prelude", sorted.join("\n") + "\n");
}

#[test]
fn examples() {
    let _unknown = check_examples_filter();
    let root = examples_root();
    let mut files: Vec<(&str, std::path::PathBuf)> = Vec::new();
    for dir in ["accept", "extract"] {
        let mut found: Vec<_> = std::fs::read_dir(root.join(dir))
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "sw"))
            .filter(|p| wanted(&p.file_name().unwrap().to_string_lossy()))
            .collect();
        found.sort();
        files.extend(found.into_iter().map(|p| (dir, p)));
    }
    let files = share(files, |(_, path)| {
        path.strip_prefix(&root).unwrap().to_str().unwrap()
    });
    if !filtering() {
        assert!(!files.is_empty());
    }
    let not_loaded: Vec<String> = par_map_with_at_most(
        STACK,
        workers(),
        &files,
        Worker::default,
        |worker, (dir, path)| {
            let text = std::fs::read_to_string(path).unwrap();
            let file = path.display().to_string();
            let lines = match worker.lines(|session| session.load(&file, &text)) {
                Ok(lines) => lines,
                Err(errors) => {
                    let error = errors.first().map_or("no error given".to_string(), |e| {
                        format!("[{}] {}", e.code, e.message)
                    });
                    let failed = format!("{dir}/{}: {error}", path.file_name().unwrap().display());
                    // Said here too: a file whose hashes moved fails the test
                    // before the list below is made.
                    eprintln!("doesn't load: {failed}");
                    return Some(failed);
                }
            };
            let stem = path.file_stem().unwrap().to_string_lossy();
            let name = if *dir == "accept" {
                stem.to_string()
            } else {
                format!("extract-{stem}")
            };
            no_helper_twice(&name, &lines);
            insta::assert_snapshot!(name, lines);
            None
        },
    )
    .into_iter()
    .flatten()
    .collect();
    assert!(
        not_loaded.is_empty(),
        "these examples don't load, so their hashes weren't compared:\n{}",
        not_loaded.join("\n")
    );
}

/// The declarations `text` adds to a fresh session with every library file
/// loaded, with their hashes, by [`lines`].
fn own_lines(text: &str) -> String {
    let mut session = Session::eager();
    let (d, f) = (
        session.elab.kernel.env.datas().len(),
        session.elab.kernel.env.defs().len(),
    );
    if let Err(errors) = session.load("logic.sw", text) {
        panic!("doesn't load: {errors:#?}");
    }
    lines(&session, d, f)
}

/// A body checked again after the kernel refused the helper of a `match` in
/// it (here `h2` is only `h3`'s statement once its literals are settled, in
/// the second go) leaves nothing of the first go: one helper, not two of
/// the same name (SW-7655).
#[test]
fn a_body_checked_again_leaves_no_helper_of_the_first_go() {
    let own = own_lines(
        "def pick (b: Bool): Nat := if b then 1 else 0
theorem written ∀ (n: Nat) (c: Char) (h2: 0 < pick (c == 'a')): 0 < 1 := match n with
  | 0 if g: c == 'a' =>
    let h3: 0 < pick (c == 'a') := h2
    let k: 0 < 1 := h3
    k
  | _ => byComputing
",
    );
    no_helper_twice("written", &own);
    assert!(own.contains("Main.written.%match1 "), "{own}");
}

/// So does a body run again as a whole: a test first tried as a plain `Bool`
/// that is then checked as one that may fail or as partial (its `match`es
/// were admitted early in the first run), and a body checked again with its
/// row total. A `match` made again with a catch-all arm's facts leaves no
/// refused helper either, which would keep its namespace out of the check
/// cache (SW-7900).
#[test]
fn a_body_run_again_leaves_no_helper_of_the_earlier_run() {
    let text = "import Std (Bool, Char, Fail, Nat, auto)
import Std.Effect (Effects)
def risky (n: Nat): {Fail} Nat := match n with
  | 0 => Fail.fail \"zero\"
  | Succ k => k
def slow: Nat → {Partial} Nat
  | 0 => 0
  | n => slow (n - 1)
test \"falls\" :=
  def go (k: Nat): Nat := match k with
    | 0 => 0
    | Succ j => go j
  let a := match 3 + 4 with
    | 0 => 1
    | Succ j => j
  let b := risky a
  go b + a == 6
test \"runs on\" :=
  def go (k: Nat): Nat := match k with
    | 0 => 0
    | Succ j => go j
  let a := match 3 + 4 with
    | 0 => 1
    | Succ j => j
  let b := slow a
  go b + a == 6
def pick (b: Bool): Nat := if b then 1 else 0
type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)
def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)
def viaJob (n: Nat) (c: Char) (h2: 0 < pick (c == 'a')) (f: () → {Fail | e} Nat): {e} Nat :=
  let a := match n + 1 with
    | 0 => 4
    | Succ j => j
  let p: 0 < 1 := match n with
    | 0 if g: c == 'a' =>
      let h3: 0 < pick (c == 'a') := h2
      let k: 0 < 1 := h3
      k
    | _ => byComputing
  let r := runJob (MkJob f)
  r + (match a with
    | 0 => 1
    | Succ q => q)
def oneArm (c: Unit) (n: Nat): Nat := match n with
  | 3 => 0
  | _ =>
    (let p: n ≠ 3 := (match c with
       | Trivial => auto);
     1)
";
    let mut session = Session::eager();
    let first = session.elab.kernel.env.defs().len();
    if let Err(errors) = session.load("logic.sw", text) {
        panic!("doesn't load: {errors:#?}");
    }
    let own = &session.elab.kernel.env.defs()[first..];
    let unfinished: Vec<&str> = (own.iter())
        .filter(|d| d.state() != stitchwort_core::globals::State::Final)
        .map(|d| d.path().as_ref())
        .collect();
    assert!(unfinished.is_empty(), "left over: {unfinished:?}");
    let mut names: Vec<&str> = own.iter().map(|d| d.name().as_ref()).collect();
    names.sort_unstable();
    let twice: Vec<&str> = (names.windows(2))
        .filter(|w| w[0] == w[1])
        .map(|w| w[0])
        .collect();
    assert!(twice.is_empty(), "declared twice: {twice:?}");
}

/// A proof inside a computing definition is lifted to a theorem the
/// definition mentions by its statement (docs/proposals/importer-needs.md
/// §3.2), closed over every variable in scope (`small` and `k` too, which only
/// some proofs use): proving a `decreasing` call another way, or a tactic
/// argument another way, with a proof that uses more of the variables in
/// scope or fewer, moves only the lifted theorems' own hashes.
#[test]
fn rewriting_a_lifted_proof_moves_only_its_theorem() {
    let digits = |proof: &str, fits: &str| {
        format!(
            "import Std (List, Nat)
def digits (n: Nat) (acc: List Nat) (small: 0 < 1): List Nat
    decreasing n
:=
  if big: Nat.leq n 9 = False then digits (n / 10) [n % 10, ..acc] small [decreasing := {proof}] else [n, ..acc]
def less (a b: Nat) (fits: b <= a): Nat := a - b
def twoMore (n k: Nat): Nat := less (n + 2) n ({fits})
"
        )
    };
    let without_proofs = |text: &str| {
        (text.lines())
            .filter(|l| !l.contains(".%proof"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    let first = own_lines(&digits("arithmetic", "arithmetic"));
    let second = own_lines(&digits(
        "Nat.divTenLess n (Nat.leqFalse n 9 big)",
        "rewrite Nat.addComm n 2, Nat.leAddRight n 2",
    ));
    assert!(first.contains("Main.digits.%step.%proof1 "), "{first}");
    assert!(first.contains("Main.twoMore.%proof1 "), "{first}");
    assert_ne!(first, second);
    assert_eq!(without_proofs(&first), without_proofs(&second));
    // A proof of the same goal using `k`, which neither the goal nor any
    // hypothesis mentions.
    let third = own_lines(&digits(
        "arithmetic",
        "rewrite Nat.addComm n 2 then Nat.leAddRight n (2 + 0 * k)",
    ));
    assert_ne!(first, third);
    assert_eq!(without_proofs(&first), without_proofs(&third));
    // An index's bound `auto` finds, and a plain proof term given by name
    // (two ways).
    let named = |fits: &str| {
        format!(
            "import Std (List, Nat)
def firstOf (xs: List Nat) (fallback: Nat): Nat := if 1 < xs.length then xs.getLt 0 else fallback
def less (a b: Nat) [auto fits: b <= a]: Nat := a - b
def twoMore (n k: Nat): Nat := less (n + 2) n [fits := {fits}]
"
        )
    };
    let first = own_lines(&named("Nat.leAddRight n 2"));
    let second = own_lines(&named(
        "Nat.leTrans n n (n + 2) (Nat.leRefl n) (Nat.leAddRight n 2)",
    ));
    assert!(first.contains("Main.firstOf.%proof1 "), "{first}");
    assert!(first.contains("Main.twoMore.%proof1 "), "{first}");
    assert_ne!(first, second);
    assert_eq!(without_proofs(&first), without_proofs(&second));
}

/// In an abstract type's home every declaration may unfold the home's
/// sealed definitions before it (docs/proposals/abstract-types.md §6a), but
/// is hashed by those it can reach: a definition added earlier in the home
/// that nothing mentions moves no other hash (SW-6177: adding `BiMap.any`
/// moved every later `BiMap` hash).
#[test]
fn an_unrelated_definition_earlier_in_a_home_moves_no_hash() {
    let home = |extra: &str| {
        format!(
            "namespace Sealed
import Std (Eq, Nat)
abstract type T = {{ n: Nat }}
def T.get (t: T): Nat := t.n
{extra}
def T.twice (t: T): Nat := t.get + t.get
theorem T.twiceSame ∀ (a b: T) (h: a.get = b.get): a.twice = b.twice := Eq.cong (x => x + x) h
theorem T.same ∀ (a b: T) (h: a.n = b.n): a.get = b.get := h
"
        )
    };
    let added = "def T.unrelated (t: T): Nat := t.n + 1";
    let before = own_lines(&home(""));
    let after = own_lines(&home(added));
    let without = |text: &str| {
        (text.lines())
            .filter(|l| !l.contains("T.unrelated"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(after.contains("Sealed.T.unrelated "), "{after}");
    assert!(before.contains("Sealed.T.same "), "{before}");
    assert_eq!(without(&before), without(&after));
}

/// The logic notation's two spellings (D1200): each Unicode symbol is the
/// token its ASCII form is, so the declarations, and their hashes, are the
/// same. And each notation is sugar (D1201-D1203): a proposition written
/// with it is the term its long form writes.
#[test]
fn logic_notation_spellings_hash_the_same() {
    let ascii = "import Std (Exists, Iff, Set)
theorem a (x: Nat) (xs: List Nat) (h: x in xs): x in xs && x !in Nil := Both h (none => none)
theorem b (p: Prop) (q: Prop) (h: p -> q): (p <-> q) || !p || exists (n: Nat) => n <= 1 && n >= 0 && n != 2 := Inr (Inr (Std.Exists.Witness 0 (Both (arithmetic) (Both (arithmetic) (arithmetic)))))
theorem c (s: Set Nat) (x: Nat) (h: x in s): x in s := h
def d (seen: List Nat) (x: Nat): Bool := if x in seen then x !in [1, 2] else 3 in seen || x in Set.fromList seen
";
    let unicode = "import Std (Exists, Iff, Set)
theorem a (x: Nat) (xs: List Nat) (h: x ∈ xs): x ∈ xs ∧ x ∉ Nil := Both h (none => none)
theorem b (p: Prop) (q: Prop) (h: p → q): (p ↔ q) ∨ ¬p ∨ ∃ (n: Nat) => n ≤ 1 ∧ n ≥ 0 ∧ n ≠ 2 := Inr (Inr (Std.Exists.Witness 0 (Both (arithmetic) (Both (arithmetic) (arithmetic)))))
theorem c (s: Set Nat) (x: Nat) (h: x ∈ s): x ∈ s := h
def d (seen: List Nat) (x: Nat): Bool := if x ∈ seen then x ∉ [1, 2] else 3 ∈ seen ∨ x ∈ Set.fromList seen
";
    let ascii_lines = own_lines(ascii);
    // Four declarations, and `d`'s two branch equations (`d.eq.ifTrue`, `d.eq.ifFalse`).
    assert_eq!(ascii_lines.lines().count(), 6, "{ascii_lines}");
    assert_eq!(ascii_lines, own_lines(unicode));
    // The propositions in their long forms (`d`, a program, is left out:
    // its conditions are decided by another route when written in full).
    let long = "import Std (Exists, Iff, List, Set)
theorem a (x: Nat) (xs: List Nat) (h: List.Mem x xs): And (List.Mem x xs) (Not (List.Mem x Nil)) := Both h (none => none)
theorem b (p: Prop) (q: Prop) (h: p -> q): Or (Iff p q) (Or (Not p) (Exists Nat ((n: Nat) => And (n <= 1) (And (0 <= n) (Not (n = 2)))))) := Inr (Inr (Std.Exists.Witness 0 (Both (arithmetic) (Both (arithmetic) (arithmetic)))))
theorem c (s: Set Nat) (x: Nat) (h: s.contains x = True): s.contains x = True := h
";
    let without_d: String = ascii_lines
        .lines()
        .filter(|l| !l.starts_with("Main.d ") && !l.starts_with("Main.d."))
        .map(|l| format!("{l}\n"))
        .collect();
    assert_eq!(without_d, own_lines(long));
}

/// A tuple where a proof of `∃` or `∧` is built or opened is the
/// constructor written out (docs/proposals/proof-tuples.md, D3631): each
/// declaration, its `match`es' helpers included, has the hash it has
/// written with `Witness` and `Both`.
#[test]
fn proof_tuples_hash_as_witness_and_both() {
    let tuples = "theorem build: ∃ (n: Nat) => n = 7 ∧ n * n = 49 := (7, byComputing, byComputing)
theorem swap (p q: Prop) (h: p ∧ q): q ∧ p := let (a, b) := h; (b, a)
theorem infer (p q: Prop) (a: p) (b: q): q ∧ p := let both := (b, a); both
theorem opened (h: ∃ (n: Nat) => n = 7 ∧ n * n = 49): ∃ (m: Nat) => m * m = 49 := match h with | (n, _, sq) => (n, sq)
theorem atLet (h: ∃ (n: Nat) => n = 7 ∧ n * n = 49): ∃ (m: Nat) => m * m = 49 := let (n, _, sq) := h; (n, sq)
theorem rest (p q r: Prop) (h: p ∧ q ∧ r): q ∧ r := let (_, more) := h; more
theorem lambda (p q: Prop) (f: (p ∧ q → q) → q): q := f ((a, b) => b)
theorem clause (p q: Prop) (f: (p ∧ q → q) → q): q := f (match | (a, b) => b)
theorem varGoal (pred: Nat → Prop) (q: Prop) (h: ∃ (n: Nat) => pred n ∧ q): q := let (_, _, b) := h; b
theorem nested (pred: Nat → Prop) (q: Prop) (h: q ∧ ∃ (n: Nat) => pred n): q := let (a, (_, _)) := h; a
theorem viaCall (pred: Nat → Prop) (q: Prop) (f: Nat → ∃ (n: Nat) => pred n ∧ q): q := let (_, _, b) := f 0; b
theorem arms (p q: Prop): p ∧ q → Nat → q ∧ p
  | (a, b), _ => (b, a)
def P: Bool → Prop
  | True => 1 = 1 ∧ 2 = 2
  | False => 3 = 3
theorem later (b: Bool) (h: P b): 1 = 1 := match b, h with
  | True, (x, _) => x
  | False, _ => byComputing
theorem testFact (a b: Bool) (h: (a && b) = True): a = True := match h with | (x, _) => x
def applyP [p q: Prop] (f: p → q) (x: p): q := f x
theorem unknown (p q: Prop) (h: p ∧ q): q := applyP ((_, b) => b) h
def dataGoal (p q: Prop) (h: p ∧ q) (n: Nat): Nat :=
  let (a, _) := h
  n
";
    let constructors = "theorem build: ∃ (n: Nat) => n = 7 ∧ n * n = 49 := Witness 7 (Both byComputing byComputing)
theorem swap (p q: Prop) (h: p ∧ q): q ∧ p := let Both a b := h; Both b a
theorem infer (p q: Prop) (a: p) (b: q): q ∧ p := let both := Both b a; both
theorem opened (h: ∃ (n: Nat) => n = 7 ∧ n * n = 49): ∃ (m: Nat) => m * m = 49 := match h with | Witness n (Both _ sq) => Witness n sq
theorem atLet (h: ∃ (n: Nat) => n = 7 ∧ n * n = 49): ∃ (m: Nat) => m * m = 49 := let Witness n (Both _ sq) := h; Witness n sq
theorem rest (p q r: Prop) (h: p ∧ q ∧ r): q ∧ r := let Both _ more := h; more
theorem lambda (p q: Prop) (f: (p ∧ q → q) → q): q := f ((Both a b) => b)
theorem clause (p q: Prop) (f: (p ∧ q → q) → q): q := f (match | Both a b => b)
theorem varGoal (pred: Nat → Prop) (q: Prop) (h: ∃ (n: Nat) => pred n ∧ q): q := let Witness _ (Both _ b) := h; b
theorem nested (pred: Nat → Prop) (q: Prop) (h: q ∧ ∃ (n: Nat) => pred n): q := let Both a (Witness _ _) := h; a
theorem viaCall (pred: Nat → Prop) (q: Prop) (f: Nat → ∃ (n: Nat) => pred n ∧ q): q := let Witness _ (Both _ b) := f 0; b
theorem arms (p q: Prop): p ∧ q → Nat → q ∧ p
  | Both a b, _ => Both b a
def P: Bool → Prop
  | True => 1 = 1 ∧ 2 = 2
  | False => 3 = 3
theorem later (b: Bool) (h: P b): 1 = 1 := match b, h with
  | True, Both x _ => x
  | False, _ => byComputing
theorem testFact (a b: Bool) (h: (a && b) = True): a = True := match h with | Both x _ => x
def applyP [p q: Prop] (f: p → q) (x: p): q := f x
theorem unknown (p q: Prop) (h: p ∧ q): q := applyP ((Both _ b) => b) h
def dataGoal (p q: Prop) (h: p ∧ q) (n: Nat): Nat :=
  let Both a _ := h
  n
";
    let lines = own_lines(tuples);
    assert!(lines.lines().count() >= 17, "{lines}");
    assert_eq!(lines, own_lines(constructors));
}

/// `forall` and `∀` are another spelling of the dependent function type
/// (D3458): a statement written with either is the term `(x: T) -> P`
/// writes, so its hash is the same. A bare name's type is inferred.
#[test]
fn forall_hashes_as_the_function_type() {
    let pi = "theorem a: (n: Nat) -> n + 0 = n := n => byComputing
theorem b (h: (a b: Nat) -> [c: Nat] -> a + b + c = c + b + a): 1 + 2 + 3 = 3 + 2 + 1 := h 1 2
theorem c (p: Nat -> Prop) (h: (n: Nat) -> p n): (m: Nat) -> m > 0 -> p m := m => _ => h m
";
    let forall = "theorem a: forall (n: Nat) => n + 0 = n := n => byComputing
theorem b (h: ∀ (a b: Nat) [c: Nat] => a + b + c = c + b + a): 1 + 2 + 3 = 3 + 2 + 1 := h 1 2
theorem c (p: Nat -> Prop) (h: ∀ n => p n): ∀ (m: Nat) => m > 0 → p m := m => _ => h m
";
    assert_eq!(own_lines(pi), own_lines(forall));
}

/// A bounded binder is sugar (D3841, D3842): `∀ (x ∈ c) => P` is `∀ (x: _)
/// => x ∈ c → P` and `∃ (x ∈ c) => P` is `∃ (x: _) => x ∈ c ∧ P`, binders
/// nesting left to right, so each declaration hashes as its written-out
/// form, proofs included.
#[test]
fn bounded_quantifiers_hash_as_the_written_out_form() {
    let sugar = "import Std (Set)
def a (xs: List Nat) (top: Nat): Prop := ∀ (x ∈ xs) => x ≤ top
theorem b ∀ (xs: List Nat): ∀ (x ∈ xs) => x ∈ xs := x mem => mem
theorem c: ∃ (n ∈ [4, 9]) => n ≥ 5 := (9, Inr (Inl byComputing), arithmetic)
def d (grid: List (List Nat)): Prop := ∀ (row ∈ grid) (cell ∈ row) => cell < 10
def e (xs: List Nat): Prop := ∀ ((p q: Int) ∈ [1, 2]) (r ∈ xs) => p ≤ q ∧ r = r
def f (s: Set Nat) (xs: List Nat): Prop := ∃ (n: Nat) (x ∈ s) k ((y: Nat) ∈ xs) => x + y = n + k
theorem g ∀ (n: Nat): forall (i in 0 ..< n) => i < n := i mem => arithmetic
";
    let written = "import Std (Set)
def a (xs: List Nat) (top: Nat): Prop := ∀ (x: _) => x ∈ xs → x ≤ top
theorem b ∀ (xs: List Nat): ∀ (x: _) => x ∈ xs → x ∈ xs := x mem => mem
theorem c: ∃ (n: _) => n ∈ [4, 9] ∧ n ≥ 5 := (9, Inr (Inl byComputing), arithmetic)
def d (grid: List (List Nat)): Prop := ∀ (row: _) => row ∈ grid → ∀ (cell: _) => cell ∈ row → cell < 10
def e (xs: List Nat): Prop := ∀ (p: Int) => p ∈ [1, 2] → ∀ (q: Int) => q ∈ [1, 2] → ∀ (r: _) => r ∈ xs → p ≤ q ∧ r = r
def f (s: Set Nat) (xs: List Nat): Prop := ∃ (n: Nat) => ∃ x => x ∈ s ∧ ∃ k => ∃ (y: Nat) => y ∈ xs ∧ x + y = n + k
theorem g ∀ (n: Nat): ∀ (i: _) => i ∈ 0 ..< n → i < n := i mem => arithmetic
";
    let lines = own_lines(sugar);
    assert_eq!(lines.lines().count(), 7, "{lines}");
    assert_eq!(lines, own_lines(written));
}

/// Several names in one bounded binder, `(a b ∈ c)`, are a binder each over
/// the same range, `(a ∈ c) (b ∈ c)` (SW-6872), so the merged form the
/// formatter prints hashes as the separate binders, in a `∀` and an `∃`.
#[test]
fn a_merged_bounded_binder_hashes_as_one_per_name() {
    let merged = "def a (robots: List Nat): Prop := ∀ (robot other ∈ robots) => robot ≠ other → robot + other > 0
def b (xs: List Nat): Prop := ∀ (p q r ∈ xs) => p ≤ q → q ≤ r → p ≤ r
def c (xs: List Nat): Prop := ∃ (p q ∈ xs) => p < q
theorem d: ∃ (p q r ∈ [1, 2]) => p + q + r = 5 := (1, Inl byComputing, 2, Inr (Inl byComputing), 2, Inr (Inl byComputing), byComputing)
def e (s: List Int): Prop := ∀ ((p q: Int) ∈ s) (r ∈ s) => p + q = r
";
    let separate = "def a (robots: List Nat): Prop := ∀ (robot ∈ robots) (other ∈ robots) => robot ≠ other → robot + other > 0
def b (xs: List Nat): Prop := ∀ (p ∈ xs) (q ∈ xs) (r ∈ xs) => p ≤ q → q ≤ r → p ≤ r
def c (xs: List Nat): Prop := ∃ (p ∈ xs) (q ∈ xs) => p < q
theorem d: ∃ (p ∈ [1, 2]) (q ∈ [1, 2]) (r ∈ [1, 2]) => p + q + r = 5 := (1, Inl byComputing, 2, Inr (Inl byComputing), 2, Inr (Inl byComputing), byComputing)
def e (s: List Int): Prop := ∀ ((p: Int) ∈ s) ((q: Int) ∈ s) (r ∈ s) => p + q = r
";
    let lines = own_lines(merged);
    assert_eq!(lines.lines().count(), 5, "{lines}");
    assert_eq!(lines, own_lines(separate));
}

/// `a ⊆ b` is the proposition `∀ (x ∈ a) => x ∈ b` (D3930) and `a ⊇ b` is
/// `b ⊆ a`, whatever kinds of collection the sides are, so each
/// declaration hashes as its long form, proofs included; where a `Bool` is
/// expected it is the test, named in full here.
#[test]
fn subset_hashes_as_the_long_form() {
    let sugar = "import Std (Map, Set)
def a (xs ys: List Nat): Prop := xs ⊆ ys
theorem b ∀ (s t u: Set Nat) (st: s ⊆ t) (tu: t ⊆ u): s ⊆ u := x m => tu x (st x m)
def c (xs: List Nat) (m: Map Nat Text): Prop := m ⊇ xs ∧ xs ++ xs ⊆ m
def d (x: List Nat) (s: Set Nat): Prop := x ⊆ s
def e (s t: Set Nat): Bool := s ⊆ t
def f (xs: List Nat) (s: Set Nat): Bool := xs ⊆ s
";
    let long = "import Std (Map, Set)
def a (xs ys: List Nat): Prop := ∀ (x ∈ xs) => x ∈ ys
theorem b ∀ (s t u: Set Nat) (st: ∀ (x ∈ s) => x ∈ t) (tu: ∀ (x ∈ t) => x ∈ u): ∀ (x ∈ s) => x ∈ u := x m => tu x (st x m)
def c (xs: List Nat) (m: Map Nat Text): Prop := (∀ (x ∈ xs) => x ∈ m) ∧ (∀ (x ∈ xs ++ xs) => x ∈ m)
def d (x: List Nat) (s: Set Nat): Prop := ∀ (y ∈ x) => y ∈ s
def e (s t: Set Nat): Bool := s.isSubset t
def f (xs: List Nat) (s: Set Nat): Bool := xs.all (x => s.contains x)
";
    let lines = own_lines(sugar);
    assert_eq!(lines.lines().count(), 6, "{lines}");
    assert_eq!(lines, own_lines(long));
}

/// `a ∪ b` and `a ∩ b` on sets are `Set.union a b` and `Set.intersect a b`
/// (D3931): the `Set` instances' functions applied, not the interface
/// methods, so each declaration hashes as the calls, whether the type is
/// given or comes from the other side, in a section, and under `∈` and `⊆`.
#[test]
fn union_hashes_as_the_call() {
    let sugar = "import Std (Set)
def a (s t: Set Nat): Set Nat := s ∪ t
def b (s t u: Set Nat): Set Nat := s ∪ t ∩ u ∪ u
theorem c ∀ (s t: Set Nat) (x: Nat) (h: x ∈ s ∩ t): x ∈ s := (Set.containsIntersectIff s x t).forward h |>.left
def d (s: Set Nat): Set Nat := Set.empty ∪ s
def e (ss: List (Set Nat)): Set Nat := ss.foldLeft Set.empty (∪)
def f (s t: Set Text): Prop := s ⊆ s ∪ t
";
    let long = "import Std (Set)
def a (s t: Set Nat): Set Nat := Set.union s t
def b (s t u: Set Nat): Set Nat := Set.union (Set.union s (Set.intersect t u)) u
theorem c ∀ (s t: Set Nat) (x: Nat) (h: x ∈ Set.intersect s t): x ∈ s := (Set.containsIntersectIff s x t).forward h |>.left
def d (s: Set Nat): Set Nat := Set.union Set.empty s
def e (ss: List (Set Nat)): Set Nat := ss.foldLeft Set.empty (l r => Set.union l r)
def f (s t: Set Text): Prop := s ⊆ Set.union s t
";
    let lines = own_lines(sugar);
    assert_eq!(lines.lines().count(), 6, "{lines}");
    assert_eq!(lines, own_lines(long));
}

/// A group `(a b: T)` is shorthand for `(a: T) (b: T)` (D3679): wherever
/// it's written, its declarations hash as the split form's, also when a `_`
/// or an implicit argument in `T` comes out differently for each name.
/// The split forms live here, not in `examples/`, since `stitchwort fmt`
/// joins them into groups.
#[test]
fn a_group_hashes_as_its_split_form() {
    let split = "def Box [t: Type]: Type := List t
def p: Prop := ∀ (x: _) (y: _) => x + 1 = 2 ∧ y = True
theorem t ∀ (x: _) (y: _) (hx: x = 1) (hy: y = True): x = 1 := hx
def q: Prop := ∀ (a: Box) (b: Box) => a = [1] ∧ b = [True]
def f (x: _) (y: _) (hx: x = 1) (hy: y = True): Nat := 0
def g: (x: _) -> (y: _) -> x = 1 -> y = True -> Nat := x y hx hy => 0
def h: Nat := ((a: Nat) (b: Nat) => a + b) 1 2
type Two (a: Type) (b: Type) = | MkTwo (x: a) (y: a) [n: Nat] [m: Nat] (z: b)
";
    let grouped = "def Box [t: Type]: Type := List t
def p: Prop := ∀ (x y: _) => x + 1 = 2 ∧ y = True
theorem t ∀ (x y: _) (hx: x = 1) (hy: y = True): x = 1 := hx
def q: Prop := ∀ (a b: Box) => a = [1] ∧ b = [True]
def f (x y: _) (hx: x = 1) (hy: y = True): Nat := 0
def g: (x y: _) -> x = 1 -> y = True -> Nat := x y hx hy => 0
def h: Nat := ((a b: Nat) => a + b) 1 2
type Two (a b: Type) = | MkTwo (x y: a) [n m: Nat] (z: b)
";
    assert_eq!(own_lines(split), own_lines(grouped));
}

/// A declaration with `match`es in its type and its body: its helpers are
/// numbered in source order within the owner, the type's first and the
/// body's after them, so no two share a key (docs/proposals/
/// syntax-conveniences.md §2.4, SW-874). A local definition's are numbered
/// within it.
#[test]
fn matches_in_a_type_and_its_body_are_numbered_together() {
    let text = "def pick (n: Nat) (b: Bool): (match n with | Zero => Nat | Succ _ => Nat) -> (match b with | True => Nat | False => Nat) -> Nat :=
  def go (m: Nat): Nat := 1 + (match m with
    | Zero => 1
    | Succ k => k)
  match n with
    | Zero => (x => _ => x)
    | Succ k => (x => _ => go (match b with | True => k | False => x))
";
    let found = own_lines(text);
    let paths: Vec<&str> = found
        .lines()
        .map(|l| l.split_once(' ').expect("a path and a hash").0)
        .collect();
    // In the order they're declared: the type's two before `pick`, then the
    // body's, `go`'s numbered within it, and the inner `match` (4) before
    // the one it's in (3), which calls it.
    assert_eq!(
        paths,
        [
            "Main.pick.%match1",
            "Main.pick.%match2",
            "Main.pick",
            "Main.pick.go.%match1",
            "Main.pick.go",
            "Main.pick.%match4",
            "Main.pick.%match3",
        ],
        "{found}"
    );
}

/// A body whose first attempt fails at a `rewrite` through its second
/// `match`: that one is admitted early, before the first (which calls the
/// owner) and the third, yet the three are numbered in source order, as if
/// lifted together (docs/proposals/body-match-lifting.md, SW-5107).
#[test]
fn matches_admitted_early_keep_source_order() {
    let text = "def r (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n) (n: Nat): Nat :=
  let a: Nat := match n with
    | Zero => Zero
    | Succ m => r g h m
  let f: Nat → Nat := match
    | Zero => Zero
    | Succ m => g (Succ m)
  let ok: f 1 = 1 := rewrite h 1
  let c: Nat → Nat := match
    | Zero => 1
    | Succ _ => 2
  a + c n
";
    let found = own_lines(text);
    let mut paths: Vec<&str> = found
        .lines()
        .map(|l| l.split_once(' ').expect("a path and a hash").0)
        .collect();
    // Declared in that order: the owner, then the `match` admitted early.
    assert_eq!(paths[..2], ["Main.r", "Main.r.%match2"], "{found}");
    paths.sort_unstable();
    // `rewrite h 1` is a proof in a computing body, lifted to a theorem
    // numbered apart from the `match`es (docs/proposals/importer-needs.md §3.2).
    assert_eq!(
        paths,
        [
            "Main.r",
            "Main.r.%match1",
            "Main.r.%match2",
            "Main.r.%match3",
            "Main.r.%proof1"
        ],
        "{found}"
    );
}

/// The accepted example projects: their declarations' hashes, as for the
/// files.
#[test]
fn projects() {
    let _unknown = check_examples_filter();
    let root = examples_root().join("projects/accept");
    let mut dirs: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .filter(|p| wanted(&p.file_name().unwrap().to_string_lossy()))
        .collect();
    dirs.sort();
    let dirs = share(dirs, |dir| dir.file_name().unwrap().to_str().unwrap());
    if !filtering() {
        assert!(!dirs.is_empty());
    }
    par_map_with_at_most(STACK, workers(), &dirs, Worker::default, |worker, dir| {
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let files = DiskFiles { root: dir.clone() };
        let lines = worker
            .lines(|session| session.load_project(&files, &name, &Target::Everything))
            .unwrap_or_else(|errors| panic!("{name} doesn't load: {errors:#?}"));
        no_helper_twice(&name, &lines);
        insta::assert_snapshot!(format!("project-{name}"), lines);
    });
}

/// A project namespace imported as a qualifier (`import Shop (Spec)`, then
/// `Spec.total`), or a name imported under another (`import M (x as y)`),
/// only chooses which declaration a name means: the project written with
/// every name in full has the same hashes, declaration for declaration
/// (docs/proposals/import-aliases.md §6.7, §11).
#[test]
fn import_items_hash_as_full_names() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/projects/accept");
    let load = |name: &str| {
        let mut session = Session::new();
        let files = DiskFiles {
            root: root.join(name),
        };
        if let Err(errors) = session.load_project(&files, name, &Target::Everything) {
            panic!("{name} doesn't load: {errors:#?}");
        }
        lines(&session, 0, 0)
    };
    for name in ["import-namespace-item", "import-rename"] {
        let short = load(name);
        assert!(short.contains("Shop.Spec.total "), "{short}");
        assert_eq!(short, load(&format!("{name}-full-names")), "{name}");
    }
}

/// Checking a namespace on its own gives the same hashes as checking the
/// whole project (docs/proposals/multi-file.md: a target never changes
/// meaning): every declaration of the target, and of what it uses, has the
/// hash it has in the full check, and the target's declarations are all there.
#[test]
fn a_namespace_checked_alone_has_the_same_hashes() {
    let _unknown = check_examples_filter();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/projects/accept");
    let mut dirs: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .filter(|p| wanted(&p.file_name().unwrap().to_string_lossy()))
        .collect();
    dirs.sort();
    if !filtering() {
        assert!(!dirs.is_empty());
        // These two projects reach a namespace only through `import N (..)`: if
        // they went missing, checking alone would silently stop covering wildcards.
        for wildcard in ["wildcard-precedence", "wildcard-only-edge"] {
            assert!(
                dirs.iter()
                    .any(|d| d.file_name().is_some_and(|n| n == wildcard)),
                "{wildcard} is missing"
            );
        }
    }
    par_map(STACK, &dirs, |dir| {
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let files = DiskFiles { root: dir.clone() };
        let mut whole = Session::new();
        let loaded = whole
            .load_project(&files, &name, &Target::Everything)
            .unwrap_or_else(|e| panic!("{name} doesn't load: {e:#?}"));
        let all = lines(&whole, 0, 0);
        let all: stitchwort_core::collections::HashSet<&str> = all.lines().collect();
        // The whole project's lines, without the prelude's.
        let prelude = Session::new();
        let base = lines(&prelude, 0, 0);
        let base: stitchwort_core::collections::HashSet<&str> = base.lines().collect();
        // Whether a declaration's name is in `namespace` itself, not in a
        // namespace under it (`P.Spec.f` isn't `P`'s).
        let belongs = |declared: &str, namespace: &str| {
            let longest = loaded
                .checked
                .iter()
                .filter(|q| declared.starts_with(&format!("{q}.")))
                .max_by_key(|q| q.len());
            longest.is_some_and(|q| q == namespace)
        };
        for namespace in &loaded.checked {
            let mut alone = Session::new();
            alone
                .load_project(&files, &name, &Target::Namespaces(vec![namespace.clone()]))
                .unwrap_or_else(|e| panic!("{name}: {namespace} alone doesn't load: {e:#?}"));
            let text = lines(&alone, 0, 0);
            let mut own = 0;
            for line in text.lines().filter(|l| !base.contains(l)) {
                assert!(
                    all.contains(line),
                    "{name}: `{line}` differs when {namespace} is checked alone"
                );
                let declared = line.strip_prefix("data ").unwrap_or(line);
                if belongs(declared, namespace) {
                    own += 1;
                }
            }
            let expected = all
                .iter()
                .filter(|l| !base.contains(*l))
                .filter(|l| belongs(l.strip_prefix("data ").unwrap_or(l), namespace))
                .count();
            assert_eq!(
                own, expected,
                "{name}: {namespace} alone lacks declarations"
            );
        }
    });
}

/// Stack for [`dump`]'s thread: the command line's (`crates/cli/src/main.rs`),
/// so a project loads as `stitchwort check` loads it. On the test harness's
/// default stack AoC's proofs run out (`E-RESOURCE`, SW-906).
const DUMP_STACK: usize = 64 * 1024 * 1024;

/// Writes every declaration's hash, for the prelude with every library file
/// and for a project (`HASH_DUMP_PROJECT`, a directory relative to the
/// repository's root; `aoc` if unset), to the file `HASH_DUMP` names, one
/// sorted line per declaration: for comparing two versions of the compiler
/// (docs/proposals/interfaces.md stage 5's hash oracle). Run with
/// `HASH_DUMP=… cargo test --release -p stitchwort-driver --test
/// hash_stability -- --ignored dump` (docs/testing.md, "Hash dumps").
#[test]
#[ignore]
fn dump() {
    std::thread::Builder::new()
        .stack_size(DUMP_STACK)
        .spawn(dump_on_this_thread)
        .unwrap()
        .join()
        .unwrap();
}

fn dump_on_this_thread() {
    let Ok(path) = std::env::var("HASH_DUMP") else {
        return;
    };
    let project = std::env::var("HASH_DUMP_PROJECT").unwrap_or_else(|_| "aoc".to_string());
    let mut session = Session::eager_from_source_for_stack(DUMP_STACK);
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(&project);
    let name = root.file_name().unwrap().to_string_lossy().to_string();
    let files = DiskFiles { root };
    if let Err(errors) = session.load_project(&files, &name, &Target::Everything) {
        panic!("{project} doesn't load: {errors:#?}");
    }
    let mut out: Vec<String> = lines(&session, 0, 0).lines().map(str::to_string).collect();
    out.sort();
    std::fs::write(path, out.join("\n") + "\n").unwrap();
    // With `HASH_DEPS`, also each definition's direct references (in its
    // type and body), one line per definition: `name ref ref …`, for
    // working out the dependency closure of what changed.
    let Ok(path) = std::env::var("HASH_DEPS") else {
        return;
    };
    let g = &session.elab.ev();
    let mut deps = Vec::new();
    for def in g.env.defs() {
        let mut refs = std::collections::BTreeSet::new();
        for term in std::iter::once(def.ty()).chain(def.body().map(|b| &**b)) {
            for (t, _) in term.subterms() {
                match t {
                    stitchwort_core::Term::Def(id) => {
                        refs.insert(g.def(*id).path().to_string());
                    }
                    stitchwort_core::Term::Data(d, _)
                    | stitchwort_core::Term::Ctor(d, _, _)
                    | stitchwort_core::Term::Case(_, d, _) => {
                        refs.insert(format!("data {}", g.data(*d).path()));
                    }
                    _ => {}
                }
            }
        }
        let refs: Vec<String> = refs.into_iter().collect();
        deps.push(format!("{}\t{}", def.path(), refs.join("\t")));
    }
    deps.sort();
    std::fs::write(path, deps.join("\n") + "\n").unwrap();
}
