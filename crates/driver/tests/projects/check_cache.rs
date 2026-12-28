//! The check cache (docs/proposals/check-cache.md): standard library files
//! (stage 1) and project namespaces (stage 2) loaded from entries written by
//! an earlier run.
//!
//! The differential test (§5.4): a session whose library files and
//! namespaces come from a warm cache must hold exactly what a session that
//! elaborated them holds.
//! The comparison is a canonical dump of the elaborator (every declaration
//! with its terms and flags, every side table, the navigation index) plus
//! the diagnostics, so a table the cache forgets shows up as a difference.
//! Every test here also checks the warm run really loaded from the cache.
//!
//! This is the only test that uses the cache: every other test, the
//! snapshots and the benchmark run without it (D286).

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Arc, Mutex};

use stitchwort_core::hash::{data_hash, def_hash};
use stitchwort_core::{DataId, DefId};
use stitchwort_driver::check_cache::{
    BundleRecorder, BundleStore, CheckCache, EntrySink, LayeredStore, LibraryBundle, MemoryStore,
    StoreLog, with_time_functions_apart,
};
use stitchwort_driver::driver::{
    FINGERPRINT, Session, TestCacheTurn, all_tier, fill_test_std_cache, par_map,
    share_test_std_cache, tier_sample_by, with_stack,
};
use stitchwort_driver::nav::index_json;
use stitchwort_driver::project::{DiskFiles, Loaded, Target};
use stitchwort_driver::render::render;
use stitchwort_elab::JournalStats;
use stitchwort_elab::cache::{Stats, Store, canonical_dump, canonical_dump_by_name};
use stitchwort_syntax::Diagnostic;

mod core_entry;
mod def_records;
mod digest;
mod proof_records;
mod shadow;
mod store;

/// The stack every session here runs on, and is told it has
/// ([`Session::for_stack`]): a thread of this size ([`with_stack`] or
/// [`par_map`]), never the test's own thread, whose 2 MiB the session's
/// limits would overrun before stopping it (AoC 2024 day 22's
/// `Nat.iterate 2000` in a test overflowed it).
pub(crate) const STACK: usize = 16 * 1024 * 1024;

/// A new, empty directory for one cache.
fn temp_dir(name: &str) -> PathBuf {
    // The clock alone isn't enough: threads asking at once can read the
    // same time (macOS counts microseconds).
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "stitchwort-check-cache-{name}-{}-{n}-{nanos}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The library's check-cache entries, checked once per build of this test
/// binary and kept in the target folder's `tmp` (the same for every shell
/// that runs tests), which every test process (nextest runs one per test)
/// copies from, so a test's
/// caches and baselines don't each elaborate the library from source
/// (SW-6352: that was most of these tests' time). The folder is named for
/// the build's fingerprint, and one process fills it at a time
/// ([`TestCacheTurn`], whose marker also holds a hash of the library's
/// text): after a std edit only the files it reaches are checked again, and
/// a fill that nextest stopped at its time limit goes on from the entries it
/// wrote (SW-8201).
fn std_seed() -> &'static Path {
    static SEED: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    SEED.get_or_init(|| {
        const PREFIX: &str = "stitchwort-check-cache-std-seed-";
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR"));
        let seed = folder.join(format!("{PREFIX}{FINGERPRINT}"));
        let turn = TestCacheTurn::take(&seed);
        if !turn.is_filling() {
            return seed;
        }
        // Seeds of earlier builds are of no use: each one's marker first, so
        // that none says a folder is full when it's gone.
        let mut old: Vec<PathBuf> = std::fs::read_dir(folder)
            .unwrap()
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| {
                let name = path.file_name().unwrap().to_string_lossy();
                name.starts_with(PREFIX) && !name.contains(FINGERPRINT)
            })
            .collect();
        old.sort_by_key(|path| path.is_dir());
        for path in old {
            let _ = std::fs::remove_file(&path).or_else(|_| std::fs::remove_dir_all(&path));
        }
        // The test std cache has the same entries, and filling it loads
        // nothing when it is full. A load of the whole library here, with
        // and without navigation, took 2.7 GB (SW-8867).
        par_map(STACK, &[false, true], |&nav| {
            fill_test_std_cache(STACK, nav).unwrap();
        });
        share_test_std_cache(STACK, &seed).unwrap();
        turn.finish();
        seed
    })
}

/// Copies the seed's entries (and its header, so the salt is shared) into
/// `dir`. Copies, not links: tests corrupt entries in place.
pub(crate) fn seed_std(dir: &Path) {
    let from = std_seed().join("check");
    let to = dir.join("check");
    std::fs::create_dir_all(&to).unwrap();
    for entry in std::fs::read_dir(from).unwrap().flatten() {
        std::fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
    }
}

/// [`temp_dir`] for a cache that already holds the library's entries, for
/// the tests about project namespaces and what they read: they count
/// namespace, proof and definition entries, never the library's, and the
/// library's own caching is the whole-library tests' subject.
fn temp_cache(name: &str) -> PathBuf {
    let dir = temp_dir(name);
    seed_std(&dir);
    dir
}

/// [`run`] of a project (or file) with no cache of its own, for comparing
/// with a cached run: its namespaces are elaborated afresh, and only the
/// library comes from a copy of the seed.
fn run_baseline(source: &Source, nav: bool) -> Run {
    let dir = temp_cache("baseline");
    let run = with_stack(STACK, || {
        let mut session = if nav {
            Session::navigable_for_stack(STACK)
        } else {
            Session::for_stack(STACK)
        };
        session.use_library_check_cache(&dir);
        finish_run(session, source)
    });
    let _ = std::fs::remove_dir_all(&dir);
    run
}

pub(crate) enum Source {
    File(String, String),
    Project(String, PathBuf),
    /// Every library file, loaded up front.
    Library,
}

impl Source {
    fn name(&self) -> &str {
        match self {
            Source::File(n, _) | Source::Project(n, _) => n,
            Source::Library => "the whole library",
        }
    }
}

/// What a run gave: the dump, the cache's statistics, and the library
/// files it loaded.
struct Run {
    dump: String,
    /// The dump by name and the declarations' hashes ([`dump_by_name`]),
    /// and the definitions' paths in the order they were made; of a target
    /// ([`target_run`]) neither.
    by_name: String,
    made: Vec<String>,
    /// The steps taken outside every operation, which `--timings` adds to
    /// each declaration checked after them; of a target 0.
    steps_outside: u64,
    stats: Stats,
    loaded: usize,
    /// What the session's journal did and holds at the end.
    journal: JournalStats,
}

/// Loads `source` in a new session (navigation recorded or not), through
/// the cache in `cache` if there is one.
fn run(source: &Source, nav: bool, cache: Option<&Path>) -> Run {
    with_stack(STACK, || run_here(source, nav, cache, None, None))
}

/// [`run`], with glued evaluation set to `glue` after the session is made
/// (so the core, loaded then, is the same as in every other run).
fn run_with_glue(source: &Source, nav: bool, cache: Option<&Path>, glue: bool) -> Run {
    with_stack(STACK, || run_here(source, nav, cache, Some(glue), None))
}

/// [`run`], on this thread.
/// With `refuse`, the replay of an entry declaring that full path is
/// refused right after its group is admitted
/// (`Elaborator::refuse_replays_after`).
fn run_here(
    source: &Source,
    nav: bool,
    cache: Option<&Path>,
    glue: Option<bool>,
    refuse: Option<&str>,
) -> Run {
    let mut session = if nav {
        Session::navigable_for_stack(STACK)
    } else {
        Session::for_stack(STACK)
    };
    if let Some(path) = refuse {
        session.elab.refuse_replays_after(path);
    }
    if let Some(glue) = glue {
        session.elab.options.glue = glue;
    }
    if let Some(dir) = cache {
        session.use_check_cache(dir);
    }
    finish_run(session, source)
}

/// Loads `source` in `session`, made and set up by the caller.
fn finish_run(mut session: Session, source: &Source) -> Run {
    let result: Result<(), Vec<Diagnostic>> = match source {
        Source::File(name, text) => session.load(name, text).map(|_| ()),
        Source::Project(name, path) => session
            .load_project(&DiskFiles { root: path.clone() }, name, &Target::Everything)
            .map(|_| ()),
        Source::Library => session.elab.load_all_libraries(),
    };
    let steps_outside = {
        let budget = &session.elab.ev().machine.budget;
        let all = budget.total_work();
        let _op = budget.operation(stitchwort_core::Limits::for_stack(STACK));
        all - budget.total_work()
    };
    let mut dump = canonical_dump(&session.elab);
    let diagnostics = match &result {
        Ok(()) => session.warnings.clone(),
        Err(ds) => ds.clone(),
    };
    let mut by_name = dump_by_name(&session);
    for dump in [&mut dump, &mut by_name] {
        dump.push_str(&format!("accepted {}\n", result.is_ok()));
        for d in &diagnostics {
            dump.push_str(&render(&session.sources, d, false));
        }
    }
    Run {
        dump,
        by_name,
        made: made(&session),
        steps_outside,
        stats: session.elab.check_cache_stats(),
        loaded: session.elab.loaded_library_files().len(),
        journal: session.elab.journal_stats(),
    }
}

/// The first line where two dumps differ, with a little context.
fn first_difference(a: &str, b: &str) -> String {
    for (i, (x, y)) in a.lines().zip(b.lines()).enumerate() {
        if x != y {
            return format!("line {i}:\n  fresh: {x}\n  warm:  {y}");
        }
    }
    format!(
        "one is a prefix of the other ({} and {} lines)",
        a.lines().count(),
        b.lines().count()
    )
}

/// Loads `source` fresh, then twice through a new cache (cold, then warm),
/// and checks the warm run loaded every library file from the cache and
/// gave the same dump as the fresh one. So did the cold one, which wrote
/// the entries.
pub(crate) fn assert_cache_changes_nothing(source: &Source, nav: bool) {
    let n = source.name();
    let dir = temp_dir("diff");
    let fresh = run(source, nav, None);
    let cold = run(source, nav, Some(&dir));
    let warm = run(source, nav, Some(&dir));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        cold.dump == fresh.dump,
        "{n} (nav {nav}): writing the cache changed the result: {}",
        first_difference(&fresh.dump, &cold.dump)
    );
    assert_eq!(cold.stats.hits, 0, "{n}: a new cache had entries");
    assert_eq!(
        (cold.stats.written, cold.stats.uncacheable),
        (fresh.loaded, 0),
        "{n}: a library file loaded wasn't written"
    );
    let what = format!("{n} (nav {nav}): loading from the cache changed the result");
    assert_same_but_for_times(&what, &fresh, &warm);
    assert_eq!(
        (warm.stats.hits, warm.stats.misses),
        (fresh.loaded, 0),
        "{n} (nav {nav}): the warm run elaborated a cacheable library file"
    );
    // Every project namespace checked without errors was written, and
    // loaded from the cache the next time; those with errors were
    // elaborated both times.
    assert_eq!(
        cold.stats.namespace_uncacheable, 0,
        "{n}: a namespace can't be cached"
    );
    assert_eq!(
        (warm.stats.namespace_hits, warm.stats.namespace_misses),
        (
            cold.stats.namespace_written,
            cold.stats.namespace_misses - cold.stats.namespace_written
        ),
        "{n} (nav {nav}): the warm run elaborated a namespace it had written"
    );
    assert_eq!(
        (cold.stats.late_misses, warm.stats.late_misses),
        (0, 0),
        "{n} (nav {nav}): a replay failed part way"
    );
    assert_eq!(
        (cold.stats.refused, warm.stats.refused),
        (0, 0),
        "{n} (nav {nav}): the kernel refused a replayed entry"
    );
    if matches!(source, Source::Project(..)) && fresh.dump.contains("\naccepted true\n") {
        assert!(
            warm.stats.namespace_hits > 0,
            "{n} (nav {nav}): no namespace came from the cache"
        );
    }
}

#[test]
fn the_whole_library_loads_the_same_from_the_cache() {
    assert_cache_changes_nothing(&Source::Library, false);
}

#[test]
fn the_whole_library_loads_the_same_from_the_cache_with_navigation() {
    assert_cache_changes_nothing(&Source::Library, true);
}

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

fn example_files(dir: &str) -> Vec<Source> {
    let Ok(entries) = std::fs::read_dir(examples_dir().join(dir)) else {
        return Vec::new();
    };
    let mut paths: Vec<PathBuf> = entries
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "sw"))
        .collect();
    paths.sort();
    paths
        .into_iter()
        .map(|p| {
            Source::File(
                format!("{dir}/{}", p.file_name().unwrap().to_string_lossy()),
                std::fs::read_to_string(&p).unwrap(),
            )
        })
        .collect()
}

fn example_projects(dir: &str) -> Vec<Source> {
    let root = examples_dir().join("projects").join(dir);
    let Ok(entries) = std::fs::read_dir(&root) else {
        return Vec::new();
    };
    let mut dirs: Vec<PathBuf> = entries
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    dirs.into_iter()
        .map(|p| Source::Project(p.file_name().unwrap().to_string_lossy().to_string(), p))
        .collect()
}

/// Every example: files and projects, accepted and rejected. Outside the
/// all tier, a fixed sample chosen by name ([`tier_sample_by`]: about every
/// eighth in broad).
pub(crate) fn examples() -> Vec<Source> {
    let mut sources = Vec::new();
    for dir in ["accept", "extract", "reject", "soundness"] {
        sources.extend(example_files(dir));
    }
    sources.extend(example_projects("accept"));
    sources.extend(example_projects("reject"));
    assert!(!sources.is_empty());
    tier_sample_by(sources, 8, Source::name)
}

/// Gluing changes the terms elaboration checks (SW-1156: `Std.Nat.divModEq`'s
/// body keeps or unfolds the calls of its inner `Nat` operations), so the
/// key has to keep a glued entry from being replayed into an unglued run.
/// The cold run fills a cache glued; the warm one, unglued, must not load
/// any of it, and must give what a fresh unglued run gives.
#[test]
fn the_cache_keeps_glued_results_from_an_unglued_run() {
    let path = examples_dir().join("accept/adder.sw");
    let source = Source::File(
        "accept/adder.sw".into(),
        std::fs::read_to_string(path).unwrap(),
    );
    let fresh = run_with_glue(&source, false, None, false);
    let dir = temp_dir("glue");
    let cold = run_with_glue(&source, false, Some(&dir), true);
    let warm = run_with_glue(&source, false, Some(&dir), false);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(cold.stats.hits, 0, "a new cache had entries");
    assert!(cold.stats.written > 0, "the glued run wrote nothing");
    assert_eq!(warm.stats.hits, 0, "the unglued run loaded a glued entry");
    assert!(
        warm.dump == fresh.dump,
        "the glued cache changed the unglued result: {}",
        first_difference(&fresh.dump, &warm.dump)
    );
}

/// SW-1072: an example that derives `Ord` over its own `DecEq`, with
/// navigation recorded, round-trips through the cache. Always runs, so the
/// quick tier covers it without the full example sweep.
#[test]
fn the_cache_changes_nothing_for_derive_ord_own_deceq() {
    let path = examples_dir().join("accept/derive-ord-own-deceq.sw");
    let source = Source::File(
        "accept/derive-ord-own-deceq.sw".into(),
        std::fs::read_to_string(&path).unwrap(),
    );
    par_map(STACK, &[source], |source| {
        assert_cache_changes_nothing(source, true);
    });
}

/// Opaque definitions and their `unfolding` lists are replayed through the
/// kernel (docs/proposals/opaque-definitions.md), whatever the sample.
#[test]
fn the_cache_replays_opaque_definitions() {
    let project = Source::Project(
        "opaque-across-namespaces".into(),
        examples_dir().join("projects/accept/opaque-across-namespaces"),
    );
    assert_cache_changes_nothing(&project, false);
    assert_cache_changes_nothing(&project, true);
}

/// Readings (docs/proposals/bool-as-proposition.md §5) are replayed with
/// the namespace that declares them, and read the same from another,
/// whatever the sample.
#[test]
fn the_cache_replays_readings() {
    let project = Source::Project(
        "readings-across-namespaces".into(),
        examples_dir().join("projects/accept/readings-across-namespaces"),
    );
    assert_cache_changes_nothing(&project, false);
}

/// Functions a namespace adds to another namespace's type are replayed with
/// the keys they stand for (docs/proposals/extending-types.md), whatever
/// the sample.
#[test]
fn the_cache_replays_extensions() {
    let project = Source::Project(
        "extension-visibility".into(),
        examples_dir().join("projects/accept/extension-visibility"),
    );
    assert_cache_changes_nothing(&project, false);
    assert_cache_changes_nothing(&project, true);
}

/// `P.Spec` adds a function to `P`'s type, but its `import P` brings the
/// namespace whose own error says `P` can't see the addition. `P.Spec` is
/// checked and not written (SW-2951); the differential test must not read
/// that as an entry that can't be encoded.
#[test]
fn the_cache_changes_nothing_for_extension_in_owner() {
    let project = Source::Project(
        "extension-in-owner".into(),
        examples_dir().join("projects/reject/extension-in-owner"),
    );
    assert_cache_changes_nothing(&project, true);
}

/// Parameter defaults are replayed from the cache: the defaulting table of
/// each definition, and calls in a namespace checked afresh against a
/// cached one that leave a defaulted parameter out; with navigation, the
/// defaults each call used, for hover.
#[test]
fn the_cache_replays_parameter_defaults() {
    let source = examples_dir().join("projects/accept/param-defaults-across-namespaces");
    let project = Source::Project("param-defaults-across-namespaces".into(), source.clone());
    assert_cache_changes_nothing(&project, false);
    assert_cache_changes_nothing(&project, true);

    let copy = temp_dir("param-defaults-project");
    std::fs::create_dir_all(copy.join("src")).unwrap();
    for file in ["stitchwort.yaml", "src/layout.sw", "src/report.sw"] {
        std::fs::copy(source.join(file), copy.join(file)).unwrap();
    }
    let cache = temp_dir("param-defaults-cache");
    let copied = Source::Project("param-defaults-copy".into(), copy.clone());
    let cold = run(&copied, false, Some(&cache));
    assert!(cold.dump.contains("\naccepted true\n"), "{}", cold.dump);
    let report = copy.join("src/report.sw");
    let mut text = std::fs::read_to_string(&report).unwrap();
    text.push_str("\ntheorem fourColumns: columns 4 = 7 := byComputing\n");
    std::fs::write(&report, text).unwrap();
    let warm = run(&copied, false, Some(&cache));
    let _ = std::fs::remove_dir_all(&copy);
    let _ = std::fs::remove_dir_all(&cache);
    assert!(warm.dump.contains("\naccepted true\n"), "{}", warm.dump);
    assert!(
        warm.stats.namespace_hits >= 1,
        "`Layout` wasn't loaded from the cache"
    );
    assert!(warm.dump.contains("\nparam defaults "));
    assert!(warm.dump.contains(" ParamDefaults {"));
}

/// An interface's dictionary has no record eta (D2502): a mark the
/// elaborator sets, which the kernel can't recompute, so the entry keeps
/// it. Replayed from the cache, the dictionary must neither get eta back
/// (`dictEta` is rejected warm as it is fresh) nor hash differently.
#[test]
fn the_cache_keeps_an_interface_without_eta() {
    let project = temp_dir("no-eta-project");
    std::fs::create_dir_all(project.join("src")).unwrap();
    std::fs::write(project.join("stitchwort.yaml"), "# Sizes and Use\n").unwrap();
    std::fs::write(
        project.join("src/sizes.sw"),
        "namespace Sizes\n\ninterface Sized (k: Type) =\n  { size: k → Nat }\n",
    )
    .unwrap();
    std::fs::write(
        project.join("src/use.sw"),
        "namespace Use\n\nimport Sizes (Sized)\n\n\
         theorem dictEta (s: Sized Nat): s = { size = s.size } := byComputing\n",
    )
    .unwrap();
    let source = Source::Project("no-eta".into(), project.clone());
    let fresh = run(&source, false, None);
    assert!(
        fresh.dump.contains("\naccepted false\n") && fresh.dump.contains("E-REFL"),
        "{}",
        fresh.dump
    );
    assert!(fresh.dump.contains(" record true eta false no_eta true "));
    assert_cache_changes_nothing(&source, false);

    // The dictionary's hash, computed afresh rather than taken from the
    // entry that was replayed.
    let sized_hash = |cache: Option<&Path>| {
        with_stack(STACK, || {
            let mut session = Session::for_stack(STACK);
            if let Some(dir) = cache {
                session.use_check_cache(dir);
            }
            let _ = session.load_project(
                &DiskFiles {
                    root: project.clone(),
                },
                "no-eta",
                &Target::Everything,
            );
            let hits = session.elab.check_cache_stats().namespace_hits;
            let ev = session.elab.ev();
            ev.caches.hashes.borrow_mut().clear();
            let sized = (0..ev.env.datas().len())
                .map(stitchwort_core::DataId)
                .find(|&d| ev.env.data(d).path().to_string() == "Sizes.Sized")
                .expect("Sizes.Sized is declared");
            (stitchwort_core::hash::data_hash(&ev, sized).unwrap(), hits)
        })
    };
    let cache = temp_dir("no-eta-cache");
    let (cold, _) = sized_hash(Some(&cache));
    let (warm, hits) = sized_hash(Some(&cache));
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&cache);
    assert_eq!(hits, 1, "`Sizes` wasn't loaded from the cache");
    assert_eq!(cold, warm, "the dictionary hashes differently warm");
}

/// `@[tailrec]` is a flag of the definition, kept in the entry: a namespace
/// loaded from the cache has it on the definition, local `go` included (the
/// dump lists it, so the warm dump must equal the fresh one).
#[test]
fn the_cache_replays_tailrec() {
    let project = Source::Project(
        "tailrec-namespace".into(),
        examples_dir().join("projects/accept/tailrec-namespace"),
    );
    assert_cache_changes_nothing(&project, false);
    let fresh = run(&project, false, None);
    assert!(fresh.dump.contains(" tailrec true "), "{}", fresh.dump);
}

#[test]
fn the_cache_changes_nothing_for_the_aoc_project() {
    if !all_tier("the_cache_changes_nothing_for_the_aoc_project") {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let aoc = Source::Project("aoc".to_string(), root);
    // With and without navigation recorded: independent, so side by side.
    par_map(STACK, &[false, true], |&nav| {
        assert_cache_changes_nothing(&aoc, nav);
    });
}

/// A program that loads a few library files.
fn small_program() -> Source {
    let path = examples_dir().join("accept/day2-chunks.sw");
    Source::File(
        "day2-chunks.sw".to_string(),
        std::fs::read_to_string(path).unwrap(),
    )
}

/// The entries in a cache directory.
fn entries(dir: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = std::fs::read_dir(dir.join("check"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.file_name().is_some_and(|n| n != "header"))
        .collect();
    out.sort();
    out
}

#[test]
fn a_corrupt_entry_is_a_miss_and_is_rewritten() {
    let source = small_program();
    let dir = temp_dir("corrupt");
    let fresh = run(&source, false, None);
    run(&source, false, Some(&dir));
    let files = entries(&dir);
    assert!(!files.is_empty());
    // One byte changed in the middle of each entry.
    let mut originals = Vec::new();
    for path in &files {
        let mut bytes = std::fs::read(path).unwrap();
        originals.push(bytes.clone());
        let at = bytes.len() / 2;
        bytes[at] ^= 0x55;
        std::fs::write(path, bytes).unwrap();
    }
    let again = run(&source, false, Some(&dir));
    assert_eq!(again.dump, fresh.dump);
    assert_eq!(
        (again.stats.hits, again.stats.misses, again.stats.written),
        (0, files.len(), files.len())
    );
    for (path, original) in files.iter().zip(&originals) {
        assert_eq!(
            &std::fs::read(path).unwrap(),
            original,
            "rewritten as it was"
        );
    }
    // Cut short, the same.
    for path in &files {
        let bytes = std::fs::read(path).unwrap();
        std::fs::write(path, &bytes[..bytes.len() / 3]).unwrap();
    }
    let again = run(&source, false, Some(&dir));
    assert_eq!(again.dump, fresh.dump);
    assert_eq!(again.stats.hits, 0);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn entries_from_another_cache_directory_are_misses() {
    let source = small_program();
    let (a, b) = (temp_dir("salt-a"), temp_dir("salt-b"));
    run(&source, false, Some(&a));
    run(&source, false, Some(&b));
    // The entries of `a` copied over `b`'s: same names, other salt.
    for path in entries(&a) {
        std::fs::copy(&path, b.join("check").join(path.file_name().unwrap())).unwrap();
    }
    let again = run(&source, false, Some(&b));
    assert_eq!(again.stats.hits, 0);
    assert_eq!(again.stats.misses, again.loaded);
    // And `b` rewrote them, so they load now.
    let warm = run(&source, false, Some(&b));
    assert_eq!(warm.stats.hits, warm.loaded);
    let _ = std::fs::remove_dir_all(&a);
    let _ = std::fs::remove_dir_all(&b);
}

/// A program that uses a lemma of `Bag/Time.sw`, whose statements name
/// `List.foldLeft.time` without loading `List/Time.sw`.
const BAG_TIME: &str = "\
import Std (Bag)

theorem entriesCost ∀ (bag: Bag Nat): Bag.entries.time bag ≤ 2 * bag.entries.length + 7 :=
  arithmetic [Bag.entriesTimeIs bag]
";

/// [`BAG_TIME`], and a lemma of `List/Time.sw` about `List.foldLeft.time`
/// used on a goal that names it.
const BAG_AND_LIST_TIME: &str = "\
import Std (Bag, List, Nat)

theorem entriesCost ∀ (bag: Bag Nat): Bag.entries.time bag ≤ 2 * bag.entries.length + 7 :=
  arithmetic [Bag.entriesTimeIs bag]

theorem foldCost ∀ (xs: List Nat):
    List.foldLeft.time xs 0 (acc x => acc + x) (acc x => 1) ≤ 2 * xs.length + 1 :=
  let h := List.foldLeftTimeAtMost xs 0 (acc x => acc + x) (acc x => 1) 1 (acc x => Nat.leRefl 1)
  arithmetic [h]
";

/// `Bag/Time.sw` and `List/Time.sw` both name `List.foldLeft.time`, and
/// neither needs the other. An entry of `Bag/Time.sw` that holds it, written
/// by a run that loaded nothing else naming it, gives it two identities
/// beside the one a later run has made for `List/Time.sw`, and `arithmetic`
/// couldn't use the lemma about one on a goal about the other (SW-5727). So
/// it is in neither's entry (SW-9003), and the later run reads the first's.
#[test]
fn a_time_function_in_an_entry_is_not_made_twice() {
    let one = Source::File("one.sw".to_string(), BAG_TIME.to_string());
    let both = Source::File("both.sw".to_string(), BAG_AND_LIST_TIME.to_string());
    let dir = temp_dir("time-twice");
    let accepted = |run: &Run| run.dump.contains("accepted true\n");
    let fresh = run(&both, false, None);
    assert!(accepted(&fresh), "checks without a cache");
    let first = run(&one, false, Some(&dir));
    assert!(accepted(&first));
    let after = run(&both, false, Some(&dir));
    assert!(
        accepted(&after),
        "after a run that wrote `Bag/Time.sw`'s entry:\n{}",
        after.dump.rsplit("accepted ").next().unwrap_or_default()
    );
    assert_eq!(after.stats.hits, first.loaded, "an entry was refused");
    // The entries load whether or not the session has made it.
    for source in [&both, &one] {
        let warm = run(source, false, Some(&dir));
        assert!(accepted(&warm), "{}", source.name());
        assert_eq!(
            (warm.stats.hits, warm.stats.misses),
            (warm.loaded, 0),
            "{}",
            source.name()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `List.foldLeft.time`, which `Bag/Time.sw` was the first to name, is in no
/// library file's entry (SW-9003), and a program read from the cache that
/// names it finds it all the same, itself or in `Bag/Time.sw`'s lemmas: with
/// the hash and the answer it has from the library's source, in a command's
/// session and in the editor's.
#[test]
fn a_time_function_in_no_entry_is_found_by_every_reader() {
    let one = Source::File("one.sw".to_string(), BAG_TIME.to_string());
    let names = format!(
        "{}\ndef cost (xs: List Nat): Nat := List.foldLeft.time xs 0 (acc x => acc + x) (acc x => 1)\n\n\
         theorem costSame: cost [1, 2, 3] = cost [4, 5, 6] := byComputing\n",
        BAG_TIME.replace("(Bag)", "(Bag, List, Nat)")
    );
    let names = Source::File("names.sw".to_string(), names);
    let makes: [fn(usize) -> Session; 2] = [Session::for_stack, Session::editor_for_stack];
    for make in makes {
        let load = |source: &Source, cache: Option<&Path>| {
            with_stack(STACK, || {
                let mut session = make(STACK);
                if let Some(cache) = cache {
                    session.use_check_cache(cache);
                }
                finish_run(session, source)
            })
        };
        let dir = temp_dir("time-readers");
        load(&one, Some(&dir));
        let fresh = load(&names, None);
        assert!(fresh.dump.contains("accepted true\n"), "{}", fresh.dump);
        assert!(fresh.by_name.contains("hash def Std.List.foldLeft.time "));
        let read = load(&names, Some(&dir));
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!((read.stats.hits, read.stats.misses), (read.loaded, 0));
        assert_same_but_for_times("from the cache", &fresh, &read);
        // Making the time functions, 13,471 steps here, is an operation of
        // its own, so no declaration is charged. Reading entries leaves a
        // few steps outside every operation all the same (144; SW-8951).
        assert!(read.steps_outside < 1_000, "{}", read.steps_outside);
    }
}

/// What a program makes (its declarations, listed by the hash snapshots)
/// depends on its source alone: a time function that an earlier run's entry
/// held, or that another file made first, is neither made again nor
/// dropped. The hash snapshot of `cost-pilot` listed
/// `Std.List.reverseOnto.time` or not by what the test cache held (SW-5616).
#[test]
fn what_a_program_declares_does_not_depend_on_the_cache() {
    let one = Source::File("one.sw".to_string(), BAG_TIME.to_string());
    let both = Source::File("both.sw".to_string(), BAG_AND_LIST_TIME.to_string());
    let dir = temp_dir("declares-same");
    let fresh = run(&both, false, None);
    assert!(
        run(&one, false, Some(&dir))
            .dump
            .contains("accepted true\n")
    );
    for source in [&both, &both] {
        let warm = run(source, false, Some(&dir));
        assert_same_but_for_times("from the cache", &fresh, &warm);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `Bee.pushInto` changes the array inside its `Option` parameter, so a
/// caller passing a shared one is charged the copy through
/// `Bee.pushInto.%copy0_1c0`, made with `Bee.pushInto.time` by whichever
/// namespace first needs it (SW-7071).
const COPY_BEE: &str = "namespace Bee\nimport Std (Array, Nat, Option)\n\n\
def pushInto (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with\n  \
| Some a => Some (a.push i)\n  | None => None\n\n\
def sizeOf (state: Option (Array Nat)): Nat := match state with\n  | Some a => a.size\n  | None => 0\n";

/// A namespace whose time theorem charges `Bee.pushInto`'s copy.
fn copy_caller(namespace: &str) -> String {
    format!(
        "namespace {namespace}\nimport Bee (pushInto, sizeOf)\nimport Std (Array, Nat, Option)\n\n\
def keep (state: Option (Array Nat)): Nat := sizeOf (pushInto state 0) + sizeOf state\n\n\
theorem keepCopies: keep.time (Some (Array.replicate 3 0)) = 12 := byComputing\n"
    )
}

/// A project of `Bee` and the callers `names`.
fn copy_project(names: &[&str]) -> (Source, PathBuf) {
    let dir = temp_dir("copy-helper-project");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "# Copy helpers\n").unwrap();
    std::fs::write(dir.join("src/bee.sw"), COPY_BEE).unwrap();
    for name in names {
        std::fs::write(
            dir.join(format!("src/{}.sw", name.to_lowercase())),
            copy_caller(name),
        )
        .unwrap();
    }
    (Source::Project("copy-helpers".into(), dir.clone()), dir)
}

/// A copy helper is made on demand with its definition's time function,
/// by whichever namespace needs it first, so an entry may hold it. Checked
/// in every order through one cache (`Aye` alone, `Cee` alone, then both),
/// the project means what it means fresh, and once rewritten replays with
/// no miss (SW-7071 review, B2). The first run with both elaborates `Cee`
/// again: its entry holds `Bee`'s time functions, which `Aye`'s made
/// already, as for any time function (SW-5727).
#[test]
fn a_copy_helper_made_by_another_namespace_replays() {
    let cache = temp_dir("copy-helper-cache");
    let (both, both_dir) = copy_project(&["Aye", "Cee"]);
    let fresh = run(&both, false, None);
    assert!(fresh.dump.contains("\naccepted true\n"), "{}", fresh.dump);
    let mut dirs = vec![both_dir];
    for names in [&["Aye"][..], &["Cee"][..]] {
        let (source, dir) = copy_project(names);
        let one = run(&source, false, Some(&cache));
        assert!(
            one.dump.contains("\naccepted true\n"),
            "{names:?}: {}",
            one.dump
        );
        dirs.push(dir);
    }
    let first = run(&both, false, Some(&cache));
    let warm = run(&both, false, Some(&cache));
    for dir in dirs {
        let _ = std::fs::remove_dir_all(dir);
    }
    let _ = std::fs::remove_dir_all(&cache);
    for (what, r) in [("first", &first), ("warm", &warm)] {
        assert!(
            r.dump == fresh.dump,
            "{what}: {}",
            first_difference(&fresh.dump, &r.dump)
        );
        assert_eq!(r.stats.refused, 0, "{what}");
    }
    assert_eq!(
        (warm.stats.namespace_misses, warm.stats.misses),
        (0, 0),
        "{:?}",
        warm.stats
    );
}

/// A bundle of the library files `source` loads, as the build would make
/// it for the whole library.
fn bundle_of(source: &Source) -> std::sync::Arc<LibraryBundle> {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        let recorder = std::rc::Rc::new(BundleRecorder::default());
        session.elab.set_check_cache(recorder.clone());
        finish_run(session, source);
        std::sync::Arc::new(recorder.finish(Default::default()))
    })
}

/// A bundle can't be rewritten as a cache directory is, so a reader that
/// makes `List.foldLeft.time` before the entry holding it arrives (it
/// loads `List/Time.sw`, which the bundle's maker didn't) misses that
/// entry every time (SW-5807). No entry is made holding one (SW-9003):
/// `with_time_functions_apart` finds none to rewrite, and every entry loads
/// in that reader too.
#[test]
fn a_bundle_holds_no_other_files_time_function() {
    let one = Source::File("one.sw".to_string(), BAG_TIME.to_string());
    let both = Source::File("both.sw".to_string(), BAG_AND_LIST_TIME.to_string());
    let reads = |bundle: &Arc<LibraryBundle>, source: &Source, apart: bool| {
        with_stack(STACK, || {
            let mut session = Session::for_stack(STACK);
            session.elab.set_time_functions_apart(apart);
            (session.elab).set_check_cache(Rc::new(BundleStore(bundle.clone())));
            finish_run(session, source)
        })
    };
    let accepted = |run: &Run| run.dump.contains("accepted true\n");
    let made = bundle_of(&one);
    // Every entry loads for `both`; its misses are the files that `one`
    // doesn't load.
    let read = reads(&made, &both, false);
    assert!(accepted(&read));
    assert_eq!(
        (read.stats.hits, read.stats.misses),
        (made.len(), read.loaded - made.len())
    );
    let (confirmed, entries) = with_stack(STACK, || {
        let session = Session::for_stack(STACK);
        with_time_functions_apart(made.clone(), session, 0, |session| {
            session.load("one.sw", BAG_TIME).is_ok()
        })
        .unwrap()
    });
    assert_eq!((confirmed.len(), entries), (made.len(), 0));
    // And the bundle's maker reads all of it, none a miss for holding
    // another file's time function.
    for apart in [false, true] {
        let again = reads(&made, &one, apart);
        assert!(accepted(&again));
        assert_eq!((again.stats.hits, again.stats.misses), (made.len(), 0));
    }
}

#[test]
fn an_installed_bundle_serves_a_directory_that_has_no_entry_and_is_not_copied_in() {
    let source = small_program();
    let bundle = bundle_of(&source);
    assert!(!bundle.is_empty());
    let dir = temp_dir("installed");
    let run = with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session.elab.set_check_cache(std::rc::Rc::new(
            CheckCache::at(&dir).with_installed(bundle),
        ));
        finish_run(session, &source)
    });
    assert_eq!(run.stats.hits, run.loaded, "{:?}", run.stats);
    assert_eq!(run.stats.misses, 0);
    // Nothing was checked, so nothing was written.
    assert!(entries(&dir).is_empty());
    // And without the bundle the same directory is a plain cold one.
    let cold = with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session
            .elab
            .set_check_cache(std::rc::Rc::new(CheckCache::at(&dir).without_installed()));
        finish_run(session, &source)
    });
    assert_eq!(cold.stats.hits, 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// [`bundle_of`] for the language server's sessions (`+nav+ty`).
fn editor_bundle_of(source: &Source) -> std::sync::Arc<LibraryBundle> {
    with_stack(STACK, || {
        let mut session = Session::editor_for_stack(STACK);
        let recorder = std::rc::Rc::new(BundleRecorder::default());
        session.elab.set_check_cache(recorder.clone());
        finish_run(session, source);
        std::sync::Arc::new(recorder.finish(Default::default()))
    })
}

#[test]
fn a_bundle_with_the_editors_modes_serves_the_language_servers_sessions() {
    let source = small_program();
    let cli = bundle_of(&source);
    let editor = editor_bundle_of(&source);
    // Another mode's entries are other units: merging adds, never replaces.
    let both = std::sync::Arc::new(LibraryBundle::merged(&cli, &editor));
    assert_eq!(both.len(), cli.len() + editor.len());
    assert!(!editor.is_empty());
    let dir = temp_dir("installed-editor");
    let served_by = |bundle: &std::sync::Arc<LibraryBundle>, editor_mode: bool| {
        with_stack(STACK, || {
            let mut session = if editor_mode {
                Session::editor_for_stack(STACK)
            } else {
                Session::for_stack(STACK)
            };
            session.elab.set_check_cache(std::rc::Rc::new(
                CheckCache::at(&dir).with_installed(bundle.clone()),
            ));
            finish_run(session, &source)
        })
    };
    // The server's mode: every library file loaded is a hit (not merely
    // "no misses", which a key that never matched would also show as zero
    // hits and a full check), and nothing is written to the folder.
    let run = served_by(&both, true);
    assert!(run.stats.hits > 0, "{:?}", run.stats);
    assert_eq!(run.stats.hits, run.loaded, "{:?}", run.stats);
    assert_eq!(run.stats.misses, 0);
    assert!(entries(&dir).is_empty());
    // The CLI's mode still is served from the same bundle.
    let cli_run = served_by(&both, false);
    assert_eq!(cli_run.stats.hits, cli_run.loaded, "{:?}", cli_run.stats);
    // And the CLI's entries alone don't serve the server: that was the gap.
    let before = served_by(&cli, true);
    assert_eq!(before.stats.hits, 0, "{:?}", before.stats);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_bundle_beside_an_executable_is_read_only_for_this_build() {
    let source = small_program();
    let bundle = bundle_of(&source);
    let root = temp_dir("installed-beside");
    let (bin, share) = (root.join("bin"), root.join("share/stitchwort"));
    std::fs::create_dir_all(&bin).unwrap();
    std::fs::create_dir_all(&share).unwrap();
    let exe = bin.join("stitchwort");
    // None where nothing is installed (a checkout's build).
    assert!(LibraryBundle::installed_beside(&exe).is_none());
    let good = bundle.encode();
    std::fs::write(share.join("std.cache"), &good).unwrap();
    let read = LibraryBundle::installed_beside(&exe).expect("this build's bundle");
    assert_eq!(read.id(), bundle.id());
    // The same bytes with another build's fingerprint (the compiler string
    // starts after the magic and its 8-byte length) aren't read.
    let mut other = good.clone();
    let at = LibraryBundle::MAGIC_LEN + 8 + 9;
    other[at] ^= 1;
    std::fs::write(share.join("std.cache"), &other).unwrap();
    assert!(LibraryBundle::installed_beside(&exe).is_none());
    let _ = std::fs::remove_dir_all(&root);
}

#[cfg(unix)]
#[test]
fn a_bundle_beside_a_link_to_the_executable_is_not_read() {
    let source = small_program();
    let bundle = bundle_of(&source);
    let root = temp_dir("installed-link");
    let real = root.join("real");
    let other = root.join("other");
    for d in [&real, &other] {
        std::fs::create_dir_all(d.join("bin")).unwrap();
        std::fs::create_dir_all(d.join("share/stitchwort")).unwrap();
    }
    std::fs::write(real.join("bin/stitchwort"), b"").unwrap();
    // A bundle beside the link only.
    std::os::unix::fs::symlink(real.join("bin/stitchwort"), other.join("bin/stitchwort")).unwrap();
    std::fs::write(other.join("share/stitchwort/std.cache"), bundle.encode()).unwrap();
    let link = other.join("bin/stitchwort");
    assert!(LibraryBundle::installed_for(&link).is_none());
    // One beside the real binary is read, through the link too.
    std::fs::write(real.join("share/stitchwort/std.cache"), bundle.encode()).unwrap();
    assert!(LibraryBundle::installed_for(&link).is_some());
    assert!(LibraryBundle::installed_for(&real.join("bin/stitchwort")).is_some());
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn installed_hits_go_through_the_kernel_under_recheck() {
    let source = small_program();
    let bundle = bundle_of(&source);
    let dir = temp_dir("installed-recheck");
    let run = with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session.elab.set_recheck(true);
        session.elab.set_check_cache(std::rc::Rc::new(
            CheckCache::at(&dir).with_installed(bundle),
        ));
        finish_run(session, &source)
    });
    assert!(run.stats.hits > 0);
    assert_eq!(run.stats.rechecked, run.stats.hits, "{:?}", run.stats);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_entry_under_another_key_is_a_miss() {
    let source = small_program();
    let dir = temp_dir("key");
    run(&source, false, Some(&dir));
    let files = entries(&dir);
    assert!(files.len() >= 2, "{files:?}");
    // Each entry's bytes under the next one's name.
    let bytes: Vec<Vec<u8>> = files.iter().map(|p| std::fs::read(p).unwrap()).collect();
    for (i, path) in files.iter().enumerate() {
        std::fs::write(path, &bytes[(i + 1) % bytes.len()]).unwrap();
    }
    let again = run(&source, false, Some(&dir));
    assert_eq!(again.stats.hits, 0);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn navigation_has_entries_of_its_own() {
    let source = small_program();
    let dir = temp_dir("nav");
    let plain = run(&source, false, Some(&dir));
    let nav = run(&source, true, Some(&dir));
    assert_eq!(nav.stats.hits, 0, "an entry without navigation was used");
    assert_eq!(nav.stats.written, plain.stats.written);
    // Both kinds are kept.
    assert_eq!(run(&source, false, Some(&dir)).stats.misses, 0);
    assert_eq!(run(&source, true, Some(&dir)).stats.misses, 0);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A session with no entry of its own reads one that holds more, the
/// editor's where a command checks: it gives what it gives from source, and
/// writes nothing (SW-8974). The editor never reads one that holds less.
#[test]
fn a_session_reads_the_entries_that_hold_more_than_its_own() {
    let source = small_program();
    let editor = |cache: Option<&Path>| {
        with_stack(STACK, || {
            let mut session = Session::editor_for_stack(STACK);
            if let Some(dir) = cache {
                session.use_check_cache(dir);
            }
            finish_run(session, &source)
        })
    };
    let dir = temp_dir("fuller");
    let fresh = editor(Some(&dir));
    assert!(fresh.stats.written > 0);
    let left = entries(&dir);
    for nav in [false, true] {
        let from_source = run(&source, nav, None);
        let read = run(&source, nav, Some(&dir));
        assert_eq!(
            (read.stats.hits, read.stats.misses, read.stats.refused),
            (from_source.loaded, 0, 0),
            "nav {nav}"
        );
        let what = format!("nav {nav}: the editor's entries changed the result");
        assert_same_but_for_times(&what, &from_source, &read);
    }
    assert_eq!(entries(&dir), left);

    let less = temp_dir("less");
    run(&source, false, Some(&less));
    run(&source, true, Some(&less));
    let after = editor(Some(&less));
    assert_eq!(after.stats.hits, 0, "an entry that holds less was used");
    assert!(
        after.dump == fresh.dump,
        "{}",
        first_difference(&fresh.dump, &after.dump)
    );
    for d in [&dir, &less] {
        let _ = std::fs::remove_dir_all(d);
    }
}

/// A session whose core isn't the library index's copy of it keys on the
/// core it elaborated (docs/proposals/check-cache-trust.md §2.2, M1): it
/// replays nothing written under the standard core, and then finds its own.
#[test]
fn a_session_with_another_core_has_entries_of_its_own() {
    let source = small_program();
    let dir = temp_dir("core");
    let standard = run(&source, false, Some(&dir));
    assert!(standard.stats.written > 0);
    let other_core = || {
        with_stack(STACK, || {
            let prelude = format!(
                "{}\n-- Only in this test's core.\ndef sw4817Marker: Nat := 0\n",
                stitchwort_elab::prelude()
            );
            let mut session = Session::with_prelude(&prelude);
            session.elab.options.limits = stitchwort_core::Limits::for_stack(STACK);
            session.use_check_cache(&dir);
            finish_run(session, &source)
        })
    };
    let first = other_core();
    assert_eq!(
        first.stats.hits, 0,
        "an entry written under the standard core was replayed"
    );
    assert_eq!(first.stats.misses, first.loaded);
    let second = other_core();
    assert_eq!(second.stats.misses, 0);
    assert_eq!(second.stats.hits, second.loaded);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn writing_an_entry_deletes_the_units_older_ones() {
    let source = small_program();
    let dir = temp_dir("evict");
    run(&source, false, Some(&dir));
    let files = entries(&dir);
    // An older entry of the same unit and build: another key.
    let name = files[0].file_name().unwrap().to_string_lossy().to_string();
    let (unit, _key) = name.rsplit_once('-').unwrap();
    let older = dir.join("check").join(format!("{unit}-{}", "0".repeat(64)));
    std::fs::write(&older, b"old").unwrap();
    // And an entry of another build, new and old.
    let other_new = dir.join("check").join("000000000000000000000000-std.X-00");
    std::fs::write(&other_new, b"other").unwrap();
    std::fs::remove_file(&files[0]).unwrap();
    let again = run(&source, false, Some(&dir));
    assert_eq!(again.stats.written, 1);
    assert!(!older.exists(), "the unit's older entry is gone");
    assert!(
        other_new.exists(),
        "another build's entry is kept for a day"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A library file that runs out of resources is marked loaded (its error
/// is the program's answer, E-RESOURCE), but no entry is written for it:
/// a later run elaborates it again and runs out again.
///
/// The library is checked under at least the default work, size and frame
/// limits whatever the session's (SW-3711), so only the stack limit, which
/// depends on the thread, can make one of its files run out. How much
/// stack the library's files need changes with std, so the test doesn't
/// name an amount: it doubles the limit from a tiny one until the first
/// that lets some files load but not all.
#[test]
fn a_file_that_runs_out_of_resources_is_not_written() {
    let attempt = |dir: &Path, stack: usize| {
        with_stack(STACK, || {
            let mut session = Session::for_stack(STACK);
            session.elab.options.limits.stack = stack;
            session.use_check_cache(dir);
            let result = session.elab.load_all_libraries();
            (
                result,
                session.elab.check_cache_stats(),
                session.elab.loaded_library_files().len(),
            )
        })
    };
    let mut stack = 16 * 1024;
    let (dir, errors, cold, loaded) = loop {
        assert!(stack <= STACK, "no stack limit made the library run out");
        let dir = temp_dir("resource");
        let (result, cold, loaded) = attempt(&dir, stack);
        match result {
            Err(errors) if cold.written > 0 => break (dir, errors, cold, loaded),
            _ => {
                let _ = std::fs::remove_dir_all(&dir);
                stack *= 2;
            }
        }
    };
    assert!(errors.iter().any(|d| d.code == "E-RESOURCE"), "{errors:?}");
    assert_eq!(cold.uncacheable, 0);
    assert_eq!(
        cold.written + 1,
        loaded,
        "every file but the one that ran out"
    );
    let (result, warm, _) = attempt(&dir, stack);
    assert!(result.is_err_and(|ds| ds.iter().any(|d| d.code == "E-RESOURCE")));
    assert_eq!((warm.hits, warm.misses), (cold.written, 1));
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- Project namespaces (stage 2) -------------------------------------

/// A project in a new folder: `files` are (path in it, text).
fn temp_project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = temp_dir(name);
    write_file(&dir, "stitchwort.yaml", "sources: [src]\n");
    for (path, text) in files {
        write_file(&dir, path, text);
    }
    dir
}

fn write_file(dir: &Path, path: &str, text: &str) {
    let full = dir.join(path);
    std::fs::create_dir_all(full.parent().unwrap()).unwrap();
    std::fs::write(full, text).unwrap();
}

/// A project of three namespaces: `B` uses `A`, and `C` uses neither.
const ABC: &[(&str, &str)] = &[
    (
        "src/A.sw",
        "namespace A\n\ndef one: Nat := 1\n\ntest \"one\" := one == 1\n",
    ),
    (
        "src/B.sw",
        "namespace B\n\nimport A (one)\n\ndef two: Nat := one + one\n",
    ),
    ("src/C.sw", "namespace C\n\ndef three: Nat := 3\n"),
];

/// Loads the project at `dir`, fresh and through the cache in `cache`, and
/// checks they agree; the cache's statistics.
fn fresh_and_cached(dir: &Path, cache: &Path) -> Stats {
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    let fresh = run_baseline(&source, true);
    let cached = run(&source, true, Some(cache));
    assert!(
        cached.dump == fresh.dump,
        "the cache changed the result: {}",
        first_difference(&fresh.dump, &cached.dump)
    );
    cached.stats
}

type CollectedEntries = Arc<Mutex<Vec<(String, String, [u8; 32], Vec<u8>)>>>;

/// Runs `source` with the store `make_store` gives the session, on the test's
/// stack (the store is made there too, since `LayeredStore` isn't `Send`).
fn run_with_store(source: &Source, make_store: impl FnOnce() -> LayeredStore + Send) -> Run {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session.elab.set_check_cache(Rc::new(make_store()));
        finish_run(session, source)
    })
}

/// SW-4871: a store with a sink collects the entries a check writes, and a
/// fresh store restores them: checking again replays every namespace (the
/// log has `Found`, never `Missing` or `Wrote`) and gives the same result.
/// An entry whose namespace's text then changes is not replayed.
#[test]
fn a_sink_collects_entries_that_a_fresh_store_restores() {
    use stitchwort_driver::check_cache::StoreEvent::{Found, Missing, Wrote};

    let dir = temp_project("restore", ABC);
    let source = Source::Project("p".to_string(), dir.clone());
    let collected: CollectedEntries = Arc::default();
    let sink = {
        let collected = collected.clone();
        EntrySink(Arc::new(
            move |root: &str, unit: &str, key: &[u8; 32], entry: &[u8]| {
                collected.lock().unwrap().push((
                    root.to_string(),
                    unit.to_string(),
                    *key,
                    entry.to_vec(),
                ));
            },
        ))
    };

    // The first store checks the project and its sink keeps what it wrote.
    let first_log: StoreLog = Default::default();
    let cold = run_with_store(&source, || {
        LayeredStore::new(Arc::new(LibraryBundle::default()))
            .with_sink("p", sink)
            .logging(first_log.clone())
    });
    for name in ["A", "B", "C"] {
        assert!(
            first_log
                .lock()
                .unwrap()
                .iter()
                .any(|(unit, event)| { unit.as_str() == format!("ns.{name}") && *event == Wrote }),
            "{name}: {:?}",
            first_log.lock().unwrap()
        );
    }
    let entries = collected.lock().unwrap().clone();
    assert_eq!(entries.len(), 3, "{entries:?}");
    assert!(entries.iter().all(|(root, ..)| root == "p"), "{entries:?}");

    // A fresh store restores them: every namespace is found, none written.
    let warm_log: StoreLog = Default::default();
    let warm = run_with_store(&source, || {
        let store = LayeredStore::new(Arc::new(LibraryBundle::default())).logging(warm_log.clone());
        for (_, unit, key, entry) in &entries {
            store.restore(unit, key, entry);
        }
        store
    });
    assert_eq!(
        warm.dump,
        cold.dump,
        "restoring the entries changed the result: {}",
        first_difference(&cold.dump, &warm.dump)
    );
    let log = warm_log.lock().unwrap();
    for name in ["A", "B", "C"] {
        assert!(
            log.iter()
                .any(|(unit, event)| { unit.as_str() == format!("ns.{name}") && *event == Found }),
            "{name}: {log:?}"
        );
    }
    assert!(
        !log.iter()
            .any(|(_, event)| *event == Missing || *event == Wrote),
        "a restored entry was elaborated again: {log:?}"
    );

    // A changed namespace has another key, so its old entry is not replayed;
    // the result is what a fresh run of the edited project gives.
    write_file(
        &dir,
        "src/A.sw",
        "namespace A\n\ndef one: Nat := \"oops\"\n\ntest \"one\" := one == 1\n",
    );
    let changed_log: StoreLog = Default::default();
    let changed = run_with_store(&source, || {
        let store =
            LayeredStore::new(Arc::new(LibraryBundle::default())).logging(changed_log.clone());
        for (_, unit, key, entry) in &entries {
            store.restore(unit, key, entry);
        }
        store
    });
    let fresh = run(&source, false, None);
    assert_eq!(
        changed.dump,
        fresh.dump,
        "a changed namespace replayed its old entry: {}",
        first_difference(&fresh.dump, &changed.dump)
    );
    let log = changed_log.lock().unwrap();
    assert!(
        log.iter()
            .any(|(unit, event)| unit.as_str() == "ns.A" && *event == Missing),
        "A's old entry was not looked for: {log:?}"
    );
    assert!(
        !log.iter()
            .any(|(unit, event)| unit.as_str() == "ns.A" && *event == Found),
        "A's old entry was replayed: {log:?}"
    );
    assert!(
        log.iter()
            .any(|(unit, event)| unit.as_str() == "ns.C" && *event == Found),
        "C should still be replayed: {log:?}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_edit_re_elaborates_the_namespace_and_what_uses_it() {
    let dir = temp_project("merkle", ABC);
    let cache = temp_cache("merkle-cache");
    let cold = fresh_and_cached(&dir, &cache);
    assert_eq!((cold.namespace_hits, cold.namespace_written), (0, 3));
    let warm = fresh_and_cached(&dir, &cache);
    assert_eq!((warm.namespace_hits, warm.namespace_misses), (3, 0));
    // A comment in `A` moves its positions only: `A` is elaborated again,
    // and `B`, which uses it, replayed (its key covers `A`'s digest).
    write_file(&dir, "src/A.sw", &format!("-- a comment\n{}", ABC[0].1));
    let edited = fresh_and_cached(&dir, &cache);
    assert_eq!((edited.namespace_hits, edited.namespace_misses), (2, 1));
    // A new body for `one`: `A` and `B` are elaborated again.
    write_file(&dir, "src/A.sw", &ABC[0].1.replace(":= 1\n", ":= 0 + 1\n"));
    let edited = fresh_and_cached(&dir, &cache);
    assert_eq!((edited.namespace_hits, edited.namespace_misses), (1, 2));
    // A comment in `B`: only `B`.
    write_file(&dir, "src/B.sw", &format!("-- a comment\n{}", ABC[1].1));
    let edited = fresh_and_cached(&dir, &cache);
    assert_eq!((edited.namespace_hits, edited.namespace_misses), (2, 1));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `B` names the time function of `A`'s `Pair2.sum`, which `B` makes, so
/// `B`'s entry holds a position in `A`'s file (rule 4 of
/// interface-digest-cache.md §1.4). `C` uses neither.
const TIMED: &[(&str, &str)] = &[
    (
        "src/A.sw",
        "namespace A\n\ntype Pair2 = { x: Nat, y: Nat }\n\n\
         def Pair2.sum (p: Pair2): Nat := p.x + p.y\n",
    ),
    (
        "src/B.sw",
        "namespace B\nimport A (Pair2)\n\n\
         theorem sumTime: Pair2.sum.time { x = 1, y = 2 } = Pair2.sum.time { x = 1, y = 2 } := \
         byComputing\n",
    ),
    ("src/C.sw", "namespace C\n\ndef three: Nat := 3\n"),
];

/// An entry holding a position in another namespace's file misses when that
/// file changes, which may move the position, and only then: an edit to a
/// namespace neither uses leaves it replayed (SW-6310).
#[test]
fn a_position_in_another_namespaces_file_misses_only_when_that_file_changes() {
    let dir = temp_project("foreign", TIMED);
    let cache = temp_cache("foreign-cache");
    let cold = fresh_and_cached(&dir, &cache);
    assert_eq!((cold.namespace_hits, cold.namespace_written), (0, 3));
    // An edit to `C`: only `C`.
    write_file(&dir, "src/C.sw", &format!("-- a comment\n{}", TIMED[2].1));
    let edited = fresh_and_cached(&dir, &cache);
    assert_eq!((edited.namespace_hits, edited.namespace_misses), (2, 1));
    // A comment in `A` keeps its digest but moves `Pair2`: `B` too.
    write_file(&dir, "src/A.sw", &format!("-- a comment\n{}", TIMED[0].1));
    let edited = fresh_and_cached(&dir, &cache);
    assert_eq!((edited.namespace_hits, edited.namespace_misses), (1, 2));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `A` declares a test and its reading, `B` takes a fact apart through it,
/// `C` uses neither.
const READING: &[(&str, &str)] = &[
    (
        "src/A.sw",
        "namespace A\n\ntype Small (n: Nat): Prop = { below: n < 10 }\n\n\
         def small (n: Nat): Bool := n < 10\n\n\
         @[reading]\ntheorem smallReads (n: Nat): small n ↔ Small n := \
         { forward = h => { below = h }, backward = s => s.below }\n",
    ),
    (
        "src/B.sw",
        "namespace B\n\nimport A (small)\n\n\
         theorem below (n: Nat) (h: small n): n < 10 :=\n  match h with\n    | { below } => below\n",
    ),
    ("src/C.sw", "namespace C\n\ndef three: Nat := 3\n"),
];

/// A reading is declared with its test, so a namespace that reads through
/// it uses the namespace that declares it, whose key changes with it: an
/// edited reading checks again what reads through it.
#[test]
fn an_edited_reading_re_checks_what_reads_through_it() {
    let dir = temp_project("reading", READING);
    let cache = temp_cache("reading-cache");
    let cold = fresh_and_cached(&dir, &cache);
    assert_eq!((cold.namespace_hits, cold.namespace_written), (0, 3));
    let warm = fresh_and_cached(&dir, &cache);
    assert_eq!((warm.namespace_hits, warm.namespace_misses), (3, 0));
    // A comment in `B`: it is checked again, reading through `A`'s
    // reading as replayed from the cache.
    write_file(&dir, "src/B.sw", &format!("-- a comment\n{}", READING[1].1));
    let edited = fresh_and_cached(&dir, &cache);
    assert_eq!((edited.namespace_hits, edited.namespace_misses), (2, 1));
    // The reading no longer gives a record, so `B`'s record pattern fails.
    write_file(
        &dir,
        "src/A.sw",
        "namespace A\n\ndef small (n: Nat): Bool := n < 10\n\n\
         @[reading]\ntheorem smallReads (n: Nat): small n ↔ n < 10 := \
         { forward = h => h, backward = h => h }\n",
    );
    let edited = fresh_and_cached(&dir, &cache);
    assert_eq!((edited.namespace_hits, edited.namespace_misses), (1, 2));
    let source = Source::Project("p".to_string(), dir.clone());
    let again = run(&source, true, Some(&cache));
    assert!(
        again.dump.contains("accepted false") && again.dump.contains("B.sw"),
        "`B` should fail through the edited reading:\n{}",
        again
            .dump
            .lines()
            .rev()
            .take(20)
            .collect::<Vec<_>>()
            .join("\n")
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A check cancelled while it encodes an entry, as when another thread sets
/// the flag (a `check --jobs` fill halted by a worker's panic, or the
/// editor's next edit), writes nothing: the hashes the encoder computes
/// after that stop, and the entry would be written without them, its
/// interface digest differing from an uninterrupted check's (SW-4744).
#[test]
fn a_check_cancelled_while_an_entry_is_encoded_writes_nothing() {
    // `Option.map` is in a library file, not the core.
    let files = [(
        "src/A.sw",
        "namespace A\n\ndef two: Option Nat := (Some 1).map (n => n + 1)\n",
    )];
    let dir = temp_project("cancel-encoding", &files);
    let cache = temp_dir("cancel-encoding-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    let cancelled = || {
        with_stack(STACK, || {
            let mut session = Session::for_stack(STACK);
            session.elab.cancel_while_encoding_entries();
            session.use_check_cache(&cache);
            finish_run(session, &source).stats
        })
    };
    let namespace_entries = || {
        (entries(&cache).into_iter())
            .filter(|p| p.to_string_lossy().contains("-ns."))
            .collect::<Vec<_>>()
    };
    // Cold: the first library file the check finds fit to write.
    let cold = cancelled();
    assert!(cold.misses > 0, "{cold:?}");
    assert_eq!((cold.written, cold.namespace_written), (0, 0), "{cold:?}");
    // The library's entries from an uninterrupted check, the namespaces'
    // taken away: the first namespace.
    let whole = run(&source, false, Some(&cache)).stats;
    assert_eq!(whole.namespace_written, 1, "{whole:?}");
    for entry in namespace_entries() {
        std::fs::remove_file(entry).unwrap();
    }
    let warm = cancelled();
    assert!(warm.hits > 0, "{warm:?}");
    assert_eq!(warm.namespace_written, 0, "{warm:?}");
    assert!(namespace_entries().is_empty());
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `--recheck` computes a replayed namespace's digest again; a check
/// cancelled while it does so has no digest to compare, so it neither
/// reports a mismatch nor blanks the entry, which the next check replays
/// (SW-4750).
#[test]
fn a_recheck_cancelled_while_its_digest_is_computed_keeps_the_entry() {
    // A theorem: its interface hash isn't among those a replay notes, so
    // computing the digest again hashes it, and stops.
    let files = [(
        "src/A.sw",
        "namespace A\n\ndef one: Nat := 1\n\ntheorem oneIs: one = 1 := byComputing\n",
    )];
    let dir = temp_project("cancel-recheck", &files);
    let cache = temp_dir("cancel-recheck-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    let first = run(&source, true, Some(&cache)).stats;
    assert_eq!(first.namespace_written, 1, "{first:?}");
    let cancelled = with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        session.elab.cancel_while_encoding_entries();
        session.use_check_cache(&cache);
        session.elab.set_recheck(true);
        finish_run(session, &source).stats
    });
    assert_eq!(cancelled.digest_mismatches, 0, "{cancelled:?}");
    let again = run(&source, true, Some(&cache)).stats;
    assert_eq!(
        (again.namespace_hits, again.namespace_misses),
        (1, 0),
        "{again:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

#[test]
fn a_namespace_with_errors_is_not_written() {
    let dir = temp_project("errors", ABC);
    write_file(&dir, "src/C.sw", "namespace C\n\ndef three: Nat := True\n");
    let cache = temp_cache("errors-cache");
    let cold = fresh_and_cached(&dir, &cache);
    assert_eq!((cold.namespace_written, cold.namespace_uncacheable), (2, 0));
    let warm = fresh_and_cached(&dir, &cache);
    assert_eq!((warm.namespace_hits, warm.namespace_misses), (2, 1));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A namespace that uses one with an error is checked, but its entry isn't
/// written: its key would be keyed to the broken source, and writing it
/// would delete the entry the healthy source finds again (SW-2951).
#[test]
fn removing_an_error_finds_its_importers_earlier_entries() {
    let dir = temp_project("errors-removed", ABC);
    let cache = temp_cache("errors-removed-cache");
    let cold = fresh_and_cached(&dir, &cache);
    assert_eq!((cold.namespace_written, cold.namespace_uncacheable), (3, 0));
    // `A` gets an error in `bad`, which `B` doesn't use: `B` still checks,
    // with `A`'s new key, and is the one that must not be written.
    write_file(
        &dir,
        "src/A.sw",
        "namespace A\n\ndef one: Nat := 1\n\ndef bad: Nat := True\n\ntest \"one\" := one == 1\n",
    );
    let broken = fresh_and_cached(&dir, &cache);
    assert_eq!((broken.namespace_hits, broken.namespace_written), (1, 0));
    assert_eq!(broken.namespace_uncacheable, 0);
    assert_eq!(broken.namespace_waiting_on_error, 1);
    write_file(&dir, "src/A.sw", ABC[0].1);
    let fixed = fresh_and_cached(&dir, &cache);
    assert_eq!((fixed.namespace_hits, fixed.namespace_misses), (3, 0));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

#[test]
fn a_change_to_an_included_file_is_a_miss() {
    let dir = temp_project(
        "include",
        &[
            (
                "src/Day.sw",
                "namespace Day\n\ndef input: Text := include \"../input.txt\"\n\n\
                 test \"input\" := input == \"1\\n\"\n",
            ),
            ("input.txt", "1\n"),
        ],
    );
    let cache = temp_cache("include-cache");
    fresh_and_cached(&dir, &cache);
    assert_eq!(fresh_and_cached(&dir, &cache).namespace_hits, 1);
    write_file(&dir, "input.txt", "2\n");
    let changed = fresh_and_cached(&dir, &cache);
    assert_eq!((changed.namespace_hits, changed.namespace_misses), (0, 1));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// The configuration is in every key.
#[test]
fn a_changed_configuration_is_a_miss() {
    let dir = temp_project("config", ABC);
    let cache = temp_cache("config-cache");
    fresh_and_cached(&dir, &cache);
    write_file(&dir, "stitchwort.yaml", "# the same\nsources: [src]\n");
    let configured = fresh_and_cached(&dir, &cache);
    assert_eq!(configured.namespace_hits, 0);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// The list of namespaces isn't in the key: a namespace nothing asked
/// about, added or removed, leaves every other entry valid
/// (docs/proposals/cache-namespace-list.md).
#[test]
fn a_new_or_removed_unrelated_namespace_is_a_hit_for_the_others() {
    let dir = temp_project("unrelated", ABC);
    let cache = temp_cache("unrelated-cache");
    fresh_and_cached(&dir, &cache);
    write_file(&dir, "src/D.sw", "namespace D\n\ndef four: Nat := 4\n");
    let added = fresh_and_cached(&dir, &cache);
    assert_eq!(
        (
            added.namespace_hits,
            added.namespace_misses,
            added.namespace_written
        ),
        (3, 1, 1)
    );
    std::fs::remove_file(dir.join("src/D.sw")).unwrap();
    let removed = fresh_and_cached(&dir, &cache);
    assert_eq!((removed.namespace_hits, removed.namespace_misses), (3, 0));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `P.Own`'s `Parse.one` is its own nested name until a project namespace
/// starts `P.Own.Parse`: an empty `P.Own.Parse.Deep`, which nothing
/// imports, makes it unknown. The entry asked whether `P.Own.Parse` starts
/// a namespace, so it misses, and the warm check reports the error as a
/// fresh one does; `P.Types`, which asked nothing that changed, still hits.
#[test]
fn a_new_namespace_that_takes_over_a_nested_name_is_a_miss() {
    let dir = temp_project(
        "takeover",
        &[
            (
                "src/P/Own/Own.sw",
                "namespace P.Own\n\ndef Parse.one: Nat := 1\n\ndef two: Nat := Parse.one + 1\n",
            ),
            (
                "src/P/Types/Types.sw",
                "namespace P.Types\n\ndef three: Nat := 3\n",
            ),
        ],
    );
    let cache = temp_cache("takeover-cache");
    fresh_and_cached(&dir, &cache);
    write_file(
        &dir,
        "src/P/Own/Parse/Deep/Deep.sw",
        "namespace P.Own.Parse.Deep\n\ndef four: Nat := 4\n",
    );
    let source = Source::Project("p".to_string(), dir.clone());
    let fresh = run(&source, true, None);
    assert!(
        fresh.dump.contains("E-UNKNOWN-NAME"),
        "the new namespace takes `Parse` over: {}",
        fresh.dump
    );
    let added = fresh_and_cached(&dir, &cache);
    assert_eq!(added.namespace_hits, 1);
    assert_eq!(added.namespace_misses, 2);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

// ---- Different targets, one cache (SW-255) ------------------------------

/// `A` uses a library file, and so does `B`, which `B.Tests` uses. A whole
/// project check loads `std/Fin/Fin.sw` for `A`, before `B`; `B` on its
/// own (`run B.main`) has to load it itself.
const SPLIT: &[(&str, &str)] = &[
    (
        "src/A.sw",
        "namespace A\nimport Std (Fin)\n\ndef two: Fin 3 := Fin.ofNat 2\n",
    ),
    (
        "src/B/B.sw",
        "namespace B\nimport Std (Fin, IO)\n\ndef three: Fin 4 := Fin.ofNat 3\n\n\
         def main(): {IO} () := IO.print \"three is ${three}\"\n",
    ),
    (
        "src/B/Tests/Tests.sw",
        "namespace B.Tests\nimport B (three)\nimport Std (Fin)\n\n\
         test \"three\" := Fin.toNat three == 3\n",
    ),
];

fn target(names: &[&str]) -> Target {
    if names.is_empty() {
        Target::Everything
    } else {
        Target::Namespaces(names.iter().map(|n| n.to_string()).collect())
    }
}

/// Loads `target` of the project at `dir` (navigation recorded), through
/// the cache in `cache` if there is one, with every namespace replay made
/// to fail part way if `fail_late`; and the namespaces it checked.
fn run_target(
    dir: &Path,
    target: &Target,
    cache: Option<&Path>,
    fail_late: bool,
) -> (Run, Vec<String>) {
    run_target_recording(dir, target, cache, fail_late, false)
}

/// [`run_target`], also recording the type of every expression if `exprs`.
fn run_target_recording(
    dir: &Path,
    target: &Target,
    cache: Option<&Path>,
    fail_late: bool,
    exprs: bool,
) -> (Run, Vec<String>) {
    with_stack(STACK, || {
        run_target_here(dir, target, cache, fail_late, exprs, None)
    })
}

/// [`run_target_recording`], on this thread.
fn run_target_here(
    dir: &Path,
    target: &Target,
    cache: Option<&Path>,
    fail_late: bool,
    exprs: bool,
    refuse: Option<&str>,
) -> (Run, Vec<String>) {
    let mut session = Session::navigable_for_stack(STACK);
    if let Some(path) = refuse {
        session.elab.refuse_replays_after(path);
    }
    if exprs {
        session.elab.enable_expression_types();
    }
    if let Some(cache) = cache {
        session.use_check_cache(cache);
    }
    if fail_late {
        session.elab.fail_namespace_replays_late();
    }
    let files = DiskFiles {
        root: dir.to_path_buf(),
    };
    let result = session.load_project(&files, "p", target);
    let dump = canonical_dump(&session.elab);
    target_run(&mut session, result, dump)
}

/// What loading a target in `session` gave: `dump`, whether it was accepted
/// and its diagnostics; and the namespaces checked.
fn target_run(
    session: &mut Session,
    result: Result<Loaded, Vec<Diagnostic>>,
    mut dump: String,
) -> (Run, Vec<String>) {
    let (diagnostics, checked) = match &result {
        Ok(loaded) => (session.warnings.clone(), loaded.checked.clone()),
        Err(ds) => (ds.clone(), Vec::new()),
    };
    dump.push_str(&format!("accepted {}\n", result.is_ok()));
    for d in &diagnostics {
        dump.push_str(&render(&session.sources, d, false));
    }
    let run = Run {
        dump,
        by_name: String::new(),
        made: Vec::new(),
        steps_outside: 0,
        stats: session.elab.check_cache_stats(),
        loaded: session.elab.loaded_library_files().len(),
        journal: session.elab.journal_stats(),
    };
    (run, checked)
}

/// [`run_target`], with everything named rather than numbered: the dump by
/// name (`canonical_dump_by_name`), every declaration's content hash, and
/// the index, whose references and containers are positions in a list.
/// Two runs that made the same declarations in another order give the same.
/// With it, the definitions' paths in the order they were made.
fn run_target_by_name(
    dir: &Path,
    target: &Target,
    cache: Option<&Path>,
) -> (Run, Vec<String>, Vec<String>) {
    with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        if let Some(cache) = cache {
            session.use_check_cache(cache);
        }
        let files = DiskFiles {
            root: dir.to_path_buf(),
        };
        let result = session.load_project(&files, "p", target);
        let (dump, made) = named(&session, result.as_ref().err());
        let (run, checked) = target_run(&mut session, result, dump);
        (run, checked, made)
    })
}

/// [`run_target_by_name`]'s dump of a load with those errors, without
/// whether it was accepted and its diagnostics; and the definitions' paths
/// in the order they were made.
fn named(session: &Session, errors: Option<&Vec<Diagnostic>>) -> (String, Vec<String>) {
    let mut dump = dump_by_name(session);
    let diagnostics = errors.unwrap_or(&session.warnings);
    let index = index_json(session, errors.is_some(), None, "", diagnostics);
    dump.push_str(&index_by_name(&index));
    (dump, made(session))
}

/// What the session holds with everything named rather than numbered, and
/// every declaration's content hash.
fn dump_by_name(session: &Session) -> String {
    let mut dump = canonical_dump_by_name(&session.elab);
    dump.push_str(&hashes_by_path(session));
    dump
}

/// The definitions' paths, in the order they were made.
fn made(session: &Session) -> Vec<String> {
    (session.elab.ev().env.defs().iter())
        .map(|d| d.path().to_string())
        .collect()
}

/// Whether two runs gave the same but for where time functions stand among
/// the definitions: those that a library file's entry depends on are made
/// before the file is replayed, and as they are asked for when it is
/// elaborated (`Elaborator::times_asked`).
fn assert_same_but_for_times(what: &str, fresh: &Run, other: &Run) {
    if fresh.dump == other.dump {
        return;
    }
    assert!(
        fresh.by_name == other.by_name,
        "{what}: {}",
        lines_apart(&fresh.by_name, &other.by_name)
    );
    assert!(
        made_but_for_times(&fresh.made) == made_but_for_times(&other.made),
        "{what}: definitions that aren't time functions are in another order"
    );
}

/// The paths of `made` that aren't time functions', in their order.
fn made_but_for_times(made: &[String]) -> Vec<String> {
    let time = |path: &str| {
        path.ends_with(".time") || path.ends_with(".failTime") || path.contains(".%copy")
    };
    (made.iter().filter(|p| !time(p)).cloned()).collect()
}

/// [`assert_same_but_for_times`] lets a time function stand elsewhere, and
/// nothing else: not another definition, nor a time function with another
/// body or another hash.
#[test]
fn only_time_functions_may_stand_elsewhere() {
    const TIME: &str = "Std.Map.Tree.size.time";
    const OTHER: &str = "Std.Map.raw";
    let fresh = run(&small_program(), false, None);
    let mut other = run(&small_program(), false, None);
    assert!(other.dump == fresh.dump);
    // The numbers differ whenever the order does.
    other.dump.push_str("other numbers\n");
    let mut differs = |change: &dyn Fn(&mut Run)| {
        other.by_name.clone_from(&fresh.by_name);
        other.made.clone_from(&fresh.made);
        change(&mut other);
        catch_unwind(AssertUnwindSafe(|| {
            assert_same_but_for_times("planted", &fresh, &other);
        }))
        .is_err()
    };
    let to_the_front = |run: &mut Run, path: &str| {
        let at = run.made.iter().position(|p| p == path).expect(path);
        assert!(at > 0);
        run.made[..=at].rotate_right(1);
    };
    // Adds to the line `after` lines below the one that starts with `row`.
    let edit = |run: &mut Run, row: &str, after: usize| {
        let mut lines: Vec<String> = run.by_name.lines().map(str::to_string).collect();
        let at = lines.iter().position(|l| l.starts_with(row)).expect(row);
        assert_eq!(lines[at + after].starts_with(' '), after > 0);
        lines[at + after].push('0');
        run.by_name = lines.join("\n") + "\n";
    };
    assert!(!differs(&|_| ()));
    assert!(!differs(&|run| to_the_front(run, TIME)));
    assert!(differs(&|run| to_the_front(run, OTHER)));
    assert!(differs(&|run| run.made.retain(|p| p != OTHER)));
    assert!(differs(&|run| edit(run, &format!("hash def {TIME} "), 0)));
    assert!(differs(&|run| {
        let row = (run.by_name.lines())
            .find(|l| l.starts_with("def ") && l.contains(&format!(" {TIME} ")))
            .expect("the time function's row")
            .to_string();
        edit(run, &row, 1);
    }));
}

/// Every declaration's content hash, sorted by its path.
fn hashes_by_path(session: &Session) -> String {
    let g = &session.elab.ev();
    let _op = (g.machine.budget).operation(stitchwort_core::Limits::for_stack(STACK));
    let mut lines: Vec<String> = (g.env.defs().iter().enumerate())
        .map(|(i, d)| format!("hash def {} {:?}\n", d.path(), def_hash(g, DefId(i))))
        .collect();
    lines.extend(
        (g.env.datas().iter().enumerate())
            .map(|(i, d)| format!("hash data {} {:?}\n", d.path(), data_hash(g, DataId(i)))),
    );
    lines.sort();
    lines.concat()
}

/// The rows of an index ([`index_json`]), sorted, each symbol a row leads
/// to written as its name, kind and position.
fn index_by_name(index: &str) -> String {
    let index: serde_json::Value = serde_json::from_str(index).expect("the index is JSON");
    let symbols = index["symbols"].as_array().expect("symbols");
    let name = |at: &serde_json::Value| match at.as_u64() {
        Some(i) => {
            let s = &symbols[i as usize];
            format!("{} {} {} {}", s["name"], s["kind"], s["file"], s["range"]).into()
        }
        None => at.clone(),
    };
    let mut rows = Vec::new();
    for (part, value) in index.as_object().expect("an object") {
        let Some(list) = value.as_array() else {
            rows.push(format!("index {part} {value}\n"));
            continue;
        };
        for row in list {
            let mut row = row.clone();
            for field in ["symbol", "container"] {
                if let Some(at) = row.get_mut(field) {
                    *at = name(at);
                }
            }
            rows.push(format!("index {part} {row}\n"));
        }
    }
    rows.sort();
    rows.concat()
}

/// The comma-separated names of the environment variable `variable`, if it
/// is set and not empty.
fn names_in(variable: &str) -> Option<Vec<String>> {
    let names = std::env::var(variable).ok().filter(|v| !v.is_empty())?;
    Some(names.split(',').map(|n| n.trim().to_string()).collect())
}

/// Fills a new cache by loading `writer` of the project at `dir`, then
/// loads `reader` from it and checks that gives what loading `reader`
/// without a cache gives, with no replay failing part way and every
/// namespace both checked loaded from the cache.
fn assert_targets_share(dir: &Path, writer: &[&str], reader: &[&str]) {
    let cache = temp_dir("targets-cache");
    let (_, written) = run_target(dir, &target(writer), Some(&cache), false);
    let (fresh, checked) = run_target(dir, &target(reader), None, false);
    let (cached, _) = run_target(dir, &target(reader), Some(&cache), false);
    let _ = std::fs::remove_dir_all(&cache);
    let what = format!("{writer:?} then {reader:?}");
    assert!(
        fresh.dump.contains("\naccepted true\n"),
        "{what}: {}",
        fresh.dump
    );
    assert!(
        cached.dump == fresh.dump,
        "{what}: the cache changed the result: {}",
        first_difference(&fresh.dump, &cached.dump)
    );
    assert_eq!(
        cached.stats.late_misses, 0,
        "{what}: a replay failed part way"
    );
    assert_eq!(
        cached.stats.refused, 0,
        "{what}: the kernel refused a replayed entry"
    );
    let shared = checked.iter().filter(|n| written.contains(n)).count();
    assert_eq!(
        cached.stats.namespace_hits, shared,
        "{what}: not every namespace both checked came from the cache"
    );
}

/// What one command writes, another reads: `check` then `run`, `run` then
/// `check`, and so on. A namespace's entry mustn't depend on which library
/// files happened to be loaded when it was written.
#[test]
fn different_targets_share_one_cache() {
    let dir = temp_project("targets", SPLIT);
    for (writer, reader) in [
        (&[][..], &["B"][..]),
        (&[], &["B.Tests"]),
        (&["B"], &[]),
        (&["B.Tests"], &["B"]),
        (&["A"], &["B"]),
        (&["B"], &["A", "B.Tests"]),
    ] {
        assert_targets_share(&dir, writer, reader);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `A` and `B` each name the time of `Base`'s recursive `count` (two
/// copies of it aren't convertible), neither uses the other, and `C` passes
/// a fact from `A` to a lemma of `B`.
const SHARED_TIME: &[(&str, &str)] = &[
    (
        "src/Base.sw",
        "namespace Base\n\ndef count (n: Nat): Nat :=\n  match n with\n    | 0 => 0\n    \
         | Succ k => count k + 1\n",
    ),
    (
        "src/A.sw",
        "namespace A\n\nimport Base (count)\n\n\
         theorem keep ∀ (n: Nat) (h: count.time n ≤ 3): count.time n ≤ 3 :=\n  h\n",
    ),
    (
        "src/B.sw",
        "namespace B\n\nimport Base (count)\n\n\
         theorem wrap ∀ (n: Nat) (h: count.time n ≤ 3): count.time n + 1 ≤ 4 :=\n  arithmetic [h]\n",
    ),
    (
        "src/C.sw",
        "namespace C\n\nimport A (keep)\nimport B (wrap)\nimport Base (count)\n\n\
         theorem both ∀ (n: Nat) (h: count.time n ≤ 3): count.time n + 1 ≤ 4 :=\n  \
         wrap n (keep n h)\n",
    ),
];

/// As [`a_time_function_in_an_entry_is_not_made_twice`], for namespaces:
/// `B` checked alone writes an entry that holds `count.time`; in a check of
/// everything `A` is elaborated first and makes it, so `B`'s entry is
/// elaborated instead of replayed beside it, and written to depend on it.
/// That entry then loads where `A` made the time function, and where
/// nothing has (`B` alone again): it is made for the replay (SW-5727).
#[test]
fn a_time_function_in_a_namespaces_entry_is_not_made_twice() {
    let dir = temp_project("shared-time", SHARED_TIME);
    let cache = temp_dir("shared-time-cache");
    let accepted = |run: &Run| run.dump.contains("accepted true\n");
    let (alone, _) = run_target(&dir, &target(&["B"]), Some(&cache), false);
    assert!(accepted(&alone));
    assert_eq!(alone.stats.namespace_written, 2);
    let (all, _) = run_target(&dir, &target(&[]), Some(&cache), false);
    assert!(
        accepted(&all),
        "after `B` alone:\n{}",
        all.dump.rsplit("accepted ").next().unwrap_or_default()
    );
    assert_eq!((all.stats.namespace_hits, all.stats.late_misses), (1, 1));
    for (names, namespaces) in [(&[][..], 4), (&["B"], 2), (&[], 4)] {
        let (warm, _) = run_target(&dir, &target(names), Some(&cache), false);
        assert!(accepted(&warm), "{names:?}");
        assert_eq!(
            (warm.stats.namespace_hits, warm.stats.namespace_misses),
            (namespaces, 0),
            "{names:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A check of everything writes `A`'s entry holding `count.time`, which a
/// session that loads `B` first would make before `A`'s entry arrives. With
/// `set_time_functions_apart`, the maker of entries their readers can't
/// rewrite finds it: the entry is a miss once, written again to depend on
/// `count.time`, and then every entry is one a session in any order uses.
#[test]
fn a_namespaces_entry_rewritten_apart_holds_no_other_namespaces_time_function() {
    let dir = temp_project("apart-time", SHARED_TIME);
    let cache = temp_dir("apart-time-cache");
    let (all, _) = run_target(&dir, &target(&[]), Some(&cache), false);
    assert_eq!(all.stats.namespace_written, 4);
    let apart = || {
        with_stack(STACK, || {
            let mut session = Session::navigable_for_stack(STACK);
            session.elab.set_time_functions_apart(true);
            session.use_check_cache(&cache);
            let files = DiskFiles { root: dir.clone() };
            (session.load_project(&files, "p", &target(&[]))).expect("the project checks");
            let stats = session.elab.check_cache_stats();
            (stats.late_misses, stats.namespace_written)
        })
    };
    let (late, written) = apart();
    assert_eq!(late, 1, "the entry that holds `count.time`");
    assert!(written >= 1);
    assert_eq!(apart(), (0, 0), "nothing left to rewrite");
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `B` checked alone makes `count.time` where `wrap` names it, after
/// `first`. Its entry, written where `A` had made `count.time`, depends on
/// it, so a replay for `B` alone makes it before the entry (SW-8580): the
/// numbers differ, and nothing by name.
#[test]
fn a_time_function_made_for_a_replay_changes_only_the_order() {
    let files = SHARED_TIME.iter().map(|(path, text)| match *path {
        "src/B.sw" => (
            *path,
            text.replace("theorem", "def first: Nat := 1\n\ntheorem"),
        ),
        _ => (*path, text.to_string()),
    });
    let files: Vec<(&str, String)> = files.collect();
    let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (*p, t.as_str())).collect();
    let dir = temp_project("time-order", &files);
    let cache = temp_dir("time-order-cache");
    run_target(&dir, &target(&[]), Some(&cache), false);
    let alone = target(&["B"]);
    let (fresh, _, made) = run_target_by_name(&dir, &alone, None);
    let (cached, _, made_cached) = run_target_by_name(&dir, &alone, Some(&cache));
    assert!(
        made != made_cached,
        "the order is the same: this no longer tests anything"
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
    assert_eq!(
        (cached.stats.namespace_hits, cached.stats.late_misses),
        (2, 0)
    );
    assert!(
        fresh.dump == cached.dump,
        "{}",
        lines_apart(&fresh.dump, &cached.dump)
    );
}

/// [`a_time_function_made_for_a_replay_changes_only_the_order`], for
/// library files: an entry another program wrote depends on
/// the time functions that program had made, so a program read from a cache
/// others filled makes them in another order than from the library's
/// source, and nothing else differs.
#[test]
fn library_entries_other_programs_wrote_change_only_the_order() {
    let example = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept");
        std::fs::read_to_string(path.join(name)).unwrap()
    };
    let load = |name: &str, cache: Option<&Path>| {
        with_stack(STACK, || {
            let mut session = Session::navigable_for_stack(STACK);
            if let Some(cache) = cache {
                session.use_check_cache(cache);
            }
            let result = session.load(name, &example(name));
            let (mut dump, made) = named(&session, result.as_ref().err());
            dump.push_str(&format!("accepted {}\n", result.is_ok()));
            for d in result.as_ref().err().unwrap_or(&session.warnings) {
                dump.push_str(&render(&session.sources, d, false));
            }
            (dump, made, session.elab.check_cache_stats().misses)
        })
    };
    let cache = temp_dir("time-order-library");
    load("time-bound-costs.sw", Some(&cache));
    let reader = "time-bound-auto-parameter.sw";
    let (fresh, made, _) = load(reader, None);
    let (cached, made_cached, misses) = load(reader, Some(&cache));
    let _ = std::fs::remove_dir_all(&cache);
    assert_eq!(misses, 0, "a library file wasn't read from the cache");
    assert!(
        made != made_cached,
        "the order is the same: this no longer tests anything"
    );
    assert!(fresh == cached, "{}", lines_apart(&fresh, &cached));
}

/// `aoc`'s namespaces each on their own (as `run` and the editor's save
/// load them), from a cache the whole project wrote.
///
/// Compared by name ([`run_target_by_name`]), not by number: an entry may
/// depend on a time function (`f.time`) that a namespace not loaded here
/// made, which its replay then makes first (`make_time_dependencies`),
/// where a fresh check makes it once a declaration names it. So the two
/// make the same definitions in another order (SW-8580).
///
/// `AOC_NAMESPACES=A,B` checks only those, in any tier. `AOC_CACHE=DIR`
/// keeps the cache there, and reads the one a run before left;
/// `AOC_WRITER=A,B` has it written by those instead of the whole project.
#[test]
fn aocs_namespaces_load_on_their_own_from_the_whole_projects_cache() {
    let only = names_in("AOC_NAMESPACES");
    if only.is_none()
        && !all_tier("aocs_namespaces_load_on_their_own_from_the_whole_projects_cache")
    {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let kept = std::env::var_os("AOC_CACHE").map(PathBuf::from);
    let cache = (kept.clone()).unwrap_or_else(|| temp_dir("aoc-targets-cache"));
    let list = cache.join("written");
    if !list.exists() {
        std::fs::create_dir_all(&cache).unwrap();
        let writer = names_in("AOC_WRITER").map_or(Target::Everything, Target::Namespaces);
        let (_, written) = run_target(&root, &writer, Some(&cache), false);
        std::fs::write(&list, written.join("\n")).unwrap();
    }
    let written: Vec<String> = (std::fs::read_to_string(&list).unwrap().lines())
        .map(str::to_string)
        .collect();
    let namespaces = only.unwrap_or_else(|| {
        assert!(written.len() > 10, "{written:?}");
        written
    });
    par_map(STACK, &namespaces, |ns| {
        let reader = Target::Namespaces(vec![ns.clone()]);
        let (fresh, checked, made) = run_target_by_name(&root, &reader, None);
        let (cached, _, made_cached) = run_target_by_name(&root, &reader, Some(&cache));
        // Which differ by number, so that a comparison by name that finds
        // nothing can be told from one that had nothing to find.
        let order = match (made.iter().zip(&made_cached)).position(|(a, b)| a != b) {
            Some(i) => format!("def {i} is {}, cached {}", made[i], made_cached[i]),
            None if made.len() == made_cached.len() => "the same order".to_string(),
            None => "one makes more definitions".to_string(),
        };
        let same = cached.dump == fresh.dump;
        eprintln!("{ns}: {order}; by name the same: {same}");
        assert!(
            same,
            "{ns}: the cache changed the result: {}",
            lines_apart(&fresh.dump, &cached.dump)
        );
        assert_eq!(
            (cached.stats.namespace_hits, cached.stats.late_misses),
            (checked.len(), 0),
            "{ns}: not every namespace came from the cache"
        );
    });
    if kept.is_none() {
        let _ = std::fs::remove_dir_all(&cache);
    }
}

/// The lines only one of two dumps by name has: how many, and the first
/// few. Their rows are sorted, so the first line that differs would only
/// say where the first missing one is.
fn lines_apart(fresh: &str, cached: &str) -> String {
    // Each line with the start of its row, which an indented one is part of.
    let mut counts = std::collections::BTreeMap::<(&str, &str), i64>::new();
    for (dump, sign) in [(fresh, 1), (cached, -1)] {
        let mut row = "";
        for line in dump.lines() {
            if !line.starts_with(' ') {
                row = line;
            }
            *counts.entry((row, line)).or_default() += sign;
        }
    }
    let only = |sign: i64| -> Vec<(&str, &str)> {
        (counts.iter())
            .filter(|(_, n)| **n * sign > 0)
            .map(|(l, _)| *l)
            .collect()
    };
    let (left, right) = (only(1), only(-1));
    // Long lines are shown from a little before where the first pair parts.
    let shared = match (left.first(), right.first()) {
        (Some((_, a)), Some((_, b))) => (a.chars().zip(b.chars()))
            .take_while(|(x, y)| x == y)
            .count(),
        _ => 0,
    };
    let from = shared.saturating_sub(100);
    let mut text = String::new();
    for (name, lines) in [("fresh", left), ("cached", right)] {
        text.push_str(&format!("\n{} lines only {name}:\n", lines.len()));
        for (row, line) in lines.iter().take(12) {
            text.extend(row.chars().take(100));
            text.push_str("\n   … ");
            text.extend(line.chars().skip(from).take(400));
            text.push('\n');
        }
    }
    text
}

/// A replay that fails part way (a late miss) leaves what it began for
/// the namespace's elaboration to finish: the result is the same as
/// without a cache, and not, say, every name declared twice.
#[test]
fn a_replay_that_fails_part_way_gives_the_same_result() {
    let dir = temp_project("late", SPLIT);
    let cache = temp_dir("late-cache");
    for names in [&[][..], &["B"], &["B.Tests"]] {
        let reader = target(names);
        let (fresh, checked) = run_target(&dir, &reader, None, false);
        // Written, then replayed, failing part way.
        run_target(&dir, &reader, Some(&cache), false);
        let (late, _) = run_target(&dir, &reader, Some(&cache), true);
        assert!(
            late.dump == fresh.dump,
            "{names:?}: a late miss changed the result: {}",
            first_difference(&fresh.dump, &late.dump)
        );
        assert_eq!(
            (late.stats.late_misses, late.stats.namespace_hits),
            (checked.len(), 0),
            "{names:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// SW-1925: a namespace's entry the kernel refuses after its first group
/// is undone (the undo is checked at once, against the kernel at the
/// mark: `admit_replayed`), and the namespace elaborated in what is left
/// gives what a fresh check gives.
#[test]
fn a_namespace_entry_refused_part_way_gives_the_same_result() {
    let dir = temp_project("refused", SPLIT);
    let cache = temp_dir("refused-cache");
    let (fresh, _) = run_target(&dir, &target(&[]), None, false);
    run_target(&dir, &target(&[]), Some(&cache), false);
    let (refused, _) = with_stack(STACK, || {
        run_target_here(
            &dir,
            &target(&[]),
            Some(&cache),
            false,
            false,
            Some("A.two"),
        )
    });
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
    assert!(
        refused.dump == fresh.dump,
        "a refused namespace replay changed the result: {}",
        first_difference(&fresh.dump, &refused.dump)
    );
    assert_eq!(
        (refused.stats.refused, refused.stats.late_misses),
        (1, 1),
        "A's entry wasn't refused (and nothing else was)"
    );
}

/// Copies the directory `from` to `to`, recursively.
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

/// A copy of the standard library in a new directory.
fn std_copy(name: &str) -> PathBuf {
    let std = temp_dir(name);
    copy_dir(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std
}

/// SW-1204: `Float/Float.sw`, which declares the primitive `Float.toText`,
/// is written to the cache and replayed from it as every other library file
/// is, and the replay changes nothing.
#[test]
fn float_sw_is_cached_and_replays_unchanged() {
    let source = Source::File(
        "main.sw".to_string(),
        "import Std (Float)\n\ndef x: Text := Float.toText (Float.ofNat 3)\n".to_string(),
    );
    assert_cache_changes_nothing(&source, false);
}

/// SW-1925 (the elab review's F1): a library entry the kernel refuses after
/// it has bound `Float`, `Float.add`'s native and the primitive
/// `Float.toText` is undone completely, the Float bindings included. The
/// undo is checked when it is done, against the kernel at the mark
/// (`admit_replayed`): checking afterwards would pass anyway, since
/// elaborating the file binds the same ids again. `Float.isFinite` is the
/// first group after `Float.toText`.
#[test]
fn a_refused_library_entry_takes_back_its_float_bindings() {
    let cache = temp_dir("refused-float-cache");
    let source = Source::File(
        "main.sw".to_string(),
        "import Std (Float)\n\ndef x: Float := Float.add Float.nan Float.nan\n".to_string(),
    );
    let fresh = run(&source, false, None);
    let cold = run(&source, false, Some(&cache));
    let refused = with_stack(STACK, || {
        run_here(
            &source,
            false,
            Some(&cache),
            None,
            Some("Std.Float.isFinite"),
        )
    });
    let _ = std::fs::remove_dir_all(&cache);
    assert!(
        fresh.dump.contains("\naccepted true\n") && fresh.dump.contains("float Native("),
        "Float.sw didn't load and bind its natives: {}",
        fresh.dump
    );
    assert_eq!(
        (cold.stats.uncacheable, cold.stats.written),
        (0, cold.loaded),
        "Float.sw can't be cached"
    );
    assert!(
        refused.dump == fresh.dump,
        "a refused replay changed the result: {}",
        first_difference(&fresh.dump, &refused.dump)
    );
    assert_eq!(refused.stats.refused, 1, "Float.sw's entry wasn't refused");
}

/// The types of expressions (for hovering over a selection) are in the
/// cache's entries: a namespace loaded from it records what checking it did.
#[test]
fn expression_types_come_back_from_the_cache() {
    let dir = temp_project("expression-types", SPLIT);
    let cache = temp_dir("expression-types-cache");
    let (written, _) = run_target_recording(&dir, &target(&[]), Some(&cache), false, true);
    let (cached, _) = run_target_recording(&dir, &target(&[]), Some(&cache), false, true);
    let (fresh, _) = run_target_recording(&dir, &target(&[]), None, false, true);
    let _ = std::fs::remove_dir_all(&cache);
    assert!(
        fresh.dump.contains("\nnav expr "),
        "no expression types recorded"
    );
    assert!(
        cached.stats.namespace_hits > 0,
        "nothing came from the cache"
    );
    assert!(
        cached.dump == fresh.dump && written.dump == fresh.dump,
        "the cache changed the result: {}",
        first_difference(&fresh.dump, &cached.dump)
    );
}

/// A4 (docs/proposals/map-equality.md §14.3): the five quotient forms
/// round-trip through the cache. The dump holds every term with its forms'
/// erasure flags, so a form written or read back wrongly is a difference.
#[test]
fn quotient_forms_round_trip_through_the_cache() {
    let source = "namespace Quotients\n\n\
                  def AllTrue (x: Bool) (y: Bool): Prop := Unit\n\
                  def Q: Type := Quot Bool AllTrue\n\
                  theorem same: (Quot.mk False: Q) = Quot.mk True := Quot.sound Trivial\n\
                  def zeroOf (q: Q): Nat := Quot.lift (b => 0) (x y r => byComputing) q\n\
                  theorem alwaysZero (q: Q): zeroOf q = 0 :=\n  \
                  Quot.ind [p := q => zeroOf q = 0] (b => byComputing) q\n\
                  theorem zeroOfTrue: zeroOf (Quot.mk True) = 0 := byComputing\n";
    let dir = temp_project("quotients", &[("src/Quotients.sw", source)]);
    let project = Source::Project("p".to_string(), dir.clone());
    let fresh = run(&project, true, None);
    assert!(
        fresh.dump.contains("\naccepted true\n"),
        "not accepted:\n{}",
        fresh.dump
    );
    for form in stitchwort_core::QuotForm::ALL {
        assert!(
            fresh.dump.contains(&format!("({} ", form.name())),
            "no `{}` in the dump",
            form.name()
        );
    }
    let cache = temp_cache("quotients-cache");
    let cold = fresh_and_cached(&dir, &cache);
    assert_eq!(cold.namespace_written, 1);
    let warm = fresh_and_cached(&dir, &cache);
    assert_eq!((warm.namespace_hits, warm.namespace_misses), (1, 0));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

// ---- Attributes (docs/proposals/attributes.md §6.5, §9.2) ---------------

/// `Shapes` declares attributed types, the field `centerX` with the key
/// `key` in JavaScript; `App` imports them and exports functions of them.
fn attributed_project(key: &str) -> Vec<(&'static str, String)> {
    vec![
        (
            "src/Shapes.sw",
            format!(
                "namespace Shapes\n\n\
                 @[js.tag \"type\"]\n\
                 type Shape =\n  \
                 | @[js.name \"DOT\"] Dot\n  \
                 | @[js.name \"CIRCLE\"] Circle (radius: Nat) (@[js.name \"{key}\"] centerX: Nat)\n\n\
                 type Drawing = {{ @[js.name \"type\"] kind: Text, shapes: List Shape }}\n\n\
                 @[js.enum]\n\
                 type Palette =\n  \
                 | @[js.name \"{key}-red\"] Red\n  \
                 | Green\n"
            ),
        ),
        (
            "src/App.sw",
            "namespace App\n\nimport Shapes (Shape, Drawing, Palette)\n\n\
             export def next: Palette -> Palette\n  \
             | Palette.Red => Palette.Green\n  \
             | Palette.Green => Palette.Red\n\n\
             export def grow: Shape -> Shape\n  \
             | Shape.Dot => Shape.Dot\n  \
             | Shape.Circle r x => Shape.Circle (r + 1) x\n\n\
             export def count (d: Drawing): Nat := d.shapes.length\n"
                .to_string(),
        ),
    ]
}

/// What a build of `App` gives: the module and its declarations, the
/// logical hashes of every declaration of the project's two namespaces, and
/// what the cache did.
fn build_app(dir: &Path, cache: Option<&Path>) -> (stitchwort_js::Output, Vec<String>, Stats) {
    with_stack(STACK, || build_app_here(dir, cache))
}

/// [`build_app`], on this thread.
fn build_app_here(dir: &Path, cache: Option<&Path>) -> (stitchwort_js::Output, Vec<String>, Stats) {
    let mut session = Session::for_stack(STACK);
    if let Some(dir) = cache {
        session.use_check_cache(dir);
    }
    let files = DiskFiles {
        root: dir.to_path_buf(),
    };
    if let Err(ds) = session.load_project(&files, "p", &Target::Everything) {
        let rendered: String = ds
            .iter()
            .map(|d| render(&session.sources, d, false))
            .collect();
        panic!("the project doesn't check:\n{rendered}");
    }
    let output = session
        .extract_namespace("App")
        .expect("extraction succeeds");
    let g = &session.elab.ev();
    let ours = |path: &str| path.contains("Shapes.") || path.contains("App.");
    let mut hashes = Vec::new();
    for d in (0..g.env.datas().len()).map(stitchwort_core::DataId) {
        if ours(g.data(d).path()) {
            let hash = stitchwort_core::hash::data_hash(g, d).expect("hashes");
            hashes.push(format!(
                "{} {}",
                g.data(d).path(),
                hash.expect("checked").hex()
            ));
        }
    }
    for id in (0..g.env.defs().len()).map(stitchwort_core::DefId) {
        if ours(g.def(id).path()) {
            let hash = stitchwort_core::hash::def_hash(g, id).expect("hashes");
            hashes.push(format!("{} {:?}", g.def(id).path(), hash.map(|h| h.hex())));
        }
    }
    (output, hashes, session.elab.check_cache_stats())
}

/// The metadata-only edit (docs/proposals/attributes.md §9.2): `js_repr`
/// isn't in any hash, so it travels in the declaring namespace's entry. A
/// `js.name` changed in an imported namespace reaches the generated code and
/// declarations whether that namespace is elaborated or loaded from the
/// cache, and no logical hash changes.
#[test]
fn an_attributes_only_edit_in_an_imported_namespace_reaches_the_javascript() {
    let files = attributed_project("center_x");
    let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (*p, t.as_str())).collect();
    let dir = temp_project("attributes", &files);
    let cache = temp_dir("attributes-cache");
    let (fresh, hashes, _) = build_app(&dir, None);
    assert!(
        fresh.dts.contains("readonly center_x: bigint"),
        "{}",
        fresh.dts
    );
    // A string union's strings travel the same way (`js_repr`'s `string_enum`).
    assert!(
        fresh
            .dts
            .contains("export type Palette = \"center_x-red\" | \"Green\";"),
        "{}",
        fresh.dts
    );
    let (cold, _, _) = build_app(&dir, Some(&cache));
    let (warm, warm_hashes, stats) = build_app(&dir, Some(&cache));
    assert!(
        stats.namespace_hits > 0,
        "`Shapes` didn't come from the cache"
    );
    for (what, out) in [("cold", &cold), ("warm", &warm)] {
        assert_eq!(out.js, fresh.js, "the {what} build's module differs");
        assert_eq!(out.dts, fresh.dts, "the {what} build's declarations differ");
    }
    assert_eq!(warm_hashes, hashes);

    // Only `Shapes`'s representation changes.
    let edited = attributed_project("cx");
    write_file(&dir, "src/Shapes.sw", &edited[0].1);
    let (fresh_edited, edited_hashes, _) = build_app(&dir, None);
    let (cold_edited, _, _) = build_app(&dir, Some(&cache));
    let (warm_edited, warm_edited_hashes, stats) = build_app(&dir, Some(&cache));
    assert!(
        stats.namespace_hits > 0,
        "`Shapes` didn't come from the cache"
    );
    assert!(
        fresh_edited.dts.contains("readonly cx: bigint") && !fresh_edited.dts.contains("center_x"),
        "{}",
        fresh_edited.dts
    );
    assert!(
        fresh_edited
            .dts
            .contains("export type Palette = \"cx-red\" | \"Green\";"),
        "{}",
        fresh_edited.dts
    );
    assert!(
        fresh_edited
            .js
            .contains("[\"cx\", NAT, false, \"centerX\"]"),
        "{}",
        fresh_edited.js
    );
    for (what, out) in [("cold", &cold_edited), ("warm", &warm_edited)] {
        assert_eq!(out.js, fresh_edited.js, "the {what} build's module differs");
        assert_eq!(
            out.dts, fresh_edited.dts,
            "the {what} build's declarations differ"
        );
    }
    // Attributes aren't part of logical hashes (D598).
    assert_eq!(edited_hashes, hashes);
    assert_eq!(warm_edited_hashes, hashes);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// SW-386: a lemma about one `{ c | id = x }` applies to a separately
/// written, identical update in another namespace, cold and warm.
#[test]
fn identical_updates_are_equal_cold_and_warm() {
    let dir = temp_project(
        "update-identity",
        &[
            (
                "src/Shapes.sw",
                "namespace Shapes\n\n\
                 type Shape =\n  | Dot (ref: Nat) (id: Nat)\n  | Circle (ref: Nat) (id: Nat) (radius: Nat)\n\n\
                 def setId (c: Shape) (x: Nat): Shape := { c | id = x }\n\n\
                 theorem idRead (c: Shape) (x: Nat): ({ c | id = x }).id = x :=\n  \
                 match c with\n    | Dot _ _ => byComputing\n    | Circle _ _ _ => byComputing\n",
            ),
            (
                "src/User.sw",
                "namespace User\n\nimport Shapes (Shape, setId, idRead)\n\n\
                 def setIdAgain (c: Shape) (x: Nat): Shape := { c | id = x }\n\n\
                 theorem same (c: Shape) (x: Nat): setId c x = setIdAgain c x := byComputing\n\n\
                 theorem read (c: Shape) (x: Nat): (setIdAgain c x).id = x := idRead c x\n",
            ),
        ],
    );
    let source = Source::Project("p".to_string(), dir.clone());
    assert!(run(&source, false, None).dump.contains("\naccepted true\n"));
    assert_cache_changes_nothing(&source, false);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A record of propositions that nothing decides gets no derived decision
/// (SW-1015), and no half-made instance either: its namespace is cached
/// like any other.
#[test]
fn a_record_that_cannot_be_decided_is_cached() {
    let dir = temp_project(
        "undecidable-record",
        &[(
            "src/R.sw",
            "namespace R\n\n\
             type Both (p: Prop) (n: Nat): Prop = { first: p, second: n = n }\n\n\
             def one: Nat := 1\n",
        )],
    );
    assert_targets_share(&dir, &[], &["R"]);
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- Side tables kept by the elaborator (SW-1128) -----------------------

/// Fills a new cache from the project at `dir`, edits `src/B.sw` (so that
/// `A` is replayed and `B` elaborated again), and checks that loading the
/// edited project through the cache gives what loading it fresh does,
/// diagnostics included. The cached run's dump.
fn assert_replay_changes_nothing(dir: &Path) -> String {
    let cache = temp_dir("replay-cache");
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    let cold = run(&source, false, Some(&cache));
    assert_eq!(cold.stats.namespace_hits, 0);
    let b = std::fs::read_to_string(dir.join("src/B.sw")).unwrap();
    write_file(dir, "src/B.sw", &format!("-- edited\n{b}"));
    let fresh = run(&source, false, None);
    let warm = run(&source, false, Some(&cache));
    let _ = std::fs::remove_dir_all(&cache);
    assert_eq!(
        (warm.stats.namespace_hits, warm.stats.namespace_misses),
        (1, 1),
        "`A` was replayed and `B` elaborated"
    );
    assert_same_but_for_times("replaying a namespace changed the result", &fresh, &warm);
    warm.dump
}

#[test]
fn a_replayed_type_keeps_why_finite_isnt_derived() {
    let dir = temp_project(
        "no-finite",
        &[
            ("src/A.sw", "namespace A\n\ntype Wide =\n  | Mk (n: Nat)\n"),
            (
                "src/B.sw",
                "namespace B\n\nimport A (Wide)\n\ndef every: List Wide := Finite.all\n",
            ),
        ],
    );
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), false, None);
    assert!(
        fresh.dump.contains("isn't derived for `A.Wide`"),
        "the fresh run has the note:\n{}",
        fresh.dump
    );
    let warm = assert_replay_changes_nothing(&dir);
    assert!(warm.contains("isn't derived for `A.Wide`"), "{warm}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_replayed_record_keeps_why_no_decision_is_derived() {
    let dir = temp_project(
        "no-decide",
        &[
            (
                "src/A.sw",
                "namespace A\n\ntype Dep: Prop = { n: Nat, same: n = n }\n",
            ),
            (
                "src/B.sw",
                "namespace B\n\nimport A (Dep)\n\ndef isDep: Bool := if h: Dep then True else False\n",
            ),
        ],
    );
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), false, None);
    assert!(
        fresh.dump.contains("has no derived decision"),
        "the fresh run has the note:\n{}",
        fresh.dump
    );
    let warm = assert_replay_changes_nothing(&dir);
    assert!(warm.contains("has no derived decision"), "{warm}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_replayed_container_keeps_its_generated_all() {
    let dir = temp_project(
        "generated-all",
        &[
            (
                "src/A.sw",
                "namespace A\n\ntype Box (a: Type): Type =\n  | MkBox (x: a)\n\n\
                 type Tree: Type =\n  | Node (inside: Box Tree)\n  | Leaf\n\n\
                 def Tree.size: Tree → Nat\n  | Leaf => 0\n  | Node (MkBox t) => Succ (Tree.size t)\n",
            ),
            (
                "src/B.sw",
                "namespace B\n\nimport A (Box)\n\n\
                 type Other: Type =\n  | Wrap (inside: Box Other)\n  | Stop\n\n\
                 def Other.size: Other → Nat\n  | Stop => 0\n  | Wrap (MkBox t) => Succ (Other.size t)\n",
            ),
        ],
    );
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), false, None);
    assert!(fresh.dump.contains("\naccepted true\n"), "{}", fresh.dump);
    // `B` reuses `A.Box.All`, not a private `%Box%All` of its own.
    let warm = assert_replay_changes_nothing(&dir);
    assert!(!warm.contains("%Box%All"), "B generated its own All");
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- Tables the canonical dump and the entries lacked (SW-1135, SW-1140) --

#[test]
fn a_replayed_namespace_keeps_the_equations_it_asked_the_library_for() {
    let dir = temp_project(
        "equations-done",
        &[
            (
                "src/A.sw",
                "namespace A\n\nimport Std (List)\n\ntheorem mapNil (f: Nat → Nat): List.map Nil f = Nil := List.map.eq1 f\n",
            ),
            ("src/B.sw", "namespace B\n\ndef three: Nat := 3\n"),
        ],
    );
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), false, None);
    assert!(fresh.dump.contains("\naccepted true\n"), "{}", fresh.dump);
    // `B` doesn't ask again, so only the entry can say that `A` did.
    let warm = assert_replay_changes_nothing(&dir);
    assert!(warm.contains("equations_done Std.List.map"), "{warm}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_replayed_function_keeps_needing_its_row_total() {
    let dir = temp_project(
        "total-rows",
        &[
            (
                "src/A.sw",
                "namespace A\n\nimport Std (Fail)\nimport Std.Effect (Effects)\n\n\
                 type Job (e: Effects): Type =\n  | MkJob (run: () → {Fail | e} Nat)\n\n\
                 def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)\n\n\
                 def viaJob (f: () → {Fail | e} Nat): {e} Nat := runJob (MkJob f)\n",
            ),
            (
                "src/B.sw",
                "namespace B\n\nimport A (viaJob)\nimport Std (Fail)\n\n\
                 def spin (n: Nat): {Fail, Partial} Nat := spin (n + 1)\n\n\
                 def partialJob(): {Partial} Nat := viaJob (() => spin 0)\n",
            ),
        ],
    );
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), false, None);
    assert!(
        fresh.dump.contains("takes only total callbacks"),
        "the fresh run has the note:\n{}",
        fresh.dump
    );
    let warm = assert_replay_changes_nothing(&dir);
    assert!(warm.contains("takes only total callbacks"), "{warm}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// `Kept` declares its row, so a theorem that gives it a `run` in
/// `{Throw Text | e}` is read with `e` total.
const KEPT: &str = "def Kept [e: Effects] (run: () → {Throw Text | e} Nat): Prop := run = run\n";

#[test]
fn a_replayed_theorem_keeps_its_statement_read_with_its_row_total() {
    let kept = format!(
        "namespace A\n\nimport Std (Throw)\nimport Std.Effect (Effects)\n\n{KEPT}\n\
         theorem kept (run: () → {{Throw Text | e}} Nat): Kept run := byComputing\n"
    );
    let dir = temp_project(
        "total-statement",
        &[
            ("src/A.sw", &kept),
            (
                "src/B.sw",
                "namespace B\n\nimport A (kept)\nimport Std (Throw)\n\n\
                 def spin (n: Nat): {Throw Text, Partial} Nat := spin (n + 1)\n\n\
                 theorem ofTotal: True := match kept (() => 1) with | _ => byComputing\n\n\
                 theorem ofPartial: True := match kept (() => spin 0) with | _ => byComputing\n",
            ),
        ],
    );
    let warm = assert_replay_changes_nothing(&dir);
    assert!(warm.contains("takes only total callbacks"), "{warm}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_edited_definition_has_a_statement_that_needed_its_row_total_read_again() {
    let a = |kept: &str| {
        format!("namespace A\n\nimport Std (Throw)\nimport Std.Effect (Effects)\n\n{kept}")
    };
    let dir = temp_project(
        "total-statement-edited",
        &[
            ("src/A.sw", &a(KEPT)),
            (
                "src/B.sw",
                "namespace B\n\nimport A (Kept)\nimport Std (Throw)\n\n\
                 theorem kept (run: () → {Throw Text | e} Nat): Kept run := byComputing\n",
            ),
        ],
    );
    let cache = temp_dir("total-statement-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    let check = |step: &str, hits: usize, misses: usize, total: bool| {
        let fresh = run(&source, false, None);
        let warm = run(&source, false, Some(&cache));
        assert_eq!(
            (warm.stats.namespace_hits, warm.stats.namespace_misses),
            (hits, misses),
            "{step}"
        );
        let what = format!("{step}: the cache changed the result");
        assert_same_but_for_times(&what, &fresh, &warm);
        assert!(warm.dump.contains("\naccepted true\n"), "{step}");
        let id = (warm.dump.lines())
            .find_map(|line| {
                let (id, name) = line.trim_start().strip_prefix("def ")?.split_once(' ')?;
                name.starts_with("B.kept ").then_some(id)
            })
            .expect("the theorem is in the dump");
        let row = format!("total_row {id} ");
        let read_total = (warm.dump.lines()).any(|line| line.trim_start().starts_with(&row));
        assert_eq!(read_total, total, "{step}");
    };
    check("first", 0, 2, true);
    check("again", 2, 0, true);
    // A row bound by itself may be partial, so the statement doesn't need
    // its own total any more.
    write_file(&dir, "src/A.sw", &a(&KEPT.replace("[e: Effects] ", "")));
    check("edited", 0, 2, false);
    check("edited, again", 2, 0, false);
    write_file(&dir, "src/A.sw", &a(KEPT));
    check("restored", 2, 0, true);
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- Entries from write-sets (docs/proposals/elaborator-state.md §4.8.3) --

/// The entry of the namespace named `unit` (`ns.A`) in a cache directory.
fn entry_of(cache: &Path, unit: &str) -> PathBuf {
    let found: Vec<PathBuf> = (entries(cache).into_iter())
        .filter(|p| {
            let name = p.file_name().unwrap().to_str().unwrap();
            name.contains(&format!("-{unit}-")) || name.contains(&format!("-{unit}+"))
        })
        .collect();
    assert_eq!(found.len(), 1, "one entry for {unit}: {found:?}");
    found.into_iter().next().unwrap()
}

/// A copy of the cache directory `from`, without the entries of `drop`.
fn copy_cache(from: &Path, name: &str, drop: &[&str]) -> PathBuf {
    let to = temp_dir(name);
    std::fs::create_dir_all(to.join("check")).unwrap();
    std::fs::copy(from.join("check/header"), to.join("check/header")).unwrap();
    let dropped: Vec<PathBuf> = drop.iter().map(|u| entry_of(from, u)).collect();
    for e in entries(from) {
        if !dropped.contains(&e) {
            std::fs::copy(&e, to.join("check").join(e.file_name().unwrap())).unwrap();
        }
    }
    to
}

/// A namespace that loads a library file inside it writes the same entry
/// whether the file comes from the cache, is elaborated because the cache
/// hasn't got it, or is elaborated because its entry is corrupt: the file's
/// load, replayed or elaborated, is its own unit's write-set, not the
/// namespace's (§4.8.6 item 2). Each run is as a fresh one.
#[test]
fn a_namespace_writes_the_same_entry_whether_its_library_files_hit_or_miss() {
    let dir = temp_project(
        "nested",
        &[
            (
                "src/A.sw",
                "namespace A\nimport Std (Fin)\n\ndef two: Fin 3 := Fin.ofNat 2\n\n\
                 test \"two\" := Fin.toNat two == 2\n",
            ),
            (
                "src/B.sw",
                "namespace B\nimport A (two)\nimport Std (Fin)\n\ndef again: Fin 3 := two\n",
            ),
        ],
    );
    let source = Source::Project("p".to_string(), dir.clone());
    let fresh = run(&source, true, None);
    let check = |cache: &Path, what: &str| {
        let r = run(&source, true, Some(cache));
        assert!(
            r.dump == fresh.dump,
            "{what}: the cache changed the result: {}",
            first_difference(&fresh.dump, &r.dump)
        );
        (r.stats, std::fs::read(entry_of(cache, "ns.A")).unwrap())
    };
    let cold = temp_dir("nested-cold");
    let (stats, written) = check(&cold, "no entries");
    assert_eq!((stats.hits, stats.namespace_written), (0, 2));
    // The library's entries, not the namespaces'.
    let hits = copy_cache(&cold, "nested-hits", &["ns.A", "ns.B"]);
    let (stats, with_hits) = check(&hits, "the library files' entries");
    assert!(stats.hits > 0 && stats.written == 0, "{stats:?}");
    assert_eq!(stats.namespace_misses, 2);
    assert!(
        with_hits == written,
        "the entry changed when its library files hit"
    );
    // The same, with the entry of the file `A` loads corrupt.
    let corrupt = copy_cache(&cold, "nested-corrupt", &["ns.A", "ns.B"]);
    let fin = entry_of(&corrupt, "std.Fin.Fin");
    let mut bytes = std::fs::read(&fin).unwrap();
    let middle = bytes.len() / 2;
    bytes[middle] ^= 0xff;
    std::fs::write(&fin, bytes).unwrap();
    let (stats, with_corrupt) = check(&corrupt, "a corrupt library entry");
    assert!(stats.misses > 0 && stats.written > 0, "{stats:?}");
    assert!(
        with_corrupt == written,
        "the entry changed when a library file missed"
    );
    for d in [&dir, &cold, &hits, &corrupt] {
        let _ = std::fs::remove_dir_all(d);
    }
}

/// A check with the cache logs one unit's writes at a time: each unit's
/// transaction is all that is open, and when it ends the log is dropped
/// (§4.8.2), so a command-line check holds no log of the whole project.
#[test]
fn a_check_with_the_cache_holds_no_log_between_units() {
    let dir = temp_project("journal", ABC);
    let cache = temp_dir("journal-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    for run in [
        run(&source, false, Some(&cache)),
        run(&source, false, Some(&cache)),
    ] {
        let j = run.journal;
        assert_eq!((j.open, j.held, j.checkpoints), (0, 0, 0), "{j:?}");
        assert!(j.transactions >= 3, "a transaction per namespace: {j:?}");
        assert!(j.peak_entries < j.entries, "{j:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A namespace that names a method's cost (`Ord.compare.cost`) holds the
/// time functions that cost needs and no others, so its entry doesn't
/// depend on what else the session has loaded: an edit to a namespace it
/// doesn't import, with an order of its own, leaves it replayed
/// (SW-5820). The key type is `A`'s own: an entry that holds a time
/// function of another project file's definition holds a position there,
/// and misses when that file changes (rule 4), with plain `f.time` too.
#[test]
fn a_namespace_naming_a_method_cost_is_replayed_after_an_unrelated_edit() {
    let dir = temp_project(
        "method-cost-unrelated",
        &[
            (
                "src/A.sw",
                "namespace A\n\nimport Std (Int, Nat, Ord)\n\ntype Spot = { x: Int, y: Int }\n\n\
                 theorem spotCostCounts ∀ (a b: Spot): 2 ≤ Ord.compare.cost a b := arithmetic\n",
            ),
            (
                "src/B.sw",
                "namespace B\n\nimport Std (Int, Nat, Text)\n\n\
                 type Zed = | ZA (n: Nat) (t: Text) | ZB (i: Int) (m: Nat)\n\n\
                 def zedLess (a b: Zed): Bool := a < b\n",
            ),
        ],
    );
    let warm = assert_replay_changes_nothing(&dir);
    assert!(warm.contains("\naccepted true\n"), "{warm}");
    assert!(warm.contains("Spot.%compare.time"), "{warm}");
    assert!(
        !warm.contains("Zed.%compare.time"),
        "the time of a comparison nothing names was made: {warm}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A method's cost at another namespace's type, named in a namespace
/// elaborated after that one is replayed: the time functions it needs are
/// made there, and it agrees with a lemma the replayed namespace proved
/// about the same cost (SW-5820).
#[test]
fn a_method_cost_at_a_replayed_namespaces_type_is_the_same_cost() {
    let dir = temp_project(
        "method-cost-across",
        &[
            (
                "src/A.sw",
                "namespace A\n\nimport Std (Int, Nat, Ord)\n\ntype Spot = { x: Int, y: Int }\n\n\
                 theorem spotCostCounts ∀ (a b: Spot): 2 ≤ Ord.compare.cost a b := arithmetic\n",
            ),
            (
                "src/B.sw",
                "namespace B\n\nimport Std (Int, Nat, Ord, Set)\nimport A (Spot, spotCostCounts)\n\n\
                 def has (set: Set Spot) (at: Spot): Bool := at ∈ set\n\n\
                 theorem hasTime ∀ (set: Set Spot) (at: Spot):\n    \
                 has.time set at = Set.contains.time set at Ord.compare.cost + 1 :=\n  byComputing\n\n\
                 theorem again ∀ (a b: Spot): 1 ≤ Ord.compare.cost a b := arithmetic [spotCostCounts a b]\n",
            ),
        ],
    );
    let warm = assert_replay_changes_nothing(&dir);
    assert!(warm.contains("\naccepted true\n"), "{warm}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A namespace's instance and extension of an older namespace's type, and
/// its names, come back from its entry usable: a namespace elaborated after
/// its replay uses them as after a fresh check (§4.8.6 item 2).
#[test]
fn a_replayed_namespaces_instances_and_extensions_are_usable() {
    let dir = temp_project(
        "replay-then-depend",
        &[
            (
                "src/A.sw",
                "namespace A\n\ninterface Size (a: Type) =\n  { size: a → Nat }\n\n\
                 type Box = { width: Nat }\n\n\
                 instance Box.instSize: Size Box :=\n  { size = b => b.width }\n",
            ),
            (
                "src/B.sw",
                "namespace B\n\nimport A (Box, Size)\n\n\
                 def Box.double (box: Box): Nat := box.width * 2\n\n\
                 def sample: Box := { width = 3 }\n\n\
                 test \"instance\" := Size.size sample == 3\n\
                 test \"extension\" := sample.double == 6\n",
            ),
            (
                "src/C.sw",
                "namespace C\n\nimport A (Box, Size)\nimport B (..)\n\n\
                 def bigger: Box := { width = sample.double }\n\n\
                 test \"both\" := Size.size bigger == 6\n\
                 test \"full name\" := B.Box.double bigger == 12\n",
            ),
        ],
    );
    let source = Source::Project("p".to_string(), dir.clone());
    for (edit, replayed) in [("src/C.sw", 2), ("src/B.sw", 1)] {
        let cache = temp_dir("replay-then-depend-cache");
        let cold = run(&source, false, Some(&cache));
        assert_eq!(cold.stats.namespace_written, 3);
        let text = std::fs::read_to_string(dir.join(edit)).unwrap();
        // A new name, so its digest changes and what uses it is checked
        // again too (a comment would move positions only).
        write_file(&dir, edit, &format!("{text}\ndef edited: Nat := 1\n"));
        let fresh = run(&source, false, None);
        let warm = run(&source, false, Some(&cache));
        let _ = std::fs::remove_dir_all(&cache);
        assert_eq!(
            (warm.stats.namespace_hits, warm.stats.namespace_misses),
            (replayed, 3 - replayed),
            "{edit}"
        );
        assert!(
            warm.dump == fresh.dump,
            "{edit}: replaying changed the result: {}",
            first_difference(&fresh.dump, &warm.dump)
        );
        assert!(fresh.dump.contains("accepted true"), "{}", fresh.dump);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// ---- Carried-over entries (check-cache-across-updates.md, stage 1) -------

/// The kernel side of the build these tests are: what an entry another
/// build wrote must have for this one to carry it over.
const KERNEL: &str = stitchwort_driver::driver::KERNEL_FINGERPRINT;

/// Loads the project at `dir` with navigation through the cache in `cache`:
/// as the build `build` (its fingerprint and its kernel side's) would, or
/// as this one with `None`, carrying over entries if `carry`.
fn run_as_build(dir: &Path, cache: &Path, build: Option<(&str, &str)>, carry: bool) -> Run {
    run_as_build_late(dir, cache, build, carry, false)
}

/// [`run_as_build`], with every namespace replay failing late if `late`
/// (`Elaborator::fail_namespace_replays_late`).
fn run_as_build_late(
    dir: &Path,
    cache: &Path,
    build: Option<(&str, &str)>,
    carry: bool,
    late: bool,
) -> Run {
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        match build {
            Some((build, kernel)) => session.use_check_cache_as_build(cache, build, kernel),
            None => session.use_check_cache(cache),
        }
        session.elab.set_carry_over(carry);
        if late {
            session.elab.fail_namespace_replays_late();
        }
        finish_run(session, &source)
    })
}

/// An entry another build wrote from the same source, with the same kernel
/// side, is used only when carrying over is on: then every namespace and
/// library file comes from it, is counted as carried over, and the session
/// holds what elaborating gives. Without it, every one is a miss.
#[test]
fn a_carried_over_entry_is_used_only_when_asked() {
    let dir = temp_project("carry", ABC);
    let earlier = temp_dir("carry-cache");
    let written = run_as_build(&dir, &earlier, Some(("earlierbuild", KERNEL)), false);
    assert_eq!(written.stats.namespace_written, 3);
    let copy = copy_cache(&earlier, "carry-cache-copy", &[]);
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), true, None);

    let exact = run_as_build(&dir, &earlier, None, false);
    assert_eq!(
        (
            exact.stats.namespace_hits,
            exact.stats.hits,
            exact.stats.carried_over()
        ),
        (0, 0, 0),
        "{:?}",
        exact.stats
    );

    let carried = run_as_build(&dir, &copy, None, true);
    assert_eq!(
        (
            carried.stats.namespace_carried,
            carried.stats.namespace_hits
        ),
        (3, 3),
        "{:?}",
        carried.stats
    );
    assert_eq!(
        carried.stats.carried, carried.stats.hits,
        "{:?}",
        carried.stats
    );
    assert!(
        carried.dump == fresh.dump,
        "carrying over changed the result: {}",
        first_difference(&fresh.dump, &carried.dump)
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&earlier);
    let _ = std::fs::remove_dir_all(&copy);
}

/// [`ABC`] and a namespace with a data type, a function on it and a
/// theorem whose statement names the function: on re-check, the type must
/// be final before the function's body is checked, and the function before
/// the theorem is declared. It also uses a library file (`ExitStatus`, and
/// through it `Fin`, a data type), so library entries are re-checked too.
const ABCD: &[(&str, &str)] = &[
    ABC[0],
    ABC[1],
    ABC[2],
    (
        "src/D.sw",
        "namespace D\n\nimport Std (ExitStatus)\n\ndef failure: Nat := ExitStatus.toNat (ExitStatus.of 1)\n\ntype Shape = | Dot | Line (n: Nat)\n\ndef Shape.size: (s: Shape) → Nat\n  | Dot => 0\n  | Line n => n\n\ntheorem Shape.dotSize: Shape.size Dot = 0 := byComputing\n",
    ),
];

/// An entry written by a build whose kernel side differs is a miss
/// without carrying over. Carrying over, this kernel checks it again
/// (stage 2): every unit comes from it, counted as carried over and checked
/// again, and the session holds what elaborating gives. The entries are
/// then kept as this build's, so the next carrying session needs no
/// re-check, and an exact check still misses.
#[test]
fn a_kernel_side_change_has_a_carried_entry_checked_again() {
    let dir = temp_project("carry-kernel", ABCD);
    let cache = temp_dir("carry-kernel-cache");
    run_as_build(&dir, &cache, Some(("earlierbuild", "anotherkernel")), false);
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), true, None);
    let exact = run_as_build(
        &dir,
        &copy_cache(&cache, "carry-kernel-exact", &[]),
        None,
        false,
    );
    assert_eq!(
        (exact.stats.namespace_hits, exact.stats.hits),
        (0, 0),
        "{:?}",
        exact.stats
    );

    let rechecked = run_as_build(&dir, &cache, None, true);
    let s = rechecked.stats;
    assert_eq!(
        (s.namespace_carried, s.namespace_rechecked, s.namespace_hits),
        (4, 4, 4),
        "{s:?}"
    );
    assert_eq!((s.rechecked, s.carried), (s.hits, s.hits), "{s:?}");
    assert!(s.hits > 0, "no library file came from the cache: {s:?}");
    assert_eq!((s.refused, s.refused_on_recheck), (0, 0), "{s:?}");
    assert!(
        rechecked.dump == fresh.dump,
        "checking carried entries again changed the result: {}",
        first_difference(&fresh.dump, &rechecked.dump)
    );

    let kept = run_as_build(&dir, &cache, None, true);
    let s = kept.stats;
    assert_eq!(
        (s.namespace_carried, s.namespace_rechecked, s.rechecked),
        (4, 0, 0),
        "{s:?}"
    );
    assert!(
        kept.dump == fresh.dump,
        "the kept entries' trusted replay changed the result: {}",
        first_difference(&fresh.dump, &kept.dump)
    );
    let exact = run_as_build(&dir, &cache, None, false);
    assert_eq!(exact.stats.namespace_hits, 0, "{:?}", exact.stats);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `--recheck` (`Elaborator::set_recheck`): this build's exact entries are
/// checked again by the kernel instead of trusted, and stay exact: nothing
/// is counted as carried over, and the session holds what elaborating
/// gives.
#[test]
fn rechecking_exact_entries_keeps_them_exact() {
    let dir = temp_project("recheck-exact", ABCD);
    let cache = temp_dir("recheck-exact-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    let fresh = run(&source, true, Some(&cache));
    let rechecked = with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        session.use_check_cache(&cache);
        session.elab.set_recheck(true);
        finish_run(session, &source)
    });
    let s = rechecked.stats;
    assert_eq!(
        (s.namespace_hits, s.namespace_rechecked, s.carried_over()),
        (4, 4, 0),
        "{s:?}"
    );
    assert_eq!(s.rechecked, s.hits, "{s:?}");
    assert_eq!((s.refused, s.refused_on_recheck), (0, 0), "{s:?}");
    assert!(
        rechecked.dump == fresh.dump,
        "checking exact entries again changed the result: {}",
        first_difference(&fresh.dump, &rechecked.dump)
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// An entry another kernel side wrote that this kernel refuses on the
/// re-check (`refuse_replays_after` makes it so after `B.two`'s group) is
/// elaborated instead: the result is a fresh check's, the refusal is
/// counted as one on a re-check and not as a plain one, and what the
/// session writes is carried over, never exact.
#[test]
fn a_carried_entry_the_kernel_refuses_on_recheck_is_elaborated_instead() {
    let dir = temp_project("recheck-refused", ABCD);
    let cache = temp_dir("recheck-refused-cache");
    run_as_build(&dir, &cache, Some(("earlierbuild", "anotherkernel")), false);
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), true, None);
    let source = Source::Project("p".to_string(), dir.clone());
    let refused = with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        session.use_check_cache(&cache);
        session.elab.set_carry_over(true);
        session.elab.refuse_replays_after("B.two");
        finish_run(session, &source)
    });
    let s = refused.stats;
    assert_eq!((s.refused_on_recheck, s.refused), (1, 0), "{s:?}");
    assert!(s.namespace_rechecked >= 1, "{s:?}");
    assert!(
        refused.dump == fresh.dump,
        "a refused re-check changed the result: {}",
        first_difference(&fresh.dump, &refused.dump)
    );
    // A carrying check finds the kept ones as this kernel's, needing no
    // re-check, and `B`'s rewritten entry; an exact one misses everything.
    let carried = run_as_build(&dir, &cache, None, true);
    let s = carried.stats;
    assert_eq!(
        (
            s.namespace_carried,
            s.namespace_rechecked,
            s.refused_on_recheck
        ),
        (4, 0, 0),
        "{s:?}"
    );
    assert!(
        carried.dump == fresh.dump,
        "{}",
        first_difference(&fresh.dump, &carried.dump)
    );
    let exact = run_as_build(&dir, &cache, None, false);
    assert_eq!(exact.stats.namespace_hits, 0, "{:?}", exact.stats);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// Two other builds wrote an entry for each unit: one with this kernel
/// side (written first), one with another (written last, so the one the
/// cache lists first). Carrying over uses the one this kernel accepted,
/// which needs no re-check; with `--recheck` every entry is checked again.
#[test]
fn a_carried_entry_this_kernel_accepted_is_preferred_to_one_needing_a_recheck() {
    let dir = temp_project("prefer", ABCD);
    let cache = temp_dir("prefer-cache");
    run_as_build(&dir, &cache, Some(("matchingbuild", KERNEL)), false);
    // Newest first: modification times have a coarse resolution.
    std::thread::sleep(std::time::Duration::from_millis(1100));
    run_as_build(
        &dir,
        &cache,
        Some(("otherkernelbuild", "anotherkernel")),
        false,
    );
    let fresh = run(&Source::Project("p".to_string(), dir.clone()), true, None);
    let carried = run_as_build(&dir, &copy_cache(&cache, "prefer-copy", &[]), None, true);
    let s = carried.stats;
    assert_eq!(
        (s.namespace_carried, s.namespace_rechecked, s.rechecked),
        (4, 0, 0),
        "an entry needing a re-check was used: {s:?}"
    );
    assert!(s.hits > 0, "{s:?}");
    assert!(
        carried.dump == fresh.dump,
        "{}",
        first_difference(&fresh.dump, &carried.dump)
    );
    let source = Source::Project("p".to_string(), dir.clone());
    let again = with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        session.use_check_cache(&cache);
        session.elab.set_carry_over(true);
        session.elab.set_recheck(true);
        finish_run(session, &source)
    });
    let s = again.stats;
    assert_eq!((s.namespace_rechecked, s.rechecked), (4, s.hits), "{s:?}");
    assert_eq!((s.refused, s.refused_on_recheck), (0, 0), "{s:?}");
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// What a session that carried something over writes is carried over too,
/// never exact: an edited `B` elaborated over a carried `A` is a miss for
/// an exact check, and a carried-over hit for the next carrying one.
#[test]
fn what_is_written_over_carried_entries_is_not_exact() {
    let dir = temp_project("carry-taint", ABC);
    let cache = temp_dir("carry-taint-cache");
    run_as_build(&dir, &cache, Some(("earlierbuild", KERNEL)), false);
    write_file(&dir, "src/B.sw", &format!("-- a comment\n{}", ABC[1].1));
    let carrying = run_as_build(&dir, &cache, None, true);
    assert_eq!(
        (
            carrying.stats.namespace_carried,
            carrying.stats.namespace_written
        ),
        (2, 1),
        "{:?}",
        carrying.stats
    );
    let again = run_as_build(
        &dir,
        &copy_cache(&cache, "carry-taint-copy", &[]),
        None,
        true,
    );
    assert_eq!(again.stats.namespace_carried, 3, "{:?}", again.stats);
    let exact = run_as_build(&dir, &cache, None, false);
    assert_eq!(exact.stats.namespace_hits, 0, "{:?}", exact.stats);
    // The exact check rewrote them as exact.
    let warm = run_as_build(&dir, &cache, None, false);
    assert_eq!(
        (warm.stats.namespace_hits, warm.stats.carried_over()),
        (3, 0),
        "{:?}",
        warm.stats
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A carried-over replay that fails after it began leaves another build's
/// state behind (the names it declared, the library files it loaded): what
/// the session then elaborates and writes is not exact, and is counted for
/// the label.
#[test]
fn a_carried_entry_that_misses_late_leaves_the_session_carried() {
    let dir = temp_project("carry-late", ABC);
    let cache = temp_dir("carry-late-cache");
    run_as_build(&dir, &cache, Some(("earlierbuild", KERNEL)), false);
    let late = run_as_build_late(&dir, &cache, None, true, true);
    assert_eq!(
        (
            late.stats.namespace_carried_late,
            late.stats.namespace_carried,
            late.stats.namespace_written
        ),
        (3, 0, 3),
        "{:?}",
        late.stats
    );
    assert!(late.stats.carried_over_units().is_some());
    let exact = run_as_build(&dir, &cache, None, false);
    assert_eq!(exact.stats.namespace_hits, 0, "{:?}", exact.stats);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// Set in the child processes of [`carry_across_a_library_change`], which
/// each read their own copy of the library (a process reads it once).
const CARRY_CHILD: &str = "STITCHWORT_CARRY_CHILD";

/// A namespace `A` that refers to `ExitStatus.carryProbe`, a declaration
/// the test adds to `ExitStatus/ExitStatus.sw`, and a namespace `C` that
/// uses no library file.
const PROBE: &[(&str, &str)] = &[
    (
        "src/A.sw",
        "namespace A\n\nimport Std (ExitStatus)\n\ndef probe: Nat := ExitStatus.carryProbe + 1\n",
    ),
    ("src/C.sw", "namespace C\n\ndef three: Nat := 3\n"),
];

/// The probe declaration, as the earlier build's library has it.
const PROBE_BEFORE: &str =
    "\n--| A declaration for the check cache's tests.\ndef ExitStatus.carryProbe: Nat := 1\n";

/// The project in [`PROBE`] is checked by an earlier build with a library
/// ending in [`PROBE_BEFORE`], then by this build, carrying over, with the
/// library ending in `after` instead; `expect` checks that session's
/// statistics, and the session must hold what a fresh check does. Each
/// side runs in a child process (the test binary again, as test `name`),
/// since a process reads the library once.
fn carry_across_a_library_change(name: &str, after: &str, expect: fn(&Stats)) {
    if let Some(phase) = std::env::var_os(CARRY_CHILD) {
        let var = |v: &str| PathBuf::from(std::env::var_os(v).unwrap());
        stitchwort_elab::use_std_dir(&var("CARRY_STD")).expect("a library of its own");
        let (dir, cache) = (var("CARRY_DIR"), var("CARRY_CACHE"));
        if phase == "write" {
            let written = run_as_build(&dir, &cache, Some(("earlierbuild", KERNEL)), false);
            assert_eq!(written.stats.namespace_written, 2, "{:?}", written.stats);
            return;
        }
        let fresh = run(&Source::Project("p".to_string(), dir.clone()), true, None);
        let carried = run_as_build(&dir, &cache, None, true);
        assert!(fresh.dump.contains("\naccepted true\n"), "{}", fresh.dump);
        assert!(
            carried.dump == fresh.dump,
            "carrying over changed the result: {}",
            first_difference(&fresh.dump, &carried.dump)
        );
        expect(&carried.stats);
        return;
    }
    let library = |name: &str, tail: &str| {
        let std = std_copy(name);
        let file = std.join("ExitStatus/ExitStatus.sw");
        let text = std::fs::read_to_string(&file).unwrap();
        std::fs::write(&file, format!("{text}{tail}")).unwrap();
        std
    };
    let before = library("carry-std-before", PROBE_BEFORE);
    let after = library("carry-std-after", after);
    let dir = temp_project("carry-std-project", PROBE);
    let cache = temp_dir("carry-std-cache");
    for (phase, std) in [("write", &before), ("carry", &after)] {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                &format!("check_cache::{name}"),
                "--exact",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CARRY_CHILD, phase)
            .env("CARRY_STD", std)
            .env("CARRY_DIR", &dir)
            .env("CARRY_CACHE", &cache)
            .output()
            .expect("can run the test binary");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains("1 passed"),
            "the {phase} child failed ({}):\n{stdout}\n{}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
    for d in [&before, &after, &dir, &cache] {
        let _ = std::fs::remove_dir_all(d);
    }
}

/// A carried namespace's entry isn't used when a library declaration it
/// refers to changed, though its own source didn't: the library files'
/// keys aren't compared for a carried entry, so the content hashes are
/// what find it. It is elaborated again, over what the replay left, and
/// counted; `C` is still carried.
#[test]
fn a_carried_namespace_whose_library_dependency_changed_is_elaborated_again() {
    carry_across_a_library_change(
        "a_carried_namespace_whose_library_dependency_changed_is_elaborated_again",
        "\n--| A declaration for the check cache's tests.\ndef ExitStatus.carryProbe: Nat := 2\n",
        |stats| {
            assert_eq!(
                (
                    stats.namespace_carried,
                    stats.namespace_carried_late,
                    stats.namespace_written
                ),
                (1, 1, 1),
                "{stats:?}"
            );
        },
    );
}

/// A change to a library file a carried namespace loads, elsewhere than
/// what it refers to, doesn't stop it being carried over.
#[test]
fn a_library_change_a_carried_namespace_does_not_use_still_carries() {
    carry_across_a_library_change(
        "a_library_change_a_carried_namespace_does_not_use_still_carries",
        &format!("{PROBE_BEFORE}\n--| Another.\ndef ExitStatus.carryOther: Nat := 5\n"),
        |stats| {
            assert_eq!(
                (
                    stats.namespace_carried,
                    stats.namespace_carried_late,
                    stats.namespace_misses
                ),
                (2, 0, 0),
                "{stats:?}"
            );
        },
    );
}

// ---- Deferred equations (docs/proposals/search-cache.md §2, SW-4954) ----

/// A library file whose two definitions have equations made on demand, the
/// second's naming the first.
const EQUATIONS_FILE: &str = "def Nat.libDouble: (n: Nat) → Nat\n  | Zero => Zero\n  \
     | Succ k => Succ (Succ (Nat.libDouble k))\n\n\
     def Nat.libQuad: (n: Nat) → Nat\n  | Zero => Zero\n  \
     | Succ k => Nat.libDouble (Succ (Succ (Nat.libQuad k)))\n";

/// A session whose library is `A.sw` holding `text`, given to `setup` (its
/// check cache, say) before anything loads; then every library file is
/// loaded and every deferred equation made, as `search` makes them. What
/// `setup` gave, the session's dump and the cache's statistics.
fn with_equations<R: Send>(
    text: &str,
    setup: impl FnOnce(&mut Session) -> R + Send,
) -> (R, String, Stats) {
    with_stack(STACK, || {
        let mut session =
            Session::with_library_files(&[("A.sw", text)], false, false).expect("a session");
        let r = setup(&mut session);
        session
            .elab
            .load_all_libraries()
            .expect("the library loads");
        session
            .elab
            .generate_deferred_equations()
            .expect("the equations are made");
        (
            r,
            canonical_dump(&session.elab),
            session.elab.check_cache_stats(),
        )
    })
}

/// Sets `store` as the session's check cache, checking its entries again
/// with `recheck`.
fn through(store: &MemoryStore, recheck: bool) -> impl FnOnce(&mut Session) + Send + '_ {
    move |s| {
        s.elab.set_check_cache(Rc::new(store.clone()));
        s.elab.set_recheck(recheck);
    }
}

#[test]
fn deferred_equations_replay_from_the_cache_unchanged() {
    let (_, fresh, _) = with_equations(EQUATIONS_FILE, |_| ());
    let store = MemoryStore::default();
    let (_, cold, c) = with_equations(EQUATIONS_FILE, through(&store, false));
    assert!(
        cold == fresh,
        "writing the equations changed the result: {}",
        first_difference(&fresh, &cold)
    );
    assert!(c.equation_misses >= 2 && c.equation_hits == 0, "{c:?}");
    // The core's and `A.sw`'s.
    assert_eq!(c.equation_entries_written, 2, "{c:?}");
    let (_, warm, w) = with_equations(EQUATIONS_FILE, through(&store, false));
    assert!(
        warm == fresh,
        "replaying the equations changed the result: {}",
        first_difference(&fresh, &warm)
    );
    assert_eq!(
        (
            w.equation_hits,
            w.equation_misses,
            w.equation_entries_written
        ),
        (c.equation_misses, 0, 0),
        "{w:?}"
    );
    assert_eq!((w.refused, w.equation_rechecked), (0, 0), "{w:?}");
}

/// [`through`], in a session that records what the editor's does.
fn recording(store: &MemoryStore) -> impl FnOnce(&mut Session) + Send + '_ {
    move |s| {
        s.elab.enable_navigation();
        s.elab.enable_expression_types();
        through(store, false)(s);
    }
}

/// The lines of a dump that navigation recorded.
fn navigation(dump: &str) -> Vec<&str> {
    dump.lines().filter(|l| l.starts_with("nav ")).collect()
}

/// Making equations records no navigation, so the editor's segments hold
/// none, rather than all of their file's each (SW-8974).
#[test]
fn an_equations_segment_holds_no_navigation() {
    let dirs = [temp_dir("eqs-editor"), temp_dir("eqs-command")];
    let make = |editor: bool, dir: &Path| {
        with_equations(EQUATIONS_FILE, |s| {
            if editor {
                s.elab.enable_navigation();
                s.elab.enable_expression_types();
            }
            s.use_check_cache(dir);
        })
    };
    let (_, made, m) = make(true, &dirs[0]);
    let (_, replayed, r) = make(true, &dirs[0]);
    assert_eq!((m.equation_hits, r.equation_misses), (0, 0));
    assert!(navigation(&made).iter().any(|l| l.starts_with("nav expr ")));
    assert_eq!(navigation(&replayed), navigation(&made));

    make(false, &dirs[1]);
    let [editor, command] = dirs.each_ref().map(|dir| -> u64 {
        (std::fs::read_dir(dir.join("check")).expect("the cache's folder"))
            .map(|entry| entry.expect("an entry"))
            .filter(|entry| entry.file_name().to_string_lossy().contains("eqs."))
            .map(|entry| entry.metadata().expect("its size").len())
            .sum()
    });
    assert!(
        command > 0 && editor < command + command / 10,
        "{editor} bytes where a command's take {command}"
    );
    for dir in &dirs {
        let _ = std::fs::remove_dir_all(dir);
    }
}

/// A session with no equations entry of its own replays the editor's, and
/// writes none; it makes afresh only those that the editor's lacks
/// (SW-8974).
#[test]
fn deferred_equations_replay_from_an_entry_that_holds_more() {
    let (_, fresh, _) = with_equations(EQUATIONS_FILE, |_| ());
    let store = MemoryStore::default();
    let (_, _, c) = with_equations(EQUATIONS_FILE, recording(&store));
    let (_, read, r) = with_equations(EQUATIONS_FILE, through(&store, false));
    assert!(read == fresh, "{}", first_difference(&fresh, &read));
    assert_eq!(
        (
            r.equation_hits,
            r.equation_misses,
            r.equation_entries_written,
            r.refused
        ),
        (c.equation_misses, 0, 0, 0),
        "{r:?}"
    );
    let (_, _, e) = with_equations(EQUATIONS_FILE, recording(&store));
    assert_eq!((e.equation_misses, e.equation_entries_written), (0, 0));
}

#[test]
fn recheck_sends_replayed_equations_through_the_kernel() {
    let (_, fresh, _) = with_equations(EQUATIONS_FILE, |_| ());
    let store = MemoryStore::default();
    with_equations(EQUATIONS_FILE, through(&store, false));
    let (_, rechecked, s) = with_equations(EQUATIONS_FILE, through(&store, true));
    assert!(
        rechecked == fresh,
        "{}",
        first_difference(&fresh, &rechecked)
    );
    assert!(s.equation_hits > 0, "{s:?}");
    assert_eq!(s.equation_rechecked, s.equation_hits, "{s:?}");
    assert_eq!((s.refused, s.refused_on_recheck), (0, 0), "{s:?}");
}

/// Equations another build wrote, with this build's kernel side, aren't
/// carried over with the library files that are: they are made fresh, and
/// not written, since the session holds what this build didn't elaborate.
#[test]
fn deferred_equations_are_never_carried_over() {
    let (_, fresh, _) = with_equations(EQUATIONS_FILE, |_| ());
    let cache = temp_dir("equations-carry");
    let (_, _, earlier) = with_equations(EQUATIONS_FILE, |s| {
        s.use_check_cache_as_build(&cache, "earlierbuild", KERNEL);
    });
    assert_eq!(earlier.equation_entries_written, 2, "{earlier:?}");
    let (_, carried, s) = with_equations(EQUATIONS_FILE, |s| {
        s.use_check_cache(&cache);
        s.elab.set_carry_over(true);
    });
    let _ = std::fs::remove_dir_all(&cache);
    assert!(carried == fresh, "{}", first_difference(&fresh, &carried));
    assert!(s.carried > 0, "no library file was carried over: {s:?}");
    assert_eq!(
        (
            s.equation_hits,
            s.equation_misses,
            s.equation_entries_written
        ),
        (0, earlier.equation_misses, 0),
        "{s:?}"
    );
}

/// `text`'s equations entry for `A.sw`, written in `store` by a session with
/// the library `written`, forged (as a key that misses an input would leave
/// it) into the entry `text`'s session reads, each segment filed under
/// `rename` of its definition: that session's dump and statistics, and a
/// fresh session's dump.
fn with_forged_equations(
    written: &str,
    text: &str,
    rename: fn(&str) -> String,
) -> (String, Stats, String) {
    let store = MemoryStore::default();
    let ((unit, from), ..) = with_equations(written, |s| {
        through(&store, false)(s);
        s.elab.equations_entry_of("A.sw").expect("an entry")
    });
    let bytes = store.read(&unit, &from).expect("the entry was written");
    let ((), dump, stats) = with_equations(text, |s| {
        through(&store, false)(s);
        let (unit, to) = s.elab.equations_entry_of("A.sw").expect("an entry");
        let forged = (s.elab)
            .equations_entry_forged(&unit, &bytes, &from, &to, rename)
            .expect("a forged entry");
        store.write(&unit, &to, &forged);
    });
    let (_, fresh, _) = with_equations(text, |_| ());
    (dump, stats, fresh)
}

/// A segment whose definition has another hash than the one it was made
/// against isn't admitted, whatever its key says (check 5): `Nat.libDouble`'s
/// first arm changed, so both definitions' equations are made fresh, as
/// they would be without the cache, while the core's still replay.
#[test]
fn an_equations_segment_whose_definition_changed_is_made_fresh() {
    let edited = EQUATIONS_FILE.replacen("| Zero => Zero", "| Zero => 0 + 0", 1);
    assert_ne!(edited, EQUATIONS_FILE);
    let (dump, s, fresh) = with_forged_equations(EQUATIONS_FILE, &edited, str::to_string);
    assert!(dump == fresh, "{}", first_difference(&fresh, &dump));
    assert_eq!((s.equation_misses, s.refused), (2, 0), "{s:?}");
    assert!(
        s.equation_hits > 0,
        "the core's equations didn't replay: {s:?}"
    );
}

/// A segment filed under another definition than the one it makes isn't
/// admitted: the two segments of `A.sw` swapped are both made fresh.
#[test]
fn an_equations_segment_filed_under_another_definition_is_made_fresh() {
    let swap = |k: &str| match k {
        "Std.Nat.libDouble" => "Std.Nat.libQuad".to_string(),
        "Std.Nat.libQuad" => "Std.Nat.libDouble".to_string(),
        other => other.to_string(),
    };
    let (dump, s, fresh) = with_forged_equations(EQUATIONS_FILE, EQUATIONS_FILE, swap);
    assert!(dump == fresh, "{}", first_difference(&fresh, &dump));
    assert_eq!((s.equation_misses, s.refused), (2, 0), "{s:?}");
}

/// A store that keeps no equations entry (`BundleStore`; a search's
/// `LayeredStore::for_equations` keeps them, SW-4976) has the equations made fresh, as
/// without a cache, and none encoded only to be dropped.
#[test]
fn a_store_that_keeps_no_equations_entry_makes_them_without_encoding() {
    let (_, fresh, _) = with_equations(EQUATIONS_FILE, |_| ());
    let (_, dump, s) = with_equations(EQUATIONS_FILE, |s| {
        let store = BundleStore(Arc::new(LibraryBundle::default()));
        s.elab.set_check_cache(Rc::new(store));
    });
    assert!(dump == fresh, "{}", first_difference(&fresh, &dump));
    assert!(s.equation_misses >= 2, "{s:?}");
    assert_eq!(
        (s.equation_segments_encoded, s.equation_entries_written),
        (0, 0),
        "{s:?}"
    );
}

/// The standard library files a small program loads, and the core: every
/// deferred equation made once is stored, so the next run makes none
/// (none is a segment that encodes but can never replay). The same over
/// all of std is a verifier's job: `stitchwort search --in Std 'Nat'`
/// twice in a fresh cache folder with `STITCHWORT_CACHE_DEBUG=1`, the
/// second printing no `eqs.` miss.
#[test]
fn a_warm_run_makes_no_deferred_equation_again() {
    let run_equations = |store: Option<&MemoryStore>| {
        with_stack(STACK, || {
            let mut session = Session::for_stack(STACK);
            if let Some(store) = store {
                session.elab.set_check_cache(Rc::new(store.clone()));
            }
            let Source::File(name, text) = small_program() else {
                unreachable!("a file")
            };
            session.load(&name, &text).expect("the program checks");
            (session.elab)
                .generate_deferred_equations()
                .expect("the equations are made");
            (
                (dump_by_name(&session), made_but_for_times(&made(&session))),
                session.elab.check_cache_stats(),
            )
        })
    };
    let same = |fresh: &(String, Vec<String>), other: &(String, Vec<String>)| {
        assert!(fresh.0 == other.0, "{}", lines_apart(&fresh.0, &other.0));
        assert!(fresh.1 == other.1, "definitions in another order");
    };
    let (fresh, _) = run_equations(None);
    let store = MemoryStore::default();
    let (cold, c) = run_equations(Some(&store));
    same(&fresh, &cold);
    assert!(c.equation_misses > 0, "{c:?}");
    assert_eq!(c.equation_segments_encoded, c.equation_misses, "{c:?}");
    let (warm, w) = run_equations(Some(&store));
    same(&fresh, &warm);
    assert_eq!(
        (w.equation_misses, w.equation_hits, w.refused),
        (0, c.equation_misses, 0),
        "{w:?}"
    );
}

// ---- Type index entries (docs/proposals/search-cache.md §3, SW-4956) ----

/// A library file whose declarations' types name others only once unfolded
/// (`Nat.libAlias` is `Nat`).
const TYPE_INDEX_FILE: &str = "def Nat.libAlias: Type := Nat\n\n\
     def Nat.libDouble: Nat.libAlias → Nat.libAlias\n  | Zero => Zero\n  \
     | Succ k => Succ (Succ (Nat.libDouble k))\n";

/// A session whose library is `A.sw` holding `text`, given to `setup`, then
/// loaded; `search`'s candidates are listed with what they name. Each
/// candidate's index is checked against one worked out with no cache. The
/// candidates' (path, names) and the cache's statistics.
fn candidate_indexes(
    text: &str,
    setup: impl FnOnce(&mut Session) + Send,
) -> (Vec<(String, String)>, Stats) {
    with_stack(STACK, || {
        let mut session =
            Session::with_library_files(&[("A.sw", text)], false, false).expect("a session");
        setup(&mut session);
        session
            .elab
            .load_all_libraries()
            .expect("the library loads");
        session
            .elab
            .generate_deferred_equations()
            .expect("the equations are made");
        let g = &session.elab.ev();
        let candidates = session.elab.search_candidates(&|_, _| true);
        let out = candidates
            .iter()
            .map(|c| {
                let fresh = session.elab.type_index(&c.ty);
                let names = format!("{:?} {:?} {:?}", c.index.ty, c.index.data, c.index.ctors);
                assert_eq!(
                    names,
                    format!("{:?} {:?} {:?}", fresh.ty, fresh.data, fresh.ctors),
                    "`{}`'s index differs from a fresh one",
                    c.item.path(g)
                );
                (c.item.path(g), names)
            })
            .collect();
        (out, session.elab.check_cache_stats())
    })
}

#[test]
fn type_indexes_replay_from_the_cache_unchanged() {
    let (fresh, _) = candidate_indexes(TYPE_INDEX_FILE, |_| ());
    let store = MemoryStore::default();
    let (cold, c) = candidate_indexes(TYPE_INDEX_FILE, |s| through(&store, false)(s));
    assert_eq!(cold, fresh);
    assert!(c.type_index_misses > 0 && c.type_index_hits == 0, "{c:?}");
    // The core's and `A.sw`'s.
    assert_eq!(c.type_index_entries_written, 2, "{c:?}");
    let (warm, w) = candidate_indexes(TYPE_INDEX_FILE, |s| through(&store, false)(s));
    assert_eq!(warm, fresh);
    assert_eq!(
        (
            w.type_index_hits,
            w.type_index_misses,
            w.type_index_entries_written
        ),
        (c.type_index_misses, 0, 0),
        "{w:?}"
    );
}

/// As the equations: from the editor's entries where there is none (SW-8974).
#[test]
fn type_indexes_replay_from_an_entry_that_holds_more() {
    let (fresh, _) = candidate_indexes(TYPE_INDEX_FILE, |_| ());
    let store = MemoryStore::default();
    let (_, c) = candidate_indexes(TYPE_INDEX_FILE, |s| recording(&store)(s));
    let (read, r) = candidate_indexes(TYPE_INDEX_FILE, |s| through(&store, false)(s));
    assert_eq!(read, fresh);
    assert_eq!(
        (
            r.type_index_hits,
            r.type_index_misses,
            r.type_index_entries_written
        ),
        (c.type_index_misses, 0, 0),
        "{r:?}"
    );
}

/// A changed library file is another key: the entry of the old text isn't
/// read, and the new one's index is its own.
#[test]
fn a_changed_definitions_type_index_entry_is_not_used() {
    let store = MemoryStore::default();
    candidate_indexes(TYPE_INDEX_FILE, |s| through(&store, false)(s));
    let changed = TYPE_INDEX_FILE.replace("Zero => Zero", "Zero => Succ Zero");
    let (fresh, _) = candidate_indexes(&changed, |_| ());
    let (read, r) = candidate_indexes(&changed, |s| through(&store, false)(s));
    assert_eq!(read, fresh);
    // The core's entry is used; `A.sw`'s items are worked out.
    assert!(r.type_index_misses > 0, "{r:?}");
    assert!(r.type_index_entries_written == 1, "{r:?}");
}

/// Set in the child processes of [`the_lints_switch_is_part_of_the_key`]:
/// the switch is read once per process.
const LINTS_CHILD: &str = "STITCHWORT_LINTS_CHILD";

/// `STITCHWORT_LINTS` is part of every entry's key: a project checked with
/// lints on, then warm with them off, shows no lint (and the other way
/// round), instead of the lints the entry was stored with.
#[test]
fn the_lints_switch_is_part_of_the_key() {
    if std::env::var_os(LINTS_CHILD).is_some() {
        let dir = PathBuf::from(std::env::var_os("LINTS_DIR").unwrap());
        let cache = PathBuf::from(std::env::var_os("LINTS_CACHE").unwrap());
        let run = run_as_build(&dir, &cache, None, false);
        println!("LINTS-SHOWN {}", run.dump.contains("as the range"));
        return;
    }
    let dir = temp_project(
        "lints-switch-project",
        &[(
            "src/A.sw",
            "namespace A\n\nimport Std (List)\n\ndef five: List Nat := List.range 1 5\n",
        )],
    );
    let cache = temp_dir("lints-switch-cache");
    let shown = |switch: &str| {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "check_cache::the_lints_switch_is_part_of_the_key",
                "--exact",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(LINTS_CHILD, "1")
            .env("STITCHWORT_LINTS", switch)
            .env("LINTS_DIR", &dir)
            .env("LINTS_CACHE", &cache)
            .output()
            .expect("can run the test binary");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "child failed:\n{stdout}");
        stdout.contains("LINTS-SHOWN true")
    };
    assert!(shown("1"), "lints on show the range hint");
    assert!(!shown("0"), "a warm run with lints off shows stale lints");
    assert!(shown("1"), "a warm run with lints on lost them");
    for d in [&dir, &cache] {
        let _ = std::fs::remove_dir_all(d);
    }
}

/// A local definition that uses a `let` of its owner has a run twin
/// `owner.go%run`, declared after the owner, which the owner's run body
/// calls. Replay checks a group's run body as soon as the group is final,
/// so it must wait for the twin: without that the entry was refused as a
/// late miss ("reference to an unknown definition") on every read, and
/// elaborated and written again each time (SW-6751).
#[test]
fn an_entry_whose_run_body_calls_a_later_run_twin_replays() {
    let dir = temp_project(
        "run-twin",
        &[(
            "src/R.sw",
            "namespace R\n\ndef total (xs: List Nat): Nat :=\n  let bonus := xs.length + 1\n  \
             def go (n: Nat) (acc: Nat): Nat := acc + bonus + n\n  xs.foldLeft 0 (acc n => go n acc)\n",
        )],
    );
    let cache = temp_dir("run-twin-cache");
    let (first, _) = run_target(&dir, &target(&[]), Some(&cache), false);
    assert_eq!(first.stats.namespace_written, 1);
    for apart in [false, true] {
        let (late, written) = with_stack(STACK, || {
            let mut session = Session::navigable_for_stack(STACK);
            session.elab.set_time_functions_apart(apart);
            session.use_check_cache(&cache);
            let files = DiskFiles { root: dir.clone() };
            (session.load_project(&files, "p", &target(&[]))).expect("the project checks");
            let stats = session.elab.check_cache_stats();
            (stats.late_misses, stats.namespace_written)
        });
        assert_eq!((late, written), (0, 0), "apart: {apart}");
    }
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}
