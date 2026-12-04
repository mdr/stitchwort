//! The playground's AoC check cache read in another order than it was
//! written in (SW-5823).
//!
//! `web/bundle-aoc-cache.mjs` makes the entries with one check of the whole
//! project, the first day's file open; a reader opens whichever day they
//! like, and the server checks that day's namespaces first. A step-count
//! function (`f.time`) is in the entry of whichever namespace named it first
//! in the writing session, so a reader whose order puts another user of
//! `f.time` first makes it there, and the holder's entry would then be a
//! miss: the namespace checked in the tab on every visit, as the shipped
//! entries aren't rewritten. So the maker checks the project again from
//! its entries with `Options::time_functions_apart`, which writes such
//! entries again to depend on `f.time`, until nothing is written.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

use serde_json::json;
use stitchwort_driver::check_cache::{EntrySink, LibraryBundle, StoreEvent, StoreLog};
use stitchwort_lsp::{Inline, Memory, MemoryProject, Options, RestoredEntries};

use crate::common;

pub(crate) const STACK: usize = 256 * 1024 * 1024;
pub(crate) const ROOT: &str = "/playground/aoc";

pub(crate) type Entries = Vec<(String, [u8; 32], Vec<u8>)>;

/// `aoc/`'s shared namespaces and its 2026 days, with their inputs: a
/// project small enough to check in a test, whose days share the library's
/// and `Aoc.Common`'s time functions.
pub(crate) fn small_aoc() -> BTreeMap<String, String> {
    fn walk(dir: &std::path::Path, root: &std::path::Path, out: &mut BTreeMap<String, String>) {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                walk(&p, root, out);
            } else if let Ok(t) = std::fs::read_to_string(&p) {
                out.insert(
                    p.strip_prefix(root).unwrap().to_string_lossy().into_owned(),
                    t,
                );
            }
        }
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let mut files = BTreeMap::new();
    for part in ["src/Aoc/Common", "src/Aoc/Year2026", "inputs/2026"] {
        walk(&root.join(part), &root, &mut files);
    }
    files
}

/// What one server did with the project's check cache.
struct Checked {
    /// The entries it wrote.
    wrote: Entries,
    log: Vec<(String, StoreEvent)>,
}

impl Checked {
    fn count(&self, event: StoreEvent) -> usize {
        self.log.iter().filter(|(_, e)| *e == event).count()
    }

    fn units(&self, event: StoreEvent) -> Vec<&str> {
        (self.log.iter())
            .filter(|(_, e)| *e == event)
            .map(|(unit, _)| unit.as_str())
            .collect()
    }
}

/// Checks the project as the playground's worker does: a new server with
/// the library's bundle and the entries `restored`, the documents `open`
/// opened one after another, each checked to the end (the whole project
/// after the first). With `apart`, as the maker's later passes check it.
fn check(
    files: &BTreeMap<String, String>,
    restored: &Entries,
    open: &[&str],
    apart: bool,
) -> Checked {
    let memory = Arc::new(Memory::default());
    memory.add(MemoryProject {
        root: ROOT.into(),
        sources: vec!["src".into()],
        files: Arc::new(files.clone()),
    });
    let mut options = Options::new(STACK);
    (options.time_functions_apart).store(apart, std::sync::atomic::Ordering::Relaxed);
    let log: StoreLog = Default::default();
    options.namespace_log = Some(log.clone());
    let wrote: Arc<Mutex<Entries>> = Default::default();
    let sink = wrote.clone();
    options.entry_sink = Some(EntrySink(Arc::new(move |_, unit, key, entry| {
        (sink.lock().unwrap()).push((unit.to_string(), *key, entry.to_vec()));
    })));
    let mut handed = RestoredEntries::new();
    handed.insert(PathBuf::from(ROOT), restored.clone());
    *options.restored.lock().unwrap() = handed;
    let bundle = common::cached_bundle(&options, STACK);
    let bundle = LibraryBundle::decode(&bundle).expect("this build's bundle");
    options.library.set(Arc::new(bundle)).ok().unwrap();

    let mut server = Inline::new(options, memory).unwrap();
    let send = |s: &mut Inline, m: serde_json::Value| {
        s.receive(&m.to_string());
    };
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
    );
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    );
    for path in open {
        send(
            &mut server,
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": format!("file://{ROOT}/{path}"), "languageId": "stitchwort", "version": 1,
                "text": files[*path],
            }}}),
        );
        while server.tick().1 {}
    }
    drop(server);
    Checked {
        wrote: std::mem::take(&mut *wrote.lock().unwrap()),
        log: std::mem::take(&mut *log.lock().unwrap()),
    }
}

pub(crate) fn day(n: u8) -> String {
    format!("src/Aoc/Year2026/Day{n:02}/Day{n:02}.sw")
}

/// The entries to ship, made as `web/bundle-aoc-cache.mjs` makes them:
/// one check with `open` open, then checks from the entries so far with
/// time functions apart, keeping each unit's last entry, until one writes
/// nothing. Also the units the later passes wrote again.
pub(crate) fn make(files: &BTreeMap<String, String>, open: &str) -> (Entries, Vec<String>) {
    let mut entries = last_per_unit(check(files, &Vec::new(), &[open], false).wrote);
    let mut rewritten = Vec::new();
    for _ in 0..4 {
        let again = check(files, &entries, &[open], true);
        if again.wrote.is_empty() {
            return (entries, rewritten);
        }
        rewritten.extend(again.units(StoreEvent::Wrote).iter().map(|u| u.to_string()));
        entries.extend(again.wrote);
        entries = last_per_unit(entries);
    }
    panic!("the entries never settle: {rewritten:?}");
}

fn last_per_unit(entries: Entries) -> Entries {
    let mut last = BTreeMap::new();
    for (unit, key, entry) in entries {
        last.insert(unit, (key, entry));
    }
    (last.into_iter())
        .map(|(unit, (key, entry))| (unit, key, entry))
        .collect()
}

/// The maker's last step (SW-5808): each day's list of library files comes
/// from the entries as shipped, in a session that loads the library on
/// demand. Every namespace it needs is replayed, none checked again, and
/// every library file loaded is replayed from the bundle.
fn lists_replay(files: &BTreeMap<String, String>, entries: &Entries) {
    let memory = Memory::default();
    memory.add(MemoryProject {
        root: ROOT.into(),
        sources: vec!["src".into()],
        files: Arc::new(files.clone()),
    });
    let options = Options::new(STACK);
    let bundle = common::cached_bundle(&options, STACK);
    let bundle = LibraryBundle::decode(&bundle).expect("this build's bundle");
    let all = bundle.len();
    options.library.set(Arc::new(bundle)).ok().unwrap();
    for n in 1..=3 {
        let prefix = format!("ns.Aoc.Year2026.Day{n:02}");
        let own: Vec<String> = (entries.iter())
            .filter_map(|(unit, ..)| unit.split('+').next())
            .filter(|unit| *unit == prefix || unit.starts_with(&format!("{prefix}.")))
            .map(|unit| unit.trim_start_matches("ns.").to_string())
            .collect();
        assert!(!own.is_empty(), "no entries for day {n}");
        let root = std::path::Path::new(ROOT);
        let (list, stats) =
            stitchwort_lsp::project_library_files(&options, &memory, root, own.clone(), entries)
                .unwrap_or_else(|ds| panic!("day {n}: {:?}", ds.first().map(|d| &d.message)));
        assert_eq!(stats.namespace_misses, 0, "day {n} checked again");
        assert!(stats.namespace_hits >= own.len(), "day {n}: {stats:?}");
        assert_eq!((stats.hits, stats.misses), (list.len(), 0), "day {n}");
        assert!(!list.is_empty() && list.len() < all, "day {n}: {list:?}");
    }
}

/// The entries made with `written` open replay with `first` opened first
/// and `then` after it: every entry found, none written again.
fn replays(written: u8, first: u8, then: u8) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let files = small_aoc();
            let (entries, rewritten) = make(&files, &day(written));
            let namespaces = entries.len();
            assert!(namespaces >= 15, "only {namespaces} entries written");

            let read = check(&files, &entries, &[&day(first), &day(then)], false);
            assert_eq!(
                (
                    read.units(StoreEvent::Wrote),
                    read.units(StoreEvent::Missing)
                ),
                (vec![], vec![]),
                "written with day {written} open, read with day {first} then day {then}"
            );
            assert!(read.count(StoreEvent::Found) >= namespaces);
            assert!(read.wrote.is_empty());
            lists_replay(&files, &entries);
            eprintln!(
                "{namespaces} entries, written at day {written} ({rewritten:?} again, \
                 apart), read at day {first}"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn the_aoc_cache_written_at_day_1_replays_from_day_3() {
    replays(1, 3, 1);
}

#[test]
fn the_aoc_cache_written_at_day_3_replays_from_day_1() {
    replays(3, 1, 2);
}
