//! The playground's library bundle replayed in two parts: the library
//! files an AoC day needs first, the rest once the day is live
//! (docs/reviews/SW-5693-std-cache-split-sizing.md, §5.3).
//!
//! The hazard is the step-count functions (`f.time`): one lives in the
//! entry of whichever library file named it first when the bundle was
//! written, with every file loaded in canonical order. If a day's list has
//! a file that uses `f.time` without the file whose entry holds it, the
//! replay makes `f.time` itself, and the holder's entry is a miss when it
//! arrives. A cache directory rewrites that entry; the bundle is read-only,
//! so the file would be checked in the reader's tab.
//!
//! The same is then done with the bundle arriving in parts
//! (`LibraryBundle::from_index`), as the page fetches it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;

use stitchwort_driver::check_cache::{BundleStore, LayeredStore, LibraryBundle};
use stitchwort_driver::driver::Session;
use stitchwort_driver::project::{DiskFiles, Target};
use stitchwort_elab::cache::{Stats, library_unit_path};
use stitchwort_lsp::Options;

use crate::common;

const STACK: usize = 256 * 1024 * 1024;

fn big_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

/// Checks `day` (`Aoc.Year2026.Day03`) and the namespaces under it, with
/// what they use, and returns the namespaces checked.
fn check_day(session: &mut Session, day: &str) -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let files = DiskFiles { root };
    let target = Target::Subtrees(vec![day.to_string()]);
    match session.load_project(&files, "aoc", &target) {
        Ok(loaded) => loaded.checked,
        Err(ds) => panic!(
            "{day} doesn't check: {}",
            ds.first().map_or("", |d| d.message.as_str())
        ),
    }
}

/// (library files replayed, checked instead, namespaces replayed, checked
/// instead, entries the kernel refused).
fn counts(stats: &Stats) -> (usize, usize, usize, usize, usize) {
    (
        stats.hits,
        stats.misses,
        stats.namespace_hits,
        stats.namespace_misses,
        stats.refused,
    )
}

/// The library files `day` needs, as paths under `std/`: what a lazy
/// session loads to check it, which is how the build would record a day's
/// list.
fn library_list(options: &Options, day: &str) -> Vec<String> {
    let mut session = stitchwort_lsp::library_session(options);
    check_day(&mut session, day);
    session.elab.loaded_library_files()
}

fn split_replays(day: &'static str) {
    big_stack(move || {
        let options = Options::new(STACK);
        let bytes = common::cached_bundle(&options, STACK);
        let bundle = Arc::new(LibraryBundle::decode(&bytes).expect("this build's bundle"));
        assert!(bundle.left_out.is_empty(), "{:?}", bundle.left_out);
        options.library.set(bundle.clone()).ok().unwrap();
        let session = || stitchwort_lsp::library_session(&Options::new(STACK));

        let list = library_list(&options, day);
        assert!(
            !list.is_empty() && list.len() < bundle.len(),
            "{day} needs {} of the {} library files",
            list.len(),
            bundle.len()
        );

        // The library in two parts, with nothing between them.
        let mut plain = session();
        (plain.elab).set_check_cache(Rc::new(BundleStore(bundle.clone())));
        plain.elab.check_library_targets(&list).unwrap();
        let first = plain.elab.check_cache_stats();
        assert_eq!(
            (first.hits, first.misses, first.refused),
            (list.len(), 0, 0),
            "{day}'s list alone"
        );
        plain.elab.load_all_libraries().unwrap();
        let all = plain.elab.check_cache_stats();
        assert_eq!(
            (all.hits, all.misses, all.refused),
            (bundle.len(), 0, 0),
            "the rest after {day}'s list; loaded in this order: {:?}",
            plain.elab.loaded_library_files()
        );

        in_parts(&bundle, &list, day);

        // As the page would have it: the day's own entries are written by
        // a session that has the whole library, as the build's is.
        let store = Rc::new(LayeredStore::new(bundle.clone()));
        let mut writer = session();
        writer.elab.set_check_cache(store.clone());
        writer.elab.load_all_libraries().unwrap();
        let namespaces = check_day(&mut writer, day);
        let wrote = writer.elab.check_cache_stats();
        assert_eq!(
            (wrote.namespace_written, wrote.namespace_uncacheable),
            (namespaces.len(), 0),
            "{day}'s entries"
        );
        drop(writer);

        // Then the day's list, the day from its entries, and the rest
        // with the day still loaded: stricter than the plan, which goes
        // back to before the day to load the rest.
        let mut reader = session();
        reader.elab.set_check_cache(store);
        reader.elab.check_library_targets(&list).unwrap();
        assert_eq!(check_day(&mut reader, day), namespaces);
        let live = reader.elab.check_cache_stats();
        assert_eq!(
            counts(&live),
            (list.len(), 0, namespaces.len(), 0, 0),
            "{day} from its entries on its list"
        );
        let listed: BTreeSet<String> = list.iter().cloned().collect();
        let loaded: BTreeSet<String> = reader.elab.loaded_library_files().into_iter().collect();
        assert_eq!(loaded, listed, "{day} loaded files outside its list");
        reader.elab.load_all_libraries().unwrap();
        let rest = reader.elab.check_cache_stats();
        assert_eq!(
            counts(&rest),
            (bundle.len(), 0, namespaces.len(), 0, 0),
            "the rest after {day}"
        );
        eprintln!(
            "{day}: {} of {} library files, {} namespaces",
            list.len(),
            bundle.len(),
            namespaces.len()
        );
    });
}

/// The bundle as the page gets it (`pkg/std.cache/`): its index, then the
/// files of `list` one by one, then the rest joined. A session reading it
/// replays `list` from the first part and everything from both.
fn in_parts(whole: &Arc<LibraryBundle>, list: &[String], day: &str) {
    let parts = Arc::new(LibraryBundle::from_index(&whole.index()).expect("this build's index"));
    assert_eq!(parts.id(), whole.id());
    let mut records: BTreeMap<String, Vec<u8>> = (whole.records().into_iter())
        .map(|(unit, _, record)| (library_unit_path(&unit).unwrap(), record))
        .collect();
    assert_eq!(records.len(), whole.len());
    let all: Vec<String> = records.keys().cloned().collect();
    assert_eq!(parts.lacking(), all);

    for path in list {
        let record = records.remove(path).expect("an entry for each file listed");
        assert_eq!(parts.add_records(&record), Some(1), "{path}");
    }
    assert!(!parts.is_whole());
    let rest: Vec<String> = records.keys().cloned().collect();
    assert_eq!(parts.lacking(), rest, "after {day}'s list");

    let mut session = stitchwort_lsp::library_session(&Options::new(STACK));
    (session.elab).set_check_cache(Rc::new(BundleStore(parts.clone())));
    session.elab.check_library_targets(list).unwrap();
    let first = session.elab.check_cache_stats();
    assert_eq!(
        (first.hits, first.misses, first.refused),
        (list.len(), 0, 0),
        "{day}'s list from its part"
    );

    // The store the session already holds reads the rest as it arrives.
    let joined: Vec<u8> = records.into_values().flatten().collect();
    assert_eq!(parts.add_records(&joined), Some(rest.len()));
    assert!(parts.is_whole() && parts.lacking().is_empty());
    session.elab.load_all_libraries().unwrap();
    let all = session.elab.check_cache_stats();
    assert_eq!(
        (all.hits, all.misses, all.refused),
        (whole.len(), 0, 0),
        "the rest from its part, after {day}'s list"
    );
    assert_eq!(parts.encode(), whole.encode());
}

#[test]
fn the_library_bundle_replays_split_at_2026_day_3s_list() {
    split_replays("Aoc.Year2026.Day03");
}

#[test]
fn the_library_bundle_replays_split_at_2026_day_1s_list() {
    split_replays("Aoc.Year2026.Day01");
}
