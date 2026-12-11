//! The check cache's store: how a unit becomes a file name, and which of a
//! unit's entries eviction keeps (SW-6415, findings 9 and 10 of the SW-6412
//! review).

use super::*;

/// A unit's name is escaped in its file's name: a test's label may hold a
/// `/` (or a space, a quote), and the entry is stored and read all the
/// same. Before, the `/` made a path into a folder that doesn't exist, so
/// the record was never written though `def_written` counted it (SW-6415,
/// finding 10).
#[test]
fn a_unit_name_with_a_slash_is_stored_under_one_escaped_file() {
    let dir = temp_dir("store-slash");
    let cache = CheckCache::at(&dir);
    let key = [7; 32];
    let unit = "dr.ns.P.A.test \"a/b\"";
    cache.write(unit, &key, b"an entry");
    assert_eq!(cache.read(unit, &key).as_deref(), Some(&b"an entry"[..]));
    let names: Vec<String> = (std::fs::read_dir(dir.join("check")).unwrap().flatten())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(
        names
            .iter()
            .filter(|n| n.contains("dr.ns.P.A.test%20%22a%2Fb%22-"))
            .count(),
        1,
        "{names:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A hit marks the entry used, so eviction's newest three by time keep what
/// a check replayed: fill three keys, replay the oldest, write a fourth,
/// and the replayed one survives while the oldest unused one goes
/// (SW-6415, finding 10).
#[test]
fn an_entry_replayed_is_not_the_next_one_evicted() {
    let dir = temp_dir("store-touch");
    let cache = CheckCache::at(&dir);
    let key = |b: u8| [b; 32];
    // The times eviction orders by must differ, and a file's clock is
    // coarser than a test's run.
    let pause = || std::thread::sleep(std::time::Duration::from_millis(20));
    for b in 1..=3 {
        cache.write("ns.P.A", &key(b), &[b]);
        pause();
    }
    assert_eq!(cache.read("ns.P.A", &key(1)).as_deref(), Some(&[1][..]));
    pause();
    cache.write("ns.P.A", &key(4), &[4]);
    assert!(
        cache.read("ns.P.A", &key(1)).is_some(),
        "the entry a replay just used was evicted"
    );
    assert!(
        cache.read("ns.P.A", &key(2)).is_none(),
        "the oldest entry nothing used was kept"
    );
    assert!(cache.read("ns.P.A", &key(3)).is_some());
    assert!(cache.read("ns.P.A", &key(4)).is_some());
    let _ = std::fs::remove_dir_all(&dir);
}

/// Only a run's first write lists the folder; later writes find their
/// unit's older entries in what that listing and the run's own writes
/// noted (SW-6524). Both kinds are still evicted: an entry an earlier run
/// wrote, and one this run wrote.
#[test]
fn later_writes_of_a_run_evict_without_listing_the_folder() {
    let dir = temp_dir("store-later");
    let key = |b: u8| [b; 32];
    CheckCache::at(&dir).write("x.U", &key(1), &[1]);
    let cache = CheckCache::at(&dir);
    cache.write("x.V", &key(1), &[1]);
    cache.write("x.U", &key(2), &[2]);
    assert!(
        cache.read("x.U", &key(1)).is_none(),
        "an earlier run's entry of the unit was kept"
    );
    cache.write("x.U", &key(3), &[3]);
    assert!(
        cache.read("x.U", &key(2)).is_none(),
        "this run's earlier entry of the unit was kept"
    );
    assert!(cache.read("x.U", &key(3)).is_some());
    assert!(cache.read("x.V", &key(1)).is_some());
    let _ = std::fs::remove_dir_all(&dir);
}
