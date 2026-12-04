//! The language server starting with part of the library (SW-5809,
//! docs/reviews/SW-5693-std-cache-split-sizing.md §6, stage 3): the
//! playground fetches the library files an AoC day needs first, and the
//! rest once the day is live. Until the rest arrives the server only
//! replays: the day's namespaces are checked from their shipped entries
//! and published, and whatever would be elaborated (an edit, a namespace
//! that needs a library file whose entry hasn't arrived) waits, so the
//! library is never checked in the reader's tab.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use serde_json::{Value, json};
use stitchwort_driver::check_cache::LibraryBundle;
use stitchwort_elab::cache::{Stats, library_unit_path};
use stitchwort_lsp::{Inline, Memory, MemoryProject, Options, RestoredEntries};

use crate::aoc_cache_order::{Entries, ROOT, STACK, day, make, small_aoc};
use crate::common;

/// The day's own namespaces, from the shipped entries' units.
fn own_namespaces(entries: &Entries, n: u8) -> Vec<String> {
    let prefix = format!("ns.Aoc.Year2026.Day{n:02}");
    (entries.iter())
        .filter_map(|(unit, ..)| unit.split('+').next())
        .filter(|unit| *unit == prefix || unit.starts_with(&format!("{prefix}.")))
        .map(|unit| unit.trim_start_matches("ns.").to_string())
        .collect()
}

/// What the playground has before the day is live: the shipped entries, and
/// the whole bundle, the day's list, and each library file's record.
struct Shipped {
    files: BTreeMap<String, String>,
    entries: Entries,
    whole: Arc<LibraryBundle>,
    list: Vec<String>,
    records: BTreeMap<String, Vec<u8>>,
}

fn shipped(n: u8) -> Shipped {
    let files = small_aoc();
    let (entries, _) = make(&files, &day(n));
    let options = Options::new(STACK);
    let bytes = common::cached_bundle(&options, STACK);
    let whole = Arc::new(LibraryBundle::decode(&bytes).expect("this build's bundle"));
    options.library.set(whole.clone()).ok().unwrap();
    let memory = Memory::default();
    memory.add(project(&files));
    let (list, _) = stitchwort_lsp::project_library_files(
        &options,
        &memory,
        Path::new(ROOT),
        own_namespaces(&entries, n),
        &entries,
    )
    .unwrap_or_else(|ds| panic!("day {n}: {:?}", ds.first().map(|d| &d.message)));
    assert!(!list.is_empty() && list.len() < whole.len(), "{list:?}");
    let records = (whole.records().into_iter())
        .map(|(unit, _, record)| (library_unit_path(&unit).unwrap(), record))
        .collect();
    Shipped {
        files,
        entries,
        whole,
        list,
        records,
    }
}

fn project(files: &BTreeMap<String, String>) -> MemoryProject {
    MemoryProject {
        root: ROOT.into(),
        sources: vec!["src".into()],
        files: Arc::new(files.clone()),
    }
}

/// A server as the playground's worker starts one: the library bundle
/// from its index with the records of `first` only, the day's `list`, and
/// the shipped entries; initialised with the open scope.
fn server(shipped: &Shipped, list: &[String], first: &[String]) -> (Inline, Arc<LibraryBundle>) {
    let memory = Arc::new(Memory::default());
    memory.add(project(&shipped.files));
    let options = Options::new(STACK);
    let parts = Arc::new(LibraryBundle::from_index(&shipped.whole.index()).unwrap());
    let joined: Vec<u8> = (first.iter())
        .flat_map(|path| shipped.records[path].clone())
        .collect();
    assert_eq!(parts.add_records(&joined), Some(first.len()));
    options.library.set(parts.clone()).ok().unwrap();
    (options.library_lists.lock().unwrap()).insert(ROOT.into(), list.to_vec());
    let mut handed = RestoredEntries::new();
    handed.insert(ROOT.into(), shipped.entries.clone());
    *options.restored.lock().unwrap() = handed;
    let mut server = Inline::new(options, memory).unwrap();
    server.receive(
        &json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "capabilities": {}, "initializationOptions": {"openScope": true}}})
        .to_string(),
    );
    server.receive(&json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}).to_string());
    (server, parts)
}

/// Ticks until the server has nothing more to do; what it sent, parsed.
fn settle(server: &mut Inline, sent: Vec<String>) -> Vec<Value> {
    let mut all = sent;
    loop {
        let (more, going) = server.tick();
        all.extend(more);
        if !going {
            break;
        }
    }
    (all.iter())
        .map(|m| serde_json::from_str(m).unwrap())
        .collect()
}

fn uri(n: u8) -> String {
    format!("file://{ROOT}/{}", day(n))
}

/// The diagnostics published for day `n`'s file at `version`, if any were.
fn published(sent: &[Value], n: u8, version: i64) -> Option<Vec<Value>> {
    (sent.iter())
        .rfind(|m| {
            m["method"] == "textDocument/publishDiagnostics"
                && m["params"]["uri"] == uri(n)
                && m["params"]["version"] == version
        })
        .map(|m| m["params"]["diagnostics"].as_array().unwrap().clone())
}

fn errors(diagnostics: &[Value]) -> Vec<&Value> {
    (diagnostics.iter())
        .filter(|d| d["severity"] == 1)
        .collect()
}

fn open(server: &mut Inline, shipped: &Shipped, n: u8) -> Vec<Value> {
    let sent = server.receive(
        &json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri(n), "languageId": "stitchwort", "version": 1,
            "text": shipped.files[&day(n)],
        }}})
        .to_string(),
    );
    settle(server, sent)
}

fn stats(server: &Inline) -> (Stats, bool) {
    server
        .project_cache_stats(Path::new(ROOT))
        .expect("the project is loaded")
}

/// Adds every record the bundle lacks, as the page does once the day is
/// live, and ticks until the server settles.
fn add_the_rest(server: &mut Inline, shipped: &Shipped, parts: &LibraryBundle) -> Vec<Value> {
    let lacking = parts.lacking();
    let rest: Vec<u8> = (lacking.iter())
        .flat_map(|path| shipped.records[path].clone())
        .collect();
    assert_eq!(parts.add_records(&rest), Some(lacking.len()));
    assert!(parts.is_whole());
    settle(server, Vec::new())
}

fn on_big_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_server_starts_2026_day_3_with_its_library_list_and_holds_an_edit_for_the_rest() {
    on_big_stack(|| {
        let shipped = shipped(3);
        let (mut server, parts) = server(&shipped, &shipped.list, &shipped.list);

        // The day is checked from its entries and the listed library
        // files, and published, before the rest arrives.
        let sent = open(&mut server, &shipped, 3);
        let first = published(&sent, 3, 1).expect("day 3 published before the rest");
        assert_eq!(errors(&first), Vec::<&Value>::new());
        let (live, partial) = stats(&server);
        assert!(partial);
        assert_eq!(
            (live.hits, live.misses, live.namespace_misses, live.held),
            (shipped.list.len(), 0, 0, 0),
            "{live:?}"
        );
        assert!(live.namespace_hits >= own_namespaces(&shipped.entries, 3).len());

        // An edit before the rest arrives is held: nothing is elaborated
        // and nothing published for it.
        let broken = format!(
            "{}\ndef heldEdit: Nat := \"not a number\"\n",
            shipped.files[&day(3)]
        );
        let sent = server.receive(
            &json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri(3), "version": 2},
                "contentChanges": [{"text": broken}]}})
            .to_string(),
        );
        let sent = settle(&mut server, sent);
        assert_eq!(published(&sent, 3, 2), None, "the edit was checked");
        let (held, partial) = stats(&server);
        assert!(partial);
        assert!(held.held > 0, "{held:?}");
        assert_eq!((held.misses, held.namespace_misses), (0, 0), "{held:?}");

        // The rest: every library entry replays, on top of what was
        // checked, and the edit is checked then.
        let sent = add_the_rest(&mut server, &shipped, &parts);
        let after = published(&sent, 3, 2).expect("the edit checked after the rest");
        let found = errors(&after);
        assert_eq!(found.len(), 1, "{after:?}");
        let line = broken.lines().count() as i64 - 1;
        assert_eq!(found[0]["range"]["start"]["line"], line, "{after:?}");
        let (whole, partial) = stats(&server);
        assert!(!partial);
        assert_eq!(
            (whole.hits, whole.misses, whole.refused),
            (shipped.whole.len(), 0, 0),
            "every library entry a hit, loaded once: {whole:?}"
        );

        // An edit below where the rest was loaded goes back to the base
        // and loads the rest there, from the bundle again.
        let grid = "src/Aoc/Common/Grid.sw";
        let grid_uri = format!("file://{ROOT}/{grid}");
        let text = &shipped.files[grid];
        server.receive(
            &json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": grid_uri, "languageId": "stitchwort", "version": 1, "text": text}}})
            .to_string(),
        );
        let sent = server.receive(
            &json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": grid_uri, "version": 2},
                "contentChanges": [{"text": format!("{text}\n-- edited\n")}]}})
            .to_string(),
        );
        let sent = settle(&mut server, sent);
        // Day 3's diagnostics are as they were, so not published again.
        if let Some(again) = published(&sent, 3, 2) {
            assert_eq!(errors(&again).len(), 1, "{again:?}");
        }
        let (rebased, _) = stats(&server);
        assert!(
            rebased.namespace_hits > whole.namespace_hits,
            "day 3 not checked again: {rebased:?}"
        );
        assert_eq!(
            (rebased.hits, rebased.misses, rebased.refused),
            (2 * shipped.whole.len() - shipped.list.len(), 0, 0),
            "the rest loaded again under the base: {rebased:?}"
        );
    });
}

#[test]
fn a_day_whose_list_lacks_a_file_waits_for_the_rest_without_checking_it() {
    on_big_stack(|| {
        let shipped = shipped(3);
        // The last file the day loads is one its namespaces use themselves.
        let (missing, list) = shipped.list.split_last().unwrap();
        let (mut server, parts) = server(&shipped, list, list);
        assert_eq!(parts.lacking().iter().filter(|p| *p == missing).count(), 1);

        // What needs the file waits; what doesn't (the day's main
        // namespace, say) is checked and published.
        let sent = open(&mut server, &shipped, 3);
        let (live, partial) = stats(&server);
        assert!(partial);
        assert!(live.held > 0, "nothing waited for std/{missing}: {live:?}");
        assert_eq!((live.misses, live.namespace_misses), (0, 0), "{live:?}");

        let sent = [sent, add_the_rest(&mut server, &shipped, &parts)].concat();
        let after = published(&sent, 3, 1).expect("day 3 published");
        assert_eq!(errors(&after), Vec::<&Value>::new());
        let (whole, partial) = stats(&server);
        assert!(!partial);
        assert!(
            whole.namespace_hits > live.namespace_hits,
            "nothing checked after the rest: {whole:?}"
        );
        assert_eq!(
            (whole.misses, whole.namespace_misses, whole.refused),
            (0, 0, 0),
            "{whole:?}"
        );
    });
}
