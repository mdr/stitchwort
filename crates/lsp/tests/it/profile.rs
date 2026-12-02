use crate::common;
use serde_json::{Value, json};
use std::sync::Arc;
use std::time::Instant;
use stitchwort_lsp::{Inline, MemoryProject, Options};
fn stack() -> usize {
    std::env::var("SW3113_STACK")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(STACK)
}
const STACK: usize = 256 * 1024 * 1024;

fn walk(
    dir: &std::path::Path,
    root: &std::path::Path,
    out: &mut std::collections::BTreeMap<String, String>,
) {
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

#[test]
#[ignore]
fn sw3113_profile() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

fn body() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let mut files = Default::default();
    for d in ["src", "inputs", "examples"] {
        walk(&root.join(d), &root, &mut files);
    }
    // SW5568_FILE: another file of `aoc/` to edit (the playground's measurement, SW-5568).
    let day =
        std::env::var("SW5568_FILE").unwrap_or_else(|_| "src/Aoc/Year2025/Day02/Day02.sw".into());
    let day = day.as_str();
    let own = files[day].clone();
    let memory = Arc::new(stitchwort_lsp::Memory::default());
    memory.add(MemoryProject {
        root: "/memory/aoc".into(),
        sources: vec!["src".into()],
        files: Arc::new(files),
    });
    let mut options = Options::new(stack());
    let log: stitchwort_driver::check_cache::StoreLog = Default::default();
    options.namespace_log = Some(log.clone());
    let bundle = common::cached_bundle(&options, stack());
    let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(&bundle).unwrap();
    options.library.set(Arc::new(bundle)).ok().unwrap();
    let mut server = Inline::new(options, memory).unwrap();
    let uri = format!("file:///memory/aoc/{day}");
    let send = |s: &mut Inline, m: Value| {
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
    let t = Instant::now();
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1, "text": own}}}),
    );
    let settle = |s: &mut Inline, what: &str| {
        let t = Instant::now();
        let mut ticks = 0;
        let mut first_pub = None;
        let mut tt: Vec<f64> = vec![];
        loop {
            let t1 = Instant::now();
            let (out, more) = s.tick();
            ticks += 1;
            tt.push(t1.elapsed().as_secs_f64());
            if first_pub.is_none()
                && out.iter().any(|m| {
                    m.contains("publishDiagnostics") && m.contains(day.rsplit('/').next().unwrap())
                })
            {
                first_pub = Some(t.elapsed());
            }
            if !more {
                break;
            }
        }
        tt.sort_by(|a, b| b.partial_cmp(a).unwrap());
        eprintln!(
            "  slowest ticks {:?}; median tick {:.1} ms",
            &tt[..5.min(tt.len())],
            tt[tt.len() / 2] * 1000.0
        );
        eprintln!("PHASES {}", stitchwort_driver::live::phases::take());
        eprintln!(
            "PHASE {what}: {:?} ({ticks} ticks, edit's diagnostics at {first_pub:?})",
            t.elapsed()
        );
    };
    eprintln!("open: {:?}", t.elapsed());
    settle(&mut server, "first check");
    let first = std::mem::take(&mut *log.lock().unwrap());
    eprintln!("first: {} events", first.len());
    for round in 0..3 {
        let text = if round % 2 == 0 {
            format!("{own}\ndef broken: Nat := byComputing\n")
        } else {
            format!("{own}\n-- edit\n")
        };
        let tr = Instant::now();
        send(
            &mut server,
            json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 2 + round}, "contentChanges": [{"text": text}]}}),
        );
        eprintln!("  didChange receive: {:?}", tr.elapsed());
        settle(&mut server, &format!("re-check {round}"));
        let ev = std::mem::take(&mut *log.lock().unwrap());
        use stitchwort_driver::check_cache::StoreEvent::*;
        let c = |e| ev.iter().filter(|(_, x)| *x == e).count();
        eprintln!(
            "re-check {round} events: found {} missing {} wrote {}",
            c(Found),
            c(Missing),
            c(Wrote)
        );
    }
}

/// SW-4928: the worker's loop under typing in a day of a project, a key
/// every 400 ms, ticking between keys as the page's worker does.
#[test]
#[ignore]
fn sw4928_typing() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(typing)
        .unwrap()
        .join()
        .unwrap();
}

fn typing() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    let mut files = Default::default();
    for d in ["src", "inputs", "examples"] {
        walk(&root.join(d), &root, &mut files);
    }
    let day = "src/Aoc/Year2021/Day18/Day18.sw";
    let own = files[day].clone();
    let memory = Arc::new(stitchwort_lsp::Memory::default());
    memory.add(MemoryProject {
        root: "/memory/aoc".into(),
        sources: vec!["src".into()],
        files: Arc::new(files),
    });
    let mut options = Options::new(STACK);
    options.sweep_quiet = std::time::Duration::from_millis(
        std::env::var("SW4928_QUIET")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(300),
    );
    let bundle = common::cached_bundle(&options, STACK);
    let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(&bundle).unwrap();
    options.library.set(Arc::new(bundle)).ok().unwrap();
    let checks = options.checks.clone();
    let mut server = Inline::new(options, memory).unwrap();
    let uri = format!("file:///memory/aoc/{day}");
    let send = |s: &mut Inline, m: Value| {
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
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1, "text": own}}}),
    );
    while server.tick().1 {}
    stitchwort_driver::live::phases::take();
    let before = checks.load(std::sync::atomic::Ordering::SeqCst);
    let keys: usize = std::env::var("SW4928_KEYS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20);
    let began = Instant::now();
    let mut busy = std::time::Duration::ZERO;
    let mut published = 0;
    for k in 0..keys {
        let text = format!("{own}\n-- {}\n", "x".repeat(k + 1));
        send(
            &mut server,
            json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 2 + k}, "contentChanges": [{"text": text}]}}),
        );
        let key_at = Instant::now();
        while key_at.elapsed() < std::time::Duration::from_millis(400) {
            let t = Instant::now();
            let (out, more) = server.tick();
            busy += t.elapsed();
            if t.elapsed().as_millis() > 3 {
                eprintln!("SW4928 key {k} tick {:?}", t.elapsed());
            }
            published += out
                .iter()
                .filter(|m| m.contains("publishDiagnostics"))
                .count();
            if !more || server.wait().is_some() {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        }
    }
    eprintln!("SW4928 PHASES {}", stitchwort_driver::live::phases::take());
    eprintln!(
        "SW4928 {keys} keys: {} checks, {published} publishes, busy {busy:?} of {:?}",
        checks.load(std::sync::atomic::Ordering::SeqCst) - before,
        began.elapsed()
    );
    // What the editor would be told, hashed: a change that is only about
    // speed must leave it as it was (SW-4975).
    let mut answered = std::collections::hash_map::DefaultHasher::new();
    let mut id = 100;
    let lines = own.lines().count();
    let mut ask = |server: &mut Inline, method: &str, params: Value| {
        id += 1;
        let m = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params});
        let mut out = server.receive(&m.to_string());
        loop {
            let (more_out, more) = server.tick();
            out.extend(more_out);
            if !more {
                break;
            }
        }
        for m in out {
            if m.contains(&format!("\"id\":{id}")) || m.contains("publishDiagnostics") {
                std::hash::Hash::hash(&m, &mut answered);
            }
        }
    };
    ask(
        &mut server,
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    );
    for line in (0..lines + 1).step_by(7) {
        for character in [4, 12] {
            ask(
                &mut server,
                "textDocument/hover",
                json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": character}}),
            );
        }
    }
    eprintln!(
        "SW4975 ANSWERS {:016x}",
        std::hash::Hasher::finish(&answered)
    );
}
