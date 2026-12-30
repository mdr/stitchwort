//! The language server (`stitchwort lsp`, docs/proposals/language-server.md
//! stage 1), driven in process over its message interface: diagnostics as
//! you type, cancellation, and navigation compared with `check --index`.

use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

use lsp_server::{Connection, Message, Notification, Request, RequestId};
use serde_json::{Value, json};
use stitchwort_cli::lsp::{Disk, Options, serve_from};
use stitchwort_driver::driver::{FINGERPRINT, LibraryReader, fill_library_cache};

const STACK: usize = 64 * 1024 * 1024;

/// The server's options with the start-up fill off: it is on by default
/// (SW-4783), and a test that opens a project from disk would otherwise
/// start a pool of workers writing to the project's cache beside the
/// editor's own checks. The fill tests switch it on themselves.
fn options() -> Options {
    let options = Options::new(STACK);
    options.settings.apply(&json!({ "startupWorkers": "off" }));
    options
}

/// The longest a test waits for the server's reply or diagnostics. It returns
/// the moment the event arrives, so the ceiling only matters when the
/// machine is so loaded that a check takes many times as long (7 to 37 times
/// in the all tier, SW-2584); a hung server still fails, after this.
const WAIT: Duration = Duration::from_secs(30 * 60);

/// How long a wait lasts before it says on standard error what the tests'
/// library cache is doing, and how often it says so again: a runner that
/// stops the test at its limit (600 s, `.config/nextest.toml`) shows it.
const SAY_AFTER: Duration = Duration::from_secs(120);

/// The library's check cache that the tests share: `dev/warm-server-tests`
/// fills it before nextest runs a test that needs it, else [`full_cache`].
fn shared_cache() -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join("lsp-check-cache")
}

/// Whether a wait of `waited` may be for the library, checked into `cache`
/// (its entries are in `check/`), or is a hang: an entry is written as each
/// library file is done.
fn cache_progress(cache: &Path, waited: Duration) -> String {
    let written: Vec<Duration> = std::fs::read_dir(cache.join("check"))
        .into_iter()
        .flatten()
        .filter_map(|entry| entry.ok()?.metadata().ok()?.modified().ok()?.elapsed().ok())
        .collect();
    let recent = written.iter().filter(|age| **age <= waited).count();
    let place = cache.display();
    let waited = waited.as_secs();
    match written.iter().min() {
        Some(last) if recent > 0 => format!(
            "after {waited} s, still waiting for the server: the library cache {place} is being \
             filled ({recent} entries written since, the last {} s ago). That is slow on a busy \
             machine, not a hang: run the test again once it is full (docs/testing.md)",
            last.as_secs()
        ),
        _ => format!(
            "after {waited} s, still waiting for the server: nothing was written to the library \
             cache {place} meanwhile, so the wait is hardly for that"
        ),
    }
}

struct Client {
    conn: Connection,
    server: Option<std::thread::JoinHandle<Result<(), String>>>,
    next: i32,
    /// Notifications received while waiting for something else.
    queue: VecDeque<Notification>,
    /// Responses received while waiting for another (`response`).
    responses: Vec<lsp_server::Response>,
}

impl Client {
    fn start() -> Client {
        Client::start_with(options())
    }

    fn start_with(options: Options) -> Client {
        Client::start_with_capabilities(options, json!({}))
    }

    fn start_with_capabilities(options: Options, capabilities: Value) -> Client {
        // Not the user's cache for files on their own, which is outside the
        // build's folder and may be cold.
        Client::start_on(options, capabilities, Disk::with_lone_cache(shared_cache()))
    }

    /// A server reading the disk as `disk` says.
    fn start_on(options: Options, capabilities: Value, disk: Disk) -> Client {
        let (server, conn) = Connection::memory();
        let handle = std::thread::Builder::new()
            .stack_size(8 * 1024 * 1024)
            .spawn(move || serve_from(server, options, Arc::new(disk)))
            .unwrap();
        let mut client = Client {
            conn,
            server: Some(handle),
            next: 1,
            queue: VecDeque::new(),
            responses: Vec::new(),
        };
        let reply = client.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": null,
                "capabilities": capabilities,
                "initializationOptions": { "debounceMs": 0 }
            }),
        );
        let caps = &reply["capabilities"];
        assert_eq!(caps["textDocumentSync"]["change"], 1, "{reply}");
        for p in [
            "definitionProvider",
            "documentLinkProvider",
            "hoverProvider",
            "referencesProvider",
            "documentSymbolProvider",
            "workspaceSymbolProvider",
            "documentFormattingProvider",
            "documentRangeFormattingProvider",
        ] {
            assert_eq!(caps[p], true, "{p}");
        }
        client.notify("initialized", json!({}));
        client
    }

    /// The server's next message, waiting at most `wait` for it.
    fn receive(&self, wait: Duration) -> Result<Message, String> {
        let started = Instant::now();
        loop {
            let left = wait.saturating_sub(started.elapsed());
            match self.conn.receiver.recv_timeout(left.min(SAY_AFTER)) {
                Ok(message) => return Ok(message),
                Err(e) if e.is_disconnected() || started.elapsed() >= wait => {
                    return Err(e.to_string());
                }
                Err(_) => eprintln!("{}", cache_progress(&shared_cache(), started.elapsed())),
            }
        }
    }

    /// Sends a request without waiting for its response.
    fn send(&mut self, method: &str, params: Value) -> RequestId {
        let id = RequestId::from(self.next);
        self.next += 1;
        let r = Request::new(id.clone(), method.to_string(), params);
        self.conn.sender.send(r.into()).unwrap();
        id
    }

    /// Waits for the response to `id`: its result, or its error code.
    fn response(&mut self, id: &RequestId) -> Result<Value, i32> {
        loop {
            if let Some(at) = self.responses.iter().position(|r| &r.id == id) {
                let resp = self.responses.remove(at);
                return match resp.error {
                    Some(e) => Err(e.code),
                    None => Ok(resp.result.unwrap_or(Value::Null)),
                };
            }
            match self.receive(WAIT) {
                Ok(Message::Response(resp)) => self.responses.push(resp),
                Ok(Message::Notification(n)) => self.queue.push_back(n),
                Ok(other) => panic!("unexpected {other:?}"),
                Err(e) => panic!("no response to {id:?}: {e}"),
            }
        }
    }

    fn notify(&self, method: &str, params: Value) {
        let n = Notification::new(method.to_string(), params);
        self.conn.sender.send(n.into()).unwrap();
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = RequestId::from(self.next);
        self.next += 1;
        let r = Request::new(id.clone(), method.to_string(), params);
        self.conn.sender.send(r.into()).unwrap();
        loop {
            match self.receive(WAIT) {
                Ok(Message::Response(resp)) if resp.id == id => {
                    assert!(resp.error.is_none(), "{method}: {:?}", resp.error);
                    return resp.result.unwrap_or(Value::Null);
                }
                Ok(Message::Notification(n)) => self.queue.push_back(n),
                Ok(other) => panic!("unexpected {other:?}"),
                Err(e) => panic!("no reply to {method}: {e}"),
            }
        }
    }

    /// [`Client::request`] that may fail: the result, or the error's message.
    fn request_or_error(&mut self, method: &str, params: Value) -> Result<Value, String> {
        let id = self.send(method, params);
        loop {
            if let Some(at) = self.responses.iter().position(|r| r.id == id) {
                let resp = self.responses.remove(at);
                return match resp.error {
                    Some(e) => Err(e.message),
                    None => Ok(resp.result.unwrap_or(Value::Null)),
                };
            }
            match self.receive(WAIT) {
                Ok(Message::Response(resp)) => self.responses.push(resp),
                Ok(Message::Notification(n)) => self.queue.push_back(n),
                Ok(other) => panic!("unexpected {other:?}"),
                Err(e) => panic!("no response to {id:?}: {e}"),
            }
        }
    }

    /// Waits for the diagnostics of `uri` at `version` (0: the next, for a
    /// file that isn't open).
    fn diagnostics(&mut self, uri: &str, version: i32) -> Vec<Value> {
        self.diagnostics_checking(uri, version, None)
    }

    fn diagnostics_checking(&mut self, uri: &str, version: i32, never: Option<i32>) -> Vec<Value> {
        self.diagnostics_within(uri, version, never, WAIT)
    }

    fn diagnostics_within(
        &mut self,
        uri: &str,
        version: i32,
        never: Option<i32>,
        wait: Duration,
    ) -> Vec<Value> {
        let deadline = Instant::now() + wait;
        loop {
            let n = match self.queue.pop_front() {
                Some(n) => n,
                None => match self.receive(deadline.saturating_duration_since(Instant::now())) {
                    Ok(Message::Notification(n)) => n,
                    Ok(other) => panic!("unexpected {other:?}"),
                    Err(_) => panic!("no diagnostics for {uri} at version {version}"),
                },
            };
            if n.method != "textDocument/publishDiagnostics" || n.params["uri"] != uri {
                continue;
            }
            let v = n.params["version"].as_i64().map(|v| v as i32);
            if let (Some(never), Some(v)) = (never, v) {
                assert_ne!(v, never, "diagnostics published for a cancelled version");
            }
            if version == 0 || v == Some(version) {
                return n.params["diagnostics"].as_array().unwrap().clone();
            }
        }
    }

    fn open(&self, uri: &str, text: &str) {
        self.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1, "text": text}}),
        );
    }

    fn change(&self, uri: &str, version: i32, text: &str) {
        self.notify(
            "textDocument/didChange",
            json!({"textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": text}]}),
        );
    }

    fn at(&mut self, method: &str, uri: &str, line: u32, character: u32) -> Value {
        self.request(
            method,
            json!({
                "textDocument": {"uri": uri},
                "position": {"line": line, "character": character},
                "context": {"includeDeclaration": true}
            }),
        )
    }

    fn shutdown(mut self) {
        self.request("shutdown", Value::Null);
        self.notify("exit", Value::Null);
        self.server.take().unwrap().join().unwrap().unwrap();
    }
}

/// A new empty folder for a test.
fn temp_dir(name: &str) -> TempPath {
    let folder = TempFolder::new(&format!("stitchwort-lsp-{name}"));
    let dir = folder.canonicalize().unwrap();
    TempPath::new(folder, dir)
}

/// [`shared_cache`], full. A test that calls this, [`use_shared_cache`],
/// [`fill_project`] or [`part_of_aoc`] is named in `.config/nextest.toml`'s
/// setup step, so that it doesn't spend its own time filling the cache
/// ([`the_tests_that_need_the_library_are_in_the_setup_step`]).
fn full_cache() -> PathBuf {
    let cache = shared_cache();
    // Shown if the test is stopped at its time limit.
    eprintln!(
        "filling the library cache {} unless it is full, or waiting for the process that does: \
         minutes on a busy machine. Stopped before \"the library cache is full\", this is no \
         hang: run the test again, which goes on from there (docs/testing.md)",
        cache.display()
    );
    fill_library_cache(&cache, STACK, LibraryReader::Editor).unwrap();
    eprintln!("the library cache is full");
    cache
}

/// Gives `dir` a check cache (`.stitchwort/cache`, where the server looks)
/// with the library's entries and no other: a project there opens without
/// checking the whole library, and its own namespaces are checked, whatever
/// ran before.
fn use_shared_cache(dir: &Path) {
    let shared = full_cache().join("check");
    let check = dir.join(".stitchwort/cache/check");
    std::fs::create_dir_all(&check).unwrap();
    std::fs::write(dir.join(".stitchwort/.gitignore"), "*\n").unwrap();
    let ours = format!("{FINGERPRINT}-");
    for entry in std::fs::read_dir(&shared).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name().to_string_lossy().into_owned();
        // The header has the salt the entries are sealed with.
        if name == "header" || name.starts_with(&ours) {
            let to = check.join(&name);
            // A copy where the temporary folder is on another volume.
            if std::fs::hard_link(entry.path(), &to).is_err() {
                std::fs::copy(entry.path(), &to).unwrap();
            }
        }
    }
}

/// A test that needs the library and isn't in the setup step's filter still
/// passes, but may fill the cache on its own time, and be stopped for it.
#[test]
fn the_tests_that_need_the_library_are_in_the_setup_step() {
    let settings = std::fs::read_to_string(repo().join(".config/nextest.toml")).unwrap();
    let step = (settings.split("[[profile.default.scripts]]").nth(1)).expect("the setup step");
    let source = include_str!("lsp.rs");
    let mut missing = Vec::new();
    for test in source.split("\n#[test]\n").skip(1) {
        let test = test.split("\n}\n").next().unwrap();
        let name = test.split(['(', ' ']).nth(1).unwrap();
        let needs = [
            "use_shared_cache(&dir)",
            "full_cache()",
            " fill_project(",
            " part_of_aoc(",
        ]
        .iter()
        .any(|call| test.contains(call));
        if needs
            && !step.contains(name)
            && name != "the_tests_that_need_the_library_are_in_the_setup_step"
        {
            missing.push(name);
        }
    }
    assert!(
        missing.is_empty(),
        "not in .config/nextest.toml's setup step: {missing:?}"
    );
}

#[test]
fn a_long_wait_says_whether_the_library_cache_is_being_filled() {
    let cache = temp_dir("cache-progress");
    let waited = Duration::from_secs(120);
    assert!(cache_progress(&cache, waited).contains("nothing was written"));
    std::fs::create_dir_all(cache.join("check")).unwrap();
    std::fs::write(cache.join("check/std.List"), "").unwrap();
    let filling = cache_progress(&cache, waited);
    assert!(filling.contains("is being filled (1 entries"), "{filling}");
    let hour = std::time::SystemTime::now() - Duration::from_secs(3600);
    let entry = std::fs::File::options()
        .write(true)
        .open(cache.join("check/std.List"))
        .unwrap();
    entry.set_modified(hour).unwrap();
    assert!(cache_progress(&cache, waited).contains("nothing was written"));
}

fn uri(path: &Path) -> String {
    lsp_types::Url::from_file_path(path).unwrap().to_string()
}

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name.to_string_lossy().starts_with('.') {
            continue;
        }
        let path = entry.path();
        if path.is_dir() {
            copy_dir(&path, &to.join(&name));
        } else {
            std::fs::copy(&path, to.join(&name)).unwrap();
        }
    }
}

/// A project in a new folder with the library's entries in its check cache
/// and these files of the AoC project: those at `paths` in it, each a file or
/// a folder. For a test that wants a real program's files and not every day of
/// the project, which takes minutes to check.
fn part_of_aoc(name: &str, paths: &[&str]) -> TempPath {
    let dir = temp_dir(name);
    let from = repo().join("aoc");
    std::fs::copy(from.join("stitchwort.yaml"), dir.join("stitchwort.yaml")).unwrap();
    for path in paths {
        let (from, to) = (from.join(path), dir.join(path));
        if from.is_dir() {
            copy_dir(&from, &to);
        } else {
            std::fs::create_dir_all(to.parent().unwrap()).unwrap();
            std::fs::copy(&from, &to).unwrap();
        }
    }
    use_shared_cache(&dir);
    dir
}

/// A copy of the AoC project, with its check cache warm. The server never
/// writes the files (edits are unsaved), and the cache is kept between runs
/// (in Cargo's temporary folder for tests). Checking it takes minutes after a
/// change to the compiler, so it is only for the benchmark
/// ([`latency_on_aoc`]): a test takes [`part_of_aoc`].
fn aoc() -> PathBuf {
    static COPY: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    COPY.get_or_init(|| {
        let project = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lsp/aoc");
        if project.join("src").exists() {
            std::fs::remove_dir_all(project.join("src")).unwrap();
        }
        copy_dir(&repo().join("aoc"), &project);
        let warm = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", "--project"])
            .arg(&project)
            .output()
            .unwrap();
        assert!(warm.status.success(), "{warm:?}");
        project.canonicalize().unwrap()
    })
    .clone()
}

use crate::diagnostics::{error_codes_json as codes, errors_json};
use crate::library::{FRESH, Fresh as _};
use crate::temp_folder::TempFolder;
use crate::temp_path::TempPath;

/// The codes of the errors and open goals (severity 3), without lint hints.
fn codes_with_goals(diagnostics: &[Value]) -> Vec<String> {
    (diagnostics.iter())
        .filter(|d| matches!(d["severity"].as_i64(), Some(1 | 3)))
        .map(|d| d["code"].as_str().unwrap().to_string())
        .collect()
}

#[test]
fn a_file_on_its_own_as_you_type() {
    let dir = temp_dir("file");
    let file = dir.join("hello.sw");
    let broken =
        "def double (n: Nat): Nat := n + n\n\ndef g: Nat := \"a\"\n\ndef h: Nat := double 2\n";
    std::fs::write(&file, broken).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, broken);
    let found = client.diagnostics(&uri, 1);
    assert_eq!(codes(&found), ["E-TYPE-MISMATCH"], "{found:?}");
    assert_eq!(errors_json(&found)[0]["range"]["start"]["line"], 2);

    // Unsaved: the file on disk keeps its error.
    let fixed = broken.replace("\"a\"", "1");
    client.change(&uri, 2, &fixed);
    assert_eq!(client.diagnostics(&uri, 2), Vec::<Value>::new());

    // `double` in `h`: its definition, its type, its uses.
    let definition = client.at("textDocument/definition", &uri, 4, 15);
    assert_eq!(definition["uri"], uri.as_str());
    assert_eq!(
        definition["range"]["start"],
        json!({"line": 0, "character": 4})
    );
    let hover = client.at("textDocument/hover", &uri, 4, 15);
    let text = hover["contents"]["value"].as_str().unwrap();
    assert!(
        text.contains("```stitchwort\ndef double (n: Nat): Nat\n```"),
        "{text}"
    );
    let refs = client.at("textDocument/references", &uri, 0, 5);
    assert_eq!(refs.as_array().unwrap().len(), 2, "{refs}");
    // A local: `n`'s uses lead to its binder.
    let local = client.at("textDocument/definition", &uri, 0, 28);
    assert_eq!(local["range"]["start"], json!({"line": 0, "character": 12}));
    let outline = client.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    );
    let names: Vec<&str> = outline
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["double", "g", "h"]);

    // A library name: its definition is a `stitchwort-std:` document, and
    // that document answers too.
    let library = client.at("textDocument/definition", &uri, 0, 17);
    let std_uri = library["uri"].as_str().unwrap().to_string();
    assert!(std_rel(&std_uri).starts_with("core/"), "{library}");
    client.notify(
        "textDocument/didOpen",
        json!({"textDocument": {"uri": std_uri, "languageId": "stitchwort", "version": 1, "text": ""}}),
    );
    let start = &library["range"]["start"];
    let back = client.at(
        "textDocument/hover",
        &std_uri,
        start["line"].as_u64().unwrap() as u32,
        start["character"].as_u64().unwrap() as u32,
    );
    assert!(
        back["contents"]["value"].as_str().unwrap().contains("Nat"),
        "{back}"
    );
    client.shutdown();
}

/// `include "data/input.txt"` in a project's file: go to definition on the
/// string opens the included file, and the string is a document link there
/// (SW-1280).
#[test]
fn an_include_goes_to_its_file_and_is_a_link() {
    let dir = temp_dir("include");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the include test\n");
    let text = "namespace Data\n\ndef input: Text := include \"data/input.txt\"\n";
    write("src/Data/Data.sw", text);
    write("src/Data/data/input.txt", "1 2 3\n");
    let target = uri(&dir.join("src/Data/data/input.txt"));
    let uri = uri(&dir.join("src/Data/Data.sw"));
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());

    let line = 2;
    let quote = text.lines().nth(line).unwrap().find("\"data").unwrap() as u32;
    let definition = client.at("textDocument/definition", &uri, line as u32, quote + 1);
    assert_eq!(
        definition,
        json!({
            "uri": target,
            "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}}
        }),
        "{definition}"
    );

    let links = client.request(
        "textDocument/documentLink",
        json!({"textDocument": {"uri": uri}}),
    );
    let links = links.as_array().unwrap();
    assert_eq!(links.len(), 1, "{links:?}");
    let end = quote + "\"data/input.txt\"".len() as u32;
    assert_eq!(
        links[0]["range"],
        json!({"start": {"line": line, "character": quote}, "end": {"line": line, "character": end}}),
        "{links:?}"
    );
    assert_eq!(links[0]["target"], target, "{links:?}");
    client.shutdown();
}

/// An `include` whose file is missing has no link and no definition; the
/// diagnostic says why (SW-1280).
#[test]
fn a_missing_include_has_no_link_or_definition() {
    let dir = temp_dir("include-missing");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the missing include test\n");
    let text = "namespace Data\n\ndef input: Text := include \"data/missing.txt\"\n";
    write("src/Data/Data.sw", text);
    let uri = uri(&dir.join("src/Data/Data.sw"));
    let mut client = Client::start();
    client.open(&uri, text);
    let found = client.diagnostics(&uri, 1);
    assert_eq!(codes(&found), ["E-INCLUDE-MISSING"], "{found:?}");

    let line = 2;
    let quote = text.lines().nth(line).unwrap().find("\"data").unwrap() as u32;
    let definition = client.at("textDocument/definition", &uri, line as u32, quote + 1);
    assert!(definition.is_null(), "{definition}");
    let links = client.request(
        "textDocument/documentLink",
        json!({"textDocument": {"uri": uri}}),
    );
    assert_eq!(links, json!([]), "{links}");
    client.shutdown();
}

/// Inside a library document reached by navigation, the names it uses lead
/// to their definitions (SW-1110).
#[test]
fn navigation_works_inside_a_library_document() {
    let dir = temp_dir("inside_std");
    let file = dir.join("inside.sw");
    let text = "import Std (List)\n\ndef h: List Nat := List.filterMap [1] Some\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let library = client.at("textDocument/definition", &uri, 2, 22);
    let std_uri = library["uri"].as_str().unwrap().to_string();
    assert!(std_rel(&std_uri).starts_with("List/"), "{library}");
    let source = stitchwort_elab::std_source(&std_rel(&std_uri), 64 << 20).unwrap();
    client.open(&std_uri, &source);
    // The recursive case of `filterMap` calls `List.consSome`.
    let (line, text) = source
        .lines()
        .enumerate()
        .find(|(_, l)| l.contains("List.consSome (f x)"))
        .unwrap();
    let col = text.find("List.consSome").unwrap() as u32;
    let definition = client.at("textDocument/definition", &std_uri, line as u32, col + 6);
    assert!(definition["uri"].as_str().is_some(), "{definition}");
    let hover = client.at("textDocument/hover", &std_uri, line as u32, col + 6);
    assert!(
        hover["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("consSome"),
        "{hover}"
    );
    let refs = client.at("textDocument/references", &std_uri, line as u32, col + 6);
    assert!(refs.as_array().unwrap().len() >= 2, "{refs}");
    client.shutdown();
}

/// In a project, whose diagnostics are published before the library is
/// indexed (SW-5749): a request made as soon as they arrive that reads the
/// library files' answers waits for them. The references to a library
/// declaration include the library's own, and a library document answers.
#[test]
fn a_project_s_library_navigation_is_right_as_soon_as_it_is_checked() {
    let dir = temp_dir("late_library");
    use_shared_cache(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    let file = dir.join("src/Uses.sw");
    let text = "namespace Uses\nimport Std (List)\n\ndef h: List Nat := List.filterMap [1] Some\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let refs = client.at("textDocument/references", &uri, 3, 25);
    let refs = refs.as_array().unwrap();
    assert!(refs.iter().any(|r| r["uri"] == uri.as_str()), "{refs:?}");
    // The declaration, known from the project's own reference, and the
    // library's uses of it, which only the library's index has.
    let in_library = refs.iter().filter(|r| r["uri"] != uri.as_str()).count();
    assert!(in_library >= 2, "{refs:?}");
    let library = client.at("textDocument/definition", &uri, 3, 25);
    let std_uri = library["uri"].as_str().unwrap().to_string();
    let source = stitchwort_elab::std_source(&std_rel(&std_uri), 64 << 20).unwrap();
    client.open(&std_uri, &source);
    let (line, found) = (source.lines().enumerate())
        .find(|(_, l)| l.contains("List.consSome (f x)"))
        .unwrap();
    let col = found.find("List.consSome").unwrap() as u32 + 6;
    let hover = client.at("textDocument/hover", &std_uri, line as u32, col);
    assert!(hover.to_string().contains("consSome"), "{hover}");
    client.shutdown();
}

/// The built-in names have no declaration of their own, and lead to
/// `core/Builtins.sw`, which documents them (SW-1146).
#[test]
fn built_in_names_lead_to_the_file_that_documents_them() {
    let dir = temp_dir("builtins");
    let file = dir.join("builtins.sw");
    let text = "type Q = { raw: Quot Nat (a b => a = b) }

def mk (n: Nat): Quot Nat (a b => a = b) := Quot.mk n

def same (n: Nat): n = n := byComputing

theorem back (a b: Nat) (p: a = b): b = a := J (y q => y = a) byComputing p
";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let source = stitchwort_elab::std_source("core/Builtins.sw", 64 << 20).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    let mut missing: Vec<&str> = Vec::new();
    for (line, needle, name, doc) in [
        (0, "Quot", "Quot", "quotient of `a` by the relation"),
        (2, "Quot.mk", "Quot.mk", "element of the quotient"),
        (4, "byComputing", "byComputing", "value equals itself"),
        (6, "J (", "J", "Transport along an equality"),
    ] {
        let col = lines[line].find(needle).unwrap() as u32;
        let definition = client.at("textDocument/definition", &uri, line as u32, col);
        let std_uri = definition["uri"].as_str().unwrap_or_default().to_string();
        if std_uri.is_empty() {
            missing.push(name);
            continue;
        }
        assert_eq!(
            std_rel(&std_uri),
            "core/Builtins.sw",
            "{name}: {definition}"
        );
        // It lands on the declaration of that name.
        let at = definition["range"]["start"]["line"].as_u64().unwrap() as usize;
        let declared = source.lines().nth(at).unwrap();
        assert!(
            declared.starts_with(&format!("def {name}:")),
            "{name}: {declared}"
        );
        let hover = client.at("textDocument/hover", &uri, line as u32, col);
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(shown.contains(doc), "{name}: {hover}");
    }
    assert!(missing.is_empty(), "no definition for {missing:?}");
    client.shutdown();
}

/// A library document still answers inside itself after the namespaces
/// checked after the first one have been answered (SW-1110): the later
/// answers leave out the library's references and must not replace the
/// first answers' ones.
#[test]
fn library_navigation_survives_later_namespace_answers() {
    let dir = temp_dir("later_std");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    let first = "namespace First\n\ndef one: Nat := 1\n";
    write("src/First/First.sw", first);
    let second = "namespace Second\nimport Std (Set)\nimport First (one)\n\ndef h: Set Nat := Set.insert Set.empty one\n";
    write("src/Second/Second.sw", second);
    let first_uri = uri(&dir.join("src/First/First.sw"));
    let second_uri = uri(&dir.join("src/Second/Second.sw"));
    let mut client = Client::start();
    client.open(&first_uri, first);
    assert_eq!(client.diagnostics(&first_uri, 1), Vec::<Value>::new());
    // `Second` is checked in the background, after `First`.
    let got = client.diagnostics_within(&second_uri, 0, None, WAIT);
    assert_eq!(got, Vec::<Value>::new());
    let library = client.at("textDocument/definition", &second_uri, 4, 20);
    let std_uri = library["uri"].as_str().unwrap().to_string();
    assert_eq!(std_rel(&std_uri), "Set/Set.sw", "{library}");
    let source = stitchwort_elab::std_source("Set/Set.sw", 64 << 20).unwrap();
    client.open(&std_uri, &source);
    // `Set.insert`'s body uses other library names.
    let (line, text) = source
        .lines()
        .enumerate()
        .find(|(_, l)| l.starts_with("def Set.insert"))
        .unwrap();
    let body = source.lines().nth(line + 1).unwrap_or(text);
    let _ = body;
    let mut answered = 0;
    for (i, l) in source.lines().enumerate().skip(line).take(4) {
        for w in l.split(|c: char| !(c.is_alphanumeric() || c == '.')) {
            if w.starts_with("Map.") {
                let col = l.find(w).unwrap() as u32 + 1;
                let d = client.at("textDocument/definition", &std_uri, i as u32, col);
                if d["uri"].is_string() {
                    answered += 1;
                }
            }
        }
    }
    assert!(answered > 0, "no name in Set.insert navigates");
    client.shutdown();
}

/// Hover shows a declaration's doc after its type and kind: `--|` lines, or
/// a plain `--` run until the sorting pass; from the text the check used, so
/// an edit shows at once; and a library name's (docs/proposals/
/// documentation.md §5.7).
#[test]
fn hover_shows_the_doc() {
    let dir = temp_dir("doc");
    let file = dir.join("doc.sw");
    let text = "import Std (List)\n\n--| Twice `n`.\n--| More.\ndef double (n: Nat): Nat := n + n\n\n-- Plain note.\ndef g: Nat := double 2\n\ndef h: Nat := g + List.length (List.filterMap [1] Some)\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let lines: Vec<&str> = text.lines().collect();
    let col = |line: usize, needle: &str| lines[line].find(needle).unwrap() as u32;
    let hover_text = |client: &mut Client, line: usize, needle: &str| {
        let hover = client.at("textDocument/hover", &uri, line as u32, col(line, needle));
        hover["contents"]["value"].as_str().unwrap().to_string()
    };

    let double = hover_text(&mut client, 7, "double");
    assert!(
        double.ends_with("def double (n: Nat): Nat\n```\n\nTwice `n`.\nMore."),
        "{double}"
    );
    let g = hover_text(&mut client, 9, "g +");
    // A plain `--` note above it is no doc (SW-1044).
    assert!(g.ends_with("def `g`"), "{g}");
    assert!(!g.contains("Plain note"), "{g}");
    // A library name outside the core: the doc above `List.filterMap`.
    let filter_map = hover_text(&mut client, 9, "List.filterMap");
    assert!(
        filter_map.contains("Keeps the `Some` results, in order."),
        "{filter_map}"
    );

    // The doc is read from the text as edited.
    let edited = text.replace("Twice `n`.", "Doubles `n`.");
    client.change(&uri, 2, &edited);
    assert_eq!(client.diagnostics(&uri, 2), Vec::<Value>::new());
    let double = hover_text(&mut client, 7, "double");
    assert!(double.contains("Doubles `n`.\nMore."), "{double}");
    client.shutdown();
}

/// Hover on a function shows its declaration's header with the parameters
/// named, as it is written (SW-1334), so that a named argument can be
/// written from it; a parameter the declaration left unnamed stays in the
/// type.
#[test]
fn hover_shows_the_parameters_by_name() {
    let dir = temp_dir("header");
    let file = dir.join("header.sw");
    let text = "import Std (List, Parse)\n\n--| Clamps.\ndef clampTo (low: Nat) (high: Nat := 10) (x: Nat): Nat := x\n\ndef plain: Nat → Nat\n  | n => n\n\ndef mixed (a: Nat): Nat → Nat\n  | n => n + a\n\ndef pick [a: Type] (xs: List a): Nat := List.length xs\n\ntheorem keep (n: Nat) (h: n = n): n = n := h\n\ndef a1: Nat := clampTo (low := 1) (x := 3)\ndef a2: Nat := plain 1\ndef a3: Nat := mixed 1 2\ndef a4: {Parse Char} Char := Parse.satisfy \"x\" (c => True)\ndef a5: Nat := List.length [1]\ndef a6: Nat := pick [1]\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let lines: Vec<&str> = text.lines().collect();
    let hover_text = |client: &mut Client, line: usize, needle: &str| {
        let col = lines[line].find(needle).unwrap() as u32;
        let hover = client.at("textDocument/hover", &uri, line as u32, col);
        hover["contents"]["value"].as_str().unwrap().to_string()
    };
    let shown = |client: &mut Client, line: usize, needle: &str| {
        let text = hover_text(client, line, needle);
        eprintln!("HOVER {needle}: {text}");
        text
    };

    let clamp = shown(&mut client, 15, "clampTo");
    assert!(
        clamp.starts_with(
            "```stitchwort\ndef clampTo (low: Nat) (high: Nat := 10) (x: Nat): Nat\n```"
        ),
        "{clamp}"
    );
    assert!(clamp.contains("\n\nClamps.\n\n`high` left out"), "{clamp}");
    // No parameter named: the type alone, with what it is.
    let plain = shown(&mut client, 16, "plain");
    assert!(
        plain.starts_with("```stitchwort\nNat → Nat\n```\ndef `plain`"),
        "{plain}"
    );
    let mixed = shown(&mut client, 17, "mixed");
    assert!(
        mixed.starts_with("```stitchwort\ndef mixed (a: Nat): Nat → Nat\n```"),
        "{mixed}"
    );
    let keep = shown(&mut client, 13, "keep");
    assert!(
        keep.starts_with("```stitchwort\ntheorem keep (n: Nat) (h: n = n): n = n\n```"),
        "{keep}"
    );
    // A library function.
    let satisfy = shown(&mut client, 18, "Parse.satisfy");
    assert!(
        satisfy.starts_with("```stitchwort\ndef Parse.satisfy [t: Type] (what: Text) (passes: t → Bool): {Parse t} t\n```"),
        "{satisfy}"
    );
    let length = shown(&mut client, 19, "List.length");
    assert!(length.starts_with("```stitchwort\ndef "), "{length}");
    let pick = shown(&mut client, 20, "pick");
    assert!(
        pick.starts_with("```stitchwort\ndef pick [a: Type] (xs: List a): Nat\n```"),
        "{pick}"
    );
    client.shutdown();
}

/// A name bound by the pattern of a handler clause's argument
/// (docs/proposals/handler-clause-patterns.md): hover gives its type, and go
/// to definition on a use leads to the pattern.
#[test]
fn a_name_in_a_handler_clause_s_pattern_has_a_type_and_a_definition() {
    let dir = temp_dir("clause-pattern");
    let file = dir.join("one.sw");
    let text = "ability Ask where\n  ask: (Text, Nat) → {Ask} Nat\n\ndef run (prog: () → {Ask} Nat): Nat := handle prog() with\n  | return x => x\n  | ask (_, count), k => k count\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    for column in [12, 27] {
        let hover = client.at("textDocument/hover", &uri, 5, column);
        let shown = hover["contents"]["value"].as_str().unwrap();
        assert_eq!(shown, "```stitchwort\nNat\n```\nlocal `count`");
    }
    let definition = client.at("textDocument/definition", &uri, 5, 27);
    assert_eq!(
        definition["range"]["start"],
        serde_json::json!({ "line": 5, "character": 12 }),
        "{definition}"
    );
    client.shutdown();
}

/// Hover on a library theorem prints its statement as the check index does:
/// the `==` inside `Bool.toNat` is the decision applied to its sides, not
/// an unreduced lambda applied to them (SW-7054).
#[test]
fn hover_on_a_library_statement_applies_the_decision() {
    let dir = temp_dir("statement");
    let file = dir.join("statement.sw");
    let text = "import Std (Nat, Bool)\n\ntheorem use (d a n: Nat) (h: a < d): Bool.toNat ((a + 1) % d == 0) + ((a + 1) % d + n) / d = (a + Succ n) / d :=\n  Nat.divSuccStep d a h n\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let hover = client.at("textDocument/hover", &uri, 3, 6);
    let shown = hover["contents"]["value"].as_str().unwrap();
    assert!(
        shown.contains("((a + 1) % d).decEq 0).holds.toNat"),
        "{shown}"
    );
    client.shutdown();
}

/// Hover on a definition with arms shows its generated equations: the count
/// and the first few (function-equations §3.4); one without arms shows none.
#[test]
fn hover_shows_the_generated_equations() {
    let dir = temp_dir("equations");
    let file = dir.join("eq.sw");
    let text =
        "def kind: Nat → Nat\n  | 3 => 1\n  | 7 => 2\n  | _n => 0\n\ndef plain: Nat := kind 3\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let hover = client.at("textDocument/hover", &uri, 0, 5);
    let kind = hover["contents"]["value"].as_str().unwrap();
    assert!(
        kind.contains("Equations (3), listed by `stitchwort doc`:\n- `kind.eq1`: `kind 3 = 1`\n"),
        "{kind}"
    );
    assert!(
        kind.contains("- `kind.eq3`: `_n ≠ 3 → _n ≠ 7 → kind _n = 0`"),
        "{kind}"
    );
    let hover = client.at("textDocument/hover", &uri, 5, 5);
    let plain = hover["contents"]["value"].as_str().unwrap();
    assert!(!plain.contains("Equations"), "{plain}");
    client.shutdown();
}

/// The server never runs a test, so a test that loops forever (a bug,
/// D1183) can't hang it: the file checks, and the server still answers.
#[test]
fn a_looping_test_never_runs() {
    let dir = temp_dir("looping");
    let file = dir.join("loop.sw");
    let text =
        "def spin (n: Nat): {Partial} Nat := spin (n + 1)\n\ntest \"loops\" := spin 0 == 0\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let hover = client.at("textDocument/hover", &uri, 2, 17);
    assert!(
        hover["contents"]["value"].as_str().unwrap().contains("Nat"),
        "{hover}"
    );
    client.shutdown();
}

/// The server never performs a program's file operations
/// (docs/proposals/file-io-and-text.md §2.4): a file whose `main`
/// overwrites itself and writes a marker is opened and checked, with its
/// test, and the folder is as it was.
#[test]
fn a_program_that_writes_files_never_touches_them_in_the_editor() {
    let dir = temp_dir("vandal");
    let file = dir.join("vandal.sw");
    let text = r#"import Std (Disk, Files, IO, Result)

def vandalise(): {Files} () :=
  Files.write ("vandal.sw".toPath, "gone")
  Files.write ("marker.txt".toPath, "here")
  ()

def main(): {IO} () := Files.onDisk vandalise

test "vandalise writes the marker on a pretend disk" :=
  (Files.simulate Disk.empty vandalise).fst.read "marker.txt".toPath == Ok "here"
"#;
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    client.shutdown();
    assert_eq!(std::fs::read_to_string(&file).unwrap(), text);
    assert!(!dir.join("marker.txt").exists());
}

/// A false theorem's error carries the counterexample the search found, as
/// numbered `Note N:` lines of the diagnostic's message (D1158).
#[test]
fn a_false_theorem_gets_a_counterexample_note() {
    let dir = temp_dir("counterexample");
    let file = dir.join("false.sw");
    let text = "theorem subAdd (a: Nat) (b: Nat): (a - b) + b = a := byComputing\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    let found = client.diagnostics(&uri, 1);
    assert_eq!(codes(&found), ["E-REFL"], "{found:?}");
    let message = errors_json(&found)[0]["message"].as_str().unwrap();
    assert!(
        message.contains("Note 1: this statement is false; a counterexample:\n  a = 0\n  b = 1"),
        "{message}"
    );
    client.shutdown();
}

/// Several notes are numbered as on the command line (`Note 1:`, `Note 2:`),
/// so "see note 3" in a message matches what the editor shows (SW-1676).
#[test]
fn several_notes_are_numbered_like_the_command_line() {
    let dir = temp_dir("numbered-notes");
    let file = dir.join("notes.sw");
    let text = "def f (a: Nat) (b: Nat): List Nat := [a, b, 1]\n\ntheorem g (a: Nat) (b: Nat): f a b = [a, b, 2] := byComputing\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    let found = client.diagnostics(&uri, 1);
    assert_eq!(codes(&found), ["E-REFL"], "{found:?}");
    let message = errors_json(&found)[0]["message"].as_str().unwrap();
    assert!(
        message.contains("\nNote 1: ") && message.contains("\nNote 2: "),
        "{message}"
    );
    client.shutdown();
}

/// What `check --index` says about a project: the extension's lookups,
/// done on its JSON.
struct IndexJson(Value);

impl IndexJson {
    /// The index of `project`.
    fn of(project: &Path) -> IndexJson {
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", FRESH, "--index", "-", "--project"])
            .arg(project)
            .fresh_output();
        IndexJson(serde_json::from_slice(&out.stdout).expect("an index"))
    }

    fn file(&self, path: &str) -> Option<usize> {
        self.0["files"]
            .as_array()
            .unwrap()
            .iter()
            .position(|f| f["path"] == path)
    }

    /// The extension's `refAt`.
    fn ref_at(&self, file: usize, line: u64, ch: u64) -> Option<&Value> {
        let refs = self.0["refs"].as_array().unwrap();
        let pos = |r: &Value, i: usize| {
            (
                r["range"][i].as_u64().unwrap(),
                r["range"][i + 1].as_u64().unwrap(),
            )
        };
        let i = refs.partition_point(|r| {
            let f = r["file"].as_u64().unwrap() as usize;
            f < file || (f == file && pos(r, 2) <= (line, ch))
        });
        let r = refs.get(i)?;
        // Of two references with the same range, the local one, as the
        // server picks: a punned field `{ x }` is a field and a use of `x`.
        let r = refs[i..]
            .iter()
            .take_while(|s| s["file"] == r["file"] && s["range"] == r["range"])
            .find(|s| s["binder"].is_object())
            .unwrap_or(r);
        (r["file"].as_u64() == Some(file as u64) && pos(r, 0) <= (line, ch)).then_some(r)
    }

    /// The extension's `targetOf`, as (path or `stitchwort-std:` path, range).
    fn target(&self, r: &Value) -> (String, Value) {
        let (file, range) = if r["binder"].is_object() {
            (&r["binder"]["file"], &r["binder"]["range"])
        } else {
            let s = &self.0["symbols"][r["symbol"].as_u64().unwrap() as usize];
            (&s["file"], &s["range"])
        };
        let f = &self.0["files"][file.as_u64().unwrap() as usize];
        let place = match f["std"].as_str() {
            Some(std) => format!("stitchwort-std:{std}"),
            None => f["path"].as_str().unwrap().to_string(),
        };
        (place, range.clone())
    }

    /// A function's hover header, `def Parse.label [a: Type] (what: Text): …`,
    /// from the index's, which opens with the name as short as the declaring
    /// file allows; the hover's is as short as the using file allows (see
    /// [`shortens`]). `None` when the header doesn't open with a name the
    /// symbol's own ends with.
    fn hover_header(&self, r: &Value) -> Option<String> {
        let s = &self.0["symbols"][r["symbol"].as_u64()? as usize];
        let kind = s["kind"].as_str()?;
        matches!(kind, "def" | "theorem" | "instance").then_some(())?;
        let name = s["name"].as_str()?;
        let header = s["header"].as_str()?;
        let end = header
            .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\'' | '.')))
            .unwrap_or(header.len());
        let (own, signature) = header.split_at(end);
        let dotted = name.strip_suffix(own)?;
        (dotted.is_empty() || dotted.ends_with('.')).then_some(())?;
        Some(format!("{kind} {name}{signature}"))
    }

    /// The extension's `hoverOf` type.
    fn hover_type(&self, r: &Value) -> Option<String> {
        r["type"].as_str().map(str::to_string).or_else(|| {
            let s = r["symbol"].as_u64()?;
            self.0["symbols"][s as usize]["type"]
                .as_str()
                .map(str::to_string)
        })
    }
}

/// Whether `short` is `full` with each qualified name (a run of letters,
/// digits, `_`, `'` and `.`) written as a suffix of itself from a `.`, and
/// everything between the names the same: the hover writes `parseTurns
/// (input: Text): {Fail} List Turn` where the index has the full names.
fn shortens(short: &str, full: &str) -> bool {
    fn tokens(text: &str) -> Vec<&str> {
        let name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.');
        let mut out = Vec::new();
        let mut start = 0;
        let mut previous = None;
        for (i, c) in text.char_indices() {
            if previous.is_some_and(|p| name(p) != name(c)) {
                out.push(&text[start..i]);
                start = i;
            }
            previous = Some(c);
        }
        out.push(&text[start..]);
        out
    }
    let (short, full) = (tokens(short), tokens(full));
    short.len() == full.len()
        && short.iter().zip(&full).all(|(s, f)| {
            s == f
                || f.strip_suffix(s)
                    .is_some_and(|rest| rest.ends_with('.') && !s.starts_with('.'))
        })
}

/// The first code block of a hover.
fn hover_code(shown: &str) -> &str {
    let rest = shown.split("```stitchwort\n").nth(1).unwrap_or("");
    rest.split("\n```").next().unwrap_or("")
}

fn lsp_range(r: &Value) -> Value {
    json!([
        r["start"]["line"],
        r["start"]["character"],
        r["end"]["line"],
        r["end"]["character"]
    ])
}

/// A library document's path under `std/` from its URI: `stitchwort-std:`
/// when the library is embedded in a bundle, else the real file under the
/// directory it was read from.
fn std_rel(uri: &str) -> String {
    if let Some(rel) = uri.strip_prefix("stitchwort-std:") {
        return rel.to_string();
    }
    let dir = stitchwort_elab::std_text()
        .dir
        .as_ref()
        .expect("a directory");
    let path = lsp_types::Url::parse(uri).unwrap().to_file_path().unwrap();
    path.strip_prefix(dir)
        .unwrap_or_else(|_| panic!("{uri} isn't under {}", dir.display()))
        .to_string_lossy()
        .replace('\\', "/")
}

/// The project's place for a location: its path within the project, or the
/// `stitchwort-std:` URI (for a library file, even when the server names the
/// real file).
fn place(project: &Path, location: &Value) -> String {
    let Some(uri) = location["uri"].as_str() else {
        return format!("no location: {location}");
    };
    match lsp_types::Url::parse(uri).unwrap().to_file_path() {
        Ok(path)
            if stitchwort_elab::std_text()
                .dir
                .as_ref()
                .is_some_and(|d| path.starts_with(d)) =>
        {
            format!("stitchwort-std:{}", std_rel(uri))
        }
        Ok(path) => path
            .strip_prefix(project)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/"),
        Err(()) => uri.to_string(),
    }
}

/// On two days of the AoC project: every name in their files has the
/// definition and hover type `check --index` gives; references and the
/// outline agree; and editing a file updates its diagnostics and those of
/// the namespaces that use it, from unsaved text.
#[test]
fn aoc_navigation_matches_check_index() {
    // Day 1 with all that uses it, and day 5's program with what it uses.
    let project = part_of_aoc(
        "aoc-navigation",
        &[
            "src/Aoc/Year2025/Day01",
            "inputs/2025/day01.txt",
            "src/Aoc/Year2025/Day05/Day05.sw",
            "src/Aoc/Common/Range.sw",
        ],
    );
    let index = IndexJson::of(&project);
    let mut client = Client::start();
    let files = [
        "src/Aoc/Year2025/Day01/Day01.sw",
        "src/Aoc/Year2025/Day01/Proofs/Part2.sw",
        "src/Aoc/Year2025/Day05/Day05.sw",
    ];
    let first = uri(&project.join(files[0]));
    client.open(
        &first,
        &std::fs::read_to_string(project.join(files[0])).unwrap(),
    );
    assert_eq!(client.diagnostics(&first, 1), Vec::<Value>::new());
    // Wait for the namespaces that use `Aoc.Year2025.Day01`, which are
    // checked in the background.
    let last = uri(&project.join(files[1]));
    client.diagnostics_within(&last, 0, None, WAIT);

    let mut compared = 0;
    for path in files {
        let file = index.file(path).expect("an indexed file");
        let text = std::fs::read_to_string(project.join(path)).unwrap();
        let uri = uri(&project.join(path));
        for (line, content) in text.lines().enumerate() {
            let mut ch = 0u64;
            let mut previous = ' ';
            for c in content.chars() {
                let here = (line as u64, ch);
                ch += c.len_utf16() as u64;
                // The start of each word.
                let word = previous.is_alphanumeric();
                previous = c;
                if !c.is_alphanumeric() || word {
                    continue;
                }
                let expected = index.ref_at(file, here.0, here.1);
                let definition = client.at(
                    "textDocument/definition",
                    &uri,
                    here.0 as u32,
                    here.1 as u32,
                );
                match expected {
                    None => assert!(definition.is_null(), "{path}:{here:?}: {definition}"),
                    Some(r) => {
                        let (place_expected, range) = index.target(r);
                        assert_eq!(
                            (
                                place(&project, &definition),
                                lsp_range(&definition["range"])
                            ),
                            (place_expected, range),
                            "{path}:{here:?}"
                        );
                        let hover =
                            client.at("textDocument/hover", &uri, here.0 as u32, here.1 as u32);
                        let shown = hover["contents"]["value"].as_str().unwrap();
                        if let Some(header) = index.hover_header(r) {
                            assert!(
                                shortens(hover_code(shown), &header),
                                "{path}:{here:?}: {shown} vs {header}"
                            );
                        } else if let Some(ty) = index.hover_type(r) {
                            assert!(
                                shortens(hover_code(shown), &ty),
                                "{path}:{here:?}: {shown} vs {ty}"
                            );
                        }
                        compared += 1;
                    }
                }
            }
        }
        // The outline: the declarations with a full range, in order.
        let outline = client.request(
            "textDocument/documentSymbol",
            json!({"textDocument": {"uri": uri}}),
        );
        let mut ours: Vec<Value> = Vec::new();
        fn flatten(symbols: &Value, out: &mut Vec<Value>) {
            for s in symbols.as_array().unwrap() {
                out.push(lsp_range(&s["selectionRange"]));
                flatten(&s["children"], out);
            }
        }
        flatten(&outline, &mut ours);
        let mut theirs: Vec<Value> = index.0["symbols"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|s| s["file"] == file && s["fullRange"].is_array())
            .map(|s| s["range"].clone())
            .collect();
        ours.sort_by_key(|v| v.to_string());
        theirs.sort_by_key(|v| v.to_string());
        assert_eq!(ours, theirs, "outline of {path}");
    }
    assert!(compared > 500, "only {compared} names compared");

    // References to `Turn` (in `parseTurns`'s type): the index's.
    let text = std::fs::read_to_string(project.join(files[0])).unwrap();
    let (line, content) = text
        .lines()
        .enumerate()
        .find(|(_, l)| l.starts_with("def parseTurns"))
        .unwrap();
    let ch = content.find("List Turn").unwrap() + 5;
    let refs = client.at("textDocument/references", &first, line as u32, ch as u32);
    let file = index.file(files[0]).unwrap();
    let r = index.ref_at(file, line as u64, ch as u64).unwrap();
    let target = index.target(r);
    let mut expected: Vec<(String, Value)> = index.0["refs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|o| index.target(o) == target)
        .map(|o| {
            let f = &index.0["files"][o["file"].as_u64().unwrap() as usize];
            (f["path"].as_str().unwrap().to_string(), o["range"].clone())
        })
        .collect();
    if !expected.contains(&target) {
        expected.push(target.clone());
    }
    let mut ours: Vec<(String, Value)> = refs
        .as_array()
        .unwrap()
        .iter()
        .map(|l| (place(&project, l), lsp_range(&l["range"])))
        .collect();
    expected.sort_by_key(|(p, r)| format!("{p}{r}"));
    ours.sort_by_key(|(p, r)| format!("{p}{r}"));
    assert!(ours.len() > 3, "{ours:?}");
    assert_eq!(ours, expected);

    // Workspace symbols.
    let found = client.request("workspace/symbol", json!({"query": "parseTurns"}));
    assert_eq!(found[0]["name"], "parseTurns", "{found}");
    assert_eq!(place(&project, &found[0]["location"]), files[0]);

    // An edit that breaks `Aoc.Year2025.Day01`, unsaved: its diagnostics, and its
    // dependents' (`Aoc.Year2025.Day01.Proofs` says once that what uses
    // `Dial.isZero` can't be checked until it's fixed).
    let broken = text.replace(
        "def Dial.isZero (dial: Dial n): Bool := dial.position.isZero",
        "def Dial.isZero (dial: Dial n): Bool := \"no\"",
    );
    assert_ne!(broken, text);
    client.change(&first, 2, &broken);
    let found = client.diagnostics(&first, 2);
    assert_eq!(codes(&found), ["E-TYPE-MISMATCH"], "{found:?}");
    let proofs = uri(&project.join(files[1]));
    let mut dependent = Vec::new();
    for _ in 0..5 {
        dependent = client.diagnostics(&proofs, 0);
        if !dependent.is_empty() {
            break;
        }
    }
    assert_eq!(codes(&dependent), ["E-USES-FAILED"], "{dependent:?}");
    client.change(&first, 3, &text);
    assert_eq!(client.diagnostics(&first, 3), Vec::<Value>::new());
    client.shutdown();
}

/// Workspace symbols cover the whole project (SW-305), not only the
/// namespaces checked so far: right after the open file's namespace is
/// checked, a declaration of a namespace far down the check order is found,
/// with its name, container and place.
#[test]
fn workspace_symbols_cover_namespaces_not_checked_yet() {
    let path = "src/Aoc/Year2025/Day01/Day01.sw";
    let project = part_of_aoc("aoc-symbols", &[path, "src/Aoc/Year2025/Day08/Day08.sw"]);
    // The rest of the project isn't checked at all while the test asks.
    let mut options = options();
    options.sweep_quiet = WAIT;
    let mut client = Client::start_with(options);
    let first = uri(&project.join(path));
    client.open(
        &first,
        &std::fs::read_to_string(project.join(path)).unwrap(),
    );
    assert_eq!(client.diagnostics(&first, 1), Vec::<Value>::new());
    let found = client.request("workspace/symbol", json!({"query": "parseBoxes"}));
    let found = found.as_array().unwrap();
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0]["name"], "parseBoxes", "{found:?}");
    assert_eq!(found[0]["kind"], 12, "a function: {found:?}");
    assert_eq!(
        place(&project, &found[0]["location"]),
        "src/Aoc/Year2025/Day08/Day08.sw"
    );
    // A dotted declaration is at its last component.
    let found = client.request("workspace/symbol", json!({"query": "Boxes.of"}));
    let found = found.as_array().unwrap();
    assert_eq!(found[0]["name"], "of", "{found:?}");
    let text = std::fs::read_to_string(project.join("src/Aoc/Year2025/Day08/Day08.sw")).unwrap();
    let line = text
        .lines()
        .position(|l| l.starts_with("def Boxes.of"))
        .unwrap();
    assert_eq!(
        found[0]["location"]["range"]["start"],
        json!({"line": line, "character": "def Boxes.".len()}),
        "{found:?}"
    );
    client.shutdown();
}

const NAV_SMALL_PROGRAM: &str = "type Pt = { x: Nat, y: Nat }\n\ndef Pt.sum (p: Pt): Nat := p.x + p.y\n\ndef mk (x: Nat) (y: Nat): Pt := { x, y }\n\ndef lets (n: Nat): Nat :=\n  let a := n + 1\n  a\n";

/// The small navigation issues of SW-306: a punned field's name is the
/// local; the type in `def Pt.sum` navigates; binders hover with their
/// types; selecting a binder doesn't give the whole `let`'s type; Expand
/// Selection starts with the word.
#[test]
fn small_navigation_issues() {
    let dir = temp_dir("nav-small");
    let file = dir.join("small.sw");
    std::fs::write(&file, NAV_SMALL_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, NAV_SMALL_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let lines: Vec<&str> = NAV_SMALL_PROGRAM.lines().collect();
    let col = |line: usize, needle: &str, nth: usize| {
        lines[line].match_indices(needle).nth(nth).unwrap().0
    };

    // `{ x, y }`: the `x` is the parameter, not the record's field.
    let shorthand = col(4, "x", 1);
    let def = client.at("textDocument/definition", &uri, 4, shorthand as u32);
    assert_eq!(
        def["range"]["start"],
        json!({"line": 4, "character": col(4, "x", 0)}),
        "{def}"
    );
    let hover = client.at("textDocument/hover", &uri, 4, shorthand as u32);
    let text = hover["contents"]["value"].as_str().unwrap();
    // One space between the kind and the name.
    assert_eq!(text, "```stitchwort\nNat\n```\nlocal `x`", "{hover}");

    // `Pt` of `def Pt.sum` is the type.
    let def = client.at("textDocument/definition", &uri, 2, 4);
    assert_eq!(
        def["range"]["start"],
        json!({"line": 0, "character": 5}),
        "{def}"
    );

    // A let binder and a parameter hover with their types.
    let binder = client.at("textDocument/hover", &uri, 7, col(7, "a", 0) as u32);
    assert_eq!(
        binder["contents"]["value"], "```stitchwort\nNat\n```\nlocal `a`",
        "{binder}"
    );
    let param = client.at("textDocument/hover", &uri, 4, col(4, "x", 0) as u32);
    assert_eq!(
        param["contents"]["value"], "```stitchwort\nNat\n```\nlocal `x`",
        "{param}"
    );

    // Selecting the binder's name gives its type, not the `let`'s.
    let at = col(7, "a", 0) as u32;
    let selection =
        json!({"start": {"line": 7, "character": at}, "end": {"line": 7, "character": at + 1}});
    let found = client.request(
        "textDocument/hover",
        json!({"textDocument": {"uri": uri}, "position": selection["start"], "range": selection}),
    );
    assert_eq!(
        found["contents"]["value"], "```stitchwort\nNat\n```\nlocal `a`",
        "{found}"
    );

    // Expand Selection starts with the word under the cursor.
    let answer = client.request(
        "textDocument/selectionRange",
        json!({"textDocument": {"uri": uri}, "positions": [{"line": 6, "character": 6}]}),
    );
    let first = &answer[0]["range"];
    assert_eq!(
        first["start"],
        json!({"line": 6, "character": 4}),
        "{answer}"
    );
    assert_eq!(first["end"], json!({"line": 6, "character": 8}), "{answer}");
    client.shutdown();
}

const IMPLICIT_LAMBDA_PROGRAM: &str = "def idf: [a: Type] -> a -> a := [a: Type] => (x: a) => x\n\ndef lets: Nat :=\n  let pick := [a: Type] (x: a) (y: a) => x\n  pick 1 2\n";

/// SW-170: the parameters of `[a: Type] => …` hover with their types, and a
/// lambda inferred with one has an implicit function type.
#[test]
fn implicit_lambda_parameters_hover_with_their_types() {
    let dir = temp_dir("implicit-lambda");
    let file = dir.join("implicit.sw");
    std::fs::write(&file, IMPLICIT_LAMBDA_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, IMPLICIT_LAMBDA_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let lines: Vec<&str> = IMPLICIT_LAMBDA_PROGRAM.lines().collect();
    let col = |line: usize, needle: &str, nth: usize| {
        lines[line].match_indices(needle).nth(nth).unwrap().0 as u32
    };
    let hover = |client: &mut Client, line: usize, at: u32| {
        let found = client.at("textDocument/hover", &uri, line as u32, at);
        found["contents"]["value"].as_str().unwrap().to_string()
    };
    // The lambda's own `[a: Type]` (the third `a` on the line), and its use
    // in `(x: a)`.
    let binder = col(0, "[a", 1) + 1;
    assert_eq!(
        hover(&mut client, 0, binder),
        "```stitchwort\nType\n```\nlocal `a`"
    );
    let x = col(0, "(x", 0) + 1;
    assert_eq!(hover(&mut client, 0, x), "```stitchwort\na\n```\nlocal `x`");
    // `pick`, inferred: an implicit function.
    let pick = col(3, "pick", 0);
    assert_eq!(
        hover(&mut client, 3, pick),
        "```stitchwort\n[a: Type] → a → a → a\n```\nlocal `pick`"
    );
    client.shutdown();
}

/// A check made stale by an edit stops, and what it would have said is never
/// published: the edit's check answers instead. The server counts the checks
/// it cancelled while they were answering an edit (`Options::cancellations`),
/// so this asserts on that, not on how long anything takes (which varies with
/// the machine's load). The checks of the rest of the project after an
/// answer aren't counted: whether the next edit stops one of them depends on
/// timing (SW-1181), so the sweep is held back here: the only checks are the
/// edited namespace's. The newer edit is sent the moment the stale check
/// starts, which is when it plans, before it elaborates anything: an edit
/// then must stop it too (SW-5591).
#[test]
fn a_newer_edit_cancels_the_check_running() {
    let day = |part: &str| format!("src/Aoc/Year2025/Day04/{part}");
    let (program, spec, proofs) = (day("Day04.sw"), day("Spec"), day("Proofs"));
    let project = part_of_aoc("aoc-edit", &[&program, &spec, &proofs]);
    let path = project.join("src/Aoc/Year2025/Day04/Proofs/Rounds.sw");
    let text = std::fs::read_to_string(&path).unwrap();
    let uri = uri(&path);
    let mut options = options();
    options.sweep_quiet = WAIT;
    let cancellations = options.cancellations.clone();
    let checks = options.checks.clone();
    let mut client = Client::start_with(options);
    client.open(&uri, &text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    client.change(&uri, 2, &format!("{text}\n-- one\n"));
    assert_eq!(client.diagnostics(&uri, 2), Vec::<Value>::new());
    // Count only what the next two edits cancel.
    let before = cancellations.load(Ordering::SeqCst);

    // An error, then (as soon as its check starts) a fix.
    let started = checks.load(Ordering::SeqCst);
    client.change(&uri, 3, &format!("{text}\ndef broken: Nat := \"a\"\n"));
    while checks.load(Ordering::SeqCst) == started {
        std::thread::yield_now();
    }
    client.change(&uri, 4, &format!("{text}\n-- two\n"));
    // Panics if version 3's diagnostics (the error) are published first.
    let found = client.diagnostics_checking(&uri, 4, Some(3));
    assert_eq!(found, Vec::<Value>::new());
    assert_eq!(
        cancellations.load(Ordering::SeqCst) - before,
        1,
        "the stale check should have been cancelled"
    );
    client.shutdown();
}

/// The time from an edit to its diagnostics on `aoc`, for a leaf added to
/// `Aoc.Year2025.Day01` and to `Aoc.Year2025.Day04.Proofs` (`cargo test --release -p
/// stitchwort-cli --test lsp -- --ignored --nocapture`).
#[test]
#[ignore]
fn latency_on_aoc() {
    let project = aoc();
    let mut client = Client::start();
    let mut results: BTreeMap<&str, Vec<Duration>> = BTreeMap::new();
    let mut version = 1;
    let paths = [
        ("Aoc.Year2025.Day01", "src/Aoc/Year2025/Day01/Day01.sw"),
        (
            "Aoc.Year2025.Day04.Proofs",
            "src/Aoc/Year2025/Day04/Proofs/Rounds.sw",
        ),
    ];
    for (_, path) in paths {
        let uri = uri(&project.join(path));
        client.open(&uri, &std::fs::read_to_string(project.join(path)).unwrap());
        client.diagnostics(&uri, 1);
    }
    // Let the background checks finish.
    std::thread::sleep(Duration::from_secs(3));
    for round in 0..6 {
        for (name, path) in paths {
            let text = std::fs::read_to_string(project.join(path)).unwrap();
            let uri = uri(&project.join(path));
            version += 1;
            let edited = format!("{text}\ndef leafEdit{round}: Nat := 1 + 1\n");
            let started = Instant::now();
            client.change(&uri, version, &edited);
            let found = client.diagnostics(&uri, version);
            assert_eq!(found, Vec::<Value>::new(), "{name}");
            results.entry(name).or_default().push(started.elapsed());
        }
    }
    for (name, times) in &results {
        eprintln!("{name}: {:?}", times);
    }
    let rss = Command::new("ps")
        .args(["-o", "rss=", "-p", &std::process::id().to_string()])
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
    eprintln!("resident: {rss:?} KB");
    client.shutdown();
}

/// The resident set of this process, in KB (the server runs in it).
fn resident_kb() -> u64 {
    if let Ok(statm) = std::fs::read_to_string("/proc/self/statm") {
        let pages: u64 = statm.split_whitespace().nth(1).unwrap().parse().unwrap();
        return pages * 4;
    }
    let out = Command::new("ps")
        .args(["-o", "rss=", "-p", &std::process::id().to_string()])
        .output()
        .unwrap();
    String::from_utf8_lossy(&out.stdout).trim().parse().unwrap()
}

/// A copy of the project at `source` under Cargo's temporary folder, with its
/// check cache warm, for the edit loop.
fn copy_of_project(source: &Path, name: &str) -> PathBuf {
    let project = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("lsp")
        .join(name);
    let _ = std::fs::remove_dir_all(&project);
    copy_dir(source, &project);
    let warm = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--project"])
        .arg(&project)
        .output()
        .unwrap();
    assert!(warm.status.success(), "{warm:?}");
    project.canonicalize().unwrap()
}

fn percentile(sorted: &[Duration], p: f64) -> Duration {
    sorted[(((sorted.len() - 1) as f64) * p).round() as usize]
}

/// Sustained memory and edit latency (SW-1172; docs/proposals/elaborator-state.md
/// section 4.8.7): edit-and-recheck cycles over a project, in the language
/// server. Run it through `dev/measure-state`, which sets:
///
/// - `STATE_LOOP_PROJECT`: the project's folder (copied, with a warm cache,
///   so the repository isn't touched);
/// - `STATE_LOOP_PLAN`: `path:cycles,...`, the file to edit (relative to the
///   project) and how many cycles to run on it, in order; one cycle is one
///   `didChange`, alternating between the file with a new `def stateLoopProbe`
///   appended (a different literal each time) and the file as it was, so the
///   project stays valid;
/// - `STATE_LOOP_NAME`: a label for the copy (default `loop`).
///
/// Prints a `cycle` line for every change and a `sample` line every 10
/// cycles: resident KB, live heap bytes (the counting allocator), and the
/// last latency, then median and p95 per file at the end. The journal's
/// `journal` lines (`JournalStats`) go with them.
#[test]
#[ignore]
fn state_edit_loop() {
    let (Ok(source), Ok(plan)) = (
        std::env::var("STATE_LOOP_PROJECT"),
        std::env::var("STATE_LOOP_PLAN"),
    ) else {
        eprintln!("state_edit_loop: set STATE_LOOP_PROJECT and STATE_LOOP_PLAN");
        return;
    };
    let name = std::env::var("STATE_LOOP_NAME").unwrap_or_else(|_| "loop".to_string());
    let plan: Vec<(String, usize)> = plan
        .split(',')
        .map(|item| {
            let (path, n) = item.rsplit_once(':').expect("path:cycles");
            (path.to_string(), n.parse().expect("cycles"))
        })
        .collect();
    let project = copy_of_project(Path::new(&source), &name);
    let options = options();
    let journal = options.journal.clone();
    let mut client = Client::start_with(options);
    let mut version = 1;
    let started = Instant::now();
    // Open every file, then wait for each one's first diagnostics (as
    // `latency_on_aoc` does), with a timeout above the first check's 120 s.
    for (path, _) in &plan {
        let uri = uri(&project.join(path));
        client.open(&uri, &std::fs::read_to_string(project.join(path)).unwrap());
    }
    let mut waiting: BTreeMap<String, &str> = plan
        .iter()
        .map(|(path, _)| (uri(&project.join(path)), path.as_str()))
        .collect();
    let deadline = started + Duration::from_secs(900);
    while !waiting.is_empty() {
        let message = client
            .conn
            .receiver
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .expect("the first check's diagnostics within 900 s");
        if let Message::Notification(n) = message
            && n.method == "textDocument/publishDiagnostics"
            && let Some(path) = n.params["uri"].as_str().and_then(|u| waiting.remove(u))
        {
            eprintln!(
                "first diagnostics\t{path}\t{:.1} s",
                started.elapsed().as_secs_f64()
            );
        }
    }
    eprintln!(
        "first check: {:.1} s (to the last file's diagnostics)",
        started.elapsed().as_secs_f64()
    );
    // Let any background checks finish before sampling.
    std::thread::sleep(Duration::from_secs(3));
    eprintln!(
        "sample\tcycle 0\trss_kb {}\theap_bytes {}",
        resident_kb(),
        stitchwort_bench::alloc::live()
    );
    print_journal_stats(&journal, 0);
    let mut cycle = 0;
    let mut edit_times: BTreeMap<String, (Vec<Duration>, Vec<Duration>)> = BTreeMap::new();
    for (path, cycles) in &plan {
        let original = std::fs::read_to_string(project.join(path)).unwrap();
        let uri = uri(&project.join(path));
        for i in 0..*cycles {
            cycle += 1;
            version += 1;
            let editing = i % 2 == 0;
            let text = if editing {
                format!("{original}\ndef stateLoopProbe: Nat := {i} + 1\n")
            } else {
                original.clone()
            };
            let at = Instant::now();
            client.change(&uri, version, &text);
            let found = client.diagnostics(&uri, version);
            let took = at.elapsed();
            assert_eq!(found, Vec::<Value>::new(), "{path} cycle {cycle}");
            let entry = edit_times.entry(path.clone()).or_default();
            if editing { &mut entry.0 } else { &mut entry.1 }.push(took);
            eprintln!(
                "cycle\t{cycle}\t{path}\t{}\t{:.0} ms",
                if editing { "edit" } else { "undo" },
                took.as_secs_f64() * 1000.0
            );
            if cycle % 10 == 0 {
                eprintln!(
                    "sample\tcycle {cycle}\trss_kb {}\theap_bytes {}",
                    resident_kb(),
                    stitchwort_bench::alloc::live()
                );
                print_journal_stats(&journal, cycle);
            }
        }
    }
    eprintln!(
        "final\tcycle {cycle}\trss_kb {}\theap_bytes {}",
        resident_kb(),
        stitchwort_bench::alloc::live()
    );
    for (path, (mut edits, mut undos)) in edit_times {
        for (kind, times) in [("edit", &mut edits), ("undo", &mut undos)] {
            if times.is_empty() {
                continue;
            }
            times.sort();
            eprintln!(
                "latency\t{path}\t{kind}\tn {}\tmedian {:.0} ms\tp95 {:.0} ms",
                times.len(),
                percentile(times, 0.5).as_secs_f64() * 1000.0,
                percentile(times, 0.95).as_secs_f64() * 1000.0
            );
        }
    }
    print_journal_stats(&journal, cycle);
    client.shutdown();
}

/// The journal's statistics (`JournalStats`) as the server last reported
/// them, one line.
fn print_journal_stats(journal: &std::sync::Mutex<stitchwort_elab::JournalStats>, cycle: usize) {
    let j = *journal.lock().unwrap();
    eprintln!(
        "journal\tcycle {cycle}\tentries {}\tpeak_entries {}\theld {}\tbytes_held {}\tdistinct_keys {}\topen {}\trewinds {}\tundone {}\tcheckpoints {}\ttransactions {}",
        j.entries,
        j.peak_entries,
        j.held,
        j.bytes_held,
        j.distinct_keys,
        j.open,
        j.rewinds,
        j.undone,
        j.checkpoints,
        j.transactions
    );
}

/// A program where the second declaration has an `if` over arithmetic.
const SELECTION_PROGRAM: &str = "def double (n: Nat): Nat := n + n\n\ndef h (n: Nat): Nat := if n < 2 then double (n + 1) else 0\n";

/// The range of `needle` in the second declaration's line (line 2).
fn on_line_2(needle: &str) -> Value {
    let line = SELECTION_PROGRAM.lines().nth(2).unwrap();
    let start = line.find(needle).unwrap();
    json!({
        "start": {"line": 2, "character": start},
        "end": {"line": 2, "character": start + needle.len()}
    })
}

#[test]
fn hover_over_a_selection_gives_the_type_of_the_expression() {
    let dir = temp_dir("hover-range");
    let file = dir.join("select.sw");
    std::fs::write(&file, SELECTION_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, SELECTION_PROGRAM);
    client.diagnostics(&uri, 1);
    let hover = |client: &mut Client, selection: Value| {
        let start = selection["start"].clone();
        client.request(
            "textDocument/hover",
            json!({"textDocument": {"uri": uri}, "position": start, "range": selection}),
        )
    };
    // A call: `double (n + 1)` is a Nat, and the answer's range is the call.
    let call = on_line_2("double (n + 1)");
    let found = hover(&mut client, call.clone());
    assert_eq!(
        found["contents"]["value"].as_str().unwrap(),
        "```stitchwort\nNat\n```",
        "{found}"
    );
    assert_eq!(found["range"], call);
    // A condition: not a Nat.
    let found = hover(&mut client, on_line_2("n < 2"));
    let text = found["contents"]["value"].as_str().unwrap();
    assert!(
        text.starts_with("```stitchwort\n") && !text.contains("Nat\n```"),
        "{text}"
    );
    // A selection that ends mid-expression: the smallest expression around
    // it, here the whole `if`.
    let found = hover(&mut client, on_line_2("2 then double"));
    assert_eq!(found["range"]["start"]["character"], 23, "{found}");
    // An empty range is an ordinary hover: `double`'s own type.
    let at = on_line_2("double (")["start"].clone();
    let found = client.request(
        "textDocument/hover",
        json!({"textDocument": {"uri": uri}, "position": at, "range": {"start": at, "end": at}}),
    );
    assert!(
        found["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("def double"),
        "{found}"
    );
    client.shutdown();
}

/// Parenthesised receivers, a pipe, and a parenthesised value, each on a
/// line of a `let` block.
const PAREN_PROGRAM: &str = "def h (xs: List Nat): List Nat :=\n  let a := (xs.map (x => x + 1)).filter (x => x < 5)\n  let b := xs |> .map (x => x + 1)\n  let c := (a)\n  c ++ b\n";

#[test]
fn hover_over_a_selection_covers_parentheses_and_trims_whitespace() {
    let dir = temp_dir("hover-parens");
    let file = dir.join("select.sw");
    std::fs::write(&file, PAREN_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, PAREN_PROGRAM);
    client.diagnostics(&uri, 1);
    // Hover over `needle` of line `line`: the answer's text and the text of
    // the range it gives.
    let hover = |client: &mut Client, line: usize, needle: &str| {
        let text = PAREN_PROGRAM.lines().nth(line).unwrap();
        let start = text.find(needle).unwrap();
        let selection = json!({
            "start": {"line": line, "character": start},
            "end": {"line": line, "character": start + needle.len()}
        });
        let found = client.request(
            "textDocument/hover",
            json!({"textDocument": {"uri": uri}, "position": selection["start"], "range": selection}),
        );
        let range = &found["range"];
        let (from, to) = (
            range["start"]["character"].as_u64().unwrap() as usize,
            range["end"]["character"].as_u64().unwrap() as usize,
        );
        assert_eq!(range["start"]["line"], line, "{found}");
        assert_eq!(range["end"]["line"], line, "{found}");
        (
            found["contents"]["value"].as_str().unwrap().to_string(),
            text[from..to].to_string(),
        )
    };
    let list = "```stitchwort\nList Nat\n```";
    // A method call on a parenthesised receiver, not the `let` body.
    let call = "(xs.map (x => x + 1)).filter (x => x < 5)";
    assert_eq!(hover(&mut client, 1, call), (list.into(), call.into()));
    // The receiver with its parentheses.
    let receiver = "(xs.map (x => x + 1))";
    assert_eq!(
        hover(&mut client, 1, receiver),
        (list.into(), receiver.into())
    );
    // Inside the parentheses, the expression without them.
    let inner = "xs.map (x => x + 1)";
    assert_eq!(hover(&mut client, 1, inner), (list.into(), inner.into()));
    // A pipe into a method section.
    let pipe = "xs |> .map (x => x + 1)";
    assert_eq!(hover(&mut client, 2, pipe), (list.into(), pipe.into()));
    // A parenthesised value, with and without the parentheses.
    assert_eq!(hover(&mut client, 3, "(a)"), (list.into(), "(a)".into()));
    assert_eq!(hover(&mut client, 3, "a)"), (list.into(), "(a)".into()));
    // Whitespace around the selection doesn't count.
    assert_eq!(hover(&mut client, 3, " (a)"), (list.into(), "(a)".into()));
    client.shutdown();
}

#[test]
fn selection_ranges_walk_outward_through_the_expressions() {
    let dir = temp_dir("selection-range");
    let file = dir.join("select.sw");
    std::fs::write(&file, SELECTION_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, SELECTION_PROGRAM);
    client.diagnostics(&uri, 1);
    // On the `1` of `n + 1`.
    let line = SELECTION_PROGRAM.lines().nth(2).unwrap();
    let one = line.find("1)").unwrap();
    let answer = client.request(
        "textDocument/selectionRange",
        json!({"textDocument": {"uri": uri}, "positions": [{"line": 2, "character": one}]}),
    );
    let mut texts: Vec<String> = Vec::new();
    let mut node = &answer[0];
    while node.is_object() {
        let r = &node["range"];
        let (l1, l2) = (
            r["start"]["line"].as_u64().unwrap(),
            r["end"]["line"].as_u64().unwrap(),
        );
        let lines: Vec<&str> = SELECTION_PROGRAM.lines().collect();
        let text = if l1 == l2 {
            lines[l1 as usize][r["start"]["character"].as_u64().unwrap() as usize
                ..r["end"]["character"].as_u64().unwrap() as usize]
                .to_string()
        } else {
            format!("<lines {l1}-{l2}>")
        };
        texts.push(text);
        node = &node["parent"];
    }
    // Each step contains the one before; the walk reaches the declaration.
    let at = |needle: &str| texts.iter().position(|t| t == needle);
    let (a, b, c) = (
        at("1"),
        at("double (n + 1)"),
        at("if n < 2 then double (n + 1) else 0"),
    );
    assert!(a.is_some() && b.is_some() && c.is_some(), "{texts:?}");
    assert!(a < b && b < c, "{texts:?}");
    assert_eq!(
        texts.last().unwrap(),
        "def h (n: Nat): Nat := if n < 2 then double (n + 1) else 0",
        "{texts:?}"
    );
    client.shutdown();
}

/// A `decreasing` function calling itself under a lambda (line 3) and not
/// under one (line 4).
const DECREASING_PROGRAM: &str = "def down (n: Nat): Nat\n  decreasing n\n:=\n  let a := Std.List.range 0 4 |> .sumBy (d => if h: d < n then down d else 0)\n  let b := if h: 0 < n then down 0 else 1\n  a + b\n";

/// The diagnostics without the lint hints (severity 4): a test about
/// something else says nothing of `named-arguments` on its fixture's calls.
fn without_hints(published: Vec<Value>) -> Vec<Value> {
    (published.into_iter())
        .filter(|d| d["severity"] != 4)
        .collect()
}

#[test]
fn a_recursive_call_of_a_decreasing_function_navigates_to_it() {
    let dir = temp_dir("decreasing-rec");
    let file = dir.join("rec.sw");
    std::fs::write(&file, DECREASING_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, DECREASING_PROGRAM);
    assert_eq!(
        without_hints(client.diagnostics(&uri, 1)),
        Vec::<Value>::new()
    );
    let lines: Vec<&str> = DECREASING_PROGRAM.lines().collect();
    for line in [3usize, 4] {
        let ch = lines[line].find("down").unwrap() as u32;
        let definition = client.at("textDocument/definition", &uri, line as u32, ch);
        assert_eq!(definition["range"]["start"]["line"], 0, "{definition}");
        assert_eq!(definition["range"]["start"]["character"], 4, "{definition}");
        let hover = client.at("textDocument/hover", &uri, line as u32, ch);
        let text = hover["contents"]["value"].as_str().unwrap();
        assert!(text.contains("def down (n: Nat)"), "{text}");
    }
    let refs = client.at("textDocument/references", &uri, 0, 5);
    let found: Vec<u64> = refs
        .as_array()
        .unwrap()
        .iter()
        .map(|r| r["range"]["start"]["line"].as_u64().unwrap())
        .collect();
    assert!(found.contains(&3) && found.contains(&4), "{refs}");
    client.shutdown();
}

/// Text with interpolations (SW-304): `${n + 1}` and the whole literal are
/// expressions of type `Text`.
const STRING_PROGRAM: &str = "def label (n: Nat): Text :=\n  let a := \"n is ${n + 1}, twice ${n}!\"\n  let b := \"${n}\"\n  a ++ b\n";

#[test]
fn text_literals_and_interpolations_are_expressions() {
    let dir = temp_dir("text-literals");
    let file = dir.join("text.sw");
    std::fs::write(&file, STRING_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, STRING_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let lines: Vec<&str> = STRING_PROGRAM.lines().collect();
    let select = |client: &mut Client, line: usize, needle: &str| {
        let start = lines[line].find(needle).unwrap();
        let selection = json!({
            "start": {"line": line, "character": start},
            "end": {"line": line, "character": start + needle.len()}
        });
        let found = client.request(
            "textDocument/hover",
            json!({"textDocument": {"uri": uri}, "position": selection["start"], "range": selection}),
        );
        (found, selection)
    };
    for (line, needle) in [
        (1, "\"n is ${n + 1}, twice ${n}!\""),
        (1, "${n + 1}"),
        (1, "${n}"),
        (2, "\"${n}\""),
        (2, "${n}"),
    ] {
        let (found, selection) = select(&mut client, line, needle);
        assert_eq!(
            found["contents"]["value"].as_str().unwrap(),
            "```stitchwort\nText\n```",
            "{needle}: {found}"
        );
        assert_eq!(found["range"], selection, "{needle}: {found}");
    }
    // Outward from the `n` in `${n + 1}`: the sum, the interpolation, the
    // whole text, then the `let`s.
    let at = lines[1].find("n + 1").unwrap();
    let answer = client.request(
        "textDocument/selectionRange",
        json!({"textDocument": {"uri": uri}, "positions": [{"line": 1, "character": at}]}),
    );
    let mut texts: Vec<String> = Vec::new();
    let mut node = &answer[0];
    while node.is_object() {
        let r = &node["range"];
        if r["start"]["line"] == r["end"]["line"] {
            let line = lines[r["start"]["line"].as_u64().unwrap() as usize];
            texts.push(
                line[r["start"]["character"].as_u64().unwrap() as usize
                    ..r["end"]["character"].as_u64().unwrap() as usize]
                    .to_string(),
            );
        }
        node = &node["parent"];
    }
    let position = |needle: &str| texts.iter().position(|t| t == needle);
    let (a, b, c) = (
        position("n + 1"),
        position("${n + 1}"),
        position("\"n is ${n + 1}, twice ${n}!\""),
    );
    assert!(a.is_some() && b.is_some() && c.is_some(), "{texts:?}");
    assert!(a < b && b < c, "{texts:?}");
    assert!(
        !texts
            .iter()
            .any(|t| t.ends_with('}') && !t.starts_with('$')),
        "{texts:?}"
    );
    client.shutdown();
}

/// Declarations that end in a closing parenthesis (SW-303).
const CLOSING_PAREN_PROGRAM: &str =
    "def k (n: Nat): Nat := Succ (n + 1)\ndef m (n: Nat): Nat :=\n  Succ (Succ (n + 1))\n";

#[test]
fn outline_ranges_keep_the_closing_parenthesis() {
    let dir = temp_dir("outline-paren");
    let file = dir.join("paren.sw");
    std::fs::write(&file, CLOSING_PAREN_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, CLOSING_PAREN_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let outline = client.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    );
    let lines: Vec<&str> = CLOSING_PAREN_PROGRAM.lines().collect();
    let ends: Vec<(u64, u64)> = outline
        .as_array()
        .unwrap()
        .iter()
        .map(|s| {
            (
                s["range"]["end"]["line"].as_u64().unwrap(),
                s["range"]["end"]["character"].as_u64().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        ends,
        [(0, lines[0].len() as u64), (2, lines[2].len() as u64)],
        "{outline}"
    );
    client.shutdown();
}

/// A declaration whose body has a broken line in the middle (SW-3199).
const BROKEN_BODY_PROGRAM: &str =
    "def broken (n: Nat): Nat :=\n  n +\n  )\n  n\n\ndef fine (n: Nat): Nat := n + 1\n";

#[test]
fn outline_range_of_a_declaration_whose_body_does_not_parse() {
    let dir = temp_dir("outline-broken-body");
    let file = dir.join("broken.sw");
    std::fs::write(&file, BROKEN_BODY_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, BROKEN_BODY_PROGRAM);
    // Before the first check answers, the outline comes from the text alone:
    // the broken declaration's range runs to its body there too.
    let early = client.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    );
    assert_eq!(
        early.as_array().unwrap()[0]["range"]["end"]["line"],
        3,
        "{early}"
    );
    let errors = client.diagnostics(&uri, 1);
    assert!(errors.iter().any(|d| d["code"] == "E-PARSE"), "{errors:?}");
    let outline = client.request(
        "textDocument/documentSymbol",
        json!({"textDocument": {"uri": uri}}),
    );
    let lines: Vec<&str> = BROKEN_BODY_PROGRAM.lines().collect();
    let symbols = outline.as_array().unwrap();
    assert_eq!(symbols.len(), 2, "{outline}");
    // The first declaration's range runs to its body's last line, not to
    // its header.
    let first = &symbols[0];
    assert_eq!(first["name"], "broken", "{first}");
    assert_eq!(
        first["range"]["start"],
        json!({"line": 0, "character": 0}),
        "{first}"
    );
    assert_eq!(
        first["range"]["end"],
        json!({"line": 3, "character": lines[3].len()}),
        "{first}"
    );
    // The next declaration is unaffected.
    let second = &symbols[1];
    assert_eq!(second["name"], "fine", "{second}");
    assert_eq!(
        second["range"]["start"],
        json!({"line": 5, "character": 0}),
        "{second}"
    );
    assert_eq!(
        second["range"]["end"],
        json!({"line": 5, "character": lines[5].len()}),
        "{second}"
    );
    client.shutdown();
}

/// A call whose lambda argument is postponed (SW-300): the generic `acc + f x`
/// can't be checked until `xs` fixes the element type.
const POSTPONED_PROGRAM: &str = "import Std (List)\ndef gsum [auto add: Add b] (f: a -> b) (xs: List a): b := List.foldLeft xs Add.zero (acc x => acc + f x)\n";

#[test]
fn a_call_with_a_postponed_lambda_navigates_to_the_function() {
    let dir = temp_dir("postponed-call");
    let file = dir.join("post.sw");
    std::fs::write(&file, POSTPONED_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, POSTPONED_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let ch = POSTPONED_PROGRAM
        .lines()
        .nth(1)
        .unwrap()
        .find("List.foldLeft")
        .unwrap() as u32
        + 6;
    let definition = client.at("textDocument/definition", &uri, 1, ch);
    assert!(!definition.is_null(), "no definition for List.foldLeft");
    let hover = client.at("textDocument/hover", &uri, 1, ch);
    let text = hover["contents"]["value"].as_str().unwrap();
    assert!(text.contains("foldLeft"), "{text}");
    client.shutdown();
}

/// Selecting a type declaration shows nothing of what is derived for it
/// (SW-302): the equality lemma's statement mentions `%a0`.
const TYPE_PROGRAM: &str =
    "type Pt = { x: Nat, y: Nat }\ntype Shape = | Circle (r: Nat) | Square (a: Nat) (b: Nat)\n";

#[test]
fn selecting_a_type_declaration_shows_no_derived_types() {
    let dir = temp_dir("type-decl-select");
    let file = dir.join("types.sw");
    std::fs::write(&file, TYPE_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, TYPE_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    for (line, text) in TYPE_PROGRAM.lines().enumerate() {
        let selection = json!({
            "start": {"line": line, "character": 0},
            "end": {"line": line, "character": text.len()}
        });
        let found = client.request(
            "textDocument/hover",
            json!({"textDocument": {"uri": uri}, "position": selection["start"], "range": selection}),
        );
        assert!(!found.to_string().contains('%'), "{found}");
    }
    client.shutdown();
}

/// `Eq.flipped` and `Eq.trans` have results that do not depend on their explicit
/// arguments, so they are elaborated by propagation (SW-301).
const EQ_PROGRAM: &str = "import Std (Eq)\ntheorem t [x y z: Nat] (p: x = y) (q: y = z): z = x := Eq.flipped (Eq.trans p q)\n";

#[test]
fn eq_sym_and_eq_trans_navigate_to_their_definitions() {
    let dir = temp_dir("eq-lemmas");
    let file = dir.join("eq.sw");
    std::fs::write(&file, EQ_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, EQ_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let line = EQ_PROGRAM.lines().nth(1).unwrap();
    for name in ["Eq.flipped", "Eq.trans"] {
        let ch = line.find(name).unwrap() as u32 + 4;
        let definition = client.at("textDocument/definition", &uri, 1, ch);
        assert!(!definition.is_null(), "no definition for {name}");
        let hover = client.at("textDocument/hover", &uri, 1, ch);
        let text = hover["contents"]["value"].as_str().unwrap();
        assert!(text.contains(&format!(" {name} ")), "{text}");
    }
    client.shutdown();
}

/// The logic notation in both spellings (D1200-D1203).
const LOGIC_PROGRAM: &str = "-- The notation needs no import.
theorem a (x: Nat) (xs: List Nat) (h: x in xs): x ∈ xs := h
theorem b (p: Prop): p <-> p := { forward = h => h, backward = h => h }
theorem c: exists (n: Nat) => n = 1 := Std.Exists.Witness 1 byComputing
theorem d (x: Nat): x ∉ Nil := none => none
";

/// Each operator hovers as what it stands for, and `in` and `∈` are the same
/// thing to find references: both refer to `List.Mem`.
#[test]
fn logic_operators_hover_and_find_references_as_their_definitions() {
    let dir = temp_dir("logic-notation");
    let file = dir.join("logic.sw");
    std::fs::write(&file, LOGIC_PROGRAM).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, LOGIC_PROGRAM);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let lines: Vec<&str> = LOGIC_PROGRAM.lines().collect();
    // LSP columns count UTF-16 units.
    let col = |line: usize, needle: &str| {
        let byte = lines[line].find(needle).unwrap();
        lines[line][..byte].encode_utf16().count() as u32
    };
    let mut hover = |line: usize, at: u32| {
        let found = client.at("textDocument/hover", &uri, line as u32, at);
        found["contents"]["value"]
            .as_str()
            .unwrap_or("")
            .to_string()
    };
    let ascii_in = col(1, " in ") + 1;
    let unicode_in = col(1, "∈");
    for (line, at, name) in [
        (1, ascii_in, "Std.List.Mem"),
        (1, unicode_in, "List.Mem"),
        (2, col(2, "<->"), "`Std.Iff`"),
        (3, col(3, "exists"), "Exists"),
        (4, col(4, "∉"), "Std."),
    ] {
        let text = hover(line, at);
        assert!(text.contains(name), "line {line}, column {at}: {text}");
    }
    let references = client.at("textDocument/references", &uri, 1, ascii_in);
    let starts: Vec<(u64, u64)> = references
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["uri"] == uri)
        .map(|r| {
            let start = &r["range"]["start"];
            (
                start["line"].as_u64().unwrap(),
                start["character"].as_u64().unwrap(),
            )
        })
        .collect();
    for at in [ascii_in - 1, unicode_in] {
        assert!(
            starts
                .iter()
                .any(|&(l, c)| l == 1 && (c == u64::from(at) || c == u64::from(at) + 1)),
            "{at}: {starts:?}"
        );
    }
    client.shutdown();
}

/// Two declarations that need formatting, with a comment between them.
const UNFORMATTED: &str = "def a(x : Nat) : Nat := x\n-- between\ndef b(y : Nat) : Nat := y\n";

/// Applies the edits (non-overlapping, ASCII text) to `text`.
fn apply(text: &str, edits: &Value) -> String {
    let offset = |p: &Value| -> usize {
        let line = p["line"].as_u64().unwrap() as usize;
        let start: usize = text.split_inclusive('\n').take(line).map(str::len).sum();
        start + p["character"].as_u64().unwrap() as usize
    };
    let mut edits: Vec<&Value> = edits.as_array().unwrap().iter().collect();
    edits.sort_by_key(|e| std::cmp::Reverse(offset(&e["range"]["start"])));
    let mut out = text.to_string();
    for e in edits {
        let (a, b) = (offset(&e["range"]["start"]), offset(&e["range"]["end"]));
        out.replace_range(a..b, e["newText"].as_str().unwrap());
    }
    out
}

impl Client {
    fn format(&mut self, uri: &str) -> Value {
        self.request(
            "textDocument/formatting",
            json!({"textDocument": {"uri": uri}, "options": {"tabSize": 2, "insertSpaces": true}}),
        )
    }

    fn format_range(&mut self, uri: &str, from: (u32, u32), to: (u32, u32)) -> Value {
        self.request(
            "textDocument/rangeFormatting",
            json!({"textDocument": {"uri": uri}, "options": {"tabSize": 2, "insertSpaces": true},
                   "range": {"start": {"line": from.0, "character": from.1},
                             "end": {"line": to.0, "character": to.1}}}),
        )
    }
}

#[test]
fn formatting_replaces_the_open_text() {
    let mut client = Client::start();
    let uri = "file:///tmp/format-test/f.sw";
    let whole = stitchwort_fmt::format(UNFORMATTED).unwrap();
    assert_ne!(whole, UNFORMATTED);
    // The open (unsaved) text is what is formatted.
    client.open(uri, UNFORMATTED);
    let edits = client.format(uri);
    assert_eq!(edits.as_array().unwrap().len(), 1, "{edits}");
    assert_eq!(edits[0]["newText"], whole.as_str());
    assert_eq!(
        edits[0]["range"]["start"],
        json!({"line": 0, "character": 0})
    );
    assert_eq!(edits[0]["range"]["end"], json!({"line": 3, "character": 0}));

    // Already formatted: no edits.
    client.change(uri, 2, &whole);
    assert_eq!(client.format(uri), json!([]));

    // A syntax error: no edits, and no error response (`request` asserts
    // there is none).
    client.change(uri, 3, "def a(x : Nat : Nat :=\n");
    assert_eq!(client.format(uri), json!([]));
    assert_eq!(client.format_range(uri, (0, 0), (0, 1)), json!([]));
    client.shutdown();
}

#[test]
fn range_formatting_changes_only_the_overlapped_declarations() {
    let mut client = Client::start();
    let uri = "file:///tmp/format-test/r.sw";
    let whole = stitchwort_fmt::format(UNFORMATTED).unwrap();
    client.open(uri, UNFORMATTED);
    // A cursor inside the first declaration: only it changes.
    let edits = client.format_range(uri, (0, 5), (0, 5));
    assert_eq!(edits.as_array().unwrap().len(), 1, "{edits}");
    let first = whole.lines().next().unwrap();
    assert_eq!(
        apply(UNFORMATTED, &edits),
        format!("{first}\n-- between\ndef b(y : Nat) : Nat := y\n")
    );
    // A selection across both: the same as formatting the whole document.
    let edits = client.format_range(uri, (0, 0), (2, 3));
    assert_eq!(edits.as_array().unwrap().len(), 2, "{edits}");
    assert_eq!(apply(UNFORMATTED, &edits), whole);
    // The comment line alone overlaps no declaration.
    assert_eq!(client.format_range(uri, (1, 3), (1, 3)), json!([]));
    client.shutdown();
}

/// The diagnostics that are open goals.
fn goals(diagnostics: &[Value]) -> Vec<&Value> {
    diagnostics.iter().filter(|d| d["code"] == "GOAL").collect()
}

#[test]
fn an_open_goal_is_an_information_diagnostic() {
    let dir = temp_dir("goal");
    let file = dir.join("goal.sw");
    let with_goal =
        "def double (n: Nat): Nat := n + n\n\ntheorem twice (n: Nat): double n = n + n := ?\n";
    std::fs::write(&file, with_goal).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, with_goal);
    let found = client.diagnostics(&uri, 1);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0]["severity"], 3, "{found:?}");
    assert_eq!(found[0]["code"], "GOAL");
    assert_eq!(
        found[0]["range"]["start"],
        json!({"line": 2, "character": 44})
    );
    let message = found[0]["message"].as_str().unwrap();
    assert!(
        message.contains("in `twice`")
            && message.contains("n: Nat")
            && message.contains("\u{22a2} double n = n + n"),
        "{message}"
    );

    // Hovering the `?` shows the same goal.
    let hover = client.at("textDocument/hover", &uri, 2, 44);
    let shown = hover["contents"]["value"].as_str().unwrap_or_default();
    assert!(
        shown.contains("n: Nat") && shown.contains("\u{22a2} double n = n + n"),
        "{hover}"
    );

    // The proof written: the goal is gone.
    client.change(&uri, 2, &with_goal.replace("?", "byComputing"));
    let found = client.diagnostics(&uri, 2);
    assert!(goals(&found).is_empty(), "{found:?}");
    client.shutdown();
}

/// The marks for reliance on open goals (SW-2807): the diagnostics without a
/// code, each its severity, the line it is on and its message.
fn goal_marks(diagnostics: &[Value]) -> Vec<(i64, u64, String)> {
    (diagnostics.iter())
        .filter(|d| d["code"].is_null())
        .map(|d| {
            (
                d["severity"].as_i64().unwrap(),
                d["range"]["start"]["line"].as_u64().unwrap(),
                d["message"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

/// The first line of the Goals panel, from the answer to
/// `stitchwort/goalAt`: its text, and the places it links to.
fn panel_line(client: &mut Client, uri: &str, line: u32, character: u32) -> (String, Vec<Value>) {
    let answer = client.at("stitchwort/goalAt", uri, line, character);
    let pieces = answer["reliance"].as_array().cloned().unwrap_or_default();
    let text = (pieces.iter())
        .map(|p| p["text"].as_str().unwrap())
        .collect();
    let links = pieces.into_iter().filter(|p| !p["uri"].is_null()).collect();
    (text, links)
}

/// A declaration that relies on a goal of its file has a hint on its name,
/// and one that waits for a goal information; both go when it is filled.
#[test]
fn what_relies_on_a_goal_is_marked_until_it_is_filled() {
    let dir = temp_dir("goal-marks");
    let file = dir.join("marks.sw");
    let text = "theorem same (n: Nat): 0 + n = n := ?\n\n\
                def half (n: Nat): Nat := ?\n\n\
                theorem uses (n: Nat): 0 + n = n := same n\n\n\
                theorem halfOne: half 1 = 0 := byComputing\n\n\
                def free: Nat := 1\n\n\
                test \"a \\\"half\\\"\" := half 2 = 1\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    let found = client.diagnostics(&uri, 1);
    let relies = "relies on an open goal: `same`'s (marks.sw:1:37)";
    let waits = "can't be checked until `half`'s goal (marks.sw:3:27) is filled";
    let tested = "relies on an open goal: `half`'s (marks.sw:3:27)";
    assert_eq!(
        goal_marks(&found),
        [
            (4, 4, relies.to_string()),
            (3, 6, waits.to_string()),
            (4, 10, tested.to_string())
        ],
        "{found:?}"
    );
    // A test isn't in the outline: its mark is on `test "…"`.
    let test = found.iter().find(|d| d["message"] == tested).unwrap();
    assert_eq!(test["range"]["end"], json!({"line": 10, "character": 17}));
    assert_eq!(panel_line(&mut client, &uri, 10, 22).0, tested);
    assert_eq!(goals(&found).len(), 2, "{found:?}");
    let mark = found.iter().find(|d| d["message"] == relies).unwrap();
    assert_eq!(
        mark["range"],
        json!({"start": {"line": 4, "character": 8}, "end": {"line": 4, "character": 12}})
    );

    // On the name, hover says the same; on a use of another it doesn't.
    let hover = client.at("textDocument/hover", &uri, 4, 9);
    let shown = hover["contents"]["value"].as_str().unwrap();
    assert!(
        shown.starts_with("```stitchwort\ntheorem uses") && shown.ends_with(relies),
        "{shown}"
    );
    let hover = client.at("textDocument/hover", &uri, 4, 37);
    assert!(!hover.to_string().contains("relies on"), "{hover}");

    // The panel's line, anywhere in the declaration, with the place a link.
    let (line, links) = panel_line(&mut client, &uri, 4, 37);
    assert_eq!(line, relies);
    assert_eq!(links.len(), 1, "{links:?}");
    assert_eq!(links[0]["text"], "marks.sw:1:37");
    assert_eq!(links[0]["uri"], json!(uri));
    assert_eq!(
        links[0]["range"]["start"],
        json!({"line": 0, "character": 36})
    );
    assert_eq!(panel_line(&mut client, &uri, 6, 10).0, waits);
    assert_eq!(
        client.at("stitchwort/goalAt", &uri, 8, 5),
        Value::Null,
        "nothing for a declaration that relies on no goal"
    );
    let on_the_goal = client.at("stitchwort/goalAt", &uri, 0, 36);
    assert!(on_the_goal["reliance"].is_null(), "{on_the_goal}");

    // `check`'s lines, which the playground prints.
    let lines = client.request("stitchwort/reliance", json!({ "uris": [uri] }));
    assert_eq!(
        lines["lines"],
        json!([
            "2 declarations rely on open goals, checked assuming they hold",
            "1 declaration can't be checked until a goal is filled (not checked at all):",
            "  Main.halfOne  needs `half`'s goal (marks.sw:3:27)"
        ])
    );

    // One filled, then the other.
    let filled = text.replace("0 + n = n := ?", "0 + n = n := byComputing");
    client.change(&uri, 2, &filled);
    let found = client.diagnostics(&uri, 2);
    assert_eq!(
        goal_marks(&found),
        [(3, 6, waits.to_string()), (4, 10, tested.to_string())],
        "{found:?}"
    );
    client.change(&uri, 3, &filled.replace("Nat := ?", "Nat := 0"));
    let found = client.diagnostics(&uri, 3);
    assert!(found.is_empty(), "{found:?}");
    let hover = client.at("textDocument/hover", &uri, 4, 9);
    assert!(!hover.to_string().contains("relies on"), "{hover}");
    client.shutdown();
}

/// The same across files: the mark names the goal's file as `check` does,
/// the panel's link goes there, and filling the goal takes the mark off the
/// other file.
#[test]
fn what_relies_on_another_file_s_goal_is_marked() {
    let dir = temp_dir("goal-marks-project");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    let base = "namespace Shop.Base\n\ntheorem same (n: Nat): 0 + n = n := ?\n";
    write("src/Base.sw", base);
    let user = "namespace Shop.Use\nimport Shop.Base (same)\n\n\
                theorem uses (n: Nat): 0 + n = n := same n\n\n\
                theorem both (n: Nat): 0 + n = n ∧ n = n := (uses n, ?)\n";
    write("src/Use.sw", user);
    let (base_uri, user_uri) = (uri(&dir.join("src/Base.sw")), uri(&dir.join("src/Use.sw")));
    let mut client = Client::start();
    client.open(&user_uri, user);
    client.open(&base_uri, base);
    let found = client.diagnostics(&user_uri, 1);
    let project = dir.file_name().unwrap().to_string_lossy().into_owned();
    let relies = format!("relies on an open goal: `same`'s ({project}/src/Base.sw:3:37)");
    // Its own goal isn't in the mark of `both`: the `?` says it.
    assert_eq!(
        goal_marks(&found),
        [(4, 3, relies.clone()), (4, 5, relies.clone())],
        "{found:?}"
    );
    let (line, links) = panel_line(&mut client, &user_uri, 3, 36);
    assert_eq!(line, relies);
    assert_eq!(links[0]["uri"], json!(base_uri));
    let own = client.at("stitchwort/goalAt", &user_uri, 5, 20);
    assert_eq!(own["goal"], "n = n", "{own}");
    assert!(own["reliance"].is_array(), "{own}");

    client.change(&base_uri, 2, &base.replace('?', "byComputing"));
    let found = client.diagnostics(&user_uri, 1);
    assert_eq!(goal_marks(&found), [], "{found:?}");
    assert_eq!(goals(&found).len(), 1, "{found:?}");
    client.shutdown();
}

/// What relies on a declaration with an error, or can't be checked until one
/// is fixed, is told in the hover on its name and the panel's first line, with
/// the place a link, and never by a diagnostic (SW-9214). One that relies on
/// a goal too says both.
#[test]
fn what_relies_on_an_error_is_told_without_a_mark() {
    let dir = temp_dir("error-reliance");
    use_shared_cache(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    let base = "namespace Shop.Base\n\n\
                theorem same (n: Nat): 0 + n = n := ?\n\n\
                theorem wrong (n: Nat): 0 + n = n := Trivial\n\n\
                def broken (n: Nat): Nat := True\n\n\
                def lost (n: Missing): Nat := 1\n";
    let user = "namespace Shop.Use\nimport Shop.Base (same, wrong, broken, lost)\n\n\
                theorem uses (n: Nat): 0 + n = n := wrong n\n\n\
                theorem both (n: Nat): 0 + n = n ∧ 0 + n = n := (same n, wrong n)\n\n\
                theorem one: broken 1 = 1 := byComputing\n\n\
                def free: Nat := 1\n\n\
                def found: Nat := lost 1\n\n\
                test \"lost\" := lost 1 = 1\n";
    std::fs::write(dir.join("src/Base.sw"), base).unwrap();
    std::fs::write(dir.join("src/Use.sw"), user).unwrap();
    let (base_uri, user_uri) = (uri(&dir.join("src/Base.sw")), uri(&dir.join("src/Use.sw")));
    let mut client = Client::start();
    client.open(&user_uri, user);
    client.open(&base_uri, base);
    let found = client.diagnostics(&user_uri, 1);
    let project = dir.file_name().unwrap().to_string_lossy().into_owned();
    let file = format!("{project}/src/Base.sw");
    let goal = format!("relies on an open goal: `same`'s ({file}:3:37)");
    let error = format!("relies on `wrong`, which has an error ({file}:5:38)");
    let waits = format!("can't be checked until `broken` ({file}:7:29) is fixed");
    let lost = format!("can't be checked until `lost` ({file}:9:14) is fixed");
    // The goal's mark is as it was, and the only others are the two on the
    // `import`, for what it names that has an error.
    assert_eq!(goal_marks(&found), [(4, 5, goal.clone())], "{found:?}");
    let on_import = |d: &&Value| d["range"]["start"]["line"] == 1;
    assert_eq!(found.iter().filter(on_import).count(), 2, "{found:?}");
    assert_eq!(found.len(), 3, "{found:?}");
    let both = format!("{error}; {goal}");
    for (line, name, said, places) in [
        (3, 8, &error, 1),
        (5, 8, &both, 2),
        (7, 8, &waits, 1),
        (11, 4, &lost, 1),
        (13, 2, &lost, 1),
    ] {
        let hover = client.at("textDocument/hover", &user_uri, line, name);
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(shown.ends_with(said.as_str()), "line {line}: {hover}");
        // Later in the declaration, where there is no goal.
        let (told, links) = panel_line(&mut client, &user_uri, line, 20);
        assert_eq!(told, **said, "line {line}");
        assert_eq!(links.len(), places, "{links:?}");
        assert!(links.iter().all(|l| l["uri"] == json!(base_uri)));
    }
    assert_eq!(client.at("stitchwort/goalAt", &user_uri, 9, 5), Value::Null);
    let hover = client.at("textDocument/hover", &user_uri, 9, 5);
    assert!(!hover.to_string().contains("relies"), "{hover}");
    // The one with the error has its diagnostic, and nothing more.
    let own = client.at("stitchwort/goalAt", &base_uri, 4, 10);
    assert!(own["reliance"].is_null(), "{own}");
    // `check`'s lines on goals, which the playground prints, leave errors out.
    let lines = client.request("stitchwort/reliance", json!({ "uris": [user_uri] }));
    assert_eq!(
        lines["lines"],
        json!(["1 declaration relies on open goals, checked assuming they hold"])
    );

    // Fixed in the other file, nothing is said.
    let fixed =
        (base.replace("Trivial", "byComputing").replace("True", "n")).replace("Missing", "Nat");
    client.change(&base_uri, 2, &fixed);
    let found = client.diagnostics(&user_uri, 1);
    assert_eq!(goal_marks(&found), [(4, 5, goal)], "{found:?}");
    assert_eq!(found.len(), 1, "{found:?}");
    for (line, name) in [(3, 8), (7, 8), (11, 4), (13, 2)] {
        let answer = client.at("stitchwort/goalAt", &user_uri, line, 20);
        assert_eq!(answer, Value::Null, "line {line}");
        let hover = client.at("textDocument/hover", &user_uri, line, name);
        assert!(!hover.to_string().contains("Base.sw:"), "{hover}");
    }
    client.shutdown();
}

/// The same in a file on its own, which has no namespace.
#[test]
fn what_relies_on_an_error_of_a_file_on_its_own_is_told() {
    let dir = temp_dir("error-reliance-file");
    let file = dir.join("lone.sw");
    let text = "theorem wrong (n: Nat): 0 + n = n := Trivial\n\n\
                def lost (n: Missing): Nat := 1\n\n\
                theorem uses (n: Nat): 0 + n = n := wrong n\n\n\
                def found: Nat := lost 1\n\n\
                test \"lost\" := lost 1 = 1\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    let found = client.diagnostics(&uri, 1);
    assert_eq!(goal_marks(&found), [], "{found:?}");
    assert_eq!(found.len(), 2, "{found:?}");
    let error = "relies on `wrong`, which has an error (lone.sw:1:38)";
    let lost = "can't be checked until `lost` (lone.sw:3:14) is fixed";
    for (line, name, said) in [(4, 8, error), (6, 4, lost), (8, 2, lost)] {
        let hover = client.at("textDocument/hover", &uri, line, name);
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(shown.ends_with(said), "line {line}: {hover}");
        assert_eq!(panel_line(&mut client, &uri, line, 20).0, said);
    }
    client.shutdown();
}

/// A goal about a call with arguments, in a project of two files: both are
/// answered, and again after an edit, with no internal error (SW-9211).
#[test]
fn a_goal_about_a_call_in_a_project_is_answered() {
    let dir = temp_dir("goal-of-a-call");
    use_shared_cache(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    let count = "namespace Tally.Count\n\n\
                 type Count = | Zero | Next (count: Count)\n\n\
                 def count: Nat → Count\n  | 0 => Zero\n  | Succ n => Next (count n)\n\n\
                 theorem two (n: Nat): count n = count 2 := ?\n";
    let user = "namespace Tally.Use\nimport Tally.Count (count, Count)\n\n\
                def three: Count := count 3\n";
    std::fs::write(dir.join("src/Count.sw"), count).unwrap();
    std::fs::write(dir.join("src/Use.sw"), user).unwrap();
    let (count_uri, user_uri) = (uri(&dir.join("src/Count.sw")), uri(&dir.join("src/Use.sw")));
    let mut client = Client::start();
    client.open(&user_uri, user);
    client.open(&count_uri, count);
    let found = client.diagnostics(&count_uri, 1);
    assert_eq!(codes_with_goals(&found), ["GOAL"], "{found:?}");
    assert_eq!(client.diagnostics(&user_uri, 1), Vec::<Value>::new());
    for version in 2..5 {
        client.change(&count_uri, version, &format!("{count}\n-- {version}\n"));
        let again = client.diagnostics(&count_uri, version);
        assert_eq!(again, found);
    }
    client.shutdown();
}

#[test]
fn goals_stay_while_their_declaration_does_not_parse() {
    let dir = temp_dir("goal-unparsable");
    let file = dir.join("goal.sw");
    let with_goal = "def double (n: Nat): Nat := n + n\n\ntheorem twice (n: Nat): double n = n + n := ?\n\ndef other: Nat := 1\n";
    std::fs::write(&file, with_goal).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, with_goal);
    let before = client.diagnostics(&uri, 1);
    assert_eq!(goals(&before).len(), 1, "{before:?}");

    // Typing a parenthesis: the declaration no longer parses. The goal
    // stays, beside the parse error.
    let broken = with_goal.replace(":= ?", ":= (?");
    client.change(&uri, 2, &broken);
    let found = client.diagnostics(&uri, 2);
    assert_eq!(codes_with_goals(&found), ["E-PARSE", "GOAL"], "{found:?}");
    assert_eq!(goals(&found)[0], &before[0]);

    // Still broken, differently: still kept.
    client.change(&uri, 3, &broken.replace("(?", "(? +"));
    let found = client.diagnostics(&uri, 3);
    assert_eq!(goals(&found).len(), 1, "{found:?}");

    // It parses again: the goal is the fresh one.
    client.change(&uri, 4, with_goal);
    let found = client.diagnostics(&uri, 4);
    assert_eq!(found, before);

    // Broken, then the `?` replaced: the goal goes with the fix.
    client.change(&uri, 5, &broken);
    client.diagnostics(&uri, 5);
    client.change(&uri, 6, &with_goal.replace("?", "byComputing"));
    let found = client.diagnostics(&uri, 6);
    assert!(found.is_empty(), "{found:?}");

    // A parse error elsewhere keeps no goal that isn't near it.
    client.change(
        &uri,
        7,
        &with_goal.replace("def other: Nat := 1", "def other: Nat := (1"),
    );
    let found = client.diagnostics(&uri, 7);
    assert_eq!(codes_with_goals(&found), ["GOAL", "E-PARSE"], "{found:?}");
    client.change(
        &uri,
        8,
        &with_goal
            .replace(":= ?", ":= byComputing")
            .replace("def other: Nat := 1", "def other: Nat := (1"),
    );
    let found = client.diagnostics(&uri, 8);
    assert_eq!(codes(&found), ["E-PARSE"], "{found:?}");
    client.shutdown();
}

#[test]
fn goal_at_answers_for_the_goal_at_or_near_the_cursor() {
    let dir = temp_dir("goal-at");
    let file = dir.join("goal.sw");
    let text = "def double (n: Nat): Nat := n + n\n\ntheorem twice (n: Nat): double n = n + n :=\n  ?\n\ndef other: Nat := 1\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    client.diagnostics(&uri, 1);
    let goal_at = |client: &mut Client, line: u32, character: u32| {
        client.request(
            "stitchwort/goalAt",
            json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": character}}),
        )
    };

    // On the `?`.
    let found = goal_at(&mut client, 3, 2);
    assert_eq!(found["owner"], "`twice`", "{found:?}");
    assert_eq!(found["goal"], "double n = n + n", "{found:?}");
    assert_eq!(
        found["context"],
        json!([{"name": "n", "type": "Nat"}]),
        "{found:?}"
    );
    assert_eq!(found["range"]["start"], json!({"line": 3, "character": 2}));

    // Elsewhere in the same declaration: the nearest goal in it.
    assert_eq!(goal_at(&mut client, 2, 8)["goal"], "double n = n + n");
    // In another declaration, or between declarations: nothing.
    assert_eq!(goal_at(&mut client, 0, 4), Value::Null);
    assert_eq!(goal_at(&mut client, 5, 4), Value::Null);

    // After an edit that moves the goal down a line.
    let edited = text.replace("  ?", "\n  ?");
    client.change(&uri, 2, &edited);
    client.diagnostics(&uri, 2);
    assert_eq!(goal_at(&mut client, 4, 2)["range"]["start"]["line"], 4);

    // After the proof is written: no goal.
    client.change(&uri, 3, &text.replace('?', "byComputing"));
    client.diagnostics(&uri, 3);
    assert_eq!(goal_at(&mut client, 3, 2), Value::Null);
    client.shutdown();
}

/// `stitchwort/contextAt`: the type and the names in scope at a cursor that
/// is not on a `?`, for a file on its own and for a project's file (the
/// editor's text, not the disk's).
#[test]
fn context_at_answers_anywhere_in_an_expression() {
    let dir = temp_dir("context-at");
    let file = dir.join("ctx.sw");
    let text = "def total (xs: List Nat) (start: Nat): Nat :=\n  match xs with\n    | [] => start\n    | Cons y rest =>\n      let next := start + y\n      total rest next\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    client.diagnostics(&uri, 1);
    let context_at = |client: &mut Client, line: u32, character: u32| {
        client.request(
            "stitchwort/contextAt",
            json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": character}}),
        )
    };
    let found = context_at(&mut client, 5, 18);
    assert_eq!(found["type"], "Nat", "{found:?}");
    assert_eq!(found["kind"], "program", "{found:?}");
    let names: Vec<&str> = (found["locals"].as_array().expect("locals").iter())
        .map(|l| l["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["start", "y", "rest", "next"], "{found:?}");
    let next = &found["locals"][3];
    assert_eq!(next["type"], "Nat");
    assert_eq!(next["value"], "start + y");
    assert_eq!(found["range"]["start"]["line"], 5);
    // In the signature: the statement, its body's expected type.
    let statement = context_at(&mut client, 0, 5);
    assert_eq!(statement["step"]["form"], "statement", "{statement:?}");
    assert_eq!(statement["type"], "Nat", "{statement:?}");
    // On an arm's pattern: the arm, and what its pattern binds.
    let arm = context_at(&mut client, 3, 8);
    assert_eq!(
        arm["step"]["description"], "arm 2 of 2, `| Cons y rest`",
        "{arm:?}"
    );
    assert_eq!(arm["step"]["adds"], json!(["y", "rest"]), "{arm:?}");
    client.shutdown();
}

/// `kind` tells a goal to prove from the type of a program's expression.
#[test]
fn context_at_says_whether_the_type_is_a_proposition() {
    let dir = temp_dir("context-at-kind");
    let file = dir.join("kind.sw");
    let text = "def double (n: Nat): Nat := n + n\n\ntheorem twice (n: Nat): double n = n + n :=\n  byComputing\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    client.diagnostics(&uri, 1);
    let context_at = |client: &mut Client, line: u32, character: u32| {
        client.request(
            "stitchwort/contextAt",
            json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": character}}),
        )
    };
    let proof = context_at(&mut client, 3, 3);
    assert_eq!(proof["kind"], "proof", "{proof:?}");
    assert_eq!(proof["type"], "double n = n + n", "{proof:?}");
    let program = context_at(&mut client, 0, 30);
    assert_eq!(program["kind"], "program", "{program:?}");
    client.shutdown();
}

/// On a rewrite rule the answer has the step: the goal before and after
/// the rule; a program point whose type differs from the one expected has
/// both (D3499).
#[test]
fn context_at_a_step_and_has_type() {
    let dir = temp_dir("context-at-step");
    let file = dir.join("step.sw");
    let text = "theorem flip (a b: Nat) (h: a = b): b = a :=\n  rewrite h then byComputing\n\n\
                def widen (n: Nat): Int := n\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    client.diagnostics(&uri, 1);
    let context_at = |client: &mut Client, line: u32, character: u32| {
        client.request(
            "stitchwort/contextAt",
            json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": character}}),
        )
    };
    let rule = context_at(&mut client, 1, 10);
    assert_eq!(rule["declaration"], "flip", "{rule:?}");
    let step = &rule["step"];
    assert_eq!(step["form"], "rewriteRule", "{rule:?}");
    assert_eq!(step["description"], "rule 1 of 1 of `rewrite`");
    assert_eq!(step["before"], "b = a");
    assert_eq!(step["rule"], "a = b");
    assert_eq!(step["after"], "b = b");
    assert_eq!(rule["type"], "b = b");
    let program = context_at(&mut client, 3, 27);
    assert_eq!(program["type"], "Int", "{program:?}");
    assert_eq!(program["hasType"], "Nat", "{program:?}");
    assert_eq!(program["step"], serde_json::Value::Null);
    client.shutdown();
}

/// The `rewrite`, `at` and `in` keywords answer with their first rule's
/// step, as the rule itself does (SW-2930).
#[test]
fn context_at_a_rewrite_keyword_shows_the_rule_step() {
    let dir = temp_dir("context-at-rewrite-keyword");
    let file = dir.join("keyword.sw");
    let text = "theorem flip (a b: Nat) (h: a = b): b = a :=\n  rewrite h then byComputing\n\n\
                theorem twice (a b c: Nat) (h1: a = b) (h2: b = c): a = c :=\n  rewrite h1, h2 then byComputing\n\n\
                theorem atH (a b c: Nat) (h1: a = b) (h2: b = c): a = c :=\n  rewrite h2 at h1 then h1\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    client.diagnostics(&uri, 1);
    let context_at = |client: &mut Client, line: u32, character: u32| {
        client.request(
            "stitchwort/contextAt",
            json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": character}}),
        )
    };
    // On the rule, its `rewrite`, and its `in`: one step.
    let rule = context_at(&mut client, 1, 10);
    assert_eq!(rule["step"]["description"], "rule 1 of 1 of `rewrite`");
    assert_eq!(context_at(&mut client, 1, 3)["step"], rule["step"]);
    assert_eq!(context_at(&mut client, 1, 13)["step"], rule["step"]);

    // Several rules: the keyword, `in` and the first rule give its step;
    // the second rule still gives its own.
    let first = context_at(&mut client, 4, 10);
    assert_eq!(first["step"]["description"], "rule 1 of 2 of `rewrite`");
    assert_eq!(first["step"]["before"], "a = c");
    assert_eq!(first["step"]["rule"], "a = b");
    assert_eq!(first["step"]["after"], "b = c");
    assert_eq!(context_at(&mut client, 4, 3)["step"], first["step"]);
    assert_eq!(context_at(&mut client, 4, 18)["step"], first["step"]);
    let second = context_at(&mut client, 4, 14);
    assert_eq!(second["step"]["description"], "rule 2 of 2 of `rewrite`");
    assert_ne!(second["step"], first["step"]);

    // On `at`, in `rewrite … at h`.
    let target = context_at(&mut client, 7, 10);
    assert_eq!(
        target["step"]["description"],
        "rule 1 of 1 of `rewrite … at h1`"
    );
    assert_eq!(context_at(&mut client, 7, 13)["step"], target["step"]);
    assert_eq!(context_at(&mut client, 7, 20)["step"], target["step"]);
    client.shutdown();
}

#[test]
fn context_at_in_a_projects_file_reads_the_editors_text() {
    let dir = temp_dir("context-at-project");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the context test\n");
    write(
        "src/Shop/Spec/Spec.sw",
        "namespace Shop.Spec\nimport Std (Nat)\n\ndef double (n: Nat): Nat := n + n\n",
    );
    let saved =
        "namespace Shop.Proofs\nimport Shop.Spec (double)\nimport Std (Nat)\n\ndef one: Nat := 1\n";
    write("src/Shop/Proofs/Proofs.sw", saved);
    let uri = uri(&dir.join("src/Shop/Proofs/Proofs.sw"));
    let text = format!("{saved}\ndef four (a: Nat): Nat :=\n  let b := double a\n  double b\n");
    let mut client = Client::start();
    client.open(&uri, &text);
    client.diagnostics(&uri, 1);
    let found = client.request(
        "stitchwort/contextAt",
        json!({"textDocument": {"uri": uri}, "position": {"line": 8, "character": 9}}),
    );
    assert_eq!(found["type"], "Nat", "{found:?}");
    let names: Vec<&str> = (found["locals"].as_array().expect("locals").iter())
        .map(|l| l["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["a", "b"], "{found:?}");
    client.shutdown();
}

/// The result named `name` of a `stitchwort/search` answer.
fn search_result<'a>(answer: &'a Value, name: &str) -> &'a Value {
    (answer["results"].as_array().expect("results").iter())
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("no {name} in {answer}"))
}

/// `stitchwort/search` from a file on its own (editor-type-search.md §6):
/// the CLI's JSON, each result with the name the file can write, the import
/// it needs as an edit, and where it is; a query that doesn't parse answers
/// with its error.
#[test]
fn type_search_from_a_file_gives_the_name_and_its_import() {
    let dir = temp_dir("type-search");
    use_shared_cache(&dir);
    let file = dir.join("search.sw");
    let text = "import Std (Nat)\n\ndef one: Nat := 1\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    client.diagnostics(&uri, 1);
    let search = |client: &mut Client, query: &str| {
        client.request(
            "stitchwort/search",
            json!({"textDocument": {"uri": uri}, "query": query}),
        )
    };
    let answer = search(&mut client, "List.length (_ ++ _) = _");
    let found = search_result(&answer, "Std.List.lengthAppend");
    assert_eq!(found["short"], "lengthAppend");
    assert_eq!(found["namespace"], "Std.List");
    assert_eq!(found["import"], "import Std (List)");
    assert_eq!(found["insertText"], "List.lengthAppend");
    assert_eq!(
        found["additionalTextEdits"],
        json!([{"range": {"start": {"line": 0, "character": 15}, "end": {"line": 0, "character": 15}},
                "newText": ", List"}])
    );
    assert!(
        (found["location"]["uri"].as_str().unwrap()).contains("List/"),
        "{found}"
    );
    // The file's own declaration: no import, written as the file writes it.
    let answer = search(&mut client, "\"one\"");
    let own = search_result(&answer, "Main.one");
    assert_eq!(own["insertText"], "one");
    assert_eq!(own["additionalTextEdits"], json!([]));
    assert_eq!(own["location"]["uri"], uri);
    assert_eq!(own["location"]["range"]["start"]["line"], 2);
    let answer = search(&mut client, "List.length (");
    assert!(answer["error"]["code"].is_string(), "{answer}");
    client.shutdown();
}

/// `stitchwort/search` from a project's file reads the editor's unsaved
/// text, and sees names as the file does: a declaration only in the editor
/// is found, and one the file imports already needs no edit.
#[test]
fn type_search_in_a_projects_file_reads_the_editors_text() {
    let dir = temp_dir("type-search-project");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the type search test\n");
    write(
        "src/Shop/Spec/Spec.sw",
        "namespace Shop.Spec\nimport Std (Nat)\n\ndef double (n: Nat): Nat := n + n\n",
    );
    let saved =
        "namespace Shop.Proofs\nimport Shop.Spec (double)\nimport Std (Nat)\n\ndef one: Nat := 1\n";
    write("src/Shop/Proofs/Proofs.sw", saved);
    let uri = uri(&dir.join("src/Shop/Proofs/Proofs.sw"));
    let text = format!("{saved}\ndef quadruple (a: Nat): Nat := double (double a)\n");
    let mut client = Client::start();
    client.open(&uri, &text);
    client.diagnostics(&uri, 1);
    let search = |client: &mut Client, query: &str| {
        client.request(
            "stitchwort/search",
            json!({"textDocument": {"uri": uri}, "query": query}),
        )
    };
    let answer = search(&mut client, "\"quadruple\"");
    let own = search_result(&answer, "Shop.Proofs.quadruple");
    assert_eq!(own["insertText"], "quadruple");
    assert_eq!(own["location"]["uri"], uri);
    let answer = search(&mut client, "\"double\"");
    let spec = search_result(&answer, "Shop.Spec.double");
    assert_eq!(spec["insertText"], "double");
    assert_eq!(spec["additionalTextEdits"], json!([]), "{spec}");
    assert!(
        (spec["location"]["uri"].as_str().unwrap()).ends_with("src/Shop/Spec/Spec.sw"),
        "{spec}"
    );
    client.shutdown();
}

/// A newer `stitchwort/search` for a document supersedes the older one
/// (answered with null), and `$/cancelRequest` cancels one: the editor's
/// search as you type keeps no stale query running.
#[test]
fn a_newer_type_search_supersedes_and_a_cancelled_one_is_answered() {
    let dir = temp_dir("type-search-cancel");
    let file = dir.join("swap.sw");
    std::fs::write(&file, SWAP).unwrap();
    let uri = uri(&file);
    let mut options = options();
    options.search_delay = Duration::from_secs(30);
    let mut client = Client::start_with(options);
    client.open(&uri, SWAP);
    client.diagnostics(&uri, 1);
    let params = |query: &str| json!({"textDocument": {"uri": uri}, "query": query});
    let first = client.send("stitchwort/search", params("Nat"));
    let second = client.send("stitchwort/search", params("Nat -> Nat"));
    assert_eq!(client.response(&first), Ok(Value::Null));
    client.notify("$/cancelRequest", json!({"id": second}));
    assert_eq!(client.response(&second), Err(-32800));
    client.shutdown();
}

/// Runs the "Search for a proof" action among `actions` (D3519): the
/// answer of its command, and that no proof was among the actions.
fn run_proof_search(client: &mut Client, actions: &Value) -> Value {
    let actions = actions.as_array().expect("actions");
    assert!(
        !actions
            .iter()
            .any(|a| a["title"].as_str().unwrap().starts_with("Replace ? with")),
        "{actions:?}"
    );
    let search = (actions.iter())
        .find(|a| a["title"] == "Search for a proof")
        .unwrap_or_else(|| panic!("{actions:?}"));
    client.request(
        "workspace/executeCommand",
        json!({"command": search["command"]["command"],
               "arguments": search["command"]["arguments"]}),
    )
}

/// The code action at a `?` (SW-915 stage 2, D3519): "Search for a proof",
/// whose command replaces the `?` with what closes it, kernel-checked by
/// `search --at`; none away from a goal.
#[test]
fn a_code_action_at_a_goal_offers_what_closes_it() {
    let dir = temp_dir("code-action");
    use_shared_cache(&dir);
    let file = dir.join("swap.sw");
    let text = "import Std (List, Nat)\n\ntheorem joined (xs: List Nat) (ys: List Nat): (xs ++ ys).length = xs.length + ys.length := ?\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start_with(first_proof_only());
    client.open(&uri, text);
    client.diagnostics(&uri, 1);
    let actions = |client: &mut Client, line: u32, character: u32| {
        let at = json!({"line": line, "character": character});
        client.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": uri}, "range": {"start": at, "end": at},
                   "context": {"diagnostics": []}}),
        )
    };
    let hole = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
    let found = actions(&mut client, 2, hole + 1);
    let answer = run_proof_search(&mut client, &found);
    let proofs = answer["proofs"].as_array().expect("proofs");
    let titles: Vec<&str> = proofs
        .iter()
        .map(|p| p["title"].as_str().unwrap())
        .collect();
    assert!(
        titles.contains(&"Replace ? with `List.lengthAppend xs ys` (exact, Std.List.lengthAppend)"),
        "{titles:?}"
    );
    let first = (proofs.iter())
        .find(|p| p["title"].as_str().unwrap().contains("List.lengthAppend"))
        .unwrap();
    assert_eq!(first["newText"], "List.lengthAppend xs ys");
    assert_eq!(
        answer["range"]["start"],
        json!({"line": 2, "character": hole})
    );
    assert_eq!(answer["version"], 1);
    assert_eq!(actions(&mut client, 0, 3), Value::Null);
    client.shutdown();
}

/// The code action at a `?` in a project's file (SW-915, D2100): the goal
/// read in the file's namespace, from the editor's unsaved text (on disk
/// the file has no goal), with the project's lemma written as the file can
/// write it (its full name: the file doesn't import it), checked in the
/// file.
#[test]
fn a_code_action_at_a_goal_in_a_project_offers_what_closes_it() {
    let dir = temp_dir("code-action-project");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the code action test\n");
    write(
        "src/Shop/Spec/Spec.sw",
        "namespace Shop.Spec\n\
         import Std (List, Nat)\n\n\
         def total (xs: List Nat): Nat := xs.length\n\n\
         theorem totalAppend (xs: List Nat) (ys: List Nat):\n    \
         total (xs ++ ys) = total xs + total ys :=\n  List.lengthAppend xs ys\n",
    );
    let saved = "namespace Shop.Proofs\n\
                 import Shop.Spec (total as count)\n\
                 import Std (List, Nat)\n\n\
                 theorem countTwo (a: Nat): count [a, a] = 2 := byComputing\n";
    write("src/Shop/Proofs/Proofs.sw", saved);
    let file = dir.join("src/Shop/Proofs/Proofs.sw");
    let uri = uri(&file);
    let text = format!(
        "{saved}\ntheorem joined (xs: List Nat) (ys: List Nat): count (xs ++ ys) = count xs + count ys := ?\n"
    );
    let hole = text.lines().nth(6).unwrap().find('?').unwrap() as u32;
    let mut client = Client::start_with(first_proof_only());
    client.open(&uri, &text);
    let published = client.diagnostics(&uri, 1);
    assert_eq!(published.len(), 1, "{published:?}");
    let at = json!({"line": 6, "character": hole + 1});
    let found = client.request(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": uri}, "range": {"start": at, "end": at},
               "context": {"diagnostics": []}}),
    );
    let answer = run_proof_search(&mut client, &found);
    let proofs = answer["proofs"].as_array().expect("proofs");
    let titles: Vec<&str> = proofs
        .iter()
        .map(|p| p["title"].as_str().unwrap())
        .collect();
    assert!(
        titles.contains(
            &"Replace ? with `Shop.Spec.totalAppend xs ys` (exact, Shop.Spec.totalAppend)"
        ),
        "{titles:?}"
    );
    assert_eq!(
        answer["range"]["start"],
        json!({"line": 6, "character": hole})
    );
    assert!(
        proofs
            .iter()
            .any(|p| p["newText"] == "Shop.Spec.totalAppend xs ys"),
        "{proofs:?}"
    );
    client.shutdown();
}

#[test]
fn named_arguments_hover_and_complete_parameter_names() {
    let dir = temp_dir("named-arguments");
    let file = dir.join("named.sw");
    let text = "def clampTo (low: Nat) (high: Nat) (value: Nat): Nat := value\n\
                def pick [count: Nat] [label: Text] (x: Nat): Nat := x\n\
                def a: Nat := clampTo (high := 9) (low := 3) 5\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());

    // Hover on the names in `(high := 9)` and `(low := 3)`: the parameter's type.
    for (character, name) in [(23, "high"), (35, "low")] {
        let hover = client.at("textDocument/hover", &uri, 2, character);
        let shown = hover["contents"]["value"].as_str().unwrap();
        assert!(
            shown.contains("```stitchwort\nNat\n```") && shown.contains(&format!("`{name}`")),
            "{name}: {hover}"
        );
    }

    // The call being typed does not parse; the names still complete.
    let typing = format!("{text}def b: Nat := clampTo (high := 9) (\n");
    client.change(&uri, 2, &typing);
    client.diagnostics(&uri, 2);
    let complete = |client: &mut Client, line: u32, character: u32| -> Vec<String> {
        let found = client.request(
            "textDocument/completion",
            json!({"textDocument": {"uri": uri}, "position": {"line": line, "character": character}, "context": {"triggerKind": 1}}),
        );
        // The parameter names, which come before the names in scope.
        found["items"]
            .as_array()
            .map(|items| {
                items
                    .iter()
                    .filter(|i| {
                        i["insertText"]
                            .as_str()
                            .is_some_and(|t| t.ends_with(" := "))
                    })
                    .map(|i| i["label"].as_str().unwrap().to_string())
                    .collect()
            })
            .unwrap_or_default()
    };
    assert_eq!(complete(&mut client, 3, 35), ["low", "value"]);
    // Partway through a name.
    client.change(&uri, 3, &format!("{text}def b: Nat := clampTo (val\n"));
    client.diagnostics(&uri, 3);
    assert_eq!(complete(&mut client, 3, 26), ["low", "high", "value"]);
    // Implicit parameters after `[`.
    client.change(
        &uri,
        4,
        &format!("{text}def b: Nat := pick [count := 1] [\n"),
    );
    client.diagnostics(&uri, 4);
    assert_eq!(complete(&mut client, 3, 33), ["label"]);
    // Nothing where no function is called.
    client.change(&uri, 5, &format!("{text}def b: Nat := (\n"));
    client.diagnostics(&uri, 5);
    assert!(complete(&mut client, 3, 15).is_empty());
    client.shutdown();
}

#[test]
fn parameter_defaults_show_in_hover_and_completion() {
    let dir = temp_dir("param-defaults");
    let file = dir.join("defaults.sw");
    let text = "def range (start: Nat) (stop: Nat) (step: Nat := 1): List Nat := [start, stop, step]\n\
                def a: List Nat := range 0 10\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(
        without_hints(client.diagnostics(&uri, 1)),
        Vec::<Value>::new()
    );

    // Hover on the call's head: the header as written, the default in it.
    let hover = client.at("textDocument/hover", &uri, 1, 20);
    let shown = hover["contents"]["value"].as_str().unwrap();
    assert!(
        shown.contains("def range (start: Nat) (stop: Nat) (step: Nat := 1): List Nat"),
        "{hover}"
    );

    // Completion of a defaulted parameter's name shows its default.
    client.change(&uri, 2, &format!("{text}def b: List Nat := range 0 10 (\n"));
    client.diagnostics(&uri, 2);
    let found = client.request(
        "textDocument/completion",
        json!({"textDocument": {"uri": uri}, "position": {"line": 2, "character": 31}, "context": {"triggerKind": 1}}),
    );
    let step = found["items"]
        .as_array()
        .and_then(|items| items.iter().find(|i| i["label"] == "step"))
        .unwrap_or_else(|| panic!("no `step`: {found}"));
    assert_eq!(step["detail"], "step := 1", "{found}");
    client.shutdown();
}

#[test]
fn hover_on_a_call_lists_the_defaults_it_used() {
    let dir = temp_dir("param-defaults-used");
    let file = dir.join("used.sw");
    let text = "def range (start: Nat) (stop: Nat) (step: Nat := 1) (label: Text := \"r\"): List Nat := [start, stop, step]\n\
                def scaled (start: Nat) (factor: Nat := start * 2): Nat := start + factor\n\
                def a: List Nat := range 0 10 (label := \"a\")\n\
                def b: Nat := scaled 3\n\
                def c: List Nat := range 0 10 (step := 2) (label := \"c\")\n\
                def d: List Nat := 0 |> range 10\n\
                theorem e (a: Nat) (b: Nat): range a b = [a, b, 1] := byComputing\n\
                type Clip = { length: Nat }\n\
                def Clip.trimmed (clip: Clip) (by: Nat := 1): Nat := clip.length - by\n\
                def f (clip: Clip): Nat := clip.trimmed\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let hover_at = |client: &mut Client, line: u32, word: &str| {
        let at = text.lines().nth(line as usize).unwrap().find(word).unwrap() + 1;
        let hover = client.at("textDocument/hover", &uri, line, at as u32);
        hover["contents"]["value"]
            .as_str()
            .unwrap_or_default()
            .to_string()
    };
    // Each default the call didn't name, with its value as written.
    let shown = hover_at(&mut client, 2, "range");
    assert!(
        shown.contains("`step` left out: its default `1`"),
        "{shown}"
    );
    assert!(!shown.contains("`label` left out"), "{shown}");
    // A default that uses an earlier parameter, in its name.
    let shown = hover_at(&mut client, 3, "scaled");
    assert!(
        shown.contains("`factor` left out: its default `start * 2`"),
        "{shown}"
    );
    // A call that names every default used none.
    let shown = hover_at(&mut client, 4, "range");
    assert!(!shown.contains("left out"), "{shown}");
    // A piped call, and one in a theorem's statement.
    let shown = hover_at(&mut client, 5, "range");
    assert!(
        shown.contains("`step` left out: its default `1`"),
        "{shown}"
    );
    assert!(
        shown.contains("`label` left out: its default `\"r\"`"),
        "{shown}"
    );
    let shown = hover_at(&mut client, 6, "range");
    assert!(
        shown.contains("`step` left out: its default `1`"),
        "{shown}"
    );
    // A dot call.
    let shown = hover_at(&mut client, 9, "trimmed");
    assert!(shown.contains("`by` left out: its default `1`"), "{shown}");
    client.shutdown();
}

#[test]
fn record_updates_hover_as_written() {
    let dir = temp_dir("record-update-hover");
    let file = dir.join("updates.sw");
    let text = "type Shape =\n  | Dot (ref: Nat) (id: Text)\n  | Circle (ref: Nat) (id: Text) (radius: Nat)\n\
                type Player = { name: Text, gold: Nat }\n\
                def renamed (shape: Shape) (newId: Text) (same: { shape | id = newId } = shape): { shape | id = newId } = shape := same\n\
                def paid (player: Player) (amount: Nat) (same: { player | gold = amount } = player): { player | gold = amount } = player := same\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    // The use of `same` that ends each line: its type shows the update, not
    // a hidden helper or every field of the record.
    for (line, expected) in [
        (4, "{ shape | id = newId } = shape"),
        (5, "{ player | gold = amount } = player"),
    ] {
        let at = text.lines().nth(line).unwrap().len() - 2;
        let hover = client.at("textDocument/hover", &uri, line as u32, at as u32);
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(shown.contains(expected), "{hover}");
    }
    client.shutdown();
}

// ---- proof actions: versions, supersession, a bounded pool (SW-1125) ----

const SWAP: &str = "import Std (Nat)\n\ntheorem swap (m: Nat) (n: Nat): m + n = n + m := ?\n";

/// A code action request at the `?` of `SWAP`.
fn swap_action(client: &mut Client, uri: &str) -> RequestId {
    let at = json!({"line": 2, "character": 50});
    client.send(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": uri}, "range": {"start": at, "end": at},
               "context": {"diagnostics": []}}),
    )
}

/// Starts the "Search for a proof" of `SWAP`'s `?` the way the editor does
/// (D3519): the code action is answered at once with the command, and
/// picking it runs the search, whose request is the one returned.
fn swap_search(client: &mut Client, uri: &str) -> RequestId {
    let at = json!({"line": 2, "character": 50});
    let actions = client.request(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": uri}, "range": {"start": at, "end": at},
               "context": {"diagnostics": []}}),
    );
    let search = (actions.as_array().expect("actions").iter())
        .find(|a| a["title"] == "Search for a proof")
        .unwrap_or_else(|| panic!("{actions:?}"));
    client.send(
        "workspace/executeCommand",
        json!({"command": search["command"]["command"],
               "arguments": search["command"]["arguments"]}),
    )
}

/// Options for a test that reads one closing proof: the search stops at
/// the first, rather than trying every candidate within a wall-clock budget
/// (one candidate takes seconds to check, more under load).
fn first_proof_only() -> Options {
    let mut options = options();
    options.search_wanted = 1;
    options.search_time = Duration::from_secs(120);
    options
}

/// A client that applies versioned edits gets `documentChanges` naming the
/// version the search read; one that doesn't gets plain `changes`.
#[test]
fn a_code_action_edit_names_its_document_version_when_the_client_can_use_it() {
    let dir = temp_dir("action-versioned");
    use_shared_cache(&dir);
    let file = dir.join("swap.sw");
    std::fs::write(&file, SWAP).unwrap();
    let uri = uri(&file);
    let caps = json!({"workspace": {"workspaceEdit": {"documentChanges": true}}});
    let mut client = Client::start_with_capabilities(first_proof_only(), caps);
    client.open(&uri, SWAP);
    client.diagnostics(&uri, 1);
    let id = swap_action(&mut client, &uri);
    let found = client.response(&id).unwrap();
    let first = (found.as_array().expect("actions").iter())
        .find(|a| a["title"].as_str().unwrap().starts_with("Split on"))
        .unwrap_or_else(|| panic!("{found}"));
    assert!(first["edit"]["changes"].is_null(), "{first}");
    let change = &first["edit"]["documentChanges"][0];
    assert_eq!(change["textDocument"], json!({"uri": uri, "version": 1}));
    assert!(change["edits"][0]["newText"].is_string(), "{change}");
    client.shutdown();
}

/// A document edited while its search runs gets no stale edit: the request
/// is answered with no action, at once.
#[test]
fn a_document_edited_during_a_search_gets_no_stale_edit() {
    let dir = temp_dir("action-stale");
    let file = dir.join("swap.sw");
    std::fs::write(&file, SWAP).unwrap();
    let uri = uri(&file);
    let mut options = options();
    options.search_delay = Duration::from_secs(30);
    let mut client = Client::start_with(options);
    client.open(&uri, SWAP);
    client.diagnostics(&uri, 1);
    let id = swap_search(&mut client, &uri);
    client.change(&uri, 2, &format!("\n{SWAP}"));
    let started = Instant::now();
    assert_eq!(client.response(&id), Ok(Value::Null));
    assert!(started.elapsed() < Duration::from_secs(10));
    client.shutdown();
}

/// A newer request for a document supersedes the older one (no action for
/// it), and `$/cancelRequest` answers a request with `RequestCancelled`.
#[test]
fn a_newer_action_request_supersedes_and_a_cancelled_one_is_answered() {
    let dir = temp_dir("action-cancel");
    let file = dir.join("swap.sw");
    std::fs::write(&file, SWAP).unwrap();
    let uri = uri(&file);
    let mut options = options();
    options.search_delay = Duration::from_secs(30);
    let mut client = Client::start_with(options);
    client.open(&uri, SWAP);
    client.diagnostics(&uri, 1);
    let first = swap_search(&mut client, &uri);
    let second = swap_search(&mut client, &uri);
    assert_eq!(client.response(&first), Ok(Value::Null));
    client.notify("$/cancelRequest", json!({"id": second}));
    // RequestCancelled.
    assert_eq!(client.response(&second), Err(-32800));
    client.shutdown();
}

/// A proof search whose request is cancelled stops part way and gives its
/// worker back (SW-4948). With one worker and a search allowed two minutes
/// to look for a thousand proofs, a context request behind the cancelled
/// search is answered at once if the search stopped, and only when it
/// finished otherwise.
#[test]
fn a_cancelled_proof_search_frees_its_worker() {
    let dir = temp_dir("action-cancel-frees");
    let file = dir.join("swap.sw");
    std::fs::write(&file, SWAP).unwrap();
    let uri = uri(&file);
    // A cold library would count in the times below.
    full_cache();
    let mut options = options();
    options.search_workers = 1;
    options.search_wanted = 1000;
    options.search_time = Duration::from_secs(120);
    let peak = options.search_peak.clone();
    let mut client = Client::start_with(options);
    client.open(&uri, SWAP);
    client.diagnostics(&uri, 1);
    let search = swap_search(&mut client, &uri);
    let deadline = Instant::now() + Duration::from_secs(30);
    while peak.load(Ordering::SeqCst) < 1 {
        assert!(Instant::now() < deadline, "the search never ran");
        std::thread::sleep(Duration::from_millis(10));
    }
    std::thread::sleep(Duration::from_millis(500));
    client.notify("$/cancelRequest", json!({"id": search}));
    assert_eq!(client.response(&search), Err(-32800));
    let started = Instant::now();
    let context = client.send(
        "stitchwort/contextAt",
        json!({"textDocument": {"uri": uri}, "position": {"line": 2, "character": 50}}),
    );
    let _ = client.response(&context);
    assert!(
        started.elapsed() < Duration::from_secs(20),
        "the cancelled search kept the worker for {:?}",
        started.elapsed()
    );
    client.shutdown();
}

/// Closing the editor while a proof search runs doesn't wait for the search
/// to reach its time limit (SW-2066): shutdown cancels every pending search.
#[test]
fn shutdown_during_a_proof_search_is_prompt() {
    let dir = temp_dir("action-shutdown");
    let file = dir.join("swap.sw");
    std::fs::write(&file, SWAP).unwrap();
    let uri = uri(&file);
    // A cold library would count in the times below.
    full_cache();
    let mut options = options();
    options.search_workers = 1;
    options.search_wanted = 1000;
    options.search_time = Duration::from_secs(120);
    let peak = options.search_peak.clone();
    let mut client = Client::start_with(options);
    client.open(&uri, SWAP);
    client.diagnostics(&uri, 1);
    let _search = swap_search(&mut client, &uri);
    let deadline = Instant::now() + Duration::from_secs(30);
    while peak.load(Ordering::SeqCst) < 1 {
        assert!(Instant::now() < deadline, "the search never ran");
        std::thread::sleep(Duration::from_millis(10));
    }
    std::thread::sleep(Duration::from_millis(500));
    let started = Instant::now();
    client.shutdown();
    let took = started.elapsed();
    assert!(took < Duration::from_secs(10), "shutdown took {took:?}");
}

/// Opens `SWAP` in a lone file whose shared library cache (the user-level
/// one) is `cache`, starts the search, and waits until it is running (loading
/// the library).
fn start_search_over(name: &str, cache: &Path) -> (Client, String, RequestId, TempPath) {
    let dir = temp_dir(name);
    let file = dir.join("swap.sw");
    std::fs::write(&file, SWAP).unwrap();
    let uri = uri(&file);
    let mut options = options();
    options.search_workers = 1;
    options.search_wanted = 1;
    options.search_time = Duration::from_secs(120);
    let peak = options.search_peak.clone();
    let disk = Disk::with_lone_cache(cache.to_path_buf());
    let mut client = Client::start_on(options, json!({}), disk);
    client.open(&uri, SWAP);
    client.diagnostics(&uri, 1);
    let search = swap_search(&mut client, &uri);
    let deadline = Instant::now() + Duration::from_secs(30);
    while peak.load(Ordering::SeqCst) < 1 {
        assert!(Instant::now() < deadline, "the search never ran");
        std::thread::sleep(Duration::from_millis(10));
    }
    (client, uri, search, dir)
}

/// [`start_search_over`] an empty cache, and into the load, which takes
/// minutes.
fn start_search_in_cold_load(name: &str) -> (Client, String, RequestId, TempPath, TempPath) {
    let cache = temp_dir(&format!("{name}-cache"));
    let (client, uri, search, dir) = start_search_over(name, &cache);
    std::thread::sleep(Duration::from_secs(3));
    (client, uri, search, dir, cache)
}

/// A search cancelled during the first, cold library load gives its worker
/// back at once, rather than after the load: the server, which waits for
/// its workers when it stops, shuts down promptly after the cancel
/// (SW-7158).
#[test]
fn a_search_cancelled_during_a_cold_library_load_frees_its_worker() {
    let (client, _uri, search, _dir, _cache) = start_search_in_cold_load("cold-cancel");
    let mut client = client;
    let started = Instant::now();
    client.notify("$/cancelRequest", json!({"id": search}));
    assert_eq!(client.response(&search), Err(-32800));
    client.shutdown();
    let took = started.elapsed();
    assert!(
        took < Duration::from_secs(10),
        "the cancel and shutdown took {took:?}"
    );
}

/// Shutting down during the first, cold library load of a search doesn't
/// wait for the load (SW-7158).
#[test]
fn shutdown_during_a_search_s_cold_library_load_is_prompt() {
    let (client, _uri, _search, _dir, _cache) = start_search_in_cold_load("cold-shutdown");
    let started = Instant::now();
    client.shutdown();
    let took = started.elapsed();
    assert!(took < Duration::from_secs(10), "shutdown took {took:?}");
}

/// A search after one cancelled during a cold load works: the cancelled
/// load left no half-built session, and no entry the next load trusts
/// wrongly (SW-7158). Cold here is a few files without their entries, as in
/// [`an_edit_during_a_cold_library_load_leaves_the_project_working`]: the
/// cancel is sent when the first of them has been checked, and the next
/// search has the others to check.
#[test]
fn a_search_after_one_cancelled_in_a_cold_load_finds_the_proof() {
    let project = temp_dir("cold-then-search-cache");
    let _ = full_cache();
    use_shared_cache(&project);
    let cache = project.join(".stitchwort/cache");
    let missing = take_out_library_files(&cache.join("check"));
    let (mut client, uri, search, _dir) = start_search_over("cold-then-search", &cache);
    wait_for_the_first(&missing);
    client.notify("$/cancelRequest", json!({"id": search}));
    assert_eq!(client.response(&search), Err(-32800));
    assert!(
        missing.iter().any(|entry| !entry.exists()),
        "the library was loaded before the cancel"
    );
    let again = swap_search(&mut client, &uri);
    let found = client.response(&again).expect("a result");
    client.shutdown();
    assert!(!found.is_null(), "the search found nothing");
    assert!(
        missing.iter().all(|entry| entry.exists()),
        "the second search didn't load the whole library"
    );
}

/// Removes the entries of a few library files that the tests' programs don't
/// use from the check cache folder `check`, so that loading the library has
/// something to check, for seconds: the paths they had.
fn take_out_library_files(check: &Path) -> Vec<PathBuf> {
    let missing: Vec<PathBuf> = library_entries(check)
        .into_iter()
        .filter(|name| {
            ["Abort", "Clock", "Vec"]
                .iter()
                .any(|n| name.contains(&format!("-std.{n}.")))
        })
        .map(|name| check.join(name))
        .collect();
    assert!(missing.len() > 1, "{missing:?}");
    for entry in &missing {
        std::fs::remove_file(entry).unwrap();
    }
    missing
}

/// Waits until the first of the files [`take_out_library_files`] took out has
/// been checked: the load is under way, with others to come.
fn wait_for_the_first(missing: &[PathBuf]) {
    let started = Instant::now();
    while !missing.iter().any(|entry| entry.exists()) {
        assert!(
            started.elapsed() < Duration::from_secs(180),
            "the load ended before it checked any of the missing library files"
        );
        std::thread::sleep(Duration::from_millis(5));
    }
}

/// Searches for several documents run at most `search_workers` at a time.
#[test]
fn proof_searches_are_bounded_by_the_pool() {
    let dir = temp_dir("action-pool");
    let options = {
        let mut o = options();
        o.search_workers = 2;
        o.search_delay = Duration::from_secs(30);
        o
    };
    let peak = options.search_peak.clone();
    let mut client = Client::start_with(options);
    let uris: Vec<String> = (0..4)
        .map(|n| {
            let file = dir.join(format!("swap{n}.sw"));
            std::fs::write(&file, SWAP).unwrap();
            let u = uri(&file);
            client.open(&u, SWAP);
            client.diagnostics(&u, 1);
            u
        })
        .collect();
    let ids: Vec<_> = uris.iter().map(|u| swap_search(&mut client, u)).collect();
    // Two searches start, the other two wait; cancel them all (a real
    // search would take seconds).
    let deadline = Instant::now() + Duration::from_secs(30);
    while peak.load(Ordering::SeqCst) < 2 {
        assert!(Instant::now() < deadline, "two searches never ran");
        std::thread::sleep(Duration::from_millis(10));
    }
    std::thread::sleep(Duration::from_millis(200));
    for id in &ids {
        client.notify("$/cancelRequest", json!({"id": id}));
    }
    for id in &ids {
        assert_eq!(client.response(id), Err(-32800));
    }
    assert_eq!(peak.load(Ordering::SeqCst), 2);
    client.shutdown();
}

/// Opens library file `path` (served as a `stitchwort-std:` document) and
/// asks definition and hover at the first `needle`,
/// `offset` characters in; the answers' texts.
fn ask_in_library(client: &mut Client, path: &str, needle: &str, offset: u32) -> (Value, String) {
    let std_uri = format!("stitchwort-std:{path}");
    let source = stitchwort_elab::std_source(path, 64 << 20).unwrap();
    client.open(&std_uri, &source);
    let (line, text) = source
        .lines()
        .enumerate()
        .find(|(_, l)| l.contains(needle))
        .unwrap_or_else(|| panic!("no line with {needle:?} in {path}"));
    let col = text.find(needle).unwrap() as u32 + offset;
    let definition = client.at("textDocument/definition", &std_uri, line as u32, col);
    let hover = client.at("textDocument/hover", &std_uri, line as u32, col);
    let shown = hover["contents"]["value"]
        .as_str()
        .unwrap_or_default()
        .to_string();
    (definition, shown)
}

/// Field projections on locals navigate inside library files, as in a
/// program's (SW-1114): `s.items`, `o.compare`, `o.eq.decide`.
#[test]
fn projections_on_locals_navigate_in_library_documents() {
    let dir = temp_dir("projections");
    let file = dir.join("proj.sw");
    let text = "import Std (Map, Set)\n\ndef f: Set Nat := Set.empty\n\ndef g: Bool := f == f\n\ndef h: Ordering := compare (Map.empty: Map Nat Nat) Map.empty\n\ntheorem t [auto ord: Ord k] (s: Set k) (key: k):\n    Set.toList (Set.insert s key) = Set.toList (Set.insert s key) :=\n  Std.Eq.trans (Set.toListInsert s key) (Std.Eq.flipped (Set.toListInsert s key))\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    let _ = client.diagnostics(&uri, 1);
    let mut missing: Vec<String> = Vec::new();
    for (path, needle, offset, expect) in [
        ("Set/Spec.sw", "s.items", 0, "s"),
        ("Set/Spec.sw", "s.items", 2, "items"),
        ("Map/Map.sw", "o.compare", 0, "o"),
        ("Map/Map.sw", "o.compare", 2, "compare"),
        ("Map/Map.sw", "o.eq.decide", 0, "o"),
        ("Map/Map.sw", "o.eq.decide", 2, "eq"),
        ("Map/Map.sw", "o.eq.decide", 5, "decide"),
    ] {
        let (definition, shown) = ask_in_library(&mut client, path, needle, offset);
        if definition.is_null() || shown.is_empty() {
            missing.push(format!(
                "{needle}+{offset} ({expect}): {definition} / {shown:?}"
            ));
        }
    }
    assert!(
        missing.is_empty(),
        "no navigation for:\n{}",
        missing.join("\n")
    );
    client.shutdown();
}

/// The names inside a library test (`test "…" := …`) navigate in the
/// library document too, though library tests aren't elaborated on load
/// (SW-1113).
#[test]
fn names_in_library_tests_navigate() {
    let dir = temp_dir("library_tests");
    let file = dir.join("tests.sw");
    let text = "import Std (Set)\n\ndef f: Set Nat := Set.empty\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    assert_eq!(client.diagnostics(&uri, 1), Vec::<Value>::new());
    let (definition, shown) =
        ask_in_library(&mut client, "Set/Set.sw", "Set.remove Set.example 2", 0);
    assert!(
        definition["uri"]
            .as_str()
            .is_some_and(|u| std_rel(u) == "Set/Set.sw"),
        "{definition}"
    );
    assert!(shown.contains("Set.remove"), "{shown}");
    // `Set.example`, further along the same test.
    let (definition, shown) =
        ask_in_library(&mut client, "Set/Set.sw", "Set.remove Set.example 2", 11);
    assert!(definition["uri"].is_string(), "{definition}");
    assert!(shown.contains("Set.example"), "{shown}");
    client.shutdown();
}

/// Run icons (SW-1121, D2513): a lens above each test, one for all of them
/// above the first, and one above `main`, in any file that is open, before
/// it has been checked and while it has errors.
#[test]
fn code_lenses_sit_above_tests_and_main() {
    let uri = "file:///lenses/a.sw";
    let text = "def main (): Unit := ()\n\ntest \"first\" := 1 == 1\n\ntest \"second\" := 2 == 2\n\ndef broken := (\n";
    let mut client = Client::start();
    client.open(uri, text);
    let lenses = client.request(
        "textDocument/codeLens",
        json!({"textDocument": {"uri": uri}}),
    );
    let summary: Vec<(u64, &str, Value)> = lenses
        .as_array()
        .unwrap()
        .iter()
        .map(|l| {
            (
                l["range"]["start"]["line"].as_u64().unwrap(),
                l["command"]["command"].as_str().unwrap(),
                l["command"]["arguments"].clone(),
            )
        })
        .collect();
    assert_eq!(
        summary,
        [
            (2, "stitchwort.runTests", json!([uri])),
            (0, "stitchwort.runMain", json!([uri])),
            (2, "stitchwort.runTest", json!([uri, "first"])),
            (4, "stitchwort.runTest", json!([uri, "second"])),
        ]
    );
    // A library document gets none.
    client.open("stitchwort-std:List/Toolkit.sw", "test \"x\" := 1 == 1\n");
    let none = client.request(
        "textDocument/codeLens",
        json!({"textDocument": {"uri": "stitchwort-std:List/Toolkit.sw"}}),
    );
    assert_eq!(none, json!([]));
    client.shutdown();
}

/// `stitchwort/tests` (SW-1684) lists a file's tests with their namespace and
/// range: from the editor's text when the file is open, from disk when not.
#[test]
fn tests_request_lists_tests_open_or_on_disk() {
    let dir = TempFolder::new("sw-tests-request");
    let on_disk = dir.join("disk.sw");
    std::fs::write(&on_disk, "namespace D\n\ntest \"from disk\" := 1 == 1\n").unwrap();
    let disk_uri = format!("file://{}", on_disk.display());
    let open_uri = format!("file://{}", dir.join("open.sw").display());
    let mut client = Client::start();
    client.open(
        &open_uri,
        "namespace O.P\n\ntest \"a\" := 1 == 1\n\ndef broken := (\n",
    );
    let open = client.request(
        "stitchwort/tests",
        json!({"textDocument": {"uri": open_uri}}),
    );
    assert_eq!(open.as_array().unwrap().len(), 1, "{open}");
    assert_eq!(open[0]["name"], "a");
    assert_eq!(open[0]["namespace"], "O.P");
    assert_eq!(
        open[0]["range"]["start"],
        json!({"line": 2, "character": 0})
    );
    let disk = client.request(
        "stitchwort/tests",
        json!({"textDocument": {"uri": disk_uri}}),
    );
    assert_eq!(disk[0]["name"], "from disk");
    assert_eq!(disk[0]["namespace"], "D");
    let missing = client.request(
        "stitchwort/tests",
        json!({"textDocument": {"uri": "file:///no/such/file.sw"}}),
    );
    assert_eq!(missing, json!([]));
    client.shutdown();
}

/// A file that offers each kind of quick fix the server has for a
/// diagnostic: an import, the missing arms, and the two style rewrites.
const FIXABLE: &str = "namespace Demo\nimport Std (List)\n\n\
    def f (m: Map Nat Nat): Nat := 0\n\n\
    def b: Option Nat -> Nat\n  | Some n => n\n\n\
    theorem addZero: ∀ (n: Nat) => n + 0 = n\n  | Zero => byComputing\n  | Succ k => byComputing\n\n\
    theorem addZero2: (n: Nat) -> n + 0 = n := n => byComputing\n\n\
    def g (xs: List Nat): Nat := xs.lenght\n\n\
    def ask (): {Client} () := ()\n";

/// Every quick fix the server offers for a diagnostic is among the `fixes`
/// of the same diagnostic in `check --index` (D3646: a fix the editor
/// knows but the JSON lacks is a bug), with the same title and edits.
#[test]
fn every_quick_fix_of_the_server_is_in_check_index() {
    let dir = temp_dir("fixes-in-index");
    let file = dir.join("fixable.sw");
    std::fs::write(&file, FIXABLE).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--no-cache", "--index", "-"])
        .arg(&file)
        .output()
        .unwrap();
    let index: Value = serde_json::from_slice(&out.stdout).expect("an index");
    let in_index: Vec<Value> = index["diagnostics"].as_array().unwrap().clone();

    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, FIXABLE);
    let published = client.diagnostics(&uri, 1);
    let mut titles = Vec::new();
    for d in &published {
        let actions = client.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": uri}, "range": d["range"],
                   "context": {"diagnostics": [d]}}),
        );
        // "Allow `lint` on …" is the editor's alone: `check --index` has no
        // such fix.
        let fixes: Vec<Value> = (actions.as_array().into_iter().flatten())
            .filter(|a| a["kind"] == "quickfix" && a.get("edit").is_some())
            .filter(|a| {
                !a["title"]
                    .as_str()
                    .is_some_and(|t| t.starts_with("Allow `"))
            })
            .cloned()
            .collect();
        if fixes.is_empty() {
            continue;
        }
        let code = d["code"].as_str().unwrap();
        let json_fixes = (in_index.iter())
            .find(|j| j["code"] == code && j["range"] == lsp_range(&d["range"]))
            .unwrap_or_else(|| panic!("{code} is not in the index: {in_index:?}"))["fixes"]
            .as_array()
            .unwrap()
            .clone();
        for action in &fixes {
            let title = action["title"].as_str().unwrap();
            let fix = json_fixes
                .iter()
                .find(|f| f["title"] == title)
                .unwrap_or_else(|| panic!("{code}: no `{title}` in {json_fixes:?}"));
            let edits = action["edit"]["documentChanges"][0]["edits"]
                .as_array()
                .or_else(|| action["edit"]["changes"][&uri].as_array())
                .unwrap_or_else(|| panic!("{action}"));
            let lsp_edits: Vec<(Value, Value)> = edits
                .iter()
                .map(|e| (lsp_range(&e["range"]), e["newText"].clone()))
                .collect();
            let json_edits: Vec<(Value, Value)> = (fix["edits"].as_array().unwrap().iter())
                .map(|e| (e["range"].clone(), e["replacement"].clone()))
                .collect();
            assert_eq!(lsp_edits, json_edits, "{code}: {title}");
            titles.push(title.to_string());
        }
    }
    titles.sort();
    assert_eq!(
        titles,
        [
            "Add `import Std (Map)`",
            "Add `import Std.Http (Client)`",
            "Add the missing arm",
            "Move ∀ variables before the colon",
            "Replace with `length`",
            "Write ∀ instead of ->",
        ],
        "{published:?}"
    );
    client.shutdown();
}

/// The code actions for the lint diagnostic `d` in `uri`: (title, kind,
/// isPreferred, the first edit's new text).
fn lint_actions(client: &mut Client, uri: &str, d: &Value) -> Vec<(String, String, bool, String)> {
    let actions = client.request(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": uri}, "range": d["range"],
               "context": {"diagnostics": [d]}}),
    );
    (actions.as_array().into_iter().flatten())
        .map(|a| {
            let edits = a["edit"]["changes"][uri]
                .as_array()
                .cloned()
                .unwrap_or_default();
            (
                a["title"].as_str().unwrap_or_default().to_string(),
                a["kind"].as_str().unwrap_or_default().to_string(),
                a["isPreferred"].as_bool().unwrap_or(false),
                edits.first().map_or(String::new(), |e| {
                    e["newText"].as_str().unwrap_or_default().to_string()
                }),
            )
        })
        .collect()
}

/// A lint at level warning is sent with severity 2 and its fix as the
/// preferred quick fix, with "Allow …" beside it; one at level hint with
/// severity 4 (not 3, which open goals use), and its fix as a
/// `refactor.rewrite` (docs/proposals/lint.md §2.2).
#[test]
fn lints_are_warnings_or_hints_with_their_fixes() {
    let dir = temp_dir("lints");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write(
        "stitchwort.yaml",
        "sources: [src]\nlint:\n  levels:\n    match-lambda: hint\n",
    );
    let text = "namespace Demo\n\n\
                type Op = | Add | Multiply\n\n\
                def evens (xs: List Nat): List Nat :=\n  \
                xs.filterMap (x => match x with | 0 => Some 0 | _ => None)\n\n\
                def costs (ops: List Op): List Nat :=\n  \
                ops.map (op => match op with | Add => 1 | Multiply => 2)\n";
    write("src/demo.sw", text);
    let file = dir.join("src/demo.sw");
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    let published = client.diagnostics(&uri, 1);
    let found: Vec<(&str, i64)> = (published.iter())
        .map(|d| (d["code"].as_str().unwrap(), d["severity"].as_i64().unwrap()))
        .collect();
    assert_eq!(
        found,
        [("L-MATCH-SOME", 2), ("L-MATCH-LAMBDA", 4)],
        "{published:?}"
    );
    let some = lint_actions(&mut client, &uri, &published[0]);
    assert_eq!(
        some,
        [
            (
                "Write `match some |`".to_string(),
                "quickfix".to_string(),
                true,
                "match some | 0 => 0".to_string()
            ),
            (
                "Allow `match-some` on `evens`".to_string(),
                "quickfix".to_string(),
                false,
                "@[allow \"match-some\"]\n".to_string()
            ),
            (
                "Fix all stitchwort lints".to_string(),
                "source.fixAll.stitchwort".to_string(),
                false,
                "match some | 0 => 0".to_string()
            ),
        ]
    );
    let lambda = lint_actions(&mut client, &uri, &published[1]);
    assert_eq!(
        lambda[0],
        (
            "Write `match |`".to_string(),
            "refactor.rewrite".to_string(),
            false,
            "match | Add => 1 | Multiply => 2".to_string()
        )
    );
    client.shutdown();
}

/// `to-set` is a convertible lint, so its fix is a command that runs the
/// trial first (`stitchwort.lintFix`), preferred; `bool-compare`'s is proved
/// equal, so it is offered as a rewrite to check, not preferred
/// (docs/proposals/lint.md §3.2).
#[test]
fn convertible_and_proved_equal_lint_fixes_are_commands() {
    let dir = temp_dir("value-lints");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    let text = "namespace Demo\n\nimport Std (List, Nat, Set, Bool)\n\n\
                def distinct (xs: List Nat): Set Nat := Set.fromList xs\n\n\
                def done (b: Bool): Bool := b == True\n";
    write("src/demo.sw", text);
    let uri = uri(&dir.join("src/demo.sw"));
    let mut client = Client::start();
    client.open(&uri, text);
    let published = client.diagnostics(&uri, 1);
    let found: Vec<(&str, i64)> = (published.iter())
        .map(|d| (d["code"].as_str().unwrap(), d["severity"].as_i64().unwrap()))
        .collect();
    assert_eq!(
        found,
        [("L-TO-SET", 2), ("L-BOOL-COMPARE", 2)],
        "{published:?}"
    );
    let mut command = |d: &Value| {
        let actions = client.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": uri}, "range": d["range"],
                   "context": {"diagnostics": [d]}}),
        );
        let first = actions[0].clone();
        (
            first["title"].as_str().unwrap().to_string(),
            first["kind"].as_str().unwrap().to_string(),
            first["isPreferred"].as_bool().unwrap(),
            first["command"]["command"].as_str().unwrap().to_string(),
            first["command"]["arguments"][0]["edits"][0]["newText"]
                .as_str()
                .unwrap()
                .to_string(),
        )
    };
    assert_eq!(
        command(&published[0]),
        (
            "Write `.toSet` or `.toMap`".to_string(),
            "quickfix".to_string(),
            true,
            "stitchwort.lintFix".to_string(),
            "xs.toSet".to_string()
        )
    );
    assert_eq!(
        command(&published[1]),
        (
            "Drop the comparison with a `Bool` literal (check the result)".to_string(),
            "refactor.rewrite".to_string(),
            false,
            "stitchwort.lintFix".to_string(),
            "b".to_string()
        )
    );
    client.shutdown();
}

/// `unused-pattern` is a hint with a convertible fix, so the editor offers
/// writing `_` as a command that runs the trial first, not preferred
/// (docs/proposals/lint.md §3.2).
#[test]
fn an_unused_pattern_hint_offers_underscore_as_a_command() {
    let dir = temp_dir("unused-pattern");
    use_shared_cache(&dir);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    let text = "namespace Demo\n\nimport Std (Nat, Option)\n\n\
                def f (o: Option Nat): Nat := match o with\n  | Some x => 0\n  | None => 1\n";
    write("src/demo.sw", text);
    let uri = uri(&dir.join("src/demo.sw"));
    let mut client = Client::start();
    client.open(&uri, text);
    let published = client.diagnostics(&uri, 1);
    let found: Vec<(&str, i64)> = (published.iter())
        .map(|d| (d["code"].as_str().unwrap(), d["severity"].as_i64().unwrap()))
        .collect();
    assert_eq!(found, [("L-UNUSED-PATTERN", 4)], "{published:?}");
    let actions = client.request(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": uri}, "range": published[0]["range"],
               "context": {"diagnostics": [published[0]]}}),
    );
    let first = &actions[0];
    assert_eq!(first["title"], "Write `_`");
    assert_eq!(first["kind"], "refactor.rewrite");
    assert_eq!(first["command"]["command"], "stitchwort.lintFix");
    assert_eq!(first["command"]["arguments"][0]["edits"][0]["newText"], "_");
    client.shutdown();
}

/// A file on its own has no project to try a lint's fix on, so the server
/// tries it on the file: the fix that keeps what the file means is the
/// command's answer, and one that would change it is refused with why.
#[test]
fn a_lint_fix_command_on_a_file_on_its_own_is_tried_on_the_file() {
    let dir = temp_dir("unused-pattern-loose");
    let file = dir.join("loose.sw");
    let text = "def f (o: Option Nat): Nat := match o with\n  | Some x => 0\n  | None => 1\n";
    std::fs::write(&file, text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, text);
    let published = client.diagnostics(&uri, 1);
    assert_eq!(published[0]["code"], "L-UNUSED-PATTERN", "{published:?}");
    let actions = client.request(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": uri}, "range": published[0]["range"],
               "context": {"diagnostics": [published[0]]}}),
    );
    let argument = actions[0]["command"]["arguments"][0].clone();
    assert_eq!(argument["edits"][0]["newText"], "_");
    let run = |client: &mut Client, argument: &Value| {
        client.request_or_error(
            "workspace/executeCommand",
            json!({"command": "stitchwort.lintFix", "arguments": [argument]}),
        )
    };
    let reply = run(&mut client, &argument).expect("the fix is applied");
    assert_eq!(reply["changes"][uri.as_str()][0]["newText"], "_", "{reply}");
    // An edit that changes what the file means is refused.
    let mut wrong = argument;
    wrong["edits"][0]["newText"] = json!("0");
    let refused = run(&mut client, &wrong).expect_err("the fix is refused");
    assert!(refused.starts_with("not applied: "), "{refused}");
    client.shutdown();
}

/// Closing the editor while the checker is loading a cold library (a
/// project cache with none of its entries) returns at once, and leaves
/// no temporary file in the cache.
#[test]
fn shutdown_during_a_cold_library_load_is_prompt() {
    let dir = cold_fill_project("cold-library-stop", Slowness::Theorems(1));
    let check = dir.join(".stitchwort/cache/check");
    let client = Client::start_with(Options::new(STACK));
    let base = dir.join("src/Base/Base.sw");
    client.open(&uri(&base), &std::fs::read_to_string(&base).unwrap());
    // Long enough for the checker to be well into the library, which a cold
    // cache makes take half a minute.
    std::thread::sleep(Duration::from_millis(1500));
    let started = Instant::now();
    client.shutdown();
    let took = started.elapsed();
    let temporary: Vec<String> = std::fs::read_dir(&check)
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|name| name.starts_with(".tmp"))
        .collect();
    assert!(temporary.is_empty(), "{temporary:?}");
    // Far less than the load, which takes minutes, and enough for a busy machine.
    assert!(took < Duration::from_secs(30), "shutdown took {took:?}");
}

/// An edit arriving while the checker is loading a cold library doesn't end
/// the load: the edited file's diagnostics come once it has finished. Cold
/// here is a few files without their entries, so that the test takes
/// seconds: the edit is sent when the first of them has been checked.
#[test]
fn an_edit_during_a_cold_library_load_leaves_the_project_working() {
    let dir = fill_project("cold-library-edit", Slowness::Theorems(1));
    let missing = take_out_library_files(&dir.join(".stitchwort/cache/check"));
    let mut client = Client::start_with(Options::new(STACK));
    let broken = dir.join("src/Broken/Broken.sw");
    let text = std::fs::read_to_string(&broken).unwrap();
    client.open(&uri(&broken), &text);
    wait_for_the_first(&missing);
    client.change(&uri(&broken), 2, &format!("{text}\n"));
    assert!(
        missing.iter().any(|entry| !entry.exists()),
        "the library was loaded before the edit"
    );
    // Waited for here, since the diagnostics of a load that ended never come.
    // The rest of the load takes seconds.
    let changed = Instant::now();
    while !missing.iter().all(|entry| entry.exists()) {
        assert!(
            changed.elapsed() < Duration::from_secs(180),
            "the edit ended the load"
        );
        std::thread::sleep(Duration::from_millis(50));
    }
    let diagnostics = client.diagnostics(&uri(&broken), 2);
    assert!(
        diagnostics.iter().any(|d| d["severity"] == 1),
        "{diagnostics:?}"
    );
    client.shutdown();
}

/// [`cold_fill_project`] with the library's entries in its check cache and
/// none of the project's, so that the fill has something to do, without
/// elaborating the library.
fn fill_project(name: &str, slowness: Slowness) -> TempPath {
    let dir = cold_fill_project(name, slowness);
    use_shared_cache(&dir);
    dir
}

/// A project of a few namespaces for the start-up fill's tests, in a new
/// folder with an empty check cache. `Goal` has an open goal and `Broken`
/// an error, so there is something to report; `Slow` has a few theorems
/// ([`Slowness::Theorems`], a fraction of a second each time) or one that
/// takes minutes to check ([`Slowness::Endless`]), which only a stop ends.
fn cold_fill_project(name: &str, slowness: Slowness) -> TempPath {
    let dir = temp_dir(name);
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "sources: [src]\n");
    write(
        "src/Base/Base.sw",
        "namespace Base\n\ndef double (n: Nat): Nat := n + n\n\ntheorem doubleZero: double 0 = 0 := byComputing\n",
    );
    write(
        "src/Mid/Mid.sw",
        "namespace Mid\nimport Base (double)\n\ndef quad (n: Nat): Nat := double (double n)\n\ntheorem quadOne: quad 1 = 4 := byComputing\n",
    );
    write(
        "src/Goal/Goal.sw",
        "namespace Goal\nimport Base (double)\n\ntheorem doubleOne: double 1 = 2 := ?\n",
    );
    write(
        "src/Broken/Broken.sw",
        "namespace Broken\nimport Base (double)\n\ndef wrong: Nat := double \"a\"\n",
    );
    let mut theorems = String::from("namespace Slow\nimport Mid (quad)\n");
    match slowness {
        Slowness::Theorems(slow) => {
            for i in 0..slow {
                theorems.push_str(&format!(
                    "\ntheorem quad{i}: quad {i} = {} := byComputing\n",
                    4 * i
                ));
            }
        }
        Slowness::Endless => theorems.push_str(
            "\ndef quad0: Nat := 0\n\ndef fib: Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | Succ (Succ n) => fib n + fib (Succ n)\n\n\
             theorem fibBig: fib 42 = 267914296 := byComputing\n",
        ),
    }
    write("src/Slow/Slow.sw", &theorems);
    write(
        "src/Top/Top.sw",
        "namespace Top\nimport Mid (quad)\nimport Broken (wrong)\nimport Goal (doubleOne)\nimport Slow (quad0)\n\ndef sixteen: Nat := quad 4\n",
    );
    let check = dir.join(".stitchwort/cache/check");
    std::fs::create_dir_all(&check).unwrap();
    std::fs::write(dir.join(".stitchwort/.gitignore"), "*\n").unwrap();
    dir
}

/// How long the namespace `Slow` of [`cold_fill_project`] takes to check.
enum Slowness {
    Theorems(usize),
    Endless,
}

/// The names of this build's library entries in the check cache folder
/// `check`, sorted.
fn library_entries(check: &Path) -> Vec<String> {
    let ours = format!("{FINGERPRINT}-std.");
    let mut names: Vec<String> = std::fs::read_dir(check)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|name| name.starts_with(&ours))
        .collect();
    names.sort();
    names
}

/// The namespaces with entries in the project's check cache.
fn namespace_entries(dir: &Path) -> Vec<String> {
    let mut units: Vec<String> = std::fs::read_dir(dir.join(".stitchwort/cache/check"))
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter_map(|name| {
            let unit = name.split_once("-ns.")?.1.split_once('-')?.0;
            // Without what the entry records for navigation (`+nav+ty`).
            Some(unit.split('+').next()?.to_string())
        })
        .collect();
    units.sort();
    units
}

/// Opens `Top` in the project at `dir` and waits until every file of it
/// has been published: each file's first diagnostics, by path in the
/// project, then the fills' reports.
fn diagnostics_with_fill(
    dir: &Path,
    workers: usize,
) -> (
    BTreeMap<String, Vec<Value>>,
    Vec<stitchwort_driver::parallel::Fill>,
) {
    let options = Options::new(STACK);
    options
        .settings
        .apply(&json!({ "startupWorkers": workers }));
    let fills = options.fills.clone();
    let mut client = Client::start_with(options);
    let files = [
        "Base/Base.sw",
        "Mid/Mid.sw",
        "Goal/Goal.sw",
        "Broken/Broken.sw",
        "Slow/Slow.sw",
        "Top/Top.sw",
    ];
    let top = dir.join("src/Top/Top.sw");
    client.open(&uri(&top), &std::fs::read_to_string(&top).unwrap());
    let mut found = BTreeMap::new();
    let src = format!("{}/src/", uri(dir));
    while found.len() < files.len() {
        let n = match client.queue.pop_front() {
            Some(n) => n,
            None => match client.receive(WAIT) {
                Ok(Message::Notification(n)) => n,
                Ok(other) => panic!("unexpected {other:?}"),
                Err(_) => panic!("not every file was published: {found:?}"),
            },
        };
        if n.method != "textDocument/publishDiagnostics" {
            continue;
        }
        let Some(file) = n.params["uri"].as_str().and_then(|u| u.strip_prefix(&src)) else {
            continue;
        };
        // Related information names files by their URI, which differs
        // between the two projects' folders.
        let text = n.params["diagnostics"]
            .to_string()
            .replace(&uri(dir), "PROJECT");
        let diagnostics: Vec<Value> = serde_json::from_str(&text).unwrap();
        found.entry(file.to_string()).or_insert(diagnostics);
    }
    client.shutdown();
    // An entry the server couldn't use it would have written again, under
    // another key: then [`full_cache`] no longer checks the library
    // as the server does, and saves these tests nothing.
    assert_eq!(
        library_entries(&dir.join(".stitchwort/cache/check")),
        library_entries(&shared_cache().join("check")),
        "the server checked library files that were in its cache"
    );
    let fills = fills
        .done
        .lock()
        .unwrap()
        .iter()
        .map(|(_, f)| f.clone())
        .collect();
    (found, fills)
}

/// With the start-up fill on, the editor publishes what it publishes
/// without (SW-4760): every file's diagnostics, an error and an open goal
/// among them, while the fill wrote the clean namespaces' entries and the
/// editor replayed them.
#[test]
fn a_startup_fill_gives_the_same_diagnostics() {
    let off = fill_project("fill-off", Slowness::Theorems(3));
    let on = fill_project("fill-on", Slowness::Theorems(3));
    let (without, no_fills) = diagnostics_with_fill(&off, 0);
    let (with, fills) = diagnostics_with_fill(&on, 3);
    assert!(no_fills.is_empty(), "{no_fills:?}");
    assert_eq!(with, without);
    assert!(
        without["Broken/Broken.sw"].len() == 1 && without["Goal/Goal.sw"].len() == 1,
        "{without:?}"
    );
    let [fill] = &fills[..] else {
        panic!("one fill expected: {fills:?}")
    };
    // Base, Mid and Slow; the rest have or use a problem.
    assert!(fill.ran && fill.filled == 3, "{fill:?}");
}

/// Shutting the server down while its start-up fill is checking a
/// namespace stops the fill there (SW-4760): the namespace being checked,
/// and what uses it, get no entry, and the cache holds no half-written
/// file.
#[test]
fn shutdown_during_a_startup_fill_writes_nothing_partial() {
    let dir = fill_project("fill-stop", Slowness::Endless);
    let options = Options::new(STACK);
    options.settings.apply(&json!({ "startupWorkers": 2 }));
    let fills = options.fills.clone();
    let client = Client::start_with(options);
    let base = dir.join("src/Base/Base.sw");
    client.open(&uri(&base), &std::fs::read_to_string(&base).unwrap());
    // `Slow` is started once `Mid` has its entry, and takes minutes: however
    // late the shutdown comes, the fill is still in it.
    let deadline = Instant::now() + WAIT;
    while !namespace_entries(&dir).contains(&"Mid".to_string()) {
        assert!(Instant::now() < deadline, "the fill never wrote Mid");
        std::thread::sleep(Duration::from_millis(5));
    }
    client.shutdown();
    let written = namespace_entries(&dir);
    assert!(
        !written.contains(&"Slow".to_string()) && !written.contains(&"Top".to_string()),
        "{written:?}"
    );
    let temporary: Vec<String> = std::fs::read_dir(dir.join(".stitchwort/cache/check"))
        .unwrap()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|name| name.starts_with(".tmp"))
        .collect();
    assert!(temporary.is_empty(), "{temporary:?}");
    let done = fills.done.lock().unwrap();
    assert!(
        matches!(&done[..], [(_, fill)] if fill.left > 0),
        "{done:?}"
    );
    drop(done);
}

/// A `let` that takes about 17 million steps in each way its declaration is
/// checked, and what it uses.
const COUNT: &str = "def count: Nat → Nat → Nat\n  | Zero, sum => sum\n  \
                     | Succ n, sum => count n (sum + 1)\n\n";
const BUSY: &str = "  let a := (byComputing: count 900000 0 = 900000)\n";

/// What is published for `uri` until the check of its text at `version` is
/// announced as done: each version, with the diagnostics.
fn published_until_checked(
    client: &mut Client,
    uri: &str,
    version: i32,
) -> Vec<(Option<i64>, Vec<Value>)> {
    let mut found = Vec::new();
    loop {
        let n = match client.queue.pop_front() {
            Some(n) => n,
            None => match client.conn.receiver.recv_timeout(WAIT) {
                Ok(Message::Notification(n)) => n,
                other => panic!("unexpected {other:?}"),
            },
        };
        if n.method == "textDocument/publishDiagnostics" && n.params["uri"] == uri {
            let diagnostics = n.params["diagnostics"].as_array().unwrap().clone();
            found.push((n.params["version"].as_i64(), diagnostics));
        }
        if n.method == "stitchwort/checked" && n.params["versions"][uri] == version {
            return found;
        }
    }
}

fn is_provisional(d: &Value) -> bool {
    d["data"]["provisional"] == true
}

/// While a declaration that met an error is tried in other ways, the error
/// is shown as a warning that says so. An edit takes it back, and it comes
/// again where the new text has it; then the check's own error stands in its
/// place, once (SW-8395).
#[test]
fn an_error_held_back_is_shown_until_an_edit_or_the_answer() {
    let dir = temp_dir("held");
    use_shared_cache(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    let text = |before: &str, busy: usize| {
        format!(
            "namespace Held\n\nimport Std (Eq, List, Nat)\n\n{before}{COUNT}\
             def bad (xs: List Nat): List Nat :=\n{}  xs.map (x => True)\n",
            BUSY.repeat(busy)
        )
    };
    let file = dir.join("src/Held.sw");
    std::fs::write(&file, text("", 8)).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, &text("", 8));
    let first = client.diagnostics(&uri, 1);
    let [shown] = &first[..] else {
        panic!("{first:?}")
    };
    assert!(is_provisional(shown), "{shown}");
    assert_eq!(shown["severity"], 2, "{shown}");
    assert_eq!(shown["code"], "E-TYPE-MISMATCH", "{shown}");
    assert_eq!(shown["range"]["start"]["line"], 17, "{shown}");

    client.change(&uri, 2, &text("def one: Nat := 1\n\n", 3));
    let after = published_until_checked(&mut client, &uri, 2);
    let (last, before) = after.split_last().expect("answers");
    let old = before.iter().filter(|(version, _)| *version != Some(2));
    assert!(old.clone().count() > 0, "nothing took it back: {after:?}");
    for (_, diagnostics) in old {
        assert_eq!(diagnostics, &Vec::<Value>::new(), "{after:?}");
    }
    let again: Vec<&Value> = before.iter().flat_map(|(_, d)| d).collect();
    assert_eq!(again.len(), 1, "{after:?}");
    assert!(is_provisional(again[0]), "{after:?}");
    assert_eq!(again[0]["range"]["start"]["line"], 14, "{after:?}");
    let errors = errors_json(&last.1);
    assert_eq!(errors.len(), 1, "{after:?}");
    assert_eq!(errors[0]["range"], again[0]["range"], "{after:?}");
    assert!(!last.1.iter().any(is_provisional), "{after:?}");
    client.shutdown();
}

/// A declaration accepted after an error it was shown with leaves nothing
/// of it behind (SW-8395).
#[test]
fn an_error_held_back_goes_when_its_declaration_is_accepted() {
    let dir = temp_dir("held-accepted");
    let file = dir.join("back.sw");
    let text = format!(
        "import Std (Eq, Nat)\n\n{COUNT}\
         ability Src (t: Type) where\n  next: () → {{Src t}} t\n\n\
         def Ph (u: Type) (n: Nat): Prop := n = n\n\n\
         theorem ph ∀ (p: () → {{Src t}} a) (n: Nat): Ph t n := byComputing\n\n\
         def natSrc(): {{Src Nat}} Nat := Src.next()\n\n\
         theorem anotherWay: Ph Bool 0 :=\n{}  ph natSrc 0\n",
        BUSY.repeat(6)
    );
    std::fs::write(&file, &text).unwrap();
    let uri = uri(&file);
    let mut client = Client::start();
    client.open(&uri, &text);
    let all = published_until_checked(&mut client, &uri, 1);
    assert!(all.len() >= 2, "{all:?}");
    assert_eq!(all[0].1.len(), 1, "{all:?}");
    assert!(is_provisional(&all[0].1[0]), "{all:?}");
    for (_, diagnostics) in &all[1..] {
        assert!(!diagnostics.iter().any(is_provisional), "{all:?}");
        assert!(errors_json(diagnostics).is_empty(), "{all:?}");
    }
    client.shutdown();
}
