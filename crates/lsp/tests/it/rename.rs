//! Rename in the server (SW-2629): `prepareRename`, `rename`, and renaming
//! anyway, asked of the server without threads over a two-file project in
//! memory, as the playground's editor runs it.

use std::sync::Arc;

use serde_json::{Value, json};
use stitchwort_lsp::{Inline, MemoryProject, Options};

use crate::common;

use crate::common::STACK;
const SHOP_URI: &str = "file:///memory/proj/src/shop.sw";
const REPORT_URI: &str = "file:///memory/proj/src/report.sw";

const SHOP: &str = "\
namespace Shop

def limit: Nat := 100

def cap (n: Nat): Nat := n + limit

def count (xs: List Nat): Nat := xs.length
";

const REPORT: &str = "\
namespace Shop.Report

import Shop (cap)

def report: Nat := cap 3
";

fn big_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

/// The position of the `nth` `word` in `text`, as LSP's (UTF-16 columns).
fn at(text: &str, word: &str, nth: usize) -> Value {
    let start = text.match_indices(word).nth(nth).expect("the word").0;
    let line = text[..start].matches('\n').count();
    let column = text[text[..start].rfind('\n').map_or(0, |i| i + 1)..start]
        .encode_utf16()
        .count();
    json!({ "line": line, "character": column })
}

struct Client {
    server: Inline,
    next_id: u64,
    seen: Vec<Value>,
}

impl Client {
    /// A server with `src/shop.sw` open, checked through.
    fn start(capabilities: Value) -> Client {
        Client::start_with(
            capabilities,
            [
                ("src/shop.sw".to_string(), SHOP.to_string()),
                ("src/report.sw".to_string(), REPORT.to_string()),
            ]
            .into(),
        )
    }

    /// A server with `src/shop.sw` open over `files`.
    fn start_with(
        capabilities: Value,
        files: std::collections::BTreeMap<String, String>,
    ) -> Client {
        let text = files["src/shop.sw"].clone();
        let memory = common::cached_memory(STACK);
        memory.add(MemoryProject {
            root: "/memory/proj".into(),
            sources: vec!["src".into()],
            files: Arc::new(files),
        });
        let mut c = Client {
            server: Inline::new(Options::new(STACK), memory).unwrap(),
            next_id: 1,
            seen: Vec::new(),
        };
        c.call("initialize", json!({ "capabilities": capabilities }));
        c.notify("initialized", json!({}));
        c.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": SHOP_URI, "languageId": "stitchwort", "version": 1, "text": text}}),
        );
        c.settle();
        c
    }

    fn take(&mut self, messages: Vec<String>) {
        for m in messages {
            self.seen.push(serde_json::from_str(&m).unwrap());
        }
    }

    fn settle(&mut self) {
        loop {
            let (out, more) = self.server.tick();
            self.take(out);
            if !more {
                break;
            }
        }
    }

    fn notify(&mut self, method: &str, params: Value) {
        let message = json!({"jsonrpc": "2.0", "method": method, "params": params});
        let out = self.server.receive(&message.to_string());
        self.take(out);
    }

    /// The response to a request: the whole message, `result` or `error`.
    /// The checker answers a rename on its next tick.
    fn call(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let message = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params});
        let out = self.server.receive(&message.to_string());
        self.take(out);
        loop {
            if let Some(response) = self
                .seen
                .iter()
                .find(|m| m["id"] == id && m.get("method").is_none())
            {
                return response.clone();
            }
            let (out, more) = self.server.tick();
            self.take(out);
            assert!(
                more || self.seen.iter().any(|m| m["id"] == id),
                "no answer to {method}"
            );
        }
    }

    fn prepare(&mut self, uri: &str, position: Value) -> Value {
        self.call(
            "textDocument/prepareRename",
            json!({"textDocument": {"uri": uri}, "position": position}),
        )
    }

    fn rename(&mut self, uri: &str, position: Value, new_name: &str) -> Value {
        self.call(
            "textDocument/rename",
            json!({"textDocument": {"uri": uri}, "position": position, "newName": new_name}),
        )
    }

    /// The diagnostics last published for `uri`.
    fn diagnostics(&self, uri: &str) -> Vec<Value> {
        let published = (self.seen.iter().rev())
            .find(|m| m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri)
            .unwrap_or_else(|| panic!("nothing published for {uri}"));
        published["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .clone()
    }
}

/// `text` with the LSP `edits` applied.
fn applied(text: &str, edits: &Value) -> String {
    let offset = |p: &Value| {
        let line = p["line"].as_u64().unwrap() as usize;
        let character = p["character"].as_u64().unwrap() as usize;
        let start: usize = text.split_inclusive('\n').take(line).map(str::len).sum();
        start + character
    };
    let mut edits: Vec<(usize, usize, String)> = (edits.as_array().unwrap().iter())
        .map(|e| {
            (
                offset(&e["range"]["start"]),
                offset(&e["range"]["end"]),
                e["newText"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    edits.sort();
    let mut out = text.to_string();
    for (from, to, new) in edits.into_iter().rev() {
        out.replace_range(from..to, &new);
    }
    out
}

#[test]
fn prepare_rename_gives_the_name_under_the_cursor_and_refuses_the_library() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        // A use of the parameter `n`: the range is the name itself.
        let use_of_n = at(SHOP, "n +", 0);
        let reply = c.prepare(SHOP_URI, use_of_n.clone());
        let result = &reply["result"];
        assert_eq!(result["placeholder"], "n", "{reply}");
        assert_eq!(result["range"]["start"], use_of_n);
        assert_eq!(
            result["range"]["end"]["character"],
            use_of_n["character"].as_u64().unwrap() + 1
        );

        // The library's `length`: refused, in words.
        let reply = c.prepare(SHOP_URI, at(SHOP, "length", 0));
        let message = reply["error"]["message"]
            .as_str()
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(message.contains("standard library"), "{message}");

        // Nothing renamable under the cursor.
        let reply = c.prepare(SHOP_URI, at(SHOP, "100", 0));
        assert!(
            reply["error"]["message"]
                .as_str()
                .unwrap()
                .contains("no name to rename"),
            "{reply}"
        );
    });
}

#[test]
fn a_clean_rename_edits_every_file_that_uses_the_name() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        let reply = c.rename(SHOP_URI, at(SHOP, "cap", 0), "limited");
        let changes = &reply["result"]["changes"];
        assert!(changes.is_object(), "{reply}");
        assert_eq!(changes.as_object().unwrap().len(), 2, "{changes}");
        assert_eq!(
            applied(SHOP, &changes[SHOP_URI]),
            SHOP.replace("def cap", "def limited")
        );
        assert_eq!(
            applied(REPORT, &changes[REPORT_URI]),
            REPORT.replace("cap", "limited")
        );
        // Asked from a use in the other file, the same edits.
        let mut c = Client::start(json!({}));
        let again = c.rename(REPORT_URI, at(REPORT, "cap", 1), "limited");
        assert_eq!(&again["result"]["changes"], changes, "{again}");
    });
}

#[test]
fn a_client_that_takes_document_changes_gets_them() {
    big_stack(|| {
        let mut c =
            Client::start(json!({"workspace": {"workspaceEdit": {"documentChanges": true}}}));
        let reply = c.rename(SHOP_URI, at(SHOP, "cap", 0), "limited");
        let changes = reply["result"]["documentChanges"]
            .as_array()
            .unwrap_or_else(|| panic!("{reply}"));
        assert_eq!(changes.len(), 2);
        let shop = changes
            .iter()
            .find(|c| c["textDocument"]["uri"] == SHOP_URI)
            .unwrap();
        assert_eq!(shop["textDocument"]["version"], 1);
        let report = changes
            .iter()
            .find(|c| c["textDocument"]["uri"] == REPORT_URI)
            .unwrap();
        assert!(report["textDocument"]["version"].is_null());
    });
}

/// The `$/progress` values the server sent for `token`, as (kind, text).
fn progress_for(c: &Client, token: &Value) -> Vec<(String, String)> {
    (c.seen.iter())
        .filter(|m| m["method"] == "$/progress" && &m["params"]["token"] == token)
        .map(|m| {
            let v = &m["params"]["value"];
            let text = |k: &str| v[k].as_str().unwrap_or_default().to_string();
            (
                text("kind"),
                format!("{} {}", text("title"), text("message")),
            )
        })
        .collect()
}

/// A rename's trial check is the slow part, so the person is shown it: a
/// begin naming the rename and the files, and an end when it is answered,
/// refused or not (SW-2645).
#[test]
fn a_rename_reports_progress_to_a_client_that_shows_it() {
    big_stack(|| {
        let mut c = Client::start(json!({"window": {"workDoneProgress": true}}));
        let reply = c.rename(SHOP_URI, at(SHOP, "cap", 0), "limited");
        assert!(reply["result"]["changes"].is_object(), "{reply}");
        let create = (c.seen.iter())
            .find(|m| m["method"] == "window/workDoneProgress/create")
            .unwrap_or_else(|| panic!("no create: {:?}", c.seen));
        let token = create["params"]["token"].clone();
        let progress = progress_for(&c, &token);
        assert_eq!(progress.len(), 2, "{progress:?}");
        assert_eq!(progress[0].0, "begin");
        assert!(
            progress[0].1.starts_with("Renaming `cap`") && progress[0].1.contains("2 files"),
            "{progress:?}"
        );
        assert_eq!(progress[1].0, "end");

        // A refused rename ends it too.
        c.settle();
        let before = c.seen.len();
        let reply = c.rename(SHOP_URI, at(SHOP, "n:", 0), "limit");
        assert!(reply["error"].is_object(), "{reply}");
        let create = (c.seen[before..].iter())
            .find(|m| m["method"] == "window/workDoneProgress/create")
            .unwrap_or_else(|| panic!("no create: {:?}", &c.seen[before..]));
        let progress = progress_for(&c, &create["params"]["token"]);
        let kinds: Vec<&str> = progress.iter().map(|(k, _)| k.as_str()).collect();
        assert_eq!(kinds, ["begin", "end"], "{progress:?}");
    });
}

/// The token the client gave in the request is the one used: nothing is
/// created.
#[test]
fn a_rename_reports_progress_under_the_clients_own_token() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        let reply = c.call(
            "textDocument/rename",
            json!({"textDocument": {"uri": SHOP_URI}, "position": at(SHOP, "cap", 0),
                   "newName": "limited", "workDoneToken": "mine"}),
        );
        assert!(reply["result"]["changes"].is_object(), "{reply}");
        let progress = progress_for(&c, &json!("mine"));
        let kinds: Vec<&str> = progress.iter().map(|(k, _)| k.as_str()).collect();
        assert_eq!(kinds, ["begin", "end"], "{progress:?}");
        assert!(
            (c.seen.iter()).all(|m| m["method"] != "window/workDoneProgress/create"),
            "{:?}",
            c.seen
        );
    });
}

#[test]
fn a_client_that_shows_no_progress_gets_none() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        c.rename(SHOP_URI, at(SHOP, "cap", 0), "limited");
        assert!((c.seen.iter()).all(|m| m["method"] != "$/progress"));
    });
}

#[test]
fn a_capture_is_refused_with_the_problems_listed() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        // `n` renamed to `limit`: the use of the global `limit` in `cap`
        // would mean the parameter.
        let reply = c.rename(SHOP_URI, at(SHOP, "n:", 0), "limit");
        let error = &reply["error"];
        let message = error["message"]
            .as_str()
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(
            message.starts_with("Can't rename `n` to `limit`"),
            "{message}"
        );
        assert!(
            message.contains("it would change what `cap` means (src/shop.sw, line 5)"),
            "{message}"
        );
        assert!(message.contains("Rename anyway"), "{message}");
        assert!(message.lines().count() <= 9, "{message}");
        assert_eq!(error["data"], json!({"renameAnyway": true}));
        // Nothing changed: the same rename of another name is clean.
        c.settle();
        let reply = c.rename(SHOP_URI, at(SHOP, "n:", 0), "m");
        assert!(reply["result"]["changes"].is_object(), "{reply}");
    });
}

#[test]
fn renaming_anyway_applies_the_edit_and_warns_where_the_meaning_changed() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        let reply = c.rename(SHOP_URI, at(SHOP, "n:", 0), "limit");
        assert!(reply["error"].is_object(), "{reply}");
        let reply = c.call(
            "workspace/executeCommand",
            json!({"command": "stitchwort.renameAnyway", "arguments": []}),
        );
        let edit = &reply["result"]["changes"];
        assert!(edit.is_object(), "{reply}");
        let renamed = applied(SHOP, &edit[SHOP_URI]);
        assert_eq!(
            renamed,
            SHOP.replace("(n: Nat): Nat := n +", "(limit: Nat): Nat := limit +")
        );
        // The warning is on `cap` before the client has applied anything,
        // and on `report`, which uses it.
        let warned = |c: &Client, uri: &str| {
            (c.diagnostics(uri).into_iter())
                .filter(|d| d["message"] == "meaning changed by rename: check this")
                .collect::<Vec<_>>()
        };
        let on_cap = warned(&c, SHOP_URI);
        assert_eq!(on_cap.len(), 1, "{:?}", c.diagnostics(SHOP_URI));
        assert_eq!(on_cap[0]["severity"], 2);
        assert_eq!(on_cap[0]["range"]["start"], at(&renamed, "cap", 0));
        assert_eq!(warned(&c, REPORT_URI).len(), 1);

        // The client applies the edit: the warnings stay.
        c.notify(
            "textDocument/didChange",
            json!({"textDocument": {"uri": SHOP_URI, "version": 2}, "contentChanges": [{"text": renamed}]}),
        );
        c.settle();
        assert_eq!(
            warned(&c, SHOP_URI).len(),
            1,
            "{:?}",
            c.diagnostics(SHOP_URI)
        );

        // Edited further, they go.
        c.notify(
            "textDocument/didChange",
            json!({"textDocument": {"uri": SHOP_URI, "version": 3}, "contentChanges": [{"text": format!("{renamed}\n")}]}),
        );
        c.settle();
        assert_eq!(warned(&c, SHOP_URI).len(), 0);

        // The command has nothing left to apply.
        let again = c.call(
            "workspace/executeCommand",
            json!({"command": "stitchwort.renameAnyway"}),
        );
        assert!(again["error"].is_object(), "{again}");
    });
}

#[test]
fn a_client_that_can_show_buttons_is_offered_rename_anyway_and_applies_it() {
    big_stack(|| {
        let mut c = Client::start(json!({"window": {"showMessage": {}}}));
        let reply = c.rename(SHOP_URI, at(SHOP, "n:", 0), "limit");
        assert!(reply["error"].is_object(), "{reply}");
        let ask = c
            .seen
            .iter()
            .find(|m| m["method"] == "window/showMessageRequest")
            .unwrap_or_else(|| panic!("no message offered"))
            .clone();
        assert_eq!(
            ask["params"]["actions"],
            json!([{"title": "Rename anyway"}])
        );
        let before = c.seen.len();
        let answer =
            json!({"jsonrpc": "2.0", "id": ask["id"], "result": {"title": "Rename anyway"}});
        let out = c.server.receive(&answer.to_string());
        c.take(out);
        c.settle();
        let apply = c.seen[before..]
            .iter()
            .find(|m| m["method"] == "workspace/applyEdit")
            .unwrap_or_else(|| panic!("no edit asked for: {:?}", &c.seen[before..]));
        assert!(apply["params"]["edit"]["changes"][SHOP_URI].is_array());
    });
}

/// A name an or-pattern binds in each alternative (`| Inl same | Inr same`,
/// possibly at a different type in each) is one name for a rename: from a
/// use or from any binding, every binding and every use is edited
/// (SW-4250, D3694).
#[test]
fn rename_of_an_or_pattern_name_renames_every_binding_and_use() {
    big_stack(|| {
        for (use_of, name, bindings) in common::or_names() {
            let (line, character) = common::use_at(use_of, name);
            let mut wanted = bindings.clone();
            wanted.push((line, character));
            wanted.sort();
            for from in std::iter::once((line, character)).chain(bindings) {
                // A rename's edit is taken as the program's text: one
                // server for each.
                let mut c = Client::start_with(
                    json!({}),
                    [("src/shop.sw".to_string(), common::OR_BINDING.to_string())].into(),
                );
                let reply = c.rename(
                    SHOP_URI,
                    json!({"line": from.0, "character": from.1}),
                    "renamed",
                );
                let edits = reply["result"]["changes"][SHOP_URI]
                    .as_array()
                    .unwrap_or_else(|| panic!("{name} from {from:?}: {reply}"));
                let mut got: Vec<(u64, u64)> = edits
                    .iter()
                    .map(|e| {
                        let at = &e["range"]["start"];
                        (
                            at["line"].as_u64().unwrap(),
                            at["character"].as_u64().unwrap(),
                        )
                    })
                    .collect();
                got.sort();
                assert_eq!(got, wanted, "{name} from {from:?}: {reply}");
            }
        }
    });
}

/// A local binder is renamed with its uses and nothing else: a comprehension
/// generator's, a plain lambda's, and one used inside a later generator's
/// source (SW-5100).
#[test]
fn rename_of_a_comprehension_binder_or_a_lambda_parameter_edits_it_and_its_uses() {
    const LOCALS: &str = "\
namespace Shop

def bump (xs: List Nat): List Nat := [for x in xs, some y in [x, x + 1] => x + y]

def twice (xs: List Nat): List Nat := xs.map (x => x + x)

def x: Nat := 1
";
    big_stack(|| {
        // (word to rename from, which occurrence, text after renaming)
        let cases = [
            (
                "x in xs",
                "[for z in xs, some y in [z, z + 1] => z + y]",
                "xs.map (x => x + x)",
            ),
            (
                "x => x + x",
                "[for x in xs, some y in [x, x + 1] => x + y]",
                "xs.map (z => z + z)",
            ),
        ];
        for (from, bump, twice) in cases {
            let mut c = Client::start_with(
                json!({}),
                [("src/shop.sw".to_string(), LOCALS.to_string())].into(),
            );
            let reply = c.rename(SHOP_URI, at(LOCALS, from, 0), "z");
            let edits = &reply["result"]["changes"][SHOP_URI];
            assert!(edits.is_array(), "{from}: {reply}");
            let text = applied(LOCALS, edits);
            assert!(text.contains(bump), "{from}: {text}");
            assert!(text.contains(twice), "{from}: {text}");
            assert!(text.contains("def x: Nat := 1"), "{from}: {text}");
        }
    });
}

/// `stitchwort.lintFix`, the command a convertible or proved-equal lint's
/// code action runs (docs/proposals/lint.md §3.2): the trial passes, so
/// the answer is the edit, for a client that doesn't take
/// `workspace/applyEdit`; an edit that would change what `cap` means is
/// not applied, and the project is as it was.
#[test]
fn a_lint_fix_command_applies_the_edit_only_if_its_trial_passes() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        let fix = |c: &mut Client, new_text: &str| {
            let start = at(SHOP, "n + limit", 0);
            let end = json!({"line": start["line"], "character": start["character"].as_u64().unwrap() + 9});
            let range = [
                start["line"].clone(),
                start["character"].clone(),
                end["line"].clone(),
                end["character"].clone(),
            ];
            c.call(
                "workspace/executeCommand",
                json!({"command": "stitchwort.lintFix", "arguments": [{
                    "uri": SHOP_URI,
                    "code": "L-MATCH-LAMBDA",
                    "edits": [{"range": range, "newText": new_text}],
                }]}),
            )
        };
        let reply = fix(&mut c, "limit + n");
        let message = reply["error"]["message"]
            .as_str()
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(
            message.starts_with(
                "not applied: the fix of `match-lambda` would change what `cap` means"
            ),
            "{message}"
        );
        let reply = fix(&mut c, "n + (limit)");
        let edit = &reply["result"]["changes"][SHOP_URI];
        assert!(edit.is_array(), "{reply}");
        assert_eq!(
            applied(SHOP, edit),
            SHOP.replace("n + limit", "n + (limit)")
        );
    });
}

/// SW-5600: an edit sent just after a rename or a lint's fix, before the
/// checker begins the job, stops it: the edits it would answer are for a
/// text the client has moved on from. Asked again, it is done. The file on
/// its own is checked in a session made for the fix, which an edit stops
/// too.
#[test]
fn an_edit_sent_before_a_job_begins_stops_it() {
    const MODIFIED: i64 = -32801;
    const LONE: &str = "file:///memory/alone/Lone.sw";
    const LONE_TEXT: &str = "def limit: Nat := 100\n\ndef cap (n: Nat): Nat := n + limit\n";
    big_stack(|| {
        let fix = |uri: &str, text: &str| {
            let start = at(text, "n + limit", 0);
            let end = json!({"line": start["line"], "character": start["character"].as_u64().unwrap() + 9});
            let range = [
                &start["line"],
                &start["character"],
                &end["line"],
                &end["character"],
            ];
            json!({"command": "stitchwort.lintFix", "arguments": [{
                "uri": uri,
                "code": "L-MATCH-LAMBDA",
                "edits": [{"range": range, "newText": "n + (limit)"}],
            }]})
        };
        let rename = json!({"textDocument": {"uri": SHOP_URI},
            "position": at(SHOP, "cap", 0), "newName": "limited"});
        for (uri, text, method, params, code) in [
            (SHOP_URI, SHOP, "textDocument/rename", rename, MODIFIED),
            (
                SHOP_URI,
                SHOP,
                "workspace/executeCommand",
                fix(SHOP_URI, SHOP),
                -32803,
            ),
            (
                LONE,
                LONE_TEXT,
                "workspace/executeCommand",
                fix(LONE, LONE_TEXT),
                -32803,
            ),
        ] {
            let mut c = Client::start(json!({}));
            if uri == LONE {
                c.notify(
                    "textDocument/didOpen",
                    json!({"textDocument": {"uri": LONE, "languageId": "stitchwort", "version": 1, "text": text}}),
                );
                c.settle();
            }
            let request = json!({"jsonrpc": "2.0", "id": 100, "method": method, "params": params});
            let edited = format!("{text}\n-- edited\n");
            // Both are waiting when the checker next looks.
            let out = c.server.receive(&request.to_string());
            c.take(out);
            c.notify(
                "textDocument/didChange",
                json!({"textDocument": {"uri": uri, "version": 2},
                       "contentChanges": [{"text": edited}]}),
            );
            c.settle();
            let reply = (c.seen.iter())
                .find(|m| m["id"] == 100)
                .unwrap_or_else(|| panic!("no answer to {method}"));
            assert_eq!(reply["error"]["code"], code, "{uri}: {reply}");
            let again = c.call(method, params);
            assert!(again["result"]["changes"].is_object(), "{uri}: {again}");
        }
    });
}

#[test]
fn a_function_takes_an_uppercase_name_and_a_local_one_only_anyway() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        // A function, in either case: no case rule of rename's own.
        let reply = c.rename(SHOP_URI, at(SHOP, "count", 0), "Count");
        let edit = &reply["result"]["changes"];
        assert!(edit.is_object(), "{reply}");
        assert_eq!(
            applied(SHOP, &edit[SHOP_URI]),
            SHOP.replace("def count", "def Count")
        );
        c.settle();

        // A local named like a constructor can't be a binder: refused, but
        // with the button, and applied by it.
        let reply = c.rename(SHOP_URI, at(SHOP, "n:", 0), "Size");
        let error = &reply["error"];
        let message = error["message"]
            .as_str()
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(message.contains("constructor"), "{message}");
        assert_eq!(error["data"], json!({"renameAnyway": true}));
        let reply = c.call(
            "workspace/executeCommand",
            json!({"command": "stitchwort.renameAnyway", "arguments": []}),
        );
        let edit = &reply["result"]["changes"];
        assert!(edit.is_object(), "{reply}");
        assert_eq!(
            applied(SHOP, &edit[SHOP_URI]),
            SHOP.replace("(n: Nat): Nat := n +", "(Size: Nat): Nat := Size +")
        );
    });
}

#[test]
fn a_name_that_is_not_one_identifier_is_refused_without_the_button() {
    big_stack(|| {
        let mut c = Client::start(json!({}));
        let reply = c.rename(SHOP_URI, at(SHOP, "count", 0), "two words");
        let error = &reply["error"];
        assert!(error["message"].is_string(), "{reply}");
        assert!(error["data"].is_null(), "{reply}");
    });
}

/// Data types, a record, a constructor and an ability (SW-5349).
const SHAPES: &str = "\
namespace Shop

type Shape =
  | Circle (radius: Nat)
  | Square (side: Nat)

type Pt = { x: Nat, y: Nat }

def area: Shape -> Nat
  | Circle r => 3 * r * r
  | Square s => s * s

def mk (x: Nat): Pt := { x, y = 2 }

ability Ask where
  ask: () -> {Ask} Nat

def twice(): {Ask} Nat := ask() + ask()
";

const DRAWING: &str = "\
namespace Shop.Report

import Shop (Shape, Circle, area)

def unit: Nat := area (Circle 1)
";

fn shapes(capabilities: Value) -> Client {
    Client::start_with(
        capabilities,
        [
            ("src/shop.sw".to_string(), SHAPES.to_string()),
            ("src/report.sw".to_string(), DRAWING.to_string()),
        ]
        .into(),
    )
}

/// A type, a constructor, a field and an operation, renamed from the
/// editor: every hash is kept through the names put back while hashing,
/// so the rename is clean.
#[test]
fn types_constructors_fields_and_operations_are_renamed() {
    big_stack(|| {
        let cases = [
            (
                at(SHAPES, "Shape", 0),
                "Form",
                "def area: Form -> Nat",
                "import Shop (Form, Circle",
            ),
            (
                at(SHAPES, "Circle", 0),
                "Disc",
                "  | Disc r => 3 * r * r",
                "area (Disc 1)",
            ),
            (
                at(SHAPES, "x:", 0),
                "across",
                "{ across = x, y = 2 }",
                "area (Circle 1)",
            ),
            (
                at(SHAPES, "ask", 0),
                "query",
                "query() + query()",
                "area (Circle 1)",
            ),
        ];
        for (position, new, in_shop, in_report) in cases {
            let mut c = shapes(json!({}));
            let reply = c.rename(SHOP_URI, position, new);
            let changes = &reply["result"]["changes"];
            assert!(changes.is_object(), "{new}: {reply}");
            let shop = applied(SHAPES, &changes[SHOP_URI]);
            assert!(shop.contains(in_shop), "{new}: {shop}");
            let report = match changes.get(REPORT_URI) {
                Some(edits) => applied(DRAWING, edits),
                None => DRAWING.to_string(),
            };
            assert!(report.contains(in_report), "{new}: {report}");
        }
    });
}

/// A field's name must start in lower case: an uppercase one is refused
/// with the rule, and "rename anyway" writes it.
#[test]
fn a_field_named_in_uppercase_is_refused_and_can_be_renamed_anyway() {
    big_stack(|| {
        let mut c = shapes(json!({}));
        let reply = c.rename(SHOP_URI, at(SHAPES, "x:", 0), "Across");
        let message = reply["error"]["message"]
            .as_str()
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(
            message.contains("a field's name starts with a lowercase one"),
            "{message}"
        );
        assert_eq!(reply["error"]["data"], json!({"renameAnyway": true}));
        let reply = c.call(
            "workspace/executeCommand",
            json!({"command": "stitchwort.renameAnyway", "arguments": []}),
        );
        let edits = &reply["result"]["changes"][SHOP_URI];
        assert!(
            applied(SHAPES, edits).contains("type Pt = { Across: Nat, y: Nat }"),
            "{reply}"
        );
    });
}

/// A constructor given the name of another: refused, with the clash.
#[test]
fn a_constructor_clash_is_refused_with_rename_anyway() {
    big_stack(|| {
        let mut c = shapes(json!({}));
        let reply = c.rename(SHOP_URI, at(SHAPES, "Circle", 0), "Square");
        let message = reply["error"]["message"]
            .as_str()
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(message.contains("`Square` is already defined"), "{message}");
        assert_eq!(reply["error"]["data"], json!({"renameAnyway": true}));
    });
}

/// A namespace renamed from its `namespace` line: a file named after it
/// moves, as a `rename` operation after the edits.
#[test]
fn a_namespace_rename_moves_the_file_named_after_it() {
    big_stack(|| {
        const NESTED_URI: &str = "file:///memory/proj/src/Shop/Report.sw";
        let mut c = Client::start_with(
            json!({"workspace": {"workspaceEdit": {"documentChanges": true}}}),
            [
                ("src/shop.sw".to_string(), SHOP.to_string()),
                ("src/Shop/Report.sw".to_string(), REPORT.to_string()),
            ]
            .into(),
        );
        let reply = c.rename(NESTED_URI, at(REPORT, "Report", 0), "Summary");
        let changes = reply["result"]["documentChanges"]
            .as_array()
            .unwrap_or_else(|| panic!("{reply}"));
        let edited = changes
            .iter()
            .find(|c| c["textDocument"]["uri"] == NESTED_URI)
            .unwrap_or_else(|| panic!("{reply}"));
        assert!(
            applied(REPORT, &edited["edits"]).starts_with("namespace Shop.Summary\n"),
            "{reply}"
        );
        assert_eq!(
            changes.last().unwrap(),
            &json!({
                "kind": "rename",
                "oldUri": NESTED_URI,
                "newUri": "file:///memory/proj/src/Shop/Summary.sw",
            })
        );
    });
}
