//! The editor features beyond navigation (SW-1117), asked of the server
//! without threads over a one-file project in memory.

use std::sync::Arc;

use serde_json::{Value, json};
use stitchwort_lsp::{Inline, Memory, MemoryProject, Options};

use crate::common;

use crate::common::STACK;
const URI: &str = "file:///memory/proj/src/Demo.sw";

fn cached_memory() -> Arc<Memory> {
    common::cached_memory(STACK)
}

/// Runs `body` on a thread with a big stack.
fn big_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

/// A server with `text` open as `src/Demo.sw`, checked, and the
/// diagnostics last published for it.
struct Session {
    server: Inline,
    next_id: u64,
    diagnostics: Vec<Value>,
    /// The methods of the requests the server made of the client.
    asked: Vec<String>,
    /// The other messages the server sent, whole.
    sent: Vec<Value>,
    /// Runs the searches, keeping what it found for the next ones, as the
    /// playground's second worker does.
    searcher: Arc<stitchwort_lsp::Searcher>,
    memory: Arc<Memory>,
}

impl Session {
    fn open(text: &str) -> Session {
        Session::open_with(
            text,
            json!({"workspace": {"workspaceEdit": {"documentChanges": true}}}),
        )
    }

    fn open_with(text: &str, capabilities: Value) -> Session {
        Session::open_using(text, capabilities, Options::new(STACK))
    }

    fn open_using(text: &str, capabilities: Value, options: Options) -> Session {
        let memory = cached_memory();
        memory.add(MemoryProject {
            root: "/memory/proj".into(),
            sources: vec!["src".into()],
            files: Arc::new([("src/Demo.sw".to_string(), text.to_string())].into()),
        });
        Session::open_in(text, capabilities, options, memory)
    }

    /// Like [`Session::open`], with a search that has `time` in all.
    fn open_searching_for(text: &str, time: std::time::Duration) -> Session {
        let mut s = Session::open(text);
        let mut options = Options::new(STACK);
        options.search_time = time;
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, s.memory.clone()));
        s
    }

    /// A program on its own, as the playground opens one: no project.
    fn open_loose(text: &str, options: Options) -> Session {
        Session::open_in(text, json!({}), options, Arc::new(Memory::default()))
    }

    fn open_in(text: &str, capabilities: Value, options: Options, memory: Arc<Memory>) -> Session {
        let mut s = Session::start_in(text, capabilities, options, memory);
        s.settle();
        s
    }

    /// [`Session::open_in`] with the file opened but not checked yet.
    fn start_in(text: &str, capabilities: Value, options: Options, memory: Arc<Memory>) -> Session {
        let mut s = Session {
            server: Inline::new(options, memory.clone()).unwrap(),
            next_id: 1,
            diagnostics: Vec::new(),
            asked: Vec::new(),
            sent: Vec::new(),
            searcher: Arc::new(stitchwort_lsp::Searcher::new(
                Options::new(STACK),
                memory.clone(),
            )),
            memory,
        };
        s.request("initialize", json!({ "capabilities": capabilities }));
        s.notify("initialized", json!({}));
        s.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": URI, "languageId": "stitchwort", "version": 1, "text": text}}),
        );
        s
    }

    /// Ticks the server until it has nothing left to check.
    fn settle(&mut self) {
        loop {
            let (out, more) = self.server.tick();
            for m in out {
                self.note(serde_json::from_str(&m).unwrap());
            }
            if !more {
                break;
            }
        }
    }

    fn note(&mut self, m: Value) {
        if m.get("id").is_some()
            && let Some(method) = m["method"].as_str()
        {
            self.asked.push(method.to_string());
        }
        if m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == URI {
            self.diagnostics = m["params"]["diagnostics"].as_array().unwrap().clone();
        }
        self.sent.push(m);
    }

    /// Takes the messages of `method` that the server sent.
    fn take_sent(&mut self, method: &str) -> Vec<Value> {
        let (taken, rest) = std::mem::take(&mut self.sent)
            .into_iter()
            .partition(|m| m["method"] == method);
        self.sent = rest;
        taken
    }

    /// Opens `text` for a client that applies the server's edits and puts
    /// the cursor where it says, as VS Code does.
    fn open_applying(text: &str) -> Session {
        Session::open_with(
            text,
            json!({"window": {"showDocument": {"support": true}},
                   "workspace": {"applyEdit": true,
                                 "workspaceEdit": {"documentChanges": true}}}),
        )
    }

    /// Picks `action`, as listed for a client of [`Session::open_applying`]:
    /// the action with the edit the server had the client apply and the
    /// command that selects its new `?`, or the message shown instead.
    fn pick(&mut self, action: &Value) -> Result<Value, String> {
        if action["command"]["command"] != "stitchwort.workOutAction" {
            return Ok(action.clone());
        }
        assert!(action["edit"].is_null(), "{action}");
        let answer = self.request_any(
            "workspace/executeCommand",
            json!({"command": action["command"]["command"],
                   "arguments": action["command"]["arguments"]}),
        );
        assert!(answer.is_null(), "{answer}");
        let edits = self.take_sent("workspace/applyEdit");
        let mut messages = self.take_sent("window/showMessage");
        let [edit] = edits.as_slice() else {
            assert_eq!((edits.len(), messages.len()), (0, 1), "{messages:?}");
            let message = messages.remove(0)["params"]["message"].take();
            return Err(message.as_str().unwrap().to_string());
        };
        assert!(messages.is_empty(), "{messages:?}");
        let reply = json!({"jsonrpc": "2.0", "id": edit["id"], "result": {"applied": true}});
        for m in self.server.receive(&reply.to_string()) {
            self.note(serde_json::from_str(&m).unwrap());
        }
        let mut done = json!({"title": action["title"], "edit": edit["params"]["edit"]});
        if let [show] = self.take_sent("window/showDocument").as_slice() {
            assert_eq!(show["params"]["takeFocus"], true, "{show}");
            done["command"] = json!({"command": "stitchwort.selectRange",
                "arguments": [{"uri": show["params"]["uri"],
                               "range": show["params"]["selection"]}]});
        }
        Ok(done)
    }

    fn notify(&mut self, method: &str, params: Value) {
        let message = json!({"jsonrpc": "2.0", "method": method, "params": params});
        for m in self.server.receive(&message.to_string()) {
            self.note(serde_json::from_str(&m).unwrap());
        }
    }

    /// [`Session::request`] for a request the server answers from a search
    /// worker (a code action away from a `?`, `stitchwort/contextAt`): the
    /// search is run here, as the playground's second worker would.
    fn request_searched(&mut self, method: &str, params: Value) -> Value {
        self.run_request(method, params, false)
    }

    fn run_request(&mut self, method: &str, params: Value, at_once: bool) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let message = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params});
        for m in self.server.receive(&message.to_string()) {
            let m: Value = serde_json::from_str(&m).unwrap();
            if m["id"] == id && at_once {
                return m["result"].clone();
            }
            assert!(m["id"] != id, "answered without a search: {m}");
            self.note(m);
        }
        let searcher = self.searcher.clone();
        for job in self.server.take_searches() {
            let job: Value = serde_json::from_str(&job).unwrap();
            let result = searcher.run(&job["search"].to_string());
            for m in self.server.searched(&job["id"].to_string(), &result) {
                let m: Value = serde_json::from_str(&m).unwrap();
                if m["id"] == id {
                    return m["result"].clone();
                }
                self.note(m);
            }
        }
        panic!("no answer to {method}");
    }

    /// [`Session::request_searched`] for a request the server may also
    /// answer at once, from what the last check published.
    fn request_any(&mut self, method: &str, params: Value) -> Value {
        self.run_request(method, params, true)
    }

    /// The searches a request queues, as the strings a [`Searcher`] runs.
    ///
    /// [`Searcher`]: stitchwort_lsp::Searcher
    fn queued_searches(&mut self, method: &str, params: Value) -> Vec<String> {
        let id = self.next_id;
        self.next_id += 1;
        let message = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params});
        for m in self.server.receive(&message.to_string()) {
            self.note(serde_json::from_str(&m).unwrap());
        }
        (self.server.take_searches().into_iter())
            .map(|job| serde_json::from_str::<Value>(&job).unwrap()["search"].to_string())
            .collect()
    }

    /// The reply's `result`.
    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let message = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params});
        let mut result = Value::Null;
        for m in self.server.receive(&message.to_string()) {
            let m: Value = serde_json::from_str(&m).unwrap();
            if m["id"] == id {
                assert!(m.get("error").is_none(), "{m}");
                result = m["result"].clone();
            } else {
                self.note(m);
            }
        }
        result
    }
}

/// While an `import` is typed, the names it may be about to bring aren't
/// errors; once it parses, the ones it didn't bring are.
#[test]
fn an_import_being_typed_is_the_one_error() {
    big_stack(|| {
        let with = |import: &str| {
            format!(
                "namespace Demo\nimport Std (List)\n{import}\n\n\
                 def f (m: Map Nat Nat): Nat := 0\n\ndef g (m: Mapp Nat): Nat := 0\n"
            )
        };
        let codes = |s: &Session| -> Vec<String> {
            (errors(s).iter())
                .map(|d| d["code"].as_str().unwrap().to_string())
                .collect()
        };
        let mut s = Session::open(&with("import Std (M"));
        assert_eq!(codes(&s), ["E-PARSE"], "{:?}", s.diagnostics);
        s.change(2, &with("import Std (Map, )"));
        assert_eq!(codes(&s), ["E-PARSE"], "{:?}", s.diagnostics);
        s.change(3, &with("import Std (Map)"));
        assert_eq!(codes(&s), ["E-UNKNOWN-NAME"], "{:?}", s.diagnostics);
    });
}

#[test]
fn an_unknown_name_gets_a_quick_fix_that_adds_its_import() {
    big_stack(|| {
        let text = "namespace Demo\nimport Std (List)\n\ndef f (m: Map Nat Nat): Nat := 0\n";
        let mut s = Session::open(text);
        let d = s
            .diagnostics
            .iter()
            .find(|d| d["code"] == "E-UNKNOWN-NAME")
            .unwrap_or_else(|| panic!("{:?}", s.diagnostics))
            .clone();
        assert_eq!(d["data"]["import"], json!({"path": "Std", "item": "Map"}));
        let actions = s.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI}, "range": d["range"],
                   "context": {"diagnostics": [d]}}),
        );
        let action = &actions[0];
        assert_eq!(action["title"], "Add `import Std (Map)`");
        let edit = &action["edit"]["documentChanges"][0]["edits"][0];
        assert_eq!(edit["newText"], ", Map");
        assert_eq!(edit["range"]["start"], json!({"line": 1, "character": 16}));
    });
}

#[test]
fn a_theorem_that_starts_with_forall_gets_a_quick_fix_that_moves_its_variables() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem addZero: ∀ (n: Nat) => n + 0 = n\n  | Zero => byComputing\n  | Succ k => byComputing\n";
        let mut s = Session::open(text);
        let d = s
            .diagnostics
            .iter()
            .find(|d| d["code"] == "L-THEOREM-BINDERS")
            .unwrap_or_else(|| panic!("{:?}", s.diagnostics))
            .clone();
        let actions = s.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI}, "range": d["range"],
                   "context": {"diagnostics": [d]}}),
        );
        let action = &actions[0];
        assert_eq!(action["title"], "Move ∀ variables before the colon");
        let edit = &action["edit"]["documentChanges"][0]["edits"][0];
        let new_text = edit["newText"].as_str().unwrap();
        assert!(
            new_text.starts_with("theorem addZero ∀ (n: Nat): n + 0 = n := match n with"),
            "{new_text}"
        );
        assert_eq!(edit["range"]["start"], json!({"line": 2, "character": 0}));
    });
}

/// SW-3623: a nest of `trans` is offered as the `calc` it was found to be, and
/// one that can't be written so isn't.
#[test]
fn a_nest_of_trans_gets_a_quick_fix_that_writes_a_calc() {
    big_stack(|| {
        let start = "namespace Demo\n\nimport Std (Eq)\n\ntheorem t ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d):";
        for (rest, calc) in [
            (
                " a = d := ab.trans (bc.trans cd)\n",
                Some(" calc a\n  _ = b := ab\n  _ = c := bc\n  _ = d := cd"),
            ),
            (
                " a = a := Eq.trans byComputing (Eq.trans byComputing byComputing)\n",
                None,
            ),
        ] {
            let mut s = Session::open(&format!("{start}{rest}"));
            let d = (s.diagnostics.iter())
                .find(|d| d["code"] == "L-PROOF-CHAIN")
                .unwrap_or_else(|| panic!("{:?}", s.diagnostics))
                .clone();
            let actions = s.request(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI}, "range": d["range"],
                       "context": {"diagnostics": [d]}}),
            );
            let fix = (actions.as_array().into_iter().flatten())
                .find(|a| a["title"] == "Write the chain as a `calc`");
            let written = fix.map(|f| &f["edit"]["documentChanges"][0]["edits"][0]["newText"]);
            assert_eq!(written, calc.map(Value::from).as_ref(), "{actions}");
        }
    });
}

#[test]
fn a_statement_written_with_an_arrow_gets_a_quick_fix_that_writes_forall() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem addZero: (n: Nat) -> n + 0 = n := n => byComputing\n";
        let mut s = Session::open(text);
        let d = s
            .diagnostics
            .iter()
            .find(|d| d["code"] == "L-FORALL-ARROW")
            .unwrap_or_else(|| panic!("{:?}", s.diagnostics))
            .clone();
        let actions = s.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI}, "range": d["range"],
                   "context": {"diagnostics": [d]}}),
        );
        let action = &actions[0];
        assert_eq!(action["title"], "Write ∀ instead of ->");
        let edits = action["edit"]["documentChanges"][0]["edits"]
            .as_array()
            .unwrap();
        let texts: Vec<&str> = edits
            .iter()
            .map(|e| e["newText"].as_str().unwrap())
            .collect();
        assert_eq!(texts, ["∀ ", "=>"]);
    });
}

#[test]
fn a_rewrite_hint_quotes_the_written_code() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef f (xs: List Nat): Bool := xs.length == 0\n";
        let s = Session::open(text);
        let d = s
            .diagnostics
            .iter()
            .find(|d| d["code"] == "L-IS-EMPTY")
            .unwrap_or_else(|| panic!("{:?}", s.diagnostics));
        let message = d["message"].as_str().unwrap();
        assert!(message.contains("`xs.length == 0`"), "{message}");
        assert!(message.contains("write `xs.isEmpty`"), "{message}");
    });
}

#[test]
fn fix_all_applies_every_same_term_lint_fix_and_no_other() {
    big_stack(|| {
        let text = "namespace Demo\n\n\
                    theorem a: (n: Nat) -> n + 0 = n := n => byComputing\n\n\
                    theorem b: (n: Nat) -> n + 0 = n := n => byComputing\n\n\
                    theorem addZero: ∀ (n: Nat) => n + 0 = n\n  | Zero => byComputing\n  | Succ k => byComputing\n";
        let mut s = Session::open(text);
        let all = s.diagnostics.clone();
        let codes: Vec<&str> = all.iter().filter_map(|d| d["code"].as_str()).collect();
        assert!(codes.contains(&"L-THEOREM-BINDERS"), "{codes:?}");
        let actions = s.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": 0, "character": 0}, "end": {"line": 9, "character": 0}},
                   "context": {"diagnostics": all, "only": ["source.fixAll"]}}),
        );
        let actions = actions.as_array().unwrap();
        assert_eq!(actions.len(), 1, "{actions:?}");
        assert_eq!(actions[0]["kind"], "source.fixAll.stitchwort");
        let edits = actions[0]["edit"]["documentChanges"][0]["edits"]
            .as_array()
            .unwrap();
        let texts: Vec<&str> = edits
            .iter()
            .map(|e| e["newText"].as_str().unwrap())
            .collect();
        // Both arrows are rewritten; the theorem-binders fix keeps its
        // statement but not its proof, so it is left to `lint --fix`.
        assert_eq!(texts, ["∀ ", "=>", "∀ ", "=>"]);
        // A client asking only for quick fixes is not offered it.
        let quick = s.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": 0, "character": 0}, "end": {"line": 9, "character": 0}},
                   "context": {"diagnostics": [], "only": ["quickfix"]}}),
        );
        assert!(quick.is_null(), "{quick}");
    });
}

/// SW-5852: an unused import's fix is offered as an action of its own, and
/// fix-all leaves it out, so an import written before its first use isn't
/// taken away on save.
#[test]
fn an_unused_import_is_fixed_by_its_own_action_not_on_save() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Nat, Set)\n\ndef one: Nat := 1\n";
        let mut s = Session::open(text);
        let all = s.diagnostics.clone();
        let unused: Vec<&Value> = (all.iter())
            .filter(|d| d["code"] == "L-UNUSED-IMPORT")
            .collect();
        assert_eq!(unused.len(), 1, "{all:?}");
        let range =
            json!({"start": {"line": 0, "character": 0}, "end": {"line": 5, "character": 0}});
        let on_save = s.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI}, "range": range,
                   "context": {"diagnostics": all, "only": ["source.fixAll"]}}),
        );
        assert!(on_save.is_null(), "{on_save}");
        let actions = s.request(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI}, "range": unused[0]["range"],
                   "context": {"diagnostics": [unused[0]]}}),
        );
        let fix = (actions.as_array().unwrap().iter())
            .find(|a| a["title"] == "Remove the unused import")
            .unwrap_or_else(|| panic!("{actions}"));
        let edits = fix["edit"]["documentChanges"][0]["edits"]
            .as_array()
            .unwrap_or_else(|| panic!("{fix}"));
        assert_eq!(edits.len(), 1, "{fix}");
        assert_eq!(edits[0]["newText"], "");
        assert_eq!(
            edits[0]["range"]["start"],
            json!({"line": 2, "character": 15})
        );
        assert_eq!(
            edits[0]["range"]["end"],
            json!({"line": 2, "character": 20})
        );
    });
}

/// The signature help at `line` and `character`.
fn help_after(s: &mut Session, line: usize, character: usize) -> Value {
    s.request(
        "textDocument/signatureHelp",
        json!({"textDocument": {"uri": URI}, "position": {"line": line, "character": character}}),
    )
}

#[test]
fn signature_help_shows_the_function_and_the_current_parameter() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef clampTo (low: Nat) (high: Nat) (value: Nat): Nat := value\n\ndef a: Nat := clampTo 1 (high := 9) 5\n";
        let mut s = Session::open(text);
        let line = 4;
        let col =
            |needle: &str| "def a: Nat := ".len() + "clampTo 1 (high := 9) 5".find(needle).unwrap();
        // After `clampTo `: the first parameter.
        let help = help_after(&mut s, line, col("1"));
        assert_eq!(
            help["signatures"][0]["label"],
            "clampTo (low: Nat) (high: Nat) (value: Nat): Nat"
        );
        assert_eq!(help["activeParameter"], 0, "{help}");
        // After `clampTo 1 `: `(high := 9)` is still ahead of the cursor.
        let help = help_after(&mut s, line, col("(high"));
        assert_eq!(help["activeParameter"], 1, "{help}");
        // Inside `(high := 9)`: the parameter named.
        let help = help_after(&mut s, line, col("9"));
        assert_eq!(help["activeParameter"], 1, "{help}");
        // After it, with `high` given: `value`.
        let help = help_after(&mut s, line, col("5"));
        assert_eq!(help["activeParameter"], 2, "{help}");
    });
}

#[test]
fn signature_help_tells_two_functions_with_the_same_short_name_apart() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef A.size (a: Nat) (b: Nat): Nat := a\n\ndef B.size (text: Text): Nat := 0\n\ndef f: Nat := A.size 1 2 + B.size \"x\"\n";
        let mut s = Session::open(text);
        let line = 6;
        let col = |needle: &str| {
            "def f: Nat := ".len() + "A.size 1 2 + B.size \"x\"".find(needle).unwrap()
        };
        let help = help_after(&mut s, line, col("1"));
        assert_eq!(
            help["signatures"][0]["label"],
            "A.size (a: Nat) (b: Nat): Nat"
        );
        let help = help_after(&mut s, line, col("\"x"));
        assert_eq!(help["signatures"][0]["label"], "B.size (text: Text): Nat");
    });
}

#[test]
fn a_let_without_a_type_gets_its_type_as_an_inlay_hint() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef f (n: Nat): Nat :=\n  let a := n + 1\n  let b: Nat := a + 1\n  let _c := 0\n  let unused := n * 2\n  a + b\n";
        let mut s = Session::open(text);
        let hints = s.request(
            "textDocument/inlayHint",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": 0, "character": 0}, "end": {"line": 9, "character": 0}}}),
        );
        // `a`, and `unused` though nothing uses it; not `b`, whose type is
        // written, nor `_c`.
        assert_eq!(hints.as_array().unwrap().len(), 2, "{hints}");
        assert_eq!(hints[0]["label"], ": Nat");
        assert_eq!(hints[0]["position"], json!({"line": 3, "character": 7}));
        assert_eq!(hints[0]["kind"], 1);
        assert_eq!(hints[1]["label"], ": Nat");
        assert_eq!(hints[1]["position"], json!({"line": 6, "character": 12}));
    });
}

/// A `let` inside the value of a tuple-pattern `let` that binds the same
/// name gets its own type, not that of the pattern's right-nested pair
/// (SW-6491).
#[test]
fn a_let_inside_a_tuple_lets_value_gets_its_own_inlay_hint() {
    big_stack(|| {
        let text = "namespace Demo\nimport Std (Fail, Nat, Parse, Text)\n\ndef f (input: Text): {Fail} Nat :=\n  let (a, b, c) := Parse.all input (() =>\n    let a := Parse.nat()\n    let b := Parse.nat()\n    (a, b, Parse.nat()))\n  a + b + c\n";
        let mut s = Session::open(text);
        let hints = s.request(
            "textDocument/inlayHint",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": 0, "character": 0}, "end": {"line": 9, "character": 0}}}),
        );
        let found: Vec<(&str, &Value)> = hints
            .as_array()
            .unwrap()
            .iter()
            .map(|h| (h["label"].as_str().unwrap(), &h["position"]))
            .collect();
        assert_eq!(
            found,
            [
                (": Nat", &json!({"line": 5, "character": 9})),
                (": Nat", &json!({"line": 6, "character": 9}))
            ],
            "{:?}",
            s.diagnostics
        );
    });
}

/// The same collision in a match arm and a record literal: the effectful
/// part run first starts where a written variable does (SW-6495).
#[test]
fn a_made_up_node_at_a_variables_start_does_not_take_its_type() {
    big_stack(|| {
        let text = "namespace Demo\nimport Std (Fail, Nat, Parse, Text)\n\ntype P = { x: Nat, y: Nat, z: Nat }\n\ndef f (input: Text): {Fail} Nat :=\n  Parse.all input (() =>\n    let a := Parse.nat()\n    let b := Parse.nat()\n    let p := { x = a, y = b, z = Parse.nat() }\n    let q := match (a, b, Parse.nat()) with\n      | (c, d, e) =>\n        let f := c + d\n        f + e\n    p.x + q)\n";
        let mut s = Session::open(text);
        let hints = s.request(
            "textDocument/inlayHint",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": 0, "character": 0}, "end": {"line": 15, "character": 0}}}),
        );
        let labels: Vec<(&str, u64)> = hints
            .as_array()
            .unwrap()
            .iter()
            .map(|h| {
                (
                    h["label"].as_str().unwrap(),
                    h["position"]["line"].as_u64().unwrap(),
                )
            })
            .collect();
        assert_eq!(
            labels,
            [
                (": Nat", 7),
                (": Nat", 8),
                (": P", 9),
                (": Nat", 10),
                (": Nat", 12)
            ],
            "{hints} {:?}",
            s.diagnostics
        );
    });
}

/// A let's hint names a type as the file would write it: short where the
/// short name means the same type here (a `new` type of the file's own
/// namespace, one it imports, inside a type argument), else the shortest
/// name that does (SW-5335).
#[test]
fn a_let_hint_writes_a_type_as_the_file_would() {
    big_stack(|| {
        let files = [
            (
                "src/Left.sw",
                "namespace Left\n\ntype Nap = new Nat\n\ntype Wake = new Nat\n\ndef nap (n: Nat): Nap := Nap n\n\ndef wake (n: Nat): Wake := Wake n\n",
            ),
            (
                "src/Right.sw",
                "namespace Right\n\ntype Nap = new Nat\n\ndef nap (n: Nat): Nap := Nap n\n",
            ),
            (
                "src/Demo.sw",
                "namespace Demo.Day\n\nimport Left (..)\nimport Right (..)\n\ntype GuardId = new Nat\n\ndef f (n: Nat): Nat :=\n  let guard := GuardId n\n  let guards := [guard]\n  let wake := Left.wake n\n  let left := Left.nap n\n  let right := Right.nap n\n  n\n",
            ),
        ];
        let text = files[2].1;
        let memory = cached_memory();
        memory.add(MemoryProject {
            root: "/memory/proj".into(),
            sources: vec!["src".into()],
            files: Arc::new(
                files
                    .iter()
                    .map(|(p, t)| (p.to_string(), t.to_string()))
                    .collect(),
            ),
        });
        let mut s = Session::open_in(text, json!({}), Options::new(STACK), memory);
        let hints = s.request(
            "textDocument/inlayHint",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": 0, "character": 0}, "end": {"line": 20, "character": 0}}}),
        );
        let labels: Vec<&str> = hints
            .as_array()
            .unwrap()
            .iter()
            .map(|h| h["label"].as_str().unwrap())
            .collect();
        assert_eq!(
            labels,
            [
                ": GuardId",
                ": List GuardId",
                ": Wake",
                ": Left.Nap",
                ": Right.Nap"
            ],
            "{hints} {:?}",
            s.diagnostics
        );
    });
}

/// A comprehension's `for`, a generator's `some` and `in` are keyword
/// tokens from the parser; the same words in a call are not (SW-5101).
#[test]
fn semantic_tokens_mark_a_comprehensions_keywords_and_only_those() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef pairs (xs: List Nat): List Nat := [for x in xs, some y in [x] => x + y]\n\ndef not_one (some: Nat) (x: Nat) (s: Nat): Nat := Nat.add some (x + s)\n";
        let mut s = Session::open(text);
        let capabilities = s.request("initialize", json!({"capabilities": {}}));
        let legend =
            capabilities["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"].clone();
        let tokens = s.request(
            "textDocument/semanticTokens/full",
            json!({"textDocument": {"uri": URI}}),
        );
        let data: Vec<u64> = tokens["data"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_u64().unwrap())
            .collect();
        let lines: Vec<&str> = text.lines().collect();
        let (mut line, mut start) = (0u64, 0u64);
        let mut keywords = Vec::new();
        for t in data.chunks(5) {
            line += t[0];
            start = if t[0] == 0 { start + t[1] } else { t[1] };
            if legend[t[3] as usize] == "keyword" {
                let word = &lines[line as usize][start as usize..(start + t[2]) as usize];
                keywords.push((line, start, word.to_string()));
            }
        }
        let words: Vec<&str> = keywords.iter().map(|k| k.2.as_str()).collect();
        assert_eq!(words, ["for", "in", "some", "in"], "{keywords:?}");
        assert!(keywords.iter().all(|k| k.0 == 2), "{keywords:?}");
    });
}

/// SW-5308: the grammar colours `let`, `def`, `if` and the other keywords;
/// a semantic token on one would override that with a name's colour (a
/// lavender `let`). Only a comprehension's keywords are tokens.
#[test]
fn semantic_tokens_leave_a_blocks_keywords_to_the_grammar() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef f (x: Nat): Nat :=\n  let y := x + 1\n  let (a, b) := (x, y)\n  if a > b then a else b\n\ndef g (o: Option Nat): Option Nat :=\n  let x <- o\n  match x with\n    | 0 => None\n    | n => Some n\n";
        let seen = decoded_tokens(text);
        let words = [
            "let",
            "def",
            "namespace",
            "if",
            "then",
            "else",
            "match",
            "with",
        ];
        let wrong: Vec<_> = seen
            .iter()
            .filter(|(_, name, ..)| words.contains(&name.as_str()))
            .collect();
        assert!(wrong.is_empty(), "{wrong:?}");
        assert!(seen.iter().any(|(_, n, ..)| n == "y"), "{seen:?}");
    });
}

#[test]
fn semantic_tokens_colour_names_by_what_they_resolve_to() {
    big_stack(|| {
        let text = "namespace Demo\n\ntype Color = | Red | Green\n\ndef pick (c: Color): Nat :=\n  match c with\n    | Red => 1\n    | Green => 2\n\ntheorem pickRed: pick Red = 1 := byComputing\n";
        let mut s = Session::open(text);
        let capabilities = s.request("initialize", json!({"capabilities": {}}));
        let legend =
            capabilities["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"].clone();
        let tokens = s.request(
            "textDocument/semanticTokens/full",
            json!({"textDocument": {"uri": URI}}),
        );
        assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
        let data: Vec<u64> = tokens["data"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_u64().unwrap())
            .collect();
        // Decode to (line, start, length, type name).
        let lines: Vec<&str> = text.lines().collect();
        let (mut line, mut start) = (0u64, 0u64);
        let mut seen = Vec::new();
        for t in data.chunks(5) {
            line += t[0];
            start = if t[0] == 0 { start + t[1] } else { t[1] };
            let name = &lines[line as usize][start as usize..(start + t[2]) as usize];
            seen.push((
                name.to_string(),
                legend[t[3] as usize].as_str().unwrap().to_string(),
            ));
        }
        let has = |name: &str, ty: &str| seen.iter().any(|(n, t)| n == name && t == ty);
        assert!(has("Color", "type"), "{seen:?}");
        assert!(has("Red", "enumMember"), "{seen:?}");
        assert!(has("pick", "function"), "{seen:?}");
        assert!(has("pickRed", "theorem"), "{seen:?}");
        assert!(has("c", "variable"), "{seen:?}");
    });
}

/// Every semantic token of `text` as (line, name, type, modifier names).
fn decoded_tokens(text: &str) -> Vec<(u64, String, String, Vec<String>)> {
    let mut s = Session::open(text);
    let capabilities = s.request("initialize", json!({"capabilities": {}}));
    let legend = &capabilities["capabilities"]["semanticTokensProvider"]["legend"];
    let types = legend["tokenTypes"].clone();
    let modifiers = legend["tokenModifiers"].clone();
    let tokens = s.request(
        "textDocument/semanticTokens/full",
        json!({"textDocument": {"uri": URI}}),
    );
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    let lines: Vec<&str> = text.lines().collect();
    let (mut line, mut start) = (0u64, 0u64);
    let mut seen = Vec::new();
    for t in tokens["data"].as_array().unwrap().chunks(5) {
        let t: Vec<u64> = t.iter().map(|v| v.as_u64().unwrap()).collect();
        line += t[0];
        start = if t[0] == 0 { start + t[1] } else { t[1] };
        let name = &lines[line as usize][start as usize..(start + t[2]) as usize];
        let on: Vec<String> = (0..modifiers.as_array().unwrap().len())
            .filter(|bit| t[4] >> bit & 1 == 1)
            .map(|bit| modifiers[bit].as_str().unwrap().to_string())
            .collect();
        seen.push((
            line,
            name.to_string(),
            types[t[3] as usize].as_str().unwrap().to_string(),
            on,
        ));
    }
    seen
}

#[test]
fn a_function_declaration_is_coloured_as_a_function_not_a_variable() {
    big_stack(|| {
        // `pick` is declared on line 4 and used only in a comment-free
        // theorem; its declaration must not depend on the use (SW-5295).
        let text = "namespace Demo\n\ntype Color = | Red | Green\n\ndef pick (c: Color): Nat :=\n  match c with\n    | Red => 1\n    | Green => 2\n\ndef three: Nat := 3\n";
        let seen = decoded_tokens(text);
        let declared = |name: &str| {
            seen.iter()
                .find(|(line, n, _, mods)| {
                    n == name && mods.iter().any(|m| m == "declaration") && *line > 3
                })
                .map(|(_, _, ty, _)| ty.as_str())
        };
        assert_eq!(declared("pick"), Some("function"), "{seen:?}");
        assert_eq!(declared("three"), Some("variable"), "{seen:?}");
    });
}

#[test]
fn a_qualified_name_is_a_namespace_and_the_name_it_qualifies() {
    big_stack(|| {
        // SW-5296: `List.length` was one `function` token, so the namespace
        // took the function's colour.
        let seen = decoded_tokens(USES_LIBRARY);
        let has = |name: &str, ty: &str, modifier: Option<&str>| {
            seen.iter().any(|(_, n, t, m)| {
                n == name && t == ty && modifier.is_none_or(|w| m.iter().any(|x| x == w))
            })
        };
        assert!(has("List", "namespace", None), "{seen:?}");
        assert!(
            has("length", "function", Some("defaultLibrary")),
            "{seen:?}"
        );
        assert!(
            !seen.iter().any(|(_, n, _, _)| n == "List.length"),
            "{seen:?}"
        );
    });
}

#[test]
fn a_client_that_asks_is_told_when_tokens_and_hints_are_out_of_date() {
    big_stack(|| {
        let capabilities = json!({"workspace": {
            "semanticTokens": {"refreshSupport": true},
            "inlayHint": {"refreshSupport": true},
        }});
        let s = Session::open_with("namespace Demo\n\ndef a: Nat := 1\n", capabilities);
        for method in [
            "workspace/semanticTokens/refresh",
            "workspace/inlayHint/refresh",
        ] {
            assert!(s.asked.iter().any(|m| m == method), "{:?}", s.asked);
        }
        let plain = Session::open("namespace Demo\n\ndef a: Nat := 1\n");
        assert!(plain.asked.is_empty(), "{:?}", plain.asked);
    });
}

const USES_LIBRARY: &str =
    "namespace Demo\nimport Std (List)\n\ndef n (xs: List Nat): Nat := List.length xs\n";

/// The hover on the name a library definition (`List.length`) is declared
/// with, in the library file opened as the editor does after a Cmd-click.
fn hover_in_library(mut s: Session) -> Value {
    // The page opens a sample and the user's text arrives as an edit.
    s.notify(
        "textDocument/didChange",
        json!({"textDocument": {"uri": URI, "version": 2},
               "contentChanges": [{"text": format!("{USES_LIBRARY}\n-- edited\n")}]}),
    );
    s.settle();
    let at = json!({"line": 3, "character": "def n (xs: List Nat): Nat := List.l".len()});
    let found = s.request(
        "textDocument/definition",
        json!({"textDocument": {"uri": URI}, "position": at}),
    );
    let uri = found["uri"]
        .as_str()
        .unwrap_or_else(|| panic!("{found}"))
        .to_string();
    // The library is read from the source tree here, so the URI is a file.
    let text = std::fs::read_to_string(
        uri.strip_prefix("file://")
            .unwrap_or_else(|| panic!("{uri}")),
    )
    .unwrap();
    // The playground has no files: the editor opens the library's document.
    let uri = format!("stitchwort-std:{}", uri.split_once("/std/").unwrap().1);
    s.notify(
        "textDocument/didOpen",
        json!({"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1, "text": text}}),
    );
    let mut start = found["range"]["start"].clone();
    start["character"] = json!(start["character"].as_u64().unwrap() + 4);
    s.request(
        "textDocument/hover",
        json!({"textDocument": {"uri": uri}, "position": start}),
    )
}

#[test]
fn hover_works_in_a_library_file_the_library_checked_itself() {
    big_stack(|| {
        let options = Options::new(STACK);
        let checked = hover_in_library(Session::open_loose(USES_LIBRARY, options));
        assert!(checked["contents"].is_object(), "checked itself: {checked}");
    });
}

#[test]
fn hover_works_in_a_library_file_the_library_was_replayed() {
    big_stack(|| {
        let options = Options::new(STACK);
        let bytes = common::cached_bundle(&options, STACK);
        let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(&bytes).unwrap();
        options.library.set(Arc::new(bundle)).ok().unwrap();
        let replayed = hover_in_library(Session::open_loose(USES_LIBRARY, options));
        assert!(replayed["contents"].is_object(), "replayed: {replayed}");
    });
}

/// SW-5372: a library file whose open text isn't the one the server read is
/// answered from the open text. What the server knows of the lines the two
/// share is where the open text has them, and nothing is said of the others
/// by position; what is known by name still is. A jump into the file finds
/// the declaration where it is now. With the server's text again, all is as
/// before.
#[test]
fn a_library_file_with_another_text_is_answered_from_that_text() {
    big_stack(|| {
        let text =
            "namespace Demo\nimport Std (List)\n\ndef z: List (Nat, Nat) := List.zip [1] [2]\n";
        let mut s = Session::open(text);
        let at_use = common::position_in(text, "zip", 0, 1);
        let definition = |s: &mut Session| {
            let found = s.request(
                "textDocument/definition",
                json!({"textDocument": {"uri": URI}, "position": at_use}),
            );
            (common::locations(&found)[0], found["uri"].clone())
        };
        let ((line, column), uri) = definition(&mut s);
        let uri = uri.as_str().expect("a file").to_string();
        let read = std::fs::read_to_string(uri.strip_prefix("file://").unwrap()).unwrap();
        let hover = |s: &mut Session, line: u64, column: u64| {
            let found = s.request(
                "textDocument/hover",
                json!({"textDocument": {"uri": uri},
                       "position": {"line": line, "character": column}}),
            );
            found["contents"]["value"]
                .as_str()
                .unwrap_or_default()
                .to_string()
        };
        // The places in the file that refer to what is at `position` of `from`.
        let references = |s: &mut Session, from: &str, position: &Value| {
            let found = s.request(
                "textDocument/references",
                json!({"textDocument": {"uri": from}, "position": position,
                       "context": {"includeDeclaration": true}}),
            );
            let here =
                (found.as_array().into_iter().flatten()).filter(|l| l["uri"] == uri.as_str());
            common::locations(&here.cloned().collect::<Vec<_>>().into())
        };
        // The line of each name coloured, and its column, length and kind.
        let colours = |s: &mut Session| -> Vec<(u64, Vec<u64>)> {
            let tokens = s.request(
                "textDocument/semanticTokens/full",
                json!({"textDocument": {"uri": uri}}),
            );
            let data: Vec<u64> = (tokens["data"].as_array().unwrap().iter())
                .map(|n| n.as_u64().unwrap())
                .collect();
            let (mut line, mut column) = (0, 0);
            data.chunks(5)
                .map(|token| {
                    column = if token[0] == 0 { column } else { 0 } + token[1];
                    line += token[0];
                    (line, vec![column, token[2], token[3], token[4]])
                })
                .collect()
        };
        let change = |s: &mut Session, version: u32, text: &str| {
            s.notify(
                "textDocument/didChange",
                json!({"textDocument": {"uri": uri, "version": version},
                       "contentChanges": [{"text": text}]}),
            );
        };
        s.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1, "text": read}}),
        );
        let coloured = colours(&mut s);
        assert!(coloured.len() > 100);
        let shown = hover(&mut s, line, column);
        assert!(shown.contains("zip"), "{shown}");
        let declared = json!({"line": line, "character": column});
        let uses = references(&mut s, &uri, &declared);
        assert!(uses.contains(&(line, column)), "{uses:?}");

        // Two lines more at the top: everything is two lines down.
        let top = format!("-- One line,\n-- and another.\n{read}");
        change(&mut s, 2, &top);
        let down = |places: &[(u64, u64)]| -> Vec<(u64, u64)> {
            places.iter().map(|(l, c)| (l + 2, *c)).collect()
        };
        let coloured_down: Vec<_> = (coloured.iter())
            .map(|(l, token)| (l + 2, token.clone()))
            .collect();
        assert_eq!(colours(&mut s), coloured_down);
        assert_eq!(hover(&mut s, line + 2, column), shown);
        assert_ne!(hover(&mut s, line, column), shown);
        assert_eq!(definition(&mut s).0, (line + 2, column));
        let declared_down = json!({"line": line + 2, "character": column});
        assert_eq!(references(&mut s, &uri, &declared_down), down(&uses));
        assert_eq!(references(&mut s, URI, &at_use), down(&uses));

        // The call in `List.sum` edited: nothing is said of it by position,
        // and its signature is found by name.
        let call = "List.foldLeft xs Add.zero Add.add";
        let (edited, start) = common::start_of(&read, call, 0);
        assert!(edited < line);
        let one = read.replacen(call, "xs |> List.foldLeft Add.zero Add.add", 1);
        change(&mut s, 3, &one);
        let others = |all: &[(u64, Vec<u64>)]| -> Vec<(u64, Vec<u64>)> {
            all.iter().filter(|t| t.0 != edited).cloned().collect()
        };
        let now = colours(&mut s);
        assert_eq!(others(&now), others(&coloured));
        let in_call = now.iter().find(|t| t.0 == edited && t.1[0] >= start);
        assert_eq!(in_call, None);
        let at = common::position_in(&one, "Add.zero Add.add", 0, 0);
        let argument = at["character"].as_u64().unwrap();
        assert_eq!(hover(&mut s, edited, argument + 5), "");
        let help = s.request(
            "textDocument/signatureHelp",
            json!({"textDocument": {"uri": uri}, "position": at}),
        );
        assert!(
            (help["signatures"][0]["label"].as_str()).is_some_and(|l| l.contains("foldLeft")),
            "{help}"
        );
        assert_eq!(hover(&mut s, line, column), shown);

        change(&mut s, 4, &read);
        assert_eq!(colours(&mut s), coloured);
        assert_eq!(definition(&mut s).0, (line, column));
    });
}

/// The library file `std` (`List/Toolkit.sw`) as the editor opens it: its URI
/// and its text.
fn library_file(std: &str) -> (String, String) {
    let dir = stitchwort_elab::std_text().dir.as_deref();
    let path = dir.expect("the library is read from a folder").join(std);
    let text = std::fs::read_to_string(&path).unwrap();
    (format!("file://{}", path.display()), text)
}

/// SW-9276: a library file has the outline of its open text, in the symbols,
/// the folds and the colours of the declarations' names, whether or not that
/// is the text the server read.
#[test]
fn a_library_file_has_the_outline_of_its_open_text() {
    big_stack(|| {
        let mut s = Session::open(
            "namespace Demo\nimport Std (List)\n\ndef z: Option Nat := List.maximum [1]\n",
        );
        let (uri, read) = library_file("List/Toolkit.sw");
        // Where `name` is declared: its symbol's range and its name's, whether
        // a fold starts there, and whether its name is coloured there.
        let declared = |s: &mut Session, name: &str| -> Option<(Value, Value, bool, bool)> {
            let document = json!({"textDocument": {"uri": uri}});
            let symbols = s.request("textDocument/documentSymbol", document.clone());
            let symbol = (symbols.as_array()?.iter())
                .find(|d| d["name"].as_str().is_some_and(|n| n.ends_with(name)))?
                .clone();
            let at = &symbol["selectionRange"]["start"];
            let folds = s.request("textDocument/foldingRange", document.clone());
            let folded = (folds.as_array()?.iter())
                .any(|f| f["startLine"] == symbol["range"]["start"]["line"]);
            let tokens = s.request("textDocument/semanticTokens/full", document);
            let data: Vec<u64> = (tokens["data"].as_array()?.iter())
                .filter_map(Value::as_u64)
                .collect();
            let (mut line, mut column) = (0, 0);
            let coloured = data.chunks(5).any(|token| {
                column = if token[0] == 0 { column } else { 0 } + token[1];
                line += token[0];
                at["line"] == line && at["character"] == column
            });
            Some((
                symbol["range"].clone(),
                symbol["selectionRange"].clone(),
                folded,
                coloured,
            ))
        };
        s.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1, "text": read}}),
        );
        let (whole, name, folded, coloured) =
            declared(&mut s, "maximumNat").expect("`maximumNat` is in the outline");
        let (line, column) = common::start_of(&read, "theorem List.maximumNat", 0);
        assert_eq!(name["start"]["line"], line, "{name}");
        assert_eq!(
            name["start"]["character"],
            column + "theorem List.".len() as u64
        );
        assert!(
            whole["end"]["line"].as_u64() > whole["start"]["line"].as_u64(),
            "all the lines of the declaration: {whole}"
        );
        assert!(folded && coloured, "folded {folded}, coloured {coloured}");
        assert!(declared(&mut s, "ownAddition").is_none());

        // The open text has a declaration that the server's doesn't.
        let more = read.replacen(
            "theorem List.maximumNat",
            "def List.ownAddition: Nat := 1\n\ntheorem List.maximumNat",
            1,
        );
        s.notify(
            "textDocument/didChange",
            json!({"textDocument": {"uri": uri, "version": 2},
                   "contentChanges": [{"text": more}]}),
        );
        let (_, own, _, coloured) =
            declared(&mut s, "ownAddition").expect("the open text's outline");
        assert_eq!(own["start"]["line"], line);
        assert!(coloured);
        let (_, name, ..) = declared(&mut s, "maximumNat").unwrap();
        assert_eq!(name["start"]["line"], line + 2);
    });
}

/// SW-9277: a note that points into a library file is where the file's open
/// text has the place: on its line further down, at the operation's name on
/// a line that was edited, at the declaration's name where the operation is
/// gone, and left out where the declaration is.
#[test]
fn a_note_into_a_library_file_is_placed_by_its_open_text() {
    big_stack(|| {
        // `args` is an operation of `IO`, so it stands for no type here.
        let program = "namespace Demo\nimport Std (IO)\n\ntype Bare = { value: args }\n";
        let mut s = Session::open(program);
        let (uri, read) = library_file("core/IO.sw");
        let noted = |s: &Session| -> Vec<(u64, u64)> {
            let related = (s.diagnostics.iter())
                .filter_map(|d| d["relatedInformation"].as_array())
                .flatten()
                .filter(|r| r["location"]["uri"] == uri.as_str());
            let places: Vec<Value> = related.map(|r| r["location"].clone()).collect();
            common::locations(&places.into())
        };
        let operation = "args: () → {IO} List Text";
        let (line, column) = common::start_of(&read, operation, 0);
        assert_eq!(noted(&s), [(line, column)], "{:?}", s.diagnostics);
        s.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1, "text": read}}),
        );
        // The program is edited each time, for its error to be published
        // again.
        let mut version = 1;
        let mut with_library = |s: &mut Session, text: &str| {
            version += 1;
            s.notify(
                "textDocument/didChange",
                json!({"textDocument": {"uri": uri, "version": version},
                       "contentChanges": [{"text": text}]}),
            );
            let edited = format!("{program}-- {version}\n");
            s.notify(
                "textDocument/didChange",
                json!({"textDocument": {"uri": URI, "version": version},
                       "contentChanges": [{"text": edited}]}),
            );
            s.settle();
            assert!(!s.diagnostics.is_empty());
            noted(s)
        };
        let down = format!("-- One line,\n-- and another.\n{read}");
        assert_eq!(with_library(&mut s, &down), [(line + 2, column)]);
        let edited = read.replacen(operation, "args: () → {IO} List (Text)", 1);
        assert_eq!(with_library(&mut s, &edited), [(line, column)]);
        let gone = read.replacen(operation, "arguments: () → {IO} List Text", 1);
        let ability = common::start_of(&read, "ability IO", 0);
        let ability = (ability.0, ability.1 + "ability ".len() as u64);
        assert_eq!(with_library(&mut s, &gone), [ability]);
        let all_gone = gone.replacen("ability IO", "ability Other", 1);
        assert_eq!(with_library(&mut s, &all_gone), []);
        assert_eq!(with_library(&mut s, &read), [(line, column)]);
    });
}

/// SW-9284: a note already shown moves with the library file's text, with no
/// edit of the program: as it is typed in, and back when it is closed.
#[test]
fn a_note_shown_moves_when_only_the_library_file_is_edited() {
    big_stack(|| {
        let mut s =
            Session::open("namespace Demo\nimport Std (IO)\n\ntype Bare = { value: args }\n");
        let (uri, read) = library_file("core/IO.sw");
        let noted = |s: &Session| -> Vec<(u64, u64)> {
            let related = (s.diagnostics.iter())
                .filter_map(|d| d["relatedInformation"].as_array())
                .flatten()
                .filter(|r| r["location"]["uri"] == uri.as_str());
            let places: Vec<Value> = related.map(|r| r["location"].clone()).collect();
            common::locations(&places.into())
        };
        let (line, column) = common::start_of(&read, "args: () → {IO} List Text", 0);
        let messages = |s: &Session| -> Vec<Value> {
            s.diagnostics.iter().map(|d| d["message"].clone()).collect()
        };
        let said = messages(&s);
        assert_eq!(noted(&s), [(line, column)]);
        s.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "stitchwort", "version": 1,
                   "text": format!("-- One line.\n{read}")}}),
        );
        s.settle();
        assert_eq!(noted(&s), [(line + 1, column)]);
        s.notify(
            "textDocument/didChange",
            json!({"textDocument": {"uri": uri, "version": 2},
                   "contentChanges": [{"text": format!("-- One line,\n-- and another.\n{read}")}]}),
        );
        s.settle();
        assert_eq!(noted(&s), [(line + 2, column)]);
        s.notify(
            "textDocument/didClose",
            json!({"textDocument": {"uri": uri}}),
        );
        s.settle();
        assert_eq!(noted(&s), [(line, column)]);
        assert_eq!(messages(&s), said);
    });
}

/// The hover at the first `needle` of `text`, which must elaborate: a
/// source with errors can give no hover at all, which would pass for a
/// hover that finds nothing.
fn hover_at(s: &mut Session, text: &str, needle: &str) -> Value {
    let errors: Vec<&Value> = s
        .diagnostics
        .iter()
        .filter(|d| d["severity"] == 1)
        .collect();
    assert!(
        errors.is_empty(),
        "hover on a source with errors: {errors:?}"
    );
    hover_at_despite_errors(s, text, needle)
}

/// [`hover_at`] for a test of what hover shows in a source that has errors.
fn hover_at_despite_errors(s: &mut Session, text: &str, needle: &str) -> Value {
    let offset = text.find(needle).expect("in the text") + needle.len() / 2;
    let before = &text[..offset];
    let line = before.matches('\n').count();
    let character = before.rsplit('\n').next().unwrap_or("").chars().count();
    s.request(
        "textDocument/hover",
        json!({"textDocument": {"uri": URI},
               "position": {"line": line, "character": character}}),
    )
}

/// The hover text at the `at`th character of the first `needle` in `text`.
fn hover_in(s: &mut Session, text: &str, needle: &str, at: usize) -> String {
    let offset = text.find(needle).expect("in the text") + at;
    let before = &text[..offset];
    let line = before.matches('\n').count();
    let character = before.rsplit('\n').next().unwrap_or("").chars().count();
    hover_text(s, json!({"line": line, "character": character}))
}

/// A pattern variable the body never uses shows its type on hover, as a
/// used one does, in a `match` arm, a definition's clause and a destructuring
/// `let` (SW-1500).
#[test]
fn hover_on_an_unused_pattern_binder_shows_its_type() {
    big_stack(|| {
        let text = "namespace Demo\nimport Std (Bool, Nat, Text)\n\ndef arm (p: (Nat, Text)): Text :=\n  match p with\n    | (armA, armB) => armB\n\ndef clause: (Nat, Text) -> Text\n  | (clauseA, clauseB) => clauseB\n\ndef destructure (p: (Nat, Text)): Text :=\n  let (letA, letB) := p\n  letB\n";
        let mut s = Session::open(text);
        let errors: Vec<&Value> = s
            .diagnostics
            .iter()
            .filter(|d| d["severity"] == 1)
            .collect();
        assert!(errors.is_empty(), "{errors:?}");
        for (used, unused) in [
            ("armB) =>", "armA"),
            ("clauseB) =>", "clauseA"),
            ("letB) :=", "letA"),
        ] {
            let shown = hover_in(&mut s, text, used, 1);
            assert!(shown.contains("Text"), "{used}: {shown}");
            let shown = hover_in(&mut s, text, unused, 1);
            assert!(shown.contains("Nat"), "{unused}: {shown}");
        }
    });
}

/// The same for a constructor's argument (SW-1500).
#[test]
fn hover_on_an_unused_constructor_argument_shows_its_type() {
    big_stack(|| {
        let text = "namespace Demo\nimport Std (Nat, Option)\n\ndef f (o: Option Nat): Nat :=\n  match o with\n    | Some unusedValue => 1\n    | None => 0\n";
        let mut s = Session::open(text);
        let shown = hover_in(&mut s, text, "unusedValue", 2);
        assert!(shown.contains("Nat"), "{shown}");
    });
}

/// A long left-nested sum of stuck terms under `algebra` (SW-1936) gives the
/// server its diagnostics and a hover instead of overflowing its stack. The
/// source is generated here; the CLI check of the same file is clean too.
#[test]
fn a_deep_stuck_sum_under_algebra_neither_crashes_nor_stops_the_server() {
    big_stack(|| {
        let sum = vec!["h a"; 30_000].join(" + ");
        let text = format!(
            "namespace Demo\n\ntheorem t ∀ (h: Nat -> Nat) (a: Nat): 0 + {sum} = {sum} := algebra []\n"
        );
        let mut s = Session::open(&text);
        let errors: Vec<&Value> = s
            .diagnostics
            .iter()
            .filter(|d| d["severity"] == 1 && d["code"] != "E-RESOURCE")
            .collect();
        assert!(errors.is_empty(), "{errors:?}");
        let found = hover_at_despite_errors(&mut s, &text, "theorem t");
        assert!(found.is_object() || found.is_null(), "{found}");
    });
}

/// A syntax error's label is the bare `here` (SW-1877): the editor shows the
/// message alone, not the message and a line saying `here`.
#[test]
fn a_parse_error_shows_its_message_without_a_here_line() {
    big_stack(|| {
        let s = Session::open("namespace Demo\n\ndef broken: Nat := )\n");
        let parse = s
            .diagnostics
            .iter()
            .find(|d| d["code"] == "E-PARSE")
            .unwrap_or_else(|| panic!("{:?}", s.diagnostics));
        let message = parse["message"].as_str().unwrap();
        assert!(message.starts_with("expected an expression"), "{message}");
        assert!(!message.lines().any(|l| l == "here"), "{message}");
    });
}

#[test]
fn hover_and_semantic_tokens_work_outside_a_declaration_with_an_unclosed_string() {
    big_stack(|| {
        let text = "namespace Demo\n\n\
                    --| Doubles a number.\n\
                    def twice (n: Nat): Nat := n + n\n\
                    \n\
                    def broken: Text := \"never closed\n\
                    \n\
                    def useTwice: Nat := twice 2\n";
        let mut s = Session::open(text);
        assert!(
            s.diagnostics.iter().any(|d| d["code"] == "E-PARSE"),
            "{:?}",
            s.diagnostics
        );
        let hover = hover_at_despite_errors(&mut s, text, "twice 2");
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(shown.contains("twice"), "{hover}");
        assert!(shown.contains("Doubles a number."), "{hover}");
        let symbols = s.request(
            "textDocument/documentSymbol",
            json!({"textDocument": {"uri": URI}}),
        );
        assert!(symbols.to_string().contains("twice"), "{symbols}");
        let tokens = s.request(
            "textDocument/semanticTokens/full",
            json!({"textDocument": {"uri": URI}}),
        );
        assert!(
            !tokens["data"].as_array().unwrap().is_empty(),
            "no semantic tokens: {tokens}"
        );
    });
}

/// The hover on `+` where the `Add` dictionary is supplied by an instance
/// names the supplier a module can write (`Place.instVectorSpace.neg.sub.add`,
/// D4017), not the generated `%instAdd` helper or the interface's method
/// (SW-6409).
#[test]
fn hover_on_an_instance_supplied_add_names_the_supplier() {
    big_stack(|| {
        let text = "namespace Demo\n\
                    import Std (Add, Rat, VectorSpace)\n\
                    \n\
                    type Place = { x: Rat, y: Rat }\n\
                    \n\
                    instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso\n\
                    \n\
                    def Place.of (x y: Rat): Place := { x = x, y = y }\n\
                    \n\
                    def sum (a b: Place): Place := a + b\n";
        let mut s = Session::open(text);
        let hover = hover_at(&mut s, text, "a + b");
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(
            shown.contains("`Place.instVectorSpace.neg.sub.add`"),
            "{hover}"
        );
        assert!(!shown.contains("%instAdd"), "{hover}");
        assert!(!shown.contains("Std.Add.add"), "{hover}");
    });
}

#[test]
fn hover_on_an_open_goal_shows_the_goal_once() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem t (n: Nat): n + 0 = n := ?\n";
        let mut s = Session::open(text);
        let hover = hover_at(&mut s, text, "?");
        println!("HOVER CONTENTS: {hover}");
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert_eq!(shown.matches("n + 0 = n").count(), 1, "{hover}");
        assert!(
            shown.contains("```stitchwort\nn: Nat\n⊢ n + 0 = n\n```"),
            "{hover}"
        );
        assert!(shown.contains("computes to n = n"), "{hover}");
    });
}

#[test]
fn hover_unfolds_the_outermost_not_once() {
    big_stack(|| {
        let text = "namespace Demo\n\
                    import Std (Bool, Void)\n\
                    \n\
                    theorem absurdOne (h: False = True): Void := Bool.falseNotTrue h\n\
                    \n\
                    theorem ordinary (a b: Nat) (h: a = b): a = b := h\n\
                    \n\
                    theorem positive (n: Nat): n + 1 ≠ 0 := ?\n\
                    \n\
                    def usesPositive: (n: Nat) → n + 1 ≠ 0 := positive\n\
                    \n\
                    theorem negation (p: Prop): ¬p := ?\n\
                    \n\
                    def usesNegation: ¬False := negation False\n\
                    \n\
                    theorem andNot (a b: Prop): ¬a ∧ b := ?\n\
                    \n\
                    def usesAndNot: ¬False ∧ False := andNot False False\n\
                    \n\
                    theorem notAnd (a b: Prop): ¬(a ∧ b) := ?\n\
                    \n\
                    def usesNotAnd: ¬(False ∧ False) := notAnd False False\n\
                    \n\
                    def n: Nat := ordinary 1 1 byComputing\n";
        let mut s = Session::open(text);
        let shown = hover_at_despite_errors(&mut s, text, "falseNotTrue");
        let markdown = shown["contents"]["value"].as_str().unwrap_or_default();
        assert!(markdown.contains("False ≠ True"), "{shown}");
        assert!(markdown.contains("that is, False = True → Void"), "{shown}");
        let shown = hover_at_despite_errors(&mut s, text, "ordinary 1");
        let markdown = shown["contents"]["value"].as_str().unwrap_or_default();
        assert!(markdown.contains("a = b"), "{shown}");
        assert!(!markdown.contains("that is,"), "{shown}");
        let shown = hover_at_despite_errors(&mut s, text, ":= positive");
        let markdown = shown["contents"]["value"].as_str().unwrap_or_default();
        assert!(
            markdown.contains("that is, (n: Nat) → n + 1 = 0 → Void"),
            "{shown}"
        );
        let shown = hover_at_despite_errors(&mut s, text, "negation False");
        let markdown = shown["contents"]["value"].as_str().unwrap_or_default();
        assert!(
            markdown.contains("that is, (p: Prop) → p → Void"),
            "{shown}"
        );
        // `(¬a) ∧ b` is an And, not a Not after the parameters.
        let shown = hover_at_despite_errors(&mut s, text, ":= andNot False");
        let markdown = shown["contents"]["value"].as_str().unwrap_or_default();
        assert!(markdown.contains("¬a ∧ b"), "{shown}");
        assert!(!markdown.contains("that is,"), "{shown}");
        let shown = hover_at_despite_errors(&mut s, text, ":= notAnd False");
        let markdown = shown["contents"]["value"].as_str().unwrap_or_default();
        assert!(
            markdown.contains("that is, (a: Prop) → (b: Prop) → a ∧ b → Void"),
            "{shown}"
        );
    });
}

impl Session {
    /// Replaces the document's text, as version `version`, and checks it.
    fn change(&mut self, version: i32, text: &str) {
        self.notify(
            "textDocument/didChange",
            json!({"textDocument": {"uri": URI, "version": version},
                   "contentChanges": [{"text": text}]}),
        );
        self.settle();
    }

    /// The completion items at the end of the line `line`, as the editor
    /// asks while a name is typed; with `trigger`, just after it was typed.
    fn complete_at_end(&mut self, text: &str, line: usize, trigger: Option<&str>) -> Vec<Value> {
        let found = self.complete_list(text, line, trigger);
        let items = found.get("items").unwrap_or(&found);
        items.as_array().cloned().unwrap_or_default()
    }

    /// [`Session::complete_at_end`], the whole answer.
    fn complete_list(&mut self, text: &str, line: usize, trigger: Option<&str>) -> Value {
        let character = text.lines().nth(line).unwrap().chars().count();
        let context = match trigger {
            Some(c) => json!({"triggerKind": 2, "triggerCharacter": c}),
            None => json!({"triggerKind": 1}),
        };
        let typed = text.lines().nth(line).unwrap();
        let after_dot = typed
            .trim_end_matches(|c: char| c.is_alphanumeric())
            .ends_with('.');
        let params = json!({"textDocument": {"uri": URI},
               "position": {"line": line, "character": character},
               "context": context});
        match after_dot {
            true => self.request_searched("textDocument/completion", params),
            false => self.request("textDocument/completion", params),
        }
    }
}

fn labels(items: &[Value]) -> Vec<&str> {
    items.iter().map(|i| i["label"].as_str().unwrap()).collect()
}

/// The labels in the order the editor lists them: by `sortText`.
fn in_order(items: &[Value]) -> Vec<&str> {
    let mut items: Vec<&Value> = items.iter().collect();
    items.sort_by_key(|i| i["sortText"].as_str().unwrap_or(""));
    items.iter().map(|i| i["label"].as_str().unwrap()).collect()
}

fn item<'i>(items: &'i [Value], label: &str) -> &'i Value {
    items
        .iter()
        .find(|i| i["label"] == label)
        .unwrap_or_else(|| panic!("no `{label}` in {:?}", labels(items)))
}

const IN_SCOPE: &str = "namespace Demo\nimport Std (Map)\n\n\
    def helper (n: Nat): Nat := n + 1\n\n\
    def f (count: Nat) (m: Map Nat Nat): Nat :=\n  let doubled := count * 2\n  doubled + co\n";

#[test]
fn completion_offers_locals_then_the_namespace_then_imports_and_defaults() {
    big_stack(|| {
        let mut s = Session::open(IN_SCOPE);
        let items = s.complete_at_end(IN_SCOPE, 7, None);
        let shown = labels(&items);
        // The locals bound before the cursor, nearest first.
        assert_eq!(shown[..3], ["doubled", "m", "count"], "{shown:?}");
        assert!(
            item(&items, "count")["detail"]
                .as_str()
                .unwrap()
                .contains("Nat")
        );
        let rank = |label: &str| {
            item(&items, label)["sortText"]
                .as_str()
                .unwrap()
                .to_string()
        };
        assert!(rank("doubled") < rank("helper") && rank("helper") < rank("Map"));
        assert!(rank("helper") < rank("Nat"));
        assert_eq!(item(&items, "helper")["detail"], "def: Nat → Nat");
        // Constructors of a default type, and what the import brings.
        for name in ["Map", "Some", "Cons", "List"] {
            item(&items, name);
        }
        // The rest of a library namespace needs an import.
        assert!(!shown.contains(&"map"), "{shown:?}");
    });
}

#[test]
fn completion_detail_writes_the_file_s_own_types_short() {
    big_stack(|| {
        let text = "namespace Demo\n\ntype Template = { size: Nat }\n\ndef keep (t: Template): List Template := [t]\n\ndef f (t: Template): Nat :=\n  ke\n";
        let mut s = Session::open(text);
        let items = s.complete_at_end(text, 7, None);
        let detail = item(&items, "keep")["detail"].as_str().unwrap().to_string();
        assert!(detail.contains("List Template"), "{detail}");
        assert!(!detail.contains("Demo."), "{detail}");
    });
}

#[test]
fn completion_keeps_the_locals_of_a_declaration_that_does_not_parse() {
    big_stack(|| {
        let mut s = Session::open(IN_SCOPE);
        let broken = IN_SCOPE.replace("doubled + co\n", "doubled + (co\n");
        s.change(2, &broken);
        assert!(
            s.diagnostics.iter().any(|d| d["code"] == "E-PARSE"),
            "{:?}",
            s.diagnostics
        );
        let items = s.complete_at_end(&broken, 7, None);
        assert_eq!(labels(&items)[..3], ["doubled", "m", "count"]);
        item(&items, "helper");
    });
}

const MEMBERS: &str = "namespace Demo\nimport Std (List)\n\n\
    type Shape = { width: Nat, height: Nat }\n\n\
    def Shape.area (s: Shape): Nat := s.width * s.height\n\n\
    def f (xs: List Nat) (s: Shape): Nat :=\n  xs.length + s.area\n";

#[test]
fn completion_after_a_dot_offers_the_receivers_members() {
    big_stack(|| {
        let mut s = Session::open(MEMBERS);
        // Just typed: the text doesn't parse.
        let typing = MEMBERS.replace("  xs.length + s.area\n", "  xs.\n");
        s.change(2, &typing);
        let items = s.complete_at_end(&typing, 8, Some("."));
        let shown = labels(&items);
        for name in ["length", "map", "filter"] {
            item(&items, name);
        }
        // Not what takes no list first, nor a constructor.
        assert!(
            !shown.contains(&"Cons") && !shown.contains(&"replicate"),
            "{shown:?}"
        );
        // Functions before theorems, shorter names first, then by name.
        let ordered = in_order(&items);
        let at = |name: &str| ordered.iter().position(|l| *l == name).unwrap();
        assert!(
            at("map") < at("filter") && at("filter") < at("length"),
            "{ordered:?}"
        );
        assert!(at("length") < 60, "{ordered:?}");
        assert!(ordered[..3].iter().all(|l| l.len() <= 3), "{ordered:?}");
        // Theorems wait for a first letter; the client asks again then.
        assert!(!shown.contains(&"lengthMap"), "{shown:?}");
        let list = s.complete_list(&typing, 8, Some("."));
        assert_eq!(list["isIncomplete"], true);
        let typed = MEMBERS.replace("  xs.length + s.area\n", "  xs.len\n");
        s.change(3, &typed);
        let list = s.complete_list(&typed, 8, None);
        assert_eq!(list["isIncomplete"], false);
        let items = list["items"].as_array().unwrap();
        let ordered = in_order(items);
        let at = |name: &str| ordered.iter().position(|l| *l == name).unwrap();
        assert!(at("length") < at("lengthMap"), "{ordered:?}");
        // A record: its fields first, then its namespace's functions.
        let typing = MEMBERS.replace("  xs.length + s.area\n", "  s.\n");
        s.change(4, &typing);
        let items = s.complete_at_end(&typing, 8, Some("."));
        assert_eq!(&in_order(&items)[..3], ["width", "height", "area"]);
    });
}

#[test]
fn completion_after_a_namespace_offers_its_members() {
    big_stack(|| {
        let mut s = Session::open(MEMBERS);
        let typing = MEMBERS.replace("  xs.length + s.area\n", "  List.\n");
        s.change(2, &typing);
        let items = s.complete_at_end(&typing, 8, Some("."));
        for name in ["length", "map", "Cons", "replicate"] {
            item(&items, name);
        }
        let typing = MEMBERS.replace("  xs.length + s.area\n", "  Std.\n");
        s.change(3, &typing);
        let items = s.complete_at_end(&typing, 8, Some("."));
        for name in ["List", "Nat", "Map"] {
            item(&items, name);
        }
    });
}

/// A member named by a keyword is offered after a `.`, and once chosen the
/// file parses: a keyword right after a single `.` is a name (SW-6271).
#[test]
fn completion_after_a_dot_offers_a_keyword_named_member() {
    big_stack(|| {
        let source = "namespace Demo\n\n\
            type Step = { size: Nat }\n\n\
            def Step.then (a: Step) (b: Step): Step := { size = a.size + b.size }\n\n\
            def f (s: Step): Step :=\n  s.then s\n";
        let mut s = Session::open(source);
        let typing = source.replace("  s.then s\n", "  s.\n");
        s.change(2, &typing);
        let items = s.complete_at_end(&typing, 7, Some("."));
        item(&items, "then");
        s.change(3, source);
        let errors: Vec<_> = s
            .diagnostics
            .iter()
            .filter(|d| d["severity"] == 1)
            .collect();
        assert!(errors.is_empty(), "{errors:?}");
    });
}

/// `src/Demo.sw` (`Proj.Main`, which imports `Proj.Base`) open in a
/// project with namespaces it doesn't import: `Proj.Other`, and
/// `Proj.Uses`, which imports it.
fn open_in_project(main: &str) -> Session {
    open_in_project_with(
        main,
        "namespace Proj.Other\n\ndef zephyr: Nat := 1\n\ndef zenith (k n: Nat): Nat := k * n\n",
    )
}

/// [`open_in_project`] with `other` as `src/Other.sw`.
fn open_in_project_with(main: &str, other: &str) -> Session {
    let memory = cached_memory();
    let files = [
        ("src/Demo.sw", main),
        (
            "src/Base.sw",
            "namespace Proj.Base\n\ntype Box = { size: Nat }\n\ndef Box.twice (b: Box): Nat := b.size * 2\n",
        ),
        ("src/Other.sw", other),
        (
            "src/Uses.sw",
            "namespace Proj.Uses\nimport Proj.Main (f)\n\ndef gather: Nat := 2\n",
        ),
        (
            "src/Sub.sw",
            "namespace Proj.Other.Sub\n\ndef deep: Nat := 3\n",
        ),
    ];
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    Session::open_in(main, json!({}), Options::new(STACK), memory)
}

#[test]
fn completion_after_a_dot_in_a_project_checks_only_what_the_namespace_needs() {
    big_stack(|| {
        let main = "namespace Proj.Main\nimport Proj.Base (Box)\n\n\
            def f (b: Box): Nat := b.twice\n";
        let mut s = open_in_project(main);
        assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
        // A value of a type from a namespace imported.
        let typing = main.replace("b.twice", "b.");
        s.change(2, &typing);
        let items = s.complete_at_end(&typing, 3, Some("."));
        for name in ["twice", "size"] {
            item(&items, name);
        }
        // A project namespace's members, though the file's namespace
        // doesn't use it.
        let typing = main.replace("b.twice", "Proj.Other.");
        s.change(3, &typing);
        let items = s.complete_at_end(&typing, 3, Some("."));
        item(&items, "zephyr");
        // The project's root prefix: its namespaces, though the file
        // doesn't use them.
        let typing = main.replace("b.twice", "Proj.");
        s.change(4, &typing);
        let items = s.complete_at_end(&typing, 3, Some("."));
        for name in ["Base", "Other", "Main"] {
            assert_eq!(item(&items, name)["kind"], 9, "{:?}", labels(&items));
        }
        // A prefix relative to the file's namespace (`Other.` for
        // `Proj.Other.`) lists the namespaces under it, as the full one.
        let typing = main.replace("b.twice", "Other.");
        s.change(5, &typing);
        let items = s.complete_at_end(&typing, 3, Some("."));
        assert_eq!(item(&items, "Sub")["kind"], 9, "{:?}", labels(&items));
        // A name of a namespace the file doesn't import comes with the
        // import, unless that namespace uses this one (a cycle).
        let typing = format!("{main}def h: Nat := zep\n");
        s.change(6, &typing);
        let items = s.complete_at_end(&typing, 4, None);
        let found = item(&items, "zephyr");
        assert_eq!(
            found["labelDetails"]["description"],
            "import Proj.Other (zephyr)"
        );
        assert_eq!(
            found["additionalTextEdits"][0]["newText"],
            "import Proj.Other (zephyr)\n"
        );
        // Its type is shown as written, though the namespace isn't checked.
        assert_eq!(found["detail"], "def: Nat");
        let typing = format!("{main}def h: Nat := zen\n");
        s.change(8, &typing);
        let items = s.complete_at_end(&typing, 4, None);
        assert_eq!(item(&items, "zenith")["detail"], "def: (k n: Nat): Nat");
        let typing = format!("{main}def h: Nat := ga\n");
        s.change(7, &typing);
        let items = s.complete_at_end(&typing, 4, None);
        assert!(!labels(&items).contains(&"gather"), "{:?}", labels(&items));
    });
}

#[test]
fn a_projects_own_name_is_offered_before_the_librarys_of_the_same_name() {
    big_stack(|| {
        let main = "namespace Proj.Main\nimport Proj.Base (Box)\n\n\
            def f (b: Box): Nat := b.twice\n";
        // `value` is also a name of std's `Std.Parse.Located`.
        let mut s = open_in_project_with(main, "namespace Proj.Other\n\ndef value: Nat := 1\n");
        let typing = format!("{main}def h: Nat := va\n");
        s.change(2, &typing);
        let items = s.complete_at_end(&typing, 4, None);
        let imports: Vec<(&str, &str)> = {
            let mut found: Vec<&Value> = items.iter().filter(|i| i["label"] == "value").collect();
            found.sort_by_key(|i| i["sortText"].as_str().unwrap_or(""));
            found
                .iter()
                .map(|i| {
                    let d = i["labelDetails"]["description"].as_str().unwrap();
                    (d, i["sortText"].as_str().unwrap())
                })
                .collect()
        };
        assert_eq!(
            imports.first().map(|(d, _)| *d),
            Some("import Proj.Other (value)"),
            "{imports:?}"
        );
    });
}

#[test]
fn completing_a_name_that_needs_an_import_adds_it() {
    big_stack(|| {
        let text = "namespace Demo\nimport Std (List)\n\ndef f (n: Nat): Nat := n\n";
        let mut s = Session::open(text);
        let typing = format!("{text}def g: Nat := Ma\n");
        s.change(2, &typing);
        let items = s.complete_at_end(&typing, 4, None);
        let map = item(&items, "Map");
        assert_eq!(map["labelDetails"]["description"], "import Std (Map)");
        let edit = &map["additionalTextEdits"][0];
        assert_eq!(edit["newText"], ", Map");
        assert_eq!(edit["range"]["start"], json!({"line": 1, "character": 16}));
        // A library function in a namespace: its own import.
        let typing = format!("{text}def g: List Nat := sortW\n");
        s.change(3, &typing);
        let items = s.complete_at_end(&typing, 4, None);
        let found = item(&items, "sortWith");
        assert_eq!(
            found["labelDetails"]["description"],
            "import Std.List (sortWith)"
        );
        // One character is not enough to offer them.
        let typing = format!("{text}def g: Nat := M\n");
        s.change(4, &typing);
        let items = s.complete_at_end(&typing, 4, None);
        assert!(!labels(&items).contains(&"Map"));
    });
}

/// `text` with the first quick fix for its non-exhaustive match applied,
/// opened in `s` (one session serves every case: opening one replays the
/// library).
fn filled(s: &mut Session, version: i32, text: &str) -> String {
    s.change(version, text);
    let d = s
        .diagnostics
        .iter()
        .find(|d| d["code"] == "E-NONEXHAUSTIVE")
        .unwrap_or_else(|| panic!("{:?}", s.diagnostics))
        .clone();
    let actions = s.request(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": URI}, "range": d["range"],
               "context": {"diagnostics": [d]}}),
    );
    let action = &actions[0];
    assert!(
        action["title"]
            .as_str()
            .unwrap()
            .starts_with("Add the missing arm"),
        "{action}"
    );
    let edit = &action["edit"]["documentChanges"][0]["edits"][0];
    let command = &action["command"];
    assert_eq!(command["command"], "stitchwort.selectRange", "{action}");
    let (line, character) = (
        edit["range"]["start"]["line"].as_u64().unwrap() as usize,
        edit["range"]["start"]["character"].as_u64().unwrap() as usize,
    );
    let offset: usize = text
        .split_inclusive('\n')
        .take(line)
        .map(str::len)
        .sum::<usize>()
        + character;
    let mut out = text.to_string();
    out.insert_str(offset, edit["newText"].as_str().unwrap());
    out
}

#[test]
fn a_non_exhaustive_match_gets_its_missing_arms_added() {
    big_stack(|| {
        let mut s = Session::open("namespace Demo\n");
        // Equations on an Option.
        assert_eq!(
            filled(
                &mut s,
                2,
                "namespace Demo\n\ndef b: Option Nat -> Nat\n  | Some n => n\n"
            ),
            "namespace Demo\n\ndef b: Option Nat -> Nat\n  | Some n => n\n  | None => ?\n"
        );
        // A list: the rest gets a name, and the head avoids the names in use.
        assert_eq!(
            filled(
                &mut s,
                3,
                "namespace Demo\n\ndef f (x: Nat): List Nat -> Nat\n  | [] => x\n  | [y] => y\n"
            ),
            "namespace Demo\n\ndef f (x: Nat): List Nat -> Nat\n  | [] => x\n  | [y] => y\n  | [z, w, ..xs] => ?\n"
        );
        // A user type: the declared field names.
        assert_eq!(
            filled(
                &mut s,
                4,
                "namespace Demo\n\ntype Shape =\n  | Dot (ref: Nat)\n  | Circle (ref: Nat) (text: Text)\n\ndef a: Shape -> Nat\n  | Dot r => r\n\ndef z: Nat := 0\n"
            ),
            "namespace Demo\n\ntype Shape =\n  | Dot (ref: Nat)\n  | Circle (ref: Nat) (text: Text)\n\ndef a: Shape -> Nat\n  | Dot r => r\n  | Circle ref text => ?\n\ndef z: Nat := 0\n"
        );
        // A nested pattern in a tuple, and a `match` expression.
        assert_eq!(
            filled(
                &mut s,
                5,
                "namespace Demo\n\ndef n (xs: List Nat): Nat := 1 + match xs with\n  | [] => 0\n"
            ),
            "namespace Demo\n\ndef n (xs: List Nat): Nat := 1 + match xs with\n  | [] => 0\n  | [x, ..xs1] => ?\n"
        );
    });
}

/// The quick fixes for the non-exhaustive match in `text` (opened in `s`),
/// as `(title, text with the fix's edit applied)`.
fn missing_arm_fixes(s: &mut Session, version: i32, text: &str) -> Vec<(String, String)> {
    s.change(version, text);
    let d = s
        .diagnostics
        .iter()
        .find(|d| d["code"] == "E-NONEXHAUSTIVE")
        .unwrap_or_else(|| panic!("{:?}", s.diagnostics))
        .clone();
    let actions = s.request(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": URI}, "range": d["range"],
               "context": {"diagnostics": [d]}}),
    );
    let mut out = Vec::new();
    for action in actions.as_array().unwrap() {
        let edit = &action["edit"]["documentChanges"][0]["edits"][0];
        let line = edit["range"]["start"]["line"].as_u64().unwrap() as usize;
        let character = edit["range"]["start"]["character"].as_u64().unwrap() as usize;
        let offset: usize = text
            .split_inclusive('\n')
            .take(line)
            .map(str::len)
            .sum::<usize>()
            + character;
        let mut applied = text.to_string();
        applied.insert_str(offset, edit["newText"].as_str().unwrap());
        out.push((action["title"].as_str().unwrap().to_string(), applied));
    }
    out
}

#[test]
fn missing_arms_that_bind_nothing_are_also_offered_as_one_or_pattern() {
    big_stack(|| {
        let mut s = Session::open("namespace Demo\n");
        let text = "namespace Demo\n\ntype Colour = | Red | Green | Blue | Black\n\n\
                    def warm: Colour -> Bool\n  | Red => True\n";
        let fixes = missing_arm_fixes(&mut s, 2, text);
        let titles: Vec<&str> = fixes.iter().map(|(t, _)| t.as_str()).collect();
        // The one-arm-each fix stays first.
        assert_eq!(
            titles,
            [
                "Add the missing arms",
                "Add the missing arms as one or-pattern"
            ]
        );
        assert!(
            fixes[0]
                .1
                .ends_with("  | Green => ?\n  | Blue => ?\n  | Black => ?\n")
        );
        let or = &fixes[1].1;
        assert_eq!(
            or,
            &format!("{text}  | Green | Blue | Black => ?\n"),
            "{or}"
        );
        // The edited text still parses and has no missing cases.
        s.change(3, or);
        let codes: Vec<&str> = s
            .diagnostics
            .iter()
            .filter_map(|d| d["code"].as_str())
            .collect();
        assert!(
            !codes
                .iter()
                .any(|c| *c == "E-NONEXHAUSTIVE" || c.starts_with("E-PARSE")),
            "{codes:?}"
        );
    });
}

#[test]
fn missing_arms_that_bind_names_or_two_columns_get_no_or_pattern() {
    big_stack(|| {
        let mut s = Session::open("namespace Demo\n");
        // One missing arm binds a field.
        let shapes = "namespace Demo\n\ntype Shape = | Dot | Line | Circle (r: Nat)\n\n\
                      def a: Shape -> Nat\n  | Dot => 0\n";
        let fixes = missing_arm_fixes(&mut s, 2, shapes);
        let titles: Vec<&str> = fixes.iter().map(|(t, _)| t.as_str()).collect();
        assert_eq!(titles, ["Add the missing arms"], "{fixes:?}");
        // A single missing arm has nothing to join.
        let one = "namespace Demo\n\ndef b: Option Nat -> Nat\n  | Some n => n\n";
        let fixes = missing_arm_fixes(&mut s, 3, one);
        assert_eq!(fixes.len(), 1, "{fixes:?}");
        // Two columns: `|` binds tighter than `,`.
        let two = "namespace Demo\n\ndef c: Bool -> Bool -> Nat\n  | True, True => 1\n";
        let fixes = missing_arm_fixes(&mut s, 4, two);
        assert!(
            fixes.iter().all(|(t, _)| !t.contains("or-pattern")),
            "{fixes:?}"
        );
    });
}

/// The code action at a proof goal runs no search (D3519) and queues none
/// (SW-2959): the splits come from the published goal and the list answers
/// at once, ending with "Search for a proof", whose command then runs the
/// search and answers the candidates.
#[test]
fn a_code_action_on_a_goal_offers_a_search_that_runs_when_asked() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem f (o: Option (Option Nat)): o = o := ?\n";
        let mut s = Session::open(text);
        let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
        let at = json!({"textDocument": {"uri": URI},
                        "range": {"start": {"line": 2, "character": character},
                                  "end": {"line": 2, "character": character}},
                        "context": {"diagnostics": []}});
        let actions = s.request_any("textDocument/codeAction", at);
        assert!(s.server.take_searches().is_empty(), "queued a search");
        let actions = actions.as_array().unwrap_or_else(|| panic!("{actions}"));
        let titles: Vec<&str> = actions
            .iter()
            .map(|a| a["title"].as_str().unwrap())
            .collect();
        assert!(titles.contains(&"Split on `o`"), "{titles:?}");
        assert!(
            titles.iter().all(|t| !t.starts_with("Replace ? with")),
            "{titles:?}"
        );
        assert_eq!(titles.last(), Some(&"Search for a proof"), "{titles:?}");
        let search = actions
            .iter()
            .find(|a| a["title"] == "Search for a proof")
            .unwrap_or_else(|| panic!("{titles:?}"));
        assert_eq!(search["command"]["command"], "stitchwort.searchProof");

        let answer = s.request_searched(
            "workspace/executeCommand",
            json!({"command": search["command"]["command"],
                   "arguments": search["command"]["arguments"]}),
        );
        let proofs = answer["proofs"]
            .as_array()
            .unwrap_or_else(|| panic!("{answer}"));
        assert!(
            proofs.iter().any(|p| p["title"]
                .as_str()
                .is_some_and(|t| t.starts_with("Replace ? with `byComputing`"))),
            "{proofs:?}"
        );
        // `byComputing` closes it, so it is the only proof offered (SW-2966).
        assert_eq!(proofs.len(), 1, "{proofs:?}");
        assert_eq!(
            answer["range"]["start"],
            json!({"line": 2, "character": character})
        );
        assert_eq!(answer["version"], 1);
    });
}

/// The search's time is for the search: the one-off work before it (the
/// library's put-off equations, seconds on a cold start) doesn't use it up,
/// so the ladder still answers with `byComputing` alone (SW-4974; under load
/// the setup alone passed the 5 s and the full search ran).
#[test]
fn a_searchs_time_does_not_include_its_setup() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem f (o: Option (Option Nat)): o = o := ?\n";
        let mut s = Session::open_searching_for(text, std::time::Duration::from_millis(500));
        let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
        let at = json!({"textDocument": {"uri": URI},
                        "range": {"start": {"line": 2, "character": character},
                                  "end": {"line": 2, "character": character}},
                        "context": {"diagnostics": []}});
        let actions = s.request_any("textDocument/codeAction", at);
        let search = actions
            .as_array()
            .unwrap()
            .iter()
            .find(|a| a["title"] == "Search for a proof")
            .unwrap();
        let answer = s.request_searched(
            "workspace/executeCommand",
            json!({"command": search["command"]["command"],
                   "arguments": search["command"]["arguments"]}),
        );
        let proofs = answer["proofs"].as_array().unwrap();
        assert_eq!(proofs.len(), 1, "{proofs:?}");
    });
}

/// A client that shows progress is shown the proof search running, from the
/// command being picked to its answer.
#[test]
fn a_proof_search_reports_progress_to_a_client_that_shows_it() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem f (o: Option Nat): o = o := ?\n";
        let mut s = Session::open_with(
            text,
            json!({"window": {"workDoneProgress": true},
                   "workspace": {"workspaceEdit": {"documentChanges": true}}}),
        );
        let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
        let range = json!({"start": {"line": 2, "character": character},
                           "end": {"line": 2, "character": character + 1}});
        let answer = s.request_searched(
            "workspace/executeCommand",
            json!({"command": "stitchwort.searchProof",
                   "arguments": [{"uri": URI, "range": range}]}),
        );
        assert!(answer["proofs"].is_array(), "{answer}");
        s.settle();
        assert!(
            s.asked
                .iter()
                .any(|m| m == "window/workDoneProgress/create"),
            "{:?}",
            s.asked
        );
    });
}

/// "Search for a proof" is offered only on a `?` whose expected type is a
/// proposition (SW-2917): a theorem's goal, not a `def`'s body, where the
/// expected type is data (`Nat`). The command refuses the program hole too.
/// A `?` is answered at once, with the search offered as a command to run
/// when picked (D3519).
#[test]
fn a_code_action_offers_a_proof_search_only_on_a_proof_goal() {
    big_stack(|| {
        let text =
            "namespace Demo\n\ndef f (n: Nat): Nat := ?\n\ntheorem t (n: Nat): n + 0 = n := ?\n";
        let mut s = Session::open(text);
        let at = |line: usize| text.lines().nth(line).unwrap().find('?').unwrap() as u32;
        let code_action = |s: &mut Session, line: u32, character: u32| {
            s.request_any(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI},
                       "range": {"start": {"line": line, "character": character},
                                 "end": {"line": line, "character": character}},
                       "context": {"diagnostics": []}}),
            )
        };
        let titles = |actions: &Value| -> Vec<String> {
            actions
                .as_array()
                .map(|all| {
                    all.iter()
                        .map(|a| a["title"].as_str().unwrap().to_string())
                        .collect()
                })
                .unwrap_or_default()
        };
        let program = code_action(&mut s, 2, at(2));
        let offered = titles(&program);
        assert!(
            !offered.iter().any(|t| t == "Search for a proof"),
            "a program ?: {offered:?}"
        );
        // The command refuses it as well.
        let id = s.next_id;
        s.next_id += 1;
        let message = json!({"jsonrpc": "2.0", "id": id, "method": "workspace/executeCommand",
            "params": {"command": "stitchwort.searchProof", "arguments": [{
                "uri": URI,
                "range": {"start": {"line": 2, "character": at(2)},
                          "end": {"line": 2, "character": at(2) + 1}}}]}});
        let replies: Vec<Value> = s
            .server
            .receive(&message.to_string())
            .iter()
            .map(|m| serde_json::from_str(m).unwrap())
            .collect();
        let reply = replies.iter().find(|m| m["id"] == id).unwrap();
        assert_eq!(reply["error"]["message"], "not a proof goal", "{reply}");
        assert!(
            s.server.take_searches().is_empty(),
            "the program ? was searched"
        );

        let proof = code_action(&mut s, 4, at(4));
        let offered = titles(&proof);
        assert!(
            offered.iter().any(|t| t == "Search for a proof"),
            "a proof ?: {offered:?}"
        );
    });
}

/// The search command refuses to start from a `?` that has moved.
#[test]
fn the_search_command_on_a_moved_goal_is_refused() {
    big_stack(|| {
        let text =
            "namespace Demo\n\ndef f: Option (Option Nat) -> Nat\n  | Some o => ?\n  | None => 0\n";
        let mut s = Session::open(text);
        let typed = text.replace("namespace Demo\n", "namespace Demo\n-- note\n");
        s.change(2, &typed);
        let id = s.next_id;
        s.next_id += 1;
        let message = json!({"jsonrpc": "2.0", "id": id, "method": "workspace/executeCommand",
            "params": {"command": "stitchwort.searchProof", "arguments": [{
                "uri": URI,
                "range": {"start": {"line": 3, "character": 14},
                          "end": {"line": 3, "character": 15}}}]}});
        let replies: Vec<Value> = s
            .server
            .receive(&message.to_string())
            .iter()
            .map(|m| serde_json::from_str(m).unwrap())
            .collect();
        let reply = replies.iter().find(|m| m["id"] == id).unwrap();
        assert!(reply["error"]["message"].is_string(), "{reply}");
        assert!(s.server.take_searches().is_empty());
    });
}

#[test]
fn a_variable_of_an_arm_splits_into_its_types_constructors() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef f: Option (Option Nat) -> Nat\n  | Some o => ?\n  | None => 0\n\ndef g: List Nat -> Nat\n  | xs => 0\n";
        let mut s = Session::open(text);
        let split = |s: &mut Session, line: u32, character: u32| {
            let actions = s.request_searched(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI},
                       "range": {"start": {"line": line, "character": character},
                                 "end": {"line": line, "character": character}},
                       "context": {"diagnostics": []}}),
            );
            let action = actions
                .as_array()
                .and_then(|a| {
                    a.iter()
                        .find(|a| a["title"].as_str().is_some_and(|t| t.starts_with("Split")))
                })
                .unwrap_or_else(|| panic!("{actions}"))
                .clone();
            (
                action["title"].as_str().unwrap().to_string(),
                action["edit"]["documentChanges"][0]["edits"][0]["newText"]
                    .as_str()
                    .unwrap()
                    .to_string(),
            )
        };
        let (title, new_text) = split(&mut s, 3, 9);
        assert_eq!(title, "Split `o` into its cases");
        assert_eq!(new_text, "  | Some None => ?\n  | Some (Some value) => ?");
        let (_, new_text) = split(&mut s, 7, 4);
        assert_eq!(new_text, "  | [] => 0\n  | [x, ..xs] => 0");
    });
}

/// The titles of the "Split" actions at `line`, `character` of `text`
/// (opened in `s` as `version`), and the text with the one called `title`
/// applied.
fn split_at(
    s: &mut Session,
    version: i32,
    text: &str,
    (line, character): (u32, u32),
    title: &str,
) -> (Vec<String>, Option<String>) {
    s.change(version, text);
    let actions = s.request_any(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": URI},
               "range": {"start": {"line": line, "character": character},
                         "end": {"line": line, "character": character}},
               "context": {"diagnostics": []}}),
    );
    let actions = actions.as_array().cloned().unwrap_or_default();
    let titles = actions
        .iter()
        .filter_map(|a| a["title"].as_str())
        .filter(|t| t.starts_with("Split"))
        .map(str::to_string)
        .collect();
    let action = actions.iter().find(|a| a["title"] == title);
    let applied = action.and_then(|a| s.pick(a).ok()).map(|a| {
        let a = &a;
        let mut edits = a["edit"]["documentChanges"][0]["edits"]
            .as_array()
            .unwrap()
            .clone();
        let offset = |p: &Value| -> usize {
            let line = p["line"].as_u64().unwrap() as usize;
            let character = p["character"].as_u64().unwrap() as usize;
            let start: usize = text.split_inclusive('\n').take(line).map(str::len).sum();
            let units = text[start..].encode_utf16().take(character);
            let before: String = char::decode_utf16(units).map(Result::unwrap).collect();
            start + before.len()
        };
        edits.sort_by_key(|e| std::cmp::Reverse(offset(&e["range"]["start"])));
        let mut out = text.to_string();
        for e in edits {
            out.replace_range(
                offset(&e["range"]["start"])..offset(&e["range"]["end"]),
                e["newText"].as_str().unwrap(),
            );
        }
        // A split that keeps the code has no new `?` to go to.
        if !a["command"].is_null() {
            assert_cursor_on_new_hole(a, &out);
        } else {
            assert!(!out.contains("=> ?"), "no cursor: {a}");
        }
        out
    });
    (titles, applied)
}

/// The line of the `?` the action called `title` asks the client to select.
fn cursor_line(
    s: &mut Session,
    version: i32,
    text: &str,
    (line, character): (u32, u32),
    title: &str,
) -> usize {
    s.change(version, text);
    let actions = s.request_any(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": URI},
               "range": {"start": {"line": line, "character": character},
                         "end": {"line": line, "character": character}},
               "context": {"diagnostics": []}}),
    );
    let action = actions
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["title"] == title)
        .unwrap();
    action["command"]["arguments"][0]["range"]["start"]["line"]
        .as_u64()
        .unwrap() as usize
}

/// That `action` asks the client to select a `?` of `after` (the text with
/// its edit applied), and returns the line it is on.
fn assert_cursor_on_new_hole(action: &Value, after: &str) -> usize {
    let command = &action["command"];
    assert_eq!(command["command"], "stitchwort.selectRange", "{action}");
    let range = &command["arguments"][0]["range"];
    let line = range["start"]["line"].as_u64().unwrap() as usize;
    let (from, to) = (
        range["start"]["character"].as_u64().unwrap() as usize,
        range["end"]["character"].as_u64().unwrap() as usize,
    );
    assert_eq!(
        &after.lines().nth(line).unwrap()[from..to],
        "?",
        "{command}"
    );
    line
}

/// The position of the `n`th `?` of `text`.
fn hole(text: &str, n: usize) -> (u32, u32) {
    let at = text.match_indices('?').nth(n).unwrap().0;
    let line = text[..at].matches('\n').count();
    let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
    (line as u32, (at - start) as u32)
}

fn errors(s: &Session) -> Vec<&Value> {
    s.diagnostics
        .iter()
        .filter(|d| d["severity"] == 1)
        .collect()
}

#[test]
fn a_goal_splits_on_a_variable_and_then_on_another_as_a_new_column() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef andb (b1: Bool) (b2: Bool): Bool := match b1 with\n  | True => b2\n  | False => False\n\ntheorem andbTrueElim2 (b c: Bool) (h: andb b c = True): c = True := ?\n";
        let mut s = Session::open(text);
        let (titles, applied) = split_at(&mut s, 2, text, hole(text, 0), "Split on `b`");
        assert_eq!(titles, ["Split on `b`", "Split on `c`"]);
        let by_b = applied.unwrap();
        let first_arm = by_b.lines().position(|l| l == "  | False => ?").unwrap();
        assert_eq!(
            cursor_line(&mut s, 2, text, hole(text, 0), "Split on `b`"),
            first_arm,
            "the cursor goes to the first new ?"
        );
        assert_eq!(
            by_b,
            "namespace Demo\n\ndef andb (b1: Bool) (b2: Bool): Bool := match b1 with\n  | True => b2\n  | False => False\n\ntheorem andbTrueElim2 (b c: Bool) (h: andb b c = True): c = True := match b with\n  | False => ?\n  | True => ?\n"
        );
        // The cursor on the `?` of the `True` arm: `c` becomes a column.
        let (titles, applied) = split_at(&mut s, 3, &by_b, hole(&by_b, 1), "Split on `c`");
        assert_eq!(titles, ["Split on `c`"], "b is already a scrutinee");
        let by_c = applied.unwrap();
        s.change(4, &by_c);
        assert_eq!(
            by_c,
            "namespace Demo\n\ndef andb (b1: Bool) (b2: Bool): Bool := match b1 with\n  | True => b2\n  | False => False\n\ntheorem andbTrueElim2 (b c: Bool) (h: andb b c = True): c = True := match b, c with\n  | False, _ => ?\n  | True, True => ?\n"
        );
        // `h` is `c = True` once `b` is `True`: no arm for `c = False`.
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
    });
}

#[test]
fn a_split_leaves_out_the_cases_a_hypothesis_rules_out() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem both (b: Bool) (h: b = True): b = True := ?\n";
        let mut s = Session::open(text);
        let (titles, applied) = split_at(&mut s, 2, text, hole(text, 0), "Split on `b`");
        assert_eq!(titles, ["Split on `b`"]);
        assert_eq!(
            applied.unwrap(),
            "namespace Demo\n\ntheorem both (b: Bool) (h: b = True): b = True := match b with\n  | True => ?\n"
        );
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
    });
}

/// A split at a `?` where another hypothesis may rule out cases is worked
/// out when it is picked: it has the cases that the checker wants written,
/// and the `match` it writes is accepted.
#[test]
fn a_split_leaves_out_the_cases_that_the_checker_rules_out() {
    big_stack(|| {
        let zero = "def isZero: Nat -> Bool\n  | 0 => True\n  | Succ _ => False\n\n";
        let cases = [
            // `isZero 0 = False` can't hold.
            (
                "n",
                "theorem t (n: Nat) (h: isZero n = False): 0 < n := @?\n",
                ":= match n with\n  | Succ n1 => ?\n",
            ),
            (
                "n",
                "def pick (n: Nat) (h: isZero n = False): Nat := @?\n",
                ":= match n with\n  | Succ n1 => ?\n",
            ),
            (
                "xs",
                "theorem t (xs: List Nat) (h: xs.length = 2): 0 < xs.length :=\n  @?\n",
                ":=\n  match xs with\n    | [x, ..xs1] => ?\n",
            ),
            // A column of the `match` there is.
            (
                "c",
                "theorem t (b c: Bool) (h: (b && c) = True): c = True := match b with\n  | False => ?\n  | True => @?\n",
                "match b, c with\n  | False, _ => ?\n  | True, True => ?\n",
            ),
            // The checker doesn't use `¬(n = 0)`, nor a hypothesis about
            // another variable.
            (
                "n",
                "theorem t (n: Nat) (h: ¬(n = 0)): 0 < n := @?\n",
                ":= match n with\n  | Zero => ?\n  | Succ n1 => ?\n",
            ),
            (
                "n",
                "theorem t (n m: Nat) (h: isZero m = False): 0 = 0 := @?\n",
                ":= match n with\n  | Zero => ?\n  | Succ n1 => ?\n",
            ),
            // Neither can hold: a `match` needs an arm.
            (
                "n",
                "theorem t (n: Nat) (h: isZero n = False) (k: n = 0): 0 = 1 := @?\n",
                ":= match n with\n  | Succ n1 => ?\n",
            ),
        ];
        let mut s = Session::open_applying("namespace Demo\n");
        for (i, (variable, marked, wanted)) in cases.iter().enumerate() {
            let text = format!("namespace Demo\n\n{zero}{marked}");
            let at = text.find('@').unwrap();
            let text = text.replacen('@', "", 1);
            let line = text[..at].matches('\n').count() as u32;
            let column = text[text[..at].rfind('\n').unwrap() + 1..at]
                .chars()
                .count() as u32;
            let title = format!("Split on `{variable}`");
            let version = 2 + 2 * i as i32;
            let (_, applied) = split_at(&mut s, version, &text, (line, column), &title);
            let applied = applied.unwrap();
            assert!(applied.ends_with(wanted), "{applied}");
            s.change(version + 1, &applied);
            assert!(errors(&s).is_empty(), "{applied}\n{:?}", s.diagnostics);
        }
    });
}

/// The same of a variable of an arm that doesn't use it.
#[test]
fn a_split_of_a_variable_its_arm_does_not_use_leaves_out_what_a_hypothesis_rules_out() {
    big_stack(|| {
        let zero = "def isZero: Nat -> Bool\n  | 0 => True\n  | Succ _ => False\n\n";
        let program = format!(
            "{zero}def pick (n: Nat) (h: isZero n = False): Nat := match n with\n  | @m =>\n    7\n"
        );
        assert_splits(&[(
            "Split `m` into its cases",
            &program,
            "match n with\n  | Succ n1 =>\n    7\n",
        )]);
    });
}

#[test]
fn a_goal_splits_a_nat_a_list_and_a_parameter_named_in_the_header() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef f (n: Nat): Nat := ?\n\ndef g (xs: List Nat): Nat :=\n  ?\n\ndef h (n: Nat) (k: Nat): Nat := match k with\n  | 0 => 1\n  | m => ?\n";
        let mut s = Session::open(text);
        let (_, applied) = split_at(&mut s, 2, text, hole(text, 0), "Split on `n`");
        let applied = applied.unwrap();
        assert!(
            applied
                .contains("def f (n: Nat): Nat := match n with\n  | Zero => ?\n  | Succ n1 => ?\n"),
            "{applied}"
        );
        s.change(3, &applied);
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
        let (_, applied) = split_at(&mut s, 4, text, hole(text, 1), "Split on `xs`");
        let applied = applied.unwrap();
        assert!(
            applied.contains("  match xs with\n    | [] => ?\n    | [x, ..xs1] => ?\n"),
            "{applied}"
        );
        s.change(5, &applied);
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
        // A cursor on the name in the header, where the body is a `?`.
        let (titles, applied) = split_at(&mut s, 6, text, (2, 7), "Split on `n`");
        assert_eq!(titles, ["Split on `n`"]);
        assert!(
            applied
                .unwrap()
                .contains("def f (n: Nat): Nat := match n with")
        );
        // The `?` is a whole arm of the match on `k`: `n` becomes a column of
        // it, and `k` isn't offered, being known in the arm. `m` is bound by
        // the arm, so splitting it expands the arm.
        let (titles, applied) = split_at(&mut s, 7, text, hole(text, 2), "Split on `n`");
        assert_eq!(titles, ["Split on `n`", "Split on `m`"]);
        let applied = applied.unwrap();
        assert!(
            applied.ends_with(
                "def h (n: Nat) (k: Nat): Nat := match k, n with\n  | 0, _ => 1\n  | m, Zero => ?\n  | m, Succ n1 => ?\n"
            ),
            "{applied}"
        );
        s.change(8, &applied);
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
        let (_, applied) = split_at(&mut s, 9, text, hole(text, 2), "Split on `m`");
        let applied = applied.unwrap();
        assert!(
            applied.ends_with("  | 0 => 1\n  | Zero => ?\n  | Succ n1 => ?\n"),
            "{applied}"
        );
        s.change(10, &applied);
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
    });
}

#[test]
fn a_split_of_a_program_s_own_nat_uses_its_constructors_not_the_preludes() {
    big_stack(|| {
        let text = "namespace Demo\n\ntype Nat = | O | S (n: Nat)\n\ndef plus (n m: Nat): Nat := match n with\n  | O => m\n  | S k => S (plus k m)\n\ntheorem plusO (n: Nat): plus n O = n := ?\n\ndef pred (n: Nat): Nat := match n with\n  | m => ?\n";
        let mut s = Session::open(text);
        let (_, applied) = split_at(&mut s, 2, text, hole(text, 0), "Split on `n`");
        let applied = applied.unwrap();
        assert!(
            applied.contains(":= match n with\n  | O => ?\n  | S n1 => ?\n"),
            "{applied}"
        );
        s.change(3, &applied);
        assert!(
            errors(&s)
                .iter()
                .all(|d| !d["message"].as_str().unwrap_or_default().contains("Succ")),
            "{:?}",
            s.diagnostics
        );
        // The variable of an arm.
        let (_, applied) = split_at(&mut s, 4, text, hole(text, 1), "Split on `m`");
        let applied = applied.unwrap();
        assert!(
            applied.ends_with("  | O => ?\n  | S n1 => ?\n"),
            "{applied}"
        );
        s.change(5, &applied);
        assert!(
            errors(&s).iter().all(|d| d["code"] != "E-UNKNOWN-NAME"),
            "{:?}",
            s.diagnostics
        );
    });
}

#[test]
fn a_goal_splits_a_variable_the_arm_binds_in_place() {
    big_stack(|| {
        let text = "namespace Demo\n\ntype Move = | Rock | Paper | Scissors\n\ndef play (a b: Move): Move := a\n\ntheorem t (mine: Move) (theirs: Move): play mine theirs = play mine theirs := match mine, theirs with\n  | Rock, _ => ?\n  | Paper, theirs => ?\n  | Scissors, _ => ?\n";
        let mut s = Session::open(text);
        let (_, applied) = split_at(&mut s, 2, text, hole(text, 1), "Split on `theirs`");
        let applied = applied.unwrap();
        assert!(
            applied.ends_with("  | Rock, _ => ?\n  | Paper, Rock => ?\n  | Paper, Paper => ?\n  | Paper, Scissors => ?\n  | Scissors, _ => ?\n"),
            "{applied}"
        );
        let (_, applied) = split_at(&mut s, 3, text, hole(text, 2), "Split on `theirs`");
        let applied = applied.unwrap();
        assert!(
            applied.ends_with("  | Paper, theirs => ?\n  | Scissors, Rock => ?\n  | Scissors, Paper => ?\n  | Scissors, Scissors => ?\n"),
            "{applied}"
        );
        s.change(4, &applied);
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
    });
}

#[test]
fn a_goal_splits_a_variable_inside_a_constructor_pattern_in_place() {
    big_stack(|| {
        let text = "namespace Demo\n\ntype Nat = | O | S (n: Nat)\n\ndef f (k: Nat): Nat := match k with\n  | O => O\n  | S n => ?\n";
        let mut s = Session::open(text);
        let (_, applied) = split_at(&mut s, 2, text, hole(text, 0), "Split on `n`");
        let applied = applied.unwrap();
        assert!(
            applied.ends_with("  | O => O\n  | S O => ?\n  | S (S n) => ?\n"),
            "{applied}"
        );
        s.change(3, &applied);
        assert!(errors(&s).is_empty(), "{:?}", s.diagnostics);
    });
}

/// The program after the split offered at the `@` of `marked` (left out of
/// the program), which must check with no error; `None` if none is offered.
fn split_at_mark(s: &mut Session, version: i32, marked: &str, title: &str) -> Option<String> {
    let text = format!("namespace Demo\n\n{marked}");
    let offset = text.find('@').unwrap();
    let text = text.replacen('@', "", 1);
    let line = text[..offset].matches('\n').count() as u32;
    let before = &text[text[..offset].rfind('\n').unwrap() + 1..offset];
    let column = before.encode_utf16().count() as u32;
    let (titles, applied) = split_at(s, version, &text, (line, column), title);
    let applied = applied?;
    assert_eq!(titles, [title]);
    s.change(version + 1, &applied);
    assert!(errors(s).is_empty(), "{applied}\n{:?}", s.diagnostics);
    Some(applied["namespace Demo\n\n".len()..].to_string())
}

/// Splits at the `@` of each program: `(title, program, end of the result)`.
fn assert_splits(cases: &[(&str, &str, &str)]) {
    let mut s = Session::open_applying("namespace Demo\n");
    for (i, (title, marked, wanted)) in cases.iter().enumerate() {
        let found = split_at_mark(&mut s, 2 + 2 * i as i32, marked, title);
        let found = found.unwrap_or_else(|| panic!("no split of\n{marked}"));
        assert!(found.ends_with(wanted), "{found}");
    }
}

#[test]
fn a_variable_its_arm_uses_splits_with_the_pattern_in_place_of_each_use() {
    big_stack(|| {
        assert_splits(&[
            (
                "Split `o` into its cases",
                "def orZero (o: Option Nat): Nat := match o with\n  | None => 0\n  | Some n => n\n\ndef f: Option (Option Nat) -> Nat\n  | Some @o => orZero o + 1\n  | None => 0\n",
                "  | Some None => orZero None + 1\n  | Some (Some value) => orZero (Some value) + 1\n  | None => 0\n",
            ),
            // `Zero` has an arm already.
            (
                "Split `m` into its cases",
                "def f (n: Nat): Nat := match n with\n  | 0 => 1\n  | @m => m * 2\n",
                "  | 0 => 1\n  | Succ n1 => Succ n1 * 2\n",
            ),
            (
                "Split `s` into its cases",
                "type Shape = | Circle (radius: Nat) | Rect (width: Nat) (height: Nat)\n\ndef area (s: Shape): Nat := match s with\n  | Circle r => r\n  | Rect w h => w * h\n\ndef total: List Shape -> Nat\n  | [] => 0\n  | [@s, ..rest] =>\n    let a := area s\n    a + total rest\n",
                "  | [] => 0\n  | [Circle radius, ..rest] =>\n    let a := area (Circle radius)\n    a + total rest\n  | [Rect width height, ..rest] =>\n    let a := area (Rect width height)\n    a + total rest\n",
            ),
            (
                "Split `rest` into its cases",
                "def total: List Nat -> Nat\n  | [] => 0\n  | [x, ..@rest] => x + total rest\n",
                "  | [] => 0\n  | [x] => x + total []\n  | [x, y, ..xs] => x + total [y, ..xs]\n",
            ),
            // The guard's use too.
            (
                "Split `n` into its cases",
                "def f (o: Option Nat): Nat := match o with\n  | Some @n if n > 3 => n\n  | _ => 0\n",
                "  | Some Zero if Zero > 3 => Zero\n  | Some (Succ n) if Succ n > 3 => Succ n\n  | _ => 0\n",
            ),
            // A lambda's own `n` stays.
            (
                "Split `n` into its cases",
                "def f: Option Nat -> List Nat\n  | None => []\n  | Some @n => [1, 2].map (n => n + 1) ++ [n]\n",
                "  | Some Zero => [1, 2].map (n => n + 1) ++ [Zero]\n  | Some (Succ n) => [1, 2].map (n => n + 1) ++ [Succ n]\n",
            ),
        ]);
    });
}

#[test]
fn a_record_or_a_pair_its_arm_uses_splits_into_its_fields() {
    big_stack(|| {
        assert_splits(&[
            (
                "Split `p` into its cases",
                "type Person = { name: Text, age: Nat }\n\ndef f: Option Person -> Nat\n  | None => 0\n  | Some @p => p.age + p.name.length\n",
                "  | None => 0\n  | Some ({ name, age }) => age + name.length\n",
            ),
            (
                "Split `p` into its cases",
                "def f: (Nat, Bool) -> Nat\n  | @p => if p.snd then p.fst else 0\n",
                "  | (x, y) => if y then x else 0\n",
            ),
            // A field and a variable at once.
            (
                "Split `n` into its cases",
                "type Box = { n: Nat }\n\ndef f (o: Option Nat): Box := match o with\n  | None => { n = 0 }\n  | Some @n => { n }\n",
                "  | Some Zero => { n = Zero }\n  | Some (Succ n) => { n = Succ n }\n",
            ),
        ]);
    });
}

#[test]
fn a_split_keeps_the_name_where_the_pattern_would_not_check() {
    big_stack(|| {
        // `[].length` doesn't say of what the list is.
        assert_splits(&[(
            "Split `xs` into its cases",
            "def f: List Nat -> Nat\n  | @xs => xs.length\n",
            "  | xs =>\n    match xs with\n      | [] => xs.length\n      | [x, ..xs1] => xs.length\n",
        )]);
    });
}

#[test]
fn a_split_in_a_proof_keeps_the_proof_in_each_case() {
    big_stack(|| {
        // `byComputing` proves each case, not the whole.
        assert_splits(&[
            (
                "Split `b` into its cases",
                "theorem twice: (b: Bool) -> not (not b) = b\n  | @b => byComputing\n",
                "  | False => byComputing\n  | True => byComputing\n",
            ),
            (
                "Split on `b`",
                "theorem twice ∀ (@b: Bool): not (not b) = b := byComputing\n",
                ":= match b with\n  | False => byComputing\n  | True => byComputing\n",
            ),
        ]);
    });
}

/// The actions that need a check of the file wait for the user to ask: a
/// client's own request, wherever the cursor rests, gets the fixes found.
#[test]
fn a_resting_cursor_gets_the_quick_fixes_and_no_split() {
    big_stack(|| {
        let text = "namespace Demo\n\n\
                    def used (o: Option Nat) (more: Nat): Nat := match o with\n\
                    \x20 | None => more\n\
                    \x20 | Some held => held + (Rat.zero + more)\n\n\
                    def unused (o: Option Nat): Nat := match o with\n\
                    \x20 | None => 0\n\
                    \x20 | Some idle => 3\n\n\
                    def hole (b: Bool): Nat := ?\n";
        let mut s = Session::open(text);
        let all = s.diagnostics.clone();
        let mut titles = |at: &str, trigger: Value| -> Vec<String> {
            let offset = text.find(at).unwrap();
            let line = text[..offset].matches('\n').count();
            let character = offset - text[..offset].rfind('\n').unwrap() - 1;
            let at = json!({"line": line, "character": character});
            let near: Vec<&Value> = (all.iter())
                .filter(|d| d["range"]["start"]["line"] == line)
                .collect();
            let mut context = json!({"diagnostics": near});
            if !trigger.is_null() {
                context["triggerKind"] = trigger;
            }
            let actions = s.request_any(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI}, "range": {"start": at, "end": at},
                       "context": context}),
            );
            let actions = actions.as_array().cloned().unwrap_or_default();
            (actions.iter())
                .map(|a| a["title"].as_str().unwrap().to_string())
                .collect()
        };
        let fix = "Add `import Std (Rat)`";
        for (at, split, fixes) in [
            ("held =>", "Split `held` into its cases", vec![fix]),
            ("more: Nat", "Split on `more`", vec![]),
            (
                "idle =>",
                "Split `idle` into its cases",
                vec!["Write `_`", "Allow `unused-pattern` on `unused`"],
            ),
            ("b: Bool", "Split on `b`", vec![]),
        ] {
            assert_eq!(titles(at, json!(2)), fixes, "{at}");
            let asked: Vec<&str> = fixes.iter().copied().chain([split]).collect();
            assert_eq!(titles(at, json!(1)), asked, "{at}");
            assert_eq!(titles(at, Value::Null), asked, "{at}");
        }
    });
}

#[test]
fn a_parameter_splits_with_the_body_in_each_case() {
    big_stack(|| {
        assert_splits(&[
            (
                "Split on `b`",
                "def f (@b: Bool) (n: Nat): Nat := if b then n else 0\n",
                "def f (b: Bool) (n: Nat): Nat := match b with\n  | False => if b then n else 0\n  | True => if b then n else 0\n",
            ),
            (
                "Split on `n`",
                "def f (b: Bool) (@n: Nat): Nat :=\n  let d := n + n\n  match b with\n    | True => d\n    | False => n\n",
                ":= match n with\n  | Zero =>\n    let d := n + n\n    match b with\n      | True => d\n      | False => n\n  | Succ n1 =>\n    let d := n + n\n    match b with\n      | True => d\n      | False => n\n",
            ),
            // The hypothesis leaves one case.
            (
                "Split on `n`",
                "def f (@n: Nat) (h: n = 3): Nat := n\n",
                ":= match n with | Succ n1 => n\n",
            ),
        ]);
    });
}

#[test]
fn a_split_that_would_not_help_is_not_offered() {
    big_stack(|| {
        let mut s = Session::open("namespace Demo\n");
        let long = format!(
            "def f (@b: Bool): Nat :=\n{}  if b then 1 else 0\n",
            (0..40)
                .map(|i| format!("  let x{i} := {i}\n"))
                .collect::<String>()
        );
        let cases = [
            // Its cases are there already.
            (
                "Split on `b`",
                "def f (@b: Bool): Nat := match b with\n  | True => 1\n  | False => 0\n",
            ),
            (
                "Split `o` into its cases",
                "def f: Option Nat -> Nat\n  | @o => match o with\n    | None => 0\n    | Some n => n\n",
            ),
            // `g` relies on `f n 1` computing to `n + 1`.
            (
                "Split on `n`",
                "def f (@n: Nat) (m: Nat): Nat := n + m\n\ntheorem g ∀ (n: Nat): f n 1 = n + 1 := byComputing\n",
            ),
            // No constructors.
            ("Split on `g`", "def f (@g: Nat -> Nat): Nat := g 1\n"),
            // New indentation would change the text.
            (
                "Split on `b`",
                "def f (@b: Bool): Text := \"\"\"\n  one\n  two\n  \"\"\"\n",
            ),
            ("Split on `b`", long.as_str()),
        ];
        for (i, (title, marked)) in cases.into_iter().enumerate() {
            let found = split_at_mark(&mut s, 2 + 2 * i as i32, marked, title);
            assert_eq!(found, None, "{marked}");
        }
    });
}

/// The action listed as `title` at the `@` of `marked` (left out of the
/// program), the program being opened in `s` as `version`.
fn listed_at_mark(s: &mut Session, version: i32, marked: &str, title: &str) -> Option<Value> {
    let marked = format!("namespace Demo\n\n{marked}");
    let (before, after) = marked.split_once('@').unwrap();
    s.change(version, &format!("{before}{after}"));
    let (lines, column) = before.rsplit_once('\n').unwrap();
    let at = json!({"line": lines.matches('\n').count() + 1,
                    "character": column.encode_utf16().count()});
    let actions = s.request_any(
        "textDocument/codeAction",
        json!({"textDocument": {"uri": URI}, "range": {"start": at, "end": at},
               "context": {"diagnostics": [], "triggerKind": 1}}),
    );
    (actions.as_array().into_iter().flatten())
        .find(|a| a["title"] == title)
        .cloned()
}

#[test]
fn a_picked_split_that_does_not_work_out_says_why() {
    big_stack(|| {
        let long = (0..40)
            .map(|i| format!("  let x{i} := {i}\n"))
            .collect::<String>();
        let long = format!("def f (@b: Bool): Nat :=\n{long}  if b then 1 else 0\n");
        let cases = [
            (
                "Split on `n`",
                "def f (@n: Nat) (m: Nat): Nat := n + m\n\ntheorem g ∀ (n: Nat): f n 1 = n + 1 := byComputing\n",
                "Splitting `n` here gives a new error: E-",
            ),
            (
                "Split on `b`",
                long.as_str(),
                "Splitting `b` here would add 43 lines, and a split adds at most 40",
            ),
            (
                "Split on `b`",
                "def f (@b: Bool): Text := \"\"\"\n  one\n  two\n  \"\"\"\n",
                "Can't split `b`: the code after it has a text over several lines",
            ),
        ];
        let mut s = Session::open_applying("namespace Demo\n");
        for (version, (title, marked, why)) in (2..).zip(cases) {
            let action = listed_at_mark(&mut s, version, marked, title).expect(marked);
            let said = s.pick(&action).expect_err(marked);
            assert!(said.starts_with(why), "{said}");
        }
    });
}

/// What the last check found of a variable's type is enough to know that a
/// split has no use, so the menu doesn't list it.
#[test]
fn a_split_of_a_variable_known_to_have_no_cases_is_not_listed() {
    big_stack(|| {
        let types = "type Vec (a: Type): Nat -> Type =\n  | VNil: Vec a 0\n  | VCons (x: a) (xs: Vec a n): Vec a (Succ n)\n\ntype Small (n: Nat): Prop =\n  | Under (small: n < 9)\n\ntype Tree (a: Type) = | Leaf | Node (left: Tree a) (value: a) (right: Tree a)\n\ntype Byte = | Low | High\n\n";
        let mut s = Session::open_applying("namespace Demo\n");
        for (i, (ty, listed)) in [
            ("Nat -> Nat", false),
            ("Vec Nat 3", false),
            ("Small 0", false),
            ("Std.Float", false),
            ("Char", false),
            ("1 = 1", false),
            ("a", false),
            // The program's own, not the library's.
            ("Byte", true),
            ("Tree Nat", true),
            ("Tree (Nat -> Nat)", true),
            ("Nat", true),
            ("(Nat, Bool)", true),
            ("List (Option a)", true),
        ]
        .into_iter()
        .enumerate()
        {
            let program = format!("{types}def f [a: Type] (@x: {ty}) (y: Nat): Nat := y\n");
            let found = listed_at_mark(&mut s, 2 + i as i32, &program, "Split on `x`");
            assert!(errors(&s).is_empty(), "{ty}: {:?}", s.diagnostics);
            assert_eq!(found.is_some(), listed, "{ty}");
        }
    });
}

/// It goes by what the type is, not by how it is written: a name for a
/// function type has no cases, and a name for a list's has a list's.
#[test]
fn a_split_is_listed_by_what_a_named_type_stands_for() {
    big_stack(|| {
        let types = "def Rule: Type := Nat -> Bool\n\ndef Row: Type := List Nat\n\ndef Octet: Type := Std.Byte\n\n";
        let mut s = Session::open_applying("namespace Demo\n");
        let parameter = |ty: &str| format!("def f (@x: {ty}) (y: Nat): Nat := y\n");
        let arm = |ty: &str| {
            format!(
                "def f (o: Option {ty}): Nat := match o with\n  | None => 0\n  | Some @x => 1\n"
            )
        };
        for (i, (ty, listed)) in [("Rule", false), ("Row", true), ("Octet", false)]
            .into_iter()
            .enumerate()
        {
            let version = 2 + 2 * i as i32;
            for (version, program, title) in [
                (version, parameter(ty), "Split on `x`"),
                (version + 1, arm(ty), "Split `x` into its cases"),
            ] {
                let found = listed_at_mark(&mut s, version, &format!("{types}{program}"), title);
                assert!(errors(&s).is_empty(), "{ty}: {:?}", s.diagnostics);
                assert_eq!(found.is_some(), listed, "{title}: {ty}");
            }
        }
    });
}

/// The edit of a picked action is for the text it was listed for.
#[test]
fn an_edit_of_the_file_stops_a_picked_split() {
    big_stack(|| {
        let program = "def f (@b: Bool) (n: Nat): Nat := if b then n else 0\n";
        let mut s = Session::open_applying("namespace Demo\n");
        let action = listed_at_mark(&mut s, 2, program, "Split on `b`").expect("listed");
        let id = s.next_id;
        s.next_id += 1;
        let pick = json!({"jsonrpc": "2.0", "id": id, "method": "workspace/executeCommand",
            "params": {"command": action["command"]["command"],
                       "arguments": action["command"]["arguments"]}});
        assert!(s.server.receive(&pick.to_string()).is_empty());
        let jobs = s.server.take_searches();
        let job: Value = serde_json::from_str(&jobs[0]).unwrap();
        s.sent.clear();
        s.change(3, "namespace Demo\n\ndef g: Nat := 1\n");
        let result = s.searcher.clone().run(&job["search"].to_string());
        for m in s.server.searched(&job["id"].to_string(), &result) {
            s.note(serde_json::from_str(&m).unwrap());
        }
        assert!(
            s.sent
                .iter()
                .any(|m| m["id"] == id && m["result"].is_null())
        );
        assert!(s.take_sent("workspace/applyEdit").is_empty());
        assert!(s.take_sent("window/showMessage").is_empty());
        // Picked from a list made before the edit.
        let said = s.pick(&action).expect_err("the file has changed");
        assert!(said.starts_with("The file has changed"), "{said}");
    });
}

/// A new `?` has the cursor once the client has applied the edit.
#[test]
fn a_picked_split_of_an_unused_variable_selects_its_first_hole() {
    big_stack(|| {
        let program = "def f: Option (Option Nat) -> Nat\n  | Some @o => ?\n  | None => 0\n";
        let mut s = Session::open_applying("namespace Demo\n");
        let action =
            listed_at_mark(&mut s, 2, program, "Split `o` into its cases").expect("listed");
        let done = s.pick(&action).expect("an edit");
        let new_text = &done["edit"]["documentChanges"][0]["edits"][0]["newText"];
        assert_eq!(new_text, "  | Some None => ?\n  | Some (Some value) => ?");
        let selected = &done["command"]["arguments"][0]["range"];
        assert_eq!(selected["start"], json!({"line": 3, "character": 17}));
    });
}

#[test]
fn the_outline_asked_as_the_file_opens_is_not_empty() {
    big_stack(|| {
        let text =
            "namespace Demo\n\ntype Color = | Red | Green\n\ndef pick (c: Color): Nat := 1\n";
        let memory = cached_memory();
        memory.add(MemoryProject {
            root: "/memory/proj".into(),
            sources: vec!["src".into()],
            files: Arc::new([("src/Demo.sw".to_string(), text.to_string())].into()),
        });
        let mut s = Session {
            server: Inline::new(Options::new(STACK), memory.clone()).unwrap(),
            next_id: 1,
            diagnostics: Vec::new(),
            asked: Vec::new(),
            sent: Vec::new(),
            searcher: Arc::new(stitchwort_lsp::Searcher::new(
                Options::new(STACK),
                memory.clone(),
            )),
            memory,
        };
        s.request("initialize", json!({"capabilities": {}}));
        s.notify("initialized", json!({}));
        s.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": URI, "languageId": "stitchwort", "version": 1, "text": text}}),
        );
        // No tick yet: the file has not been checked.
        let names = |symbols: &Value| -> Vec<String> {
            symbols
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["name"].as_str().unwrap().to_string())
                .collect()
        };
        let params = json!({"textDocument": {"uri": URI}});
        let early = s.request("textDocument/documentSymbol", params.clone());
        assert!(names(&early).contains(&"Color".to_string()), "{early}");
        assert!(names(&early).contains(&"pick".to_string()), "{early}");
        s.settle();
        let late = s.request("textDocument/documentSymbol", params);
        assert_eq!(names(&early), names(&late));
    });
}

#[test]
fn the_folds_cover_the_multiline_declarations() {
    big_stack(|| {
        let text = "namespace Demo\n\ntype Color =\n  | Red\n  | Green\n\n\
            def first (c: Color): Nat :=\n  let n := 1\n  n\n\n\
            def two: Nat := 2\n";
        let mut s = Session::open(text);
        let folds = s.request(
            "textDocument/foldingRange",
            json!({"textDocument": {"uri": URI}}),
        );
        assert_eq!(
            folds,
            json!([
                {"startLine": 2, "endLine": 4},
                {"startLine": 6, "endLine": 8},
            ])
        );
    });
}

#[test]
fn a_run_of_three_line_comments_folds() {
    big_stack(|| {
        let text = "namespace Demo\n\n-- one\n-- two\n-- three\n-- four\n\ndef one: Nat := 1\n";
        let mut s = Session::open(text);
        let folds = s.request(
            "textDocument/foldingRange",
            json!({"textDocument": {"uri": URI}}),
        );
        assert_eq!(
            folds,
            json!([{"startLine": 2, "endLine": 5, "kind": "comment"}])
        );
    });
}

#[test]
fn a_declaration_whose_body_does_not_parse_folds_over_its_whole_body() {
    big_stack(|| {
        let text = "namespace Demo\n\n\
            def doubles (n: Nat): Nat :=\n  n * 2\n\n\
            def f (count: Nat): Nat :=\n  let doubled := count * 2\n  doubled + (co\n\n\
            def after (n: Nat): Nat :=\n  n + 1\n";
        let mut s = Session::open(text);
        let folds = s.request(
            "textDocument/foldingRange",
            json!({"textDocument": {"uri": URI}}),
        );
        assert_eq!(
            folds,
            json!([
                {"startLine": 2, "endLine": 3},
                {"startLine": 5, "endLine": 7},
                {"startLine": 9, "endLine": 10},
            ])
        );
    });
}

/// What searching `jobs` gives: each on a new thread with a searcher of its
/// own (nothing kept from an earlier one), or all on one thread with one
/// searcher (each after an earlier one), with how long each took.
fn run_searches(
    memory: &Arc<Memory>,
    jobs: &[String],
    kept: bool,
) -> (Vec<Value>, Vec<std::time::Duration>) {
    let on_thread = |jobs: Vec<String>, memory: Arc<Memory>| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let searcher = stitchwort_lsp::Searcher::new(Options::new(STACK), memory);
                (jobs.iter())
                    .map(|job| {
                        let started = std::time::Instant::now();
                        let found: Value = serde_json::from_str(&searcher.run(job)).unwrap();
                        (found, started.elapsed())
                    })
                    .unzip::<_, _, Vec<_>, Vec<_>>()
            })
            .unwrap()
            .join()
            .unwrap()
    };
    if kept {
        return on_thread(jobs.to_vec(), memory.clone());
    }
    let (mut found, mut took) = (Vec::new(), Vec::new());
    for job in jobs {
        let (f, t) = on_thread(vec![job.clone()], memory.clone());
        found.extend(f);
        took.extend(t);
    }
    (found, took)
}

const SEARCHED: &str = "namespace Demo\nimport Std (List)\n\n\
    def f: Option (Option Nat) -> Nat\n  | Some o => ?\n  | None => 0\n\n\
    def g (xs: List Nat): Nat := xs.length\n\n\
    def h (n: Nat): n = n := ?\n";

#[test]
fn searches_in_a_row_give_what_fresh_ones_do() {
    big_stack(|| {
        let mut s = Session::open(SEARCHED);
        let mut jobs = Vec::new();
        for (edit, typed) in [(2, "xs."), (3, "xs.len"), (4, "xs.ma")] {
            let typing = SEARCHED.replace("xs.length", typed);
            s.change(edit, &typing);
            let character = typing.lines().nth(7).unwrap().chars().count();
            jobs.extend(s.queued_searches(
                "textDocument/completion",
                json!({"textDocument": {"uri": URI},
                       "position": {"line": 7, "character": character},
                       "context": {"triggerKind": 2, "triggerCharacter": "."}}),
            ));
        }
        s.change(5, SEARCHED);
        for (line, character) in [(7, 30), (7, 33), (9, 25)] {
            jobs.extend(s.queued_searches(
                "stitchwort/contextAt",
                json!({"textDocument": {"uri": URI},
                       "position": {"line": line, "character": character}}),
            ));
        }
        // Splitting a pattern variable (`o`) waits for a search worker.
        // Splitting from a parameter of a declaration whose body is a `?`
        // (`n`) is answered at once, from the `?` the last check published.
        for (line, character, waiting) in [(4, 9, 1), (9, 7, 0)] {
            let queued = s.queued_searches(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI},
                       "range": {"start": {"line": line, "character": character},
                                 "end": {"line": line, "character": character}},
                       "context": {"diagnostics": []}}),
            );
            assert_eq!(queued.len(), waiting, "{queued:?}");
            jobs.extend(queued);
        }
        assert_eq!(jobs.len(), 7, "{jobs:?}");
        let (fresh, fresh_took) = run_searches(&s.memory, &jobs, false);
        let (kept, kept_took) = run_searches(&s.memory, &jobs, true);
        eprintln!("fresh: {fresh_took:?}\nkept:  {kept_took:?}");
        assert_eq!(fresh, kept);
        assert!(
            fresh.iter().filter(|f| !f.is_null()).count() >= 5,
            "{fresh:?}"
        );
    });
}

/// The goals are from the last check: after the text moved on, a code action
/// on a stale goal must not edit where the `?` used to be (SW-1949).
#[test]
fn a_code_action_on_a_goal_the_text_has_moved_from_offers_nothing() {
    big_stack(|| {
        let text =
            "namespace Demo\n\ndef f: Option (Option Nat) -> Nat\n  | Some o => ?\n  | None => 0\n";
        let mut s = Session::open(text);
        // A line typed above the goal, before the check has run again.
        let typed = text.replace("namespace Demo\n", "namespace Demo\n-- note\n");
        s.notify(
            "textDocument/didChange",
            json!({"textDocument": {"uri": URI, "version": 2},
                   "contentChanges": [{"text": typed}]}),
        );
        // No proof search is queued for the stale goal.
        let jobs = s.queued_searches(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": 3, "character": 14},
                             "end": {"line": 3, "character": 14}},
                   "context": {"diagnostics": []}}),
        );
        assert!(jobs.is_empty(), "{jobs:?}");
    });
}

/// Switching features off (D3468): searches (here the one behind splitting a
/// pattern variable's arm) are not queued, hints, lenses and tokens come back
/// empty, and the client is asked to refresh.
#[test]
fn switching_features_off_with_a_configuration_change() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef f (o: Option Nat): Nat :=\n  let a := 1\n  match o with\n    | Some n => ?\n    | None => a\n\ntest \"a\" := 1 == 1\n";
        let capabilities = json!({"workspace": {
            "semanticTokens": {"refreshSupport": true},
            "inlayHint": {"refreshSupport": true},
            "codeLens": {"refreshSupport": true},
        }});
        let mut s = Session::open_with(text, capabilities);
        let hints = |s: &mut Session| {
            s.request(
                "textDocument/inlayHint",
                json!({"textDocument": {"uri": URI},
                       "range": {"start": {"line": 0, "character": 0}, "end": {"line": 8, "character": 0}}}),
            )
        };
        let action = json!({"textDocument": {"uri": URI},
            "range": {"start": {"line": 5, "character": 11}, "end": {"line": 5, "character": 11}},
            "context": {"diagnostics": []}});
        let lenses = json!({"textDocument": {"uri": URI}});
        let tokens = json!({"textDocument": {"uri": URI}});

        // On by default.
        assert!(!hints(&mut s).as_array().unwrap().is_empty());
        assert!(
            !s.request("textDocument/codeLens", lenses.clone())
                .as_array()
                .unwrap()
                .is_empty()
        );
        assert!(
            !s.request("textDocument/semanticTokens/full", tokens.clone())["data"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        let searches = s.queued_searches("textDocument/codeAction", action.clone());
        assert_eq!(searches.len(), 1, "{searches:?}");
        let timed: Value = serde_json::from_str(&searches[0]).unwrap();
        assert!(timed["time_ms"].is_null(), "{timed}");

        // The way VS Code sends them.
        s.asked.clear();
        s.notify(
            "workspace/didChangeConfiguration",
            json!({"settings": {"stitchwort": {
                "inlayHints": {"letTypes": false},
                "codeLens": {"run": false},
                "proofSearch": {"enabled": false, "timeLimitMs": 1234},
                "semanticColours": false,
            }}}),
        );
        for method in [
            "workspace/semanticTokens/refresh",
            "workspace/inlayHint/refresh",
            "workspace/codeLens/refresh",
        ] {
            assert!(s.asked.iter().any(|m| m == method), "{:?}", s.asked);
        }
        assert!(hints(&mut s).as_array().unwrap().is_empty());
        assert!(
            s.request("textDocument/codeLens", lenses)
                .as_array()
                .unwrap()
                .is_empty()
        );
        assert!(
            s.request("textDocument/semanticTokens/full", tokens.clone())["data"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        let searches = s.queued_searches("textDocument/codeAction", action.clone());
        assert!(searches.is_empty(), "{searches:?}");

        // Search back on: queued with the time limit.
        s.asked.clear();
        s.notify(
            "workspace/didChangeConfiguration",
            json!({"settings": {"stitchwort": {"proofSearch": {"enabled": true}}}}),
        );
        let searches = s.queued_searches("textDocument/codeAction", action);
        assert_eq!(searches.len(), 1, "{searches:?}");
        let timed: Value = serde_json::from_str(&searches[0]).unwrap();
        assert_eq!(timed["time_ms"], 1234, "{timed}");
        // Nothing else changed, so a repeated setting asks for no refresh.
        s.asked.clear();
        s.notify(
            "workspace/didChangeConfiguration",
            json!({"settings": {"stitchwort": {"proofSearch": {"enabled": true}}}}),
        );
        assert!(s.asked.is_empty(), "{:?}", s.asked);
    });
}

/// Typing an unfinished body (`:= (n + n`) leaves the rest of the file
/// checked: `double`'s signature stands in for it, so what only calls it
/// keeps its diagnostics and goals, and what must compute it waits, quietly
/// (docs/proposals/tests-with-errors.md §3.3). Finishing the body removes
/// the stand-in: what waited is checked again.
#[test]
fn a_body_being_typed_leaves_its_users_checked() {
    big_stack(|| {
        let fine = "namespace Demo\n\ndef double (n: Nat): Nat := n + n\n\ntheorem five: double 2 = 5 := byComputing\n\ndef quad (n: Nat): Bool := double (double n)\n\ntheorem later: quad 3 = True := ?\n";
        let typing = fine.replace(":= n + n\n", ":= (n + n\n");
        let mut s = Session::open(fine);
        let shown = |s: &Session| -> Vec<(String, u64)> {
            (s.diagnostics.iter())
                .map(|d| {
                    let code = d["code"].as_str().unwrap().to_string();
                    (code, d["range"]["start"]["line"].as_u64().unwrap())
                })
                .collect()
        };
        let before = shown(&s);
        assert_eq!(
            before,
            [
                ("E-REFL".to_string(), 4),
                ("E-TYPE-MISMATCH".to_string(), 6),
                ("GOAL".to_string(), 8),
            ],
            "{:#?}",
            s.diagnostics
        );
        // `five` must compute `double 2`, so it waits; `quad`'s own
        // mistake and `later`'s goal are as they were.
        s.change(2, &typing);
        assert_eq!(
            shown(&s),
            [
                ("E-PARSE".to_string(), 2),
                ("E-TYPE-MISMATCH".to_string(), 6),
                ("GOAL".to_string(), 8),
            ],
            "{:#?}",
            s.diagnostics
        );
        s.change(3, fine);
        assert_eq!(shown(&s), before, "{:#?}", s.diagnostics);
    });
}

/// Cmd-click on a name whose declaration has an error goes to the
/// declaration, as it does without the error, not to where the error is
/// (a stand-in is made at the error's place): by name, and by a dot call.
#[test]
fn go_to_definition_on_a_declaration_with_an_error_goes_to_its_name() {
    big_stack(|| {
        let broken = "namespace Demo\n\ntype Box = { n: Nat }\n\ndef Box.twice (self: Box): Nat := \"oops\"\n\ndef byName (b: Box): Nat := Box.twice b\n\ndef byDot (b: Box): Nat := b.twice\n";
        for text in [broken.replace("\"oops\"", "self.n"), broken.to_string()] {
            let mut s = Session::open(&text);
            for (line, prefix) in [
                (6, "def byName (b: Box): Nat := Box.tw"),
                (8, "def byDot (b: Box): Nat := b.tw"),
            ] {
                let at = json!({"line": line, "character": prefix.len()});
                let found = s.request(
                    "textDocument/definition",
                    json!({"textDocument": {"uri": URI}, "position": at}),
                );
                let start = &found["range"]["start"];
                assert_eq!(start["line"], 4, "{text}\n{prefix}: {found}");
                assert_eq!(start["character"], "def Box.".len(), "{prefix}: {found}");
            }
        }
    });
}

/// Cmd-click on a standard library type (`Bool`) is answered at once and
/// goes to its declaration in the core (SW-2931). The library is read from
/// the source tree here, so the answer is the real file, at the line
/// `type Bool` is declared on.
#[test]
fn go_to_definition_on_a_standard_library_type_goes_to_its_declaration() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef keep (b: Bool): Bool := b\n";
        let mut s = Session::open(text);
        assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
        let at = json!({"line": 2, "character": "def keep (b: ".len()});
        let found = s.request(
            "textDocument/definition",
            json!({"textDocument": {"uri": URI}, "position": at}),
        );
        let uri = found["uri"]
            .as_str()
            .unwrap_or_else(|| panic!("not a location: {found}"));
        let path = uri
            .strip_prefix("file://")
            .unwrap_or_else(|| panic!("not a file: {found}"));
        assert!(path.ends_with("std/core/Data.sw"), "{found}");
        let source = std::fs::read_to_string(path).expect("the core file");
        let line = source
            .lines()
            .position(|l| l.starts_with("type Bool"))
            .expect("`type Bool` in the core");
        let start = &found["range"]["start"];
        assert_eq!(start["line"], line, "{found}");
        assert_eq!(start["character"], "type ".len(), "{found}");
    });
}

/// "Expand rewrite repeatedly" on a call replaces it with the `rewrite`
/// steps it made (SW-3655, the editor's form of `check --expand-repeatedly`);
/// a line with no such call is offered nothing.
#[test]
fn a_rewrite_repeatedly_call_expands_into_its_steps() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Eq, List, Nat)\n\nrules appends := [List.appendAssoc, List.appendNil]\n\ntheorem regroup ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = xs ++ (ys ++ zs) := rewrite repeatedly [appends]\n\ntheorem plain (n: Nat): n = n := byComputing\n";
        let mut s = Session::open(text);
        let expand = |s: &mut Session, line: u32, character: u32| {
            let actions = s.request_any(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI},
                       "range": {"start": {"line": line, "character": character},
                                 "end": {"line": line, "character": character}},
                       "context": {"diagnostics": []}}),
            );
            (actions.as_array().into_iter().flatten())
                .find(|a| a["title"] == "Expand rewrite repeatedly")
                .cloned()
        };
        let on_call = text.lines().nth(6).unwrap().find("repeatedly").unwrap() as u32;
        let action = expand(&mut s, 6, on_call).expect("an action on the call");
        // A client that applies the server's edits has it worked out once
        // it is picked, and gets the same.
        let mut applying = Session::open_applying(text);
        let listed = expand(&mut applying, 6, on_call).expect("listed");
        assert_eq!(listed["command"]["command"], "stitchwort.workOutAction");
        let picked = applying.pick(&listed).expect("an edit");
        assert_eq!(
            picked["edit"]["documentChanges"][0]["edits"],
            action["edit"]["documentChanges"][0]["edits"]
        );
        let edit = &action["edit"]["documentChanges"][0]["edits"][0];
        let new_text = edit["newText"].as_str().unwrap();
        assert!(
            new_text.starts_with("rewrite ") && !new_text.contains("repeatedly"),
            "{new_text}"
        );
        assert!(new_text.contains("List.appendAssoc"), "{new_text}");
        assert_eq!(edit["range"]["start"]["line"], 6);
        assert!(
            expand(&mut s, 8, 4).is_none(),
            "offered where there's no call"
        );
        assert!(
            expand(&mut s, 6, 4).is_none(),
            "offered on the same line, off the call"
        );
        let on_set = text.lines().nth(6).unwrap().find("[appends]").unwrap() as u32 + 2;
        assert!(expand(&mut s, 6, on_set).is_some(), "offered on the set");
    });
}

/// "Expand rewrite repeatedly" in a file on its own reads the library from the
/// folder's check cache, or in a folder without one from the user's (SW-8916),
/// and checks the file itself each time, whose steps nothing else gives
/// (SW-8897).
#[test]
fn expand_in_a_file_on_its_own_replays_the_library() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Eq, List, Nat)\n\n\
                    rules appends := [List.appendAssoc, List.appendNil]\n\n\
                    theorem regroup ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = \
                    xs ++ (ys ++ zs) := rewrite repeatedly [appends]\n";
        let _ = common::cached_memory(STACK);
        let folder = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let at = text.lines().nth(6).unwrap().find("repeatedly").unwrap();
        for memory in [
            Memory::with_cache(folder.clone()),
            Memory::with_lone_cache(folder),
        ] {
            let options = Options::new(STACK);
            let mut s = Session::open_in(text, json!({}), options, Arc::new(memory));
            let at = json!({"line": 6, "character": at});
            let actions = s.request_any(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI}, "range": {"start": at, "end": at},
                       "context": {"diagnostics": []}}),
            );
            let expand = (actions.as_array().into_iter().flatten())
                .find(|a| a["title"] == "Expand rewrite repeatedly")
                .unwrap_or_else(|| panic!("not offered: {actions}"));
            assert!(expand.to_string().contains("List.appendAssoc"), "{expand}");
            let (hits, misses) =
                stitchwort_lsp::lone_file_search_counts().expect("no session of its own");
            assert!(hits > 0 && misses == 0, "{hits} hits, {misses} misses");
        }
    });
}

/// A call that folds a definition (`<- double`) has no `rewrite` steps to
/// stand for it: the action isn't offered, rather than offering a chain
/// that doesn't prove the theorem (SW-3662).
#[test]
fn expand_is_not_offered_where_a_call_folds_a_definition() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Eq, Nat)\n\ndef double (n: Nat): Nat := n + n\n\ntheorem folded (n: Nat) (h: double n = 4): n + n = 4 := rewrite repeatedly [<- double, h]\n";
        let mut s = Session::open(text);
        let line = 6;
        let character = text.lines().nth(line).unwrap().find("repeatedly").unwrap() as u32;
        let actions = s.request_any(
            "textDocument/codeAction",
            json!({"textDocument": {"uri": URI},
                   "range": {"start": {"line": line, "character": character},
                             "end": {"line": line, "character": character}},
                   "context": {"diagnostics": []}}),
        );
        let offered = (actions.as_array().into_iter().flatten())
            .find(|a| a["title"] == "Expand rewrite repeatedly");
        assert!(offered.is_none(), "{offered:?}");
    });
}

/// The words `rewrite repeatedly [set]` in a comment or a string are not a
/// call: nothing is offered there (SW-3662).
#[test]
fn expand_is_not_offered_on_the_words_in_a_comment_or_string() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Eq, List, Nat)\n\nrules appends := [List.appendAssoc, List.appendNil]\n\n-- try rewrite repeatedly [appends] here\ndef note: Text := \"rewrite repeatedly [appends]\"\n\ntheorem regroup ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = xs ++ (ys ++ zs) := rewrite repeatedly [appends]\n";
        let mut s = Session::open(text);
        for (line, needle) in [(6, "repeatedly"), (7, "repeatedly"), (9, "repeatedly")] {
            let character = text.lines().nth(line).unwrap().find(needle).unwrap() as u32;
            let actions = s.request_any(
                "textDocument/codeAction",
                json!({"textDocument": {"uri": URI},
                       "range": {"start": {"line": line, "character": character},
                                 "end": {"line": line, "character": character}},
                       "context": {"diagnostics": []}}),
            );
            let offered = (actions.as_array().into_iter().flatten())
                .any(|a| a["title"] == "Expand rewrite repeatedly");
            assert_eq!(offered, line == 9, "line {line}: {actions}");
        }
    });
}

/// Hover on a set's name inside a `rewrite repeatedly [set]` call shows the
/// set too (SW-3662).
#[test]
fn hover_on_a_set_named_in_a_call_shows_its_members() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Eq, List, Nat)\n\nrules appends := [List.appendAssoc, List.appendNil]\n\ntheorem t ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = xs ++ (ys ++ zs) := rewrite repeatedly [appends]\n";
        let mut s = Session::open(text);
        let call = text.find("repeatedly [appends]").unwrap();
        let at = call + "repeatedly [".len();
        let before = &text[..at + 3];
        let hover = s.request(
            "textDocument/hover",
            json!({"textDocument": {"uri": URI},
                   "position": {"line": before.matches('\n').count(),
                                "character": before.rsplit('\n').next().unwrap().chars().count()}}),
        );
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(
            shown.contains("rules `appends`")
                && shown.contains("[List.appendAssoc, List.appendNil]"),
            "{shown}"
        );
    });
}

/// Hover on a rule set shows its members, not the `()` it is underneath
/// (SW-3655).
#[test]
fn hover_on_a_rule_set_shows_its_members() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Eq, List, Nat)\n\nrules appends := [List.appendAssoc, List.appendNil]\n\ntheorem t ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = xs ++ (ys ++ zs) := rewrite repeatedly [appends]\n";
        let mut s = Session::open(text);
        let needle = "rules appends";
        let at = text.find(needle).unwrap() + needle.len() - 4;
        let (line, character) = {
            let before = &text[..at];
            (
                before.matches('\n').count(),
                before.rsplit('\n').next().unwrap().chars().count(),
            )
        };
        let hover = s.request(
            "textDocument/hover",
            json!({"textDocument": {"uri": URI},
                   "position": {"line": line, "character": character}}),
        );
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(
            shown.contains("rules `appends`")
                && shown.contains("[List.appendAssoc, List.appendNil]")
                && !shown.contains("()"),
            "{needle}: {shown}"
        );
    });
}

#[test]
fn hover_on_an_or_pattern_name_shows_its_type_in_each_alternative() {
    big_stack(|| {
        let mut s = Session::open(common::OR_BINDING);
        assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
        let hover = |s: &mut Session, at: Value| {
            let found = s.request(
                "textDocument/hover",
                json!({"textDocument": {"uri": URI}, "position": at}),
            );
            found["contents"]["value"]
                .as_str()
                .unwrap_or("")
                .to_string()
        };
        // The same type in both alternatives: one line.
        let agree = hover(
            &mut s,
            common::position_in(common::OR_BINDING, "size + 1", 0, 1),
        );
        assert!(
            agree.contains("Nat") && agree.contains("local `size`"),
            "{agree}"
        );
        assert!(!agree.contains("alternative"), "{agree}");
        // Three alternatives, one type.
        let three = hover(
            &mut s,
            common::position_in(common::OR_BINDING, "n + 1", 0, 0),
        );
        assert!(
            three.contains("Nat") && !three.contains("alternative"),
            "{three}"
        );
        // In the proof: a type in each alternative, naming it.
        let proof = hover(
            &mut s,
            common::position_in(common::OR_BINDING, "rewrite same", 0, 8),
        );
        assert!(proof.contains("Inl same"), "{proof}");
        assert!(proof.contains("Inr same"), "{proof}");
        assert!(proof.contains("text = \"&&\""), "{proof}");
        // The second alternative's type is the other equation.
        assert_eq!(proof.matches("same: text = ").count(), 2, "{proof}");
        assert!(proof.find("Inl same") < proof.find("Inr same"), "{proof}");
    });
}

fn hover_text(s: &mut Session, at: Value) -> String {
    let found = s.request(
        "textDocument/hover",
        json!({"textDocument": {"uri": URI}, "position": at}),
    );
    found["contents"]["value"]
        .as_str()
        .unwrap_or("")
        .to_string()
}

#[test]
fn a_let_shadowing_an_or_pattern_name_leaves_the_binders_types_alone() {
    big_stack(|| {
        let mut s = Session::open(common::OR_SHADOW);
        // Only the `L-SHADOW` hint, which says the `let` hides the name.
        assert!(
            s.diagnostics.iter().all(|d| d["code"] == "L-SHADOW"),
            "{:?}",
            s.diagnostics
        );
        // Each binder is a `Nat`; the `let`'s `size` is a `Bool`.
        for binder in ["Circle size", "Square size"] {
            let at = common::position_in(common::OR_SHADOW, binder, 0, binder.len() - 1);
            let shown = hover_text(&mut s, at);
            assert!(!shown.contains("Bool"), "{shown}");
        }
        let shown = hover_text(
            &mut s,
            common::position_in(common::OR_SHADOW, "if size", 0, 3),
        );
        assert!(shown.contains("Bool") && !shown.contains("Nat"), "{shown}");
    });
}

#[test]
fn hover_on_an_or_pattern_name_shows_alternatives_written_over_lines_as_text() {
    big_stack(|| {
        let mut s = Session::open(common::OR_LINES);
        assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
        let shown = hover_text(
            &mut s,
            common::position_in(common::OR_LINES, "rewrite same", 0, 8),
        );
        assert!(!shown.contains("alternative 1"), "{shown}");
        assert!(shown.contains("in `Inl same`"), "{shown}");
        assert!(shown.contains("in `Inr same`"), "{shown}");
    });
}

#[test]
fn go_to_definition_on_an_or_pattern_name_goes_to_its_first_binding_and_lists_all() {
    big_stack(|| {
        let mut s = Session::open(common::OR_BINDING);
        for (use_of, name, bindings) in common::or_names() {
            let used = common::use_at(use_of, name);
            let at = json!({"line": used.0, "character": used.1 + (name.len() / 2) as u64});
            let found = s.request(
                "textDocument/definition",
                json!({"textDocument": {"uri": URI}, "position": at}),
            );
            let list = found
                .as_array()
                .unwrap_or_else(|| panic!("{use_of}: {found}"));
            let got: Vec<(u64, u64)> = list
                .iter()
                .map(|l| {
                    let start = &l["range"]["start"];
                    (
                        start["line"].as_u64().unwrap(),
                        start["character"].as_u64().unwrap(),
                    )
                })
                .collect();
            // In order: the first alternative's binding comes first.
            assert_eq!(got, bindings, "{use_of}: {found}");
        }
    });
}

#[test]
fn find_references_of_an_or_pattern_name_lists_every_binding_and_use() {
    big_stack(|| {
        let mut s = Session::open(common::OR_BINDING);
        for (use_of, name, bindings) in common::or_names() {
            let uses = { vec![common::use_at(use_of, name)] };
            let mut wanted: Vec<(u64, u64)> = bindings.iter().chain(&uses).copied().collect();
            wanted.sort();
            // Asked from the use, and from each binding.
            for at in uses.iter().chain(&bindings) {
                let found = s.request(
                    "textDocument/references",
                    json!({"textDocument": {"uri": URI},
                           "position": {"line": at.0, "character": at.1},
                           "context": {"includeDeclaration": true}}),
                );
                assert_eq!(
                    common::locations(&found),
                    wanted,
                    "{name} from {at:?}: {found}"
                );
            }
        }
    });
}

/// The put-off equations of the library, as the first and second searches of
/// one server session leave them: `(hits, misses, seconds)` of each, the hits
/// and misses cumulative. `memory` has the cache folder, if the host has one.
fn two_searches(memory: Arc<Memory>) -> [(usize, usize, f64); 2] {
    let text = "namespace Demo\n\ntheorem f (o: Option (Option Nat)): o = o := ?\n";
    let options = Options::new(STACK);
    let bytes = common::cached_bundle(&options, STACK);
    let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(&bytes).unwrap();
    options.library.set(Arc::new(bundle)).ok().unwrap();
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new([("src/Demo.sw".to_string(), text.to_string())].into()),
    });
    let mut s = Session::open_in(
        text,
        json!({"workspace": {"workspaceEdit": {"documentChanges": true}}}),
        options.clone(),
        memory.clone(),
    );
    s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, memory));
    let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
    let search = |s: &mut Session| {
        let at = json!({"textDocument": {"uri": URI},
                        "range": {"start": {"line": 2, "character": character},
                                  "end": {"line": 2, "character": character}},
                        "context": {"diagnostics": []}});
        let actions = s.request_any("textDocument/codeAction", at);
        let search = (actions.as_array().unwrap().iter())
            .find(|a| a["title"] == "Search for a proof")
            .unwrap();
        let started = std::time::Instant::now();
        let answer = s.request_searched(
            "workspace/executeCommand",
            json!({"command": search["command"]["command"],
                   "arguments": search["command"]["arguments"]}),
        );
        let seconds = started.elapsed().as_secs_f64();
        assert_eq!(answer["proofs"].as_array().unwrap().len(), 1, "{answer}");
        let (hits, misses) = stitchwort_lsp::warm_search_equation_counts().unwrap();
        (hits, misses, seconds)
    };
    let first = search(&mut s);
    let second = search(&mut s);
    eprintln!("searches: {first:?} then {second:?}");
    [first, second]
}

/// `stitchwort/contextAt` asked as a project's file opens, before its first
/// check has published, answers from the project: checked on its own, the
/// file's imports fail and an expression that uses them has no answer
/// (SW-2784).
#[test]
fn a_context_at_asked_as_a_projects_file_opens_answers_from_the_project() {
    big_stack(|| {
        let helper = "namespace Helper\n\ndef one: Nat := 1\n";
        let text = "namespace Demo\nimport Helper (one)\n\n\
            theorem t1: one = 1 := byComputing\n\
            theorem t2 (n: Nat): one + n = n + 1 := byComputing\n\
            theorem t3 (n: Nat): one + n = 1 + n := byComputing\n\n\
            def f (n: Nat): Nat := one + n\n";
        let memory = cached_memory();
        memory.add(MemoryProject {
            root: "/memory/proj".into(),
            sources: vec!["src".into()],
            files: Arc::new(
                [
                    ("src/Helper.sw".to_string(), helper.to_string()),
                    ("src/Demo.sw".to_string(), text.to_string()),
                ]
                .into(),
            ),
        });
        let mut s = Session::start_in(
            text,
            json!({"workspace": {"workspaceEdit": {"documentChanges": true}}}),
            Options::new(STACK),
            memory,
        );
        assert!(
            s.diagnostics.is_empty(),
            "the file was checked before the request"
        );
        let at = json!({"textDocument": {"uri": URI},
                        "position": {"line": 3, "character": 10}});
        let early = s.request_searched("stitchwort/contextAt", at.clone());
        println!("CONTEXT AS THE FILE OPENS: {early}");
        assert_eq!(early["declaration"], "t1", "{early}");
        assert_eq!(early["kind"], "proof", "{early}");
        assert_eq!(early["type"], "one = 1", "{early}");
        // The check that was still to run gives the same answer.
        s.settle();
        let late = s.request_searched("stitchwort/contextAt", at);
        assert_eq!(early, late);
    });
}

/// A host with no cache folder (the playground) keeps the library's put-off
/// equations between searches: the search session is rewound after each, which
/// forgets them, and a store that dropped them made them again every time,
/// seconds each (SW-4976). The first search makes them before the rewind
/// mark, so the second replays none and makes none (SW-4978).
#[test]
fn a_second_search_without_a_cache_folder_makes_no_equations() {
    big_stack(|| {
        let [(hits1, misses1, _), (hits2, misses2, _)] = two_searches(Arc::new(Memory::default()));
        assert!(
            misses1 > 0 && hits1 == 0,
            "first: {hits1} hits {misses1} misses"
        );
        assert_eq!(misses2, misses1, "the second search made equations");
        assert_eq!(hits2, hits1, "the second search replayed equations");
    });
}

/// A file on its own in a folder with no check cache searches in the thread's
/// kept session, as a project's file does: a fresh session per search loaded
/// the whole library each time (about 30 s cold, SW-1241). The kept session
/// exists after the first search and the second makes no equations.
#[test]
fn a_second_search_of_a_file_on_its_own_reuses_the_library_session() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem f (o: Option (Option Nat)): o = o := ?\n";
        // The library and its put-off equations replay from the shared cache
        // (filled once per build); with only a bundle, the first search made
        // the equations, about 35 s.
        let _ = common::cached_memory(STACK);
        let shared = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let memory = Arc::new(Memory::with_lone_cache(shared));
        let options = Options::new(STACK);
        let mut s = Session::open_in(text, json!({}), options.clone(), memory.clone());
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, memory));
        let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
        let search = |s: &mut Session| {
            let at = json!({"textDocument": {"uri": URI},
                            "range": {"start": {"line": 2, "character": character},
                                      "end": {"line": 2, "character": character}},
                            "context": {"diagnostics": []}});
            let actions = s.request_any("textDocument/codeAction", at);
            let titles: Vec<&str> = (actions.as_array().unwrap().iter())
                .map(|a| a["title"].as_str().unwrap())
                .collect();
            let search = (actions.as_array().unwrap().iter())
                .find(|a| a["title"] == "Search for a proof")
                .unwrap_or_else(|| panic!("{titles:?}"));
            let answer = s.request_searched(
                "workspace/executeCommand",
                json!({"command": search["command"]["command"],
                       "arguments": search["command"]["arguments"]}),
            );
            assert_eq!(answer["proofs"].as_array().unwrap().len(), 1, "{answer}");
            stitchwort_lsp::warm_search_equation_counts()
        };
        let first = search(&mut s).expect("the first search kept no session");
        let second = search(&mut s).expect("the second search kept no session");
        assert_eq!(
            first, second,
            "the second search made or replayed equations"
        );
    });
}

/// A file on its own in a folder with no check cache of its own reads the
/// library from the cache the source gives such files (the user's, on disk),
/// as a folder's cache would serve: the first search replays the library's
/// files and checks none, where it checked them all from source (about 35 s
/// cold, SW-7151).
#[test]
fn the_first_search_of_a_file_on_its_own_replays_the_library_from_the_shared_cache() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem f (o: Option (Option Nat)): o = o := ?\n";
        // Fills the shared folder, as a first search in any folder would.
        let _ = common::cached_memory(STACK);
        let shared = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let memory = Arc::new(Memory::with_lone_cache(shared));
        let options = Options::new(STACK);
        let mut s = Session::open_in(text, json!({}), options.clone(), memory.clone());
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, memory));
        let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
        let at = json!({"textDocument": {"uri": URI},
                        "range": {"start": {"line": 2, "character": character},
                                  "end": {"line": 2, "character": character}},
                        "context": {"diagnostics": []}});
        let actions = s.request_any("textDocument/codeAction", at);
        let search = (actions.as_array().unwrap().iter())
            .find(|a| a["title"] == "Search for a proof")
            .unwrap();
        let answer = s.request_searched(
            "workspace/executeCommand",
            json!({"command": search["command"]["command"],
                   "arguments": search["command"]["arguments"]}),
        );
        assert_eq!(answer["proofs"].as_array().unwrap().len(), 1, "{answer}");
        let (hits, misses) = stitchwort_lsp::warm_search_file_counts().unwrap();
        assert!(hits > 0 && misses < 5, "{hits} hits, {misses} misses");
    });
}

/// A file on its own in a folder that has a check cache searches in the
/// kept session too, not in two fresh ones each time: the second search
/// replays no library file and checks none (SW-1807; the fresh sessions
/// replayed the library from the folder's cache for each search, about
/// 0.3 s).
#[test]
fn a_second_search_of_a_file_on_its_own_in_a_folder_with_a_cache_loads_no_library() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem f (o: Option (Option Nat)): o = o := ?\n";
        let _ = common::cached_memory(STACK);
        let folder = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let memory = Arc::new(Memory::with_cache(folder));
        let options = Options::new(STACK);
        let mut s = Session::open_in(text, json!({}), options.clone(), memory.clone());
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, memory));
        let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
        let search = |s: &mut Session| {
            let at = json!({"textDocument": {"uri": URI},
                            "range": {"start": {"line": 2, "character": character},
                                      "end": {"line": 2, "character": character}},
                            "context": {"diagnostics": []}});
            let actions = s.request_any("textDocument/codeAction", at);
            let search = (actions.as_array().unwrap().iter())
                .find(|a| a["title"] == "Search for a proof")
                .unwrap();
            let answer = s.request_searched(
                "workspace/executeCommand",
                json!({"command": search["command"]["command"],
                       "arguments": search["command"]["arguments"]}),
            );
            assert_eq!(answer["proofs"].as_array().unwrap().len(), 1, "{answer}");
            stitchwort_lsp::warm_search_file_counts()
                .expect("the search kept no session in a folder with a cache")
        };
        let first = search(&mut s);
        let second = search(&mut s);
        assert_eq!(first, second, "the second search loaded library files");
    });
}

/// With a cache folder the first search replays the equations from it, and
/// the second replays none again: the warm session kept them (SW-4978; it
/// replayed all 895 segments each search before, about 0.5 s).
#[test]
fn a_second_search_with_a_cache_folder_replays_no_equations() {
    big_stack(|| {
        let [(hits1, misses1, _), (hits2, misses2, _)] = two_searches(common::cached_memory(STACK));
        assert!(hits1 + misses1 > 0, "the first search made no equations");
        assert_eq!(misses2, misses1, "the second search made equations");
        assert_eq!(hits2, hits1, "the second search replayed equations");
    });
}

#[test]
fn a_hole_that_is_a_whole_body_is_split_in_each_position() {
    big_stack(|| {
        let after_define = "namespace Demo\n\ndef f (n: Nat): Nat := ?\n";
        let after_arrow =
            "namespace Demo\n\ndef f (n: Nat): Nat := match n with\n  | 0 => 0\n  | m => ?\n";
        let alone = "namespace Demo\n\ndef f (n: Nat): Nat :=\n  -- the body\n  ?\n";
        let mut s = Session::open(after_define);
        for (version, text) in [(2, after_define), (3, after_arrow), (4, alone)] {
            let (titles, _) = split_at(&mut s, version, text, hole(text, 0), "");
            assert!(!titles.is_empty(), "no split on a whole body: {text:?}");
        }
    });
}

#[test]
fn a_hole_inside_an_expression_is_not_split() {
    big_stack(|| {
        let inline = "namespace Demo\n\ndef f (n: Nat): Nat := n + ?\n";
        let front = "namespace Demo\n\ndef f (n: Nat): Nat := ? + n\n";
        let list = "namespace Demo\n\ndef f (n: Nat): List Nat := [?, n]\n";
        let own_line = "namespace Demo\n\ndef f (n: Nat): Nat := n +\n  ?\n";
        let list_line = "namespace Demo\n\ndef f (n: Nat): List Nat := [n,\n  ?\n]\n";
        let mut s = Session::open(inline);
        for (version, text) in [
            (2, inline),
            (3, front),
            (4, list),
            (5, own_line),
            (6, list_line),
        ] {
            let (titles, _) = split_at(&mut s, version, text, hole(text, 0), "");
            assert!(
                titles.is_empty(),
                "split offered inside {text:?}: {titles:?}"
            );
        }
    });
}

const COMPREHENSION: &str = "namespace Demo\n\ndef pairs (xs: List Nat) (ys: List (Option Nat)): List (Nat, Nat) :=\n  [for x in xs, some (Some y) in ys, if x < y => (x, y)]\n";

#[test]
fn hover_on_the_for_of_a_comprehension_shows_the_calls() {
    big_stack(|| {
        let mut s = Session::open(COMPREHENSION);
        let hover = hover_at(&mut s, COMPREHENSION, "for");
        let shown = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(shown.contains("Std.List.flatMap (xs) (x =>"), "{hover}");
        assert!(
            shown.contains("Std.List.filterMap (ys) (match some | (Some y) if x < y =>"),
            "{hover}"
        );
        assert!(shown.contains("A list comprehension"), "{hover}");
    });
}

#[test]
fn semantic_tokens_colour_the_names_a_comprehension_binds() {
    big_stack(|| {
        let mut s = Session::open(COMPREHENSION);
        let capabilities = s.request("initialize", json!({"capabilities": {}}));
        let legend =
            capabilities["capabilities"]["semanticTokensProvider"]["legend"]["tokenTypes"].clone();
        let tokens = s.request(
            "textDocument/semanticTokens/full",
            json!({"textDocument": {"uri": URI}}),
        );
        assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
        let lines: Vec<&str> = COMPREHENSION.lines().collect();
        let (mut line, mut start) = (0u64, 0u64);
        let mut on_comprehension = Vec::new();
        for t in tokens["data"].as_array().unwrap().chunks(5) {
            let t: Vec<u64> = t.iter().map(|v| v.as_u64().unwrap()).collect();
            line += t[0];
            start = if t[0] == 0 { start + t[1] } else { t[1] };
            if line == 3 {
                let name = &lines[3][start as usize..(start + t[2]) as usize];
                on_comprehension.push((
                    name.to_string(),
                    legend[t[3] as usize].as_str().unwrap().to_string(),
                ));
            }
        }

        assert!(
            on_comprehension.iter().any(|(n, _)| n == "xs"),
            "{on_comprehension:?}"
        );
        assert!(
            on_comprehension.iter().any(|(n, _)| n == "x"),
            "{on_comprehension:?}"
        );
        // `for`, a generator's `some` and `in` are the parser's keywords
        // (SW-5101); `if` is coloured by the grammar.
        for keyword in ["for", "some", "in"] {
            assert!(
                on_comprehension
                    .iter()
                    .any(|(n, kind)| n == keyword && kind == "keyword"),
                "{keyword}: {on_comprehension:?}"
            );
        }
        assert!(
            !on_comprehension.iter().any(|(n, _)| n == "if"),
            "{on_comprehension:?}"
        );
    });
}

/// SW-5549: `at` after a rewrite's rules and `<-` in a rule are keywords;
/// `at` as a name elsewhere is not.
#[test]
fn semantic_tokens_mark_a_rewrites_contextual_words_and_only_those() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Nat)\n\ndef plusOne (at: Nat): Nat := at + 1\n\ntheorem swapped (a b: Nat) (h: a + b = 5): b + a = 5 :=\n  rewrite Nat.addComm a b at h then h\n\ntheorem back (a b: Nat) (h: b + a = 5): a + b = 5 :=\n  rewrite <- Nat.addComm a b at h then h\n";
        let seen = decoded_tokens(text);
        let keywords: Vec<(u64, &str)> = seen
            .iter()
            .filter(|(_, _, ty, _)| ty == "keyword")
            .map(|(line, name, ..)| (*line, name.as_str()))
            .collect();
        assert_eq!(keywords, [(7, "at"), (10, "<-"), (10, "at")], "{seen:?}");
        assert!(
            seen.iter()
                .any(|(line, n, ty, _)| *line == 4 && n == "at" && ty == "variable"),
            "{seen:?}"
        );
    });
}

const ALIAS_MEMBERS: &str = "namespace Demo\n\n\
    type Counts = List Nat\n\n\
    def Counts.total (c: Counts): Nat := c.length\n\n\
    type Names = List Text\n\n\
    def Names.first (n: Names): Nat := n.length\n\n\
    def f (xs: List Nat): Nat :=\n  xs.total\n";

/// After a dot, the functions of a visible alias whose first parameter the
/// receiver's type unifies with are offered, as the call `x.f` would take
/// them (SW-5856, docs/proposals/alias-dot-lookup.md S2).
#[test]
fn completion_after_a_dot_offers_the_aliases_functions_that_fit() {
    big_stack(|| {
        let mut s = Session::open(ALIAS_MEMBERS);
        let typing = ALIAS_MEMBERS.replace("  xs.total\n", "  xs.\n");
        s.change(2, &typing);
        let items = s.complete_at_end(&typing, 11, Some("."));
        let shown = labels(&items);
        item(&items, "length");
        item(&items, "total");
        // `Names` is a list of text, not of numbers.
        assert!(!shown.contains(&"first"), "{shown:?}");
    });
}

/// Hovering the member of an alias-resolved call shows the alias's function.
#[test]
fn hover_on_an_alias_resolved_call_shows_the_alias_function() {
    big_stack(|| {
        let mut s = Session::open(ALIAS_MEMBERS);
        let hover = hover_at(&mut s, ALIAS_MEMBERS, "xs.total");
        let text = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(text.contains("Counts.total"), "{hover}");
    });
}

const SEQUENCED_CALL: &str = "namespace Demo

import Std (Fail, Vec, BiMap)

type Square = { side: Nat }

type Grid (side: Nat) = Vec Nat side

type Layout = BiMap Nat Nat

def Grid.toLayout (grid: Grid side): {Fail} Layout := if grid.length = 0 then Fail.fail \"empty\" else BiMap.empty

def Layout.checkFits (layout: Layout) (n: Nat) (side: Nat): {Fail} () :=
  if layout.size = side then Fail.fail \"same\" else ()

def Grid.pick (grid: Grid side) (a b: Nat): Nat := a + b

def solve (n: Nat) (square: Square) (grid: Grid square.side): {Fail} Nat :=
  let m := n + 1
  grid.toLayout.checkFits m square.side
  grid.pick m m
";

/// Hovering a call that is a statement of a block shows the call's own
/// type, not the type of the rest of the block (SW-6175).
#[test]
fn hover_on_a_statement_call_shows_its_own_type() {
    big_stack(|| {
        let mut s = Session::open(SEQUENCED_CALL);
        assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
        let hover = hover_at(&mut s, SEQUENCED_CALL, ".checkFits");
        let text = hover["contents"]["value"].as_str().unwrap_or_default();
        assert!(text.contains("def Layout.checkFits"), "{hover}");
        // Selecting the statement (or the call without its receiver) shows
        // the call's own type, not the block's.
        let statement = "grid.toLayout.checkFits m square.side";
        let offset = SEQUENCED_CALL.find(statement).unwrap();
        let before = &SEQUENCED_CALL[..offset];
        let line = before.matches('\n').count();
        let start = before.rsplit('\n').next().unwrap().chars().count();
        let end = start + statement.chars().count();
        for from in [start, start + "grid.toLayout.".len()] {
            let hover = s.request(
                "textDocument/hover",
                json!({"textDocument": {"uri": URI},
                       "position": {"line": line, "character": end - 3},
                       "range": {"start": {"line": line, "character": from},
                                 "end": {"line": line, "character": end}}}),
            );
            let text = hover["contents"]["value"].as_str().unwrap_or_default();
            assert!(text.contains("()") && !text.contains("Nat"), "{hover}");
        }
    });
}

/// A block of statements, each a different form that performs, in a block
/// whose own type (`Text`) differs from every statement's (SW-6178).
const EFFECTFUL_FORMS: &str = "namespace Demo

import Std (Fail)

def step (n: Nat): {Fail} Nat := if n = 0 then Fail.fail \"zero\" else n

def check (n: Nat): {Fail} () := if n = 0 then Fail.fail \"zero\" else ()

def ok (n: Nat): {Fail} Bool := if n = 0 then Fail.fail \"zero\" else True

def forms (n: Nat): {Fail} Text :=
  if ok n then check n else check 2
  if n = 5 then check n else check 6
  match step n with
    | 0 => check 1
    | _ => check 2
  handle check n with
    | return x => x
    | Fail.stop msg, k => ()
  let a := step n
  let b := step n |> check
  let c := ok n && ok 2
  step n |> check
  check (step n)
  \"done\"
";

/// What hovering over `selected`, which occurs in `text` in the stretch
/// `context`, shows. The session must have no errors: a source that doesn't
/// elaborate gives no hover at all.
fn selection_hover(s: &mut Session, text: &str, context: &str, selected: &str) -> String {
    let errors: Vec<&Value> = s
        .diagnostics
        .iter()
        .filter(|d| d["severity"] == 1)
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    let offset = text.find(context).expect("in the text") + context.find(selected).unwrap();
    let position = |at: usize| {
        let before = &text[..at];
        let line = before.matches('\n').count();
        let character = before.rsplit('\n').next().unwrap_or("").chars().count();
        json!({"line": line, "character": character})
    };
    let (start, end) = (position(offset), position(offset + selected.len()));
    let hover = s.request(
        "textDocument/hover",
        json!({"textDocument": {"uri": URI},
               "position": start,
               "range": {"start": start, "end": end}}),
    );
    hover["contents"]["value"]
        .as_str()
        .unwrap_or_else(|| panic!("no hover for `{selected}`: {hover}"))
        .to_string()
}

/// Selecting `selected` (found in `context`) in [`EFFECTFUL_FORMS`] shows
/// `ty`, and not the type of the block around it.
fn assert_selection_type(context: &'static str, selected: &'static str, ty: &'static str) {
    big_stack(move || {
        let mut s = Session::open(EFFECTFUL_FORMS);
        let text = selection_hover(&mut s, EFFECTFUL_FORMS, context, selected);
        assert!(
            text.contains(ty) && !text.contains("Text"),
            "{selected}: {text}"
        );
    });
}

#[test]
fn selecting_an_if_whose_condition_performs_shows_its_type() {
    let it = "if ok n then check n else check 2";
    assert_selection_type(it, it, "()");
}

#[test]
fn selecting_an_if_whose_branches_perform_shows_its_type() {
    let it = "if n = 5 then check n else check 6";
    assert_selection_type(it, it, "()");
}

#[test]
fn selecting_a_match_that_performs_shows_its_type() {
    let it = "match step n with\n    | 0 => check 1\n    | _ => check 2";
    assert_selection_type(it, it, "()");
}

#[test]
fn selecting_a_handle_shows_its_type() {
    let it = "handle check n with\n    | return x => x\n    | Fail.stop msg, k => ()";
    assert_selection_type(it, it, "()");
}

#[test]
fn selecting_the_value_of_a_let_that_performs_shows_its_type() {
    assert_selection_type("let a := step n", "step n", "Nat");
}

#[test]
fn selecting_a_piped_value_in_a_let_shows_its_type() {
    assert_selection_type("let b := step n |> check", "step n |> check", "()");
}

#[test]
fn selecting_an_and_that_performs_shows_its_type() {
    assert_selection_type("let c := ok n && ok 2", "ok n && ok 2", "Bool");
}

#[test]
fn selecting_a_pipe_statement_shows_its_type() {
    assert_selection_type(
        "  step n |> check\n  check (step n)",
        "step n |> check",
        "()",
    );
}

#[test]
fn selecting_a_call_with_a_performing_argument_shows_its_type() {
    assert_selection_type("check (step n)\n  \"done\"", "check (step n)", "()");
}

/// The playground's situation, a lone file with the library bundle and no
/// cache folder: the first search replays every library file from the bundle.
/// Its search session had dropped the editor's expression-type recording
/// when it started navigation again, so it asked for entries the bundle
/// lacks and checked the library from source (35 s, SW-7171).
#[test]
fn the_first_search_of_a_file_on_its_own_replays_the_library_from_the_bundle() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem f (o: Option (Option Nat)): o = o := ?\n";
        let options = Options::new(STACK);
        let bytes = common::cached_bundle(&options, STACK);
        let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(&bytes).unwrap();
        options.library.set(Arc::new(bundle)).ok().unwrap();
        let mut s = Session::open_loose(text, options.clone());
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, s.memory.clone()));
        let character = text.lines().nth(2).unwrap().find('?').unwrap() as u32;
        let t = std::time::Instant::now();
        let at = json!({"textDocument": {"uri": URI},
                        "range": {"start": {"line": 2, "character": character},
                                  "end": {"line": 2, "character": character}},
                        "context": {"diagnostics": []}});
        let actions = s.request_any("textDocument/codeAction", at);
        let search = (actions.as_array().unwrap().iter())
            .find(|a| a["title"] == "Search for a proof")
            .unwrap();
        let _ = s.request_searched(
            "workspace/executeCommand",
            json!({"command": search["command"]["command"],
                   "arguments": search["command"]["arguments"]}),
        );
        eprintln!(
            "first search of a lone file with a bundle: {:?}",
            t.elapsed()
        );
        let (hits, misses) = stitchwort_lsp::warm_search_file_counts().unwrap();
        assert!(hits > 100 && misses == 0, "{hits} hits, {misses} misses");
    });
}

/// The playground's situation for context and member completion: a lone file
/// with the library bundle and no cache folder. Their fresh search session
/// must keep the editor's expression-type recording, or it asks the bundle for
/// `+nav` entries it lacks and checks the library from source (SW-7174).
#[test]
fn context_and_members_of_a_file_on_its_own_replay_the_library_from_the_bundle() {
    big_stack(|| {
        let text = "namespace Demo\nimport Std (Map)\n\n\
            def f (m: Map Nat Nat): Nat := m.size\n\n\
            theorem g (p: Map Nat Nat): p = p := ?\n";
        let options = Options::new(STACK);
        let bytes = common::cached_bundle(&options, STACK);
        let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(&bytes).unwrap();
        options.library.set(Arc::new(bundle)).ok().unwrap();
        let mut s = Session::open_loose(text, options.clone());
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, s.memory.clone()));
        let line = text.lines().nth(5).unwrap();
        let character = line.find("p = p").unwrap() as u32;
        let t = std::time::Instant::now();
        let found = s.request_searched(
            "stitchwort/contextAt",
            json!({"textDocument": {"uri": URI},
                   "position": {"line": 5, "character": character}}),
        );
        let elapsed = t.elapsed();
        assert!(!found.is_null(), "no context found");
        let (context_hits, context_misses) = stitchwort_lsp::lone_file_search_counts().unwrap();
        eprintln!(
            "contextAt of a lone file with a bundle: {elapsed:?}, {context_hits} hits, {context_misses} misses"
        );

        let t = std::time::Instant::now();
        let items = s.complete_at_end(text, 3, Some("."));
        let elapsed = t.elapsed();
        assert!(labels(&items).contains(&"size"), "{:?}", labels(&items));
        let (member_hits, member_misses) = stitchwort_lsp::lone_file_search_counts().unwrap();
        eprintln!(
            "members after a dot of a lone file with a bundle: {elapsed:?}, {member_hits} hits, {member_misses} misses"
        );
        assert!(
            context_hits > 0 && context_misses == 0,
            "contextAt: {context_hits} hits, {context_misses} misses"
        );
        assert!(
            member_hits > 0 && member_misses == 0,
            "members: {member_hits} hits, {member_misses} misses"
        );
    });
}

/// In a folder without a check cache, the context and completion after a dot
/// of a file on its own, and the check when it is opened, replay the library
/// from the user's cache for such files, as a search does, and leave nothing of
/// the file there (SW-8916).
#[test]
fn context_members_and_check_of_a_file_on_its_own_replay_the_library_from_the_shared_cache() {
    big_stack(|| {
        let text = "namespace AloneHere\nimport Std (Map)\n\n\
            def f (m: Map Nat Nat): Nat := m.size\n\n\
            theorem g (p: Map Nat Nat): p = p := ?\n";
        let _ = common::cached_memory(STACK);
        let shared = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let memory = Arc::new(Memory::with_lone_cache(shared.clone()));
        let options = Options::new(STACK);
        let mut s = Session::open_in(text, json!({}), options.clone(), memory.clone());
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, memory));
        let path = std::path::Path::new("/memory/proj/src/Demo.sw");
        let (stats, _) = s.server.project_cache_stats(path).expect("on its own");
        assert!(stats.hits > 0 && stats.misses == 0, "check: {stats:?}");
        let character = text.lines().nth(5).unwrap().find("p = p").unwrap() as u32;
        let found = s.request_searched(
            "stitchwort/contextAt",
            json!({"textDocument": {"uri": URI},
                   "position": {"line": 5, "character": character}}),
        );
        assert!(!found.is_null(), "no context found");
        let (hits, misses) = stitchwort_lsp::lone_file_search_counts().unwrap();
        assert!(
            hits > 0 && misses == 0,
            "context: {hits} hits, {misses} misses"
        );
        let items = s.complete_at_end(text, 3, Some("."));
        assert!(labels(&items).contains(&"size"), "{:?}", labels(&items));
        let (hits, misses) = stitchwort_lsp::lone_file_search_counts().unwrap();
        assert!(
            hits > 0 && misses == 0,
            "members: {hits} hits, {misses} misses"
        );
        let kept = (std::fs::read_dir(shared.join("check")).unwrap()).any(|entry| {
            entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .contains("AloneHere")
        });
        assert!(!kept, "the file's own entry is in the shared cache");
    });
}

/// The kept session a file on its own is searched in doesn't carry one
/// file's definitions into the next search: two files that define `helper`
/// differently, one with a lemma the other lacks, each searched in turn and
/// the first again after an edit (SW-1241).
#[test]
fn searches_of_files_on_their_own_share_no_definitions() {
    big_stack(|| {
        // The library replays from the shared cache, as in the neighbouring
        // tests: with only a bundle the first search made the library's
        // put-off equations, about 35 s.
        let _ = common::cached_memory(STACK);
        let shared = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let options = Options::new(STACK);
        let proofs = |text: &str| -> Vec<String> {
            let memory = Arc::new(Memory::with_lone_cache(shared.clone()));
            let mut s = Session::open_in(text, json!({}), options.clone(), memory.clone());
            s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options.clone(), memory));
            let line = text.lines().count() - 1;
            let character = text.lines().last().unwrap().find('?').unwrap() as u32;
            let at = json!({"textDocument": {"uri": URI},
                            "range": {"start": {"line": line, "character": character},
                                      "end": {"line": line, "character": character}},
                            "context": {"diagnostics": []}});
            let actions = s.request_any("textDocument/codeAction", at);
            let search = (actions.as_array().unwrap().iter())
                .find(|a| a["title"] == "Search for a proof")
                .unwrap_or_else(|| panic!("{actions}"));
            let answer = s.request_searched(
                "workspace/executeCommand",
                json!({"command": search["command"]["command"],
                       "arguments": search["command"]["arguments"]}),
            );
            (answer["proofs"].as_array().unwrap().iter())
                .map(|p| p["title"].as_str().unwrap().to_string())
                .collect()
        };
        let a = "namespace Demo\n\ndef helper: Nat := 1\n\ntheorem onlyA: helper = 1 := byComputing\n\n\
                 theorem g: helper = 1 := ?\n";
        let b = "namespace Demo\n\ndef helper: Nat := 2\n\ntheorem g: helper = 2 := ?\n";
        let a_edited = "namespace Demo\n\ndef helper: Nat := 3\n\ntheorem g: helper = 3 := ?\n";
        let closes = |found: Vec<String>, what: &str| {
            assert!(
                found
                    .iter()
                    .any(|t| t.starts_with("Replace ? with `byComputing`")),
                "{what}: {found:?}"
            );
            assert!(
                found.iter().all(|t| !t.contains("onlyA") || what == "a"),
                "{what}: {found:?}"
            );
        };
        closes(proofs(a), "a");
        closes(proofs(b), "b");
        closes(proofs(a_edited), "a edited");
    });
}

/// The names that `stitchwort/search` finds for `query` in the session's
/// document.
fn found_names(s: &mut Session, query: &str) -> Vec<String> {
    let answer = s.request_searched(
        "stitchwort/search",
        json!({"textDocument": {"uri": URI}, "query": query}),
    );
    (answer["results"].as_array())
        .unwrap_or_else(|| panic!("{answer}"))
        .iter()
        .map(|r| r["name"].as_str().unwrap().to_string())
        .collect()
}

/// A new cache folder with links to the entries of the shared one whose names
/// `keep` accepts.
fn some_entries(name: &str, keep: impl Fn(&str) -> bool) -> std::path::PathBuf {
    let _ = common::cached_memory(STACK);
    let full = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
    let part = full.with_file_name(format!("lsp-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&part);
    std::fs::create_dir_all(part.join("check")).unwrap();
    for entry in std::fs::read_dir(full.join("check")).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name().to_string_lossy().into_owned();
        if name == "header" || keep(&name) {
            std::fs::hard_link(entry.path(), part.join("check").join(&name)).unwrap();
        }
    }
    part
}

/// The first search in a project replays the library from the entries that
/// the check of the project reads, and checks no library file again
/// (SW-8835): there are no others in this cache.
#[test]
fn the_first_search_of_a_project_replays_the_library_its_check_wrote() {
    big_stack(|| {
        let cache = some_entries("checked", |name| {
            name.contains("-std.") && name.contains("+nav+ty-")
        });
        let text = "namespace Demo\n\ndef f (n: Nat): Nat := n\n";
        let memory = Arc::new(Memory::with_cache(cache.clone()));
        memory.add(MemoryProject {
            root: "/memory/proj".into(),
            sources: vec!["src".into()],
            files: Arc::new([("src/Demo.sw".to_string(), text.to_string())].into()),
        });
        let mut s = Session::open_in(text, json!({}), Options::new(STACK), memory);
        let found = found_names(&mut s, "\"f\"");
        let counts = stitchwort_lsp::warm_search_file_counts().unwrap();
        let _ = std::fs::remove_dir_all(&cache);
        assert_eq!(found[0], "Demo.f");
        let (hits, misses) = counts;
        assert!(hits > 0 && misses < 5, "{hits} hits, {misses} misses");
    });
}

/// A search by type from a file on its own reads the library from the cache
/// for such files, as the search for a proof does, and leaves nothing of the
/// file's text there (SW-8835).
#[test]
fn a_type_search_of_a_file_on_its_own_replays_the_library_and_keeps_nothing_of_the_file() {
    big_stack(|| {
        let _ = common::cached_memory(STACK);
        let shared = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let memory = Arc::new(Memory::with_lone_cache(shared.clone()));
        let options = Options::new(STACK);
        let text = "namespace OnItsOwn\n\ndef unsavedName: Nat := 1\n";
        let mut s = Session::open_in(text, json!({}), options.clone(), memory.clone());
        s.searcher = Arc::new(stitchwort_lsp::Searcher::new(options, memory));
        assert_eq!(
            found_names(&mut s, "\"unsavedName\""),
            ["OnItsOwn.unsavedName"]
        );
        let (hits, misses) = stitchwort_lsp::warm_search_file_counts().unwrap();
        assert!(hits > 0 && misses < 5, "{hits} hits, {misses} misses");
        let kept: Vec<String> = (std::fs::read_dir(shared.join("check")).unwrap())
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|name| name.contains("OnItsOwn"))
            .collect();
        assert!(kept.is_empty(), "{kept:?}");
    });
}

/// A file with an error of each of a few kinds: a wrong type, a name that
/// only an import is missing for, one that nothing has, and one that the
/// part of the library left out of [`without_vec`] declares.
const WRONG: &str = "namespace Demo\n\nimport Std (List)\n\n\
                     def wrong: Nat := \"three\"\n\n\
                     def missing: Nat := Set.size 1\n\n\
                     def unknown: Nat := nothingHasThis\n\n\
                     def far (v: Vec Nat 2): Nat := v.nothingHasThis\n";

/// A cache without the entries of one small folder of the library, which
/// [`WRONG`] doesn't load.
fn without_vec(name: &str) -> std::path::PathBuf {
    some_entries(name, |name| {
        !name.contains("-std.Vec.") && !name.starts_with(".tmp")
    })
}

/// A server that shows progress, with the check cache in `cache` and `text`
/// open in a project, and nothing checked yet.
fn opened(cache: std::path::PathBuf, text: &str) -> (Inline, Vec<Value>) {
    opened_among(cache, text, &[("src/Demo.sw", text)])
}

/// [`opened`], in a project of the files `files`.
fn opened_among(
    cache: std::path::PathBuf,
    text: &str,
    files: &[(&str, &str)],
) -> (Inline, Vec<Value>) {
    let memory = Arc::new(Memory::with_cache(cache));
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(path, text)| (path.to_string(), text.to_string()))
                .collect(),
        ),
    });
    opened_in(memory, text)
}

/// A server for `memory` that shows progress, with `text` open.
fn opened_in(memory: Arc<Memory>, text: &str) -> (Inline, Vec<Value>) {
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let mut sent = Vec::new();
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize",
               "params": {"capabilities": {"window": {"workDoneProgress": true}}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument":
               {"uri": URI, "languageId": "stitchwort", "version": 1, "text": text}}}),
    ] {
        sent.extend(receive(&mut server, &message));
    }
    (server, sent)
}

fn values(sent: Vec<String>) -> Vec<Value> {
    (sent.iter())
        .map(|m| serde_json::from_str(m).unwrap())
        .collect()
}

fn receive(server: &mut Inline, message: &Value) -> Vec<Value> {
    values(server.receive(&message.to_string()))
}

/// Lets the server work until `until` holds of a message, or to the end:
/// what it sent, and whether there is more to do.
fn work(server: &mut Inline, until: impl Fn(&Value) -> bool) -> (Vec<Value>, bool) {
    let mut sent = Vec::new();
    loop {
        let (out, more) = server.tick();
        let out = values(out);
        let found = out.iter().any(&until);
        sent.extend(out);
        if found || !more {
            return (sent, more);
        }
    }
}

/// The diagnostics published for the open file, each time they were.
fn published(sent: &[Value]) -> Vec<Value> {
    (sent.iter())
        .filter(|m| m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == URI)
        .map(|m| m["params"]["diagnostics"].clone())
        .collect()
}

/// The kinds of the progress messages, and their text.
fn progress(sent: &[Value]) -> (Vec<String>, String) {
    let values: Vec<&Value> = (sent.iter())
        .filter(|m| m["method"] == "$/progress")
        .map(|m| &m["params"]["value"])
        .collect();
    let kinds = (values.iter())
        .map(|v| v["kind"].as_str().unwrap().to_string())
        .collect();
    (kinds, json!(values).to_string())
}

/// A project's first errors wait for the library files that it uses, not for
/// the others (SW-8868), and the user is told while either are checked, and
/// how far that is (SW-8850). With every entry in the cache there is nothing
/// to wait for, and nothing is shown.
#[test]
fn a_projects_first_errors_come_before_the_library_is_checked() {
    big_stack(|| {
        let _ = common::cached_memory(STACK);
        let full = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let (mut server, _) = opened(full.clone(), WRONG);
        let (sent, _) = work(&mut server, |_| false);
        assert_eq!(progress(&sent).0, [""; 0]);
        let whole = published(&sent);
        assert_eq!(whole.len(), 1, "{whole:?}");
        assert!(whole[0].as_array().unwrap().len() >= 4, "{whole:?}");

        let part = without_vec("order");
        let (mut server, _) = opened(part.clone(), WRONG);
        let (sent, more) = work(&mut server, |m| {
            m["method"] == "textDocument/publishDiagnostics"
        });
        assert!(more, "the library is still being checked");
        let (kinds, text) = progress(&sent);
        assert_eq!(kinds.first().map(String::as_str), Some("begin"), "{text}");
        assert!(!kinds.iter().any(|k| k == "end"), "{text}");
        assert!(text.contains("Checking the standard library"), "{text}");
        assert!(text.contains("then its errors are shown"), "{text}");
        assert_eq!(published(&sent), whole);

        // The rest of the library, and then the same answers again: nothing
        // that was shown is taken back.
        let (sent, _) = work(&mut server, |_| false);
        let (kinds, text) = progress(&sent);
        assert_eq!(kinds.last().map(String::as_str), Some("end"), "{text}");
        assert_eq!(kinds.iter().filter(|k| *k == "end").count(), 1, "{text}");
        assert!(text.contains("are shown already"), "{text}");
        assert!(published(&sent).iter().all(|d| *d == whole[0]), "{sent:?}");
        let root = std::path::Path::new("/memory/proj");
        let (stats, _) = server.project_cache_stats(root).unwrap();
        assert!(stats.misses > 0, "{stats:?}");

        // Everything checked is in the cache for the next time.
        let (mut server, _) = opened(part.clone(), WRONG);
        let (sent, _) = work(&mut server, |_| false);
        let _ = std::fs::remove_dir_all(&part);
        assert_eq!(progress(&sent).0, [""; 0]);
        assert_eq!(published(&sent), whole);
    });
}

/// While the rest of the library is checked, an edit is answered before it,
/// and a request that reads the whole library doesn't wait for it (SW-8868).
#[test]
fn an_edit_while_the_library_is_checked_is_answered_first() {
    big_stack(|| {
        let part = without_vec("edit");
        let (mut server, _) = opened(part.clone(), WRONG);
        let shown = |m: &Value| m["method"] == "textDocument/publishDiagnostics";
        let _ = work(&mut server, shown);
        // Into the rest, so that the steps are gone.
        let _ = server.tick();
        let text = "namespace Demo\n\ndef right: Nat := 3\n";
        let mut sent = receive(
            &mut server,
            &json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": text}]}}),
        );
        let (more_sent, more) = work(&mut server, shown);
        sent.extend(more_sent);
        assert!(more, "the library is still being checked");
        assert_eq!(published(&sent), [json!([])]);
        assert!(!progress(&sent).0.iter().any(|k| k == "end"));

        let rename = json!({"jsonrpc": "2.0", "id": 7, "method": "textDocument/rename", "params": {
            "textDocument": {"uri": URI}, "position": {"line": 2, "character": 5},
            "newName": "other"}});
        let mut sent = receive(&mut server, &rename);
        sent.extend(values(server.tick().0));
        let answer = (sent.iter()).find(|m| m["id"] == 7).expect("an answer");
        assert!(
            (answer["error"]["message"].as_str()).is_some_and(|m| m.contains("still being")),
            "{answer}"
        );

        let (sent, _) = work(&mut server, |_| false);
        let _ = std::fs::remove_dir_all(&part);
        assert!(published(&sent).iter().all(|d| *d == json!([])));
        // With all of it there, the rename is made.
        let mut sent = receive(&mut server, &rename);
        sent.extend(work(&mut server, |m| m["id"] == 7).0);
        let answer = (sent.iter()).find(|m| m["id"] == 7).expect("an answer");
        assert!(answer["result"].is_object(), "{answer}");
    });
}

/// A library file whose check was stopped part-way by an edit leaves nothing
/// behind: it is checked again, and the cache has whole entries only
/// (SW-8868).
#[test]
fn a_library_file_stopped_part_way_is_checked_again() {
    use stitchwort_driver::check_cache::CheckCache;
    use stitchwort_driver::live::LiveProject;
    big_stack(|| {
        let part = without_vec("stopped");
        let entries = || std::fs::read_dir(part.join("check")).unwrap().count();
        let before = entries();
        let live = || {
            let mut session = stitchwort_driver::driver::Session::editor_for_stack(STACK);
            (session.elab).set_check_cache(std::rc::Rc::new(CheckCache::at(&part)));
            let files = [("src/Demo.sw".to_string(), "namespace Demo\n".to_string())].into();
            LiveProject::new_growing(session, "proj", None, files, &Default::default())
        };
        let mut stopped = live();
        stopped.caller_clears_cancel();
        assert!(stopped.growing());
        let flag = stopped.session.cancel_flag();
        // Each file is stopped once, the first time it is come to.
        while stopped.growing() {
            flag.store(true, std::sync::atomic::Ordering::Relaxed);
            assert!(stopped.grow_library().is_err());
            assert!(stopped.growing());
            flag.store(false, std::sync::atomic::Ordering::Relaxed);
            stopped.grow_library().expect("not stopped");
        }
        assert!(entries() > before);
        assert!(stopped.session.elab.all_libraries_loaded());
        assert!(stopped.fatal().is_empty(), "{:?}", stopped.fatal());
        // Every entry reads.
        let again = live();
        let _ = std::fs::remove_dir_all(&part);
        assert!(!again.growing());
        assert_eq!(again.check_cache_stats().misses, 0);
    });
}

/// A request about a place in the open file.
fn asked(id: u32, method: &str, line: u32, character: u32) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "method": method, "params": {
        "textDocument": {"uri": URI}, "position": {"line": line, "character": character}}})
}

/// The result of request `id`, if it was answered.
fn result(sent: &[Value], id: u32) -> Option<Value> {
    (sent.iter())
        .find(|m| m["id"] == id && m["method"].is_null())
        .map(|m| m["result"].clone())
}

/// The names, kinds and namespaces a completion offers.
fn offered(completion: &Value) -> std::collections::BTreeMap<String, String> {
    (completion["items"].as_array().unwrap().iter())
        .map(|i| {
            let rest = format!("{} {}", i["kind"], i["labelDetails"]);
            (i["label"].as_str().unwrap().to_string(), rest)
        })
        .collect()
}

/// While the library is still being checked for a project, the members after
/// a `.` and the context at a position are answered with what the file uses
/// of it (SW-8879). A member offered then is one that is offered with the
/// whole library, and the client is told to ask again for the others; the
/// context is the same.
#[test]
fn members_and_the_context_are_answered_while_the_library_is_checked() {
    big_stack(|| {
        for (n, (receiver, some)) in [
            ("xs: List Nat", "map"),
            ("xs: Text", "trim"),
            ("xs: Nat", "toText"),
            ("xs: Option Nat", "map"),
        ]
        .into_iter()
        .enumerate()
        {
            let text = format!(
                "namespace Demo\n\ntheorem same (n: Nat) (h: n = 3): n = 3 := ?\n\n\
                 def f ({receiver}): Nat := xs.\n"
            );
            let end = text.lines().last().unwrap().chars().count() as u32;
            let part = without_vec(&format!("members{n}"));
            let (mut server, _) = opened(part.clone(), &text);
            let _ = work(&mut server, |m| {
                m["method"] == "textDocument/publishDiagnostics"
            });
            let ask = |server: &mut Inline, id: u32, method: &str, line: u32, character: u32| {
                let mut sent = receive(server, &asked(id, method, line, character));
                sent.extend(values(server.tick().0));
                result(&sent, id).expect("answered at once")
            };
            let early = ask(&mut server, 5, "textDocument/completion", 4, end);
            let context = ask(&mut server, 6, "stitchwort/contextAt", 2, 43);
            assert_eq!(early["isIncomplete"], true);
            // Neither has checked what the file doesn't use.
            let vec = (std::fs::read_dir(part.join("check")).unwrap()).any(|e| {
                e.unwrap()
                    .file_name()
                    .to_string_lossy()
                    .contains("-std.Vec.")
            });
            assert!(!vec, "{receiver}: the rest of the library was checked");
            assert_eq!(context["type"], "n = 3", "{context}");

            let (_, more) = work(&mut server, |_| false);
            assert!(!more);
            let whole = ask(&mut server, 7, "textDocument/completion", 4, end);
            assert_eq!(ask(&mut server, 8, "stitchwort/contextAt", 2, 43), context);
            let _ = std::fs::remove_dir_all(&part);

            let (early, whole) = (offered(&early), offered(&whole));
            let wrong: Vec<_> = (early.iter())
                .filter(|(name, rest)| whole.get(*name) != Some(rest))
                .collect();
            assert!(wrong.is_empty(), "{receiver}: {wrong:?}");
            assert!(early.contains_key(some), "{receiver}: {early:?}");
            let later: Vec<_> = (whole.keys())
                .filter(|name| !early.contains_key(*name))
                .collect();
            // Nearly all of them are known from the library's source.
            assert!(
                later.len() * 10 <= whole.len(),
                "{receiver}: {} of {}: {later:?}",
                later.len(),
                whole.len()
            );
        }
    });
}

/// A search among the library's declarations waits while the library is
/// checked, without holding up what is asked after it, and then finds what
/// it would have found with the library there from the start (SW-8868,
/// SW-8879).
#[test]
fn a_search_waits_for_the_library_and_holds_nothing_up() {
    big_stack(|| {
        let text = "namespace Demo\n\ntheorem same (n: Nat) (h: n = 3): n = 3 := ?\n";
        let search = json!({"jsonrpc": "2.0", "id": 5, "method": "stitchwort/search", "params": {
            "textDocument": {"uri": URI}, "query": "Vec a n → List a", "limit": 5}});
        let found = |server: &mut Inline| {
            let mut sent = receive(server, &search);
            sent.extend(work(server, |m| m["id"] == 5).0);
            result(&sent, 5).expect("answered")
        };
        let full = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let _ = common::cached_memory(STACK);
        let (mut server, _) = opened(full, text);
        let _ = work(&mut server, |_| false);
        let whole = found(&mut server);
        assert!(whole["results"].to_string().contains("Vec."), "{whole}");

        let part = without_vec("search");
        let (mut server, _) = opened(part.clone(), text);
        let _ = work(&mut server, |m| {
            m["method"] == "textDocument/publishDiagnostics"
        });
        let mut sent = receive(&mut server, &search);
        sent.extend(receive(
            &mut server,
            &asked(6, "stitchwort/contextAt", 2, 43),
        ));
        sent.extend(values(server.tick().0));
        assert_eq!(result(&sent, 6).expect("not held up")["type"], "n = 3");
        assert_eq!(result(&sent, 5), None);
        let (sent, _) = work(&mut server, |m| m["id"] == 5);
        let _ = std::fs::remove_dir_all(&part);
        let end = (sent.iter())
            .position(|m| m["method"] == "$/progress" && m["params"]["value"]["kind"] == "end");
        assert!(end.is_some(), "answered before the library was there");
        let later = result(&sent, 5).expect("answered");
        assert_eq!(later["results"], whole["results"]);
    });
}

/// The errors of the open file of a project of several namespaces come
/// before the library is checked, with those it uses from the other
/// namespaces resolved, and the other files' after (SW-8868, SW-8879).
#[test]
fn a_project_of_several_namespaces_gets_the_open_files_errors_early() {
    big_stack(|| {
        let demo = "namespace Demo\n\nimport Demo.Base (three)\n\n\
                    def wrong: Text := three\n";
        let base = "namespace Demo.Base\n\ndef three: Nat := 3\n\ndef bad: Nat := \"x\"\n";
        let far = "namespace Demo.Far\n\ndef bad: Nat := \"y\"\n";
        let part = without_vec("several");
        let files = [
            ("src/Demo.sw", demo),
            ("src/Base.sw", base),
            ("src/Far.sw", far),
        ];
        let (mut server, _) = opened_among(part.clone(), demo, &files);
        let of = |sent: &[Value], file: &str| -> Option<String> {
            (sent.iter().rev())
                .find(|m| {
                    m["method"] == "textDocument/publishDiagnostics"
                        && (m["params"]["uri"].as_str()).is_some_and(|u| u.ends_with(file))
                })
                .map(|m| m["params"]["diagnostics"].to_string())
        };
        let (sent, more) = work(&mut server, |m| {
            m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == URI
        });
        assert!(more, "the library is still being checked");
        assert!(!progress(&sent).0.iter().any(|k| k == "end"));
        let early = of(&sent, "/Demo.sw").expect("published");
        assert!(early.contains("E-TYPE-MISMATCH"), "{early}");
        assert!(!early.contains("E-UNKNOWN"), "{early}");

        let (sent, _) = work(&mut server, |_| false);
        let _ = std::fs::remove_dir_all(&part);
        assert!(of(&sent, "/Demo.sw").is_none_or(|d| d == early));
        let far = of(&sent, "/Far.sw").expect("published");
        assert!(far.contains("E-TYPE-MISMATCH"), "{far}");
    });
}

/// "Expand rewrite repeatedly" in a project is answered from what the file
/// uses of the library, while the rest is still being checked, and with all
/// of it there from the check cache, though the cache has the file's own
/// namespace, whose steps only checking it gives (SW-8869, SW-8895).
#[test]
fn expand_in_a_project_checks_no_library_file_that_the_file_does_not_use() {
    big_stack(|| {
        let text = "namespace Demo\n\nimport Std (Eq, List, Nat)\n\n\
                    rules appends := [List.appendAssoc, List.appendNil]\n\n\
                    theorem regroup ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = \
                    xs ++ (ys ++ zs) := rewrite repeatedly [appends]\n";
        let part = without_vec("expand");
        let kept = |unit: &str| {
            (std::fs::read_dir(part.join("check")).unwrap())
                .any(|e| (e.unwrap().file_name().to_string_lossy()).contains(unit))
        };
        let at = text.lines().nth(6).unwrap().find("repeatedly").unwrap();
        let ask = |server: &mut Inline, id: u32| {
            let at = json!({"line": 6, "character": at});
            let mut sent = receive(
                server,
                &json!({"jsonrpc": "2.0", "id": id, "method": "textDocument/codeAction",
                        "params": {"textDocument": {"uri": URI}, "range": {"start": at, "end": at},
                                   "context": {"diagnostics": []}}}),
            );
            sent.extend(values(server.tick().0));
            let actions = result(&sent, id).expect("answered at once");
            (actions.as_array().into_iter().flatten())
                .find(|a| a["title"] == "Expand rewrite repeatedly")
                .unwrap_or_else(|| panic!("not offered: {actions}"))
                .clone()
        };
        let (mut server, _) = opened(part.clone(), text);
        let _ = work(&mut server, |m| {
            m["method"] == "textDocument/publishDiagnostics"
        });
        let early = ask(&mut server, 5);
        assert!(!kept("-std.Vec."), "the rest of the library was checked");
        assert!(early.to_string().contains("List.appendAssoc"), "{early}");

        let (_, more) = work(&mut server, |_| false);
        assert!(!more);
        assert!(kept("-ns.Demo+nav"), "the namespace has no entry");
        assert_eq!(ask(&mut server, 6), early);
        let _ = std::fs::remove_dir_all(&part);
    });
}

/// A search sent right after the file is opened, before the checker has come
/// to it, waits for the checker to check the library rather than checking it
/// itself (SW-8895).
#[test]
fn a_search_before_the_project_is_open_leaves_the_library_to_the_checker() {
    big_stack(|| {
        let text = "namespace Demo\n\ndef three: Nat := 3\n";
        let part = without_vec("first");
        let (mut server, _) = opened(part.clone(), text);
        let mut sent = receive(
            &mut server,
            &json!({"jsonrpc": "2.0", "id": 5, "method": "stitchwort/search", "params": {
                "textDocument": {"uri": URI}, "query": "Vec a n → List a", "limit": 5}}),
        );
        sent.extend(work(&mut server, |m| m["id"] == 5).0);
        let _ = std::fs::remove_dir_all(&part);
        let found = result(&sent, 5).expect("answered");
        assert!(found["results"].to_string().contains("Vec."), "{found}");
        assert_eq!(published(&sent), [json!([])], "the errors came first");
        let kinds = progress(&sent).0;
        assert_eq!(kinds.last().map(String::as_str), Some("end"), "{kinds:?}");
    });
}

/// A search from a file on its own looks in the whole library, which with an
/// empty cache is minutes of checking: the user is told at once, and how far
/// that is (SW-8930). With every entry there, nothing is shown.
#[test]
fn a_search_of_a_file_on_its_own_tells_of_the_library_it_checks() {
    big_stack(|| {
        let text = "namespace OnItsOwn\n\ndef three: Nat := 3\n";
        let part = without_vec("lone");
        let kinds_and_text = || {
            let memory = Arc::new(Memory::with_lone_cache(part.clone()));
            let (mut server, _) = opened_in(memory, text);
            // The file's own check first, which needs no `Vec`.
            let _ = work(&mut server, |_| false);
            let mut sent = receive(
                &mut server,
                &json!({"jsonrpc": "2.0", "id": 5, "method": "stitchwort/search", "params": {
                    "textDocument": {"uri": URI}, "query": "Vec a n → List a", "limit": 5}}),
            );
            sent.extend(work(&mut server, |m| m["id"] == 5).0);
            let found = result(&sent, 5).expect("answered");
            assert!(found["results"].to_string().contains("Vec."), "{found}");
            progress(&sent)
        };
        let (kinds, text) = kinds_and_text();
        assert_eq!(kinds.first().map(String::as_str), Some("begin"), "{text}");
        assert_eq!(kinds.last().map(String::as_str), Some("end"), "{text}");
        assert!(text.contains("Checking the standard library"), "{text}");
        assert!(text.contains("The search looks in all of them"), "{text}");
        // Another server's first search, in another thread's place: the
        // session that this thread keeps has the library.
        let again = std::thread::scope(|s| {
            (std::thread::Builder::new().stack_size(STACK))
                .spawn_scoped(s, kinds_and_text)
                .unwrap()
                .join()
                .unwrap()
        });
        let _ = std::fs::remove_dir_all(&part);
        assert_eq!(again.0, [""; 0], "{}", again.1);
    });
}

/// Nothing is waited for that doesn't come: the search is answered when the
/// project turns out not to be readable, when opening it panics, and when it
/// was open already (SW-8895).
#[test]
fn a_search_does_not_wait_for_a_project_that_does_not_open() {
    big_stack(|| {
        let _ = common::cached_memory(STACK);
        let full = stitchwort_driver::driver::test_std_cache_dir(STACK).join("lsp");
        let root = std::path::PathBuf::from("/memory/proj");
        let search = json!({"jsonrpc": "2.0", "id": 5, "method": "stitchwort/search", "params": {
            "textDocument": {"uri": URI}, "query": "\"three\"", "limit": 5}});
        let text = "namespace Demo\n\ndef three: Nat := 3\n";
        for broken in ["unreadable", "panics"] {
            let memory = Arc::new(Memory::with_cache(full.clone()));
            memory.add(MemoryProject {
                root: root.clone(),
                sources: vec!["src".into()],
                files: Arc::new([("src/Demo.sw".to_string(), text.to_string())].into()),
            });
            let options = Options::new(STACK);
            let fault = match broken {
                "unreadable" => &options.faults.project_unreadable,
                _ => &options.faults.load_panic,
            };
            *fault.lock().unwrap() = Some(root.clone());
            let mut server = Inline::new(options, memory).unwrap();
            let open = json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
                "textDocument": {"uri": URI, "languageId": "stitchwort", "version": 1,
                                 "text": text}}});
            let _ = receive(&mut server, &open);
            let mut sent = receive(&mut server, &search);
            // With threads the checker is started again; here it goes on.
            let first = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| server.tick()));
            sent.extend(first.map(|(out, _)| values(out)).unwrap_or_default());
            sent.extend(work(&mut server, |m| m["id"] == 5).0);
            assert!(result(&sent, 5).is_some(), "{broken}: {sent:?}");
        }
        let (mut server, _) = opened(full, text);
        let _ = work(&mut server, |_| false);
        let again = json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": URI, "languageId": "stitchwort", "version": 2, "text": text}}});
        let _ = receive(&mut server, &again);
        let mut sent = receive(&mut server, &search);
        sent.extend(values(server.tick().0));
        assert!(result(&sent, 5).is_some(), "{sent:?}");
    });
}
