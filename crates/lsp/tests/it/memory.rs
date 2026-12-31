//! The server without threads ([`Inline`]) over a project held in memory,
//! as the playground's editor runs it: no disk, and the configuration
//! given parsed.

use std::sync::Arc;

use serde_json::{Value, json};
use stitchwort_lsp::{Inline, MemoryProject, Options};

use crate::common;

use crate::common::STACK;

type CollectedEntries = Arc<std::sync::Mutex<Vec<(String, String, [u8; 32], Vec<u8>)>>>;

#[test]
fn a_project_in_memory_is_checked_as_a_project() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(project_body)
        .unwrap()
        .join()
        .unwrap();
}

fn project_body() {
    let files = [
        ("src/First.sw", "namespace First\n\ndef one: Nat := 1\n"),
        (
            "src/Second.sw",
            "namespace Second\nimport First (one)\n\ndef two: Nat := one + one\n\ndef input: Text := include \"../data/input.txt\"\n\ndef bad: Nat := \"oops\"\n",
        ),
        ("data/input.txt", "hello\n"),
        // Outside the source folders: not part of the project.
        ("notes/Stray.sw", "def broken: Nat := \"stray\"\n"),
    ];
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let mut sent = Vec::new();
    let send = |server: &mut Inline, message: Value| {
        let out = server.receive(&message.to_string());
        out.into_iter()
            .map(|m| serde_json::from_str::<Value>(&m).unwrap())
            .collect::<Vec<_>>()
    };
    sent.extend(send(
        &mut server,
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
    ));
    sent.extend(send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    ));
    let uri = "file:///memory/proj/src/Second.sw";
    sent.extend(send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri, "languageId": "stitchwort", "version": 1, "text": files[1].1,
        }}}),
    ));
    loop {
        let (out, more) = server.tick();
        sent.extend(
            out.iter()
                .map(|m| serde_json::from_str::<Value>(m).unwrap()),
        );
        if !more {
            break;
        }
    }
    let published: Vec<&Value> = (sent.iter())
        .filter(|m| m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri)
        .collect();
    let last = published.last().expect("diagnostics for Second.sw");
    let messages: Vec<&str> = (last["params"]["diagnostics"].as_array().unwrap().iter())
        .map(|d| d["message"].as_str().unwrap())
        .collect();
    // `one` comes from the other file and the include from the data file:
    // only the type error is left.
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(messages[0].contains("Text"), "{messages:?}");

    // Go to definition on the include's path: the data file, in memory.
    let at = files[1].1.find("../data").unwrap();
    let line = files[1].1[..at].matches('\n').count();
    let character = at - files[1].1[..at].rfind('\n').unwrap() - 1;
    let reply = send(
        &mut server,
        json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition", "params": {
            "textDocument": {"uri": uri}, "position": {"line": line, "character": character},
        }}),
    );
    assert_eq!(
        reply[0]["result"]["uri"], "file:///memory/proj/data/input.txt",
        "{reply:?}"
    );
}

/// A project's diagnostics are published before the library is indexed
/// (SW-5749), and the requests that read the library files' answers still
/// get them: the references to a library declaration from the library's own
/// files, and anything asked of a library document.
#[test]
fn requests_that_read_the_library_are_answered_though_it_is_indexed_late() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(late_library_body)
        .unwrap()
        .join()
        .unwrap();
}

fn late_library_body() {
    let text = "namespace Uses\nimport Std (List)\n\ndef h: List Nat := List.filterMap [1] Some\n";
    let root = std::path::Path::new("/memory/late");
    let uri = "file:///memory/late/src/Uses.sw";
    // A server with the project checked and its diagnostics published.
    let checked = || {
        let memory = common::cached_memory(STACK);
        memory.add(MemoryProject {
            root: root.into(),
            sources: vec!["src".into()],
            files: Arc::new([("src/Uses.sw".to_string(), text.to_string())].into()),
        });
        let mut server = Inline::new(Options::new(STACK), memory).unwrap();
        for message in [
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
            json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri, "languageId": "stitchwort", "version": 1, "text": text,
            }}}),
        ] {
            server.receive(&message.to_string());
        }
        let mut sent = Vec::new();
        loop {
            let (out, more) = server.tick();
            sent.extend(out);
            if !more {
                break;
            }
        }
        let published = (sent.iter())
            .map(|m| serde_json::from_str::<Value>(m).unwrap())
            .rfind(|m| {
                m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri
            })
            .expect("diagnostics for Uses.sw");
        assert_eq!(published["params"]["diagnostics"], json!([]), "{published}");
        server
    };
    let ask = |server: &mut Inline, method: &str, uri: &str, line: usize, character: usize| {
        let mut params = json!({
            "textDocument": {"uri": uri}, "position": {"line": line, "character": character},
        });
        if method == "textDocument/references" {
            params["context"] = json!({"includeDeclaration": false});
        }
        let reply = server.receive(
            &json!({"jsonrpc": "2.0", "id": 7, "method": method, "params": params}).to_string(),
        );
        let reply: Value = serde_json::from_str(&reply[0]).unwrap();
        reply["result"].clone()
    };
    let column = text.lines().nth(3).unwrap().find("filterMap").unwrap();

    // Hover and go to definition are answered from the project's own files.
    let mut server = checked();
    assert!(!server.library_stored(root));
    let hover = ask(&mut server, "textDocument/hover", uri, 3, column);
    assert!(hover.to_string().contains("filterMap"), "{hover}");
    let definition = ask(&mut server, "textDocument/definition", uri, 3, column);
    let std_uri = definition["uri"].as_str().unwrap().to_string();
    // A `stitchwort-std:` document, or the real file when the library was
    // read from a directory.
    let std_file = (std_uri.strip_prefix("stitchwort-std:"))
        .or_else(|| std_uri.rsplit_once("/std/").map(|(_, file)| file))
        .unwrap_or_else(|| panic!("{definition}"))
        .to_string();
    assert!(!server.library_stored(root));
    // The references include the library's own uses of `List.filterMap`.
    let refs = ask(&mut server, "textDocument/references", uri, 3, column);
    let refs = refs.as_array().unwrap();
    assert!(refs.iter().any(|r| r["uri"] == uri), "{refs:?}");
    assert!(refs.iter().any(|r| r["uri"] != uri), "{refs:?}");
    assert!(server.library_stored(root));

    // The project loaded again (the page closed and reopened it) keeps the
    // library files' answers: they aren't indexed a second time, and the
    // references still include the library's.
    server.forget_project(root);
    server.receive(
        &json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": {"uri": uri, "version": 2},
            "contentChanges": [{"text": format!("{text}\ndef again: Nat := 1\n")}],
        }})
        .to_string(),
    );
    while server.tick().1 {}
    stitchwort_driver::live::phases::take();
    assert!(server.library_stored(root));
    let again = ask(&mut server, "textDocument/references", uri, 3, column);
    assert_eq!(again.as_array().unwrap(), refs, "{again}");
    let phases = stitchwort_driver::live::phases::take();
    assert!(!phases.contains("library answers"), "{phases}");

    // A library document, asked about first: the recursive case of
    // `filterMap` calls `List.consSome`.
    let mut server = checked();
    let source = stitchwort_elab::std_source(&std_file, 64 << 20).unwrap();
    let (line, found) = (source.lines().enumerate())
        .find(|(_, l)| l.contains("List.consSome (f x)"))
        .unwrap();
    let column = found.find("List.consSome").unwrap() + 6;
    let hover = ask(&mut server, "textDocument/hover", &std_uri, line, column);
    assert!(hover.to_string().contains("consSome"), "{hover}");
    assert!(server.library_stored(root));
    let definition = ask(
        &mut server,
        "textDocument/definition",
        &std_uri,
        line,
        column,
    );
    assert!(definition["uri"].as_str().is_some(), "{definition}");
}

#[test]
fn files_the_client_asks_for_are_checked_and_announced_with_the_one_edited() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(focus_body)
        .unwrap()
        .join()
        .unwrap();
}

fn focus_body() {
    let files = [
        ("src/First.sw", "namespace First\n\ndef one: Nat := 1\n"),
        (
            "src/Second.sw",
            "namespace Second\nimport First (one)\n\ndef two: Nat := one + one\n",
        ),
        (
            "src/Extra.sw",
            "namespace Extra\n\ndef bad: Nat := \"extra\"\n",
        ),
        (
            "src/Other.sw",
            "namespace Other\n\ndef bad: Nat := \"other\"\n",
        ),
    ];
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let send = |server: &mut Inline, message: Value| {
        server
            .receive(&message.to_string())
            .into_iter()
            .map(|m| serde_json::from_str::<Value>(&m).unwrap())
            .collect::<Vec<_>>()
    };
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
    );
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    );
    let uri = |name: &str| format!("file:///memory/proj/src/{name}.sw");
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "stitchwort/focus", "params": {"uris": [uri("Extra")]}}),
    );
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri("Second"), "languageId": "stitchwort", "version": 3, "text": files[1].1,
        }}}),
    );
    let mut sent = Vec::new();
    loop {
        let (out, more) = server.tick();
        sent.extend(
            out.iter()
                .map(|m| serde_json::from_str::<Value>(m).unwrap()),
        );
        if !more || sent.iter().any(|m| m["method"] == "stitchwort/checked") {
            break;
        }
    }
    let announced = sent.iter().find(|m| m["method"] == "stitchwort/checked");
    let published = |name: &str| {
        (sent.iter())
            .rfind(|m| {
                m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri(name)
            })
            .map(|m| m["params"]["diagnostics"].as_array().unwrap().len())
    };
    // Extra was asked for: checked and published before the announcement,
    // while Other, which nobody asked for, waits for the rest.
    let announced = announced.expect("the announcement");
    assert_eq!(
        announced["params"]["versions"],
        json!({ uri("Second"): 3 }),
        "{announced}"
    );
    assert_eq!(published("Second"), Some(0));
    assert_eq!(published("Extra"), Some(1));
    assert_eq!(published("Other"), None);
}

#[test]
fn a_document_is_announced_while_the_project_opened_before_it_is_unchecked() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(announce_other_body)
        .unwrap()
        .join()
        .unwrap();
}

fn announce_other_body() {
    let memory = common::cached_memory(STACK);
    let projects = [
        (
            "/memory/one",
            "One",
            "namespace One\n\ndef value: Nat := 1\n",
        ),
        (
            "/memory/two",
            "Two",
            "namespace Two\n\ndef value: Nat := 1\n",
        ),
    ];
    for (root, _, text) in projects {
        memory.add(MemoryProject {
            root: root.into(),
            sources: vec!["src".into()],
            files: Arc::new(
                std::iter::once(("src/Main.sw".to_string(), text.to_string())).collect(),
            ),
        });
    }
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let send = |server: &mut Inline, message: Value| {
        server
            .receive(&message.to_string())
            .into_iter()
            .map(|m| serde_json::from_str::<Value>(&m).unwrap())
            .collect::<Vec<_>>()
    };
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
    );
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    );
    let uri = |root: &str| format!("file://{root}/src/Main.sw");
    for (root, _, text) in projects {
        send(
            &mut server,
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri(root), "languageId": "stitchwort", "version": 1, "text": text,
            }}}),
        );
    }
    let mut sent = Vec::new();
    loop {
        let (out, more) = server.tick();
        sent.extend(
            out.iter()
                .map(|m| serde_json::from_str::<Value>(m).unwrap()),
        );
        if !more || sent.iter().any(|m| m["method"] == "stitchwort/checked") {
            break;
        }
    }
    // The second document is checked and announced; the first project's
    // focus isn't checked yet, since the second is edited last, and mustn't
    // hold the second back (the page waits for its own document's version).
    let announced = sent
        .iter()
        .find(|m| m["method"] == "stitchwort/checked")
        .expect("the second project's document is announced");
    assert_eq!(
        announced["params"]["versions"],
        json!({ uri("/memory/two"): 1 }),
        "{announced}"
    );
}

#[test]
fn a_project_that_cannot_be_analysed_publishes_its_error_and_is_announced() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(cycle_body)
        .unwrap()
        .join()
        .unwrap();
}

fn cycle_body() {
    let files = [
        (
            "src/First.sw",
            "namespace First\nimport Second (two)\n\ndef one: Nat := two\n",
        ),
        (
            "src/Second.sw",
            "namespace Second\nimport First (one)\n\ndef two: Nat := one\n",
        ),
    ];
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": "file:///memory/proj/src/First.sw", "languageId": "stitchwort", "version": 1, "text": files[0].1,
        }}}),
    ] {
        server.receive(&message.to_string());
    }
    let mut sent = Vec::new();
    loop {
        let (out, more) = server.tick();
        sent.extend(
            out.iter()
                .map(|m| serde_json::from_str::<Value>(m).unwrap()),
        );
        if !more {
            break;
        }
    }
    let errors: usize = (sent.iter())
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .map(|m| m["params"]["diagnostics"].as_array().unwrap().len())
        .sum();
    assert!(errors > 0, "the cycle is reported: {sent:?}");
    let announced = (sent.iter()).position(|m| m["method"] == "stitchwort/checked");
    let published = (sent.iter()).position(|m| m["method"] == "textDocument/publishDiagnostics");
    assert!(announced > published && published.is_some(), "{sent:?}");
}

#[test]
fn a_namespace_between_two_asked_for_is_checked_in_order() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(between_body)
        .unwrap()
        .join()
        .unwrap();
}

fn between_body() {
    let files = [
        ("src/First.sw", "namespace First\n\ndef one: Nat := 1\n"),
        (
            "src/Second.sw",
            "namespace Second\nimport First (one)\n\ndef two: Nat := one + one\n",
        ),
        (
            "src/Third.sw",
            "namespace Third\nimport Second (two)\nimport First (one)\n\ndef three: Nat := two + one\n",
        ),
    ];
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let uri = |name: &str| format!("file:///memory/proj/src/{name}.sw");
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        // Second is only used by what was asked for, and uses First.
        json!({"jsonrpc": "2.0", "method": "stitchwort/focus", "params": {"uris": [uri("First"), uri("Third")]}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri("First"), "languageId": "stitchwort", "version": 1, "text": files[0].1,
        }}}),
    ] {
        server.receive(&message.to_string());
    }
    let mut sent = Vec::new();
    loop {
        let (out, more) = server.tick();
        sent.extend(
            out.iter()
                .map(|m| serde_json::from_str::<Value>(m).unwrap()),
        );
        if !more || sent.iter().any(|m| m["method"] == "stitchwort/checked") {
            break;
        }
    }
    let wrong: Vec<&Value> = (sent.iter())
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .filter(|m| !m["params"]["diagnostics"].as_array().unwrap().is_empty())
        .collect();
    assert!(wrong.is_empty(), "{wrong:?}");
}

#[test]
fn a_namespace_whose_import_failed_gets_one_error_there_until_the_import_is_fixed() {
    // A type error or a syntax error in `First`'s body: `Second` is
    // checked, against `one`'s stand-in, and says once, on the import,
    // what waits for the broken name (D3524, D3527). A syntax error in
    // `one`'s header: what uses it waits, and the rest is checked.
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(failed_import_body)
        .unwrap()
        .join()
        .unwrap();
}

fn failed_import_body() {
    let good = "namespace First\n\ndef one: Nat := 1\n\ndef two: Nat := 2\n";
    let broken = "namespace First\n\ndef one: Nat := \"oops\"\n\ndef two: Nat := 2\n";
    let unparsed = "namespace First\n\ndef one: Nat := (1\n\ndef two: Nat := 2\n";
    let headless = "namespace First\n\ndef one: := 1\n\ndef two: Nat := 2\n";
    // `three` and `four` only refer to `one`, so a type error in it leaves
    // them checked against its statement (D3527); `oneIs` must compute it,
    // so waits.
    let second = "namespace Second\nimport First (one, two)\n\ndef three: Nat := one + two\n\ndef four: Nat := three + one\n\ntheorem oneIs: one = 1 := byComputing\n";
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            [("src/First.sw", good), ("src/Second.sw", second)]
                .iter()
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let uri = |name: &str| format!("file:///memory/proj/src/{name}.sw");
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri("Second"), "languageId": "stitchwort", "version": 1, "text": second,
        }}}),
    ] {
        server.receive(&message.to_string());
    }
    let settle = |server: &mut Inline| {
        let mut sent = Vec::new();
        loop {
            let (out, more) = server.tick();
            sent.extend(
                out.iter()
                    .map(|m| serde_json::from_str::<Value>(m).unwrap()),
            );
            if !more {
                return sent;
            }
        }
    };
    // The codes last published for a file.
    let codes = |sent: &[Value], name: &str| -> Option<Vec<String>> {
        (sent.iter())
            .rfind(|m| {
                m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri(name)
            })
            .map(|m| {
                (m["params"]["diagnostics"].as_array().unwrap().iter())
                    .map(|d| d["code"].as_str().unwrap().to_string())
                    .collect()
            })
    };
    let change = |server: &mut Inline, version: u32, text: &str| {
        server.receive(
            &json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri("First"), "version": version},
                "contentChanges": [{"text": text}],
            }})
            .to_string(),
        );
    };
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "Second"), Some(vec![]));
    // Hover and go-to-definition on `one` in `three`'s body, line 3.
    let mut next_id = 100;
    let mut ask = |server: &mut Inline, method: &str| -> Value {
        next_id += 1;
        let mut sent = server.receive(
            &json!({"jsonrpc": "2.0", "id": next_id, "method": method, "params": {
                "textDocument": {"uri": uri("Second")},
                "position": {"line": 3, "character": 19},
            }})
            .to_string(),
        );
        sent.extend(settle(server).iter().map(|m| m.to_string()));
        (sent.iter())
            .map(|m| serde_json::from_str::<Value>(m).unwrap())
            .find(|m| m["id"] == next_id)
            .map(|m| m["result"].clone())
            .unwrap_or(Value::Null)
    };
    let hover = ask(&mut server, "textDocument/hover");
    let definition = ask(&mut server, "textDocument/definition");
    assert!(hover.to_string().contains("one"), "{hover}");
    assert!(definition.to_string().contains("First.sw"), "{definition}");

    // Breaking the shared file after the dependent was checked clean.
    change(&mut server, 2, broken);
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "First"), Some(vec!["E-TYPE-MISMATCH".into()]));
    assert_eq!(codes(&sent, "Second"), Some(vec!["E-USES-FAILED".into()]));
    // The dependent is checked: hover and definition still work.
    assert_eq!(ask(&mut server, "textDocument/hover"), hover);
    assert_eq!(ask(&mut server, "textDocument/definition"), definition);

    // A syntax error in a body instead: the same.
    change(&mut server, 4, good);
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "Second"), Some(vec![]));
    change(&mut server, 5, unparsed);
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "First"), Some(vec!["E-PARSE".into()]));
    assert_eq!(codes(&sent, "Second"), Some(vec!["E-USES-FAILED".into()]));
    assert_eq!(ask(&mut server, "textDocument/hover"), hover);
    assert_eq!(ask(&mut server, "textDocument/definition"), definition);

    // And in a header, which loses `one`: its import says it can't be
    // found, and `two` is still checked.
    change(&mut server, 6, headless);
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "First"), Some(vec!["E-PARSE".into()]));
    assert_eq!(codes(&sent, "Second"), Some(vec!["E-USES-FAILED".into()]));

    // Fixing the shared file checks the dependent again.
    change(&mut server, 7, good);
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "First"), Some(vec![]));
    assert_eq!(codes(&sent, "Second"), Some(vec![]));
    assert_eq!(ask(&mut server, "textDocument/hover"), hover);
}

#[test]
fn what_needs_an_instance_with_an_error_waits_for_it_until_it_is_fixed() {
    // SW-2970: an instance is found by type, so `heavy` names nothing in
    // `First` that breaks; it still waits for `colorWeight` once it does.
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(failed_instance_body)
        .unwrap()
        .join()
        .unwrap();
}

fn failed_instance_body() {
    let first = |body: &str| {
        format!(
            "namespace First\n\ntype Color =\n  | Red\n  | Green\n\ninterface Weight (a: Type) = {{ weight: a → Nat }}\n\ninstance colorWeight: Weight Color := {body}\n"
        )
    };
    let good = first("{ weight = (c: Color) => 1 }");
    let broken = first("True");
    let second = "namespace Second\nimport First (Color, Weight)\n\ndef heavy (c: Color): Nat := Weight.weight c\n";
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            [("src/First.sw", good.as_str()), ("src/Second.sw", second)]
                .iter()
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let uri = |name: &str| format!("file:///memory/proj/src/{name}.sw");
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri("Second"), "languageId": "stitchwort", "version": 1, "text": second,
        }}}),
    ] {
        server.receive(&message.to_string());
    }
    let settle = |server: &mut Inline| {
        let mut sent = Vec::new();
        loop {
            let (out, more) = server.tick();
            sent.extend(
                out.iter()
                    .map(|m| serde_json::from_str::<Value>(m).unwrap()),
            );
            if !more {
                return sent;
            }
        }
    };
    let codes = |sent: &[Value], name: &str| -> Option<Vec<String>> {
        (sent.iter())
            .rfind(|m| {
                m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri(name)
            })
            .map(|m| {
                (m["params"]["diagnostics"].as_array().unwrap().iter())
                    .map(|d| d["code"].as_str().unwrap().to_string())
                    .collect()
            })
    };
    let change = |server: &mut Inline, version: u32, text: &str| {
        server.receive(
            &json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri("First"), "version": version},
                "contentChanges": [{"text": text}],
            }})
            .to_string(),
        );
    };
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "Second"), Some(vec![]));
    change(&mut server, 2, &broken);
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "First"), Some(vec!["E-TYPE-MISMATCH".into()]));
    assert_eq!(codes(&sent, "Second"), Some(vec!["E-USES-FAILED".into()]));
    change(&mut server, 3, &good);
    let sent = settle(&mut server);
    assert_eq!(codes(&sent, "First"), Some(vec![]));
    assert_eq!(codes(&sent, "Second"), Some(vec![]));
}

#[test]
fn a_closed_file_changed_on_disk_is_reloaded_when_the_client_reports_it() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(watched_body)
        .unwrap()
        .join()
        .unwrap();
}

/// SW-1980: the extension watches `**/*.sw`, so a file that is not open
/// (after a branch switch or `fmt`) is reported as changed, and what imports
/// it is checked against the new text.
fn watched_body() {
    let project = |first: &str| MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            [
                ("src/First.sw".to_string(), first.to_string()),
                (
                    "src/Second.sw".to_string(),
                    "namespace Second\nimport First (one)\n\ndef two: Nat := one\n".to_string(),
                ),
            ]
            .into(),
        ),
    };
    let memory = common::cached_memory(STACK);
    memory.add(project("namespace First\n\ndef one: Nat := 1\n"));
    let mut server = Inline::new(Options::new(STACK), memory.clone()).unwrap();
    let uri = |name: &str| format!("file:///memory/proj/src/{name}.sw");
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri("Second"), "languageId": "stitchwort", "version": 1,
            "text": "namespace Second\nimport First (one)\n\ndef two: Nat := one\n",
        }}}),
    ] {
        server.receive(&message.to_string());
    }
    // The count of the last diagnostics published for Second, once quiet.
    let settle = |server: &mut Inline| {
        let mut last = None;
        loop {
            let (out, more) = server.tick();
            for m in out {
                let m: Value = serde_json::from_str(&m).unwrap();
                if m["method"] == "textDocument/publishDiagnostics"
                    && m["params"]["uri"] == uri("Second")
                {
                    last = Some(m["params"]["diagnostics"].as_array().unwrap().len());
                }
            }
            if !more {
                return last;
            }
        }
    };
    assert_eq!(settle(&mut server), Some(0));
    // First changes on disk, closed, so that `one` is a Text.
    memory.add(project("namespace First\n\ndef one: Text := \"a\"\n"));
    server.receive(
        &json!({"jsonrpc": "2.0", "method": "workspace/didChangeWatchedFiles", "params": {
            "changes": [{"uri": uri("First"), "type": 2}],
        }})
        .to_string(),
    );
    assert_eq!(settle(&mut server), Some(1));
}

/// A playground server over `files`, replaying the library from `bundle`
/// (no cache folder), with `B` open, that has run until it has nothing left
/// to check.
struct Playground {
    server: Inline,
    published: std::collections::BTreeMap<String, Value>,
}

impl Playground {
    fn open(
        files: &[(&str, &str)],
        bundle: &[u8],
        log: Option<stitchwort_driver::check_cache::StoreLog>,
    ) -> Playground {
        Self::open_with(files, bundle, log, |_| {})
    }

    fn open_with(
        files: &[(&str, &str)],
        bundle: &[u8],
        log: Option<stitchwort_driver::check_cache::StoreLog>,
        configure: impl FnOnce(&mut Options),
    ) -> Playground {
        let memory = Arc::new(stitchwort_lsp::Memory::default());
        memory.add(MemoryProject {
            root: "/memory/proj".into(),
            sources: vec!["src".into()],
            files: Arc::new(
                (files.iter())
                    .map(|(p, t)| (p.to_string(), t.to_string()))
                    .collect(),
            ),
        });
        let mut options = Options::new(STACK);
        options.namespace_log = log;
        let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(bundle).unwrap();
        options.library.set(Arc::new(bundle)).ok().unwrap();
        configure(&mut options);
        let mut p = Playground {
            server: Inline::new(options, memory).unwrap(),
            published: Default::default(),
        };
        p.send(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}));
        p.send(json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}));
        p.send(
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": "file:///memory/proj/src/B.sw", "languageId": "stitchwort", "version": 1,
                "text": files.iter().find(|(p, _)| *p == "src/B.sw").unwrap().1,
            }}}),
        );
        p.settle();
        p
    }

    fn send(&mut self, message: Value) {
        let out = self.server.receive(&message.to_string());
        self.record(out);
    }

    fn record(&mut self, out: Vec<String>) {
        for m in out {
            let m: Value = serde_json::from_str(&m).unwrap();
            if m["method"] == "textDocument/publishDiagnostics" {
                let uri = m["params"]["uri"].as_str().unwrap().to_string();
                self.published
                    .insert(uri, m["params"]["diagnostics"].clone());
            }
        }
    }

    fn settle(&mut self) {
        loop {
            let (out, more) = self.server.tick();
            self.record(out);
            if !more {
                break;
            }
        }
    }

    fn edit_b(&mut self, version: i32, text: &str) {
        self.send(
            json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": "file:///memory/proj/src/B.sw", "version": version},
                "contentChanges": [{"text": text}],
            }}),
        );
        self.settle();
    }

    /// What hovering over the theorem or definition `name` where `B`, whose
    /// text is `text`, declares it shows.
    fn hover_b(&mut self, text: &str, name: &str) -> Value {
        let declared = format!("theorem {name} ");
        let line = (text.lines().position(|l| l.starts_with(&declared))).unwrap();
        let mut out = self.server.receive(
            &json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {
                "textDocument": {"uri": "file:///memory/proj/src/B.sw"},
                "position": {"line": line, "character": "theorem ".len()},
            }})
            .to_string(),
        );
        loop {
            let (more_out, more) = self.server.tick();
            out.extend(more_out);
            if !more {
                break;
            }
        }
        let answer = (out.iter())
            .map(|m| serde_json::from_str::<Value>(m).unwrap())
            .find(|m| m["id"] == 2)
            .map(|m| m["result"].clone());
        self.record(out);
        answer.expect("the hover is answered")
    }

    /// The codes last published for the file `name`, the lints' left out.
    fn errors(&self, name: &str) -> Vec<&str> {
        (self.published[&format!("file:///memory/proj/src/{name}.sw")].as_array())
            .unwrap()
            .iter()
            .map(|d| d["code"].as_str().unwrap())
            .filter(|code| code.starts_with("E-"))
            .collect()
    }
}

/// The playground's project namespaces are cached in memory: an edit
/// re-elaborates the namespace and the ones that use it, and the rest stays
/// checked under them, not even replayed (SW-1382), and what it publishes
/// is what a server with no cache publishes.
#[test]
fn a_playground_project_replays_the_namespaces_an_edit_does_not_touch() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(replay_body)
        .unwrap()
        .join()
        .unwrap();
}

fn replay_body() {
    use stitchwort_driver::check_cache::StoreEvent::{Found, Missing, Wrote};
    let b_text = "namespace B\nimport A (a)\n\ndef b: Nat := a + 1\n";
    let files = [
        ("src/A.sw", "namespace A\n\ndef a: Nat := 1\n"),
        ("src/B.sw", b_text),
        ("src/C.sw", "namespace C\n\ndef c: Nat := 3\n"),
        (
            "src/D.sw",
            "namespace D\nimport B (b)\n\ndef d: Nat := b + 1\n",
        ),
    ];
    let bundle = common::cached_bundle(&Options::new(STACK), STACK);
    let log: stitchwort_driver::check_cache::StoreLog = Default::default();
    let mut p = Playground::open(&files, &bundle, Some(log.clone()));
    // The first check had nothing to replay and wrote every namespace.
    let first = std::mem::take(&mut *log.lock().unwrap());
    for name in ["A", "B", "C", "D"] {
        let unit = |e| {
            first
                .iter()
                .any(|(u, ev)| u.starts_with(&format!("ns.{name}+")) && *ev == e)
        };
        assert!(unit(Missing) && unit(Wrote), "{name}: {first:?}");
    }

    // An edit to B that keeps its type: B is elaborated, D (which uses it)
    // has another key, since the key covers its dependencies, and is
    // elaborated, and C, which went under them, isn't touched.
    p.edit_b(2, "namespace B\nimport A (a)\n\ndef b: Nat := a + 2\n");
    let second = std::mem::take(&mut *log.lock().unwrap());
    let events = |name: &str| -> Vec<_> {
        (second.iter())
            .filter(|(u, _)| u.starts_with(&format!("ns.{name}+")))
            .map(|(_, e)| *e)
            .collect()
    };
    assert_eq!(events("B"), [Missing, Wrote], "{second:?}");
    assert_eq!(events("D"), [Missing, Wrote], "{second:?}");
    assert_eq!(events("C"), [], "{second:?}");
    assert!(!events("A").contains(&Wrote), "{second:?}");

    // An edit that changes what D sees: D's error is published, not a
    // replay of its old entry, and everything equals a server with no
    // entries of its own.
    let changed = "namespace B\nimport A (a)\n\ndef b: Text := \"x\"\n";
    p.edit_b(3, changed);
    let mut fresh_files = files;
    fresh_files[1].1 = changed;
    let fresh = Playground::open(&fresh_files, &bundle, None);
    let d = "file:///memory/proj/src/D.sw";
    assert!(
        p.published[d].as_array().is_some_and(|ds| !ds.is_empty()),
        "{:?}",
        p.published
    );
    assert_eq!(p.published, fresh.published);

    // Undoing the error edit finds the entries of the text before it, and
    // nothing is elaborated.
    log.lock().unwrap().clear();
    p.edit_b(4, "namespace B\nimport A (a)\n\ndef b: Nat := a + 2\n");
    let third = std::mem::take(&mut *log.lock().unwrap());
    assert!(!third.iter().any(|(_, e)| *e == Wrote), "{third:?}");
    assert!(
        third
            .iter()
            .any(|(u, e)| u.starts_with("ns.D+") && *e == Found)
    );
}

/// SW-8756: a proof may check only against its theorem's statement read again
/// with its rows known, and what uses the theorem has it at that statement.
/// Edits that begin to need that reading, and stop needing it, publish what a
/// server that opens the same text publishes, for the theorem and for its
/// user, and the theorem hovers alike.
#[test]
fn an_edit_that_has_a_statement_read_again_publishes_what_a_fresh_server_does() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(read_again_body)
        .unwrap()
        .join()
        .unwrap();
}

fn read_again_body() {
    const A: &str = "namespace A
import Std (Clock, Effect, Fail, Nat, State, Throw)

type Item (e: Effect.Effects) = { run: () → {Throw Nat, Fail | e} Nat }

def item (run: () → {Throw Nat, Fail | e} Nat): Item e := { run }

type Handles (e: Effect.Effects) (item: Item e) (holds: (() → {Throw Nat, Fail | e} Nat) → Prop): Prop =
  | Given (answers: holds (() => item.run ()))

theorem handles ∀ [e: Effect.Effects] [run: () → {Throw Nat, Fail | e} Nat]
    [holds: (() → {Throw Nat, Fail | e} Nat) → Prop] (answers: holds (() => run ())):
    Handles e (item run) holds :=
  Handles.Given answers

theorem law ∀ (item: Item e) (holds: (() → {Throw Nat, Fail | e} Nat) → Prop)
    (each: Handles e item holds):
    holds (() => item.run ()) :=
  match each with | Handles.Given answers => answers

def count (n: Nat): {Throw Nat, Fail, Clock, State Nat} Nat := match n with
  | 0 => State.get ()
  | Succ n => count n + 1

type Kept (prog: () → {Throw Nat, Fail, State Nat} Nat): Prop = | Is
";
    const COUNTED: &str = "Kept (() => Clock.fixed now (() => count n))";
    const RUN: &str = "Kept (() => Clock.fixed now (() => (item (() => count n)).run ()))";
    const BY_LAW: &str = "law (item (() => count n)) \
        (answer => Kept (() => Clock.fixed now (() => answer ()))) (handles its)";
    let b = |premise: &str, goal: &str, proof: &str| {
        format!(
            "namespace B
import Std (Clock, Instant, Nat)
import A (Kept, count, handles, item, law)

theorem stated ∀ (now: Instant) (n: Nat)
    (its: {premise}):
    {goal} :=
  {proof}
"
        )
    };
    let d = format!(
        "namespace D
import Std (Clock, Instant, Nat)
import A (Kept, count, item)
import B (stated)

theorem used ∀ (now: Instant) (n: Nat)
    (its: {COUNTED}):
    {RUN} :=
  stated now n its
"
    );
    let read_again = b(COUNTED, RUN, BY_LAW);
    // The premise in the goal's own words: the statement as first read will do,
    // and `D` can't give the theorem what it asks for any more.
    let as_first_read = b(RUN, RUN, "its");
    // Of the same statement, about another count: wrong however it is read.
    let wrong = b(COUNTED, RUN, &BY_LAW.replace("count n", "count (n + 1)"));

    let bundle = common::cached_bundle(&Options::new(STACK), STACK);
    let open = |b: &str| {
        let files = [("src/A.sw", A), ("src/B.sw", b), ("src/D.sw", d.as_str())];
        Playground::open(&files, &bundle, None)
    };
    let mut p = open(&read_again);
    // The codes for `B` and for `D`, after each edit.
    let steps: [(&str, &[&str], &[&str]); 3] = [
        (&as_first_read, &[], &["E-TYPE-MISMATCH"]),
        // `D` is checked with the statement of the theorem that failed.
        (&wrong, &["E-TYPE-MISMATCH"], &[]),
        (&read_again, &[], &[]),
    ];
    assert_eq!((p.errors("B"), p.errors("D")), (vec![], vec![]));
    let hover = p.hover_b(&read_again, "stated");
    assert!(hover.to_string().contains("stated"), "{hover}");
    for (version, (text, in_b, in_d)) in (2..).zip(steps) {
        p.edit_b(version, text);
        let mut fresh = open(text);
        assert_eq!(p.published, fresh.published, "after edit {version}");
        assert_eq!(p.errors("B"), in_b, "after edit {version}");
        assert_eq!(p.errors("D"), in_d, "after edit {version}");
        let shown = p.hover_b(text, "stated");
        assert_eq!(shown, fresh.hover_b(text, "stated"), "after edit {version}");
        // Both readings of one text print alike.
        assert_eq!(shown == hover, text != as_first_read, "{shown}");
    }
}

/// SW-3072: reloading a project (the page closing and opening it again) keeps
/// its in-memory check cache: the second load finds every namespace the first
/// check wrote, elaborates nothing, and publishes what a fresh server does.
#[test]
fn a_reloaded_playground_project_finds_its_namespaces_in_the_store() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(reload_body)
        .unwrap()
        .join()
        .unwrap();
}

fn reload_body() {
    use stitchwort_driver::check_cache::StoreEvent::{Found, Missing, Wrote};
    let files = [
        ("src/A.sw", "namespace A\n\ndef a: Nat := 1\n"),
        (
            "src/B.sw",
            "namespace B\nimport A (a)\n\ndef b: Nat := a + 1\n",
        ),
        ("src/C.sw", "namespace C\n\ndef c: Nat := 3\n"),
        (
            "src/D.sw",
            "namespace D\nimport B (b)\n\ndef d: Nat := b + 1\n",
        ),
    ];
    let bundle = common::cached_bundle(&Options::new(STACK), STACK);
    let log: stitchwort_driver::check_cache::StoreLog = Default::default();
    let mut p = Playground::open(&files, &bundle, Some(log.clone()));
    let first = std::mem::take(&mut *log.lock().unwrap());
    for name in ["A", "B", "C", "D"] {
        assert!(
            first
                .iter()
                .any(|(u, e)| u.starts_with(&format!("ns.{name}+")) && *e == Wrote),
            "{name}: {first:?}"
        );
    }

    // The page closes the project and opens it again: the project is loaded
    // again and checks every namespace, all of which are in the store.
    p.server
        .forget_project(std::path::Path::new("/memory/proj"));
    p.edit_b(2, files[1].1);
    let second = std::mem::take(&mut *log.lock().unwrap());
    for name in ["A", "B", "C", "D"] {
        let events: Vec<_> = (second.iter())
            .filter(|(u, _)| u.starts_with(&format!("ns.{name}+")))
            .map(|(_, e)| *e)
            .collect();
        assert!(!events.is_empty(), "{name}: {second:?}");
        assert!(events.iter().all(|e| *e == Found), "{name}: {second:?}");
    }
    assert!(
        !second.iter().any(|(_, e)| *e == Missing || *e == Wrote),
        "{second:?}"
    );

    // What the reload publishes is a fresh server's.
    let fresh = Playground::open(&files, &bundle, None);
    assert_eq!(p.published, fresh.published);
}

/// SW-4871: the entries a playground server's sink collects are restored into
/// a new server's project cache, so its first check replays every namespace
/// instead of elaborating it, and publishes what the first server did.
#[test]
fn a_new_playground_server_replays_the_entries_the_old_one_collected() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(restored_body)
        .unwrap()
        .join()
        .unwrap();
}

fn restored_body() {
    use stitchwort_driver::check_cache::StoreEvent::{Found, Missing, Wrote};

    let files = [
        ("src/A.sw", "namespace A\n\ndef a: Nat := 1\n"),
        (
            "src/B.sw",
            "namespace B\nimport A (a)\n\ndef b: Nat := a + 1\n",
        ),
        ("src/C.sw", "namespace C\n\ndef c: Nat := 3\n"),
        (
            "src/D.sw",
            "namespace D\nimport B (b)\n\ndef d: Nat := b + 1\n",
        ),
    ];
    let bundle = common::cached_bundle(&Options::new(STACK), STACK);
    let collected: CollectedEntries = Arc::default();
    let log: stitchwort_driver::check_cache::StoreLog = Default::default();
    let first = Playground::open_with(&files, &bundle, Some(log.clone()), |options| {
        let collected = collected.clone();
        options.entry_sink = Some(stitchwort_driver::check_cache::EntrySink(Arc::new(
            move |root: &str, unit: &str, key: &[u8; 32], entry: &[u8]| {
                collected.lock().unwrap().push((
                    root.to_string(),
                    unit.to_string(),
                    *key,
                    entry.to_vec(),
                ));
            },
        )));
    });
    let first_log = std::mem::take(&mut *log.lock().unwrap());
    for name in ["A", "B", "C", "D"] {
        assert!(
            first_log
                .iter()
                .any(|(u, e)| u.starts_with(&format!("ns.{name}+")) && *e == Wrote),
            "{name}: {first_log:?}"
        );
    }
    let collected = collected.lock().unwrap().clone();
    assert_eq!(collected.len(), 4, "{collected:?}");

    // A new server is given the entries by the host, as its page would.
    let mut restored = stitchwort_lsp::RestoredEntries::default();
    for (root, unit, key, entry) in &collected {
        restored
            .entry(std::path::PathBuf::from(root))
            .or_default()
            .push((unit.clone(), *key, entry.clone()));
    }
    let log: stitchwort_driver::check_cache::StoreLog = Default::default();
    let second = Playground::open_with(&files, &bundle, Some(log.clone()), |options| {
        *options.restored.lock().unwrap() = restored;
    });
    let second_log = std::mem::take(&mut *log.lock().unwrap());
    for name in ["A", "B", "C", "D"] {
        let events: Vec<_> = (second_log.iter())
            .filter(|(u, _)| u.starts_with(&format!("ns.{name}+")))
            .map(|(_, e)| *e)
            .collect();
        assert!(!events.is_empty(), "{name}: {second_log:?}");
        assert!(events.iter().all(|e| *e == Found), "{name}: {second_log:?}");
    }
    assert!(
        !second_log.iter().any(|(_, e)| *e == Missing || *e == Wrote),
        "a restored entry was elaborated again: {second_log:?}"
    );
    assert_eq!(second.published, first.published);
}

/// The library files a namespace's check loads are listed by a session
/// that replays the entries a playground server wrote (the playground's
/// build lists each AoC day's this way), and are the files a session that
/// checks the namespaces itself loads.
#[test]
fn a_projects_library_files_are_listed_by_replaying_a_servers_entries() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(library_files_body)
        .unwrap()
        .join()
        .unwrap();
}

fn library_files_body() {
    let files = [
        (
            "src/A.sw",
            "namespace A\nimport Std (List)\n\ndef a: List Nat := List.filterMap [1] Some\n",
        ),
        (
            "src/B.sw",
            "namespace B\nimport A (a)\n\ndef b: List Nat := a\n",
        ),
        ("src/C.sw", "namespace C\n\ndef c: Nat := 3\n"),
    ];
    let bundle = common::cached_bundle(&Options::new(STACK), STACK);
    let collected: CollectedEntries = Arc::default();
    let server = Playground::open_with(&files, &bundle, None, |options| {
        let collected = collected.clone();
        options.entry_sink = Some(stitchwort_driver::check_cache::EntrySink(Arc::new(
            move |_: &str, unit: &str, key: &[u8; 32], entry: &[u8]| {
                let entry = (String::new(), unit.to_string(), *key, entry.to_vec());
                collected.lock().unwrap().push(entry);
            },
        )));
    });
    drop(server);
    let entries: Vec<(String, [u8; 32], Vec<u8>)> = (collected.lock().unwrap().iter())
        .map(|(_, unit, key, entry)| (unit.clone(), *key, entry.clone()))
        .collect();
    assert_eq!(entries.len(), 3, "an entry for each namespace");

    let memory = stitchwort_lsp::Memory::default();
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let options = Options::new(STACK);
    let bundle = stitchwort_driver::check_cache::LibraryBundle::decode(&bundle).unwrap();
    let count = bundle.len();
    options.library.set(Arc::new(bundle)).ok().unwrap();
    let list = |entries: &[(String, [u8; 32], Vec<u8>)]| {
        let root = std::path::Path::new("/memory/proj");
        let targets = vec!["B".to_string()];
        stitchwort_lsp::project_library_files(&options, &memory, root, targets, entries)
            .unwrap_or_else(|ds| panic!("{:?}", ds.first().map(|d| &d.message)))
    };

    // B and the A it uses, from the server's entries; C isn't asked for.
    let (replayed, stats) = list(&entries);
    assert_eq!((stats.namespace_hits, stats.namespace_misses), (2, 0));
    assert_eq!((stats.hits, stats.misses), (replayed.len(), 0));
    assert!(
        replayed.iter().any(|f| f.starts_with("List/")) && replayed.len() < count,
        "{replayed:?}"
    );
    // Checked instead, the same files load.
    let (checked, stats) = list(&[]);
    assert_eq!((stats.namespace_hits, stats.namespace_misses), (0, 2));
    assert_eq!(checked, replayed);
}

/// Types `keys` edits into `src/First.sw` of a project of six namespaces,
/// each key's check done before the next is sent, as a page's worker does
/// between keys; then lets the rest of the project settle. The number of
/// namespaces checked during the typing, how many files' syntax the project
/// analysis read during it, and the diagnostics last published for each
/// file.
fn type_into_project(
    sweep_quiet: std::time::Duration,
    keys: usize,
) -> (usize, usize, std::collections::BTreeMap<String, Value>) {
    let mut files: Vec<(String, String)> = vec![(
        "src/First.sw".into(),
        "namespace First\n\ndef one: Nat := 1\n".into(),
    )];
    for i in 1..=5 {
        let body = if i == 3 { "\"oops\"" } else { "2" };
        // Each uses First, so the sweep after an edit of First is what
        // uses it: what an edit can't affect stays checked under it.
        files.push((
            format!("src/Other{i}.sw"),
            format!(
                "namespace Other{i}\n\nimport First (one)\n\ndef value: Nat := {body}\n\ndef more: Nat := one\n"
            ),
        ));
    }
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(files.iter().cloned().collect()),
    });
    let options = Options::new(STACK);
    let checks = options.checks.clone();
    let mut server = Inline::new(options, memory).unwrap();
    let mut last = std::collections::BTreeMap::new();
    let mut take = |out: Vec<String>| {
        for m in out {
            let m: Value = serde_json::from_str(&m).unwrap();
            if m["method"] == "textDocument/publishDiagnostics" {
                last.insert(
                    m["params"]["uri"].as_str().unwrap().to_string(),
                    m["params"]["diagnostics"].clone(),
                );
            }
        }
    };
    let send = |server: &mut Inline, message: Value| {
        let out = server.receive(&message.to_string());
        out.iter()
            .for_each(|m| drop(serde_json::from_str::<Value>(m).unwrap()));
    };
    // As a client sets it, for the checker to be told of (SW-5457).
    let quiet = sweep_quiet.as_millis() as u64;
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "capabilities": {}, "initializationOptions": {"sweepQuietMs": quiet},
        }}),
    );
    send(
        &mut server,
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    );
    let uri = "file:///memory/proj/src/First.sw";
    let message = |version: usize| {
        let text = format!("{}\n-- {version}\n", files[0].1);
        if version == 1 {
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": uri, "languageId": "stitchwort", "version": 1, "text": text,
            }}})
        } else {
            json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": text}],
            }})
        }
    };
    // The first check, to the end.
    send(&mut server, message(1));
    loop {
        let (out, more) = server.tick();
        take(out);
        if !more {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    let before = checks.load(std::sync::atomic::Ordering::SeqCst);
    let sketched = stitchwort_driver::project::sketches_made();
    for version in 2..2 + keys {
        send(&mut server, message(version));
        // Ticks until the edit is answered, and the sweep, if it isn't
        // held back, has run to its end; a held-back one is left waiting.
        while let (out, true) = server.tick() {
            take(out);
            if server.wait().is_some() {
                break;
            }
        }
    }
    let typing = checks.load(std::sync::atomic::Ordering::SeqCst) - before;
    let sketched = stitchwort_driver::project::sketches_made() - sketched;
    loop {
        let (out, more) = server.tick();
        take(out);
        if !more {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    (typing, sketched, last)
}

/// SW-4975: a key reads the syntax of the file it changed and no other:
/// the project's analysis keeps what it read of the rest.
#[test]
fn a_key_reads_only_the_changed_file_for_the_project_analysis() {
    let keys = 4;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let (_, sketched, answers) =
                type_into_project(std::time::Duration::from_millis(150), keys);
            assert_eq!(sketched, keys, "{sketched} sketches for {keys} keys");
            let other = "file:///memory/proj/src/Other3.sw";
            assert_eq!(answers[other].as_array().unwrap().len(), 1);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_burst_of_edits_checks_fewer_namespaces_than_edits_would_sweep() {
    // The edit's own namespace is checked per key; the other five, which
    // use it, only when typing has paused.
    let keys = 6;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let (eager, _, eager_answers) = type_into_project(std::time::Duration::ZERO, keys);
            let (held, _, held_answers) =
                type_into_project(std::time::Duration::from_millis(150), keys);
            assert!(
                eager > keys * 2,
                "without a pause, every key sweeps: {eager}"
            );
            assert!(held <= keys, "{held} checks for {keys} keys");
            assert_eq!(held_answers, eager_answers);
            let other = "file:///memory/proj/src/Other3.sw";
            assert_eq!(held_answers[other].as_array().unwrap().len(), 1);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn an_open_scope_server_checks_the_open_files_and_what_they_use_until_asked_for_the_rest() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(open_scope_body)
        .unwrap()
        .join()
        .unwrap();
}

/// SW-5433: with `openScope`, a project's other files are checked only
/// when opened or when the client sends `stitchwort/checkProject`.
fn open_scope_body() {
    let files = [
        ("src/First.sw", "namespace First\n\ndef one: Nat := 1\n"),
        (
            "src/Second.sw",
            "namespace Second\nimport First (one)\n\ndef two: Nat := one + one\n",
        ),
        (
            "src/Other1.sw",
            "namespace Other1\n\ndef value: Nat := \"oops\"\n",
        ),
        (
            "src/Other2.sw",
            "namespace Other2\n\ndef value: Nat := \"oops\"\n",
        ),
    ];
    let memory = common::cached_memory(STACK);
    memory.add(MemoryProject {
        root: "/memory/proj".into(),
        sources: vec!["src".into()],
        files: Arc::new(
            (files.iter())
                .map(|(p, t)| (p.to_string(), t.to_string()))
                .collect(),
        ),
    });
    let mut server = Inline::new(Options::new(STACK), memory).unwrap();
    let uri = |name: &str| format!("file:///memory/proj/src/{name}.sw");
    let settle = |server: &mut Inline| {
        let mut published = std::collections::BTreeMap::new();
        loop {
            let (out, more) = server.tick();
            for m in out {
                let m: Value = serde_json::from_str(&m).unwrap();
                if m["method"] == "textDocument/publishDiagnostics" {
                    published.insert(
                        m["params"]["uri"].as_str().unwrap().to_string(),
                        m["params"]["diagnostics"].as_array().unwrap().len(),
                    );
                }
            }
            if !more {
                return published;
            }
        }
    };
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "capabilities": {}, "initializationOptions": {"openScope": true},
        }}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri("Second"), "languageId": "stitchwort", "version": 1, "text": files[1].1,
        }}}),
    ] {
        server.receive(&message.to_string());
    }
    let published = settle(&mut server);
    assert_eq!(published.get(&uri("Second")), Some(&0), "{published:?}");
    assert!(
        !published.contains_key(&uri("Other1")) && !published.contains_key(&uri("Other2")),
        "files nobody opened are not checked: {published:?}"
    );
    // Opening a file checks it.
    server.receive(
        &json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": uri("Other1"), "languageId": "stitchwort", "version": 1, "text": files[2].1,
        }}})
        .to_string(),
    );
    let published = settle(&mut server);
    assert!(published[&uri("Other1")] > 0, "{published:?}");
    assert!(!published.contains_key(&uri("Other2")), "{published:?}");
    // Asking for the whole project checks the rest.
    server.receive(
        &json!({"jsonrpc": "2.0", "method": "stitchwort/checkProject", "params": {}}).to_string(),
    );
    let published = settle(&mut server);
    assert!(published[&uri("Other2")] > 0, "{published:?}");
}

/// A project in memory whose configuration lists `sources`, with `First`
/// in folder `a` and `Second` (which imports it) in folder `b`.
fn two_folder_project(sources: &[&str]) -> MemoryProject {
    MemoryProject {
        root: "/memory/proj".into(),
        sources: sources.iter().map(|s| s.to_string()).collect(),
        files: Arc::new(
            [
                (
                    "a/First.sw".to_string(),
                    "namespace First\n\ndef one: Nat := 1\n".to_string(),
                ),
                (
                    "b/Second.sw".to_string(),
                    "namespace Second\nimport First (one)\n\ndef two: Nat := one\n".to_string(),
                ),
            ]
            .into(),
        ),
    }
}

/// A server over `two_folder_project(["a"])` that has `a/First.sw` open.
struct Reread {
    server: Inline,
    memory: Arc<stitchwort_lsp::Memory>,
    counts: std::collections::BTreeMap<String, usize>,
}

impl Reread {
    fn start() -> Reread {
        let memory = common::cached_memory(STACK);
        memory.add(two_folder_project(&["a"]));
        let server = Inline::new(Options::new(STACK), memory.clone()).unwrap();
        let mut r = Reread {
            server,
            memory,
            counts: Default::default(),
        };
        r.send(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}));
        r.send(json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}));
        r.open("a/First");
        r
    }

    fn uri(name: &str) -> String {
        format!("file:///memory/proj/{name}.sw")
    }

    fn send(&mut self, message: Value) {
        let out = self.server.receive(&message.to_string());
        self.record(out);
        self.settle();
    }

    fn record(&mut self, out: Vec<String>) {
        for m in out {
            let m: Value = serde_json::from_str(&m).unwrap();
            if m["method"] == "textDocument/publishDiagnostics" {
                let n = m["params"]["diagnostics"].as_array().unwrap().len();
                self.counts
                    .insert(m["params"]["uri"].as_str().unwrap().to_string(), n);
            }
        }
    }

    fn settle(&mut self) {
        loop {
            let (out, more) = self.server.tick();
            self.record(out);
            if !more {
                return;
            }
        }
    }

    fn open(&mut self, name: &str) {
        let path = format!("/memory/proj/{name}.sw");
        let text =
            stitchwort_lsp::Source::read(&*self.memory, std::path::Path::new(&path)).unwrap();
        self.send(
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
                "uri": Self::uri(name), "languageId": "stitchwort", "version": 1, "text": text,
            }}}),
        );
    }

    fn close(&mut self, name: &str) {
        self.send(
            json!({"jsonrpc": "2.0", "method": "textDocument/didClose", "params": {"textDocument": {
                "uri": Self::uri(name),
            }}}),
        );
    }

    /// The configuration now lists `sources`, and the client reports the change.
    fn configure(&mut self, sources: &[&str]) {
        self.memory.add(two_folder_project(sources));
        self.send(
            json!({"jsonrpc": "2.0", "method": "workspace/didChangeWatchedFiles", "params": {
                "changes": [{"uri": "file:///memory/proj/stitchwort.yaml", "type": 2}],
            }}),
        );
    }

    fn count(&self, name: &str) -> Option<usize> {
        self.counts.get(&Self::uri(name)).copied()
    }
}

#[test]
fn a_source_folder_added_to_the_configuration_joins_the_project_without_a_restart() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let mut r = Reread::start();
            r.configure(&["a", "b"]);
            r.open("b/Second");
            // `Second` sees `First` through the project: no import error.
            assert_eq!(r.count("b/Second"), Some(0));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn an_open_file_that_the_configuration_now_lists_moves_into_the_project() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let mut r = Reread::start();
            r.open("b/Second");
            // Not listed: checked on its own, where `First` is unknown.
            assert!(r.count("b/Second").unwrap() > 0);
            r.configure(&["a", "b"]);
            assert_eq!(r.count("b/Second"), Some(0));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn an_open_file_that_the_configuration_no_longer_lists_goes_on_its_own() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let mut r = Reread::start();
            r.configure(&["a", "b"]);
            r.open("b/Second");
            assert_eq!(r.count("b/Second"), Some(0));
            r.configure(&["a"]);
            assert!(r.count("b/Second").unwrap() > 0);
            assert_eq!(r.count("a/First"), Some(0));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_project_is_dropped_when_its_last_file_closes_and_the_last_one_is_kept() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let root = std::path::PathBuf::from("/memory/proj");
            let mut r = Reread::start();
            r.configure(&["a", "b"]);
            r.open("b/Second");
            assert_eq!(r.server.held_projects(), (vec![root.clone()], None));
            r.close("a/First");
            // `Second` still holds the project.
            assert_eq!(r.server.held_projects(), (vec![root.clone()], None));
            r.close("b/Second");
            assert_eq!(r.server.held_projects(), (vec![], Some(root.clone())));
            // Opening a file again takes the kept project back.
            r.open("a/First");
            assert_eq!(r.server.held_projects(), (vec![root.clone()], None));
            assert_eq!(r.count("a/First"), Some(0));
        })
        .unwrap()
        .join()
        .unwrap();
}
