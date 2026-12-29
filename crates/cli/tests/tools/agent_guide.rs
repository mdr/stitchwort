//! The agent guide (`docs/agent-guide.md`, `stitchwort agent-guide`,
//! `stitchwort new --agent`; SW-5441):
//!
//! - every `stitchwort COMMAND` the guide names in backticks is a command
//!   the CLI has (`COMMAND --help` succeeds);
//! - each ` ```sw ` block of the guide checks, as a file of its own;
//! - `agent-guide` prints the guide, led by a line with the version;
//! - `new --agent` writes `AGENTS.md`, and the new project checks.

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::library::{FRESH, Fresh as _};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn guide() -> String {
    std::fs::read_to_string(root().join("docs/agent-guide.md")).expect("docs/agent-guide.md")
}

fn stitchwort(args: &[&str], cwd: &Path) -> (Option<i32>, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .env("STITCHWORT_JOBS", "2")
        .fresh_output();
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("stitchwort-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The words after `stitchwort ` inside backticks, up to the first thing
/// that isn't a command name: `stitchwort check --fix` gives `check`.
fn named_commands(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    for (i, _) in text.match_indices("`stitchwort ") {
        let rest = &text[i + "`stitchwort ".len()..];
        let word: String = rest
            .chars()
            .take_while(|c| c.is_ascii_lowercase() || *c == '-')
            .collect();
        if !word.is_empty() {
            found.push(word);
        }
    }
    found
}

#[test]
fn guide_commands_exist() {
    let text = guide();
    let mut commands = named_commands(&text);
    commands.sort();
    commands.dedup();
    assert!(
        commands.len() >= 12,
        "the guide names few commands: {commands:?}"
    );
    let dir = scratch("agent-guide-commands");
    for command in &commands {
        let (status, _, err) = stitchwort(&[command, "--help"], &dir);
        assert_eq!(
            status,
            Some(0),
            "the guide names `stitchwort {command}`, which the CLI doesn't have:\n{err}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn guide_examples_check() {
    let text = guide();
    let dir = scratch("agent-guide-examples");
    let mut count = 0;
    let mut rest = text.as_str();
    while let Some((_, after)) = rest.split_once("```sw\n") {
        let (block, tail) = after.split_once("```").expect("a closed block");
        rest = tail;
        count += 1;
        let name = format!("block{count}.sw");
        std::fs::write(dir.join(&name), block).unwrap();
        let (status, out, err) = stitchwort(&["check", FRESH, "--color", "never", &name], &dir);
        assert_eq!(
            status,
            Some(0),
            "block {count} doesn't check:\n{block}\n{out}{err}"
        );
    }
    assert!(count >= 2, "the guide has {count} sw blocks");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn agent_guide_prints_the_guide_under_the_version() {
    let dir = scratch("agent-guide-print");
    let (status, out, _) = stitchwort(&["agent-guide"], &dir);
    assert_eq!(status, Some(0));
    let first = out.lines().next().unwrap();
    assert!(
        first.contains(env!("CARGO_PKG_VERSION")),
        "first line `{first}` doesn't name the version"
    );
    assert!(out.ends_with(&guide()), "the guide follows the first line");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn new_agent_writes_agents_md() {
    let dir = scratch("agent-guide-new");
    let (status, out, err) = stitchwort(&["new", "--agent", "my-shop"], &dir);
    assert_eq!(status, Some(0), "{out}{err}");
    let agents = std::fs::read_to_string(dir.join("my-shop/AGENTS.md")).expect("AGENTS.md");
    assert!(agents.contains("stitchwort agent-guide"));
    assert!(
        agents.lines().count() < 30,
        "AGENTS.md is a pointer, not the guide"
    );
    let project = dir.join("my-shop");
    let (status, out, err) = stitchwort(&["check", FRESH, "--color", "never"], &project);
    assert_eq!(
        status,
        Some(0),
        "the new project doesn't check:\n{out}{err}"
    );
    let (status, out, err) = stitchwort(&["test", FRESH, "MyShop"], &project);
    assert_eq!(status, Some(0), "its test fails:\n{out}{err}");
    // `List` is the library's, so no program can have it (SW-8786).
    let (status, _, _) = stitchwort(&["new", "list"], &dir);
    assert_eq!(status, Some(0));
    let (status, out, err) = stitchwort(&["check", FRESH, "--color", "never"], &dir.join("list"));
    assert_eq!(status, Some(0), "`list` doesn't check:\n{out}{err}");
    // Without --agent there is no AGENTS.md, and a non-empty folder is refused.
    let (status, _, _) = stitchwort(&["new", "plain"], &dir);
    assert_eq!(status, Some(0));
    assert!(!dir.join("plain/AGENTS.md").exists());
    let (status, _, _) = stitchwort(&["new", "plain"], &dir);
    assert_eq!(status, Some(2));
    let _ = std::fs::remove_dir_all(&dir);
}
