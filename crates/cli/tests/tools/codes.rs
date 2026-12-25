//! The diagnostic codes (`stitchwort explain`, `docs/codes/`, SW-5442):
//!
//! - `docs/codes/codes.txt` lists every code the compiler can emit: each code
//!   written as a string literal in `crates/*/src` is in it, and each code in
//!   it is written there. The codes in `docs/core.md`'s table are in it.
//! - Every lint has a row in `docs/syntax.md`'s table and an entry, and
//!   every attribute has a row.
//! - Each entry `docs/codes/CODE.md` is for a listed code, starts
//!   `# CODE: Title`, and its examples are real: the ` ```sw broken ` block
//!   gives exactly that one code, and the ` ```sw fixed ` block checks
//!   clean. A lint's broken example checks clean and is run through `lint`,
//!   which must give exactly that one code.
//! - `explain CODE`, an unknown code and `explain --list --json`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn stitchwort(args: &[&str], cwd: &Path) -> (Option<i32>, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .env("STITCHWORT_JOBS", "2")
        .output()
        .expect("run stitchwort");
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// The codes in `docs/codes/codes.txt`.
fn registry() -> BTreeSet<String> {
    std::fs::read_to_string(root().join("docs/codes/codes.txt"))
        .expect("docs/codes/codes.txt")
        .lines()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty())
        .collect()
}

/// A code of the registry with no entry, for the tests of what an
/// unexplained code prints: the first, so that adding an entry moves the
/// test on to the next one. None once every code is explained.
fn unexplained() -> Option<String> {
    registry().into_iter().find(|code| {
        !root()
            .join("docs/codes")
            .join(format!("{code}.md"))
            .exists()
    })
}

/// The `E-`, `W-` and `L-` codes in `text` that are the whole of a
/// string literal.
fn quoted_codes(text: &str, out: &mut BTreeSet<String>) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while let Some(start) = text[i..].find("\"") {
        let from = i + start + 1;
        let Some(len) = text[from..].find('"') else {
            break;
        };
        let word = &text[from..from + len];
        let shaped = word.len() > 2
            && matches!(word.get(..2), Some("E-" | "W-" | "L-"))
            && word[2..]
                .chars()
                .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '-');
        if shaped {
            out.insert(word.to_string());
            i = from + len + 1;
        } else {
            // A quote that closes nothing we want may open the next literal.
            i = from;
        }
        if i >= bytes.len() {
            break;
        }
    }
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("a folder") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            rust_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// Code-shaped strings in the sources that are not diagnostics: the test
/// inputs of the renderer, and the prefix `E-IMPORT` that module.rs tests
/// import errors' codes for, and `E-TEST`, the made-up error of an elaborator
/// unit test of undone attempts (`undo.rs`), and `E-X` and `E-Y`, which stand
/// for any code in the comments of `scan_tests.rs`.
const NOT_CODES: [&str; 5] = ["W-X", "E-IMPORT", "E-TEST", "E-X", "E-Y"];

#[test]
fn every_code_is_listed() {
    let mut files = Vec::new();
    for krate in std::fs::read_dir(root().join("crates")).expect("crates") {
        let src = krate.expect("a crate").path().join("src");
        if src.is_dir() {
            rust_files(&src, &mut files);
        }
    }
    let mut emitted = BTreeSet::new();
    for file in files {
        quoted_codes(
            &std::fs::read_to_string(&file).expect("a source file"),
            &mut emitted,
        );
    }
    for fake in NOT_CODES {
        emitted.remove(fake);
    }
    let listed = registry();
    let missing: Vec<_> = emitted.difference(&listed).collect();
    assert!(
        missing.is_empty(),
        "codes in the source but not in docs/codes/codes.txt: {missing:?}"
    );
    let stale: Vec<_> = listed.difference(&emitted).collect();
    assert!(
        stale.is_empty(),
        "codes in docs/codes/codes.txt that no source writes: {stale:?}"
    );

    let core = std::fs::read_to_string(root().join("docs/core.md")).expect("docs/core.md");
    let table = core.split("## Error codes").nth(1).expect("the table");
    let mut documented = BTreeSet::new();
    for line in table.lines().take_while(|l| !l.starts_with("## ")) {
        if line.starts_with('|') {
            let mut ticked = BTreeSet::new();
            quoted_codes(&line.replace('`', "\""), &mut ticked);
            documented.extend(ticked);
        }
    }
    let unlisted: Vec<_> = documented.difference(&listed).collect();
    assert!(
        unlisted.is_empty(),
        "codes in docs/core.md's table but not in docs/codes/codes.txt: {unlisted:?}"
    );
}

/// The words in backticks in the first `cells` cells of each row of the
/// tables in the section `heading` of `docs/syntax.md`, each up to its first
/// space (`js.tag "KEY"` is `js.tag`).
fn syntax_rows(heading: &str, cells: usize) -> BTreeSet<Vec<String>> {
    let syntax = std::fs::read_to_string(root().join("docs/syntax.md")).expect("docs/syntax.md");
    let (_, section) = syntax
        .split_once(&format!("\n## {heading}\n"))
        .expect("the section");
    (section.lines())
        .take_while(|line| !line.starts_with("## "))
        .filter(|line| line.starts_with("| `"))
        .map(|line| {
            (line.split('|').skip(1).take(cells))
                .flat_map(|cell| cell.split('`').skip(1).step_by(2))
                .map(|word| word.split(' ').next().unwrap_or(word).to_string())
                .collect()
        })
        .collect()
}

/// The attributes there are, those the library declares included, as the
/// error about an unknown one lists them.
fn attributes() -> BTreeSet<String> {
    let (_, stdout, stderr) =
        stitchwort(&["check", "examples/reject/attribute-unknown.sw"], &root());
    let output = stdout + &stderr;
    let (_, list) = output
        .split_once("the attributes are ")
        .unwrap_or_else(|| panic!("no list of the attributes in:\n{output}"));
    let line = list.lines().next().expect("a line");
    (line.split('`').skip(1).step_by(2))
        .map(str::to_string)
        .collect()
}

#[test]
fn every_lint_and_attribute_is_documented() {
    let lints: BTreeSet<Vec<String>> = (stitchwort_elab::lint::LINTS.iter())
        .map(|lint| vec![lint.name.to_string(), lint.code.to_string()])
        .collect();
    let rows = syntax_rows("Lints", 2);
    let missing: Vec<_> = lints.difference(&rows).collect();
    let stale: Vec<_> = rows.difference(&lints).collect();
    assert!(
        missing.is_empty() && stale.is_empty(),
        "docs/syntax.md, the table of \"Lints\": no row for {missing:?}; rows of no lint: {stale:?}"
    );
    let unexplained: Vec<_> = (stitchwort_elab::lint::LINTS.iter())
        .map(|lint| format!("docs/codes/{}.md", lint.code))
        .filter(|page| !root().join(page).exists())
        .collect();
    assert!(
        unexplained.is_empty(),
        "lints with no entry: {unexplained:?}"
    );

    let rows: BTreeSet<String> = syntax_rows("Attributes", 1).into_iter().flatten().collect();
    let attributes = attributes();
    let missing: Vec<_> = attributes.difference(&rows).collect();
    let stale: Vec<_> = rows.difference(&attributes).collect();
    assert!(
        missing.is_empty() && stale.is_empty(),
        "docs/syntax.md, the table of \"Attributes\": no row for {missing:?}; rows of no \
         attribute: {stale:?}"
    );
}

/// The text of the fenced block opened by `fence` in `text`.
fn block(text: &str, fence: &str) -> Option<String> {
    let (_, rest) = text.split_once(&format!("```{fence}\n"))?;
    Some(
        rest.split_once("```")
            .expect("a closed block")
            .0
            .to_string(),
    )
}

/// The codes printed in a command's output.
fn codes_in(text: &str) -> BTreeSet<String> {
    let mut codes = BTreeSet::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix('[')
            && let Some((code, _)) = rest.split_once(']')
        {
            codes.insert(code.to_string());
        }
    }
    codes
}

/// The cache folder of the runs in `dir`: private to this test run and
/// empty at its start, so results never come from another run. The first
/// example loads the library; the rest read it from here.
fn cache_dir(dir: &Path) -> String {
    dir.join("cache").to_string_lossy().into_owned()
}

/// `check` of `source` as a file: whether it succeeded and the codes it
/// printed.
fn check(dir: &Path, name: &str, source: &str) -> (bool, BTreeSet<String>, String) {
    std::fs::write(dir.join(name), source).unwrap();
    let cache = cache_dir(dir);
    let (status, out, err) = stitchwort(
        &["check", "--cache-dir", &cache, "--color", "never", name],
        dir,
    );
    let text = format!("{out}{err}");
    (status == Some(0), codes_in(&text), text)
}

/// `lint` of `source` as a file: whether it succeeded and the codes it
/// printed. A lint at warning level fails the run, a hint doesn't, so the
/// status is not what the lints themselves say.
fn lint(dir: &Path, name: &str, source: &str) -> (bool, BTreeSet<String>, String) {
    std::fs::write(dir.join(name), source).unwrap();
    let cache = cache_dir(dir);
    let (status, out, err) = stitchwort(
        &["lint", "--cache-dir", &cache, "--color", "never", name],
        dir,
    );
    let text = format!("{out}{err}");
    (status == Some(0), codes_in(&text), text)
}

#[test]
fn entry_examples_check() {
    let listed = registry();
    let dir = std::env::temp_dir().join(format!("stitchwort-codes-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut entries = 0;
    let mut examples = 0;
    for file in std::fs::read_dir(root().join("docs/codes")).expect("docs/codes") {
        let path = file.expect("an entry").path();
        let Some(code) = path
            .file_name()
            .and_then(|n| n.to_str())
            .and_then(|n| n.strip_suffix(".md"))
            .filter(|c| c.contains('-'))
        else {
            continue;
        };
        entries += 1;
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(listed.contains(code), "{code}: not in docs/codes/codes.txt");
        assert!(
            text.starts_with(&format!("# {code}: ")),
            "{code}: the first line is `# {code}: Title`"
        );
        let (broken, fixed) = (block(&text, "sw broken"), block(&text, "sw fixed"));
        assert_eq!(
            broken.is_some(),
            fixed.is_some(),
            "{code}: an entry has both examples or neither"
        );
        let (Some(broken), Some(fixed)) = (broken, fixed) else {
            continue;
        };
        examples += 1;
        let wanted = BTreeSet::from([code.to_string()]);
        if code.starts_with("L-") {
            // A lint checks clean (`check` never fails on it, though it shows
            // the warnings), so the broken example is run through `lint`.
            let (ok, _, output) = check(&dir, "broken.sw", &broken);
            assert!(
                ok,
                "{code}: the broken example doesn't check clean:\n{output}"
            );
            let (_, codes, output) = lint(&dir, "broken.sw", &broken);
            assert!(
                codes == wanted,
                "{code}: lint of the broken example gives {codes:?}:\n{output}"
            );
            let (ok, codes, output) = check(&dir, "fixed.sw", &fixed);
            assert!(
                ok && codes.is_empty(),
                "{code}: the fixed example doesn't check clean:\n{output}"
            );
            let (_, codes, output) = lint(&dir, "fixed.sw", &fixed);
            assert!(
                !codes.contains(code),
                "{code}: lint of the fixed example still gives it:\n{output}"
            );
        } else {
            let (ok, codes, output) = check(&dir, "broken.sw", &broken);
            assert!(
                codes == wanted && ok == code.starts_with("W-"),
                "{code}: the broken example gives {codes:?}:\n{output}"
            );
            let (ok, codes, output) = check(&dir, "fixed.sw", &fixed);
            assert!(
                ok && codes.is_empty(),
                "{code}: the fixed example doesn't check clean:\n{output}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(entries > 0 && examples > 0);
}

#[test]
fn explain_prints_entry_and_unexplained() {
    let cwd = root();
    let (status, out, _) = stitchwort(&["explain", "e-type-mismatch"], &cwd);
    assert_eq!(status, Some(0));
    assert!(out.starts_with("# E-TYPE-MISMATCH: "), "{out}");
    assert!(out.contains("```sw broken"), "{out}");
    let unexplained = unexplained();
    match unexplained {
        Some(code) => {
            let (status, out, _) = stitchwort(&["explain", &code], &cwd);
            assert_eq!(status, Some(0));
            assert_eq!(out.trim(), format!("{code}: no explanation yet"));
        }
        None => {
            // Every code is explained, so there is nothing to print this for.
            let (status, out, _) = stitchwort(&["explain", "--list", "--json"], &cwd);
            assert_eq!(status, Some(0));
            let json: serde_json::Value = serde_json::from_str(&out).expect("JSON");
            let codes = json["codes"].as_array().expect("codes");
            assert!(codes.iter().all(|c| c["explained"] == true), "{out}");
        }
    }
}

#[test]
fn explain_unknown_code_exits_1_with_nearest() {
    let (status, out, err) = stitchwort(&["explain", "E-PARS"], &root());
    assert_eq!(status, Some(1));
    assert!(out.is_empty(), "{out}");
    assert!(err.contains("nearest codes: E-PARSE"), "{err}");
}

#[test]
fn explain_list_json() {
    let (status, out, _) = stitchwort(&["explain", "--list", "--json"], &root());
    assert_eq!(status, Some(0));
    let json: serde_json::Value = serde_json::from_str(&out).expect("JSON");
    assert_eq!(json["version"], 1);
    let codes = json["codes"].as_array().expect("codes");
    let find = |code: &str| codes.iter().find(|c| c["code"] == code).expect(code);
    assert_eq!(find("E-PARSE")["explained"], true);
    assert_eq!(find("E-PARSE")["title"], "Syntax error");
    let unexplained = unexplained();
    if let Some(code) = unexplained {
        assert_eq!(find(&code)["explained"], false);
        assert!(find(&code)["title"].is_null());
    }
    assert_eq!(codes.len(), registry().len());
}
