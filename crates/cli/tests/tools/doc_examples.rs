//! The examples in the standard library's doc comments compile, and their
//! tests pass (SW-7704; `docs/syntax.md`, "Examples in the library's docs").
//!
//! - A **code block** in a `--|` comment is a fenced block (between two
//!   lines of three backquotes), or a run of lines indented two spaces or more past the
//!   doc's text that follows a blank doc line.
//! - A block is **checked** when its first line, after any `import`s,
//!   starts a declaration (`def`, `type`, `test`, `theorem`, …) and it has
//!   no `…`. Any other block is a sketch (an expression showing the shape
//!   of a call, or code with something left out) and is not read.
//! - The checked blocks of one library file make one module, in order, as a
//!   program would write them: with their own `import`s, and a later block
//!   may use an earlier one's names. One `stitchwort test` over a project of
//!   those modules checks them and runs their tests.
//!
//! Each module has its library file's path and its lines at the same line
//! numbers, so a message points at the doc comment's own line.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use stitchwort_cli::doc_examples::{Block, blocks, module, namespace_of, write_module};

fn library() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std")
}

/// The `.sw` files under `dir`, sorted.
fn sw_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("a folder")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            sw_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "sw") {
            out.push(path);
        }
    }
}

/// A doc comment with every kind of block: which are found, and which of
/// those are checked.
#[test]
fn doc_comment_blocks_are_found_and_sorted_into_checked_and_sketches() {
    let source = "\
--| Says hello.
--|
--|   def greeting: Text := \"hello\"
--|
--|   test \"it greets\" := greeting == \"hello\"
--|
--| - a list item
--|   that goes on
--|
--|   greeting.size
--|
--| ```
--| def again: Text := greet …
--| ```
--|
--|     def deeper: Text := greet
--|
--|     test \"further in\" := deeper == greet
--|
--| And with nothing declared:
--|
--|   import Std (Env)
--|
--|   Env.get \"PORT\"
def greet: Text := \"hello\"

type Pair = {
  --| The first part.
  --|
  --|   import Std (Env)
  first: Nat
}
";
    let found = blocks(source);
    let summary: Vec<(usize, usize, bool)> = found
        .iter()
        .map(|b| (b.first_line(), b.lines.len(), b.is_checked()))
        .collect();
    assert_eq!(
        summary,
        [
            (3, 2, true),
            (10, 1, false),
            (13, 1, false),
            (16, 2, true),
            (22, 2, false),
            (30, 1, true)
        ]
    );
    let checked: Vec<&Block> = found.iter().filter(|b| b.is_checked()).collect();
    let text = module("DocExamples.Hello", source, &checked).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), source.lines().count());
    assert_eq!(lines[0], "namespace DocExamples.Hello");
    assert_eq!(lines[1], "import Std (Env)");
    assert_eq!(lines[2], "def greeting: Text := \"hello\"");
    assert_eq!(lines[4], "test \"it greets\" := greeting == \"hello\"");
    assert_eq!(lines[23], "");
    assert_eq!(namespace_of("Function/Memo.sw"), "DocExamples.FunctionMemo");
    assert_eq!(namespace_of("core/Builtins.sw"), "DocExamples.CoreBuiltins");
}

/// Every checked example in the library's doc comments compiles against
/// the library, and every `test` among them passes.
#[test]
fn the_examples_in_the_librarys_doc_comments_check_and_pass_their_tests() {
    let library = library();
    let mut files = Vec::new();
    sw_files(&library, &mut files);
    let project = std::env::temp_dir()
        .join(format!("stitchwort-doc-examples-{}", std::process::id()))
        .join("examples-in");
    let _ = std::fs::remove_dir_all(&project);
    std::fs::create_dir_all(&project).unwrap();
    std::fs::write(project.join("stitchwort.yaml"), "sources: [std]\n").unwrap();

    let mut problems = Vec::new();
    // Which library file each module is, for a failing test's report, which
    // names only the namespace.
    let mut modules = Vec::new();
    let (mut checked_count, mut sketch_count) = (0, 0);
    for file in &files {
        let relative = file
            .strip_prefix(&library)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let source = std::fs::read_to_string(file).unwrap();
        let found = blocks(&source);
        let checked = found.iter().filter(|b| b.is_checked()).count();
        sketch_count += found.len() - checked;
        checked_count += checked;
        match write_module(&project, &relative, &source) {
            Ok(Some(namespace)) => modules.push(format!("  {namespace} is std/{relative}")),
            Ok(None) => {}
            Err(problem) => problems.push(problem),
        }
    }
    println!("{checked_count} examples checked, {sketch_count} sketches not read");
    // The extraction still finds them: an empty project would pass.
    assert!(checked_count >= 20, "only {checked_count} examples found");

    // The library comes from the cache the search and doc tests share.
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("test")
        .arg("--cache-dir")
        .arg(Path::new(env!("CARGO_TARGET_TMPDIR")).join("search-cache"))
        .env("STITCHWORT_STD_DIR", &library)
        .env("STITCHWORT_JOBS", "2")
        .current_dir(&project)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let _ = std::fs::remove_dir_all(project.parent().unwrap());
    if !output.status.success() {
        problems.push(format!(
            "examples in the library's doc comments don't check, or their tests fail \
             (each file below is the examples of the library file of that path, at its lines; \
             an `L-IMPORT-TWICE` warning is a later example repeating an import, which is fine; \
             docs/syntax.md, \"Examples in the library's docs\", says how to mark a sketch):\n{}{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
            modules.join("\n")
        ));
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
