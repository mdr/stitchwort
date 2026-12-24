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
//! - The files in [`NOT_YET`] are left out.
//!
//! Each module has its library file's path and its lines at the same line
//! numbers, so a message points at the doc comment's own line.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Library files whose examples don't check yet and are not read: each
/// needs its imports, or the names it takes from the program marked as left
/// out (SW-7704's report lists what each needs). Fix a file's examples and
/// take it off the list; the test fails for a listed file that has no
/// checked block left, so the list can't outlive its reason.
const NOT_YET: [&str; 4] = [
    "Http/Serve.sw",
    "Json/Codec.sw",
    "Net/Net.sw",
    "Parse/Tokens.sw",
];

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

/// One code block of a doc comment: each line's number in its file (from
/// 1) and its text, without the comment marker and the block's indent.
struct Block {
    lines: Vec<(usize, String)>,
}

impl Block {
    fn first_line(&self) -> usize {
        self.lines[0].0
    }

    /// Whether the block is meant to compile as written: see the module doc.
    fn is_checked(&self) -> bool {
        const DECLARATIONS: [&str; 9] = [
            "def ",
            "type ",
            "test ",
            "theorem ",
            "instance ",
            "ability ",
            "interface ",
            "opaque ",
            "@[",
        ];
        // The first line that is code and not an import; a block of imports
        // alone has none, and is checked.
        let first_code = self
            .lines
            .iter()
            .map(|(_, text)| text.as_str())
            .filter(|text| !text.trim().is_empty() && !text.trim_start().starts_with("--"))
            .find(|text| !text.starts_with("import "));
        let declares =
            first_code.is_none_or(|text| DECLARATIONS.iter().any(|k| text.starts_with(k)));
        declares && !self.lines.iter().any(|(_, text)| text.contains('…'))
    }
}

/// The code blocks in the doc comments of `source`.
fn blocks(source: &str) -> Vec<Block> {
    let mut found = Vec::new();
    let mut open: Option<Block> = None;
    let mut fenced = false;
    // Whether an indented line here would start a block: only after a blank
    // doc line, so the continuation of a list item is not one.
    let mut after_blank = false;
    let mut close = |open: &mut Option<Block>| {
        if let Some(block) = open.take().filter(|b| !b.lines.is_empty()) {
            found.push(block);
        }
    };
    for (index, line) in source.lines().enumerate() {
        let Some(doc) = line.trim_start().strip_prefix("--|") else {
            close(&mut open);
            fenced = false;
            after_blank = false;
            continue;
        };
        let doc = doc.strip_prefix(' ').unwrap_or(doc);
        if doc.trim_start().starts_with("```") {
            close(&mut open);
            fenced = !fenced;
            if fenced {
                open = Some(Block { lines: Vec::new() });
            }
            after_blank = false;
        } else if fenced {
            let block = open.as_mut().expect("an open fence");
            block.lines.push((index + 1, doc.to_string()));
        } else if doc.trim().is_empty() {
            after_blank = true;
        } else if let Some(code) = doc
            .strip_prefix("  ")
            .filter(|_| open.is_some() || after_blank)
        {
            let block = open.get_or_insert(Block { lines: Vec::new() });
            block.lines.push((index + 1, code.to_string()));
            after_blank = false;
        } else {
            close(&mut open);
            after_blank = false;
        }
    }
    close(&mut open);
    found
}

/// The module for one library file's checked blocks: as many lines as the
/// file, each block's lines where the file has them and the rest blank,
/// under `namespace`. An `import` after the module's first declaration
/// (a later block's) moves to the blank lines at the top, where imports
/// must be; the error says so if there is no room.
fn module(namespace: &str, source: &str, checked: &[&Block]) -> Result<String, String> {
    let mut lines = vec![String::new(); source.lines().count()];
    lines[0] = format!("namespace {namespace}");
    let mut moved = Vec::new();
    let mut declared = false;
    for (number, text) in checked.iter().flat_map(|block| &block.lines) {
        if text.starts_with("import ") && declared {
            moved.push(text.clone());
            continue;
        }
        declared |=
            !text.trim().is_empty() && !text.starts_with("import ") && !text.starts_with("--");
        lines[number - 1] = text.clone();
    }
    let first = checked[0].first_line();
    if 1 + moved.len() >= first {
        return Err(format!(
            "line {first}: no room above the first example for the imports of the later ones; put them in the first"
        ));
    }
    for (offset, import) in moved.into_iter().enumerate() {
        lines[1 + offset] = import;
    }
    Ok(lines.join("\n") + "\n")
}

/// `Env/Env.sw` as `DocExamples.EnvEnv`: a namespace no library name starts.
fn namespace_of(relative: &str) -> String {
    let mut name = String::from("DocExamples.");
    let mut start = true;
    for c in relative.trim_end_matches(".sw").chars() {
        if c.is_ascii_alphanumeric() {
            name.push(if start { c.to_ascii_uppercase() } else { c });
            start = false;
        } else {
            start = true;
        }
    }
    name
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
            (16, 2, false),
            (24, 1, true)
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
    let (mut checked_count, mut sketch_count, mut not_yet_count) = (0, 0, 0);
    for file in &files {
        let relative = file
            .strip_prefix(&library)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let source = std::fs::read_to_string(file).unwrap();
        let found = blocks(&source);
        let checked: Vec<&Block> = found.iter().filter(|b| b.is_checked()).collect();
        if NOT_YET.contains(&relative.as_str()) {
            if checked.is_empty() {
                problems.push(format!(
                    "std/{relative} has no checked example: take it off `NOT_YET`"
                ));
            }
            not_yet_count += checked.len();
            continue;
        }
        sketch_count += found.len() - checked.len();
        if checked.is_empty() {
            continue;
        }
        checked_count += checked.len();
        let namespace = namespace_of(&relative);
        match module(&namespace, &source, &checked) {
            Ok(text) => {
                let path = project.join("std").join(&relative);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
                modules.push(format!("  {namespace} is std/{relative}"));
            }
            Err(problem) => problems.push(format!("std/{relative}: {problem}")),
        }
    }
    println!(
        "{checked_count} examples checked, {sketch_count} sketches not read, \
         {not_yet_count} examples in `NOT_YET` files not read"
    );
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
