//! The examples of one library file's docs, or of one guide chapter, checked
//! and tested by a compiler that is already built: `stitchwort dev examples`
//! (SW-8637). How the examples are found in a doc comment is here too, for
//! the test that checks them all (`tests/tools/doc_examples.rs`, whose head
//! says which blocks are read).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// One code block of a doc comment: each line's number in its file (from
/// 1) and its text, without the comment marker and the block's indent.
pub struct Block {
    pub lines: Vec<(usize, String)>,
}

impl Block {
    pub fn first_line(&self) -> usize {
        self.lines[0].0
    }

    /// Takes the indent that all its lines share off each: a block may stand
    /// further in than it must, or be indented inside a fence.
    fn dedent(&mut self) {
        let indent = (self.lines.iter())
            .filter(|(_, text)| !text.trim().is_empty())
            .map(|(_, text)| text.len() - text.trim_start_matches(' ').len())
            .min()
            .unwrap_or(0);
        for (_, text) in &mut self.lines {
            *text = text.get(indent..).unwrap_or("").to_string();
        }
    }

    /// Whether the block is meant to compile as written: see the module doc.
    pub fn is_checked(&self) -> bool {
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
pub fn blocks(source: &str) -> Vec<Block> {
    let mut found = Vec::new();
    let mut open: Option<Block> = None;
    let mut fenced = false;
    // Whether an indented line here would start a block: only after a blank
    // doc line, so the continuation of a list item is not one.
    let mut after_blank = false;
    let mut close = |open: &mut Option<Block>| {
        if let Some(mut block) = open.take().filter(|b| !b.lines.is_empty()) {
            block.dedent();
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
pub fn module(namespace: &str, source: &str, checked: &[&Block]) -> Result<String, String> {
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
pub fn namespace_of(relative: &str) -> String {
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

/// Writes the checked examples of the library file `relative`, whose text is
/// `source`, into the project folder `project`, at the file's own path under
/// `std`. Gives the module's namespace, or `None` if there are none to check.
pub fn write_module(
    project: &Path,
    relative: &str,
    source: &str,
) -> Result<Option<String>, String> {
    let found = blocks(source);
    let checked: Vec<&Block> = found.iter().filter(|b| b.is_checked()).collect();
    if checked.is_empty() {
        return Ok(None);
    }
    let namespace = namespace_of(relative);
    let text = module(&namespace, source, &checked).map_err(|e| format!("std/{relative}: {e}"))?;
    let path = project.join("std").join(relative);
    let written = std::fs::create_dir_all(path.parent().expect("a file in `std`"))
        .and_then(|()| std::fs::write(&path, text));
    written.map_err(|e| format!("can't write {}: {e}", path.display()))?;
    Ok(Some(namespace))
}

/// The example files that a guide chapter quotes: the first word of each
/// marker's argument that is a `.sw` file (`<!-- snippet: token.sw#main -->`),
/// or any word of a command's.
pub fn quoted(chapter: &str) -> BTreeSet<String> {
    chapter
        .lines()
        .filter_map(|line| line.trim().strip_prefix("<!--")?.strip_suffix("-->"))
        .filter_map(|marker| marker.split_once(':'))
        .filter(|(kind, _)| ["snippet", "output", "generated", "node"].contains(&kind.trim()))
        .flat_map(|(_, spec)| spec.split([' ', '#', '@']))
        .filter(|word| word.ends_with(".sw"))
        .map(str::to_string)
        .collect()
}

/// What is wrong with the guide's example `file`, whose text is `text`, if
/// anything. `run` is `stitchwort ARGS` in the examples' folder: whether it
/// succeeded, and what it printed.
pub fn example_problem(
    file: &str,
    text: &str,
    run: &dyn Fn(&[&str]) -> (bool, String),
) -> Option<String> {
    // An error example may be a `?`, which is an error only under `--strict`
    // (D3817).
    if file.starts_with("errors/") {
        let (checked, _) = run(&["check", "--strict", file]);
        return checked.then(|| format!("{file} should fail to check, but checks"));
    }
    let (checked, printed) = run(&["check", file]);
    if !checked {
        return Some(format!("{file} should check:\n{printed}"));
    }
    if !text.lines().any(|l| l.starts_with("test ")) {
        return None;
    }
    let (passed, printed) = run(&["test", file]);
    match (file.starts_with("failing/"), passed) {
        (false, false) => Some(format!("{file}: its tests should pass:\n{printed}")),
        (true, true) => Some(format!("{file}: a test should fail, but all pass")),
        _ => None,
    }
}

/// `stitchwort dev examples TARGET`: what it says when all is well, or what
/// failed. `library` is the library's files, by their names in it, and
/// `cache` the folder the library's checked parts are kept in.
pub fn check(target: &str, library: &[(&str, &str)], cache: &Path) -> Result<String, String> {
    if target.ends_with(".md") {
        check_chapter(Path::new(target), cache)
    } else {
        check_library_file(target, library, cache)
    }
}

/// `stitchwort ARGS` in `folder`, with this same compiler and library.
fn stitchwort(folder: &Path, cache: &Path, args: &[&str]) -> Result<(bool, String), String> {
    let exe = std::env::current_exe().map_err(|e| format!("can't find this compiler: {e}"))?;
    let mut command = Command::new(exe);
    command.args(args).arg("--cache-dir").arg(cache);
    if let Some(dir) = stitchwort_elab::std_text().dir.as_deref() {
        let dir = std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        command.env("STITCHWORT_STD_DIR", dir);
    }
    let output = command
        .current_dir(folder)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("can't run this compiler again: {e}"))?;
    let text = [output.stdout, output.stderr]
        .map(|bytes| String::from_utf8_lossy(&bytes).into_owned())
        .concat();
    Ok((output.status.success(), text))
}

fn check_library_file(
    target: &str,
    library: &[(&str, &str)],
    cache: &Path,
) -> Result<String, String> {
    let (relative, source) = library
        .iter()
        .find(|(name, _)| *name == target)
        .ok_or_else(|| {
            format!(
                "`{target}` is neither a file of the library (`Sql/Laws.sw`, or its path) nor a \
                 chapter of the guide (`docs/guide/04-functions.md`)"
            )
        })?;
    let found = blocks(source);
    let (checked, sketches): (Vec<&Block>, Vec<&Block>) =
        found.iter().partition(|b| b.is_checked());
    let folder = std::env::temp_dir().join(format!("stitchwort-examples-{}", std::process::id()));
    let project = folder.join("examples-in");
    let ran = || {
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&project)
            .and_then(|()| std::fs::write(project.join("stitchwort.yaml"), "sources: [std]\n"))
            .map_err(|e| format!("can't write {}: {e}", project.display()))?;
        match write_module(&project, relative, source)? {
            Some(_) => stitchwort(&project, cache, &["test"]),
            None => Ok((true, String::new())),
        }
    };
    let result = ran();
    let _ = std::fs::remove_dir_all(&folder);
    match result? {
        (true, _) => {
            let mut said = format!(
                "{relative}: {} examples check, and their tests pass",
                checked.len()
            );
            if !sketches.is_empty() {
                let lines: Vec<String> =
                    (sketches.iter().map(|b| b.first_line().to_string())).collect();
                said += &format!("; sketches, not read, at line {}", lines.join(", "));
            }
            Ok(said)
        }
        (false, printed) => Err(format!(
            "the examples in {relative}'s docs don't check, or a test fails (the lines are the \
             library file's):\n{printed}"
        )),
    }
}

fn check_chapter(chapter: &Path, cache: &Path) -> Result<String, String> {
    let read = |path: &PathBuf| {
        std::fs::read_to_string(path).map_err(|e| format!("can't read {}: {e}", path.display()))
    };
    let folder = chapter.parent().unwrap_or(Path::new("")).join("examples");
    let files = quoted(&read(&chapter.to_path_buf())?);
    let mut problems = Vec::new();
    let mut count = 0;
    // The project in `project/` is checked as one, by its own test.
    for file in files.iter().filter(|f| !f.starts_with("project/")) {
        count += 1;
        let text = read(&folder.join(file))?;
        let run = |args: &[&str]| {
            stitchwort(&folder, cache, args).unwrap_or_else(|problem| (false, problem))
        };
        problems.extend(example_problem(file, &text, &run));
    }
    let name = chapter.display();
    if problems.is_empty() {
        Ok(format!(
            "{name}: {count} example files are as they should be"
        ))
    } else {
        Err(format!("{name}:\n{}", problems.join("\n")))
    }
}
