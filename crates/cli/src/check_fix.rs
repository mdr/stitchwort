//! `stitchwort check --fix`: applies the fixes the checker is certain of
//! (`Applicability::Certain`, `stitchwort_driver::fixes`), checks again and
//! repeats, so one fix can uncover the next (an added arm whose body is
//! `?`, an import that makes a later error readable).
//!
//! Each round is a `check --index` of the same targets in a child process,
//! which is where the fixes are read from: the same data `check --index`
//! gives an agent and the language server turns into quick fixes. The
//! files are rewritten between rounds.
//!
//! Only fixes for errors are applied. A lint's fix, though some are
//! `Certain`, is `lint --fix`'s: it tries each on an edited copy first.
//!
//! Exit status: as `check` on the state the files are left in (or, with
//! `--dry-run`, on the state they are in).

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use serde_json::{Value, json};
use stitchwort_driver::at::offset_at;
use stitchwort_driver::lint_fix;

/// How many rounds of fixing, each followed by a check. A last check after
/// them is not a round.
const ROUNDS: usize = 5;

pub(super) struct Args<'a> {
    pub targets: &'a [String],
    pub project: Option<&'a Path>,
    pub dry_run: bool,
    pub json: bool,
}

/// One fix that was applied.
struct Applied {
    file: String,
    /// 1-based.
    line: u32,
    code: String,
    title: String,
}

/// An edit of one file, in bytes of its text.
struct Edit {
    from: usize,
    to: usize,
    text: String,
}

fn refused(json: bool, message: String) -> ExitCode {
    super::lint_cmd::refused(json, message)
}

/// The command line of this `check`, as the child runs it: the same
/// arguments without the options of `--fix`.
fn child_arguments() -> Vec<String> {
    std::env::args()
        .skip(1)
        .filter(|a| !matches!(a.as_str(), "--fix" | "--dry-run" | "--json"))
        .collect()
}

struct Run {
    code: u8,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    /// The index `check --index` wrote, if it got that far.
    index: Option<Value>,
}

fn run_check(exe: &Path, arguments: &[String], index_file: &Path) -> Result<Run, String> {
    let _ = std::fs::remove_file(index_file);
    let output = Command::new(exe)
        .args(arguments)
        .arg("--index")
        .arg(index_file)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("can't run {}: {e}", exe.display()))?;
    let index = std::fs::read(index_file)
        .ok()
        .and_then(|bytes| serde_json::from_slice(&bytes).ok());
    Ok(Run {
        code: output.status.code().unwrap_or(2) as u8,
        stdout: output.stdout,
        stderr: output.stderr,
        index,
    })
}

/// The certain fix to apply for each diagnostic of the index, as edits
/// of the files (relative to `base`): the first one only, since a
/// diagnostic's fixes are alternatives (arms one by one, or as an
/// or-pattern). A fix whose edits overlap one already chosen waits for
/// the next round, and one identical to a chosen one (the same import
/// asked for twice) is dropped.
fn choose(
    index: &Value,
    base: &Path,
    texts: &mut std::collections::BTreeMap<String, String>,
) -> (Vec<Applied>, std::collections::BTreeMap<String, Vec<Edit>>) {
    let files: Vec<&str> = index["files"]
        .as_array()
        .map(|files| {
            files
                .iter()
                .map(|f| {
                    if f.get("std").is_some() {
                        ""
                    } else {
                        f["path"].as_str().unwrap_or("")
                    }
                })
                .collect()
        })
        .unwrap_or_default();
    let mut applied = Vec::new();
    let mut edits: std::collections::BTreeMap<String, Vec<Edit>> = Default::default();
    let mut seen: Vec<(String, Vec<String>)> = Vec::new();
    for diagnostic in index["diagnostics"].as_array().into_iter().flatten() {
        let code = diagnostic["code"].as_str().unwrap_or("");
        // A lint's fix is `lint --fix`'s.
        if stitchwort_elab::lint::by_code(code).is_some() {
            continue;
        }
        let Some(fix) = diagnostic["fixes"]
            .as_array()
            .and_then(|fixes| fixes.iter().find(|f| f["applicability"] == "certain"))
        else {
            continue;
        };
        let Some(file) = diagnostic["file"]
            .as_u64()
            .and_then(|i| files.get(i as usize))
            .filter(|f| !f.is_empty())
        else {
            continue;
        };
        let file = file.to_string();
        if !texts.contains_key(&file) {
            match std::fs::read_to_string(base.join(&file)) {
                Ok(text) => texts.insert(file.clone(), text),
                Err(_) => continue,
            };
        }
        let text = &texts[&file];
        let mut chosen = Vec::new();
        let mut line = 0;
        for edit in fix["edits"].as_array().into_iter().flatten() {
            let r: Vec<u32> = edit["range"]
                .as_array()
                .map(|r| r.iter().map(|n| n.as_u64().unwrap_or(0) as u32).collect())
                .unwrap_or_default();
            if r.len() != 4 {
                chosen.clear();
                break;
            }
            line = line.max(r[0] + 1);
            chosen.push(Edit {
                from: offset_at(text, r[0], r[1]),
                to: offset_at(text, r[2], r[3]),
                text: edit["replacement"].as_str().unwrap_or("").to_string(),
            });
        }
        if chosen.is_empty() {
            continue;
        }
        let key: Vec<String> = chosen
            .iter()
            .map(|e| format!("{} {} {}", e.from, e.to, e.text))
            .collect();
        if seen.iter().any(|(f, k)| *f == file && *k == key) {
            continue;
        }
        let taken = edits.entry(file.clone()).or_default();
        // Insertions at one point don't clash (two imports); anything else
        // that touches an edit already chosen does.
        let clashes = chosen.iter().any(|new| {
            taken.iter().any(|old| {
                if new.from == new.to && old.from == old.to {
                    false
                } else {
                    new.from < old.to.max(old.from + 1) && old.from < new.to.max(new.from + 1)
                }
            })
        });
        if clashes {
            continue;
        }
        taken.extend(chosen);
        seen.push((file.clone(), key));
        applied.push(Applied {
            file,
            line,
            code: code.to_string(),
            title: fix["title"].as_str().unwrap_or("").to_string(),
        });
    }
    edits.retain(|_, e| !e.is_empty());
    (applied, edits)
}

/// `text` with `edits` made, the last first so earlier offsets hold.
fn apply(text: &str, mut edits: Vec<Edit>) -> String {
    // Insertions at one point keep their order, which `sort_by_key` (a
    // stable sort) does.
    edits.sort_by_key(|e| e.from);
    let mut out = String::new();
    let mut at = 0;
    for e in &edits {
        out.push_str(&text[at..e.from]);
        out.push_str(&e.text);
        at = e.to;
    }
    out.push_str(&text[at..]);
    out
}

fn remaining(index: Option<&Value>) -> Vec<Value> {
    let Some(index) = index else {
        return Vec::new();
    };
    let files = index["files"].as_array().cloned().unwrap_or_default();
    index["diagnostics"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|d| {
            let file = d["file"]
                .as_u64()
                .and_then(|i| files.get(i as usize))
                .map(|f| f["std"].as_str().map_or(f["path"].clone(), |s| s.into()));
            json!({
                "severity": d["severity"],
                "code": d["code"],
                "message": d["message"],
                "file": file,
                "line": d["range"][0].as_u64().map(|l| l + 1),
            })
        })
        .collect()
}

pub(super) fn run(args: &Args) -> ExitCode {
    let json = args.json;
    let file_mode = args.targets.iter().any(|t| super::is_file_target(t));
    let base: PathBuf = if file_mode {
        PathBuf::from(".")
    } else {
        let start = match args.project {
            Some(dir) => dir.to_path_buf(),
            None => std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
        };
        let found = if args.project.is_some() {
            start
                .join("stitchwort.yaml")
                .is_file()
                .then_some(start.clone())
        } else {
            stitchwort_driver::project::find_project(&start)
        };
        match found {
            Some(dir) => dir,
            None => {
                return refused(
                    json,
                    format!(
                        "there's no stitchwort.yaml in {} or any folder above it",
                        start.display()
                    ),
                );
            }
        }
    };
    let Ok(exe) = std::env::current_exe() else {
        return refused(json, "can't find this program to run it".into());
    };
    let arguments = child_arguments();
    let index_file =
        std::env::temp_dir().join(format!("stitchwort-check-fix-{}.json", std::process::id()));

    let mut before: std::collections::BTreeMap<String, String> = Default::default();
    let mut texts: std::collections::BTreeMap<String, String> = Default::default();
    let mut applied: Vec<Applied> = Vec::new();
    let mut rounds = 0;
    let mut capped = false;
    let last = loop {
        let run = match run_check(&exe, &arguments, &index_file) {
            Ok(run) => run,
            Err(message) => return refused(json, message),
        };
        let Some(index) = &run.index else {
            break run;
        };
        let (found, edits) = choose(index, &base, &mut texts);
        if found.is_empty() {
            break run;
        }
        if rounds == ROUNDS {
            capped = true;
            break run;
        }
        rounds += 1;
        for (file, edits) in edits {
            let text = texts.remove(&file).expect("read by choose");
            before.entry(file.clone()).or_insert_with(|| text.clone());
            let fixed = apply(&text, edits);
            if !args.dry_run
                && let Err(e) = std::fs::write(base.join(&file), &fixed)
            {
                return refused(json, format!("can't write {file}: {e}"));
            }
            texts.insert(file, fixed);
        }
        applied.extend(found);
        if args.dry_run {
            // The next round would check files that are not written.
            break run;
        }
    };
    let _ = std::fs::remove_file(&index_file);

    let diffs: Vec<(String, String)> = before
        .iter()
        .filter_map(|(file, old)| {
            let new = texts.get(file)?;
            (new != old).then(|| (file.clone(), lint_fix::diff(file, old, new)))
        })
        .collect();
    let status = if applied.is_empty() {
        "clean"
    } else if args.dry_run {
        "dry-run"
    } else {
        "written"
    };
    if json {
        let value = json!({
            "ok": last.code == 0,
            "version": 1,
            "status": status,
            "applied": applied.iter().map(|a| json!({
                "code": a.code,
                "file": a.file,
                "line": a.line,
                "fix": a.title,
            })).collect::<Vec<_>>(),
            "rounds": rounds,
            "capped": capped,
            "files": diffs.iter().map(|(file, diff)| json!({"file": file, "diff": diff})).collect::<Vec<_>>(),
            "remaining": remaining(last.index.as_ref()),
            "exit": last.code,
        });
        println!("{}", serde_json::to_string_pretty(&value).expect("JSON"));
        return ExitCode::from(last.code);
    }
    if args.dry_run {
        for (_, diff) in &diffs {
            print!("{diff}");
        }
    }
    for a in &applied {
        println!("fixed {}:{}: {}: {}", a.file, a.line, a.code, a.title);
    }
    let count = applied.len();
    let files = diffs.len();
    println!(
        "{count} fix{} in {files} file{}: {}{}",
        if count == 1 { "" } else { "es" },
        if files == 1 { "" } else { "s" },
        match (files, args.dry_run) {
            (0, _) => "nothing to write",
            (_, true) =>
                "not written (--dry-run); the diagnostics below are those before the fixes, and later rounds were not tried",
            _ => "written",
        },
        if capped {
            format!(" (stopped after {ROUNDS} rounds; run it again to go on)")
        } else {
            String::new()
        },
    );
    use std::io::Write;
    let _ = std::io::stdout().write_all(&last.stdout);
    let _ = std::io::stderr().write_all(&last.stderr);
    ExitCode::from(last.code)
}
