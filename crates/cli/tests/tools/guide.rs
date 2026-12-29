//! The language guide (`docs/guide/`): its examples are real, and what it
//! quotes is what the compiler says.
//!
//! - Every `.sw` file under `docs/guide/examples/` checks and passes its
//!   tests, except those in `errors/` (which must fail to check) and
//!   `failing/` (which check, and have a failing test). The project in
//!   `project/` checks and passes its tests.
//! - Every `.sw` file in `docs/tutorial/` checks and passes its tests.
//! - In the chapters, a fenced block right after `<!-- snippet: FILE -->`
//!   is that file, and one after `<!-- snippet: FILE#NAME -->` is the lines
//!   between `-- begin NAME` and `-- end NAME` in it (other such marker lines
//!   left out), and one after `<!-- snippet: FILE@A,B -->` is the top-level
//!   declarations `A` and `B`. `FILE` is relative to `docs/guide/examples/`,
//!   and may be outside it (`../../../aoc/…`).
//! - A fenced block right after `<!-- output: ARGS -->` is what
//!   `stitchwort ARGS` prints (standard output, then standard error), run in
//!   `docs/guide/examples/`, only the library coming from a cache, and
//!   without `audit`'s note of what it took from there, whose numbers follow
//!   the state of the cache; `ARGS` may end in `< FILE`
//!   for standard input. `<!-- generated: ARGS | FILE -->` runs
//!   `stitchwort ARGS -o DIR` and shows `DIR/FILE`. `<!-- node: SOURCE
//!   SCRIPT -->` builds `SOURCE` with `build --js`, and shows what `node
//!   SCRIPT` prints beside the module (not checked if `node` is missing).
//! - Every file in `errors/` and `failing/` is quoted by some `output`.
//! - Every relative link in a chapter leads to a file that is there, and to a
//!   heading of it when it names one.
//!
//! `STITCHWORT_GUIDE_UPDATE=1 cargo test -p stitchwort-cli --test guide`
//! rewrites the quoted blocks from the files and the compiler instead of
//! comparing them; review the diff. `STITCHWORT_GUIDE_CHAPTER` limits the
//! quoting test to chapters whose file name contains it (`task guide:one`),
//! and the examples test to the example files those chapters quote;
//! `STITCHWORT_GUIDE_EXAMPLE` limits the examples test to example files whose
//! path contains it (`task guide:example`).
//!
//! `dev/guide-refill` (`task guide:refill`) rewrites the blocks by the same
//! rule with a compiler that is already built: change what a block must equal
//! there too.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use stitchwort_cli::doc_examples;

use crate::library::{FRESH, Fresh as _, RunCache};

fn guide() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/guide")
}

fn examples() -> PathBuf {
    guide().join("examples")
}

fn updating() -> bool {
    std::env::var("STITCHWORT_GUIDE_UPDATE").is_ok_and(|v| !v.is_empty())
}

/// The part of a chapter's file name to check, if one was named.
fn chapter_filter() -> Option<String> {
    std::env::var("STITCHWORT_GUIDE_CHAPTER")
        .ok()
        .filter(|v| !v.is_empty())
}

/// The part of an example's path to check, if one was named.
fn example_filter() -> Option<String> {
    std::env::var("STITCHWORT_GUIDE_EXAMPLE")
        .ok()
        .filter(|v| !v.is_empty())
}

/// Subcommands that take `--cache-dir`. One that is left out keeps a cache in
/// the examples folder, and checks the library from source while that is empty.
const CACHED: [&str; 12] = [
    "audit", "axioms", "build", "check", "doc", "eval", "goal", "hash", "lint", "run", "test",
    "uses",
];

/// The result of `stitchwort ARGS` in the examples folder: whether it
/// succeeded, and standard output followed by standard error.
fn stitchwort(args: &[&str], stdin: Option<&str>) -> (bool, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
    let cache = RunCache::new();
    // The flags go before a `--`: what follows is the program's.
    let program = args.iter().position(|a| *a == "--").unwrap_or(args.len());
    command.args(&args[..program]);
    if args.first().is_some_and(|c| CACHED.contains(c)) {
        command.args(cache.flags());
    }
    command.args(&args[program..]);
    command.current_dir(examples());
    // The note that the library is being checked from source depends on the
    // cache and the machine, and is no part of what a chapter quotes.
    command.env("STITCHWORT_LIBRARY_NOTE", "0");
    match stdin {
        Some(file) => {
            let input = std::fs::File::open(examples().join(file)).expect("the input file");
            command.stdin(input);
        }
        None => {
            command.stdin(Stdio::null());
        }
    }
    let output = command.output().expect("run stitchwort");
    let mut text = String::from_utf8(output.stdout).unwrap();
    text.push_str(&String::from_utf8(output.stderr).unwrap());
    (output.status.success(), text)
}

/// The `.sw` files under `dir`, relative to the examples folder, sorted.
fn sw_files(dir: &Path, out: &mut Vec<String>) {
    for entry in std::fs::read_dir(dir).expect("a folder") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            sw_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "sw") {
            let relative = path.strip_prefix(examples()).unwrap();
            out.push(relative.to_string_lossy().replace('\\', "/"));
        }
    }
}

fn example_files() -> Vec<String> {
    let mut files = Vec::new();
    sw_files(&examples(), &mut files);
    files.sort();
    files
}

/// Lines with trailing spaces removed, and no blank lines at the end.
fn normalised(text: &str) -> String {
    let lines: Vec<&str> = text.lines().map(str::trim_end).collect();
    let end = lines
        .iter()
        .rposition(|l| !l.is_empty())
        .map_or(0, |i| i + 1);
    lines[..end].join("\n")
}

/// Whether `line` starts the top-level declaration called `name`.
fn declares(line: &str, name: &str) -> bool {
    let line = line.strip_prefix("export ").unwrap_or(line);
    let line = (line
        .strip_prefix("abstract ")
        .or_else(|| line.strip_prefix("opaque ")))
    .unwrap_or(line);
    [
        "def ",
        "theorem ",
        "type ",
        "instance ",
        "ability ",
        "interface ",
    ]
    .iter()
    .filter_map(|keyword| line.strip_prefix(keyword))
    .any(|rest| {
        rest.strip_prefix(name)
            .is_some_and(|after| after.starts_with([' ', ':', '(', '[']) || after.is_empty())
    })
}

/// The declarations called `names` (comma-separated) in `file`, each from its
/// first line to the last indented line after it, joined by blank lines.
fn declarations(file: &str, names: &str) -> String {
    let text = std::fs::read_to_string(examples().join(file))
        .unwrap_or_else(|e| panic!("snippet {file}@{names}: {e}"));
    let lines: Vec<&str> = text.lines().collect();
    let found: Vec<String> = names
        .split(',')
        .map(|name| {
            let name = name.trim();
            let start = lines
                .iter()
                .position(|l| declares(l, name))
                .unwrap_or_else(|| panic!("snippet {file}@{names}: no declaration `{name}`"));
            // A declaration's own lines are indented, or a `:=` line in
            // column 0 after `decreasing`, or a closing bracket in column 0;
            // blank lines inside it are kept.
            let mut end = start + 1;
            let mut last = start;
            while end < lines.len() {
                let line = lines[end];
                if line.trim().is_empty() {
                    end += 1;
                } else if line.starts_with([' ', '}', ')', ']']) || line.starts_with(":=") {
                    last = end;
                    end += 1;
                } else {
                    break;
                }
            }
            lines[start..=last].join("\n")
        })
        .collect();
    found.join("\n\n")
}

/// The text a snippet marker names: a whole file, one region of it
/// (`FILE#NAME`), or some of its declarations (`FILE@NAME,NAME`).
fn snippet(target: &str) -> String {
    if let Some((file, names)) = target.split_once('@') {
        return declarations(file, names);
    }
    let (file, region) = match target.split_once('#') {
        Some((file, region)) => (file, Some(region)),
        None => (target, None),
    };
    let text = std::fs::read_to_string(examples().join(file))
        .unwrap_or_else(|e| panic!("snippet {target}: {e}"));
    let marker = |l: &str| {
        let t = l.trim_start();
        t.starts_with("-- begin ") || t.starts_with("-- end ")
    };
    let Some(region) = region else {
        return text
            .lines()
            .filter(|l| !marker(l))
            .collect::<Vec<_>>()
            .join("\n");
    };
    let begin = format!("-- begin {region}");
    let end = format!("-- end {region}");
    let mut inside = false;
    let mut found = false;
    let mut lines = Vec::new();
    for line in text.lines() {
        let t = line.trim();
        if t == begin {
            inside = true;
            found = true;
        } else if t == end {
            inside = false;
        } else if inside && !marker(line) {
            lines.push(line);
        }
    }
    assert!(found, "snippet {target}: no `{begin}` in {file}");
    lines.join("\n")
}

/// The path of a folder for one build's output, not there yet: chapters run
/// beside each other.
fn new_folder(kind: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let out = std::env::temp_dir().join(format!(
        "stitchwort-guide-{kind}-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&out);
    out
}

/// Whether `line` is `audit`'s note of what it took from the check cache.
/// Only that note, whole: a chapter must quote any other line.
fn is_cache_note(line: &str) -> bool {
    let number = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let Some(what) = line
        .strip_prefix("note: taken from the check cache, not checked again: ")
        .and_then(|rest| rest.strip_suffix(". `--no-cache` checks everything"))
    else {
        return false;
    };
    let (files, declarations) = match what.split_once(", and ") {
        Some((files, declarations)) => (files, Some(declarations)),
        None => (what, None),
    };
    files
        .strip_suffix(" library files and namespaces")
        .and_then(|counts| counts.split_once(" of "))
        .is_some_and(|(cached, all)| number(cached) && number(all))
        && declarations.is_none_or(|text| {
            text == "1 declaration of the others"
                || text
                    .strip_suffix(" declarations of the others")
                    .is_some_and(number)
        })
}

/// What a command printed, less `audit`'s note about the cache.
fn without_cache_note(printed: &str) -> String {
    printed
        .split_inclusive('\n')
        .filter(|line| !is_cache_note(line.trim_end_matches('\n')))
        .collect()
}

/// What an `output` or `generated` marker shows.
fn output(kind: &str, spec: &str) -> String {
    match kind {
        "output" => {
            let (args, stdin) = match spec.split_once(" < ") {
                Some((args, file)) => (args, Some(file.trim())),
                None => (spec, None),
            };
            let args: Vec<&str> = args.split_whitespace().collect();
            without_cache_note(&stitchwort(&args, stdin).1)
        }
        "generated" => {
            let (args, file) = spec.split_once(" | ").expect("`generated: ARGS | FILE`");
            let out = new_folder("generated");
            let out_text = out.display().to_string();
            let mut args: Vec<&str> = args.split_whitespace().collect();
            args.extend(["-o", &out_text]);
            let (ok, printed) = stitchwort(&args, None);
            assert!(ok, "generated: {spec}:\n{printed}");
            let text = std::fs::read_to_string(out.join(file.trim()))
                .unwrap_or_else(|e| panic!("generated: {spec}: {e}"));
            let _ = std::fs::remove_dir_all(&out);
            text
        }
        _ => unreachable!(),
    }
}

/// What `node SCRIPT` prints, beside the module `stitchwort build --js
/// SOURCE` writes (`node: SOURCE SCRIPT`); `None` without `node`.
fn node_output(spec: &str) -> Option<String> {
    let (source, script) = spec.split_once(' ').expect("`node: SOURCE SCRIPT`");
    let out = new_folder("node");
    let out_text = out.display().to_string();
    let (ok, printed) = stitchwort(&["build", "--js", source, "-o", &out_text], None);
    assert!(ok, "node: {spec}:\n{printed}");
    let script = script.trim();
    std::fs::copy(examples().join(script), out.join(script)).expect("copy the script");
    let ran = Command::new("node")
        .arg(script)
        .current_dir(&out)
        .stdin(Stdio::null())
        .output();
    let _ = std::fs::remove_dir_all(&out).ok();
    let Ok(ran) = ran else {
        eprintln!("node isn't available: `node: {spec}` not checked");
        return None;
    };
    let mut text = String::from_utf8(ran.stdout).unwrap();
    text.push_str(&String::from_utf8(ran.stderr).unwrap());
    Some(text)
}

/// A marker comment on `line`: `(kind, argument)`.
fn marker(line: &str) -> Option<(&str, &str)> {
    let inner = line
        .trim()
        .strip_prefix("<!--")?
        .strip_suffix("-->")?
        .trim();
    let (kind, rest) = inner.split_once(':')?;
    let kind = kind.trim();
    ["snippet", "output", "generated", "node"]
        .contains(&kind)
        .then(|| (kind, rest.trim()))
}

/// Checks (or, when updating, rewrites) the quoted blocks of one chapter.
/// Gives the problems found, and the `output` arguments it saw.
fn chapter(path: &Path, outputs: &mut Vec<String>) -> Vec<String> {
    let text = std::fs::read_to_string(path).expect("a chapter");
    let name = path.file_name().unwrap().to_string_lossy().into_owned();
    let lines: Vec<&str> = text.lines().collect();
    let mut problems = Vec::new();
    let mut rewritten: Vec<String> = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        rewritten.push(lines[i].to_string());
        let Some((kind, spec)) = marker(lines[i]) else {
            i += 1;
            continue;
        };
        let at = i + 1;
        let open = lines.get(at).copied().unwrap_or("");
        if !open.starts_with("```") {
            problems.push(format!(
                "{name}:{at}: a {kind} marker must be followed by a fenced block"
            ));
            i += 1;
            continue;
        }
        let close = (at + 1..lines.len())
            .find(|&j| lines[j].trim_end() == "```")
            .unwrap_or_else(|| panic!("{name}:{at}: the block never closes"));
        let quoted = lines[at + 1..close].join("\n");
        if kind == "output" {
            outputs.push(spec.to_string());
        }
        let expected = match kind {
            "snippet" => snippet(spec),
            "node" => node_output(spec).unwrap_or_else(|| quoted.clone()),
            _ => output(kind, spec),
        };
        if normalised(&quoted) != normalised(&expected) {
            problems.push(format!(
                "{name}:{}: the block after `{kind}: {spec}` differs.\n--- quoted\n{}\n--- actual\n{}\n",
                at + 1,
                normalised(&quoted),
                normalised(&expected)
            ));
        }
        rewritten.push(open.to_string());
        rewritten.push(normalised(&expected));
        rewritten.push("```".to_string());
        i = close + 1;
    }
    if updating() {
        let mut new = rewritten.join("\n");
        new.push('\n');
        if new != text {
            std::fs::write(path, new).expect("rewrite the chapter");
        }
        return Vec::new();
    }
    problems
}

/// The chapters whose file name contains `filter`, or all of them, in order.
fn chapters(filter: Option<&str>) -> Vec<PathBuf> {
    let mut all: Vec<PathBuf> = std::fs::read_dir(guide())
        .expect("docs/guide")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "md"))
        .collect();
    all.sort();
    assert!(all.len() >= 10, "{all:?}");
    let Some(part) = filter else {
        return all;
    };
    all.retain(|p| p.file_name().unwrap().to_string_lossy().contains(part));
    assert!(
        !all.is_empty(),
        "STITCHWORT_GUIDE_CHAPTER={part:?} matches no chapter in docs/guide"
    );
    all
}

/// `audit`'s note about the cache is left out of what a chapter must quote,
/// and no other line is: not one that only starts like it, or says more
/// (SW-9097).
#[test]
fn only_the_note_about_the_check_cache_goes_unquoted() {
    let audited = "audited 1 theorem: 0 failed, 0 with warnings, 1 passed\n";
    let start = "note: taken from the check cache, not checked again: ";
    let end = ". `--no-cache` checks everything";
    let files = "75 of 112 library files and namespaces";
    for what in [
        files.to_string(),
        format!("{files}, and 1 declaration of the others"),
        format!("{files}, and 20 declarations of the others"),
    ] {
        let printed = format!("{audited}{start}{what}{end}\n");
        assert_eq!(without_cache_note(&printed), audited);
    }
    for line in [
        "note: a new note".to_string(),
        format!("{start}{files}"),
        format!("{start}{files}{end}. And more"),
        format!("{start}{files}, and 2 theorems{end}"),
        format!("{start}some of 112 library files and namespaces{end}"),
        format!("  {start}{files}{end}"),
    ] {
        let printed = format!("{audited}{line}\n");
        assert_eq!(without_cache_note(&printed), printed);
    }
}

#[test]
fn the_guide_quotes_its_examples_and_the_compiler() {
    let filter = chapter_filter();
    let chapters = chapters(filter.as_deref());
    let mut outputs = Vec::new();
    let mut problems = Vec::new();
    for (found, seen) in side_by_side(2, &chapters, |path| {
        let mut seen = Vec::new();
        (chapter(path, &mut seen), seen)
    }) {
        problems.extend(found);
        outputs.extend(seen);
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));

    // Every example that is there to fail is shown failing; a single chosen
    // chapter doesn't quote them all.
    for file in example_files().into_iter().filter(|_| filter.is_none()) {
        if file.starts_with("errors/") || file.starts_with("failing/") {
            assert!(
                outputs
                    .iter()
                    .any(|o| o.split_whitespace().any(|w| w == file)),
                "{file} is never quoted by an `output` marker"
            );
        }
    }
}

/// The lines of a Markdown text outside its fenced code blocks, each with its
/// number, and with what stands between backticks blanked if `spans` is false.
fn prose(text: &str, spans: bool) -> Vec<(usize, String)> {
    let mut fence: Option<&str> = None;
    let mut lines = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let start = line.trim_start();
        let mark = start.chars().next().filter(|c| "`~".contains(*c));
        let ticks = mark.map_or(0, |c| start.chars().take_while(|x| *x == c).count());
        match fence {
            Some(open) => {
                if start.starts_with(open) && start.trim_end().len() == ticks {
                    fence = None;
                }
            }
            // A line such as ```` ```x``` ```` is a code span, not a fence.
            None if ticks >= 3 && !(mark == Some('`') && start[ticks..].contains('`')) => {
                fence = Some(&start[..ticks]);
            }
            None if spans => lines.push((index + 1, line.to_string())),
            None => lines.push((index + 1, without_spans(line))),
        }
    }
    lines
}

/// `line` without its code spans: a run of backticks, up to the next run of
/// the same length.
fn without_spans(line: &str) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(at) = rest.find('`') {
        out.push_str(&rest[..at]);
        let from = &rest[at..];
        let ticks = from.len() - from.trim_start_matches('`').len();
        let mut inside = &from[ticks..];
        let mut after = None;
        while let Some(next) = inside.find('`') {
            let run = &inside[next..];
            let length = run.len() - run.trim_start_matches('`').len();
            inside = &run[length..];
            if length == ticks {
                after = Some(inside);
                break;
            }
        }
        // Backticks that nothing closes are themselves.
        rest = after.unwrap_or(&from[ticks..]);
    }
    out.push_str(rest);
    out
}

/// The anchors GitHub gives the headings of a Markdown text: a heading's words
/// in lower case, with only letters, digits, `_`, `-` and spaces kept, and each
/// space a `-`; a heading met again gets `-1`, `-2`, ….
fn anchors(text: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for (_, line) in prose(text, true) {
        let words = line.trim_start_matches('#');
        let level = line.len() - words.len();
        if !(1..=6).contains(&level) || !words.starts_with(' ') {
            continue;
        }
        let anchor: String = words
            .trim()
            .to_lowercase()
            .chars()
            .filter(|c| c.is_alphanumeric() || "_- ".contains(*c))
            .map(|c| if c == ' ' { '-' } else { c })
            .collect();
        let again = (1..).map(|n| format!("{anchor}-{n}"));
        let free = std::iter::once(anchor.clone())
            .chain(again)
            .find(|a| !found.contains(a));
        found.extend(free);
    }
    found
}

/// The relative links of the page at `path` that lead nowhere.
fn broken_links(path: &Path) -> Vec<String> {
    let name = path.file_name().unwrap().to_string_lossy();
    let text = std::fs::read_to_string(path).expect("a page");
    let mut broken = Vec::new();
    for (number, line) in prose(&text, false) {
        for piece in line.split("](").skip(1) {
            let target = piece.split([')', ' ']).next().unwrap_or("");
            if target.contains("://") || target.starts_with("mailto:") {
                continue;
            }
            let (file, anchor) = match target.split_once('#') {
                Some((file, anchor)) => (file, Some(anchor)),
                None => (target, None),
            };
            let leads_to = if file.is_empty() {
                path.to_path_buf()
            } else {
                path.parent().unwrap().join(file)
            };
            let problem = if !leads_to.exists() {
                "no such file"
            } else if anchor.is_some_and(|a| {
                let there = std::fs::read_to_string(&leads_to).unwrap_or_default();
                !anchors(&there).iter().any(|x| x == a)
            }) {
                "no such heading there"
            } else {
                continue;
            };
            broken.push(format!("{name}:{number}: {target}: {problem}"));
        }
    }
    broken
}

#[test]
fn the_guide_s_links_lead_somewhere() {
    let page = "# A `b`, `<->` & c_d\n```sh\n# not one\n```\n## Twice\n## Twice\n";
    assert_eq!(anchors(page), ["a-b----c_d", "twice", "twice-1"]);
    assert_eq!(
        without_spans("a `[x](y)` [`z`](w) ``p`q`` `r"),
        "a  [](w)  r"
    );

    let mut pages: Vec<PathBuf> = std::fs::read_dir(guide())
        .expect("docs/guide")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "md"))
        .collect();
    pages.sort();
    assert!(pages.len() >= 10, "{pages:?}");
    let broken: Vec<String> = pages.iter().flat_map(|p| broken_links(p)).collect();
    assert!(
        broken.is_empty(),
        "links that lead nowhere (a heading's anchor is its words in lower case, \
         without punctuation, spaces as `-`):\n{}",
        broken.join("\n")
    );
}

/// `f` of each item, in their order, with `count` at work at a time: each
/// worker takes the next item when it has finished one, as they take very
/// different times.
fn side_by_side<T: Sync, R: Send>(count: usize, items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let mut done: Vec<(usize, R)> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..items.len().min(count))
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(at) else {
                            return done;
                        };
                        done.push((at, f(item)));
                    }
                })
            })
            .collect();
        (workers.into_iter())
            .flat_map(|w| w.join().unwrap())
            .collect()
    });
    done.sort_by_key(|(at, _)| *at);
    done.into_iter().map(|(_, result)| result).collect()
}

/// What is wrong with one example file, if anything.
fn example_problem(file: &str) -> Option<String> {
    let text = std::fs::read_to_string(examples().join(file)).unwrap();
    doc_examples::example_problem(file, &text, &|args| stitchwort(args, None))
}

/// The example files to check, but for the project's: all of them, or those
/// that the chapters called `chapter` quote, or whose path contains
/// `example`, or both.
fn chosen_examples(chapter: Option<&str>, example: Option<&str>) -> Vec<String> {
    let mut files = example_files();
    files.retain(|f| !f.starts_with("project/"));
    assert!(files.len() >= 10, "{files:?}");
    if chapter.is_some() {
        let quoted: BTreeSet<String> = (chapters(chapter).iter())
            .flat_map(|path| {
                doc_examples::quoted(&std::fs::read_to_string(path).expect("a chapter"))
            })
            .collect();
        files.retain(|f| quoted.contains(f));
    }
    if let Some(part) = example {
        files.retain(|f| f.contains(part));
        assert!(
            !files.is_empty(),
            "STITCHWORT_GUIDE_EXAMPLE={part:?} matches no file in docs/guide/examples \
             (the project in `project/` has its own test), or none that the chapter in \
             STITCHWORT_GUIDE_CHAPTER quotes"
        );
    }
    files
}

#[test]
fn a_chapter_chooses_the_examples_it_quotes() {
    let all = chosen_examples(None, None);
    let some = chosen_examples(Some("04-"), None);
    assert!(!some.is_empty() && some.len() < all.len() / 2, "{some:?}");
    assert!(some.iter().all(|f| all.contains(f)), "{some:?}");
    let one = chosen_examples(Some("04-"), Some(&some[0]));
    assert!(one.contains(&some[0]), "{one:?}");
    // Every failing example is quoted by a chapter, as an `output`'s argument.
    let quoted = chosen_examples(Some(".md"), None);
    let failing = all.iter().filter(|f| f.starts_with("errors/"));
    assert!(
        failing.into_iter().all(|f| quoted.contains(f)),
        "{quoted:?}"
    );
}

#[test]
fn the_guide_examples_check_and_pass_their_tests() {
    let files = chosen_examples(chapter_filter().as_deref(), example_filter().as_deref());
    let problems: Vec<String> = (side_by_side(4, &files, |file| example_problem(file)))
        .into_iter()
        .flatten()
        .collect();
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn the_guide_project_checks_and_passes_its_tests() {
    let (passed, printed) = stitchwort(&["test", "--project", "project"], None);
    assert!(passed, "{printed}");
}

/// Every `.sw` file in `docs/tutorial/` checks and passes its tests.
#[test]
fn the_tutorials_check_and_pass_their_tests() {
    let folder = guide().join("../tutorial");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&folder)
        .expect("docs/tutorial")
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "sw"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no tutorials in {}", folder.display());
    let mut problems = Vec::new();
    for file in &files {
        let name = file.file_name().unwrap().to_string_lossy().into_owned();
        for command in ["check", "test"] {
            let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
                .args([command, &name, FRESH])
                .current_dir(&folder)
                .fresh_output();
            if !output.status.success() {
                problems.push(format!(
                    "docs/tutorial/{name}: `stitchwort {command}` failed:\n{}{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                ));
                break;
            }
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

/// What is wrong with one file of `docs/syntax-crib/`, if anything: it
/// checks (and passes its tests), or, with `-- expect-error: CODE` on its
/// first line, fails to check with that code.
fn crib_problem(file: &Path) -> Option<String> {
    let name = file.file_name().unwrap().to_string_lossy().into_owned();
    let path = file.to_string_lossy().into_owned();
    let text = std::fs::read_to_string(file).unwrap();
    let expected = text
        .lines()
        .next()
        .and_then(|l| l.strip_prefix("-- expect-error:"))
        .map(str::trim);
    let (checked, printed) = stitchwort(&["check", &path], None);
    match expected {
        Some(code) if checked => Some(format!(
            "syntax-crib/{name} should fail with {code}, but checks"
        )),
        Some(code) if !printed.contains(&format!("[{code}]")) => Some(format!(
            "syntax-crib/{name} should fail with {code}, but says:\n{printed}"
        )),
        Some(_) => None,
        None if !checked => Some(format!("syntax-crib/{name} should check:\n{printed}")),
        None if text.lines().any(|l| l.starts_with("test ")) => {
            let (passed, printed) = stitchwort(&["test", &path], None);
            (!passed).then(|| format!("syntax-crib/{name}: its tests should pass:\n{printed}"))
        }
        None => None,
    }
}

/// The crib at the top of `docs/syntax.md`: every file in `docs/syntax-crib/`
/// is right (`crib_problem`), and the crib links to each, and only to files
/// that exist.
#[test]
fn the_syntax_crib_examples_check_and_are_linked() {
    let docs = guide().join("..");
    let folder = docs.join("syntax-crib");
    let crib = std::fs::read_to_string(docs.join("syntax.md")).expect("docs/syntax.md");
    // The files that must be rejected live in `reject/`, which the formatter
    // skips (`DELIBERATELY_UNFORMATTED`), as some don't parse.
    let mut files: Vec<PathBuf> = [folder.clone(), folder.join("reject")]
        .iter()
        .flat_map(|dir| std::fs::read_dir(dir).expect("docs/syntax-crib"))
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "sw"))
        .collect();
    files.sort();
    assert!(files.len() >= 10, "{files:?}");
    let mut problems: Vec<String> = files
        .iter()
        .map(|f| {
            f.strip_prefix(&folder)
                .unwrap()
                .to_string_lossy()
                .into_owned()
        })
        .filter(|name| !crib.contains(&format!("syntax-crib/{name}")))
        .map(|name| format!("docs/syntax.md never links syntax-crib/{name}"))
        .collect();
    for part in crib.split("syntax-crib/").skip(1) {
        let name: String = part
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '.' | '/'))
            .collect();
        if name.ends_with(".sw") && !folder.join(&name).exists() {
            problems.push(format!("docs/syntax.md links missing syntax-crib/{name}"));
        }
    }
    // Two workers: each `check` loads the standard library afresh.
    problems.extend(std::thread::scope(|scope| {
        let handles: Vec<_> = files
            .chunks(files.len().div_ceil(2))
            .map(|chunk| {
                scope.spawn(move || {
                    chunk
                        .iter()
                        .filter_map(|f| crib_problem(f))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect::<Vec<_>>()
    }));
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
