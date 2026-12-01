//! `stitchwort explain CODE` and `explain --list [--json]`: the long-form
//! explanation of a diagnostic code (`E-…`, `W-…`, `L-…`).
//!
//! The codes that exist are listed in `docs/codes/codes.txt`; a test
//! (`tests/tools/codes.rs`) checks that against the source. An explanation
//! is the file `docs/codes/CODE.md`: a title line `# CODE: Title`, what the
//! code means, and optionally a `sw broken` and a `sw fixed` example, which
//! the same test checks. The files are embedded by `build.rs`.
//!
//! Exit status: 0 for a code that exists (explained or not) and for
//! `--list`; 1 for a code that doesn't exist, with the nearest ones.

use std::process::ExitCode;

include!(concat!(env!("OUT_DIR"), "/code_entries.rs"));

/// Every code that exists, one per line.
const CODES: &str = include_str!("../../../docs/codes/codes.txt");

fn codes() -> impl Iterator<Item = &'static str> {
    CODES.lines().map(str::trim).filter(|l| !l.is_empty())
}

fn entry(code: &str) -> Option<&'static str> {
    ENTRIES
        .iter()
        .find(|(c, _)| *c == code)
        .map(|(_, text)| *text)
}

/// The title of an entry: what follows `# CODE: ` on its first line.
fn title(code: &str, text: &str) -> String {
    let first = text.lines().next().unwrap_or_default();
    first
        .strip_prefix(&format!("# {code}:"))
        .unwrap_or(first)
        .trim()
        .to_string()
}

/// The edit distance between two strings.
fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let above = row[j + 1];
            row[j + 1] = (diagonal + usize::from(ca != *cb))
                .min(above + 1)
                .min(row[j] + 1);
            diagonal = above;
        }
    }
    row[b.len()]
}

/// Up to three existing codes nearest to `code`: containing it, or within a
/// few edits.
fn nearest(code: &str) -> Vec<&'static str> {
    let mut scored: Vec<(usize, &str)> = codes()
        .map(|c| {
            let d = distance(code, c);
            (if c.contains(code) { d.min(2) } else { d }, c)
        })
        .filter(|(d, _)| *d <= 6)
        .collect();
    scored.sort();
    scored.into_iter().take(3).map(|(_, c)| c).collect()
}

pub fn explain(code: Option<&str>, list: bool, json: bool) -> ExitCode {
    if list {
        return print_list(json);
    }
    let Some(code) = code else {
        eprintln!("error: give a code (`stitchwort explain E-PARSE`), or `--list`");
        return ExitCode::from(2);
    };
    let code = code.trim().to_uppercase();
    if let Some(text) = entry(&code) {
        print!("{text}");
        return ExitCode::SUCCESS;
    }
    if codes().any(|c| c == code) {
        println!("{code}: no explanation yet");
        return ExitCode::SUCCESS;
    }
    eprintln!("error: `{code}` is not a diagnostic code");
    let near = nearest(&code);
    if !near.is_empty() {
        eprintln!("nearest codes: {}", near.join(", "));
    }
    eprintln!("`stitchwort explain --list` lists them all");
    ExitCode::FAILURE
}

fn print_list(json: bool) -> ExitCode {
    let rows: Vec<(&str, Option<String>)> = codes()
        .map(|c| (c, entry(c).map(|text| title(c, text))))
        .collect();
    if json {
        let codes: Vec<serde_json::Value> = rows
            .iter()
            .map(|(code, title)| {
                serde_json::json!({
                    "code": code,
                    "title": title,
                    "explained": title.is_some(),
                })
            })
            .collect();
        let doc = serde_json::json!({ "version": 1, "codes": codes });
        println!("{}", serde_json::to_string_pretty(&doc).unwrap());
    } else {
        let width = rows.iter().map(|(c, _)| c.len()).max().unwrap_or(0);
        for (code, title) in rows {
            println!(
                "{code:width$}  {}",
                title.as_deref().unwrap_or("(no explanation yet)")
            );
        }
    }
    ExitCode::SUCCESS
}
