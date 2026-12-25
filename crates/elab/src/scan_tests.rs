//! Pins the rule that production code chooses paths by error kinds, not by
//! reading error codes or message text (docs/proposals/error-kinds.md §5.2,
//! stage 5; SW-1976, SW-7189). A decision on a code string (`e.code ==
//! "E-ABILITY"`) or on message/label/note text (`.message.contains(...)`,
//! `message == ...`, `.notes.contains(...)`), and any hand-built
//! `"E-RESOURCE"` literal (which has no `Kind::Resource`), fails this scan,
//! naming the file and line.
//!
//! Message-shaping readers keyed on public codes stay (§2.2, D2772). The
//! allowlist below records every known site with a reason, including the
//! stage 3 leftovers that should read a kind; remove an entry when its site
//! is fixed or changed.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

/// Codes whose diagnostics carry a kind other than `Kind::Other`
/// (`crates/syntax/src/diagnostic.rs`).
const KIND_CODES: &[&str] = &[
    "E-RESOURCE",
    "E-CANNOT-INFER",
    "E-ABILITY",
    "E-PARTIAL",
    "E-NOT-A-CONSTRUCTOR",
    "E-AUTO-NONE",
    "E-INSTANCE-NONE",
    "E-UNKNOWN-NAME",
    "E-REWRITE-PREMISE",
    "E-REWRITE-BUDGET",
    "E-INSTANCE-BUDGET",
    "E-CASES-BUDGET",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rule {
    /// A kind-bearing code literal outside an error maker.
    Code,
    /// A read of message, label or note text.
    Text,
    /// A hand-built `"E-RESOURCE"` literal.
    Resource,
}

impl Rule {
    fn describe(self) -> &'static str {
        match self {
            Rule::Code => "code decision on a code that has a kind",
            Rule::Text => "decision on message text",
            Rule::Resource => "hand-built \"E-RESOURCE\" (use Diagnostic::resource)",
        }
    }

    fn name(self) -> &'static str {
        match self {
            Rule::Code => "code",
            Rule::Text => "text",
            Rule::Resource => "resource",
        }
    }
}

struct Finding {
    file: String,
    line: usize,
    rule: Rule,
    text: String,
}

struct Allowed {
    file: &'static str,
    rule: Rule,
    /// A substring of the offending line; `""` allows any line in the file
    /// for this rule (up to `count`).
    needle: &'static str,
    count: usize,
    reason: &'static str,
}

const ALLOWED: &[Allowed] = &[
    // ---- Code-string decisions on kind-bearing codes: shaping or reports ----
    Allowed {
        file: "crates/elab/src/arrow_bind.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "pure_rest_note: shaping note keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/check/apply.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "shaping notes/messages/reported error keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/check/checking.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "shaping notes/messages/reported error keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/check/compare.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "shaping notes/messages/reported error keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/check/infer.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "shaping notes/messages/reported error keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/cost.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "shaping notes for cost errors keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/decide_match.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "records the undecided arm detail for wording; shaping",
    },
    Allowed {
        file: "crates/elab/src/defaults.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "helper_error notes: ErrorFrame shaping keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/derive.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "shapes the derive failure's reason text on E-INSTANCE-NONE",
    },
    Allowed {
        file: "crates/elab/src/derive_finite.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "shapes the derive failure's reason text on E-INSTANCE-NONE",
    },
    Allowed {
        file: "crates/elab/src/derive_show.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "shapes the derive failure's reason text on E-INSTANCE-NONE",
    },
    Allowed {
        file: "crates/elab/src/effects.rs",
        rule: Rule::Code,
        needle: "",
        count: 3,
        reason: "shapes ability-error messages and notes keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/if_line.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "shaping step notes keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/lib.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "words the repeated-name E-INSTANCE-NONE; shaping message",
    },
    Allowed {
        file: "crates/elab/src/logic.rs",
        rule: Rule::Code,
        needle: "e.notes.is_empty()",
        count: 1,
        reason: "shapes the not-a-Bool message and notes; keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/module.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "named constant UNKNOWN_NAME for report filters keyed on public code (stage 4, §2.2)",
    },
    Allowed {
        file: "crates/elab/src/numbers.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "shaping notes on E-INSTANCE-NONE keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/records.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "ArgumentHint adds a note; shaping keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/retries.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "counts retry statistics; no path choice",
    },
    Allowed {
        file: "crates/elab/src/rewrite.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "at-keyword note keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/rewrite/as_written.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "W-REWRITE-UNCONFIRMED wording; shaping (stage 6a removes the code)",
    },
    Allowed {
        file: "crates/elab/src/scope.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "did-you-mean note keyed on public code (§2.2)",
    },
    Allowed {
        file: "crates/elab/src/set_operators.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "no_instance_note: shaping note keyed on public code (§2.2)",
    },
    // ---- Code-string decisions kept on E-AUTO-NONE only ----
    Allowed {
        file: "crates/elab/src/auto.rs",
        rule: Rule::Code,
        needle: "matches!(&found",
        count: 1,
        reason: "E-AUTO-NONE only: Kind::NoInstance also covers E-INSTANCE-NONE",
    },
    Allowed {
        file: "crates/elab/src/logic.rs",
        rule: Rule::Code,
        needle: "not_bool.kind == stitchwort_syntax::Kind::NoInstance",
        count: 1,
        reason: "E-AUTO-NONE only: Kind::NoInstance also covers E-INSTANCE-NONE",
    },
    Allowed {
        file: "crates/elab/src/logic.rs",
        rule: Rule::Code,
        needle: "if e.code == \"E-AUTO-NONE\"",
        count: 1,
        reason: "E-AUTO-NONE only: Kind::NoInstance also covers E-INSTANCE-NONE",
    },
    Allowed {
        file: "crates/elab/src/lift.rs",
        rule: Rule::Code,
        needle: "",
        count: 1,
        reason: "offers `match reify` for a `cases` that failed; shaping note keyed on public code (§2.2)",
    },
    // ---- Message/label/note text reads: shaping, de-duplication, rewording ----
    Allowed {
        file: "crates/cli/src/main.rs",
        rule: Rule::Text,
        needle: "Broken pipe",
        count: 1,
        reason: "reads a Rust panic's message, which has no kind: the output's reader left",
    },
    Allowed {
        file: "crates/cli/src/oracle_cmd.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "compares an error with those from before an edit: the same error, whatever it says",
    },
    Allowed {
        file: "crates/cli/src/sweep_cmd.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "compares an error with those from before an edit: the same error, whatever it says",
    },
    Allowed {
        file: "crates/driver/src/hint_quote.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "shapes the rewrite suggestion's wording (Result vs Option)",
    },
    Allowed {
        file: "crates/elab/src/arm_display.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "avoids adding the note twice; shaping",
    },
    Allowed {
        file: "crates/elab/src/arrow_bind.rs",
        rule: Rule::Text,
        needle: "",
        count: 2,
        reason: "note wording and de-duplication; shaping",
    },
    Allowed {
        file: "crates/elab/src/auto.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "reporting: prefers the deeper retry error when the message differs (SW-7015)",
    },
    Allowed {
        file: "crates/elab/src/check/compare.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "note de-duplication; shaping",
    },
    Allowed {
        file: "crates/elab/src/check/infer.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "note de-duplication; shaping",
    },
    Allowed {
        file: "crates/elab/src/check/messages.rs",
        rule: Rule::Text,
        needle: "",
        count: 3,
        reason: "note de-duplication, and the two sides of a mismatch read back for its notes; shaping",
    },
    Allowed {
        file: "crates/elab/src/cost.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "de-dups W-COST-UNBOUNDED warnings by message; reporting",
    },
    Allowed {
        file: "crates/elab/src/effects.rs",
        rule: Rule::Text,
        needle: "",
        count: 4,
        reason: "rewords an ability error from the name in it, and removes a generic note by text; shaping",
    },
    Allowed {
        file: "crates/elab/src/families.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "drops W-UNREACHABLE by message when held; reporting",
    },
    Allowed {
        file: "crates/elab/src/goals.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "replaces an earlier alternative note; shaping",
    },
    Allowed {
        file: "crates/elab/src/if_line.rs",
        rule: Rule::Text,
        needle: "",
        count: 3,
        reason: "shaping/de-duplicating step and unit notes",
    },
    Allowed {
        file: "crates/elab/src/lib.rs",
        rule: Rule::Text,
        needle: "",
        count: 4,
        reason: "de-dups/folds errors by message and places an alternative note; reporting",
    },
    Allowed {
        file: "crates/elab/src/lift.rs",
        rule: Rule::Text,
        needle: "",
        count: 12,
        reason: "reads message/label/note text to reword lifted names in place (§2.2), and avoids adding a note twice",
    },
    Allowed {
        file: "crates/elab/src/lint.rs",
        rule: Rule::Text,
        needle: "",
        count: 2,
        reason: "shapes lint fix suggestions from message and label text",
    },
    Allowed {
        file: "crates/elab/src/matching.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "avoids repeating the named-match note; shaping",
    },
    Allowed {
        file: "crates/elab/src/module.rs",
        rule: Rule::Text,
        needle: "",
        count: 3,
        reason: "note de-duplication and placement; shaping",
    },
    Allowed {
        file: "crates/elab/src/rows.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "avoids adding NOTE twice; shaping",
    },
    Allowed {
        file: "crates/elab/src/saturate.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "avoids adding the note twice; shaping",
    },
    Allowed {
        file: "crates/elab/src/subset.rs",
        rule: Rule::Text,
        needle: "",
        count: 1,
        reason: "avoids adding NOTE twice; shaping",
    },
    // ---- Hand-built E-RESOURCE literals (SW-7189) ----
    Allowed {
        file: "crates/syntax/src/diagnostic.rs",
        rule: Rule::Resource,
        needle: "",
        count: 1,
        reason: "Diagnostic::resource is the one constructor that pairs E-RESOURCE with Kind::Resource",
    },
    Allowed {
        file: "crates/cli/src/main.rs",
        rule: Rule::Resource,
        needle: "",
        count: 1,
        reason: "Node.js out-of-resources exit: the error is only reported and exits, no path choice",
    },
];

fn char_lit_len(cs: &[char], i: usize) -> Option<usize> {
    if cs.get(i) != Some(&'\'') {
        return None;
    }
    let n = cs.len();
    if i + 2 < n && cs[i + 1] != '\\' && cs[i + 2] == '\'' {
        return Some(3);
    }
    if i + 1 < n && cs[i + 1] == '\\' {
        let mut j = i + 2;
        while j < n && j < i + 14 {
            if cs[j] == '\'' {
                return Some(j - i + 1);
            }
            j += 1;
        }
    }
    None
}

/// `line` with a `//` comment removed (strings and char literals kept).
fn strip_comment(line: &str) -> String {
    let cs: Vec<char> = line.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < cs.len() {
        let c = cs[i];
        if c == '"' {
            out.push(c);
            i += 1;
            while i < cs.len() {
                let d = cs[i];
                out.push(d);
                i += 1;
                if d == '\\' && i < cs.len() {
                    out.push(cs[i]);
                    i += 1;
                } else if d == '"' {
                    break;
                }
            }
            continue;
        }
        if c == '\''
            && let Some(n) = char_lit_len(&cs, i)
        {
            out.extend(&cs[i..i + n]);
            i += n;
            continue;
        }
        if c == '/' && i + 1 < cs.len() && cs[i + 1] == '/' {
            break;
        }
        out.push(c);
        i += 1;
    }
    out
}

fn brace_delta(code: &str) -> i32 {
    let cs: Vec<char> = code.chars().collect();
    let mut delta = 0;
    let mut i = 0;
    while i < cs.len() {
        let c = cs[i];
        if c == '"' {
            i += 1;
            while i < cs.len() {
                if cs[i] == '\\' {
                    i += 2;
                    continue;
                }
                if cs[i] == '"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if c == '\'' {
            if let Some(n) = char_lit_len(&cs, i) {
                i += n;
                continue;
            }
            i += 1;
            continue;
        }
        if c == '/' && i + 1 < cs.len() && cs[i + 1] == '/' {
            break;
        }
        if c == '{' {
            delta += 1;
        } else if c == '}' {
            delta -= 1;
        }
        i += 1;
    }
    delta
}

fn is_mod_line(t: &str) -> bool {
    t.starts_with("mod ") || t.contains(" mod ")
}

/// Whether `line` goes on with the expression of the line before it, as
/// rustfmt breaks a method chain or a comparison.
fn continues_expression(line: &str) -> bool {
    ["==", "!="].iter().any(|op| line.starts_with(op))
        || (line.strip_prefix('.')).is_some_and(|rest| !rest.starts_with('.'))
}

/// Whether `code`, a line or a chain of lines joined, decides on message or
/// note text.
fn reads_message_text(code: &str) -> bool {
    for pat in [
        "message.contains(",
        "message.starts_with(",
        "message.ends_with(",
        "message.strip_prefix(",
        "message.strip_suffix(",
        "message.trim_start_matches(",
        "message.find(",
        "message ==",
        "message !=",
        "message==",
        "message!=",
    ] {
        if code.contains(pat) {
            return true;
        }
    }
    if let Some(pos) = code.find(".notes") {
        let rest = &code[pos..];
        for pat in [
            "contains(",
            "starts_with(",
            "ends_with(",
            "==",
            "!=",
            ".find(",
        ] {
            if rest.contains(pat) {
                return true;
            }
        }
    }
    false
}

fn scan_file(root: &Path, path: &Path, findings: &mut Vec<Finding>) {
    let rel = path
        .strip_prefix(root)
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/");
    scan_source(&rel, &fs::read_to_string(path).unwrap(), findings);
}

fn scan_source(rel: &str, source: &str, findings: &mut Vec<Finding>) {
    let check_code_text = rel.starts_with("crates/elab/src/")
        || rel.starts_with("crates/core/src/")
        || rel.starts_with("crates/driver/src/")
        || rel.starts_with("crates/cli/src/");
    let mut skipping = false;
    let mut depth = 0i32;
    let mut pending_cfg = false;
    let mut prev = String::new();
    // The expression so far, its lines joined, and whether it was reported.
    let mut chain = String::new();
    let mut reported = false;
    for (idx, raw) in source.lines().enumerate() {
        let stripped = strip_comment(raw);
        let trimmed_raw = raw.trim();
        let stripped_trim = stripped.trim();
        if skipping {
            depth += brace_delta(&stripped);
            if depth <= 0 {
                skipping = false;
            }
            continue;
        }
        if pending_cfg {
            if stripped_trim.is_empty()
                || trimmed_raw.starts_with("//")
                || stripped_trim.starts_with("#[")
            {
                continue;
            }
            if is_mod_line(stripped_trim) && stripped_trim.contains('{') {
                pending_cfg = false;
                depth = brace_delta(&stripped);
                if depth > 0 {
                    skipping = true;
                }
                continue;
            }
            if is_mod_line(stripped_trim) && stripped_trim.contains(';') {
                pending_cfg = false;
                continue;
            }
            pending_cfg = false;
        }
        if stripped_trim == "#[cfg(test)]" {
            pending_cfg = true;
            continue;
        }
        if stripped_trim.is_empty() || trimmed_raw.starts_with("//") {
            continue;
        }
        let line_no = idx + 1;
        if check_code_text {
            let codes: Vec<&str> = KIND_CODES
                .iter()
                .copied()
                .filter(|c| stripped.contains(&format!("\"{c}\"")))
                .collect();
            if !codes.is_empty() {
                let maker = stripped.contains("error(\"E-") || prev.trim_end().ends_with("error(");
                if !maker {
                    findings.push(Finding {
                        file: rel.to_string(),
                        line: line_no,
                        rule: Rule::Code,
                        text: stripped_trim.to_string(),
                    });
                }
            }
            if continues_expression(stripped_trim) {
                chain.push_str(stripped_trim);
            } else {
                chain = stripped_trim.to_string();
                reported = false;
            }
            if !reported && reads_message_text(&chain) {
                reported = true;
                findings.push(Finding {
                    file: rel.to_string(),
                    line: line_no,
                    rule: Rule::Text,
                    text: stripped_trim.to_string(),
                });
            }
        }
        if stripped.contains("\"E-RESOURCE\"") {
            findings.push(Finding {
                file: rel.to_string(),
                line: line_no,
                rule: Rule::Resource,
                text: stripped_trim.to_string(),
            });
        }
        prev = stripped.trim_end().to_string();
    }
}

fn collect_rs(dir: &Path, out: &mut BTreeSet<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            collect_rs(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.insert(path);
        }
    }
}

fn is_test_file(rel: &str) -> bool {
    let name = rel.rsplit('/').next().unwrap_or(rel);
    name == "tests.rs" || name.ends_with("_tests.rs") || rel.split('/').any(|part| part == "tests")
}

fn workspace_root() -> PathBuf {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest.parent().unwrap().parent().unwrap().to_path_buf()
}

/// The uses in `source` of the set of open definitions
/// (`Machine::transparent`) other than handing it straight to one of
/// `MetaStore`'s methods that change it: naming the field for anything else,
/// its type, or `Machine`'s fields in a pattern.
fn uses_of_the_open_set(source: &str) -> Vec<String> {
    let code: String = (source.lines())
        .map(strip_comment)
        .collect::<String>()
        .split_whitespace()
        .collect();
    let in_name = |c: char| c.is_alphanumeric() || c == '_';
    let mut found = Vec::new();
    for (at, name) in code.match_indices(".transparent") {
        let after = code[at + name.len()..].chars().next();
        if after.is_some_and(in_name) {
            continue;
        }
        let before = code[..at].trim_end_matches(|c| in_name(c) || c == '.');
        let handed = ["open_only(&", "open_also(&", "forget_opened_from(&"];
        if after != Some(',') || !handed.iter().any(|m| before.ends_with(m)) {
            found.push(code[before.len()..at + name.len()].to_string());
        }
    }
    for (at, name) in code.match_indices("Machine{") {
        let fields = code[at + name.len()..].split('}').next().unwrap_or("");
        if fields.split(',').any(|f| f.starts_with("transparent")) {
            found.push(format!("{name}{fields}}}"));
        }
    }
    found.extend((code.contains("Transparency")).then(|| "Transparency".to_string()));
    found
}

/// Which opaque definitions are open is changed only by `MetaStore`'s
/// methods (`open_only`, `open_also`, `forget_opened_from`), which raise the
/// metavariable epoch with it: a kept unfolding or read-back of a solution
/// may have seen other bodies (SW-7623).
#[test]
fn definitions_are_opened_only_through_the_metavariable_store() {
    for (uses, source) in [
        (0, "store.open_only(&self.kernel.machine.transparent, set)"),
        (0, "(e.store)\n  .open_also(&g.machine.transparent, id)"),
        (0, "def.transparent_tree // machine.transparent.set(set)"),
        (0, "struct TestMachine { program: Program }"),
        (1, "g.machine.transparent.set(set)"),
        (1, "g.machine\n    .transparent\n    .insert(id)"),
        (1, "let open = &g.machine.transparent; open.set(set)"),
        (1, "let open = g.machine.transparent.clone();"),
        (2, "Transparency::set(&g.machine.transparent, set)"),
        (1, "let Machine { transparent, .. } = &g.machine;"),
    ] {
        let found = uses_of_the_open_set(source);
        assert_eq!(found.len(), uses, "{source}: {found:?}");
    }
    let root = workspace_root();
    let mut files = BTreeSet::new();
    for dir in ["elab", "driver", "cli", "lsp"] {
        collect_rs(&root.join("crates").join(dir).join("src"), &mut files);
    }
    let mut found = Vec::new();
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap().to_string_lossy();
        // `metas.rs` has the methods.
        if is_test_file(&rel)
            || rel.ends_with("scan_tests.rs")
            || rel.ends_with("elab/src/state/metas.rs")
        {
            continue;
        }
        let uses = uses_of_the_open_set(&fs::read_to_string(path).unwrap());
        found.extend(uses.into_iter().map(|u| format!("{rel}: {u}")));
    }
    assert!(found.is_empty(), "use `MetaStore::open_only`: {found:?}");
}

/// A read of a message is found however rustfmt breaks it over lines, and
/// once each.
#[test]
fn a_text_decision_over_several_lines_is_found() {
    for (found, source) in [
        (1, "d.message.starts_with(\"no\")"),
        (1, "d\n    .message\n    .starts_with(\"no\")"),
        (
            1,
            "d.message\n    // why\n    .contains(\"no\")\n    .then(f)",
        ),
        (1, "d.message\n    == other"),
        (2, "d.message == a\n    || d.message == b"),
        (0, "d.message\n    .clone();\nnames\n    .contains(&x)"),
        (0, "let message = d.message;\nxs.contains(&x)"),
    ] {
        let mut findings = Vec::new();
        scan_source("crates/driver/src/a.rs", source, &mut findings);
        assert_eq!(findings.len(), found, "{source}");
    }
}

#[test]
fn no_code_or_message_text_decisions() {
    let root = workspace_root();
    let mut files = BTreeSet::new();
    for crate_dir in fs::read_dir(root.join("crates")).unwrap() {
        let src = crate_dir.unwrap().path().join("src");
        if src.is_dir() {
            collect_rs(&src, &mut files);
        }
    }
    let mut findings = Vec::new();
    for path in &files {
        let rel = path
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        if is_test_file(&rel) {
            continue;
        }
        scan_file(&root, path, &mut findings);
    }

    let mut used = vec![0usize; ALLOWED.len()];
    let mut problems = Vec::new();
    for f in &findings {
        let matched = ALLOWED
            .iter()
            .enumerate()
            .find(|(i, a)| {
                a.file == f.file
                    && a.rule == f.rule
                    && f.text.contains(a.needle)
                    && used[*i] < a.count
            })
            .map(|(i, _)| i);
        match matched {
            Some(i) => used[i] += 1,
            None => problems.push(format!(
                "{}:{}: {} — {}",
                f.file,
                f.line,
                f.rule.describe(),
                f.text
            )),
        }
    }
    for (i, a) in ALLOWED.iter().enumerate() {
        if used[i] != a.count {
            problems.push(format!(
                "stale allowlist entry: {} ({}) expected {} hit(s), matched {} — {}",
                a.file,
                a.rule.name(),
                a.count,
                used[i],
                a.reason
            ));
        }
    }
    assert!(
        problems.is_empty(),
        "source scan found forbidden code/message-text decisions ({} problem(s)):\n{}",
        problems.len(),
        problems.join("\n")
    );
}
