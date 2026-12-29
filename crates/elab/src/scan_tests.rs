//! Pins the rule that production code chooses paths by error kinds, not by
//! reading error codes or message text (docs/proposals/error-kinds.md §5.2,
//! stage 5; SW-1976, SW-7189). A decision on a code string (`e.code ==
//! "E-ABILITY"`) or on message/label/note text (`.message.contains(...)`,
//! `message == ...`, `.notes.contains(...)`), and any hand-built
//! `"E-RESOURCE"` literal (which has no `Kind::Resource`), fails this scan,
//! naming the file and line. So does a choice by any other error's code,
//! which has no kind yet (`E-TYPE-MISMATCH`, `E-REFL`; SW-8345): give the
//! error a kind and read that. A warning's or a hint's code is what it is,
//! and is not looked at.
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
    /// A choice by an error's code, whatever the code
    /// ([`decides_on_a_code`]).
    AnyCode,
    /// A read of message, label or note text.
    Text,
    /// A hand-built `"E-RESOURCE"` literal.
    Resource,
}

impl Rule {
    fn describe(self) -> &'static str {
        match self {
            Rule::Code => "code decision on a code that has a kind",
            Rule::AnyCode => "decision on an error's code (give the error a kind, and read that)",
            Rule::Text => "decision on message text",
            Rule::Resource => "hand-built \"E-RESOURCE\" (use Diagnostic::resource)",
        }
    }

    fn name(self) -> &'static str {
        match self {
            Rule::Code => "code",
            Rule::AnyCode => "any code",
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
    Allowed {
        file: "crates/lsp/src/lib.rs",
        rule: Rule::Text,
        needle: "*first != d.message",
        count: 1,
        reason: "avoids saying the message twice; shaping",
    },
    Allowed {
        file: "crates/driver/src/at.rs",
        rule: Rule::Text,
        needle: "*first != d.message",
        count: 1,
        reason: "avoids saying the message twice; shaping",
    },
];

/// The choices by an error's code ([`Rule::AnyCode`]) that stand: the file,
/// a part of the line as in [`Allowed::needle`], how many, and why. Most add
/// a note, word the error, or say which errors are shown. A reason that
/// starts with `CHOOSES` is of one that picks what is tried next, and is to
/// read a kind once its code has one (SW-8345).
#[rustfmt::skip]
const CODE_CHOICES: &[(&str, &str, usize, &str)] = &[
    ("cli/src/breaks_cmd.rs", "", 1, "report: whether an edit gave any error, from codes kept as text"),
    ("cli/src/main.rs", "E-NO-MAIN", 1, "report: why `trust` lists nothing for a file with no `main`"),
    ("cli/src/main.rs", "E-INTERNAL", 2, "report: the exit status, or a count, of the compiler's own bugs"),
    ("driver/src/hint_quote.rs", "", 2, "words a hint's note, by which hint it is"),
    ("driver/src/lint_fix.rs", "E-STD", 2, "CHOOSES: a library that no longer loads has the fixes tried again by halves"),
    ("driver/src/live/trial.rs", "", 1, "report: leaves out what only repeats another error"),
    ("driver/src/project.rs", "", 3, "report: which errors are shown, and which first"),
    ("driver/src/run.rs", "", 1, "CHOOSES: an unfinished declaration ends the search for a way to call"),
    ("driver/src/search.rs", "", 1, "CHOOSES: a clash of imports leaves one of them out, and the search goes on"),
    ("driver/src/underline.rs", "", 1, "report: how far a termination error's labels reach"),
    ("lsp/src/lib.rs", "", 2, "a file that doesn't parse keeps its last answers; the code is the parser's own mark"),
    ("elab/src/arm_display.rs", "", 1, "report: an open goal is shown for each case of an arm"),
    ("elab/src/arrow_bind.rs", "", 1, "adds a note"),
    ("elab/src/autobind.rs", "", 1, "adds a note"),
    ("elab/src/calc.rs", "", 2, "words the step's error"),
    ("elab/src/cases.rs", "|| e.cases_failure().is_some()", 1, "report: which of two errors is given"),
    ("elab/src/cases.rs", "", 1, "adds a note"),
    ("elab/src/check/apply.rs", "E-WALK", 1, "CHOOSES: an argument put off isn't checked again, but a walk that waits is"),
    ("elab/src/check/apply.rs", "", 8, "adds a note, or words the error"),
    ("elab/src/check/checking.rs", "Err(error) if error.code", 1, "CHOOSES: a spread of another type is tried as a list by its instance"),
    ("elab/src/check/checking.rs", "", 5, "adds a note, or which of two errors is given"),
    ("elab/src/check/compare.rs", "", 2, "adds notes, or which of two errors is given"),
    ("elab/src/check/infer.rs", "", 2, "adds a note"),
    ("elab/src/check/transport.rs", "", 1, "CHOOSES: any error but the rounds' own means the proofs can't be carried"),
    ("elab/src/cost.rs", "", 1, "adds a note"),
    ("elab/src/decreasing.rs", "", 2, "adds a note, or words the error once"),
    ("elab/src/defaults.rs", "", 4, "adds a note"),
    ("elab/src/derive.rs", "E-FAILED-DEPENDENCY", 1, "CHOOSES: a use of the instance waits for the failed one"),
    ("elab/src/derive.rs", "", 1, "words the refusal of a type named `Std`"),
    ("elab/src/derive_finite.rs", "", 1, "CHOOSES: a use of the instance waits for the failed one"),
    ("elab/src/derive_show.rs", "", 1, "CHOOSES: a use of the instance waits for the failed one"),
    ("elab/src/dot.rs", "", 4, "CHOOSES: a field not found is looked for in what the fact reads as; `flipped` of a `rewrite` with no goal"),
    ("elab/src/failed_part.rs", "", 1, "CHOOSES: an open goal elsewhere isn't this part's failure"),
    ("elab/src/further.rs", "", 1, "CHOOSES: a declaration left with an open goal isn't checked a second time"),
    ("elab/src/goals.rs", "", 1, "adds a note"),
    ("elab/src/induct_match.rs", "", 3, "adds a note"),
    ("elab/src/known_arms.rs", "", 1, "CHOOSES: an open goal isn't kept as an arm's failure"),
    ("elab/src/lib.rs", "&& e.code != goals::UNFINISHED => e,", 4, "CHOOSES: an open goal isn't tried another way"),
    ("elab/src/lib.rs", "again.code != goals::UNFINISHED =>", 1, "CHOOSES: an open goal in a second try is the answer"),
    ("elab/src/lib.rs", "(undo::fatal(e) || e.code == goals::UNFINISHED)", 1, "CHOOSES: an open goal isn't tried another way"),
    ("elab/src/lib.rs", "if d.code == goals::UNFINISHED {", 1, "CHOOSES: a test of something unfinished is still a test"),
    ("elab/src/lib.rs", "", 7, "report: names what is unfinished, adds a note, or which of two errors is given"),
    ("elab/src/library.rs", "", 2, "words the library's own error"),
    ("elab/src/lift.rs", "", 3, "adds a note, or names a helper as written"),
    ("elab/src/lint.rs", "", 1, "words a hint's fix, by which hint it is"),
    ("elab/src/local.rs", "", 1, "report: an open goal isn't told as an earlier error"),
    ("elab/src/matching.rs", "Err(e) if e.code == \"E-MATCH-MOTIVE\"", 2, "CHOOSES: a match whose type doesn't check is tried with its proofs taken along"),
    ("elab/src/matching.rs", "again.code != \"E-MATCH-MOTIVE\"", 1, "report: whether naming the equation is worth a note"),
    ("elab/src/matching.rs", "", 1, "words the missing cases"),
    ("elab/src/membership.rs", "", 1, "adds a note"),
    ("elab/src/missing.rs", "", 1, "report: puts errors that list missing cases together"),
    ("elab/src/module.rs", "", 14, "report: which errors of a module are shown, and what they are put down to"),
    ("elab/src/named.rs", "", 1, "adds notes"),
    ("elab/src/new_types.rs", "", 1, "adds a note"),
    ("elab/src/numbers.rs", "why.code == \"E-FAILED-DEPENDENCY\"", 1, "CHOOSES: an operator waits for an instance that failed"),
    ("elab/src/numbers.rs", "if e.code == \"E-TYPE-MISMATCH\"", 1, "CHOOSES: a number that doesn't fit its group is put off"),
    ("elab/src/numbers.rs", "", 5, "adds a note, or words the error"),
    ("elab/src/progress.rs", "", 2, "report: which errors are shown early, as driver/src/project.rs shows them at the end"),
    ("elab/src/quot.rs", "", 1, "words the refusal"),
    ("elab/src/records.rs", "", 3, "adds a note, or words the error"),
    ("elab/src/rewrite.rs", "Err(e) if e.code == \"E-REWRITE-NOTHING\" && refined_by_guard", 2, "CHOOSES: a rule with nothing to rewrite is skipped where a guard did it"),
    ("elab/src/rewrite.rs", "\"E-REWRITE-MOTIVE\" => e,", 1, "CHOOSES: a rewrite whose type doesn't check is tried another way"),
    ("elab/src/rewrite.rs", "return Err(d)", 1, "CHOOSES: a type that doesn't check ends the tries"),
    ("elab/src/rewrite.rs", "", 6, "adds a note, words the error, or writes the trace"),
    ("elab/src/rewrite/as_written.rs", "", 2, "words the warning"),
    ("elab/src/rewrite/repeatedly.rs", "DOES_NOT_APPLY", 1, "CHOOSES: a rule that doesn't apply is skipped"),
    ("elab/src/rewrite/repeatedly.rs", "E-NO-EQUATION", 1, "CHOOSES: an arm with no equation is skipped"),
    ("elab/src/rewrite/repeatedly.rs", "", 5, "adds a note, or words the error"),
    ("elab/src/saturate.rs", "", 1, "adds a note"),
    ("elab/src/search.rs", "", 1, "adds a note"),
    ("elab/src/state/attempt.rs", "", 1, "a list of warnings' codes, not errors'"),
    ("elab/src/subset.rs", "", 1, "words the error"),
    ("elab/src/type_arguments.rs", "", 1, "words the error"),
    ("elab/src/walk/mod.rs", "", 1, "report: a walk's own error is given as it is"),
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
    // The same the other way round: `*first != d.message`.
    let compared_with_a_message = ["==", "!="].iter().any(|op| {
        sides_of(code, op).any(|(_, right)| path_at_the_start(right).ends_with(".message"))
    });
    if compared_with_a_message {
        return true;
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

/// What stands before and after each `op` in `code`.
fn sides_of<'c>(code: &'c str, op: &'static str) -> impl Iterator<Item = (&'c str, &'c str)> {
    (code.match_indices(op)).map(move |(at, _)| (&code[..at], &code[at + op.len()..]))
}

fn in_a_path(c: char) -> bool {
    c.is_alphanumeric() || "_.:".contains(c)
}

/// The path `code` starts with: `d.code` of `&d.code && …`.
fn path_at_the_start(code: &str) -> &str {
    let code = code.trim_start().trim_start_matches("Some(");
    let code = code.trim_start_matches(['&', '*', '(']);
    let end = code.find(|c| !in_a_path(c));
    &code[..end.unwrap_or(code.len())]
}

/// The path `code` ends with, `d.code` of `… && d.code`, or the literal.
fn path_at_the_end(code: &str) -> &str {
    let code = code.trim_end().trim_end_matches(')');
    if let Some(before) = code.strip_suffix('"') {
        return &code[before.rfind('"').unwrap_or(0)..];
    }
    let start = code.rfind(|c| !in_a_path(c));
    &code[start.map_or(0, |at| at + 1)..]
}

/// Whether what `code` starts with, which a diagnostic's code is compared
/// with, is an error's code: a literal, or a constant not in `not_errors`.
/// Another diagnostic's code isn't (that two are the same is no reading of
/// a word), nor is a warning's or a hint's, which carry no kind.
fn is_an_errors_code(code: &str, not_errors: &BTreeSet<String>) -> bool {
    let code = code.trim_start().trim_start_matches("Some(");
    if let Some(literal) = code.strip_prefix('"') {
        return literal.starts_with("E-");
    }
    let path = path_at_the_start(code);
    let name = path.rsplit([':', '.']).next().unwrap_or(path);
    let constant = name.starts_with(|c: char| c.is_ascii_uppercase())
        && !name.contains(|c: char| c.is_ascii_lowercase());
    constant && !not_errors.contains(name)
}

/// Whether `code`, a line or a chain of lines joined, chooses by the code of
/// an error: compares a `.code`, looks for it in a list, matches on it, or
/// has a literal code in a pattern. A code that is only made or passed on
/// (`error("E-X", …)`, `code: "E-X"`) doesn't count.
fn decides_on_a_code(code: &str, not_errors: &BTreeSet<String>) -> bool {
    let an_error = |s: &str| is_an_errors_code(s, not_errors);
    let sides = |op: &'static str| sides_of(code, op);
    let compared = ["==", "!="].iter().flat_map(|op| sides(op)).any(|(l, r)| {
        (path_at_the_end(l).ends_with(".code") && an_error(r))
            || (path_at_the_start(r).ends_with(".code") && an_error(path_at_the_end(l)))
    });
    let searched = [
        ".contains(",
        ".starts_with(",
        ".ends_with(",
        ".strip_prefix(",
    ]
    .iter()
    .flat_map(|call| sides(call))
    .any(|(l, r)| {
        let list = l.ends_with(']') || an_error(path_at_the_end(l));
        (l.ends_with(".code") && an_error(r)) || (path_at_the_start(r).ends_with(".code") && list)
    });
    let tested = sides("matches!(").any(|(_, r)| {
        r.split_once(".code,")
            .is_some_and(|(scrutinee, pattern)| !scrutinee.contains(',') && an_error(pattern))
    });
    let matched = sides("match ").any(|(_, r)| {
        let scrutinee = r.split('{').next().unwrap_or(r);
        // Not `status.code()`, a method.
        sides_of(scrutinee, ".code").any(|(_, r)| r.is_empty() || r.starts_with([',', ')', ' ']))
    });
    // A literal in a pattern: `("E-X", Some(why)) =>`, `"E-X" | "E-Y" if … =>`,
    // `let (Some(x), "E-X") = …`.
    let in_a_pattern = sides("\"E-").any(|(before, after)| {
        let Some((_, after)) = after.split_once('"') else {
            return false;
        };
        let (before, after) = (before.trim(), after.trim_start());
        let first = before.trim_end_matches(['(', '|', ' ']);
        let opens = first.is_empty() || first == "Some" || first.ends_with('"');
        let goes_on = ["=>", "|", "if ", ") =>"]
            .iter()
            .any(|s| after.starts_with(s));
        let in_a_tuple = before.ends_with('(') && after.starts_with(',') && after.contains("=>");
        (opens && (goes_on || in_a_tuple))
            || (before.contains("let (") && after.starts_with(") = "))
    });
    compared || searched || tested || matched || in_a_pattern
}

/// The constants of `files` that name a code but not an error's: a
/// warning's, a hint's, or an open goal's (`W-…`, `L-…`, `GOAL`).
fn codes_that_are_not_errors(files: &BTreeSet<PathBuf>) -> BTreeSet<String> {
    let (mut others, mut errors) = (BTreeSet::new(), BTreeSet::new());
    for path in files {
        let source = fs::read_to_string(path).unwrap();
        for (_, rest) in sides_of(&source, "const ") {
            let Some((name, value)) = rest.split_once(": &str =") else {
                continue;
            };
            if let Some(value) = value.trim_start().strip_prefix('"')
                && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                match value.starts_with("E-") {
                    true => errors.insert(name.to_string()),
                    false => others.insert(name.to_string()),
                };
            }
        }
    }
    &others - &errors
}

fn scan_file(root: &Path, path: &Path, not_errors: &BTreeSet<String>, findings: &mut Vec<Finding>) {
    let rel = path
        .strip_prefix(root)
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/");
    let source = fs::read_to_string(path).unwrap();
    scan_source(&rel, &source, not_errors, findings);
}

fn scan_source(
    rel: &str,
    source: &str,
    not_errors: &BTreeSet<String>,
    findings: &mut Vec<Finding>,
) {
    // The crates that handle a diagnostic made elsewhere.
    let check_code_text = ["elab", "core", "driver", "cli", "lsp"]
        .iter()
        .any(|name| rel.starts_with(&format!("crates/{name}/src/")));
    let mut skipping = false;
    let mut depth = 0i32;
    let mut pending_cfg = false;
    let mut prev = String::new();
    // The expression so far, its lines joined, and whether it was reported,
    // for its text and for its code.
    let mut chain = String::new();
    let mut reported = false;
    let mut code_reported = false;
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
            let mut has_a_kind = false;
            if !codes.is_empty() {
                let maker = stripped.contains("error(\"E-") || prev.trim_end().ends_with("error(");
                if !maker {
                    has_a_kind = true;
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
                code_reported = false;
            }
            // One finding an expression: a code with a kind is one already.
            code_reported |= has_a_kind;
            if !code_reported && decides_on_a_code(&chain, not_errors) {
                code_reported = true;
                findings.push(Finding {
                    file: rel.to_string(),
                    line: line_no,
                    rule: Rule::AnyCode,
                    text: stripped_trim.to_string(),
                });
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

/// The library names that the proofs of `arithmetic` and `algebra` can't do
/// without, `def("Std.x")?` and `ctor("Std.x")?`, are the ones a session
/// asks the library for as it starts (`library_needs.rs`): one left out
/// would blame the program for a library of another version (SW-8390).
#[test]
fn every_library_name_a_proof_needs_is_asked_for_at_the_start() {
    let source = |file: &str| {
        let path = workspace_root().join("crates/elab/src").join(file);
        fs::read_to_string(path).unwrap()
    };
    let mut needed = BTreeSet::new();
    for file in ["omega/library.rs", "ring.rs"] {
        // rustfmt may break a call over lines.
        let code: String = (source(file).lines())
            .map(strip_comment)
            .collect::<String>()
            .split_whitespace()
            .collect();
        for call in ["def(\"Std.", "ctor(\"Std."] {
            for (at, _) in code.match_indices(call) {
                let name = &code[at + call.len() - "Std.".len()..];
                let (name, after) = name.split_once('"').unwrap();
                if after.trim_start_matches(',').starts_with(")?") {
                    needed.insert(name.to_string());
                }
            }
        }
    }
    let asked: BTreeSet<String> = (source("library_needs.rs").lines())
        .filter_map(|line| line.trim().strip_prefix("\"Std.")?.strip_suffix("\","))
        .map(|name| format!("Std.{name}"))
        .collect();
    assert!(needed.len() > 100, "the scan finds the names: {needed:?}");
    let unasked: Vec<_> = needed.difference(&asked).collect();
    let unneeded: Vec<_> = asked.difference(&needed).collect();
    assert!(
        unasked.is_empty() && unneeded.is_empty(),
        "`FOR_PROOFS` in library_needs.rs: add {unasked:?}, remove {unneeded:?}"
    );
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
        (1, "&& *first != d.message"),
        (1, "text\n    == &d.message"),
        (0, "d.message\n    .clone();\nnames\n    .contains(&x)"),
        (0, "let message = d.message;\nxs.contains(&x)"),
    ] {
        for file in ["crates/driver/src/a.rs", "crates/lsp/src/a.rs"] {
            let mut findings = Vec::new();
            scan_source(file, source, &BTreeSet::new(), &mut findings);
            assert_eq!(findings.len(), found, "{source}");
        }
    }
}

/// How many of `findings` each entry of `allowed` covers, and what is said of
/// the findings that none does. Which of a file's hits are new can't be told
/// where an entry covers several, so then every hit it could cover is listed,
/// with its count and theirs.
fn matched(findings: &[Finding], allowed: &[&Allowed]) -> (Vec<usize>, Vec<String>) {
    let covers = |a: &Allowed, f: &Finding| {
        f.file.trim_start_matches("crates/") == a.file.trim_start_matches("crates/")
            && a.rule == f.rule
            && f.text.contains(a.needle)
    };
    let shown = |f: &Finding| {
        let (file, line, rule) = (&f.file, f.line, f.rule.describe());
        format!("{file}:{line}: {rule} — {}", f.text)
    };
    let mut used = vec![0usize; allowed.len()];
    let mut over = vec![false; allowed.len()];
    let mut problems = Vec::new();
    for f in findings {
        let mut could = (0..allowed.len()).filter(|&i| covers(allowed[i], f));
        match could.clone().find(|&i| used[i] < allowed[i].count) {
            Some(i) => used[i] += 1,
            // The last that could cover it: the ones before it are full too.
            None => match could.next_back() {
                Some(i) => over[i] = true,
                None => problems.push(shown(f)),
            },
        }
    }
    for (a, _) in allowed.iter().zip(over).filter(|(_, over)| *over) {
        let hits: Vec<String> = (findings.iter())
            .filter(|f| covers(a, f))
            .map(|f| format!("  {}", shown(f)))
            .collect();
        problems.push(format!(
            "{} ({}{}) expected {} hit(s), found {}; the new ones are among:\n{}",
            a.file,
            a.rule.name(),
            match a.needle {
                "" => String::new(),
                needle => format!(", `{needle}`"),
            },
            a.count,
            hits.len(),
            hits.join("\n")
        ));
    }
    (used, problems)
}

/// A file over its count says so, with every hit the new ones are among; a
/// hit that no entry could cover is said alone.
#[test]
fn a_file_over_its_count_says_how_many_were_expected() {
    let hit = |file: &str, line: usize| Finding {
        file: format!("crates/{file}"),
        line,
        rule: Rule::AnyCode,
        text: format!("line {line}"),
    };
    let allowed = Allowed {
        file: "elab/src/dot.rs",
        rule: Rule::AnyCode,
        needle: "",
        count: 2,
        reason: "",
    };
    let findings: Vec<Finding> = (1..=4)
        .map(|line| hit("elab/src/dot.rs", line))
        .chain([hit("elab/src/auto.rs", 9)])
        .collect();
    let (used, problems) = matched(&findings, &[&allowed]);
    assert_eq!(used, [2]);
    assert_eq!(problems.len(), 2, "{problems:?}");
    assert!(problems[0].starts_with("crates/elab/src/auto.rs:9: "));
    assert!(problems[1].contains("expected 2 hit(s), found 4"));
    for line in 1..=4 {
        assert!(problems[1].contains(&format!("dot.rs:{line}: ")));
    }
}

/// A choice by an error's code is found in whatever form and whatever the
/// code, and a code that is only made, passed on or compared with another
/// diagnostic's isn't one (SW-8345).
#[test]
fn a_decision_on_an_errors_code_is_found() {
    let not_errors = BTreeSet::from(["OLD_FORM".to_string()]);
    for (found, source) in [
        (1, "Err(e) if e.code == \"E-TYPE-MISMATCH\" => retry(),"),
        (1, "if d.code != \"E-REFL\" {"),
        (1, "let left = \"E-UNFINISHED\" == d.code;"),
        (
            1,
            "e.first()\n    .map(|d| d.code)\n    == Some(\"E-REFL\")",
        ),
        (1, "error\n    .code\n    == \"E-REFL\""),
        (1, "error.code == goals::UNFINISHED"),
        (1, "matches!(e.code, \"E-TYPE-MISMATCH\" | \"E-REFL\")"),
        (1, "[\"E-REFL\", \"E-REWRITE-MOTIVE\"].contains(&d.code)"),
        (1, "DOES_NOT_APPLY.contains(&e.code)"),
        (1, "d.code.starts_with(\"E-IMPORT\")"),
        (1, "match e.code {"),
        (1, "\"E-REFL\" | \"E-TYPE-MISMATCH\" if open => {"),
        (1, "(\"E-NO-EQUATION\", Some(why)) => why,"),
        (
            1,
            "let (true, \"E-REWRITE-MOTIVE\") = (last, e.code) else {",
        ),
        (0, "Diagnostic::error(\"E-REFL\", message)"),
        (0, "cx.error(\n    \"E-TYPE-MISMATCH\",\n    message,\n)"),
        (0, "DiagnosticData { code: \"E-REFL\", ..data }"),
        (0, "let code = error.code;"),
        (0, "w.code == warning.code && w.span == warning.span"),
        (0, "d.code == \"W-UNREACHABLE\" || d.code == OLD_FORM"),
        (0, "match status.code() {"),
    ] {
        for file in ["crates/elab/src/a.rs", "crates/lsp/src/a.rs"] {
            let mut findings = Vec::new();
            scan_source(file, source, &not_errors, &mut findings);
            assert_eq!(findings.len(), found, "{source}");
            assert!(findings.iter().all(|f| f.rule == Rule::AnyCode));
        }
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
    let not_errors = codes_that_are_not_errors(&files);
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
        scan_file(&root, path, &not_errors, &mut findings);
    }

    let choices: Vec<Allowed> = (CODE_CHOICES.iter())
        .map(|&(file, needle, count, reason)| Allowed {
            file,
            rule: Rule::AnyCode,
            needle,
            count,
            reason,
        })
        .collect();
    let allowed: Vec<&Allowed> = ALLOWED.iter().chain(&choices).collect();
    let (used, mut problems) = matched(&findings, &allowed);
    for (i, a) in allowed.iter().enumerate() {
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
