//! Pins the rule that production code chooses paths by error kinds, not by
//! reading error codes or message text (docs/proposals/error-kinds.md §5.2,
//! stage 5; SW-1976, SW-7189). A decision on a code string (`e.code ==
//! "E-ABILITY"`) or on message/label/note text (`.message.contains(...)`,
//! `message == ...`, `.notes.contains(...)`), and any hand-built
//! literal of a code that a maker of its own gives its kind or fact
//! ([`MADE_IN_ONE_PLACE`]), fails this scan, naming the file and line. So does a choice by any other error's code,
//! which has no kind yet (`E-TYPE-MISMATCH`, `E-REFL`; SW-8345): give the
//! error a kind, or a fact such as `did_not_apply`, and read that. So does a
//! choice by what a value or a term prints as (`cx.show(a) == cx.show(b)`,
//! `shown.rsplit(" → ")`; SW-9348): compare the values, or walk the type. A
//! text that reaches a function as an argument isn't followed there. So does a
//! definition or a type found by the name it is shown by (`g.data(h).name() ==
//! ty`; SW-5475, SW-5489, SW-9375), which a program's may share with the
//! library's: compare ids, or paths. A name kept in a variable first, or given to
//! a function, isn't followed. A warning's or a hint's code is what it is, and is
//! not looked at.
//!
//! Message-shaping readers keyed on public codes stay (§2.2, D2772). The
//! allowlist below records every known site with a reason, including the
//! stage 3 leftovers that should read a kind; remove an entry when its site
//! is fixed or changed.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

/// Codes whose diagnostics carry a kind other than `Kind::Other`, or a fact
/// of their own to decide by,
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
    "E-UNKNOWN-FIELD",
    "E-REWRITE-PREMISE",
    "E-REWRITE-BUDGET",
    "E-INSTANCE-BUDGET",
    "E-CASES-BUDGET",
    "E-PARTIAL-ESCAPE",
];

/// Codes whose errors are made only by [`stitchwort_syntax::Diagnostic`]'s
/// makers: one built by hand would lack the kind or the fact that callers
/// choose by.
const MADE_IN_ONE_PLACE: &[&str] = &[
    "E-RESOURCE",
    "E-MATCH-MOTIVE",
    "E-REWRITE-NOTHING",
    "E-REWRITE-MOTIVE",
    "E-REWRITE-CONG",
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
    /// A choice by what a value or a term prints as
    /// ([`decides_on_printed_text`]).
    PrintedText,
    /// A definition or a type found, or told from another, by the name it is
    /// shown by ([`finds_by_shown_name`]).
    ShownName,
    /// A literal of one of [`MADE_IN_ONE_PLACE`].
    HandMade,
}

impl Rule {
    fn describe(self) -> &'static str {
        match self {
            Rule::Code => "code decision on a code that has a kind",
            Rule::AnyCode => "decision on an error's code (give the error a kind, and read that)",
            Rule::Text => "decision on message text",
            Rule::PrintedText => "decision on a printed value or term (compare the values)",
            Rule::ShownName => {
                "a declaration found by the name it is shown by, which a program's and the \
                 library's may share (compare ids, or `.path()`)"
            }
            Rule::HandMade => "a code that only a maker writes (use Diagnostic's)",
        }
    }

    fn name(self) -> &'static str {
        match self {
            Rule::Code => "code",
            Rule::AnyCode => "any code",
            Rule::Text => "text",
            Rule::PrintedText => "printed text",
            Rule::ShownName => "shown name",
            Rule::HandMade => "hand made",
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
        count: 1,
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
        count: 1,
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
        count: 1,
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
        file: "crates/elab/src/rewrite/as_written.rs",
        rule: Rule::Code,
        needle: "",
        count: 2,
        reason: "W-REWRITE-UNCONFIRMED wording; shaping (stage 6a removes the code)",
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
        count: 2,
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
        count: 2,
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
    // ---- Codes that only a maker writes (SW-7189, SW-8374) ----
    Allowed {
        file: "crates/syntax/src/diagnostic.rs",
        rule: Rule::HandMade,
        needle: "",
        count: 5,
        reason: "the makers, which give each its kind or its fact",
    },
    Allowed {
        file: "crates/cli/src/main.rs",
        rule: Rule::HandMade,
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
/// read a kind, or a fact on the diagnostic, once its error has one (SW-8345).
#[rustfmt::skip]
const CODE_CHOICES: &[(&str, &str, usize, &str)] = &[
    ("cli/src/breaks_cmd.rs", "", 1, "report: whether an edit gave any error, from codes kept as text"),
    ("cli/src/main.rs", "E-NO-MAIN", 1, "report: why `trust` lists nothing for a file with no `main`"),
    ("cli/src/main.rs", "E-INTERNAL", 2, "report: the exit status, or a count, of the compiler's own bugs"),
    ("driver/src/hint_quote.rs", "", 2, "words a hint's note, by which hint it is"),
    ("driver/src/lint_fix.rs", "E-STD", 2, "CHOOSES: a library that no longer loads has the fixes tried again by halves"),
    ("driver/src/live/trial.rs", "", 1, "report: leaves out what only repeats another error"),
    ("driver/src/project.rs", "", 3, "report: which errors are shown, and which first"),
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
    ("elab/src/check/apply.rs", "", 7, "adds a note, or words the error"),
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
    ("elab/src/dot.rs", "", 1, "CHOOSES: `flipped` of a `rewrite` with no goal"),
    ("elab/src/goals.rs", "", 1, "adds a note"),
    ("elab/src/induct_match.rs", "", 3, "adds a note"),
    ("elab/src/lib.rs", "", 6, "report: names what is unfinished, adds a note, or which of two errors is given"),
    ("elab/src/library.rs", "", 2, "words the library's own error"),
    ("elab/src/lift.rs", "", 3, "adds a note, or names a helper as written"),
    ("elab/src/lint.rs", "", 1, "words a hint's fix, by which hint it is"),
    ("elab/src/local.rs", "", 1, "report: an open goal isn't told as an earlier error"),
    ("elab/src/matching.rs", "", 1, "words the missing cases"),
    ("elab/src/membership.rs", "", 1, "adds a note"),
    ("elab/src/missing.rs", "", 1, "report: puts errors that list missing cases together"),
    ("elab/src/module.rs", "", 13, "report: which errors of a module are shown, and what they are put down to"),
    ("elab/src/named.rs", "", 1, "adds notes"),
    ("elab/src/new_types.rs", "", 1, "adds a note"),
    ("elab/src/numbers.rs", "why.code == \"E-FAILED-DEPENDENCY\"", 1, "CHOOSES: an operator waits for an instance that failed"),
    ("elab/src/numbers.rs", "if e.code == \"E-TYPE-MISMATCH\"", 1, "CHOOSES: a number that doesn't fit its group is put off"),
    ("elab/src/numbers.rs", "", 5, "adds a note, or words the error"),
    ("elab/src/progress.rs", "", 2, "report: which errors are shown early, as driver/src/project.rs shows them at the end"),
    ("elab/src/quot.rs", "", 1, "words the refusal"),
    ("elab/src/records.rs", "", 3, "adds a note, or words the error"),
    ("elab/src/rewrite.rs", "", 4, "adds a note, words the error, or writes the trace"),
    ("elab/src/rewrite/as_written.rs", "", 2, "words the warning"),
    ("elab/src/rewrite/repeatedly.rs", "E-NO-EQUATION", 1, "CHOOSES: an arm with no equation is skipped"),
    ("elab/src/rewrite/repeatedly.rs", "", 4, "adds a note, or words the error"),
    ("elab/src/saturate.rs", "", 1, "adds a note"),
    ("elab/src/search.rs", "", 1, "adds a note"),
    ("elab/src/state/attempt.rs", "", 1, "a list of warnings' codes, not errors'"),
    ("elab/src/subset.rs", "", 1, "words the error"),
    ("elab/src/type_arguments.rs", "", 1, "words the error"),
    ("elab/src/walk/mod.rs", "", 1, "report: a walk's own error is given as it is"),
];

/// The places that find a declaration by the name it is shown by
/// ([`Rule::ShownName`]) and stand, as in [`CODE_CHOICES`].
#[rustfmt::skip]
const NAME_CHOICES: &[(&str, &str, usize, &str)] = &[
    ("core/src/reference.rs", "== step.as_str()", 1, "whether what a definition's own run body calls is its `.%step`"),
    ("driver/src/float_gate.rs", "== name", 1, "a development command that looks up the library's own definitions, with no program loaded"),
    ("driver/src/run.rs", "*main_name", 1, "`main` is the program's: the last one declared, and the library declares none"),
    ("elab/src/array_copy.rs", "starts_with(&prefix)", 1, "whether what a definition's own body calls is its lifted `match`"),
    ("elab/src/equations.rs", "is_some_and(|o|", 1, "whether the owner in a generated name is a type: a function isn't named as one"),
    ("elab/src/equations.rs", "== *f", 1, "where the owner ends in a generated name, which the function is given alone"),
    ("elab/src/equations/induct.rs", "starts_with(&prefix)", 2, "whether what a definition's own body calls is its helper"),
    ("elab/src/interfaces.rs", "== *ty &&", 1, "words a note: a declaration that failed has only its name, and whether it is the library's"),
    ("elab/src/time.rs", "== step.as_str()", 1, "whether what a definition's own run body calls is its `.%step`"),
];

/// The choices by what a value or a term prints as ([`Rule::PrintedText`])
/// that stand, as in [`CODE_CHOICES`]. None picks what is checked or tried:
/// they word a message, or say what is shown where two texts would be one.
#[rustfmt::skip]
const TEXT_CHOICES: &[(&str, &str, usize, &str)] = &[
    ("elab/src/auto.rs", "if computed != ", 2, "says what the goal computes to only where the texts differ"),
    ("elab/src/auto.rs", "*s == shown", 1, "a note is given once for each text"),
    ("elab/src/auto.rs", "*v != sought", 1, "words the goal as `x` not being in a list"),
    ("elab/src/cases.rs", "*a == shown", 1, "the splits a message lists, each text once"),
    ("elab/src/check/ctx.rs", "found.left == self.show(a)", 1, "leaves out a note that repeats the message"),
    ("elab/src/check/messages.rs", "", 16, "two sides that print alike are shown in more detail; leaves out notes that repeat"),
    ("elab/src/derive_mark.rs", "if ctor == name", 1, "words how a value is built"),
    ("elab/src/goals.rs", "show(&lemma_target) == target", 1, "a lemma is offered for the goal as shown, beside the comparison of the values"),
    ("elab/src/goals.rs", "", 2, "a goal is shown twice only where the texts differ"),
    ("elab/src/interfaces.rs", "dictionary || cx.show", 1, "two sides that print alike are shown with what is hidden"),
    ("elab/src/interfaces.rs", "Some(interface) == show(e)", 1, "not a text: `show` is the interface here"),
    ("elab/src/numbers.rs", "show(value)", 2, "not a value of the program: a double's exact digits"),
    ("elab/src/numbers.rs", "cx.show_term(a) != cx.show_term(b)", 1, "the first parts of two types that are shown differently"),
    ("elab/src/rewrite.rs", "", 3, "says what a term computes to, or that it is cut short, only where the texts differ"),
    ("elab/src/rewrite/repeatedly.rs", "written != computed", 1, "says what the goal computes to only where the texts differ"),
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

/// Whether `name` is a function that prints a value or a term.
fn prints(name: &str) -> bool {
    ["show", "shown", "render"].contains(&name)
        || name.starts_with("show_")
        || name.starts_with("term_for_message")
}

/// What follows a printed text where it is looked into.
const LOOKS_INTO_A_TEXT: &[&str] = &[
    ".contains(",
    ".starts_with(",
    ".ends_with(",
    ".strip_prefix(",
    ".strip_suffix(",
    ".split",
    ".rsplit",
    ".find(",
    ".rfind(",
    ".parse",
];

/// The printed texts in `code`, each with what stands before and after it: a
/// call of a function that [`prints`], or one of the `names` bound to one.
/// What only passes the text on (`?`, `.as_str()`) belongs to it.
fn printed_texts<'c>(code: &'c str, names: &BTreeSet<String>) -> Vec<(&'c str, &'c str)> {
    let in_name = |c: char| c.is_alphanumeric() || c == '_';
    let mut found = Vec::new();
    let mut at = 0;
    while let Some(start) = code[at..].find(in_name).map(|i| at + i) {
        let end = (code[start..].find(|c| !in_name(c))).map_or(code.len(), |i| start + i);
        at = end;
        let (name, mut after) = (&code[start..end], &code[end..]);
        let before = &code[..start];
        if prints(name) && after.starts_with('(') {
            let mut depth = 0;
            let Some(close) = after.char_indices().find_map(|(i, c)| {
                depth += i32::from(c == '(') - i32::from(c == ')');
                (depth == 0).then_some(i)
            }) else {
                continue;
            };
            after = &after[close + 1..];
        } else if !names.contains(name) || before.ends_with('.') {
            continue;
        }
        while let Some(rest) = ["?", ".as_str()", ".trim()", ".ok()", ".unwrap_or_default()"]
            .iter()
            .find_map(|pass| after.strip_prefix(pass))
        {
            after = rest;
        }
        // The path the call is made by: `cx.`, `self.e.`, `&`.
        found.push((
            before.trim_end_matches(|c| in_a_path(c) || "&*(".contains(c)),
            after,
        ));
    }
    found
}

/// Whether what a text is asked for is only how it came out, which nothing but
/// the text says: whether it has a space (to put it in brackets), was cut
/// short, or is a `_`.
fn asks_of_the_layout(asked: &str) -> bool {
    ["' '", "'…'", "\"…\"", "\"_\"", "'-'", "'`'"]
        .iter()
        .any(|sign| asked.starts_with(sign))
}

/// Whether `code`, a line or a chain of lines joined, decides by what a value
/// or a term prints as: looks into the text, or compares it. Two values that
/// print alike needn't be the same, and one value prints in several ways.
fn decides_on_printed_text(code: &str, names: &BTreeSet<String>) -> bool {
    (printed_texts(code, names).iter()).any(|(before, after)| {
        let after = after.trim_start();
        let before = before.trim_end();
        (LOOKS_INTO_A_TEXT.iter().chain(&["==", "!="]))
            .filter_map(|look| after.strip_prefix(look))
            .any(|asked| !asks_of_the_layout(asked.trim_start()))
            || before.ends_with("==")
            || before.ends_with("!=")
    })
}

/// Whether `code`, a line or a chain of lines joined, finds a definition or a
/// type by the name it is shown by, or tells it from another by that: compares
/// the `.name()` of one, looks it up, or asks `find_data`. A program may declare
/// a `Date` as the library does, and both are shown so; their paths differ.
/// What is asked with a literal is the form of a generated name
/// (`.contains(".%match")`), and finds none.
fn finds_by_shown_name(code: &str) -> bool {
    let searched = sides_of(code, "find_data(").any(|(before, _)| !before.ends_with("fn "));
    searched
        || sides_of(code, ".name()").any(|(receiver, after)| {
            let Some(before) = before_a_declaration(receiver) else {
                return false;
            };
            let mut after = after;
            while let Some(rest) = [".as_ref()", ".as_str()", ".to_string()"]
                .iter()
                .find_map(|pass| after.strip_prefix(pass))
            {
                after = rest;
            }
            let (before, after) = (before.trim_end(), after.trim_start());
            let asked = [
                ".starts_with(",
                ".ends_with(",
                ".strip_prefix(",
                ".strip_suffix(",
            ]
            .iter()
            .filter_map(|look| after.strip_prefix(look))
            .any(|asked| !asked.starts_with(['"', '\'']));
            asked
                || ["==", "!="]
                    .iter()
                    .any(|op| after.starts_with(op) || before.ends_with(op))
                || [".contains_key(", ".get("]
                    .iter()
                    .any(|look| before.ends_with(look))
        })
}

/// What stands before the expression `receiver` ends with, if that is a
/// definition or a type: a call of `.def(…)` or `.data(…)`, or a variable that
/// is named as one.
fn before_a_declaration(receiver: &str) -> Option<&str> {
    let mut rest = receiver;
    if receiver.ends_with(')') {
        let mut depth = 0;
        let open = receiver.char_indices().rev().find_map(|(i, c)| {
            depth += i32::from(c == ')') - i32::from(c == '(');
            (depth == 0).then_some(i)
        })?;
        rest = &receiver[..open];
        if ![".def", ".data"].iter().any(|call| rest.ends_with(call)) {
            return None;
        }
    } else if !["d", "def", "data"].contains(&path_at_the_end(receiver)) {
        return None;
    }
    // The path it is got by, `self.kernel.` or `e.ev().`, and what it is read
    // through, `&**`. A bracket that is open here is of a call it is given to.
    loop {
        let shorter = rest.trim_end_matches(|c| in_a_path(c) || "&*".contains(c));
        let shorter = shorter.strip_suffix("()").unwrap_or(shorter);
        if shorter == rest {
            return Some(rest);
        }
        rest = shorter;
    }
}

/// The name a `let` in `code` binds, and whether it is to a printed text.
fn bound_to_a_text(code: &str) -> Option<(String, bool)> {
    let (_, rest) = code.split_once("let ")?;
    let (pattern, value) = rest.split_once('=')?;
    let pattern = pattern
        .trim()
        .trim_start_matches("Some(")
        .trim_start_matches("Ok(");
    let name = pattern.trim_start_matches("mut ").trim_end_matches(')');
    let name = name.split(':').next().unwrap_or(name).trim();
    let printed = (printed_texts(value, &BTreeSet::new()).iter())
        .any(|(before, after)| before.trim().is_empty() && [";", "", " else {"].contains(after));
    Some((name.to_string(), printed))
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
    let mut text_reported = false;
    let mut name_reported = false;
    // The names bound to a printed text in the function so far.
    let mut texts = BTreeSet::new();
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
                text_reported = false;
                name_reported = false;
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
            if stripped_trim.contains("fn ") {
                texts.clear();
            }
            // rustfmt may put what a `let` binds on the next line.
            let bound = match prev.trim_start().starts_with("let ") && prev.ends_with('=') {
                true => format!("{} {stripped_trim}", prev.trim_start()),
                false => chain.clone(),
            };
            if let Some((name, printed)) = bound_to_a_text(&bound) {
                match printed {
                    true => texts.insert(name),
                    false => texts.remove(&name),
                };
            }
            if rel.starts_with("crates/elab/")
                && !text_reported
                && decides_on_printed_text(&chain, &texts)
            {
                text_reported = true;
                findings.push(Finding {
                    file: rel.to_string(),
                    line: line_no,
                    rule: Rule::PrintedText,
                    text: stripped_trim.to_string(),
                });
            }
            if !name_reported && finds_by_shown_name(&chain) {
                name_reported = true;
                findings.push(Finding {
                    file: rel.to_string(),
                    line: line_no,
                    rule: Rule::ShownName,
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
        if (MADE_IN_ONE_PLACE.iter()).any(|code| stripped.contains(&format!("\"{code}\""))) {
            findings.push(Finding {
                file: rel.to_string(),
                line: line_no,
                rule: Rule::HandMade,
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

/// An error made by hand with a code that has a maker is found: it would lack
/// what the maker says of it beside the code (SW-8374).
#[test]
fn an_error_made_by_hand_where_there_is_a_maker_is_found() {
    for (found, source) in [
        (1, "Diagnostic::error(\"E-REWRITE-NOTHING\", message)"),
        (
            1,
            "Diagnostic::error(\n    \"E-MATCH-MOTIVE\",\n    message,\n)",
        ),
        (0, "Diagnostic::rewrite_nothing(message)"),
        (0, "Diagnostic::error(\"E-REFL\", message)"),
    ] {
        let mut findings = Vec::new();
        scan_source(
            "crates/elab/src/a.rs",
            source,
            &BTreeSet::new(),
            &mut findings,
        );
        assert_eq!(findings.len(), found, "{source}");
        assert!(findings.iter().all(|f| f.rule == Rule::HandMade));
    }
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
        (1, "[\"E-REFL\", \"E-REWRITE-RULE\"].contains(&d.code)"),
        (1, "DOES_NOT_APPLY.contains(&e.code)"),
        (1, "d.code.starts_with(\"E-IMPORT\")"),
        (1, "match e.code {"),
        (1, "\"E-REFL\" | \"E-TYPE-MISMATCH\" if open => {"),
        (1, "(\"E-NO-EQUATION\", Some(why)) => why,"),
        (1, "let (true, \"E-REWRITE-RULE\") = (last, e.code) else {"),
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
fn a_decision_on_a_printed_value_is_found() {
    for (found, source) in [
        (1, "let same = |a, b| cx.show(a) == cx.show(b);"),
        (1, "if other != &self.e.show_term(&t) {"),
        (1, "cx.show(&ty)\n    .starts_with('{')"),
        (
            1,
            "let row = self.show(&self.eval(ty)?).rsplit(\" \").next()?;",
        ),
        (
            1,
            "let shown = self.show(&self.eval(ty).ok()?);\nlet row = shown.rsplit(\" \").next()?;",
        ),
        (
            1,
            "let text =\n    self.show_with_vars(vars, &t)?;\nif text.contains('?') {",
        ),
        (1, "render(cx, &a) == render(cx, &b)"),
        (
            0,
            "let shown = cx.show(&ty);\nnotes.push(format!(\"{shown}\"));",
        ),
        (
            0,
            "let shown = cx.show(&ty);\nlet shown = name;\nif shown == other {",
        ),
        (
            0,
            "let shown = cx.show(&ty);\n}\nfn next(shown: &str) {\nif shown == other {",
        ),
        (0, "if at.shown == other {"),
        (0, "self.seen.insert(cx.show(&ty)) == fresh"),
    ] {
        let mut findings = Vec::new();
        scan_source(
            "crates/elab/src/a.rs",
            source,
            &BTreeSet::new(),
            &mut findings,
        );
        assert_eq!(findings.len(), found, "{source}");
        assert!(findings.iter().all(|f| f.rule == Rule::PrintedText));
    }
}

/// The first five are as they stood before SW-5489 and SW-5475 mended them.
#[test]
fn a_declaration_found_by_its_shown_name_is_found() {
    for (found, source) in [
        (
            1,
            "(g.env.def_ids())\n    .rev()\n    .find(|id| &**g.def(*id).name() == name.as_str())",
        ),
        (1, "if head.is_none_or(|h| **g.data(h).name() != *ty) {"),
        (
            1,
            ".any(|d| d.theorem() && d.name().as_ref() == name.as_str())",
        ),
        (1, "head.is_none_or(|h| **e.ev().data(h).name() == *ty)"),
        (1, "if let Some(d) = self.g.find_data(owner) {"),
        (1, "if name == g.def(id).name().as_ref() {"),
        (1, "g.def(h)\n    .name()\n    .starts_with(&prefix)"),
        (1, "tables.by_name.get(def.name().as_ref())"),
        (0, "if g.def(id).name().contains(\".%match\") {"),
        (0, "if g.def(id).name().ends_with(\".%go\") {"),
        (0, "if &**g.def(id).path() == path {"),
        (0, "params.iter().position(|p| p.name == name)"),
        (0, "ops.find(|op| op.name() == name)"),
        (0, "format!(\"`{}`\", g.def(id).name())"),
        (0, "pub fn find_data(&self, name: &str) -> Option<DataId> {"),
    ] {
        let mut findings = Vec::new();
        scan_source(
            "crates/elab/src/a.rs",
            source,
            &BTreeSet::new(),
            &mut findings,
        );
        assert_eq!(findings.len(), found, "{source}");
        assert!(findings.iter().all(|f| f.rule == Rule::ShownName));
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

    let by_code = CODE_CHOICES.iter().map(|choice| (Rule::AnyCode, choice));
    let by_text = TEXT_CHOICES
        .iter()
        .map(|choice| (Rule::PrintedText, choice));
    let by_name = NAME_CHOICES.iter().map(|choice| (Rule::ShownName, choice));
    let choices: Vec<Allowed> = by_code
        .chain(by_text)
        .chain(by_name)
        .map(|(rule, &(file, needle, count, reason))| Allowed {
            file,
            rule,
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

/// What evaluates a program's term, and so may run out.
const EVALUATES: &[&str] = &[
    "apply",
    "conv",
    "conv_now",
    "eval",
    "force",
    "force_solved",
    "infer",
    "quote_as_written",
    "quote_as_written_shown",
    "quote_at_most",
    "quote_folded",
    "quote_internal",
    "quote_or_written",
    "quote_unfolded",
    "read_back",
    "unfold_folded",
    "unfold_once",
];

/// What goes on without an error that an evaluation gave.
const DROPS: &[&str] = &[".ok()", ".unwrap_or", ".is_ok"];

/// How many evaluations each file has whose error is dropped where they are
/// made ([`dropped_evaluations`]). Most only say more in an error's notes, and
/// the error ends the attempt they are in; a few are bounded by what calls them.
/// None is known to refuse a right program, but each could come to. So these
/// counts only go down: a new one is made a guess ([`crate::guess`]).
const DROPPED_EVALUATIONS: &[(&str, usize)] = &[
    ("arm_display.rs", 12),
    ("arrow_bind.rs", 8),
    ("assume.rs", 4),
    ("auto.rs", 1),
    ("calc.rs", 3),
    ("case_path.rs", 6),
    ("cases.rs", 2),
    ("check.rs", 1),
    ("check/apply.rs", 3),
    ("check/checking.rs", 6),
    ("check/compare.rs", 1),
    ("check/ctx.rs", 3),
    ("check/infer.rs", 4),
    ("check/messages.rs", 34),
    ("check/transport.rs", 5),
    ("closing.rs", 1),
    ("counterexample/functions.rs", 14),
    ("counterexample/inputs.rs", 22),
    ("counterexample/inputs/narrow.rs", 16),
    ("counterexample/mod.rs", 13),
    ("data_auto.rs", 3),
    ("decreasing.rs", 4),
    ("defaults.rs", 4),
    ("derive.rs", 1),
    ("dot.rs", 5),
    ("effects.rs", 4),
    ("facts.rs", 1),
    ("false_part.rs", 1),
    ("field_value.rs", 2),
    ("goals.rs", 4),
    ("guess.rs", 2),
    ("induct_match.rs", 6),
    ("interfaces.rs", 11),
    ("library.rs", 1),
    ("lift.rs", 1),
    ("lint.rs", 1),
    ("lint_spec_shape.rs", 1),
    ("lint_unused_ability.rs", 1),
    ("membership.rs", 4),
    ("missing.rs", 1),
    ("named.rs", 1),
    ("omega/explain.rs", 3),
    ("probe.rs", 1),
    ("record_difference.rs", 1),
    ("reify.rs", 3),
    ("rewrite.rs", 16),
    ("rewrite/repeatedly.rs", 1),
    ("ring.rs", 2),
    ("search.rs", 9),
    ("shown.rs", 2),
    ("signature_types.rs", 1),
    ("time.rs", 3),
    ("type_arguments.rs", 1),
    ("walk/mod.rs", 1),
];

/// The evaluations in `source` whose error is dropped where they are made
/// (`force(..).ok()`, `let Ok(v) = cx.eval(..)`), each as its line. One made
/// through `guess` isn't one of them, and one whose result is kept in a
/// variable first isn't followed.
fn dropped_evaluations(source: &str) -> Vec<String> {
    let code: String = (source.split("\n#[cfg(test)]").next().unwrap_or_default())
        .lines()
        .map(|line| strip_comment(line) + "\n")
        .collect();
    let mut found = Vec::new();
    for (open, _) in code.match_indices('(') {
        let before = &code[..open];
        let name = before
            .rsplit(|c: char| !(c.is_alphanumeric() || c == '_'))
            .next()
            .unwrap_or_default();
        if !EVALUATES.contains(&name) || before.ends_with(&format!("fn {name}")) {
            continue;
        }
        let mut depth = 0i32;
        let close = code[open..].char_indices().find(|(_, c)| {
            depth += i32::from(*c == '(') - i32::from(*c == ')');
            depth == 0
        });
        let Some((close, _)) = close else { continue };
        let after = code[open + close + 1..].trim_start();
        let in_path = |c: char| c.is_alphanumeric() || "_.:&".contains(c);
        let assigned = before.trim_end_matches(in_path).trim_end();
        let pattern = assigned
            .strip_suffix('=')
            .and_then(|pattern| Some(&pattern[pattern.rfind("let ")? + 4..]))
            .is_some_and(|pattern| pattern.starts_with("Ok(") && !pattern.contains([';', '{']));
        if pattern || DROPS.iter().any(|drop| after.starts_with(drop)) {
            let start = code[..open].rfind('\n').map_or(0, |at| at + 1);
            let line = code[start..].lines().next().unwrap_or_default();
            found.push(line.trim().to_string());
        }
    }
    found
}

/// An evaluation whose error is dropped is made as a guess, since the error is
/// not all there is to drop: the operation stays run out, and an innocent step
/// after it is refused (SW-9443, SW-9456).
#[test]
fn an_evaluation_whose_error_is_dropped_is_a_guess() {
    let dropped = |source: &str| dropped_evaluations(source).len();
    assert_eq!(dropped("let v = force(&g, ty.clone()).ok()?;"), 1);
    assert_eq!(dropped("if conv(&g, n, a, b)\n    .unwrap_or(false)\n{"), 1);
    assert_eq!(dropped("let Ok(v) = cx.eval(&term) else { return };"), 1);
    assert_eq!(
        dropped("if let Ok(Value::Eq(_, l, _)) = value::force(&g, ty) {"),
        1
    );
    assert_eq!(dropped("let v = force(&g, ty.clone())?;"), 0);
    assert_eq!(
        dropped("let t = cx.guess(|| cx.quote_folded(ty)).ok()?;"),
        0
    );
    assert_eq!(dropped("// force(&g, ty).ok()"), 0);

    let src = workspace_root().join("crates/elab/src");
    let mut files = BTreeSet::new();
    collect_rs(&src, &mut files);
    let mut problems = Vec::new();
    for path in &files {
        let rel = path.strip_prefix(&src).unwrap().to_string_lossy();
        let rel = rel.replace('\\', "/");
        if is_test_file(&rel) {
            continue;
        }
        let found = dropped_evaluations(&fs::read_to_string(path).unwrap());
        let known = (DROPPED_EVALUATIONS.iter())
            .find(|(file, _)| *file == rel)
            .map_or(0, |(_, count)| *count);
        if found.len() != known {
            problems.push(format!(
                "(\"{rel}\", {}), not {known}:\n    {}",
                found.len(),
                found.join("\n    ")
            ));
        }
    }
    assert!(
        problems.is_empty(),
        "evaluations whose error is dropped, which leaves the operation run out: make a new one \
         a guess (`crate::guess`), and lower the count in DROPPED_EVALUATIONS where there are \
         fewer\n{}",
        problems.join("\n")
    );
}
