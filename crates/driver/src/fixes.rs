//! The fixes the compiler already knows for a diagnostic, as data: add the
//! import an unknown name needs, add the arms a `match` leaves out, and
//! the two style rewrites. The language server's quick fixes and `check
//! --index`'s `fixes` (docs/proposals/code-navigation.md) both come from
//! [`fixes_for`], so the editor and an agent are offered the same edits
//! (D3646).
//!
//! Every edit is a replacement of a [`Range`] (0-based lines, UTF-16
//! columns, end exclusive) of the diagnostic's own file; an insertion has an
//! empty range.

use std::borrow::Cow;
use std::collections::BTreeSet;

use stitchwort_syntax::{Diagnostic, MissingCases, SourceMap, Tok};

use crate::at::{offset_at, position_at};
use crate::binder_sweep;
use crate::nav::Range;

pub const THEOREM_FORALL: &str = binder_sweep::WARNING;
pub const ARROW_FORALL: &str = "L-FORALL-ARROW";
pub const REWRITE_THEN_COMPUTING: &str = "L-REWRITE-THEN-COMPUTING";
pub const REWRITE_THEN_REWRITE: &str = "L-REWRITE-JOIN";
pub const REWRITE_GUARD_REFINED: &str = "L-REWRITE-UNNEEDED";
pub const MATCH_TOTAL: &str = "W-MATCH-TOTAL";
pub const FOR_REFUTABLE: &str = "E-FOR-REFUTABLE";

/// How far a fix can be trusted, as Rust's `MachineApplicable` and
/// `MaybeIncorrect`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Applicability {
    /// Apply it without reading it: it is what the diagnostic asks for.
    Certain,
    /// A good guess whose effect should be checked (re-run `check`).
    Check,
}

impl Applicability {
    pub fn name(self) -> &'static str {
        match self {
            Applicability::Certain => "certain",
            Applicability::Check => "check",
        }
    }
}

/// What a fix does, for a client that treats kinds differently (the
/// language server puts a cursor on the first new arm).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixKind {
    AddImport,
    AddArms,
    Replace,
    /// A lint's fix (`stitchwort_elab::lint`): the language server offers
    /// it by the diagnostic's level.
    Lint,
    /// An `@[allow]` for a lint, on the declaration it fired in.
    Allow,
}

/// Replace `range` with `new_text`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    pub range: Range,
    pub new_text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fix {
    pub title: String,
    pub kind: FixKind,
    pub applicability: Applicability,
    /// In the order they appear in the file; they don't overlap.
    pub edits: Vec<Edit>,
}

impl Fix {
    /// The short line `check` prints after a diagnostic: `try: add
    /// `import Std (Map)``, or for a few missing arms `try: add `| None
    /// => ?```.
    pub fn try_line(&self) -> String {
        if self.kind == FixKind::AddArms {
            let arms: Vec<String> = (self.edits.iter())
                .flat_map(|e| e.new_text.lines())
                .filter(|l| l.trim().starts_with('|'))
                .map(|l| format!("`{}`", l.trim()))
                .collect();
            if (1..=MissingCases::NAMED).contains(&arms.len()) {
                // Other edits than the one adding arms are brackets, or the
                // line breaks of a `match` that was on one line.
                let brackets = if self.edits.iter().any(|e| e.new_text.trim() == "(") {
                    ", and put the inner `match` in brackets"
                } else {
                    ""
                };
                return format!("try: add {}{brackets}", arms.join(", "));
            }
        }
        let mut title = self.title.clone();
        if let Some(first) = title.get_mut(0..1) {
            first.make_ascii_lowercase();
        }
        format!("try: {title}")
    }
}

/// The fixes for the diagnostic `code` at `at` in `text`: the style
/// warnings' by code, else the import the unknown name needs, else the
/// `replacement` for the span at `at` (the name probably meant), else the
/// arms `missing_arms` (the patterns of [`stitchwort_syntax::MissingCases`]'s
/// `fills`, capped as the diagnostic's data caps them) name. Empty when
/// there is none, or when the text has moved on since the diagnostic.
pub fn fixes_for(
    text: &str,
    code: &str,
    at: Range,
    missing_arms: &[String],
    import: Option<(&str, &str)>,
    replacement: Option<&str>,
) -> Vec<Fix> {
    if let Some(lint) = stitchwort_elab::lint::by_code(code) {
        let (from, to) = (offset_at(text, at[0], at[1]), offset_at(text, at[2], at[3]));
        let rewrite = if style_title(code).is_some() {
            // The style warnings that became lints keep their fixes.
            let edits = style_edits(text, code, at);
            (!edits.is_empty()).then(|| Fix {
                title: lint.fix.unwrap_or_default().to_string(),
                kind: FixKind::Lint,
                applicability: if code == THEOREM_FORALL {
                    // Offered without the sweep's trial check that the
                    // statement's hash held.
                    Applicability::Check
                } else {
                    Applicability::Certain
                },
                edits,
            })
        } else {
            (lint.fix)
                .zip(lint_edits(text, code, from, to, replacement))
                .map(|(title, edits)| Fix {
                    title: title.to_string(),
                    kind: FixKind::Lint,
                    // A fix that is proved, not a rewording, is for the
                    // person to check.
                    applicability: if fix_class(code, text, at).unwrap_or(lint.class)
                        == stitchwort_elab::lint::FixClass::ProvedEqual
                    {
                        Applicability::Check
                    } else {
                        Applicability::Certain
                    },
                    edits,
                })
        };
        // A choice to make, not a fix to apply unread: `check` doesn't
        // print it.
        let allow = (code != stitchwort_elab::lint::ALLOW_UNUSED)
            .then(|| allow_lint(text, lint.name, at[0]))
            .flatten()
            .map(|(title, edit)| Fix {
                title,
                kind: FixKind::Allow,
                applicability: Applicability::Check,
                edits: vec![edit],
            });
        return rewrite.into_iter().chain(allow).collect();
    }
    if code == MATCH_TOTAL
        && let Some(edit) = drop_generator_some(text, at)
    {
        return vec![Fix {
            title: "Leave out `some`".to_string(),
            kind: FixKind::Replace,
            // `filterMap` becomes `map` (or the `match` a plain `flatMap`):
            // the same list, not the same term.
            applicability: Applicability::Check,
            edits: vec![edit],
        }];
    }
    if code == FOR_REFUTABLE {
        let from = offset_at(text, at[0], at[1]);
        return vec![Fix {
            title: "Write `some` to keep only the elements the pattern matches".to_string(),
            kind: FixKind::Replace,
            applicability: Applicability::Certain,
            edits: vec![Edit {
                range: span(text, from, from),
                new_text: "some ".to_string(),
            }],
        }];
    }
    if code == MATCH_TOTAL {
        let edits = match_total_edits(text, at);
        return if edits.is_empty() {
            Vec::new()
        } else {
            vec![Fix {
                title: "Write `map` and `match`".to_string(),
                kind: FixKind::Replace,
                // `filterMap` becomes `map`: a different term, though the
                // same function when the arms cover every case.
                applicability: Applicability::Check,
                edits,
            }]
        };
    }
    if let Some((path, item)) = import {
        return add_import(text, path, item)
            .map(|edit| Fix {
                title: format!("Add `import {path} ({item})`"),
                kind: FixKind::AddImport,
                applicability: Applicability::Certain,
                edits: vec![edit],
            })
            .into_iter()
            .collect();
    }
    if let Some(name) = replacement {
        return vec![Fix {
            title: format!("Replace with `{name}`"),
            kind: FixKind::Replace,
            // The nearest name, which is a guess.
            applicability: Applicability::Check,
            edits: vec![Edit {
                range: at,
                new_text: name.to_string(),
            }],
        }];
    }
    if !missing_arms.is_empty()
        && let Some(edits) = add_arms_on_one_line(text, at, missing_arms).or_else(|| {
            add_arms(text, at, missing_arms)
                .and_then(|edit| arms_added(text, at, edit, missing_arms.len()))
        })
    {
        let mut fixes = vec![Fix {
            title: if missing_arms.len() == 1 {
                "Add the missing arm"
            } else {
                "Add the missing arms"
            }
            .to_string(),
            kind: FixKind::AddArms,
            applicability: Applicability::Certain,
            edits,
        }];
        let joined = shares_a_body(missing_arms).then(|| missing_arms.join(" | "));
        if let Some(edits) = joined
            .and_then(|fill| add_arms_on_one_line(text, at, &[fill]))
            .or_else(|| {
                add_or_arm(text, at, missing_arms).and_then(|edit| arms_added(text, at, edit, 1))
            })
        {
            fixes.push(Fix {
                title: "Add the missing arms as one or-pattern".to_string(),
                kind: FixKind::AddArms,
                applicability: Applicability::Certain,
                edits,
            });
        }
        return fixes;
    }
    Vec::new()
}

/// The fixes for `diagnostic`, from its code, its suggested import and its
/// missing cases, as edits of the file its first label is in.
pub fn fixes_of(sources: &SourceMap, diagnostic: &Diagnostic) -> Vec<Fix> {
    let Some(first) = diagnostic.labels.first() else {
        return Vec::new();
    };
    let text = &sources.get(first.span.file).text;
    let (Some(start), Some(end)) = (
        text.is_char_boundary(first.span.start as usize)
            .then_some(first.span.start as usize),
        text.is_char_boundary(first.span.end as usize)
            .then_some(first.span.end as usize),
    ) else {
        return Vec::new();
    };
    // No arms to add where a case listed may be impossible: the `match`
    // didn't find an expression, and its warning has the fix.
    let arms: Vec<String> = (diagnostic.missing_data().into_iter())
        .filter(|_| !diagnostic.is_missing_unrefined())
        .flat_map(|m| &m.fills[..m.fills.len().min(MissingCases::CAP)])
        .cloned()
        .collect();
    let import = (diagnostic.import_data()).map(|i| (i.path.as_str(), i.item.as_str()));
    // Arms that an inner `match` took: the outer one gets those back before
    // any are added to it, and only if they are surely its own.
    if let Some(nested) = diagnostic.nested_arm_data() {
        let lined_up = crate::nested_arm::lined_up(sources, nested).is_some();
        if lined_up {
            return Vec::new();
        }
        if nested.taken.is_some() {
            return crate::nested_arm::give_back(text, start, end, nested)
                .map(|insertions| Fix {
                    title: "Put the inner `match` in brackets".to_string(),
                    kind: FixKind::Replace,
                    applicability: Applicability::Certain,
                    edits: insert(text, insertions),
                })
                .into_iter()
                .collect();
        }
    }
    fixes_for(
        text,
        diagnostic.code,
        span(text, start, end),
        &arms,
        import,
        diagnostic
            .replacement_data()
            .map(str::to_string)
            .or_else(|| stitchwort_elab::lint::fix_data(diagnostic))
            .as_deref(),
    )
}

// ---- style ----------------------------------------------------------------

/// The title of the quick fix for the style warning `code`, if it has one:
/// "Move ∀ variables before the colon" for `L-THEOREM-BINDERS`
/// (docs/proposals/theorem-binders.md §6, D3470) and "Write ∀ instead of
/// ->" for `L-FORALL-ARROW` (docs/proposals/forall-style-enforcement.md,
/// D3462).
pub fn style_title(code: &str) -> Option<&'static str> {
    match code {
        THEOREM_FORALL => Some("Move ∀ variables before the colon"),
        ARROW_FORALL => Some("Write ∀ instead of ->"),
        REWRITE_THEN_COMPUTING => Some("Drop `then byComputing`"),
        REWRITE_THEN_REWRITE => Some("Join into one `rewrite`"),
        REWRITE_GUARD_REFINED => Some("Drop the rewrite"),
        _ => None,
    }
}

/// The edits for the style warning `code` at `at` in `text`, or none if the
/// text has moved on since the warning. The first is `stitchwort sweep
/// theorem-binders`' rewrite of that one theorem.
pub fn style_edits(text: &str, code: &str, at: Range) -> Vec<Edit> {
    let (from, to) = (offset_at(text, at[0], at[1]), offset_at(text, at[2], at[3]));
    match code {
        THEOREM_FORALL => theorem(text, from, to).into_iter().collect(),
        ARROW_FORALL => arrow(text, from, to),
        // The label covers `then byComputing`, or `then rewrite`; the
        // whitespace before it goes too, and the rules are joined by a comma.
        REWRITE_THEN_COMPUTING | REWRITE_THEN_REWRITE => {
            let start = text.get(..from).map_or(from, |t| t.trim_end().len());
            let new_text = if code == REWRITE_THEN_REWRITE {
                ","
            } else {
                ""
            };
            vec![Edit {
                range: span(text, start, to),
                new_text: new_text.to_string(),
            }]
        }
        // The label covers a whole `rewrite … then`, which goes with the
        // whitespace after it; a whole `rewrite` without `then`, which
        // `byComputing` replaces (it is what closed the goal), or, ending in
        // `at h`, `h` does (it is what the rewrite proved); or one rule
        // of several with its comma.
        REWRITE_GUARD_REFINED => {
            let Some(label) = text.get(from..to) else {
                return Vec::new();
            };
            let whole =
                (label.strip_prefix("rewrite")).is_some_and(|r| r.starts_with(char::is_whitespace));
            let (to, new_text) = if !whole {
                (to, "")
            } else if label.ends_with("then") {
                let rest = &text[to..];
                (to + rest.len() - rest.trim_start().len(), "")
            } else if let Some(fact) = at_target(label) {
                (to, fact)
            } else {
                (to, "byComputing")
            };
            vec![Edit {
                range: span(text, from, to),
                new_text: new_text.to_string(),
            }]
        }
        _ => Vec::new(),
    }
}

/// The edits for `W-MATCH-TOTAL` on the `match some` at `at`, whose arms
/// cover every case, so the `Some` it wraps them in never drops anything:
/// `xs.filterMap (match some | p => e)` is `xs.map (match | p => e)`. Only
/// that form is fixed (the `match some` is `filterMap`'s argument, so the
/// arms need no `Some`); none for `matches`, or a `match some` elsewhere.
fn match_total_edits(text: &str, at: Range) -> Vec<Edit> {
    let (from, to) = (offset_at(text, at[0], at[1]), offset_at(text, at[2], at[3]));
    if text.get(from..to) != Some("match some") {
        return Vec::new();
    }
    let before = text[..from].trim_end_matches(|c: char| c.is_whitespace() || c == '(');
    let Some(call) = before.strip_suffix("filterMap") else {
        return Vec::new();
    };
    let word = call.len();
    vec![
        Edit {
            range: span(text, word, word + "filterMap".len()),
            new_text: "map".to_string(),
        },
        Edit {
            range: span(text, from, to),
            new_text: "match".to_string(),
        },
    ]
}

/// The edit for `W-MATCH-TOTAL` on a comprehension's `some p in xs` at
/// `at`: the `some` and the space after it removed. None for a `match some`.
fn drop_generator_some(text: &str, at: Range) -> Option<Edit> {
    let (from, to) = (offset_at(text, at[0], at[1]), offset_at(text, at[2], at[3]));
    if text.get(from..to) != Some("some") {
        return None;
    }
    let spaces = text[to..].len() - text[to..].trim_start().len();
    Some(Edit {
        range: span(text, from, to + spaces),
        new_text: String::new(),
    })
}

/// The target `h` of a whole `rewrite … at h` label, or none for a goal
/// rewrite (or a target that isn't balanced, which a rule's own `at` could
/// leave).
fn at_target(label: &str) -> Option<&str> {
    let target = label[label.rfind(" at ")? + 4..].trim();
    let balanced =
        |open: char, close: char| target.matches(open).count() == target.matches(close).count();
    (!target.is_empty() && balanced('(', ')') && balanced('[', ']')).then_some(target)
}

/// The range between two byte offsets.
/// The edits of the lint `code`'s fix for the code at `from..to`: `data` is
/// what `stitchwort_elab::lint::fix_data` gives for the diagnostic.
fn lint_edits(
    text: &str,
    code: &str,
    from: usize,
    to: usize,
    data: Option<&str>,
) -> Option<Vec<Edit>> {
    use stitchwort_elab::lint::{
        BOOL_COMPARE, INSERT_NEW, IS_EMPTY, NAMED_ARGUMENTS, OPTION_MAP, OR_FAIL, TO_SET,
    };
    match code {
        TO_SET | OPTION_MAP | OR_FAIL | BOOL_COMPARE | IS_EMPTY => {
            lint_rewrite(text, code, from, to).map(|e| vec![e])
        }
        INSERT_NEW => insert_new(text, from, to).map(|e| vec![e]),
        NAMED_ARGUMENTS => named_arguments(text, from, to, data?),
        stitchwort_elab::lint::COMPREHENSION => comprehension(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::METHOD_SECTION => method_section(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::COMPOSE => compose(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::RANGE => range_edit(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::NONEMPTY_BRACKETS => {
            nonempty_brackets(text, from, to).map(|e| vec![e])
        }
        stitchwort_elab::lint::VEC_BRACKETS => vec_brackets(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::SET_OPERATOR => set_operator_edit(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::SUM_BY => {
            sum_by_edit(text, from, to, "sumBy", data).map(|e| vec![e])
        }
        stitchwort_elab::lint::PRODUCT_BY => {
            sum_by_edit(text, from, to, "productBy", None).map(|e| vec![e])
        }
        stitchwort_elab::lint::FLAT_MAP => {
            sum_by_edit(text, from, to, "flatMap", None).map(|e| vec![e])
        }
        stitchwort_elab::lint::NON_EMPTY_METHOD => {
            non_empty_method_edit(text, from, to).map(|e| vec![e])
        }
        stitchwort_elab::lint::GET_OR => get_or_edit(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::LET_ELSE => let_else_edit(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::CONDITIONAL_ITEM => {
            conditional_item_edit(text, from, to).map(|e| vec![e])
        }
        stitchwort_elab::lint::MEMBERSHIP | stitchwort_elab::lint::MEMBERSHIP_LIST => {
            membership_edit(text, from, to).map(|e| vec![e])
        }
        stitchwort_elab::lint::GENERATOR_TO_LIST => {
            generator_to_list(text, from, to).map(|e| vec![e])
        }
        stitchwort_elab::lint::LAMBDA_BRACKETS => lambda_brackets(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::REDUNDANT_BRACKETS => {
            redundant_brackets(text, from, to).map(|e| vec![e])
        }
        stitchwort_elab::lint::UNUSED_PATTERN => unused_pattern(text, from, to, data?),
        stitchwort_elab::lint::GUARD_REPEAT => guard_repeat(text, from, to, data?),
        stitchwort_elab::lint::BOUNDED_FORALL => bounded_forall(text, from, to, data? == "typed"),
        stitchwort_elab::lint::SUBSET => subset_edit(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::UNUSED_ABILITY => unused_ability(text, from, to),
        stitchwort_elab::lint::UNUSED_IMPORT => unused_import(text, from, to),
        stitchwort_elab::lint::IF_NAME_UNUSED => if_name_unused(text, from, to, data?),
        stitchwort_elab::lint::THEN_UNUSED => then_unused(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::BOOL_FALSE_PROP => bool_false_prop(text, from, to).map(|e| vec![e]),
        stitchwort_elab::lint::ARITHMETIC_REDUNDANT => arithmetic_redundant(text, from, to, data?),
        stitchwort_elab::lint::PROOF_CHAIN => chain_as_calc(text, from, to, data?),
        _ => clause_lambda(text, code, from, to),
    }
}

/// The range `from..to` of the text of `tokens` with the brackets that close or
/// open in it whole: an expression's span leaves out the brackets round its
/// first or last part.
fn in_whole_brackets(
    tokens: &[stitchwort_syntax::Token],
    from: usize,
    to: usize,
) -> Option<(usize, usize)> {
    use stitchwort_syntax::Tok;
    let opens = |t: &Tok| matches!(t, Tok::LParen | Tok::LBracket | Tok::LBrace);
    let closes = |t: &Tok| matches!(t, Tok::RParen | Tok::RBracket | Tok::RBrace);
    let first = tokens.partition_point(|t| (t.span.start as usize) < from);
    let last = tokens.partition_point(|t| (t.span.start as usize) < to);
    let (mut opened, mut closed) = (0, 0);
    for token in tokens.get(first..last)? {
        if opens(&token.tok) {
            opened += 1;
        } else if closes(&token.tok) {
            match opened {
                0 => closed += 1,
                _ => opened -= 1,
            }
        }
    }
    let before = tokens.get(first.checked_sub(closed)?..first)?;
    let after = tokens.get(last..last + opened)?;
    let whole = before.iter().all(|t| opens(&t.tok)) && after.iter().all(|t| closes(&t.tok));
    whole.then(|| {
        (
            before.first().map_or(from, |t| t.span.start as usize),
            after.last().map_or(to, |t| t.span.end as usize),
        )
    })
}

/// The edit that writes the nest of `trans` at `from..to` as the `calc` that the
/// checker found it to be (`data`, from `proof_chain::note_calc` of the
/// elaborator), as the formatter lays it out in its declaration. None if a
/// comment between the proofs would be lost.
fn chain_as_calc(text: &str, from: usize, to: usize, data: &str) -> Option<Vec<Edit>> {
    let starts = line_starts(text);
    let line = starts.partition_point(|&s| s <= from).checked_sub(1)?;
    let all: Vec<&str> = text.lines().collect();
    let (above, below) = declaration_lines(&all, line);
    let begin = *starts.get(above)?;
    let end = starts.get(below).copied().unwrap_or(text.len());
    let file = SourceMap::new().next_id();
    let tokens = |text: &str| stitchwort_syntax::lex_recovering(file, text).tokens;
    let old = tokens(text.get(begin..end)?);
    let widened = |a: usize, b: usize| {
        let (a, b) = in_whole_brackets(&old, a.checked_sub(begin)?, b.checked_sub(begin)?)?;
        Some((begin + a, begin + b))
    };

    let written = from;
    let (from, to) = widened(from, to)?;
    let mut lines = data.lines();
    let (rel, first) = (lines.next()?, lines.next()?);
    let mut calc = format!("calc {first}");
    let mut done = from;
    let indent = (text[starts[line]..].chars())
        .take_while(|c| *c == ' ')
        .count();
    let pad = " ".repeat(indent + 2);
    for step in lines {
        let mut parts = step.splitn(3, ' ');
        let mut offset = || Some(written + parts.next()?.parse::<usize>().ok()?);
        let (a, b) = widened(offset()?, offset()?)?;
        let term = parts.next()?;
        if text.get(done..a)?.contains("--") || b > to {
            return None;
        }
        done = b;
        let proof = text.get(a..b)?;
        // The lines of one written over several may be to the left of the step.
        let proof = match proof.contains('\n') {
            true => format!("({proof})"),
            false => proof.to_string(),
        };
        calc.push_str(&format!("\n{pad}_ {rel} {term} := {proof}"));
    }
    if text.get(done..to)?.contains("--") {
        return None;
    }

    let after = format!("{}{calc}{}", text.get(begin..from)?, text.get(to..end)?);
    let printed = stitchwort_fmt::format(&after).ok()?;
    let (new, laid) = (tokens(&after), tokens(&printed));
    let begins = new.partition_point(|t| (t.span.start as usize) < from - begin);
    let ends = new.partition_point(|t| (t.span.start as usize) < from - begin + calc.len());
    // The formatter may drop brackets, never in front of the `calc`.
    let kept = laid.len().checked_sub(new.len() - ends)?;
    let same = |a: &[stitchwort_syntax::Token], b: &[stitchwort_syntax::Token]| {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.tok == b.tok)
    };
    if kept <= begins
        || !same(&new[..begins], laid.get(..begins)?)
        || !same(&new[ends..], &laid[kept..])
    {
        return None;
    }
    // With the space before it, where the formatter puts it on another line.
    let gap = |tokens: &[stitchwort_syntax::Token], text: &str| -> Option<usize> {
        let before = tokens.get(begins.checked_sub(1)?)?.span.end as usize;
        let here = tokens.get(begins)?.span.start as usize;
        text.get(before..here)?.trim().is_empty().then_some(before)
    };
    let until = laid[kept - 1].span.end as usize;
    let (start, new_text) = match (gap(&new, &after), gap(&laid, &printed)) {
        (Some(a), Some(b)) => (begin + a, printed.get(b..until)?),
        _ => (from, printed.get(laid[begins].span.start as usize..until)?),
    };
    Some(vec![Edit {
        range: span(text, start, to),
        new_text: new_text.to_string(),
    }])
}

/// The byte range of each item of the `arithmetic [...]` list in `written`,
/// whose last byte before `omega_end` is the closing `]`. An expression's
/// span leaves out the brackets round its last (or only) argument, and
/// round a parenthesised item, so each range is widened to the list's
/// commas and brackets: it starts after the `[` or `,` before it and ends
/// before the `,` or `]` after it. None if the text doesn't fit.
fn arithmetic_item_ranges(
    written: &str,
    facts: &[stitchwort_syntax::ast::Expr],
    omega_end: usize,
) -> Option<Vec<(usize, usize)>> {
    let close = written.get(..omega_end)?.trim_end().len().checked_sub(1)?;
    if written.as_bytes().get(close) != Some(&b']') {
        return None;
    }
    let starts: Vec<usize> = facts.iter().map(|f| f.span().start as usize).collect();
    let mut ranges = Vec::new();
    for (i, &start) in starts.iter().enumerate() {
        let mut from = start;
        // Back over the `(` the item's span leaves out, to the `[` or `,`.
        loop {
            let before = written.get(..from)?.trim_end();
            match before.as_bytes().last()? {
                b'[' | b',' => break,
                b'(' => from = before.len() - 1,
                _ => return None,
            }
        }
        // The item ends before the `,` that precedes the next item (past
        // any `(` its span leaves out), or before the list's `]`.
        let limit = match starts.get(i + 1) {
            Some(&next) => {
                let mut n = next;
                loop {
                    let before = written.get(..n)?.trim_end();
                    match before.as_bytes().last()? {
                        b',' => break before.len() - 1,
                        b'(' => n = before.len() - 1,
                        _ => return None,
                    }
                }
            }
            None => close,
        };
        let end = written.get(..limit)?.trim_end().len();
        if end <= from {
            return None;
        }
        ranges.push((from, end));
    }
    Some(ranges)
}

/// The edit for `L-ARITHMETIC-REDUNDANT` on the `arithmetic [...]` at
/// `from..to`, `data` being the positions of the items to drop (`0 2`): they
/// go, and a list left empty goes with its brackets, leaving `arithmetic`, as
/// does one written empty (`data` is empty then). None if the text there isn't an `arithmetic` list of that many items.
fn arithmetic_redundant(text: &str, from: usize, to: usize, data: &str) -> Option<Vec<Edit>> {
    use stitchwort_syntax::ast::Expr;
    let line_start = text.get(..from)?.rfind('\n').map_or(0, |i| i + 1);
    let column = text.get(line_start..from)?.chars().count();
    let written = format!("{}{}", " ".repeat(column), text.get(from..to)?);
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.clone());
    let parsed = stitchwort_syntax::parse_expression(file, &written).ok()?;
    let Expr::Omega { facts, span: omega } = &parsed else {
        return None;
    };
    let omega = *omega;
    let dropped: Vec<usize> = data
        .split_whitespace()
        .map(str::parse)
        .collect::<Result<_, _>>()
        .ok()?;
    if dropped.is_empty() != facts.is_empty() || dropped.iter().any(|&i| i >= facts.len()) {
        return None;
    }
    let spans = arithmetic_item_ranges(&written, facts, omega.end as usize)?;
    let kept: Vec<&str> = (spans.iter().enumerate())
        .filter(|(i, _)| !dropped.contains(i))
        .map(|(_, f)| written.get(f.0..f.1))
        .collect::<Option<_>>()?;
    let (start, end, new_text) = if kept.is_empty() {
        let keyword = omega.start as usize + "arithmetic".len();
        if !written
            .get(omega.start as usize..)?
            .starts_with("arithmetic")
        {
            return None;
        }
        (keyword, omega.end as usize, String::new())
    } else {
        (spans.first()?.0, spans.last()?.1, kept.join(", "))
    };
    Some(vec![Edit {
        range: span(text, from + start - column, from + end - column),
        new_text,
    }])
}

/// The edits for `L-IF-NAME-UNUSED` on the `h:` at `from..to` of an `if h:
/// cond …` (nested or a line of a block): `h: ` goes, and so does each `h`
/// listed in an `arithmetic [...]` of the branches, which `data` locates (see
/// `if_name_unused_diagnostic`); a list left empty goes with its brackets,
/// leaving `arithmetic`. None if the text there isn't a name and a colon, or
/// a list no longer reads as `data` says (it has changed since).
fn if_name_unused(text: &str, from: usize, to: usize, data: &str) -> Option<Vec<Edit>> {
    let written = text.get(from..to)?;
    let name = written.trim_end_matches(':').trim_end();
    let after = text.get(from + name.len()..)?;
    let colon = after.trim_start().strip_prefix(':')?;
    let end = text.len() - colon.len();
    let spaces = colon.len() - colon.trim_start_matches([' ', '\t']).len();
    let mut edits = vec![Edit {
        range: span(text, from, end + spaces),
        new_text: String::new(),
    }];
    for list in data.split(';').filter(|l| !l.is_empty()) {
        let mut parts = list.split(' ');
        let start: usize = parts.next()?.parse().ok()?;
        let stop: usize = parts.next()?.parse().ok()?;
        let positions = parts.next()?.replace(',', " ");
        edits.extend(arithmetic_redundant(text, start, stop, &positions)?);
    }
    Some(edits)
}

/// The edit for `L-THEN-UNUSED` on the `t` of a `cases then t` at `from..to`:
/// `then t` goes, with the brackets round `t` that its span leaves out. None
/// where a comment sits before `then` on its line or between it and `t`.
fn then_unused(text: &str, from: usize, to: usize) -> Option<Edit> {
    let mut before = text.get(..from)?.trim_end();
    let mut end = to;
    while let Some(outside) = before.strip_suffix('(') {
        let after = text.get(end..)?;
        let rest = after.trim_start().strip_prefix(')')?;
        end = text.len() - rest.len();
        before = outside.trim_end();
    }
    let kept = before.strip_suffix("then")?.trim_end();
    let line = kept.rsplit('\n').next().unwrap_or("");
    (!line.contains("--")).then(|| Edit {
        range: span(text, kept.len(), end),
        new_text: String::new(),
    })
}

/// The edit for `L-UNUSED-IMPORT` on the import item at `from..to` (`x`, or
/// `x as y`): the item and the comma after it; for the last of the list, the
/// comma before it instead; for the only one, the whole `import`, with the
/// rest of its line when nothing else is on it. None where a comment sits
/// between the item and its neighbours.
fn unused_import(text: &str, from: usize, to: usize) -> Option<Vec<Edit>> {
    let before = text.get(..from)?.trim_end();
    let after = text.get(to..)?;
    let rest = after.trim_start();
    let gap = after.len() - rest.len();
    let remove = |start: usize, end: usize| {
        Some(vec![Edit {
            range: span(text, start, end),
            new_text: String::new(),
        }])
    };
    if let Some(rest) = rest.strip_prefix(',') {
        let spaces = rest.len() - rest.trim_start().len();
        return remove(from, to + gap + 1 + spaces);
    }
    if !rest.starts_with(')') {
        return None;
    }
    if before.ends_with(',') {
        return remove(before.len() - 1, to);
    }
    // The only item: `import Path (item)` goes.
    let path = before.strip_suffix('(')?.trim_end();
    let start = path.rfind("import")?;
    let named = |c: char| c.is_alphanumeric() || c == '.' || c == '_';
    let line_start = text[..start].rfind('\n').map_or(0, |i| i + 1);
    if !path[start + "import".len()..].trim().chars().all(named)
        || !text[line_start..start].trim().is_empty()
    {
        return None;
    }
    let mut end = to + gap + 1;
    let tail = text.get(end..)?;
    let line = tail.split_inclusive('\n').next().unwrap_or("");
    let (mut start, blank) = (start, line.trim().is_empty());
    if blank {
        start = line_start;
        end += line.len();
    }
    remove(start, end)
}

/// The edits for `L-UNUSED-ABILITY` on the ability at `from..to`: the ability
/// and one of its commas, or, when it is the row's only ability, the row's
/// braces too (the empty row is the plain type), and the brackets round the
/// rest of the type when the row was the only thing outside them.
fn unused_ability(text: &str, from: usize, to: usize) -> Option<Vec<Edit>> {
    let before = text.get(..from)?;
    let after = text.get(to..)?;
    let rest = after.trim_start();
    let gap = after.len() - rest.len();
    // Not the last of the row: its comma goes, and the space after it.
    if let Some(rest) = rest.strip_prefix(',') {
        let spaces = rest.len() - rest.trim_start().len();
        return Some(vec![Edit {
            range: span(text, from, to + gap + 1 + spaces),
            new_text: String::new(),
        }]);
    }
    let trimmed = before.trim_end();
    let start = trimmed.len();
    if trimmed.ends_with('{') && rest.starts_with('}') {
        // The row's only ability: the braces go, with the space after them.
        let mut end = to + gap + 1;
        let tail = text.get(end..)?;
        end += tail.len() - tail.trim_start_matches([' ', '\t']).len();
        // When the row was the only thing outside a bracketed type that
        // ends the signature, its brackets go too: `{Fail} (Nat → Nat)` is
        // `Nat → Nat`, not `(Nat → Nat)`. Tuples, units and anything with
        // more type after the bracket keep theirs.
        let close = text
            .get(end..)
            .and_then(|after| after.strip_prefix('('))
            .and_then(|inside| {
                let mut depth = 1usize;
                let mut comma = false;
                let mut nonzero = false;
                for (i, c) in inside.char_indices() {
                    match c {
                        '(' => {
                            depth += 1;
                            nonzero = true;
                        }
                        ')' => {
                            depth -= 1;
                            if depth == 0 {
                                let after = inside[i + 1..].trim_start_matches([' ', '\t']);
                                let ends = after.is_empty()
                                    || after.starts_with(":=")
                                    || after.starts_with('=')
                                    || after.starts_with('\n');
                                return (ends && nonzero && !comma).then_some(end + 1 + i);
                            }
                        }
                        ',' if depth == 1 => comma = true,
                        c if !c.is_whitespace() => nonzero = true,
                        _ => {}
                    }
                }
                None
            });
        if let Some(close) = close {
            return Some(vec![
                Edit {
                    range: span(text, start - 1, end + 1),
                    new_text: String::new(),
                },
                Edit {
                    range: span(text, close, close + 1),
                    new_text: String::new(),
                },
            ]);
        }
        return Some(vec![Edit {
            range: span(text, start - 1, end),
            new_text: String::new(),
        }]);
    }
    // The last of several: the comma before it goes.
    if trimmed.ends_with(',') {
        return Some(vec![Edit {
            range: span(text, start - 1, to),
            new_text: String::new(),
        }]);
    }
    None
}

/// The edits for `L-GUARD-REPEAT` on the arm at `from..to`, `data` being
/// `a b`: `b`'s binder written `a`, `a = b` out of the guard (with the `if`
/// when it was all of it), and, when the range runs to the end of the
/// arm's body, each use of `b` there and in the rest of the guard written
/// `a`. `None` if the text there no longer reads as that arm.
fn guard_repeat(text: &str, from: usize, to: usize, data: &str) -> Option<Vec<Edit>> {
    guard_repeat_plan(text, from, to, Some(data)).map(|(edits, _)| edits)
}

/// [`guard_repeat`]'s edits, and whether they leave the same term: not
/// where `b` is renamed in the arm's uses, or the guard was `b = a`
/// (`data` of `None` accepts any names).
fn guard_repeat_plan(
    text: &str,
    from: usize,
    to: usize,
    data: Option<&str>,
) -> Option<(Vec<Edit>, bool)> {
    use stitchwort_syntax::ast::Expr;
    let written = text.get(from..to)?;
    // The arm sits at its own column, as a layout-reading parse needs.
    let column = text[..from].rfind('\n').map_or(from, |i| from - i - 1);
    let head = format!("match\n{}", " ".repeat(column.max(1)));
    // A range that reaches the body parses as it is; one that stops at the
    // guard needs a body.
    let parse = |source: String| {
        let mut sources = SourceMap::new();
        let file = sources.add("fix", source.clone());
        stitchwort_syntax::parse_expression(file, &source).ok()
    };
    let (parsed, whole) = match parse(format!("{head}{written}")) {
        Some(parsed) => (parsed, true),
        None => (parse(format!("{head}{written} => 0"))?, false),
    };
    // A clause lambda, `match | …`, is a lambda of a `match` on its parameters.
    let Expr::Lam(_, body, _) = &parsed else {
        return None;
    };
    let Expr::Match { alts, .. } = &**body else {
        return None;
    };
    let [alt] = alts.as_slice() else {
        return None;
    };
    let shape =
        stitchwort_elab::lint_guard_repeat::shape(&alt.patterns, alt.guard.as_ref(), &|_| false)?;
    if data.is_some_and(|data| data != format!("{} {}", shape.a.text, shape.b.text)) {
        return None;
    }
    let (a, b) = (shape.a.text.as_str(), shape.b.text.as_str());
    let at = |offset: u32| (offset as usize).checked_sub(head.len()).map(|o| from + o);
    let edit = |start: usize, end: usize, new_text: &str| Edit {
        range: span(text, start, end),
        new_text: new_text.to_string(),
    };
    let binder = (at(shape.b.span.start)?, at(shape.b.span.end)?);
    let (conjunct, guard) = (shape.conjunct, shape.guard);
    let (conjunct_start, conjunct_end) = (at(conjunct.start)?, at(conjunct.end)?);
    let (guard_start, guard_end) = (at(guard.start)?, at(guard.end)?);
    if text.get(binder.0..binder.1)? != b || !text.get(guard_start..)?.starts_with("if") {
        return None;
    }
    let after = text.get(conjunct_end..guard_end)?;
    let mut edits = vec![edit(binder.0, binder.1, a)];
    if shape.rest.is_some() {
        // `a = b ∧ rest`: the conjunct and its operator go.
        let tail = after.trim_start();
        let tail = tail.strip_prefix("&&").or_else(|| tail.strip_prefix('∧'))?;
        let end = guard_end - tail.trim_start().len();
        edits.push(edit(conjunct_start, end, ""));
    } else if after.trim().is_empty()
        && text.get(guard_start + 2..conjunct_start)?.trim().is_empty()
    {
        // The whole guard: the `if` and the space before it.
        let start = text.get(..guard_start)?.trim_end().len();
        edits.push(edit(start, guard_end, ""));
    } else {
        return None;
    }
    let mut renamed = false;
    if whole {
        let still: Vec<&Expr> = shape.rest.into_iter().chain(alt.body.as_ref()).collect();
        for n in stitchwort_elab::lint_guard_repeat::renamed_uses(&still, b, a)? {
            let (start, end) = (at(n.span.start)?, at(n.span.start)? + b.len());
            if text.get(start..end)? != b {
                return None;
            }
            edits.push(edit(start, end, a));
            renamed = true;
        }
    }
    Some((edits, !renamed && !shape.reversed))
}

/// `data` (`_`, or `name = _` for a record field written by its name alone)
/// for the unused pattern variable at `from..to`. `None` if the text there
/// isn't that name (it has changed since).
fn unused_pattern(text: &str, from: usize, to: usize, data: &str) -> Option<Vec<Edit>> {
    let name = text.get(from..to)?;
    let named = !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '\'');
    (named && (data == "_" || data.starts_with(name))).then(|| {
        vec![Edit {
            range: span(text, from, to),
            new_text: data.to_string(),
        }]
    })
}

/// `text` on one line, if it can be: a line break and the indentation after
/// it become one space. None if a comment could swallow the rest, or what
/// is written there reads its layout by column.
pub(crate) fn on_one_line(text: &str, layout_free: bool) -> Option<String> {
    if !text.contains('\n') {
        return Some(text.to_string());
    }
    if !layout_free || text.contains("--") {
        return None;
    }
    let mut out = String::new();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\n' {
            out.truncate(out.trim_end().len());
            while chars.peek().is_some_and(|c| c.is_whitespace()) {
                chars.next();
            }
            out.push(' ');
        } else {
            out.push(c);
        }
    }
    Some(out)
}

/// The list comprehension for the `flatMap` nest at `from..to` that
/// `comprehension` reported: `[for p in xs, q in ys, if c => e]`, each piece
/// kept as written, so the nest's term is the comprehension's
/// (docs/proposals/comprehensions.md §4.1). `None` if the text there isn't
/// such a nest (it has changed since), or a piece can't be moved.
fn comprehension(text: &str, from: usize, to: usize) -> Option<Edit> {
    let (from, to) = bracket_range(text, from, to)?;
    Some(Edit {
        range: span(text, from, to),
        new_text: comprehension_text(text, from, to)?,
    })
}

/// The text of [`comprehension`]'s rewrite of the nest at `from..to`, for
/// a hint to quote (`hint_quote`).
pub(crate) fn comprehension_text(text: &str, from: usize, to: usize) -> Option<String> {
    use stitchwort_core::registry::Builtin;
    use stitchwort_elab::lint_comprehension::{Qualifier, comprehension as nest_of, layout_free};
    use stitchwort_syntax::ast::Expr;
    let (from, to) = bracket_range(text, from, to)?;
    let (padded, expr) = parse_where_it_stands(text, from, to)?;
    let ctor = |e: &Expr, b: Builtin| {
        matches!(e, Expr::Var(n) if matches!(
            (b, n.text.as_str()),
            (Builtin::Some, "Some" | "Std.Option.Some") | (Builtin::None, "None" | "Std.Option.None")
        ))
    };
    let nest = nest_of(&expr, &|_, _| true, &ctor)?;
    // A piece's text: its span lacks the brackets that open before it and
    // close after it, which `bracket_range` gives back.
    let written = |span: stitchwort_syntax::Span, layout_free: bool| {
        let (a, b) = bracket_range(&padded, span.start as usize, span.end as usize)?;
        on_one_line(padded.get(a..b)?, layout_free)
    };
    let mut parts = Vec::new();
    for qualifier in &nest.qualifiers {
        match qualifier {
            Qualifier::Generator {
                pattern,
                source,
                some,
            } => {
                let source_text =
                    generator_source(source, written(source.span(), layout_free(source))?);
                let mark = if *some { "some " } else { "" };
                parts.push(format!(
                    "{mark}{} in {source_text}",
                    written(*pattern, true)?
                ));
            }
            Qualifier::Guard(cond) => {
                parts.push(format!("if {}", written(cond.span(), layout_free(cond))?));
            }
        }
    }
    let result = written(nest.result.span(), layout_free(nest.result))?;
    let spread = if nest.spread { ".." } else { "" };
    let new_text = format!("[for {} => {spread}{result}]", parts.join(", "));
    // Whatever the pieces were, what is written must read as a comprehension.
    let mut sources = SourceMap::new();
    let file = sources.add("fix", new_text.clone());
    let parsed = stitchwort_syntax::parse_expression(file, &new_text).ok()?;
    let comprehension_written = matches!(&parsed, Expr::App(..));
    comprehension_written.then_some(new_text)
}

/// A generator's source as written after `in`: read at range precedence,
/// so only a name, a call or a literal goes in as it is.
pub(crate) fn generator_source(source: &stitchwort_syntax::ast::Expr, text: String) -> String {
    use stitchwort_syntax::ast::Expr;
    let plain = matches!(
        source,
        Expr::Var(_)
            | Expr::Field(..)
            | Expr::App(..)
            | Expr::List(..)
            | Expr::Tuple(..)
            | Expr::Record { .. }
            | Expr::Bracketed(..)
            | Expr::Num(..)
            | Expr::Str(..)
            | Expr::Char(..)
    );
    // A pipe, even one written as a method section, is bracketed.
    if (!plain || text.contains("|>")) && !wholly_bracketed(&text) {
        format!("({text})")
    } else {
        text
    }
}

/// `text[from..to]` parsed as an expression where it stands, with the
/// padding that keeps its layout columns, and the expression.
pub(crate) fn parse_where_it_stands(
    text: &str,
    from: usize,
    to: usize,
) -> Option<(String, stitchwort_syntax::ast::Expr)> {
    let written = text.get(from..to)?;
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    let padded = format!("{pad}{written}");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let expr = stitchwort_syntax::parse_expression(file, &padded).ok()?;
    Some((padded, expr))
}

/// `Set.insertNew` for `if s.contains k then a else … s.insert k …`.
fn insert_new(text: &str, from: usize, to: usize) -> Option<Edit> {
    let (padded, expr) = parse_where_it_stands(text, from, to)?;
    let shape = stitchwort_elab::lint::insert_new_shape(&expr, &|_| true, &|_| true)?;
    let at = |s: stitchwort_syntax::Span| padded.get(s.start as usize..s.end as usize);
    let (key, then) = (at(shape.key)?, at(shape.then)?);
    let key = if key.contains(char::is_whitespace) && !key.starts_with('(') {
        format!("({key})")
    } else {
        key.to_string()
    };
    // The `else` arm with each `insert` call replaced by the new set, which
    // the `Some` arm names as the old one.
    let (start, end) = (shape.otherwise.start as usize, shape.otherwise.end as usize);
    let mut otherwise = padded.get(start..end)?.to_string();
    for call in shape.inserts.iter().rev() {
        let (mut a, mut b) = (call.start as usize - start, call.end as usize - start);
        // The brackets around a call that is now a name go too.
        if a > 0 && otherwise[..a].ends_with('(') && otherwise[b..].starts_with(')') {
            (a, b) = (a - 1, b + 1);
        }
        otherwise.replace_range(a..b, &shape.set);
    }
    let column = text[..from].rfind('\n').map_or(from, |i| from - i - 1);
    let indent = " ".repeat(column + 2);
    let set = &shape.set;
    let scrutinee = if shape.dotted {
        format!("{set}.insertNew {key}")
    } else {
        format!("Set.insertNew {set} {key}")
    };
    let new_text = format!(
        "match {scrutinee} with\n{indent}| None => {then}\n{indent}| Some {set} => {otherwise}"
    );
    Some(Edit {
        range: span(text, from, to),
        new_text,
    })
}

/// A call whose literal arguments are named: `data` lists them as
/// `position:name` (the position among the positional arguments).
fn named_arguments(text: &str, from: usize, to: usize, data: &str) -> Option<Vec<Edit>> {
    use stitchwort_syntax::ast::Expr;
    // The call's span stops before the bracket that closes a last argument
    // written in brackets.
    let (from, to) = bracket_range(text, from, to)?;
    let (padded, expr) = parse_where_it_stands(text, from, to)?;
    let pad = padded.len() - (to - from);
    let (_, args) = stitchwort_elab::lint::call_parts(&expr);
    let positional: Vec<&Expr> = (args.into_iter())
        .filter(|a| !matches!(a, Expr::NamedArg(..)))
        .collect();
    let mut edits = Vec::new();
    for item in data.split_whitespace() {
        let (index, name) = item.split_once(':')?;
        let arg = positional.get(index.parse::<usize>().ok()?)?.span();
        let (a, b) = (arg.start as usize, arg.end as usize);
        edits.push(Edit {
            range: span(text, from + a - pad, from + b - pad),
            new_text: format!("({name} := {})", padded.get(a..b)?),
        });
    }
    (!edits.is_empty()).then_some(edits)
}

/// The end of the expression that starts at `from` and was reported to end
/// at `to`, with the closing brackets its span leaves out: a span stops
/// before the `)` of a last argument written in brackets.
fn through_brackets(text: &str, from: usize, to: usize) -> Option<usize> {
    let written = without_literals(text.get(from..to)?);
    let mut open = written.matches('(').count() as isize - written.matches(')').count() as isize;
    let mut end = to;
    while open > 0 {
        let rest = &text[end..];
        let skipped = rest.len() - rest.trim_start_matches(' ').len();
        if !rest[skipped..].starts_with(')') {
            return None;
        }
        end += skipped + 1;
        open -= 1;
    }
    Some(end)
}

/// Whether an operand written as `e` needs brackets as the operand of a
/// range, which binds more loosely than `++` and arithmetic.
fn loose_in_range(e: &stitchwort_syntax::ast::Expr) -> bool {
    use stitchwort_syntax::ast::{BinOp, Expr};
    !match e {
        Expr::Binary(op, ..) => matches!(
            op,
            BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Mod
                | BinOp::Append
                | BinOp::Union
                | BinOp::Intersect
        ),
        Expr::Var(_)
        | Expr::Num(..)
        | Expr::App(..)
        | Expr::Field(..)
        | Expr::List(..)
        | Expr::Bracketed(..)
        | Expr::Str(..)
        | Expr::Char(..)
        | Expr::Interpolated(..)
        | Expr::Unit(_)
        | Expr::Record { .. } => true,
        _ => false,
    }
}

/// The range for the call `List.range a b` at `from..to`: `a ..< b`, and
/// `a ..= b` where the end is written `b + 1`. An operand that binds more
/// loosely than a range, and the whole range where it is an operand of `++`
/// or arithmetic, get brackets. `None` if the text there isn't such a call
/// (it has changed since), or runs over several lines.
fn range_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::{BinOp, Expr};
    let (from, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    if written.contains('\n') {
        return None;
    }
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let (start, end) = stitchwort_elab::lint::range_args(&expr)
        .or_else(|| stitchwort_elab::lint::range_from_args(&expr))?;
    let (end, symbol) = match end {
        Expr::Binary(BinOp::Add, left, one, _) if matches!(&**one, Expr::Num(n, _) if n.bits() == 1) => {
            (&**left, "..=")
        }
        other => (other, "..<"),
    };
    let operand = |e: &Expr| range_operand(written, e);
    let range = format!("{} {symbol} {}", operand(start)?, operand(end)?);
    Some(Edit {
        range: span(text, from, to),
        new_text: bracket_in_arithmetic(text, from, to, range),
    })
}

/// Whether the call at `from..to` is a `List.rangeFrom (b - a) a`, not a
/// `List.range a b`.
fn range_from_written(text: &str, from: usize, to: usize) -> bool {
    let Some((from, to)) = bracket_range(text, from, to) else {
        return false;
    };
    let Some(written) = text.get(from..to) else {
        return false;
    };
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    stitchwort_syntax::parse_expression(file, written)
        .is_ok_and(|expr| stitchwort_elab::lint::range_from_args(&expr).is_some())
}

/// The operand `e` of a range written in `written`, in brackets if it
/// binds more loosely than a range.
fn range_operand(written: &str, e: &stitchwort_syntax::ast::Expr) -> Option<String> {
    let (a, b) = (e.span().start as usize, e.span().end as usize);
    let (a, b) = bracket_range(written, a, b)?;
    let t = written.get(a..b)?;
    Some(if loose_in_range(e) {
        format!("({t})")
    } else {
        t.to_string()
    })
}

/// `range`, the text that replaces `from..to`, in brackets where an
/// operator written next to it binds tighter.
fn bracket_in_arithmetic(text: &str, from: usize, to: usize, range: String) -> String {
    let before = text[..from].trim_end_matches(' ');
    let after = text[to..].trim_start_matches(' ');
    let arithmetic = |s: &str, at_end: bool| {
        ["+", "-", "*", "/", "%", "++"].iter().any(|op| {
            if at_end {
                s.ends_with(op)
            } else {
                s.starts_with(op)
            }
        })
    };
    if arithmetic(before, true) || arithmetic(after, false) {
        format!("({range})")
    } else {
        range
    }
}

/// `x ∈ c`, or `x ∉ c` for a negation, for the membership written the long
/// way at `from..to` (`List.Mem x xs`, `c.contains x`, `c.contains x =
/// True`, each possibly under `!`). Operands that bind more loosely than the
/// operator, and the whole where an operator next to it binds tighter, get
/// brackets. An operand keeps the layout it is written in, over several
/// lines too: the formatter lays out the declaration after. `None` if the
/// text there isn't one (it has changed since).
fn membership_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    let (from, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let m = stitchwort_elab::lint::membership_parts(&expr)?;
    let operand = |e: &Expr| -> Option<String> {
        let (a, b) = (e.span().start as usize, e.span().end as usize);
        let (a, b) = bracket_range(written, a, b)?;
        let t = written.get(a..b)?;
        // A tuple's span leaves out its brackets, which `bracket_range`
        // takes back in: it needs no second pair.
        Some(if loose_in_range(e) && !wholly_bracketed(t) {
            format!("({t})")
        } else {
            t.to_string()
        })
    };
    let op = if m.negated { "∉" } else { "∈" };
    let membership = format!("{} {op} {}", operand(m.elem)?, operand(m.container)?);
    let before = text[..from].trim_end_matches(' ');
    let after = text[to..].trim_start_matches(' ');
    let tight_before =
        !(before.ends_with("=>") || before.ends_with("->") || before.ends_with(":="))
            && ["=", "<", ">", "+", "-", "*", "/", "%", "|>", "≠", "≤", "≥"]
                .iter()
                .any(|op| before.ends_with(op));
    let tight_after =
        !(after.starts_with("->") || after.starts_with("<->") || after.starts_with("||"))
            && [
                "=", "<", ">", "+", "-", "*", "/", "%", "|>", "!=", "≠", "≤", "≥",
            ]
            .iter()
            .any(|op| after.starts_with(op));
    Some(Edit {
        range: span(text, from, to),
        new_text: if tight_before || tight_after {
            format!("({membership})")
        } else {
            membership
        },
    })
}

/// `Void` for the `False` written at `from..to`, `Unit` for a `True`. `None`
/// if the text there is neither (it has changed since).
fn bool_false_prop(text: &str, from: usize, to: usize) -> Option<Edit> {
    let new_text = match text.get(from..to)? {
        "False" => "Void",
        "True" => "Unit",
        _ => return None,
    };
    Some(Edit {
        range: span(text, from, to),
        new_text: new_text.to_string(),
    })
}

/// `(a, b)` for the lambda parameter `((a, b))` at `from..to`: the outer
/// pair of brackets dropped. `None` if the text there isn't one (it has
/// changed since).
fn lambda_brackets(text: &str, from: usize, to: usize) -> Option<Edit> {
    let written = text.get(from..to)?;
    let inner = written.strip_prefix('(')?.strip_suffix(')')?;
    (inner.starts_with('(') && inner.ends_with(')')).then(|| Edit {
        range: span(text, from, to),
        new_text: inner.to_string(),
    })
}

/// The contents of the brackets `(x)` at `from..to`, which hold one piece:
/// the brackets and the blanks inside them dropped. `None` if the text there
/// isn't a pair of brackets round one line (it has changed since).
fn redundant_brackets(text: &str, from: usize, to: usize) -> Option<Edit> {
    let written = text.get(from..to)?;
    let inner = written.strip_prefix('(')?.strip_suffix(')')?.trim();
    (!inner.is_empty() && !written.contains('\n')).then(|| Edit {
        range: span(text, from, to),
        new_text: inner.to_string(),
    })
}

/// `xs` for the generator source `xs.toList` at `from..to`: a generator reads
/// a `NonEmptyList` through its `toList` itself. `None` if the text there
/// isn't one (it has changed since).
fn generator_to_list(text: &str, from: usize, to: usize) -> Option<Edit> {
    let written = text.get(from..to)?;
    let receiver = written
        .strip_suffix("toList")?
        .trim_end()
        .strip_suffix('.')?;
    let receiver = receiver.trim_end();
    (!receiver.is_empty()).then(|| Edit {
        range: span(text, from, to),
        new_text: receiver.to_string(),
    })
}

/// The subset `a ⊆ b` for the written `∀ (x ∈ a) => x ∈ b` at `from..to`,
/// the same term. An operand that binds more loosely than `⊆`, and the
/// whole where an operator next to it binds tighter or a bracket around it
/// is replaced too, get brackets. An operand keeps the layout it is
/// written in, over several lines too: the formatter lays out the
/// declaration after. `None` if the text there isn't one (it has changed
/// since).
fn subset_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    let (start, end) = bracket_range(text, from, to)?;
    let written = text.get(start..end)?;
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let mut inner = &expr;
    while let Expr::Bracketed(e, _) = inner {
        inner = e;
    }
    let fold = stitchwort_elab::lint::subset_fold(inner)?;
    let operand = |e: &Expr| -> Option<String> {
        let (a, b) = (e.span().start as usize, e.span().end as usize);
        let (a, b) = bracket_range(written, a, b)?;
        let t = written.get(a..b)?;
        Some(if loose_in_range(e) {
            format!("({t})")
        } else {
            t.to_string()
        })
    };
    let subset = format!("{} ⊆ {}", operand(fold.left)?, operand(fold.right)?);
    let before = text[..start].trim_end_matches(' ');
    let after = text[end..].trim_start_matches(' ');
    let tight_before =
        !(before.ends_with("=>") || before.ends_with("->") || before.ends_with(":="))
            && [
                "=", "<", ">", "+", "-", "*", "/", "%", "|>", "≠", "≤", "≥", "!", "¬",
            ]
            .iter()
            .any(|op| before.ends_with(op));
    let tight_after =
        !(after.starts_with("->") || after.starts_with("<->") || after.starts_with("||"))
            && [
                "=", "<", ">", "+", "-", "*", "/", "%", "|>", "!=", "≠", "≤", "≥",
            ]
            .iter()
            .any(|op| after.starts_with(op));
    // The brackets the range took in stand for the `⊆`'s own.
    let wrapped = start != from || end != to;
    Some(Edit {
        range: span(text, start, end),
        new_text: if tight_before || tight_after || wrapped {
            format!("({subset})")
        } else {
            subset
        },
    })
}

/// The bounded binder for the `∀ (x: T) => x ∈ c → P` or `∃ (x: T) => x ∈ c
/// ∧ P` at `from..to`: its last binder becomes `(x ∈ c)`, or `((x: T) ∈ c)`
/// where `typed`, and the premise and its `→` or `∧` go. The same term, so
/// the other binders and the body stay as written. `None` if the text there
/// isn't one, or its binder is one of a group (`(x y: T)`), which has no
/// single parenthesis of its own.
fn bounded_forall(text: &str, from: usize, to: usize, typed: bool) -> Option<Vec<Edit>> {
    use stitchwort_syntax::ast::Expr;
    let written = text.get(from..to)?;
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    // The `∀` or `∃` of a chain of binders that holds the premise.
    let mut at = &expr;
    let fold = loop {
        if let Some(fold) = stitchwort_elab::lint::bounded_fold(at) {
            break fold;
        }
        at = match at {
            Expr::Pi { cod, span, .. } if matches!(&**cod, Expr::Pi { span: s, .. } if s == span) => {
                cod
            }
            Expr::App(_, lambda) => match &**lambda {
                Expr::TypedLam(_, _, _, body, _) | Expr::Lam(_, body, _)
                    if matches!(&**body, Expr::App(..)) =>
                {
                    body
                }
                _ => return None,
            },
            _ => return None,
        };
    };
    let range_at = |e: &Expr| -> Option<(usize, usize)> {
        bracket_range(written, e.span().start as usize, e.span().end as usize)
    };
    let (a, b) = range_at(fold.range)?;
    let range = written.get(a..b)?;
    let range = if loose_in_range(fold.range) {
        format!("({range})")
    } else {
        range.to_string()
    };
    // The type's span stops before the bracket that closes its last
    // argument (`List (Fin 10)`), so the brackets are added back.
    let ty_range =
        |ty: &Expr| bracket_range(written, ty.span().start as usize, ty.span().end as usize);
    let name = (fold.name.span.start as usize, fold.name.span.end as usize);
    // The text the binder replaces, and the type it leaves behind for the
    // names of its group before it: `(n x: Nat)` is `(n: Nat) (x ∈ c)`.
    let (open, close, group_type) = match fold.ty {
        None => (name.0, name.1, None),
        Some(ty) => {
            let before = written.get(..name.0)?.trim_end();
            let after = ty_range(ty)?.1;
            let rest = written.get(after..)?;
            let skipped = rest.len() - rest.trim_start().len();
            rest[skipped..].starts_with(')').then_some(())?;
            let close = after + skipped + 1;
            if before.ends_with('(') {
                (before.len() - 1, close, None)
            } else {
                let head = before.rfind('(')?;
                let names = written.get(head + 1..before.len())?;
                (!names.is_empty()
                    && names
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == ' '))
                .then_some(())?;
                let ty = written.get(ty_range(ty)?.0..ty_range(ty)?.1)?;
                (before.len(), close, Some(ty))
            }
        }
    };
    let binder = match (fold.ty, typed) {
        (Some(ty), true) => {
            let ty = written.get(ty_range(ty)?.0..ty_range(ty)?.1)?;
            format!("(({}: {ty}) ∈ {range})", fold.name.text)
        }
        // A type that is the element type is dropped; `_` has nothing to keep.
        _ => format!("({} ∈ {range})", fold.name.text),
    };
    // Only `=>` between the binder and the premise: not a header's
    // parameter. The premise and the body may be in brackets their spans
    // stop inside, so the seam's brackets are skipped with its whitespace.
    let gap = written.get(close..fold.premise.span().start as usize)?;
    (seam_tokens(gap) == "=>").then_some(())?;
    let premise_end = fold.premise.span().end as usize;
    let seam = written.get(premise_end..fold.rest.span().start as usize)?;
    let joiner = ["→", "->", "∧", "&&"]
        .into_iter()
        .find(|joiner| seam_tokens(seam) == *joiner)?;
    // The premise and its joiner go; the body keeps its brackets as written.
    let joiner_at = seam.find(joiner)?;
    let binder = match group_type {
        Some(ty) => format!(": {ty}) {binder}"),
        None => binder,
    };
    Some(vec![
        Edit {
            range: span(text, from + open, from + close),
            new_text: binder,
        },
        Edit {
            range: span(
                text,
                from + close + gap.find("=>")? + "=>".len(),
                from + premise_end + joiner_at + joiner.len(),
            ),
            new_text: String::new(),
        },
    ])
}

/// `text` without whitespace or round brackets: the tokens of a seam
/// between a binder and its premise or body, whose spans stop inside the
/// brackets written around them.
fn seam_tokens(text: &str) -> String {
    text.chars()
        .filter(|c| !c.is_whitespace() && !matches!(c, '(' | ')'))
        .collect()
}

/// `a ∪ b` or `a ∩ b` for the `union` or `intersect` call written at
/// `from..to` (`a.union b`, `Set.union a b`). An operand that is more than a
/// name, a call, a field or a literal keeps its brackets, and the whole gets
/// them where an operator is next to it.
fn set_operator_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    let to = through_brackets(text, from, to)?;
    let written = text.get(from..to)?;
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let call = stitchwort_elab::lint::set_operator_parts(&expr)?;
    let operand = |e: &Expr| -> Option<String> {
        let (a, b) = (e.span().start as usize, e.span().end as usize);
        let (a, b) = bracket_range(written, a, b)?;
        let t = written.get(a..b)?;
        let plain = matches!(
            e,
            Expr::Var(_) | Expr::App(..) | Expr::Field(..) | Expr::Bracketed(..) | Expr::List(..)
        );
        Some(
            if plain && !t.contains('\n') || t.starts_with('(') && t.ends_with(')') {
                t.to_string()
            } else {
                format!("({t})")
            },
        )
    };
    let symbol = if call.union { "∪" } else { "∩" };
    let joined = format!("{} {symbol} {}", operand(call.left)?, operand(call.right)?);
    let before = text[..from].trim_end_matches(' ');
    let after = text[to..].trim_start_matches(' ');
    let next_to_operator = ["∪", "∩", "∈", "∉", "⊆", "++", "+", "-", "*", "/", "%", "="]
        .iter()
        .any(|op| before.ends_with(op) && !before.ends_with("=>") && !before.ends_with(":="))
        || ["∪", "∩", "∈", "∉", "⊆", "++", "+", "-", "*", "/", "%", "="]
            .iter()
            .any(|op| after.starts_with(op) && !after.starts_with("=>"));
    Some(Edit {
        range: span(text, from, to),
        new_text: if next_to_operator {
            format!("({joined})")
        } else {
            joined
        },
    })
}

/// `xs.sumBy f` (or `productBy` or `flatMap`, as `name` says) for the
/// `xs.map f |> .sum` (`.product`, `.concat`), `(xs.map f).sum` or `xs |> .map f |> .sum`
/// written at `from..to`: the receiver as written, the function
/// in brackets unless it is a name, a field, a section or already bracketed.
///
/// `own` is `set` or `map` where the checker saw that the sum is of a `Nat`
/// list made from a `Set`'s or `Map`'s `toList`: then the receiver's own
/// `sumBy` is written (`s.sumBy f`, `m.sumBy (key value => …)`), if the
/// function allows it, and else the list is kept.
fn sum_by_edit(text: &str, from: usize, to: usize, name: &str, own: Option<&str>) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    // A `(xs.map f).sum` is reported from inside its brackets.
    let (from, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let call = match name {
        "sumBy" => stitchwort_elab::lint::sum_by_parts(&expr)?,
        "productBy" => stitchwort_elab::lint::product_by_parts(&expr)?,
        _ => stitchwort_elab::lint::flat_map_parts(&expr)?,
    };
    let piece = |e: &Expr| -> Option<(String, bool)> {
        let (a, b) = (e.span().start as usize, e.span().end as usize);
        let (a, b) = bracket_range(written, a, b)?;
        let t = written.get(a..b)?;
        let plain = matches!(
            e,
            Expr::Var(_) | Expr::Field(..) | Expr::Bracketed(..) | Expr::List(..)
        ) || matches!(e, Expr::Lam(names, ..)
            if matches!(&names[..], [n] if n.text == stitchwort_syntax::ast::SECTION));
        // Not just `(` first and `)` last: `(j, x) => x * (j + k)` has both.
        Some((t.to_string(), plain || wholly_bracketed(t)))
    };
    if let Some(new_text) = own.and_then(|own| own_sum_by(written, &call, own, &piece)) {
        return Some(Edit {
            range: span(text, from, to),
            new_text,
        });
    }
    let (receiver, receiver_plain) = piece(call.receiver)?;
    let (function, function_plain) = piece(call.function)?;
    let receiver = if receiver_plain {
        receiver
    } else {
        format!("({receiver})")
    };
    let function = if function_plain {
        function
    } else {
        format!("({function})")
    };
    Some(Edit {
        range: span(text, from, to),
        new_text: format!("{receiver}.{name} {function}"),
    })
}

/// `s.sumBy f` for `(s.toList.map f).sum` of a `Set` (`own` is `set`), and
/// `m.sumBy (key value => …)` for a `Map` (`map`) whose function is a lambda
/// over the pair that only reads `.fst` and `.snd` of it. `written` is the
/// call as written; `piece` gives an expression's text and whether it needs
/// brackets as an operand.
fn own_sum_by(
    written: &str,
    call: &stitchwort_elab::lint::SumByCall<'_>,
    own: &str,
    piece: &dyn Fn(&stitchwort_syntax::ast::Expr) -> Option<(String, bool)>,
) -> Option<String> {
    use stitchwort_elab::lint::strip_brackets;
    use stitchwort_syntax::ast::Expr;
    let Expr::Field(set, to_list, _) = strip_brackets(call.receiver) else {
        return None;
    };
    if to_list.text != "toList" {
        return None;
    }
    let (receiver, plain) = piece(set)?;
    let receiver = if plain {
        receiver
    } else {
        format!("({receiver})")
    };
    let function = if own == "set" {
        let (function, plain) = piece(call.function)?;
        if plain {
            function
        } else {
            format!("({function})")
        }
    } else {
        let Expr::Lam(names, body, _) = strip_brackets(call.function) else {
            return None;
        };
        let [entry] = &names[..] else {
            return None;
        };
        if entry.text == stitchwort_syntax::ast::SECTION {
            return None;
        }
        let (a, b) = (body.span().start as usize, body.span().end as usize);
        let (a, b) = bracket_range(written, a, b)?;
        let body = pair_parts_renamed(written.get(a..b)?, &entry.text)?;
        format!("(key value => {body})")
    };
    Some(format!("{receiver}.sumBy {function}"))
}

/// `body` with the pair `entry`'s `entry.fst` written `key` and `entry.snd`
/// written `value`; none if `entry` is used any other way, or the body
/// already uses `key` or `value`.
fn pair_parts_renamed(body: &str, entry: &str) -> Option<String> {
    let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let mut out = String::new();
    let mut rest = body;
    let mut previous = ' ';
    while let Some(c) = rest.chars().next() {
        if !is_word(c) || is_word(previous) {
            out.push(c);
            previous = c;
            rest = &rest[c.len_utf8()..];
            continue;
        }
        let end = rest.find(|c: char| !is_word(c)).unwrap_or(rest.len());
        let word = &rest[..end];
        rest = &rest[end..];
        if word == "key" || word == "value" {
            return None;
        }
        if word == entry {
            if previous == '.' {
                return None;
            }
            let after = rest
                .strip_prefix(".fst")
                .map(|r| ("key", r))
                .or_else(|| rest.strip_prefix(".snd").map(|r| ("value", r)))?;
            if after.1.starts_with(is_word) {
                return None;
            }
            out.push_str(after.0);
            rest = after.1;
        } else {
            out.push_str(word);
        }
        previous = word.chars().last().unwrap_or(' ');
    }
    Some(out)
}

/// The `.toList` dropped from the call written at `from..to`, whatever the
/// method: `xs.toList.find p` and `(xs.toList).find p` become `xs.find p`,
/// `xs.toList |> .find p` becomes `xs |> .find p`, and `List.find xs.toList`
/// (the first application of a prefix call) becomes `xs.find`.
fn non_empty_method_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_elab::lint::{NonEmptyForm, non_empty_call};
    use stitchwort_syntax::ast::Expr;
    // A `(xs.toList).f` is reported from inside its brackets.
    let (from, to) = bracket_range(text, from, to)?;
    let original = text.get(from..to)?;
    // A section `.toList.f` has no receiver to parse: give it the name `x`
    // for the parse, and take it off the result again.
    let section = original.starts_with('.');
    let wrapped;
    let written = if section {
        wrapped = format!("x{original}");
        wrapped.as_str()
    } else {
        original
    };
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let call = non_empty_call(&expr)?;
    let (mut a, mut b) = (
        call.receiver.span().start as usize,
        call.receiver.span().end as usize,
    );
    // A bracketed receiver's span is inside its brackets.
    while written.get(..a)?.trim_end().ends_with('(')
        && written.get(b..)?.trim_start().starts_with(')')
    {
        a = written.get(..a)?.trim_end().len() - 1;
        b += written.get(b..)?.len() - written.get(b..)?.trim_start().len() + 1;
    }
    // `.toList` may follow the receiver after whitespace or a line break,
    // or be the section of a pipe.
    let tail = written.get(b..call.to_list.span.end as usize)?.trim_start();
    ((tail.starts_with('.') || tail.starts_with("|>")) && tail.ends_with("toList")).then_some(())?;
    let receiver = written.get(a..b)?;
    let new_text = match call.form {
        NonEmptyForm::Dot => format!("{receiver}.{}", call.method.text),
        NonEmptyForm::Pipe => {
            let Expr::Pipe(value, _) = &expr else {
                return None;
            };
            let (start, end) = (value.span().start as usize, value.span().end as usize);
            format!("{}{receiver}{}", written.get(..start)?, written.get(end..)?)
        }
        NonEmptyForm::Prefix => {
            let name = call.method.text.rsplit('.').next()?;
            if is_atom(receiver) {
                format!("{receiver}.{name}")
            } else {
                format!("({receiver}).{name}")
            }
        }
    };
    let new_text = if section {
        new_text.strip_prefix('x')?.to_string()
    } else {
        new_text
    };
    Some(Edit {
        range: span(text, from, to),
        new_text,
    })
}

/// `m.getOr key fallback` for the `m.get key |> .getOrElse fallback`,
/// `(m.get key).getOrElse fallback` or `Option.getOrElse (Map.get m key)
/// fallback` written at `from..to`: each piece as written, in brackets
/// unless it is a name, a field, a literal or already bracketed.
fn get_or_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    // A `(m.get key).getOrElse fb` is reported from inside its brackets.
    let (from, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let call = stitchwort_elab::lint::get_or_parts(&expr)?;
    let piece = |e: &Expr| -> Option<String> {
        let (a, b) = (e.span().start as usize, e.span().end as usize);
        let (a, b) = bracket_range(written, a, b)?;
        let t = written.get(a..b)?;
        let plain = matches!(
            e,
            Expr::Var(_)
                | Expr::Field(..)
                | Expr::Bracketed(..)
                | Expr::List(..)
                | Expr::Num(..)
                | Expr::Str(..)
                | Expr::Char(..)
                | Expr::Record { .. }
        ) || wholly_bracketed(t);
        Some(if plain {
            t.to_string()
        } else {
            format!("({t})")
        })
    };
    Some(Edit {
        range: span(text, from, to),
        new_text: format!(
            "{}.getOr {} {}",
            piece(call.map)?,
            piece(call.key)?,
            piece(call.fallback)?
        ),
    })
}

/// `let p := e else x` and the rest of the block one level out, for the
/// two-arm `match` written at `from..to` (`L-LET-ELSE`). The `let` goes
/// where the `match` is when it starts its line, else on a new line below,
/// indented 2 more than the line; the rest keeps its own layout, moved as a
/// whole to the `let`'s column. `None` if the way out or the pattern or
/// scrutinee takes more than a line, or the text isn't such a `match`.
fn let_else_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::{Expr, MatchKind};
    let (start, end) = bracket_range(text, from, to)?;
    if start != from {
        return None;
    }
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let prefix = &text[line_start..from];
    let pad: String = prefix.chars().map(|_| ' ').collect();
    let written = text.get(from..end)?;
    let m = format!("{pad}{written}");
    let at = pad.len();
    let mut sources = SourceMap::new();
    let file = sources.add("fix", m.clone());
    let expr = stitchwort_syntax::parse_expression(file, &m).ok()?;
    let Expr::Match {
        scrutinees,
        alts,
        kind: MatchKind::Match,
        ..
    } = &expr
    else {
        return None;
    };
    let [scrutinee] = &scrutinees[..] else {
        return None;
    };
    let [taken, out] = &alts[..] else {
        return None;
    };
    let offset = |s: stitchwort_syntax::Span| (s.start as usize, s.end as usize);
    m[at..].starts_with("match").then_some(())?;
    let with =
        offset(scrutinee.expr.span()).1 + m[offset(scrutinee.expr.span()).1..].find("with")?;
    let scrut = m.get(at + 5..with)?.trim();
    // The arm's own `|` is optional on the first arm.
    let after_bar = |alt: &stitchwort_syntax::ast::Alt| {
        let a = offset(alt.span).0;
        if m[a..].starts_with('|') { a + 1 } else { a }
    };
    let pstart = after_bar(taken);
    let arrow =
        offset(taken.patterns[0].span()).1 + m[offset(taken.patterns[0].span()).1..].find("=>")?;
    let pattern = m.get(pstart..arrow)?.trim();
    let first_end = alts.get(1).map(|a| offset(a.span).0)?;
    let body_text = |alt: &stitchwort_syntax::ast::Alt, is_first: bool| {
        let (b, _) = offset(alt.body.as_ref()?.span());
        let stop = if is_first { first_end } else { m.len() };
        m.get(b..stop).map(str::trim_end)
    };
    let rest_text = body_text(taken, true)?;
    let way_out = body_text(out, false)?.trim_end();
    if [scrut, pattern, way_out]
        .iter()
        .any(|t| t.contains('\n') || t.is_empty())
    {
        return None;
    }
    let rest_start = offset(taken.body.as_ref()?.span()).0;
    let rest_col = rest_start - m[..rest_start].rfind('\n').map_or(0, |i| i + 1);
    let (lead, col, range_from) = if prefix.trim().is_empty() {
        (String::new(), prefix.len(), from)
    } else {
        let indent = text[line_start..].len() - text[line_start..].trim_start().len();
        let blank = prefix.len() - prefix.trim_end().len();
        (
            format!("\n{}", " ".repeat(indent + 2)),
            indent + 2,
            from - blank,
        )
    };
    let mut lines = rest_text.split('\n');
    let mut moved = lines.next()?.to_string();
    for line in lines {
        moved.push('\n');
        if line.trim().is_empty() {
            continue;
        }
        if col >= rest_col {
            moved.push_str(&" ".repeat(col - rest_col));
            moved.push_str(line);
        } else {
            let cut = rest_col - col;
            moved.push_str(
                line.get(..cut)
                    .filter(|p| p.chars().all(|c| c == ' '))
                    .and(line.get(cut..))?,
            );
        }
    }
    Some(Edit {
        range: span(text, range_from, end),
        new_text: format!(
            "{lead}let {pattern} := {scrut} else {way_out}\n{}{moved}",
            " ".repeat(col)
        ),
    })
}

/// `if c => x` for the spread `..(if c then [x] else [])` written at
/// `from..to`, and for a `++` with such a conditional on a side, the list
/// `[..xs, if c => x]` (or the sides the other way round, or both guarded).
fn conditional_item_edit(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_elab::lint::{conditional_parts, strip_brackets};
    use stitchwort_syntax::ast::{BinOp, Expr};
    let (from, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    // Parsed inside brackets, which is where a spread is written.
    let spread = written.starts_with("..");
    let parsed = if spread {
        format!("[{written}]")
    } else {
        written.to_string()
    };
    let mut sources = SourceMap::new();
    let file = sources.add("fix", parsed.clone());
    let expr = stitchwort_syntax::parse_expression(file, &parsed).ok()?;
    let slice = |e: &Expr| -> Option<String> {
        let (a, b) = (e.span().start as usize, e.span().end as usize);
        let (a, b) = bracket_range(&parsed, a, b)?;
        parsed.get(a..b).map(|t| t.trim().to_string())
    };
    // The text of the item a conditional is, `if c => x`.
    let guarded = |e: &Expr| -> Option<String> {
        let c = conditional_parts(e)?;
        Some(format!("if {} => {}", slice(c.cond)?, slice(c.item)?))
    };
    let new_text = if spread {
        let Expr::List(items, _) = &expr else {
            return None;
        };
        let [Expr::Spread(inner, _)] = items.as_slice() else {
            return None;
        };
        guarded(inner)?
    } else {
        let Expr::Binary(BinOp::Append, l, r, _) = strip_brackets(&expr) else {
            return None;
        };
        let side = |e: &Expr| -> Option<String> {
            if let Some(g) = guarded(e) {
                return Some(g);
            }
            let t = slice(e)?;
            let plain = matches!(
                strip_brackets(e),
                Expr::Var(_) | Expr::App(..) | Expr::Field(..)
            ) || matches!(e, Expr::Bracketed(..));
            Some(if plain && !t.contains('\n') {
                format!("..{t}")
            } else {
                format!("..({t})")
            })
        };
        format!("[{}, {}]", side(l)?, side(r)?)
    };
    Some(Edit {
        range: span(text, from, to),
        new_text,
    })
}

/// The list literal `[x]` for the call `NonEmptyList.singleton x` at
/// `from..to`, with the argument as written (its brackets dropped, unless it
/// is a pair, which they make).
fn nonempty_brackets(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    let to = through_brackets(text, from, to)?;
    let written = text.get(from..to)?;
    if written.contains('\n') {
        return None;
    }
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    if let Some((head, items)) = stitchwort_elab::lint::non_empty_record(&expr) {
        // A span stops before the bracket that closes the expression's last
        // argument (`down 3 (-2)`), so the brackets are added back.
        let source = |e: &Expr| {
            let (a, b) = bracket_range(written, e.span().start as usize, e.span().end as usize)?;
            written.get(a..b)
        };
        let mut parts = vec![source(head)?.trim()];
        for item in items {
            parts.push(source(item)?.trim());
        }
        return Some(Edit {
            range: span(text, from, to),
            new_text: format!("[{}]", parts.join(", ")),
        });
    }
    let Expr::App(head, arg) = &expr else {
        return None;
    };
    let Expr::Var(name) = &**head else {
        return None;
    };
    let rest = written.get(name.span.end as usize..)?.trim();
    let inner = rest
        .strip_prefix('(')
        .and_then(|r| r.strip_suffix(')'))
        .filter(|r| {
            let mut depth = 0i32;
            r.chars().all(|c| {
                depth += i32::from(c == '(') - i32::from(c == ')');
                depth >= 0
            }) && depth == 0
        });
    let item = match inner {
        Some(inner) if !matches!(**arg, Expr::Tuple(..)) => inner.trim(),
        _ => rest,
    };
    // A list literal needs no brackets of its own where the call had them.
    let before = text[..from].trim_end_matches(' ');
    let after = text[to..].trim_start_matches(' ');
    let (start, end) = if before.ends_with('(') && after.starts_with(')') {
        (before.len() - 1, to + (text[to..].len() - after.len()) + 1)
    } else {
        (from, to)
    };
    Some(Edit {
        range: span(text, start, end),
        new_text: format!("[{item}]"),
    })
}

/// The list literal for `VCons a (VCons b rest)`, `VNil` or `Vec.append u v`
/// at `from..to`, a pattern or an expression: `[a, b, ..rest]`, `[]`,
/// `[..u, ..v]`, the parts as written. The text is read as an expression,
/// which the patterns that have a bracket form (constructors, variables and
/// `_`) parse as.
fn vec_brackets(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    let to = through_brackets(text, from, to)?;
    let written = text.get(from..to)?;
    if written.contains('\n') {
        return None;
    }
    let mut sources = SourceMap::new();
    let file = sources.add("fix", written.to_string());
    let expr = stitchwort_syntax::parse_expression(file, written).ok()?;
    let source = |e: &Expr| -> Option<String> {
        let e = match e {
            Expr::Bracketed(inner, _) if !matches!(**inner, Expr::Tuple(..)) => inner,
            e => e,
        };
        let (a, b) = (e.span().start as usize, e.span().end as usize);
        let (a, b) = bracket_range(written, a, b)?;
        written.get(a..b).map(|t| t.trim().to_string())
    };
    // A spread's list: brackets stay unless it is a name or a call.
    let spread = |e: &Expr| -> Option<String> {
        let plain = match e {
            Expr::Bracketed(inner, _) => {
                matches!(**inner, Expr::Var(_) | Expr::App(..) | Expr::Field(..))
            }
            other => matches!(other, Expr::Var(_) | Expr::App(..) | Expr::Field(..)),
        };
        let t = source(e)?;
        Some(if plain {
            format!("..{t}")
        } else {
            format!("..({t})")
        })
    };
    let mut parts = Vec::new();
    vec_parts(&expr, &source, &spread, &mut parts)?;
    let new_text = format!("[{}]", parts.join(", "));
    // A list literal needs no brackets of its own where the term had them.
    let before = text[..from].trim_end_matches(' ');
    let after = text[to..].trim_start_matches(' ');
    let (start, end) = if before.ends_with('(') && after.starts_with(')') {
        (before.len() - 1, to + (text[to..].len() - after.len()) + 1)
    } else {
        (from, to)
    };
    Some(Edit {
        range: span(text, start, end),
        new_text,
    })
}

/// The pieces of the list literal for the `Vec` term `e`: a `VCons` is an item
/// and its tail goes on, a `VNil` ends the chain, a `Vec.append u v` is a
/// spread of `u` and the pieces of `v` (the same term as `[..u, ..v]`), and
/// anything else is a spread. `None` for an append whose left side is
/// itself a chain, which has no bracket form of the same term.
fn vec_parts(
    e: &stitchwort_syntax::ast::Expr,
    source: &dyn Fn(&stitchwort_syntax::ast::Expr) -> Option<String>,
    spread: &dyn Fn(&stitchwort_syntax::ast::Expr) -> Option<String>,
    out: &mut Vec<String>,
) -> Option<()> {
    // Depth: one frame for each element of the chain as written: a `VCons`
    // tail or an `append`'s right side that is another chain is bracketed, so
    // the source's nesting bounds it.
    use stitchwort_syntax::ast::Expr;
    let mut args = Vec::new();
    let mut head = e;
    while let Expr::App(f, a) = head {
        args.push(&**a);
        head = f;
    }
    args.reverse();
    let name = match head {
        Expr::Var(n) => n.text.rsplit('.').next().unwrap_or(""),
        _ => "",
    };
    let is_chain = |e: &Expr| {
        let mut head = e;
        while let Expr::App(f, _) = head {
            head = f;
        }
        matches!(head, Expr::Var(n) if matches!(n.text.rsplit('.').next(), Some("VCons" | "VNil")))
            || matches!(head, Expr::List(..))
    };
    let unwrap = |e: &'_ Expr| -> Expr {
        let mut e = e;
        while let Expr::Bracketed(inner, _) = e {
            e = inner;
        }
        e.clone()
    };
    match (name, args.as_slice()) {
        ("VNil", []) => Some(()),
        ("VCons", [x, rest]) => {
            out.push(source(x)?);
            vec_parts(&unwrap(rest), source, spread, out)
        }
        ("append", [u, v]) => {
            let u = unwrap(u);
            if is_chain(&u) {
                return None;
            }
            out.push(spread(&u)?);
            vec_parts(&unwrap(v), source, spread, out)
        }
        _ => {
            out.push(spread(e)?);
            Some(())
        }
    }
}

/// The method section for the lambda `x => x.f.g args` at `from..to` that
/// `method-section` reported: the lambda without `x =>`, and with the `x`
/// before the first `.` left out. The brackets around the lambda go if the
/// section is an argument that takes none (a call's last argument, with
/// nothing after it but a closing bracket or a comma), and come if a section
/// with arguments is written without any. A span ends before the bracket
/// that closes its last argument, so the closing brackets are taken in
/// ([`bracket_range`]); a lambda over several lines keeps its layout, which
/// the formatter lays out with the declaration afterwards. `None` if the
/// text there isn't such a lambda (it has changed since).
fn method_section(text: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_syntax::ast::Expr;
    let (from, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    // Parsed where it is: a body over several lines reads its layout by
    // column.
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    let padded = format!("{pad}{written}");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let expr = stitchwort_syntax::parse_expression(file, &padded).ok()?;
    let Expr::Lam(names, _, _) = &expr else {
        return None;
    };
    let (_, more) = stitchwort_elab::lint::method_section_of(&expr)?;
    let param = &names.first()?.text;
    let body = written.strip_prefix(param.as_str())?.trim_start();
    let body = body.strip_prefix("=>")?;
    // The receiver goes; the whitespace and line breaks after it stay, so
    // the body keeps its layout.
    let lead = body.len() - body.trim_start().len();
    let section = pipes_joined(body[lead..].strip_prefix(param.as_str())?);
    if !section.trim_start().starts_with('.') {
        return None;
    }
    let before = text[..from].trim_end_matches(' ');
    let after = text[to..].trim_start_matches(' ');
    let bracketed = before.ends_with('(') && after.starts_with(')');
    let (start, end, new_text) = if bracketed && !more && !section.contains('\n') {
        let open = before.len() - 1;
        let close = to + (text[to..].len() - after.len()) + 1;
        let argument = text[..open]
            .strip_suffix(' ')
            .is_some_and(|b| b.ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == ')'));
        let closed = text[close..]
            .trim_start_matches(' ')
            .starts_with([')', ']', ',', '\n'])
            || text[close..].trim_start_matches(' ').is_empty();
        if argument && closed {
            (open, close, section.to_string())
        } else {
            (from, to, section.to_string())
        }
    } else if !bracketed && more {
        (from, to, format!("({section})"))
    } else {
        (from, to, section.to_string())
    };
    Some(Edit {
        range: span(text, start, end),
        new_text,
    })
}

/// `receiver` (what follows the lambda's parameter) with the pipes between
/// its leading method names dropped: `.f |> .g args` is `.f.g args`, and
/// `|> .g args` after the bare parameter is `.g args`. The parser reads
/// `x |> .g` as the call `x.g`, so the section takes the same form.
fn pipes_joined(receiver: &str) -> String {
    let name_end = |t: &str| {
        t[1..]
            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
            .map_or(t.len(), |n| n + 1)
    };
    let mut out = String::new();
    let mut rest = receiver;
    loop {
        let piped = rest
            .trim_start()
            .strip_prefix("|>")
            .map(str::trim_start)
            .filter(|t| t.starts_with('.') && name_end(t) > 1);
        if let Some(t) = piped {
            rest = t;
        } else if rest.starts_with('.') && name_end(rest) > 1 {
            let end = name_end(rest);
            out.push_str(&rest[..end]);
            rest = &rest[end..];
        } else {
            break;
        }
    }
    out.push_str(rest);
    out
}

/// The composition for the lambda `x => g (f x)` at `from..to` that
/// `compose` reported: its functions as written, joined with `∘`. A span
/// ends before the bracket that closes its last argument, so the closing
/// brackets are taken in ([`bracket_range`]); the joined text is parsed and
/// checked to be a composition of the same functions, so a span that stops
/// short is refused rather than written. `None` if the text there isn't such
/// a lambda (it has changed since).
fn compose(text: &str, from: usize, to: usize) -> Option<Edit> {
    let (from, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    // Parsed where it is: a body over several lines reads its layout by
    // column.
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    let padded = format!("{pad}{written}");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let expr = stitchwort_syntax::parse_expression(file, &padded).ok()?;
    let functions = stitchwort_elab::lint::composition_of(&expr)?;
    let operands: Vec<String> = (functions.iter())
        .map(|function| {
            let span = function.span();
            Some(
                padded
                    .get(span.start as usize..span.end as usize)?
                    .trim()
                    .to_string(),
            )
        })
        .collect::<Option<_>>()?;
    let new_text = operands.join(" ∘ ");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", new_text.clone());
    let joined = stitchwort_syntax::parse_expression(file, &new_text).ok()?;
    let expected = operands.len() - 1 + (functions.iter()).map(|f| compose_nodes(f)).sum::<usize>();
    (stitchwort_syntax::ast::is_composition(&joined) && compose_nodes(&joined) == expected).then(
        || Edit {
            range: span(text, from, to),
            new_text,
        },
    )
}

/// How many `∘`s the expression is written with: `g ∘ f ∘ h` has two.
fn compose_nodes(expr: &stitchwort_syntax::ast::Expr) -> usize {
    use stitchwort_syntax::ast::{Expr, is_composition};
    let mut expr = expr;
    let mut count = 0;
    loop {
        if let Expr::Bracketed(inner, _) = expr {
            expr = inner;
            continue;
        }
        if !is_composition(expr) {
            return count;
        }
        let Expr::App(_, right) = expr else {
            return count;
        };
        count += 1;
        expr = right;
    }
}

/// The clause lambda for the lambda at `from..to` that a clause-lambda lint
/// (`code`) reported: `x => match x with | p => Some e | _ => None` as
/// `match some | p => e`, and likewise `matches |` and `match |`. The
/// alternatives keep their text and layout. `None` if the text there isn't
/// such a lambda (it has changed since).
fn clause_lambda(text: &str, code: &str, from: usize, to: usize) -> Option<Vec<Edit>> {
    clause_lambda_edit(text, code, from, to)
        .map(|(e, _)| vec![e])
        .or_else(|| clause_body_edit(text, code, from, to).map(|e| vec![e]))
        .or_else(|| clause_definition_edits(text, code, from, to).map(|(e, _)| e))
}

/// The lambda `x => match x with …` at `from..to` as a clause lambda, and
/// whether that is the same term (see [`drops_only_last_none`]).
fn clause_lambda_edit(text: &str, code: &str, from: usize, to: usize) -> Option<(Edit, bool)> {
    use stitchwort_elab::lint::{MATCH_SOME, MATCHES};
    use stitchwort_syntax::ast::{Expr, MatchKind};
    let (_, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    // Parsed where it is: the alternatives' layout is read by column.
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    let padded = format!("{pad}{written}");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let expr = stitchwort_syntax::parse_expression(file, &padded).ok()?;
    let Expr::Lam(_, body, _) = &expr else {
        return None;
    };
    let Expr::Match {
        alts,
        kind: MatchKind::Match,
        ..
    } = &**body
    else {
        return None;
    };
    let arms = kept_arms(alts, code)?;
    let keyword = match code {
        MATCH_SOME => "match some",
        MATCHES => "matches",
        _ => "match",
    };
    let edit = Edit {
        range: span(text, from, to),
        new_text: clause_arms(&padded, code, keyword, &arms)?,
    };
    let same_term = code != MATCH_SOME || drops_only_last_none(alts.iter().map(arm_view));
    Some((edit, same_term))
}

/// An alternative's pattern count, and whether each is `_`, and whether it
/// gives `None`: what [`drops_only_last_none`] needs.
fn arm_view(alt: &stitchwort_syntax::ast::Alt) -> (bool, bool) {
    use stitchwort_syntax::ast::Pattern;
    (
        alt.patterns
            .iter()
            .all(|p| matches!(p, Pattern::Wildcard(_))),
        gives_none(alt),
    )
}

/// Whether the arms `(is _, gives None)` drop only a last `_ => None`, which
/// is what `match some`'s own last arm is: then the clause form is the same
/// term. A `None` arm elsewhere, or with another pattern, leaves a different
/// match (the compiled case split can differ), convertible to the old one.
fn drops_only_last_none(arms: impl Iterator<Item = (bool, bool)>) -> bool {
    let arms: Vec<_> = arms.collect();
    let nones = arms.iter().filter(|(_, none)| *none).count();
    nones == 1
        && arms
            .last()
            .is_some_and(|&(wildcard, none)| wildcard && none)
}

/// The class of the fix of the lint `code` reported at `at` in `text`: its
/// lint's, but `x |> match some | …` for a definition's body is another
/// term (the `match` is applied to its argument, not the lambda's body), so
/// that fix is only convertible; and a `match some` clause form of a lambda
/// or definition that drops anything but one last `_ => None` is too.
pub fn fix_class(code: &str, text: &str, at: Range) -> Option<stitchwort_elab::lint::FixClass> {
    use stitchwort_elab::lint::{FixClass, MATCH_SOME, MATCHES};
    let lint = stitchwort_elab::lint::by_code(code)?;
    let (from, to) = (offset_at(text, at[0], at[1]), offset_at(text, at[2], at[3]));
    if matches!(code, MATCH_SOME | MATCHES) && clause_body_edit(text, code, from, to).is_some() {
        return Some(FixClass::Convertible);
    }
    // The list `[..xs, if c => x]` that replaces `xs ++ (if c then [x] else [])`
    // is the same term, unless it is itself the left side of a `++`, which
    // elaborates it without the list type: a convertible one.
    if code == stitchwort_elab::lint::CONDITIONAL_ITEM
        && !text.get(from..to).is_some_and(|t| t.starts_with(".."))
        && text
            .get(to..)
            .is_some_and(|rest| rest.trim_start_matches([' ', ')', '\n']).starts_with("++"))
    {
        return Some(FixClass::Convertible);
    }
    // `List.rangeFrom (b - a) a` is what `a ..< b` unfolds to: convertible.
    if code == stitchwort_elab::lint::RANGE && range_from_written(text, from, to) {
        return Some(FixClass::Convertible);
    }
    // Renaming uses of the dropped name, or a guard written `b = a`, gives
    // the same function (the guard says the names are equal), not the term.
    if code == stitchwort_elab::lint::GUARD_REPEAT
        && guard_repeat_plan(text, from, to, None).is_some_and(|(_, same)| !same)
    {
        return Some(FixClass::ProvedEqual);
    }
    if code == MATCH_SOME {
        let same_term = clause_lambda_edit(text, code, from, to)
            .map(|(_, same)| same)
            .or_else(|| clause_definition_edits(text, code, from, to).map(|(_, same)| same));
        if same_term == Some(false) {
            return Some(FixClass::Convertible);
        }
    }
    Some(lint.class)
}

/// One arm kept by a clause form: the arm's span, whether it has no guard,
/// its body, and where the arm after it in the source starts (0 for the
/// last), since the text between kept arms ends there.
type KeptArm<'a> = (
    stitchwort_syntax::Span,
    bool,
    &'a stitchwort_syntax::ast::Expr,
    usize,
);

/// Whether `alt` gives `None`, as `match some` leaves to its last arm.
fn gives_none(alt: &stitchwort_syntax::ast::Alt) -> bool {
    use stitchwort_syntax::ast::Expr;
    matches!(&alt.body, Some(Expr::Var(n)) if n.text == "None" || n.text.ends_with(".None"))
}

/// The arms of `alts` a clause form for `code` writes: for `match some`, the
/// ones that aren't `None`; for `matches`, all but the last, `_ => False`.
fn kept_arms<'a>(alts: &'a [stitchwort_syntax::ast::Alt], code: &str) -> Option<Vec<KeptArm<'a>>> {
    use stitchwort_elab::lint::{MATCH_LAMBDA, MATCH_SOME, MATCHES};
    let wanted: Vec<usize> = match code {
        MATCH_LAMBDA => (0..alts.len()).collect(),
        MATCH_SOME => (0..alts.len()).filter(|&i| !gives_none(&alts[i])).collect(),
        MATCHES if alts.len() >= 2 => (0..alts.len() - 1).collect(),
        _ => return None,
    };
    if code == MATCH_SOME && wanted.len() == alts.len() {
        return None;
    }
    wanted
        .into_iter()
        .map(|i| {
            let a = &alts[i];
            let next = alts.get(i + 1).map_or(0, |n| n.span.start as usize);
            Some((a.span, a.guard.is_none(), a.body.as_ref()?, next))
        })
        .collect()
}

/// A definition's body `match x with | p => Some e | _ => None` at
/// `from..to` as `x |> match some | p => e` (`x` as written: a parameter or
/// a field of one).
fn clause_body_edit(text: &str, code: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_elab::lint::{MATCH_SOME, MATCHES};
    use stitchwort_syntax::ast::{Expr, MatchKind};
    let (_, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    let padded = format!("{pad}{written}");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let expr = stitchwort_syntax::parse_expression(file, &padded).ok()?;
    let Expr::Match {
        scrutinees,
        alts,
        kind: MatchKind::Match,
        ..
    } = &expr
    else {
        return None;
    };
    let [scrutinee] = &scrutinees[..] else {
        return None;
    };
    if scrutinee.name.is_some() || !matches!(code, MATCH_SOME | MATCHES) || alts.len() < 2 {
        return None;
    }
    // A span ends before the bracket that closes its last argument.
    let (start, end) = bracket_range(
        &padded,
        scrutinee.expr.span().start as usize,
        scrutinee.expr.span().end as usize,
    )?;
    let scrutinee_text = padded.get(start..end)?.to_string();
    let arms = kept_arms(alts, code)?;
    let keyword = format!(
        "{scrutinee_text} |> {}",
        if code == MATCH_SOME {
            "match some"
        } else {
            "matches"
        }
    );
    Some(Edit {
        range: span(text, from, to),
        new_text: clause_arms(&padded, code, &keyword, &arms)?,
    })
}

/// A definition `def f: (x: A) → Option B | p => Some e | _ => None` at
/// `from..to` as `def f: A → Option B := match some | p => e`: the arms are
/// the same equations. Not offered where the parameter's name is used after
/// it in the type, which the form has nowhere to say. Where the doc comment
/// above uses it, the binder stays: `def f: (x: A) → Option B := match some | …`.
fn clause_definition_edits(
    text: &str,
    code: &str,
    from: usize,
    to: usize,
) -> Option<(Vec<Edit>, bool)> {
    use stitchwort_elab::lint::{MATCH_SOME, MATCHES};
    use stitchwort_syntax::ast::{Decl, Expr};
    if !matches!(code, MATCH_SOME | MATCHES)
        || text[..from].chars().next_back().is_some_and(|c| c != '\n')
    {
        return None;
    }
    let written = text.get(from..to)?;
    let file = SourceMap::new().add("fix", written);
    let module =
        stitchwort_syntax::parse_module_within(file, written, stitchwort_syntax::DEFAULT_STACK)
            .ok()?;
    let [
        Decl::Signature {
            ty,
            span: signature_span,
            unfolding,
            decreasing: None,
            ..
        },
        equations @ ..,
    ] = &module.decls[..]
    else {
        return None;
    };
    if !unfolding.is_empty() || equations.len() < 2 {
        return None;
    }
    // Every equation is an arm; those giving `None` are not written again
    // (`match some`'s last arm is `_ => None`), nor is a `matches`'s last.
    let mut arms = Vec::new();
    let mut views = Vec::new();
    let mut header = 0;
    for (i, eq) in equations.iter().enumerate() {
        let Decl::Equation {
            rhs: Some(body),
            guard,
            patterns,
            arm: Some(h),
            span,
            ..
        } = eq
        else {
            return None;
        };
        header = *h;
        let wildcard = matches!(
            patterns.get(*h),
            Some(stitchwort_syntax::ast::Pattern::Wildcard(_))
        );
        let none = matches!(body, Expr::Var(n) if n.text == "None" || n.text.ends_with(".None"));
        views.push((wildcard, none));
        // `matches` leaves out only the last arm, `_ => False`.
        let none = if code == MATCH_SOME {
            none
        } else {
            i + 1 == equations.len()
        };
        let next = equations.get(i + 1).map_or(0, |n| match n {
            Decl::Equation { span, .. } => span.start as usize,
            _ => 0,
        });
        if !none {
            arms.push((*span, guard.is_none(), body, next));
        }
    }
    if arms.len() == equations.len() {
        return None;
    }
    let same_term = code != MATCH_SOME || drops_only_last_none(views.into_iter());
    // The header's explicit parameters, then the parameter the arms match.
    let mut layer = ty;
    let mut remaining = header;
    let binder = loop {
        match layer {
            Expr::Pi {
                implicit: true,
                cod,
                ..
            }
            | Expr::Pi {
                auto: true, cod, ..
            } => layer = cod,
            Expr::Pi { cod, .. } | Expr::Arrow(_, cod) if remaining > 0 => {
                remaining -= 1;
                layer = cod;
            }
            other => break other,
        }
    };
    let sig_end = signature_span.end as usize;
    let mut edits = Vec::new();
    match binder {
        Expr::Arrow(..) => {}
        Expr::Pi {
            name,
            implicit: false,
            auto: false,
            dom,
            cod,
            span: pi,
        } => {
            let word_in = |haystack: &str| {
                haystack
                    .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))
                    .any(|w| w == name.text)
            };
            if word_in(written.get(cod.span().start as usize..sig_end)?) {
                return None;
            }
            // The doc comment above, which may say what the parameter is:
            // then the name stays, as `(fact: Fact) → Bool := matches | …`.
            let mut named_in_doc = false;
            for line in text[..from].lines().rev() {
                let line = line.trim_start();
                if line.starts_with("@[") {
                    continue;
                }
                if !line.starts_with("--") {
                    break;
                }
                named_in_doc |= word_in(line);
            }
            let (open, dom_start) = (pi.start as usize, dom.span().start as usize);
            let prefix = written.get(open..dom_start)?;
            let inner = prefix
                .strip_prefix('(')?
                .trim_start()
                .strip_prefix(name.text.as_str())?;
            if !inner
                .trim_start()
                .strip_prefix(':')
                .is_some_and(|rest| rest.trim().is_empty())
            {
                return None;
            }
            let dom_end = dom.span().end as usize;
            let after = written.get(dom_end..)?;
            let close = dom_end + (after.len() - after.trim_start().len());
            if !written.get(close..)?.starts_with(')') {
                return None;
            }
            if !named_in_doc {
                edits.push(Edit {
                    range: span(text, from + open, from + dom_start),
                    new_text: String::new(),
                });
                edits.push(Edit {
                    range: span(text, from + dom_end, from + close + 1),
                    new_text: String::new(),
                });
            }
        }
        _ => return None,
    }
    let keyword = if code == MATCH_SOME {
        " := match some"
    } else {
        " := matches"
    };
    edits.push(Edit {
        range: span(text, from + sig_end, to),
        new_text: clause_arms(written, code, keyword, &arms)?,
    });
    // What the edits write is still the same definition, with the dropped arms left to the last one.
    let mut edited = written.to_string();
    for edit in edits.iter().rev() {
        let (a, b) = (
            offset_at(text, edit.range[0], edit.range[1]),
            offset_at(text, edit.range[2], edit.range[3]),
        );
        edited.replace_range(a - from..b - from, &edit.new_text);
    }
    let again = SourceMap::new().add("fix", edited.as_str());
    let reparsed =
        stitchwort_syntax::parse_module_within(again, &edited, stitchwort_syntax::DEFAULT_STACK)
            .ok()?;
    // The clause form adds the last arm `_ => None` (or `_ => False`) itself.
    (reparsed.decls.len() == arms.len() + 2).then_some((edits, same_term))
}

/// `keyword` and then the arms (`|` to the end of the body, whether it has
/// no guard, the body) as written in `padded`, with each body's `Some` or
/// `True` dropped as `code` says, and the text between arms kept.
fn clause_arms(padded: &str, code: &str, keyword: &str, arms: &[KeptArm<'_>]) -> Option<String> {
    use stitchwort_elab::lint::{MATCH_SOME, MATCHES};
    use stitchwort_syntax::ast::Expr;
    let first = arms.first()?;
    let start = first.0.start as usize;
    let mut out = String::from(keyword);
    // A space or a line break, as after `with`.
    out.push_str(padded.get(padded[..start].trim_end().len()..start)?);
    for (i, (arm_span, unguarded, body, next_start)) in arms.iter().enumerate() {
        // A span ends before the bracket that closes its last argument: the
        // body takes it in.
        // A body that opens with a bracketed operand, `(a || b) && c`, starts
        // inside the bracket and so closes one it never opened: its start is
        // moved back before that `(`, which then isn't part of the head.
        let (body_start, body_end) =
            bracket_range(padded, body.span().start as usize, body.span().end as usize)?;
        let head = padded.get(arm_span.start as usize..body_start)?;
        // A body wholly in brackets starts inside them, so the head ends
        // with the `(`s and the `)`s close after the body's text.
        let open = (without_literals(head).chars()).fold(0usize, |depth, c| match c {
            '(' => depth + 1,
            ')' => depth.saturating_sub(1),
            _ => depth,
        });
        let mut closed = body_end;
        for _ in 0..open {
            let rest = &padded[closed..];
            let skipped = rest.len() - rest.trim_start().len();
            rest[skipped..].starts_with(')').then_some(())?;
            closed += skipped + 1;
        }
        let arm_end = closed.max(arm_span.end as usize);
        let at = |s: stitchwort_syntax::Span| {
            let (start, end) = bracket_range(padded, s.start as usize, s.end as usize)?;
            padded.get(start..end.max(s.end as usize))
        };
        let closing = padded.get(body_end..closed)?;
        if !head.starts_with('|') {
            return None;
        }
        match (code, body) {
            (MATCH_SOME, Expr::App(_, value)) => {
                out.push_str(head);
                out.push_str(at(value.span())?);
                out.push_str(closing);
            }
            (MATCH_SOME, _) => return None,
            (MATCHES, Expr::Var(n)) if n.text == "True" && *unguarded => {
                out.push_str(head.trim_end().strip_suffix("=>")?.trim_end());
            }
            _ => {
                out.push_str(head);
                out.push_str(at(body.span())?);
                out.push_str(closing);
            }
        }
        if i + 1 < arms.len() {
            out.push_str(padded.get(arm_end..*next_start)?);
        }
    }
    Some(out)
}

/// The edit for the lint `code` that reported `from..to` in `text`, or none
/// if the text there isn't what the lint found (it has changed since).
fn lint_rewrite(text: &str, code: &str, from: usize, to: usize) -> Option<Edit> {
    use stitchwort_elab::lint::{BOOL_COMPARE, IS_EMPTY, OPTION_MAP, OR_FAIL, TO_SET};
    match code {
        TO_SET | OPTION_MAP | OR_FAIL | BOOL_COMPARE | IS_EMPTY => {
            // The span of an operand or a condition starts inside its
            // brackets: take the ones before it that close in it.
            let (from, to) = bracket_range(text, from, to)?;
            let written = text.get(from..to)?;
            let new_text = match code {
                TO_SET => to_set(written)?,
                OPTION_MAP => option_map(text, from, to)?,
                OR_FAIL => or_fail(text, from, to)?,
                BOOL_COMPARE => bool_compare(written)?,
                _ => is_empty(written)?,
            };
            Some(Edit {
                range: span(text, from, to),
                new_text,
            })
        }
        _ => clause_lambda(text, code, from, to).and_then(|mut e| e.pop()),
    }
}

/// The text the fix for the lint `code` writes over the code at `from..to`,
/// for a hint to quote (`hint_quote`): the rewrite itself, with no edit
/// around it. `None` for a code with no such fix, or where the text isn't
/// what the lint found.
pub(crate) fn lint_new_text(text: &str, code: &str, from: usize, to: usize) -> Option<String> {
    use stitchwort_elab::lint::{BOOL_COMPARE, IS_EMPTY, OPTION_MAP, OR_FAIL, RANGE, TO_SET};
    match code {
        RANGE => range_edit(text, from, to).map(|e| e.new_text),
        TO_SET | OPTION_MAP | OR_FAIL | BOOL_COMPARE | IS_EMPTY => {
            lint_rewrite(text, code, from, to).map(|e| e.new_text)
        }
        _ => None,
    }
}

/// `text` with each text and character literal in it blanked out, byte for
/// byte: what is left has the brackets and operators that are code, where
/// `'('` is none. As it is if it can't be read as tokens.
fn without_literals(text: &str) -> Cow<'_, str> {
    use stitchwort_syntax::lex;
    if !text.contains(['\'', '"']) {
        return Cow::Borrowed(text);
    }
    let mut sources = SourceMap::new();
    let file = sources.add("fix", text.to_string());
    let Ok(tokens) = lex(file, text) else {
        return Cow::Borrowed(text);
    };
    let mut code = text.to_string();
    for token in tokens {
        if matches!(
            token.tok,
            Tok::Char(_) | Tok::Str(_) | Tok::StrStart(_) | Tok::StrMid(_) | Tok::StrEnd(_)
        ) {
            let at = token.span.range();
            code.replace_range(at.clone(), &"_".repeat(at.len()));
        }
    }
    Cow::Owned(code)
}

/// `from..to` with the brackets it is missing: the `(`s just before it that
/// its own `)`s close, and the `)`s just after it that close its own `(`s
/// (a span ends before the bracket that closes its last argument). None if
/// they aren't there.
pub(crate) fn bracket_range(text: &str, from: usize, to: usize) -> Option<(usize, usize)> {
    let (mut open, mut before) = (0usize, 0usize);
    for c in without_literals(text.get(from..to)?).chars() {
        match c {
            '(' => open += 1,
            ')' if open > 0 => open -= 1,
            ')' => before += 1,
            _ => {}
        }
    }
    let mut start = from;
    for _ in 0..before {
        let rest = text[..start].trim_end();
        rest.ends_with('(').then_some(())?;
        start = rest.len() - 1;
    }
    let mut end = to;
    for _ in 0..open {
        let rest = &text[end..];
        let skipped = rest.len() - rest.trim_start().len();
        rest[skipped..].starts_with(')').then_some(())?;
        end += skipped + 1;
    }
    Some((start, end))
}

/// Whether `text` is one atom, or in brackets as a whole: it can take a `.`
/// or a `!` in front as it is.
fn is_atom(text: &str) -> bool {
    let name = |c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '\'');
    text.chars().all(name) && !text.is_empty() || wholly_bracketed(text)
}

fn wholly_bracketed(text: &str) -> bool {
    if !text.starts_with('(') {
        return false;
    }
    let mut depth = 0usize;
    for (i, c) in without_literals(text).char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return i + 1 == text.len();
                }
            }
            _ => {}
        }
    }
    false
}

fn bracketed(text: &str) -> String {
    if is_atom(text) {
        text.to_string()
    } else {
        format!("({text})")
    }
}

/// `Set.fromList xs` as `xs.toSet`, and `Map.fromList xs` as `xs.toMap`; a
/// bare `Set.fromList` after a `|>` as the method section `.toSet`.
fn to_set(written: &str) -> Option<String> {
    let written = written.trim();
    let method = |name: &str| match name.rsplit('.').next() {
        Some("fromList") if name.ends_with("Set.fromList") => Some("toSet"),
        Some("fromList") if name.ends_with("Map.fromList") => Some("toMap"),
        _ => None,
    };
    let Some((head, arg)) = written.split_once(char::is_whitespace) else {
        return method(written).map(|m| format!(".{m}"));
    };
    let arg = arg.trim();
    method(head).map(|m| format!("{}.{m}", bracketed(arg)))
}

/// The two sides of the one `==` that is not in brackets, trimmed.
fn sides(written: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut at = None;
    let code = without_literals(written);
    let bytes = code.as_bytes();
    for (i, c) in code.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '=' if depth == 0 && bytes.get(i + 1) == Some(&b'=') => {
                if at.is_some() || i > 0 && matches!(bytes[i - 1], b'=' | b'!' | b'<' | b'>') {
                    return None;
                }
                at = Some(i);
            }
            _ => {}
        }
    }
    let at = at?;
    Some((written[..at].trim(), written[at + 2..].trim()))
}

/// `b == True` as `b`, `b == False` as `!b`, `if c then True else False` as
/// `c` and `if c then False else True` as `!c`.
fn bool_compare(written: &str) -> Option<String> {
    let negated = |operand: &str, truth: bool| {
        if truth {
            operand.to_string()
        } else {
            format!("!{}", bracketed(operand))
        }
    };
    let written = written.trim();
    if let Some(rest) = written.strip_prefix("if")
        && rest.starts_with(char::is_whitespace)
    {
        let (head, otherwise) = rest.rsplit_once("else")?;
        let (cond, then) = head.rsplit_once("then")?;
        let truth = |t: &str| match t.trim() {
            "True" => Some(true),
            "False" => Some(false),
            _ => None,
        };
        let (then, otherwise) = (truth(then)?, truth(otherwise)?);
        return (then != otherwise).then(|| negated(cond.trim(), then));
    }
    let (left, right) = sides(written)?;
    match (left, right) {
        (operand, "True") => Some(negated(operand, true)),
        (operand, "False") => Some(negated(operand, false)),
        ("True", operand) => Some(negated(operand, true)),
        ("False", operand) => Some(negated(operand, false)),
        _ => None,
    }
}

/// `xs.length == 0` as `xs.isEmpty`, and `0 == List.length xs` as
/// `List.isEmpty xs`.
fn is_empty(written: &str) -> Option<String> {
    let (left, right) = sides(written)?;
    let side = match (left, right) {
        (side, "0") | ("0", side) => side,
        _ => return None,
    };
    if let Some(receiver) = side.strip_suffix(".length") {
        return Some(format!("{receiver}.isEmpty"));
    }
    let (head, rest) = side.split_once(char::is_whitespace)?;
    let prefix = head.strip_suffix("length")?;
    Some(format!("{prefix}isEmpty {}", rest.trim()))
}

fn balanced(t: &str) -> Option<&str> {
    let code = without_literals(t);
    (code.matches('(').count() == code.matches(')').count()).then_some(t)
}

/// `text` without the brackets around all of it, where the lambda body
/// that is left reads the same: not for a tuple, whose brackets are part of
/// it, nor for the unit.
fn lambda_body(text: &str) -> &str {
    let inner = text
        .strip_prefix('(')
        .and_then(|t| t.strip_suffix(')'))
        .map(str::trim);
    let Some(inner) = inner.filter(|i| !i.is_empty() && wholly_bracketed(text)) else {
        return text;
    };
    let mut sources = SourceMap::new();
    let file = sources.add("fix", inner.to_string());
    match stitchwort_syntax::parse_expression(file, inner) {
        Ok(stitchwort_syntax::ast::Expr::Tuple(..)) | Err(_) => text,
        Ok(_) => inner,
    }
}

/// `match o with | None => None | Some x => Some e` as `o.map (x => e)`, and
/// with `Some x => e` as `o.flatMap (x => e)`.
fn option_map(text: &str, from: usize, to: usize) -> Option<String> {
    use stitchwort_syntax::ast::{Expr, MatchKind, Pattern};
    let (_, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    let padded = format!("{pad}{written}");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let expr = stitchwort_syntax::parse_expression(file, &padded).ok()?;
    let Expr::Match {
        scrutinees,
        alts,
        kind: MatchKind::Match,
        ..
    } = &expr
    else {
        return None;
    };
    let [scrutinee] = &scrutinees[..] else {
        return None;
    };
    // A span ends before the bracket that closes its last argument, so the
    // pieces are cut between the keywords and the alternatives' bars.
    let index = alts.iter().position(
        |a| matches!(&a.patterns[..], [Pattern::Ctor(n, ..)] if n.text.ends_with("Some")),
    )?;
    let some = &alts[index];
    let [Pattern::Ctor(_, args, _)] = &some.patterns[..] else {
        return None;
    };
    let [Pattern::Var(x)] = &args[..] else {
        return None;
    };
    let body = some.body.as_ref()?;
    let body_start = body.span().start as usize;
    let end = alts
        .get(index + 1)
        .map_or(padded.len(), |a| a.span.start as usize);
    let body_text = padded.get(body_start..end)?.trim();
    // A block's value is its last line: the lambda keeps the block's lines
    // as written, with `Some` taken off the last.
    let last = stitchwort_elab::lint::block_last(body);
    let tail = (last.span().start as usize).checked_sub(body_start)?;
    let (method, inner) = match last {
        Expr::App(f, _) if matches!(&**f, Expr::Var(n) if n.text.ends_with("Some")) => {
            let value = body_text.get(f.span().end as usize - body_start..)?.trim();
            let value = lambda_body(balanced(value)?);
            ("map", format!("{}{value}", body_text.get(..tail)?))
        }
        // `Some { … }`: braces after the constructor are its record argument.
        Expr::CtorFields { ctor, .. } if ctor.text.ends_with("Some") => {
            let value = body_text.get(ctor.span.end as usize - body_start..)?.trim();
            ("map", format!("{}{value}", body_text.get(..tail)?))
        }
        _ => ("flatMap", body_text.to_string()),
    };
    let inner = if body_text.contains('\n') {
        // The lines stay at their own indent, so the block has to start on
        // a line of its own, after the arrow.
        let line_start = padded[..body_start].rfind('\n').map_or(0, |i| i + 1);
        let indent = padded.get(line_start..body_start)?;
        if !indent.chars().all(char::is_whitespace) {
            return None;
        }
        format!("\n{indent}{inner}")
    } else if method == "flatMap" {
        lambda_body(balanced(&inner)?).to_string()
    } else {
        inner
    };
    let receiver = padded
        .get(scrutinee.expr.span().start as usize..alts.first()?.span.start as usize)?
        .trim_end()
        .strip_suffix("with")?
        .trim();
    let receiver = balanced(receiver)?;
    let gap = if inner.starts_with('\n') { "" } else { " " };
    Some(format!(
        "{}.{method} ({} =>{gap}{inner})",
        bracketed(receiver),
        x.text
    ))
}

/// `match o with | Some x => x | None => Fail.fail msg` as `o.orFail msg`,
/// and `match r with | Ok x => x | Err e => Fail.fail e` as `r.orFail`: a
/// subject that is not a plain name or a dot chain is piped, `s |> .orFail
/// msg`, or put in brackets where a pipe would bind the wrong way.
fn or_fail(text: &str, from: usize, to: usize) -> Option<String> {
    use stitchwort_syntax::ast::{Expr, MatchKind, Pattern};
    let (_, to) = bracket_range(text, from, to)?;
    let written = text.get(from..to)?;
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    let padded = format!("{pad}{written}");
    let mut sources = SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let expr = stitchwort_syntax::parse_expression(file, &padded).ok()?;
    let Expr::Match {
        scrutinees,
        alts,
        kind: MatchKind::Match,
        ..
    } = &expr
    else {
        return None;
    };
    let [scrutinee] = &scrutinees[..] else {
        return None;
    };
    let ctor = |a: &stitchwort_syntax::ast::Alt| match &a.patterns[..] {
        [Pattern::Ctor(n, ..)] | [Pattern::Var(n)] => Some(n.text.clone()),
        _ => None,
    };
    // The arm that fails: `None`'s, or `Err`'s.
    let (failing, last) = alts.iter().enumerate().find_map(|(i, a)| {
        let n = ctor(a)?;
        (n.ends_with("None") || n.ends_with("Err")).then_some((a, i))
    })?;
    let is_result = ctor(failing)?.ends_with("Err");
    let end = alts
        .get(last + 1)
        .map_or(padded.len(), |a| a.span.start as usize);
    let body = failing.body.as_ref()?;
    let Expr::App(f, arg) = body else {
        return None;
    };
    let body_start = body.span().start as usize;
    let body_text = padded.get(body_start..end)?.trim();
    let message = body_text.get(f.span().end as usize - body_start..)?.trim();
    let message = balanced(message)?;
    let subject = padded
        .get(scrutinee.expr.span().start as usize..alts.first()?.span.start as usize)?
        .trim_end()
        .strip_suffix("with")?
        .trim();
    let subject = balanced(subject)?;
    let call = if is_result {
        String::new()
    } else if matches!(&**arg, Expr::Str(..) | Expr::Interpolated(..)) {
        format!(" {message}")
    } else {
        format!(" {}", bracketed(message))
    };
    Some(match &scrutinee.expr {
        _ if is_atom(subject) => format!("{subject}.orFail{call}"),
        Expr::Pipe(..) | Expr::App(..) => format!("{subject} |> .orFail{call}"),
        _ => format!("{}.orFail{call}", bracketed(subject)),
    })
}

/// The fix "Allow `lint` on `name`" for a lint reported on line `line`
/// (from 0): an `@[allow "lint"]` line above the top-level declaration the
/// line is in, and its title. `None` in a test, which takes no attributes,
/// or where no declaration starts above the line.
pub fn allow_lint(text: &str, lint: &str, line: u32) -> Option<(String, Edit)> {
    let lines: Vec<&str> = text.split('\n').collect();
    let mut at = (line as usize).min(lines.len().checked_sub(1)?);
    // A declaration starts in the first column; its other lines are
    // indented.
    let starts =
        |l: &str| !l.is_empty() && !l.starts_with(char::is_whitespace) && !l.starts_with("--");
    while !starts(lines[at]) {
        at = at.checked_sub(1)?;
    }
    let first = lines[at];
    let words: Vec<&str> = first.split_whitespace().collect();
    let keyword = words.iter().position(|w| matches!(*w, "def" | "theorem"))?;
    if words[..keyword]
        .iter()
        .any(|w| !matches!(*w, "export" | "opaque") && !w.starts_with("@["))
    {
        return None;
    }
    let name: String = words
        .get(keyword + 1)?
        .chars()
        .take_while(|c| !matches!(c, '(' | ':' | '['))
        .collect();
    // Above the attributes it already has.
    while at > 0 && lines[at - 1].starts_with("@[") {
        at -= 1;
    }
    Some((
        format!("Allow `{lint}` on `{name}`"),
        Edit {
            range: [at as u32, 0, at as u32, 0],
            new_text: format!("@[allow \"{lint}\"]\n"),
        },
    ))
}

fn span(text: &str, from: usize, to: usize) -> Range {
    let (l1, c1) = position_at(text, from);
    let (l2, c2) = position_at(text, to);
    [l1, c1, l2, c2]
}

/// The sweep's rewrite of the theorem whose statement's `∀` is at
/// `from..to`, with its layout finished by the formatter.
fn theorem(text: &str, from: usize, to: usize) -> Option<Edit> {
    let outcome = binder_sweep::sweep(text, &BTreeSet::new()).ok()?;
    let c = outcome
        .converted
        .iter()
        .find(|c| c.forall == (from as u32, to as u32))?;
    let after = match stitchwort_fmt::format(&c.after) {
        Ok(formatted) => formatted.trim_end().to_string(),
        Err(_) => c.after.clone(),
    };
    Some(Edit {
        range: span(text, c.range.0 as usize, c.range.1 as usize),
        new_text: after,
    })
}

/// `∀ ` before the binder group at `from..to` and `=>` for the arrow after
/// it.
fn arrow(text: &str, from: usize, to: usize) -> Vec<Edit> {
    let Some(rest) = text.get(to..) else {
        return Vec::new();
    };
    let skipped = rest.len() - rest.trim_start().len();
    let arrow_at = to + skipped;
    let arrow_len = if text[arrow_at..].starts_with("->") {
        2
    } else if text[arrow_at..].starts_with('→') {
        '→'.len_utf8()
    } else {
        return Vec::new();
    };
    vec![
        Edit {
            range: span(text, from, from),
            new_text: "∀ ".to_string(),
        },
        Edit {
            range: span(text, arrow_at, arrow_at + arrow_len),
            new_text: "=>".to_string(),
        },
    ]
}

// ---- imports --------------------------------------------------------------

/// The edit that makes `item` of namespace `path` importable in `text`:
/// `item` appended to the file's `import <path> (…)` line when it has one,
/// else (or where `item` is `..`) a new `import` line after the last one (or,
/// with none, after the `namespace` line, or above the first declaration and
/// its comments).
/// `None` if the file already imports it.
pub fn add_import(text: &str, path: &str, item: &str) -> Option<Edit> {
    let lines: Vec<&str> = text.lines().collect();
    let mut last_import = None;
    for (i, line) in lines.iter().enumerate() {
        let Some(rest) = line.strip_prefix("import ") else {
            continue;
        };
        last_import = Some(i);
        let Some((namespace, items)) = rest.split_once('(') else {
            continue;
        };
        if namespace.trim() != path {
            continue;
        }
        let Some(close) = items.rfind(')') else {
            continue;
        };
        // Nothing but a comment may follow the list.
        if !items[close + 1..].trim().is_empty() && !items[close + 1..].trim().starts_with("--") {
            continue;
        }
        let listed: Vec<&str> = items[..close].split(',').map(str::trim).collect();
        if listed.iter().any(|i| *i == item || *i == "..") {
            return None;
        }
        // `..` goes on its own, in an import beside this one: the names here
        // may have others in this file (`x as y`).
        if item == ".." {
            continue;
        }
        let column = "import ".len() + namespace.len() + 1 + close;
        let column = u32::try_from(text_columns(line, column)).ok()?;
        let line_no = u32::try_from(i).ok()?;
        let separator = if items[..close].trim().is_empty() {
            ""
        } else {
            ", "
        };
        return Some(Edit {
            range: [line_no, column, line_no, column],
            new_text: format!("{separator}{item}"),
        });
    }
    let new_line = format!("import {path} ({item})\n");
    let (line, new_text) = match last_import {
        Some(i) => (i + 1, new_line),
        None => match lines.iter().position(|l| l.starts_with("namespace ")) {
            Some(i) => (i + 1, new_line),
            None => {
                let first = lines
                    .iter()
                    .position(|l| !l.trim().is_empty() && !l.trim_start().starts_with("--"))
                    .unwrap_or(lines.len());
                // The comments right above a declaration belong to it.
                let mut at = first;
                while at > 0 && lines[at - 1].trim_start().starts_with("--") {
                    at -= 1;
                }
                (at, format!("{new_line}\n"))
            }
        },
    };
    // A last line with no newline needs one before the new line.
    if line >= lines.len() && !text.is_empty() && !text.ends_with('\n') {
        let l = u32::try_from(lines.len() - 1).ok()?;
        let c = u32::try_from(lines.last()?.encode_utf16().count()).ok()?;
        return Some(Edit {
            range: [l, c, l, c],
            new_text: format!("\n{new_text}"),
        });
    }
    let l = u32::try_from(line).ok()?;
    Some(Edit {
        range: [l, 0, l, 0],
        new_text,
    })
}

/// The UTF-16 column of the byte offset `byte` in `line` (LSP's unit).
fn text_columns(line: &str, byte: usize) -> usize {
    line[..byte.min(line.len())].encode_utf16().count()
}

// ---- arms -----------------------------------------------------------------

/// The edit that adds one arm per entry of `fills` (the patterns of
/// `MissingCases::fills`) to the `match` or equations that `range` covers
/// in `text`: after the last arm, in the column the arms start at, each
/// with the body [`arm_of`] gives it. `None` if no arm is found there.
///
/// `fills` write `_` where a variable goes, and `‹name›` for a field with
/// a declared name; each becomes a variable that isn't a name used in the
/// declaration the match is in. A list's rest `.._` becomes `..xs`.
pub fn add_arms(text: &str, range: Range, fills: &[String]) -> Option<Edit> {
    arms_edit(text, range, |column, reserved| {
        let mut new_text = String::new();
        for fill in fills {
            let mut used = reserved.to_vec();
            new_text.push('\n');
            new_text.push_str(&" ".repeat(column));
            new_text.push_str(&arm_of(fill, &mut used));
        }
        new_text
    })
}

/// The arm for `fill`, its holes made variables that `used` doesn't have:
/// with `arithmetic` as its body where `fill` says that this proves the case,
/// else with `?`.
fn arm_of(fill: &str, used: &mut Vec<String>) -> String {
    match fill.strip_suffix(MissingCases::ARITHMETIC) {
        Some(pattern) => format!("| {}{}", bind(pattern, used), MissingCases::ARITHMETIC),
        None => format!("| {} => ?", bind(fill, used)),
    }
}

/// Whether `fills` can be written as the alternatives of one or-pattern
/// arm: two or more, each a single column that binds no name (no `_` or
/// `‹name›`, which [`bind`] turns into variables). Such arms would each
/// have a bare `?` body, and a binding or-pattern's body must make sense
/// under every alternative's names, which a fresh `?` can't promise;
/// multi-column fills (`A, B`) are out because `|` binds tighter than `,`,
/// and one with a body of its own ([`MissingCases::ARITHMETIC`]) isn't for `?`.
/// The goals of the arms aren't known here (the diagnostic carries only
/// the patterns), so "would share a body" is this syntactic rule.
fn shares_a_body(fills: &[String]) -> bool {
    fills.len() >= 2
        && fills
            .iter()
            .all(|f| !f.contains(['_', '‹', ',', '|']) && f.trim() == f)
        && !fills.iter().any(|f| f.ends_with(MissingCases::ARITHMETIC))
}

/// The edit that adds one arm whose pattern is all of `fills` as
/// alternatives (`| A | B | C => ?`), placed as [`add_arms`] places its
/// arms. `None` when the fills don't [`shares_a_body`], or no arm is found.
pub fn add_or_arm(text: &str, range: Range, fills: &[String]) -> Option<Edit> {
    if !shares_a_body(fills) {
        return None;
    }
    arms_edit(text, range, |column, _| {
        format!("\n{}| {} => ?", " ".repeat(column), fills.join(" | "))
    })
}

/// The edits that add an arm for each of `fills` to the `match` at `at`, if
/// it and its arms are on one line: laid out as the formatter lays out a
/// `match` of several arms where the declaration was laid out by it, else
/// on the same line. `None` for any other `match`, and where the arms would
/// not be this `match`'s.
fn add_arms_on_one_line(text: &str, at: Range, fills: &[String]) -> Option<Vec<Edit>> {
    if at[0] != at[2] {
        return None;
    }
    let (from, to) = (offset_at(text, at[0], at[1]), offset_at(text, at[2], at[3]));
    let first = crate::nested_arm::first_arm(text, from, to)?;
    // The equations of a definition, whose arm is all there is on the line.
    if first == from {
        return None;
    }
    let lines: Vec<&str> = text.lines().collect();
    let reserved = names_in_declaration(&lines, at[0] as usize);
    let arms: String = (fills.iter())
        .map(|fill| format!(" {}", arm_of(fill, &mut reserved.clone())))
        .collect();
    let insertions = crate::nested_arm::add_checked(text, (from, to), (to, arms), fills.len())?;
    Some(laid_out(text, at[0] as usize, &insertions).unwrap_or_else(|| insert(text, insertions)))
}

/// The edits that make `insertions` in the declaration that holds line
/// `line` and leave it as the formatter prints it. `None` if it wasn't so
/// before: a fix doesn't lay out what is around it.
fn laid_out(
    text: &str,
    line: usize,
    insertions: &[crate::nested_arm::Insertion],
) -> Option<Vec<Edit>> {
    let lines: Vec<&str> = text.lines().collect();
    let (first, last) = declaration_lines(&lines, line);
    let starts = line_starts(text);
    let from = *starts.get(first)?;
    let to = starts.get(last).copied().unwrap_or(text.len());
    let before = text.get(from..to)?;
    let formatted = |text: &str| stitchwort_fmt::format(text).ok();
    if formatted(before)?.trim_end() != before.trim_end() {
        return None;
    }
    let mut after = String::new();
    let mut done = from;
    for (at, new) in insertions {
        after.push_str(text.get(done..*at)?);
        after.push_str(new);
        done = *at;
    }
    after.push_str(text.get(done..to)?);
    let printed = formatted(&after)?;

    let file = SourceMap::new().next_id();
    let tokens = |text: &str| stitchwort_syntax::lex_recovering(file, text).tokens;
    let (old, new, printed_tokens) = (tokens(before), tokens(&after), tokens(&printed));
    // The formatter only moved the tokens, so what it did is between them.
    if new.len() != printed_tokens.len()
        || (new.iter().zip(&printed_tokens)).any(|(a, b)| a.tok != b.tok)
    {
        return None;
    }
    // Where each token of `before` ends up among those of `printed`.
    let place = |start: usize| -> Option<usize> {
        let added: usize = (insertions.iter())
            .filter(|(at, _)| *at <= from + start)
            .map(|(_, new)| new.len())
            .sum();
        new.binary_search_by_key(&(start + added), |t| t.span.start as usize)
            .ok()
    };
    let mut edits = Vec::new();
    for (i, token) in old.iter().enumerate() {
        let end = token.span.end as usize;
        let here = place(token.span.start as usize)?;
        let start = printed_tokens[here].span.end as usize;
        let (gap, wanted) = match old.get(i + 1) {
            Some(next) => {
                let there = place(next.span.start as usize)?;
                (
                    end..next.span.start as usize,
                    printed.get(start..printed_tokens[there].span.start as usize)?,
                )
            }
            None => {
                let last = printed_tokens.last()?.span.end as usize;
                (end..end, printed.get(start..last)?)
            }
        };
        if before.get(gap.clone())? != wanted {
            edits.push(Edit {
                range: span(text, from + gap.start, from + gap.end),
                new_text: wanted.to_string(),
            });
        }
    }
    Some(edits)
}

/// The insertion after the last arm of the `match` or equations at `range`,
/// of the text `render` makes from the arms' column and the names the
/// declaration uses.
fn arms_edit(
    text: &str,
    range: Range,
    render: impl FnOnce(usize, &[String]) -> String,
) -> Option<Edit> {
    let lines: Vec<&str> = text.lines().collect();
    let first = range[0] as usize;
    let last = (range[2] as usize).min(lines.len().checked_sub(1)?);
    // Arms start their line with a `|` token. Reading tokens rather than
    // lines keeps a `| ` in a `"""` text block, which is part of a string
    // token, from being taken for an arm.
    let starts = line_starts(text);
    let file = SourceMap::new().next_id();
    let tokens = stitchwort_syntax::lex_recovering(file, text).tokens;
    let start = tokens.iter().position(|t| {
        t.tok == Tok::Pipe
            && t.line_start
            && (first..=last).contains(&line_at(&starts, t.span.start as usize))
    })?;
    let column = tokens[start].column;
    let arm_line = line_at(&starts, tokens[start].span.start as usize);
    let mut end = arm_line;
    for token in &tokens[start + 1..] {
        let line = line_at(&starts, token.span.start as usize);
        let last_line = line_at(&starts, (token.span.end as usize).saturating_sub(1));
        let arm = token.tok == Tok::Pipe && token.line_start && token.column == column;
        // Another arm at the same column; more of the body on a line already
        // counted (a text block's pieces); or a line indented past the arms,
        // which is a body's own line.
        if arm || line <= end || token.column > column {
            end = end.max(last_line);
        } else {
            break;
        }
    }
    let line = lines[end];
    let reserved = names_in_declaration(&lines, arm_line);
    let new_text = render(column as usize, &reserved);
    let (l, c) = (
        u32::try_from(end).ok()?,
        u32::try_from(line.encode_utf16().count()).ok()?,
    );
    Some(Edit {
        range: [l, c, l, c],
        new_text,
    })
}

/// `edit`, which adds `added` arms to the `match` at `at`, with the brackets
/// that keep an inner `match` from taking them ([`crate::nested_arm::add`]).
fn arms_added(text: &str, at: Range, edit: Edit, added: usize) -> Option<Vec<Edit>> {
    let range = (offset_at(text, at[0], at[1]), offset_at(text, at[2], at[3]));
    let place = offset_at(text, edit.range[0], edit.range[1]);
    crate::nested_arm::add(text, range, (place, edit.new_text), added)
        .map(|insertions| insert(text, insertions))
}

fn insert(text: &str, insertions: Vec<crate::nested_arm::Insertion>) -> Vec<Edit> {
    (insertions.into_iter())
        .map(|(at, new_text)| Edit {
            range: span(text, at, at),
            new_text,
        })
        .collect()
}

/// The byte offset of the start of each line of `text`.
pub fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(at, _)| at + 1))
        .collect()
}

/// The 0-based line of byte `at` in a text whose lines start at `starts`.
pub fn line_at(starts: &[usize], at: usize) -> usize {
    starts
        .partition_point(|&start| start <= at)
        .saturating_sub(1)
}

/// The lines of the declaration that holds line `line`: from the last line
/// at column 0 up to it, to the next one after it, which isn't in it.
pub fn declaration_lines(lines: &[&str], line: usize) -> (usize, usize) {
    let starts_declaration =
        |l: &str| l.chars().next().is_some_and(|c| !c.is_whitespace()) && !l.starts_with("--");
    let from = (0..=line)
        .rev()
        .find(|&i| starts_declaration(lines[i]))
        .unwrap_or(0);
    let to = (line + 1..lines.len())
        .find(|&i| starts_declaration(lines[i]))
        .unwrap_or(lines.len());
    (from, to)
}

/// Every identifier in the declaration that holds line `line`
/// ([`declaration_lines`]).
pub fn names_in_declaration(lines: &[&str], line: usize) -> Vec<String> {
    let (from, to) = declaration_lines(lines, line);
    let mut names = Vec::new();
    for l in &lines[from..to] {
        let code = l.split("--").next().unwrap_or(l);
        let mut word = String::new();
        for c in code.chars().chain(std::iter::once(' ')) {
            if c.is_alphanumeric() || c == '_' || c == '\'' {
                word.push(c);
            } else if !word.is_empty() {
                names.push(std::mem::take(&mut word));
            }
        }
    }
    names
}

/// `fill` with its holes made variables: `‹name›` is `name`, `_` is the
/// next of `x`, `y`, `z`, `w`, `v`, `u`, and a list's `.._` is `..xs`; each
/// avoids `used` (and a number is added when its name is taken), and is
/// added to it.
pub fn bind(fill: &str, used: &mut Vec<String>) -> String {
    let mut out = String::new();
    let mut chars = fill.chars().peekable();
    let mut rest_seen = false;
    while let Some(c) = chars.next() {
        match c {
            '‹' => {
                let name: String = chars.by_ref().take_while(|&c| c != '›').collect();
                out.push_str(&fresh(&name, used));
            }
            '_' if out.ends_with("..") && !rest_seen => {
                rest_seen = true;
                out.push_str(&fresh("xs", used));
            }
            '_' if !out.ends_with(|c: char| c.is_alphanumeric()) => {
                let base = ["x", "y", "z", "w", "v", "u"]
                    .into_iter()
                    .find(|b| !used.iter().any(|u| u == b))
                    .unwrap_or("v");
                out.push_str(&fresh(base, used));
            }
            _ => out.push(c),
        }
    }
    out
}

/// `base`, or `base1`, `base2`, … if it is in `used`; it joins `used`.
fn fresh(base: &str, used: &mut Vec<String>) -> String {
    let mut name = base.to_string();
    let mut n = 0;
    while used.contains(&name) {
        n += 1;
        name = format!("{base}{n}");
    }
    used.push(name.clone());
    name
}

#[cfg(test)]
mod tests {
    use super::*;

    fn applied(text: &str, fills: &[&str]) -> String {
        let lines: Vec<&str> = text.lines().collect();
        let range = [0, 0, lines.len() as u32 - 1, 0];
        let fills: Vec<String> = fills.iter().map(|s| s.to_string()).collect();
        let edit = add_arms(text, range, &fills).unwrap();
        let mut out = String::new();
        for (i, l) in lines.iter().enumerate() {
            out.push_str(l);
            if i as u32 == edit.range[0] {
                out.push_str(&edit.new_text);
            }
            out.push('\n');
        }
        out
    }

    /// The text after applying the one edit of the fix for `code` at the
    /// first `needle` of `text` to the end of `until`.
    fn rewrite_fix(text: &str, code: &str, needle: &str, until: &str) -> String {
        let from = text.find(needle).unwrap();
        let to = from + text[from..].find(until).unwrap() + until.len();
        let at = span(text, from, to);
        let fixes = fixes_for(text, code, at, &[], None, None);
        let edit = &fixes[0].edits[0];
        let (a, b) = (
            offset_at(text, edit.range[0], edit.range[1]),
            offset_at(text, edit.range[2], edit.range[3]),
        );
        format!("{}{}{}", &text[..a], edit.new_text, &text[b..])
    }

    #[test]
    fn the_rewrite_fixes_drop_the_then_and_join_the_rules() {
        let text = "theorem t := rewrite h then\n    byComputing\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_THEN_COMPUTING, "then", "byComputing"),
            "theorem t := rewrite h\n"
        );
        let text = "theorem t := rewrite a then rewrite b then c\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_THEN_REWRITE, "then", "rewrite"),
            "theorem t := rewrite a, b then c\n"
        );
    }

    #[test]
    fn the_match_total_fix_writes_map_and_match_for_a_filter_map() {
        let text = "def a := xs.filterMap (match some | True => 1 | False => 2)\n";
        let at = span(
            text,
            text.find("match some").unwrap(),
            text.find("match some").unwrap() + 10,
        );
        let fixes = fixes_for(text, MATCH_TOTAL, at, &[], None, None);
        let mut out = text.to_string();
        for edit in fixes[0].edits.iter().rev() {
            let (a, b) = (
                offset_at(text, edit.range[0], edit.range[1]),
                offset_at(text, edit.range[2], edit.range[3]),
            );
            out.replace_range(a..b, &edit.new_text);
        }
        assert_eq!(out, "def a := xs.map (match | True => 1 | False => 2)\n");
        // Not as the argument of anything else.
        let text = "def a := (match some | True => 1 | False => 2)\n";
        let from = text.find("match some").unwrap();
        let at = span(text, from, from + 10);
        assert!(fixes_for(text, MATCH_TOTAL, at, &[], None, None).is_empty());
    }

    /// Applies `code`'s first fix at the first `word` of `text`.
    fn applied_at_word(text: &str, code: &str, word: &str) -> String {
        let from = text.find(word).unwrap();
        let at = span(text, from, from + word.len());
        let fixes = fixes_for(text, code, at, &[], None, None);
        let mut out = text.to_string();
        for edit in fixes[0].edits.iter().rev() {
            let (a, b) = (
                offset_at(text, edit.range[0], edit.range[1]),
                offset_at(text, edit.range[2], edit.range[3]),
            );
            out.replace_range(a..b, &edit.new_text);
        }
        out
    }

    #[test]
    fn a_comprehension_generator_gets_some_added_or_left_out() {
        let text = "def a := [for Some x in xs => x]\n";
        assert_eq!(
            applied_at_word(text, FOR_REFUTABLE, "Some x"),
            "def a := [for some Some x in xs => x]\n"
        );
        let text = "def a := [for some (x, y) in xs => x]\n";
        assert_eq!(
            applied_at_word(text, MATCH_TOTAL, "some"),
            "def a := [for (x, y) in xs => x]\n"
        );
    }

    /// `arithmetic_redundant` on the `arithmetic [...]` in `text`, dropping
    /// the items at `data`, applied.
    fn arithmetic_dropped(text: &str, data: &str) -> String {
        let from = text.find("arithmetic [").unwrap();
        let to = text.rfind(']').unwrap() + 1;
        let edits = arithmetic_redundant(text, from, to, data).unwrap();
        let mut out = text.to_string();
        for edit in edits.iter().rev() {
            let (a, b) = (
                offset_at(text, edit.range[0], edit.range[1]),
                offset_at(text, edit.range[2], edit.range[3]),
            );
            out.replace_range(a..b, &edit.new_text);
        }
        out
    }

    #[test]
    fn the_arithmetic_redundant_fix_keeps_applications_and_parenthesised_items() {
        let text = "theorem t :=\n  match xs with\n    | [x] =>\n      let ih := f\n      arithmetic [ih, positive x (Inl byComputing), List.sumByCons rest x f]\n";
        assert_eq!(arithmetic_dropped(text, "0"), text.replace("[ih, ", "["));
        let text = "theorem t := Void.impossible (arithmetic [high, h, Nat.leMulRight (Succ q) k b (arithmetic), (algebra: b * k = k * b)])\n";
        assert_eq!(
            arithmetic_dropped(text, "0 1"),
            text.replace("[high, h, ", "[")
        );
    }

    #[test]
    fn the_guard_refined_fix_drops_the_rewrite_or_its_rule() {
        let text = "theorem t := rewrite c.eq1 n g then\n    arithmetic\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_GUARD_REFINED, "rewrite", "then"),
            "theorem t := arithmetic\n"
        );
        let text = "theorem t := Inl (rewrite g)\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_GUARD_REFINED, "rewrite", "g"),
            "theorem t := Inl (byComputing)\n"
        );
        let text = "theorem t := rewrite g, h then e\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_GUARD_REFINED, "g", ", "),
            "theorem t := rewrite h then e\n"
        );
    }

    #[test]
    fn the_guard_refined_fix_for_at_keeps_the_fact() {
        let text = "theorem t := rewrite w.eq1 c g at h then\n    arithmetic\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_GUARD_REFINED, "rewrite", "then"),
            "theorem t := arithmetic\n"
        );
        let text = "theorem t := Inl (rewrite w.eq1 c g at h)\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_GUARD_REFINED, "rewrite", "at h"),
            "theorem t := Inl (h)\n"
        );
        let text = "theorem t := rewrite g, h at k then e\n";
        assert_eq!(
            rewrite_fix(text, REWRITE_GUARD_REFINED, "g", ", "),
            "theorem t := rewrite h at k then e\n"
        );
    }

    #[test]
    fn one_or_pattern_arm_joins_fills_that_bind_nothing() {
        let text = "def f (c: Colour): Bool :=\n  match c with\n  | Red => True\n";
        let range = [0, 0, 2, 0];
        let fills = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let edit = add_or_arm(text, range, &fills(&["Green", "Blue"])).unwrap();
        assert_eq!(edit.new_text, "\n  | Green | Blue => ?");
        assert_eq!(edit.range, [2, 15, 2, 15]);
        for no in [
            &["Green"][..],
            &["Green", "Some _"],
            &["Green", "Dot ‹ref›"],
            &["True, True", "True, False"],
        ] {
            assert_eq!(add_or_arm(text, range, &fills(no)), None, "{no:?}");
        }
    }

    #[test]
    fn adds_arms_after_the_last_one_in_its_column() {
        let text = "def f (o: Option Nat): Nat :=\n  match o with\n  | Some n => n\n";
        assert_eq!(
            applied(text, &["None"]),
            "def f (o: Option Nat): Nat :=\n  match o with\n  | Some n => n\n  | None => ?\n"
        );
    }

    /// The text with the arms `fills` added to the `match` written `at` in
    /// it, and the line that offers them.
    fn added_on_one_line(text: &str, at: &str, fills: &[&str]) -> (String, String) {
        let from = text.find(at).unwrap();
        let fills: Vec<String> = fills.iter().map(|s| s.to_string()).collect();
        let at = span(text, from, from + at.len());
        let fixes = fixes_for(text, "E-NONEXHAUSTIVE", at, &fills, None, None);
        let mut out = text.to_string();
        for edit in fixes[0].edits.iter().rev() {
            let (a, b) = (
                offset_at(text, edit.range[0], edit.range[1]),
                offset_at(text, edit.range[2], edit.range[3]),
            );
            out.replace_range(a..b, &edit.new_text);
        }
        (out, fixes[0].try_line())
    }

    #[test]
    fn a_match_on_one_line_gets_its_arms_as_the_formatter_prints_them() {
        let one = "match o with | Some n => n";
        for (text, wanted) in [
            (
                "def f (o: Option Nat): Nat := match o with | Some n => n\n",
                "def f (o: Option Nat): Nat := match o with\n  | Some n => n\n  | None => ?\n",
            ),
            (
                "def f (o: Option Nat): Nat :=\n  let m := 2\n  match o with | Some n => n\n\ndef g: Nat := 1\n",
                "def f (o: Option Nat): Nat :=\n  let m := 2\n  match o with\n    | Some n => n\n    | None => ?\n\ndef g: Nat := 1\n",
            ),
            (
                "def f (o: Option Nat): Nat := 1 + (match o with | Some n => n)\n",
                "def f (o: Option Nat): Nat :=\n  1\n    + (match o with\n      | Some n => n\n      | None => ?)\n",
            ),
            (
                "def f (o: Option Nat): List Nat := [1].map (x => match o with | Some n => n)\n",
                "def f (o: Option Nat): List Nat := [1].map (x =>\n  match o with\n    | Some n => n\n    | None => ?)\n",
            ),
        ] {
            let (out, offered) = added_on_one_line(text, one, &["None"]);
            assert_eq!(out, wanted);
            assert_eq!(stitchwort_fmt::format(&out).unwrap(), out);
            assert_eq!(offered, "try: add `| None => ?`");
        }
    }

    /// `text` with the nest `written` in it, whose last bracket its span leaves
    /// out, as the `calc` that `data` gives.
    fn chained(text: &str, written: &str, data: &str) -> Option<String> {
        let from = text.find(written).unwrap();
        let edits = chain_as_calc(text, from, from + written.len() - 1, data)?;
        let [edit] = &edits[..] else {
            panic!("{edits:?}");
        };
        let [l1, c1, l2, c2] = edit.range;
        let mut out = text.to_string();
        out.replace_range(
            offset_at(text, l1, c1)..offset_at(text, l2, c2),
            &edit.new_text,
        );
        Some(out)
    }

    #[test]
    fn a_nest_of_trans_becomes_a_calc_as_the_formatter_prints_it() {
        let nest = "Eq.trans ab (Eq.trans bc cd)";
        let data = "=\na\n9 11 b\n22 24 c\n25 27 d";
        for (text, wanted) in [
            (
                "theorem t ∀ (a d: Nat): a = d := Eq.trans ab (Eq.trans bc cd)\n\ndef  g: Nat := 1\n",
                "theorem t ∀ (a d: Nat): a = d := calc a\n  _ = b := ab\n  _ = c := bc\n  _ = d := cd\n\ndef  g: Nat := 1\n",
            ),
            (
                "theorem t ∀ (a d: Nat): f a = f d := Eq.cong f (Eq.trans ab (Eq.trans bc cd))\n",
                "theorem t ∀ (a d: Nat): f a = f d := Eq.cong f (calc a\n      _ = b := ab\n      _ = c := bc\n      _ = d := cd)\n",
            ),
        ] {
            let out = chained(text, nest, data).unwrap();
            assert_eq!(out, wanted);
        }
    }

    #[test]
    fn a_nest_of_trans_with_a_comment_between_its_proofs_is_left() {
        let nest = "Eq.trans\n    ab\n    -- why\n    (Eq.trans bc cd)";
        let text = format!("theorem t ∀ (a d: Nat): a = d :=\n  {nest}\n");
        let at = |proof: &str| {
            let from = nest.find(proof).unwrap();
            format!("{from} {}", from + 2)
        };
        let data = format!("=\na\n{} b\n{} c\n{} d", at("ab"), at("bc"), at("cd"));
        assert_eq!(chained(&text, nest, &data), None);
    }

    #[test]
    fn a_match_on_one_line_of_a_text_not_formatted_keeps_its_line() {
        let text = "def f (o: Option Nat): Nat :=  match o with | Some n => n -- why\n";
        assert_eq!(
            added_on_one_line(text, "match o with | Some n => n", &["None"]).0,
            "def f (o: Option Nat): Nat :=  match o with | Some n => n | None => ? -- why\n"
        );
        // The arm that starts the line is another `match`'s.
        let text = "def f (o p: Option Nat): Nat := match p with\n  | None => 0\n  | Some _ => match o with | Some n => n\n";
        let (out, offered) = added_on_one_line(text, "match o with | Some n => n", &["None"]);
        assert_eq!(
            out,
            text.replace("| Some n => n", "| Some n => n | None => ?")
        );
        assert_eq!(offered, "try: add `| None => ?`");
    }

    #[test]
    fn a_match_on_one_line_that_ends_with_another_puts_that_in_brackets() {
        let inner = "match o with | None => 1 | Some k => k";
        let text = format!("def f (o: Option Nat): Nat := match o with | Some n => {inner}\n");
        let at = format!("match o with | Some n => {inner}");
        let (out, offered) = added_on_one_line(&text, &at, &["None"]);
        assert_eq!(
            out,
            format!(
                "def f (o: Option Nat): Nat := match o with | Some n => ({inner}) | None => ?\n"
            )
        );
        assert_eq!(
            offered,
            "try: add `| None => ?`, and put the inner `match` in brackets"
        );
    }

    #[test]
    fn skips_a_multi_line_body() {
        let text = "def f (o: Option Nat): Nat\n  | None => 1\n  | Some 0 =>\n      let a := 1\n      a\n\ndef g: Nat := 1\n";
        let out = applied(text, &["Some ‹value›"]);
        assert!(
            out.contains("      a\n  | Some value => ?\n\ndef g"),
            "{out}"
        );
    }

    #[test]
    fn names_avoid_the_declaration() {
        let text = "def f (x: List Nat): Nat\n  | [] => x\n";
        assert_eq!(
            applied(text, &["[_, _, .._]", "(Some _, _)"]),
            "def f (x: List Nat): Nat\n  | [] => x\n  | [y, z, ..xs] => ?\n  | (Some y, z) => ?\n"
        );
    }

    #[test]
    fn bars_in_a_text_block_before_the_match_are_not_arms() {
        let text = "def example: Text := \"\"\"\n  | not an arm\n  \"\"\"\n\ndef f (o: Option Nat): Nat :=\n  match o with\n  | None => 0\n";
        assert_eq!(
            applied(text, &["Some ‹value›"]),
            "def example: Text := \"\"\"\n  | not an arm\n  \"\"\"\n\ndef f (o: Option Nat): Nat :=\n  match o with\n  | None => 0\n  | Some value => ?\n"
        );
    }

    #[test]
    fn a_bar_in_an_arm_bodys_text_block_is_not_an_arm() {
        let text = "def f (o: Option Nat): Nat :=\n  match o with\n  | None => 0\n  | Some n =>\n      let t := \"\"\"\n| not an arm\n\"\"\"\n      n + t.length\n";
        assert_eq!(
            applied(text, &["Some ‹value›"]),
            "def f (o: Option Nat): Nat :=\n  match o with\n  | None => 0\n  | Some n =>\n      let t := \"\"\"\n| not an arm\n\"\"\"\n      n + t.length\n  | Some value => ?\n"
        );
    }

    fn imported(text: &str, path: &str, item: &str) -> Option<String> {
        let edit = add_import(text, path, item)?;
        let lines: Vec<&str> = text.split_inclusive('\n').collect();
        let mut offset: usize = lines
            .iter()
            .take(edit.range[0] as usize)
            .map(|l| l.len())
            .sum();
        offset += edit.range[1] as usize;
        let mut out = text.to_string();
        out.insert_str(offset, &edit.new_text);
        Some(out)
    }

    #[test]
    fn merges_into_the_import_of_the_same_namespace() {
        let text = "import Std (List)\n\ndef f: Nat := 1\n";
        assert_eq!(
            imported(text, "Std", "Eq").unwrap(),
            "import Std (List, Eq)\n\ndef f: Nat := 1\n"
        );
    }

    #[test]
    fn adds_a_line_after_the_last_import() {
        let text = "namespace A\nimport Std (List)\nimport B (x)\n\ndef f: Nat := 1\n";
        assert_eq!(
            imported(text, "Std.Map", "insert").unwrap(),
            "namespace A\nimport Std (List)\nimport B (x)\nimport Std.Map (insert)\n\ndef f: Nat := 1\n"
        );
    }

    #[test]
    fn adds_a_line_below_the_namespace_or_above_the_first_declaration() {
        assert_eq!(
            imported("namespace A\n\ndef f: Nat := 1\n", "Std", "Eq").unwrap(),
            "namespace A\nimport Std (Eq)\n\ndef f: Nat := 1\n"
        );
        assert_eq!(
            imported("-- file\n\n--| doc\ndef f: Nat := 1\n", "Std", "Eq").unwrap(),
            "-- file\n\nimport Std (Eq)\n\n--| doc\ndef f: Nat := 1\n"
        );
    }

    #[test]
    fn everything_is_imported_on_a_line_of_its_own() {
        let text = "import B (x as y)\n\ndef f: Nat := 1\n";
        assert_eq!(
            imported(text, "B", "..").unwrap(),
            "import B (x as y)\nimport B (..)\n\ndef f: Nat := 1\n"
        );
        assert!(add_import("import B (..)\n", "B", "..").is_none());
    }

    #[test]
    fn nothing_to_add_when_imported() {
        assert!(add_import("import Std (Eq, ..)\n", "Std", "List").is_none());
        assert!(add_import("import Std (Eq)\n", "Std", "Eq").is_none());
    }

    #[test]
    fn a_rewritten_operand_keeps_brackets_its_span_starts_inside() {
        // The end operand's span starts after its opening bracket but keeps
        // the closing one; taken as written it loses a `(` and doesn't parse.
        let text = "def f (width: Nat) := List.range 0 ((width + 1) / 5)\n";
        let from = text.find("List.range").unwrap();
        let to = text.find(") / 5)").unwrap() + ") / 5)".len();
        assert_eq!(
            range_edit(text, from, to).unwrap().new_text,
            "0 ..< (width + 1) / 5"
        );
        // Likewise a membership's container.
        let text = "theorem t := Set.contains ((positions lab).toSet) position\n";
        let from = text.find("Set.contains").unwrap();
        let to = text.find(" position").unwrap() + " position".len();
        assert_eq!(
            membership_edit(text, from, to).unwrap().new_text,
            "position ∈ (positions lab).toSet"
        );
    }

    #[test]
    fn a_tuple_element_of_a_membership_is_bracketed_once() {
        let text = "theorem t (xs: List (Nat, Nat)) (i x: Nat) := List.Mem (i, x) xs.withIndex\n";
        let from = text.find("List.Mem").unwrap();
        let to = text.len() - 1;
        assert_eq!(
            membership_edit(text, from, to).unwrap().new_text,
            "(i, x) ∈ xs.withIndex"
        );
    }

    #[test]
    fn a_fix_says_how_far_it_can_be_trusted_and_what_to_try() {
        let text = "namespace Demo\nimport Std (List)\n\ndef f (m: Map Nat Nat): Nat := 0\n";
        let fixes = fixes_for(
            text,
            "E-UNKNOWN-NAME",
            [3, 9, 3, 12],
            &[],
            Some(("Std", "Map")),
            None,
        );
        assert_eq!(fixes.len(), 1);
        assert_eq!(fixes[0].applicability, Applicability::Certain);
        assert_eq!(fixes[0].try_line(), "try: add `import Std (Map)`");
        assert_eq!(fixes[0].edits[0].new_text, ", Map");
        let guess = fixes_for(
            text,
            "E-UNKNOWN-FIELD",
            [3, 9, 3, 12],
            &[],
            None,
            Some("size"),
        );
        assert_eq!(guess[0].applicability, Applicability::Check);
        assert_eq!(guess[0].edits[0].new_text, "size");
        let text = "def b: Option Nat -> Nat\n  | Some n => n\n";
        let arms = fixes_for(
            text,
            "E-NONEXHAUSTIVE",
            [1, 2, 1, 15],
            &["None".into()],
            None,
            None,
        );
        assert_eq!(arms[0].try_line(), "try: add `| None => ?`");
        assert!(fixes_for(text, "E-TYPE-MISMATCH", [3, 9, 3, 12], &[], None, None).is_empty());
    }
}
