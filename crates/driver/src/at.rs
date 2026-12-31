//! Answers at a position (docs/proposals/editor-and-playground-roadmap.md
//! §3): the goal at the cursor, the hover, the parameters of the call being
//! typed, the quick fixes for a goal, and the context at any cursor.
//!
//! Each is a function over what checking recorded ([`FileAnswers`], the
//! text) or over a [`Session`], and answers with a plain struct that
//! serialises: the language server turns them into `lsp-types`, the
//! playground into JSON. Positions are zero-based lines and UTF-16 columns,
//! as in the language server protocol; ranges are [`Range`]s,
//! `[start line, start column, end line, end column]`.

use std::time::Duration;

use serde::Serialize;
use stitchwort_elab::project::{PlanNamespace, plan_known_theorems};
use stitchwort_syntax::{DEFAULT_STACK, Severity, SourceMap, parse_module_recovering};

use crate::completion::{self, Parameter};
use crate::driver::Session;
use crate::live::{FileAnswers, LiveGoalMark, LiveRef, Loc, Place, ScopeName};
use crate::nav::Range;
use crate::project::Files;
use crate::search_at::{
    AtOptions, AtReport, GoalAt, ProjectGoal, detours_through_a_closer, paste_text, search_at_text,
    search_at_text_in, tactic_proof,
};

// ---- text positions -----------------------------------------------------

/// The byte offset of a position (UTF-16 columns), clamped to the text.
pub fn offset_at(text: &str, line: u32, character: u32) -> usize {
    let (mut l, mut col) = (0u32, 0u32);
    for (i, c) in text.char_indices() {
        if l > line || (l == line && col >= character) {
            return i;
        }
        if c == '\n' {
            (l, col) = (l + 1, 0);
        } else {
            col += c.len_utf16() as u32;
        }
    }
    text.len()
}

/// The position (line, UTF-16 column) of a byte offset.
pub fn position_at(text: &str, offset: usize) -> (u32, u32) {
    let before = &text[..offset];
    let line = before.matches('\n').count() as u32;
    let start = before.rfind('\n').map_or(0, |i| i + 1);
    let col = before[start..].chars().map(|c| c.len_utf16() as u32).sum();
    (line, col)
}

/// `selection` without the whitespace at its ends (a selection often takes
/// in the space or the line break beside an expression). Unchanged if it is
/// all whitespace.
pub fn trimmed(text: &str, selection: Range) -> Range {
    let start = (selection[0], selection[1]);
    let end = (selection[2], selection[3]);
    let mut first = None;
    let mut last = None;
    let (mut line, mut col) = (0u32, 0u32);
    for c in text.chars() {
        let here = (line, col);
        if here >= end {
            break;
        }
        let after = (line, col + c.len_utf16() as u32);
        if here >= start && !c.is_whitespace() {
            first.get_or_insert(here);
            last = Some(after);
        }
        if c == '\n' {
            (line, col) = (line + 1, 0);
        } else {
            col = after.1;
        }
    }
    match (first, last) {
        (Some(s), Some(e)) => [s.0, s.1, e.0, e.1],
        _ => selection,
    }
}

/// The numeral literal the position is in or at the end of (`7`, `0.75`,
/// `1_000`), as a range; none if it isn't on one.
fn numeral_at(text: &str, line: u32, character: u32) -> Option<Range> {
    let line_text = text.split('\n').nth(line as usize)?;
    let units: Vec<u16> = line_text
        .strip_suffix('\r')
        .unwrap_or(line_text)
        .encode_utf16()
        .collect();
    let is_digit = |i: usize| {
        units
            .get(i)
            .is_some_and(|u| (b'0' as u16..=b'9' as u16).contains(u))
    };
    let is_part = |i: usize| {
        is_digit(i)
            || units.get(i) == Some(&(b'_' as u16))
            || (units.get(i) == Some(&(b'.' as u16)) && is_digit(i + 1) && i > 0 && is_digit(i - 1))
    };
    let character = character as usize;
    let at = if is_part(character) {
        character
    } else if character > 0 && is_part(character - 1) {
        character - 1
    } else {
        return None;
    };
    let (mut start, mut end) = (at, at + 1);
    while start > 0 && is_part(start - 1) {
        start -= 1;
    }
    while is_part(end) {
        end += 1;
    }
    // A numeral starts with a digit; a name such as `x1` or `_2` isn't one.
    let word_before = start > 0 && {
        let u = units[start - 1];
        u == b'_' as u16
            || u == b'\'' as u16
            || char::from_u32(u as u32).is_some_and(char::is_alphabetic)
    };
    (is_digit(start) && !word_before).then_some([line, start as u32, line, end as u32])
}

/// The identifier (letters, digits, `_` and `'`) the position is in or at
/// the end of, as a range; none if it isn't on one.
pub fn word_at(text: &str, line: u32, character: u32) -> Option<Range> {
    let line_text = text.split('\n').nth(line as usize)?;
    let line_text = line_text.strip_suffix('\r').unwrap_or(line_text);
    let is_word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    // UTF-16 columns of each character's start, and the end of the line.
    let mut columns = Vec::new();
    let mut col = 0u32;
    for c in line_text.chars() {
        columns.push((col, c));
        col += c.len_utf16() as u32;
    }
    let index = columns
        .iter()
        .position(|(c, _)| *c >= character)
        .unwrap_or(columns.len());
    let in_word = |i: usize| columns.get(i).is_some_and(|(_, c)| is_word(*c));
    // The cursor sits between two characters: the word is the one it touches.
    let mut at_i = if columns.get(index).is_some_and(|(c, _)| *c == character) && in_word(index) {
        index
    } else if index > 0 && in_word(index - 1) {
        index - 1
    } else {
        return None;
    };
    let mut start = at_i;
    while start > 0 && in_word(start - 1) {
        start -= 1;
    }
    while in_word(at_i + 1) {
        at_i += 1;
    }
    let end_col = columns[at_i].0 + columns[at_i].1.len_utf16() as u32;
    Some([line, columns[start].0, line, end_col])
}

// ---- goals --------------------------------------------------------------

/// One name in scope at a goal or a cursor.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Local {
    pub name: String,
    /// Its type as written (D3954).
    #[serde(rename = "type")]
    pub ty: String,
    /// What `ty` computes to, when that prints differently.
    #[serde(rename = "typeComputed", skip_serializing_if = "Option::is_none")]
    pub computed: Option<String>,
    /// For a `let` of data, its value.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    /// How it splits into its type's constructors, as written where it is
    /// in scope ([`Session::split_patterns`]).
    #[serde(skip)]
    pub splits: Option<Vec<String>>,
}

/// An open goal `?`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Goal {
    pub range: Range,
    /// What the hole is in: "`addZero`".
    pub owner: String,
    /// What must be shown (after `⊢`), as written (D3522).
    pub goal: String,
    /// What it computes to, when that prints differently.
    #[serde(rename = "goalComputed")]
    pub goal_computed: Option<String>,
    pub context: Vec<Local>,
    /// The facts there without a name, a line each, between the context and
    /// the goal (`_: p n`, and `k ≠ 5` from the arms above).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub facts: Vec<String>,
    /// Whether the goal is a proposition (a proof goal), if its sort was
    /// known when the hole was checked.
    #[serde(skip)]
    pub prop: Option<bool>,
    /// The notes the command line prints after the goal (why it may look
    /// odd, which case of an arm it is, and so on). For hover; the protocol
    /// carries them in `text`.
    #[serde(skip)]
    pub notes: Vec<String>,
    /// The goal as the command line prints it (the label, then the notes).
    pub text: String,
}

/// The open goals of a file, in the order checking reported them.
pub fn goals_of(file: &FileAnswers) -> Vec<Goal> {
    file.diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Goal)
        .filter_map(|d| {
            let data = d.goal.as_ref()?;
            let notes = note_lines(&d.notes);
            let mut body: Vec<String> = Vec::new();
            if let Some((_, first)) = d.labels.first()
                && !first.is_empty()
                && *first != d.message
            {
                body.push(first.clone());
            }
            body.extend(notes.iter().cloned());
            Some(Goal {
                range: d.range,
                owner: data.owner.clone(),
                goal: data.shown().to_string(),
                goal_computed: data.computed().map(str::to_string),
                context: (data.hypotheses.iter())
                    .map(|h| Local {
                        name: h.name.clone(),
                        ty: h.ty.clone(),
                        computed: h.computed.clone(),
                        value: h.value.clone(),
                        splits: h.splits.clone(),
                    })
                    .collect(),
                facts: data.facts.clone(),
                prop: data.prop,
                notes,
                text: body.join("\n"),
            })
        })
        .collect()
}

/// The notes of a diagnostic as the command line labels them: `Note: …` for
/// a lone note, `Note 1: …`, `Note 2: …` when there are several, so a
/// message that refers to "note 3" matches what the editor shows.
pub fn note_lines(notes: &[String]) -> Vec<String> {
    notes
        .iter()
        .enumerate()
        .map(|(i, note)| match notes.len() {
            1 => format!("Note: {note}"),
            _ => format!("Note {}: {note}", i + 1),
        })
        .collect()
}

/// The goal at `(line, character)`: the one whose `?` the position is on or
/// touches, else the nearest one (by line) in the same declaration of
/// `file` (its outline), else none. `goals` are the goals to choose from:
/// [`goals_of`] the file, or what an editor still shows (goals kept while
/// the text between declarations doesn't parse).
pub fn goal_at<'g>(
    goals: &'g [Goal],
    file: Option<&FileAnswers>,
    line: u32,
    character: u32,
) -> Option<&'g Goal> {
    let at = (line, character);
    let within = |r: Range, p: (u32, u32)| (r[0], r[1]) <= p && p <= (r[2], r[3]);
    goals.iter().find(|g| within(g.range, at)).or_else(|| {
        let declaration = file?
            .outline
            .iter()
            .find(|item| item.parent.is_none() && within(item.full_range, at))?
            .full_range;
        goals
            .iter()
            .filter(|g| within(declaration, (g.range[0], g.range[1])))
            .min_by_key(|g| g.range[0].abs_diff(line))
    })
}

/// What the declaration at the position relies on or waits for, if it does.
pub fn goal_mark_at(file: &FileAnswers, line: u32, character: u32) -> Option<&LiveGoalMark> {
    let within = |r: Range, p: (u32, u32)| (r[0], r[1]) <= p && p <= (r[2], r[3]);
    (file.goal_marks.iter()).find(|m| within(m.full_range, (line, character)))
}

/// What `mark` says ([`LiveGoalMark::whole`]) in pieces, in order: text, and
/// each place in it with where it leads, for a link.
pub fn linked(mark: &LiveGoalMark) -> Vec<(String, Option<&Loc>)> {
    let mut pieces = Vec::new();
    let whole = mark.whole();
    let mut rest = whole.as_str();
    while let Some((at, written, loc)) = (mark.places.iter())
        .filter_map(|(written, loc)| {
            // With its brackets: `a.sw:3:4` is also the start of `a.sw:3:46`.
            let at = rest.find(&format!("({written})"))? + 1;
            Some((at, written, loc))
        })
        .min_by_key(|(at, ..)| *at)
    {
        pieces.push((rest[..at].to_string(), None));
        pieces.push((written.clone(), Some(loc)));
        rest = &rest[at + written.len()..];
    }
    if !rest.is_empty() {
        pieces.push((rest.to_string(), None));
    }
    pieces
}

// ---- hover --------------------------------------------------------------

/// What to show over a position.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Hover {
    pub range: Range,
    pub markdown: String,
}

/// The reference at a position of the file `place`: a name written there,
/// or (in the program) a binder, which is a reference too when something
/// uses it.
pub fn reference_at(
    file: &FileAnswers,
    place: &Place,
    line: u32,
    character: u32,
) -> Option<LiveRef> {
    if let Place::Library(_) = place {
        return file.ref_at(line, character).cloned();
    }
    Some(match file.ref_at(line, character) {
        Some(r) if r.kind == "local" && r.ty.is_none() => {
            // A binder's own reference has no type: a use of it does.
            let (ty, cases) = file
                .binder_exactly(place, r.target.range)
                .map_or((None, None), |b| (b.ty, b.cases));
            LiveRef {
                ty,
                cases,
                ..r.clone()
            }
        }
        Some(r) => r.clone(),
        None => file.binder_at(place, line, character)?,
    })
}

/// The hover of a reference: its type, then what it is, its doc, and the
/// defaults a call left out.
pub fn hover_of(r: &LiveRef) -> Hover {
    let mut text = String::new();
    // A function shows its declaration's header, with its parameters named,
    // in place of the type and the line saying what it is.
    match (&r.header, r.kind) {
        (Some(header), "def" | "theorem" | "instance") => {
            text.push_str(&format!("```stitchwort\n{} {header}\n```", r.kind));
            if let Some(unfolded) = &r.unfolded {
                text.push_str(&format!("\nthat is, {unfolded}"));
            }
        }
        _ => {
            if let Some(ty) = &r.ty {
                text.push_str(&format!("```stitchwort\n{ty}\n```\n"));
                if let Some(unfolded) = &r.unfolded {
                    text.push_str(&format!("that is, {unfolded}\n"));
                }
            }
            let name = r.written.as_ref().unwrap_or(&r.name);
            text.push_str(&format!("{} `{name}`", r.kind));
        }
    }
    if let Some(doc) = &r.doc {
        text.push_str(&format!("\n\n{doc}"));
    }
    if let Some(defaults) = &r.defaults {
        text.push_str(&format!("\n\n{defaults}"));
    }
    if let Some(equations) = &r.equations {
        text.push_str(&format!("\n\n{equations}"));
    }
    Hover {
        range: r.range,
        markdown: text,
    }
}

/// The hover at `(line, character)` of the file `place`. With a
/// `selection` (not empty), the type of the smallest expression containing
/// it, if there is one; else what the name under the position is.
pub fn hover_at(
    file: &FileAnswers,
    place: &Place,
    text: Option<&str>,
    line: u32,
    character: u32,
    selection: Option<Range>,
) -> Option<Hover> {
    let selection = selection.map(|s| match text {
        Some(text) => trimmed(text, s),
        None => s,
    });
    if let Some(found) = selection.and_then(|s| selection_hover(file, place, text, s)) {
        return Some(found);
    }
    let mark = (file.goal_marks.iter()).find(|m| {
        let r = m.range;
        (r[0], r[1]) <= (line, character) && (line, character) < (r[2], r[3])
    });
    if let Some(r) = reference_at(file, place, line, character) {
        if let Some(shown) = alternatives_hover(file, &r, text) {
            return Some(shown);
        }
        let mut shown = hover_of(&r);
        if let Some(compared) = text.and_then(|t| repeat_line(&r, place, t)) {
            shown.markdown.push_str(&format!("\n\n{compared}"));
        }
        if let Some(mark) = mark {
            shown.markdown.push_str(&format!("\n\n{}", mark.whole()));
        }
        return Some(shown);
    }
    // A name the index has no reference for (a test's).
    if let Some(mark) = mark {
        return Some(Hover {
            range: mark.range,
            markdown: mark.whole(),
        });
    }
    // A proof tactic's keyword: a hint of what it does.
    if let Some(shown) = text.and_then(|t| crate::tactic_hover::hover_for(t, line, character)) {
        return Some(shown);
    }
    // An operator's own token (a name's is found above): the function it
    // stands for.
    if let Some(shown) =
        text.and_then(|t| crate::operator_hover::hover_for(file, t, line, character))
    {
        return Some(shown);
    }
    if let Some(shown) =
        text.and_then(|t| crate::comprehension_hover::hover_for(file, t, line, character))
    {
        return Some(shown);
    }
    // A numeral: its type, as a selection of it would give, which is what
    // tells `7 / 2` at `Rat` from the one at `Nat` (rat-literals.md §7).
    if let Some(text) = text
        && let Some(numeral) = numeral_at(text, line, character)
        && let Some(shown) = selection_hover(file, place, Some(text), numeral)
    {
        return Some(shown);
    }
    // A `?` itself: its goal, as the Goals panel shows it.
    let at = (line, character);
    let goal = goals_of(file)
        .into_iter()
        .find(|g| (g.range[0], g.range[1]) <= at && at <= (g.range[2], g.range[3]))?;
    let mut markdown = String::from("```stitchwort\n");
    for local in &goal.context {
        markdown.push_str(&format!("{}: {}\n", local.name, local.ty));
        if let Some(computed) = local
            .computed
            .as_deref()
            .and_then(stitchwort_syntax::computes_to_shown)
        {
            markdown.push_str(&format!("  computes to {computed}\n"));
        }
    }
    for fact in &goal.facts {
        markdown.push_str(&format!("{fact}\n"));
    }
    markdown.push_str(&format!("⊢ {}\n```", goal.goal));
    // The goal is in the code block: only what it doesn't show (what it
    // computes to, and the notes) follows, so it isn't repeated.
    if let Some(computed) =
        (goal.goal_computed.as_deref()).and_then(stitchwort_syntax::computes_to_shown)
    {
        markdown.push_str(&format!("\n\n  computes to {computed}"));
    }
    if !goal.notes.is_empty() {
        markdown.push_str(&format!("\n\n{}", goal.notes.join("\n")));
    }
    Some(Hover {
        range: goal.range,
        markdown,
    })
}

/// For a name written again in an arm's patterns, what that does
/// (docs/proposals/equality-patterns.md §4.1): "compared with `a` (column
/// 9): this arm matches only when they are equal". `r` is the reference
/// there, a use of the first; the text says which uses are in a pattern.
fn repeat_line(r: &LiveRef, place: &Place, text: &str) -> Option<String> {
    if r.kind != "local" || r.binding || r.range == r.target.range || r.target.place != *place {
        return None;
    }
    let mut sources = SourceMap::new();
    let id = sources.add("hover", "");
    let (module, _) = parse_module_recovering(id, text, DEFAULT_STACK);
    let start = offset_at(text, r.range[0], r.range[1]);
    let (first, _) = (stitchwort_elab::lint_guard_repeat::repeated_names(&module).into_iter())
        .find(|(_, later)| later.start as usize == start)?;
    let before = text.get(..first.start as usize)?;
    let line = before.matches('\n').count() as u32;
    let column = before.rsplit('\n').next()?.chars().count() + 1;
    let at = if line == r.range[0] {
        format!("column {column}")
    } else {
        format!("line {}, column {column}", line + 1)
    };
    let name = r.name.rsplit('.').next().unwrap_or(&r.name);
    Some(format!(
        "compared with `{name}` ({at}): this arm matches only when they are equal"
    ))
}

/// The hover of a name an or-pattern binds in each alternative, when its
/// type differs between them: one line for each, naming the alternative
/// (the body is checked once per alternative, D3694). `None` for any other
/// name, and for one with the same type everywhere (its ordinary hover).
fn alternatives_hover(file: &FileAnswers, r: &LiveRef, text: Option<&str>) -> Option<Hover> {
    if r.kind != "local" {
        return None;
    }
    let mut bindings: Vec<&LiveRef> = file
        .refs
        .iter()
        .filter(|o| o.binding && o.target == r.target)
        .collect();
    bindings.sort_by_key(|o| o.range);
    bindings.dedup_by_key(|o| o.range);
    if bindings.len() < 2 {
        return None;
    }
    let types: Vec<Option<&str>> = bindings.iter().map(|b| b.ty.as_deref()).collect();
    if types.iter().all(|t| *t == types[0]) {
        return None;
    }
    let short = r.name.rsplit('.').next().unwrap_or(&r.name);
    let mut markdown = String::from("```stitchwort\n");
    for (i, binding) in bindings.iter().enumerate() {
        let ty = binding.ty.as_deref().unwrap_or("(not used here)");
        let label = text
            .and_then(|t| alternative_label(t, binding.range))
            .unwrap_or_else(|| format!("alternative {}", i + 1));
        markdown.push_str(&format!("{short}: {ty}   -- in {label}\n"));
    }
    markdown.push_str(&format!(
        "```\nlocal `{short}`, bound in each of {} alternatives",
        bindings.len()
    ));
    Some(Hover {
        range: r.range,
        markdown,
    })
}

/// The alternative of an or-pattern a binder at `range` is in, as written:
/// the text from the last `|` or `(` before the binder to its end
/// (`Inl same`), the lines of an alternative written over several joined
/// into one. `None` when no such start is within a few lines.
fn alternative_label(text: &str, range: Range) -> Option<String> {
    /// How far back an alternative's start is looked for.
    const LINES_BACK: usize = 8;
    let end_line = range[2] as usize;
    let lines: Vec<&str> = text.split('\n').take(end_line + 1).collect();
    let last = lines.get(end_line)?;
    let mut utf16 = 0;
    let mut end = None;
    for (at, c) in last.char_indices() {
        if utf16 == range[3] {
            end = Some(at);
            break;
        }
        utf16 += c.len_utf16() as u32;
    }
    let end = end.or((utf16 == range[3]).then_some(last.len()))?;
    let first_line = end_line.saturating_sub(LINES_BACK);
    let mut before = lines[first_line..end_line].join("\n");
    if end_line > first_line {
        before.push('\n');
    }
    before.push_str(&last[..end]);
    let start = before.rfind(['|', '(']).map_or(0, |i| i + 1);
    let label = before[start..]
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    (!label.is_empty()).then(|| format!("`{label}`"))
}

/// The type of the smallest expression containing `selection`.
fn selection_hover(
    file: &FileAnswers,
    place: &Place,
    text: Option<&str>,
    selection: Range,
) -> Option<Hover> {
    // A name on its own: a binder gets its own type (or nothing, when it's
    // unused); the expression around it isn't what was selected.
    if text.and_then(|t| word_at(t, selection[0], selection[1])) == Some(selection) {
        if let Some(binder) = file.binder_exactly(place, selection) {
            return Some(hover_of(&binder));
        }
        if file.exprs.iter().all(|(r, _, _)| *r != selection) {
            return None;
        }
    }
    let (range, ty, unfolded) = file.expr_covering(selection)?;
    let mut markdown = format!("```stitchwort\n{ty}\n```");
    if let Some(unfolded) = unfolded {
        markdown.push_str(&format!("\nthat is, {unfolded}"));
    }
    Some(Hover { range, markdown })
}

// ---- signature ----------------------------------------------------------

/// The call whose argument the cursor is in, and the function's parameters.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Signature {
    /// The function, as written (`clampTo`, `xs.map`).
    pub function: String,
    /// The function's type with its parameters named
    /// (`(low: Nat) -> [n: Nat] -> Nat`).
    pub signature: String,
    /// The bracket was `[`: implicit parameters are wanted.
    pub implicit: bool,
    /// The parameters already given by name.
    pub given: Vec<String>,
    /// All the named parameters, in order.
    pub parameters: Vec<Parameter>,
}

impl Signature {
    /// The parameters that can still be named here: of the kind of bracket
    /// the cursor follows, and not given yet.
    pub fn wanted(&self) -> impl Iterator<Item = &Parameter> {
        (self.parameters.iter())
            .filter(|p| p.implicit == self.implicit && !self.given.contains(&p.name))
    }
}

/// The call whose argument is being started at byte `offset` of `text` (the
/// cursor right after `(` or `[` and a partial name), with the function's
/// parameters. The function is found by its name among the file's last
/// published references, so an edit that doesn't parse (the call being
/// typed) doesn't hide it.
pub fn signature_at(file: &FileAnswers, text: &str, offset: usize) -> Option<Signature> {
    let call = completion::call_at(text, offset)?;
    let signature = printed_signature(file, &call.head, None)?;
    Some(Signature {
        function: call.head,
        signature: signature.to_string(),
        implicit: call.implicit,
        given: call.given,
        parameters: completion::parameters(signature),
    })
}

/// The printed type of the function `head` (as written), from the
/// references the file last published. Where `head` is written (byte
/// offsets in `text`) the reference recorded there says which function it
/// is, even when another in the file has the same short name; only a head
/// with no function referenced there (text that didn't check) is found by
/// its name.
fn printed_signature<'a>(
    file: &'a FileAnswers,
    head: &str,
    written: Option<(&str, (usize, usize))>,
) -> Option<&'a str> {
    if let Some((text, (from, to))) = written {
        let (start, end) = (position_at(text, from), position_at(text, to));
        // `xs.map`: the last reference in the head is the function.
        let found = (file.refs.iter())
            .filter(|r| (r.range[0], r.range[1]) >= start && (r.range[2], r.range[3]) <= end)
            .max_by_key(|r| (r.range[0], r.range[1]));
        if let Some(signature) = found.and_then(|r| r.signature.as_deref()) {
            return Some(signature);
        }
    }
    let last = head.rsplit('.').next().unwrap_or(head);
    file.refs
        .iter()
        .filter(|r| r.name == last || r.name.ends_with(&format!(".{last}")))
        .find_map(|r| r.signature.as_deref())
}

/// A call's signature for the editor to show, with the parameter the
/// cursor is at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureHelp {
    /// `clampTo (low: Nat) (high: Nat) (value: Nat): Nat`.
    pub label: String,
    /// Where each parameter is in `label`, in UTF-16 units, in order.
    pub parameters: Vec<[u32; 2]>,
    /// The parameter (an index in `parameters`) the cursor is at.
    pub active: Option<usize>,
}

/// The signature of the innermost call around byte `offset` of `text`
/// whose function has a published type with parameters, and the parameter
/// the cursor is at: the next one without a name, or the one the cursor's
/// `(name := …)` names.
pub fn signature_help_at(file: &FileAnswers, text: &str, offset: usize) -> Option<SignatureHelp> {
    completion::calls_at(text, offset)
        .into_iter()
        .find_map(|call| {
            let ty = printed_signature(file, &call.head, Some((text, call.head_at)))?;
            let mut parts = completion::segments(ty);
            let result = parts.pop()?;
            if parts.is_empty() {
                return None;
            }
            let mut label = call.head.clone();
            let mut spans = Vec::new();
            let width = |s: &str| u32::try_from(s.encode_utf16().count()).unwrap_or(u32::MAX);
            for part in &parts {
                label.push(' ');
                let start = width(&label);
                // An unnamed parameter is its type: bracketed where it
                // has several words, so that it reads as one.
                if part.contains(' ') && !part.starts_with(['(', '[']) {
                    label.push_str(&format!("({part})"));
                } else {
                    label.push_str(part);
                }
                spans.push([start, width(&label)]);
            }
            label.push_str(": ");
            label.push_str(result);
            let named = |p: &&str| completion::parameter(p);
            let active = match &call.named {
                Some(name) => parts
                    .iter()
                    .position(|p| named(p).is_some_and(|p| &p.name == name)),
                None => parts
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| !p.starts_with('['))
                    .filter(|(_, p)| named(p).is_none_or(|p| !call.given.contains(&p.name)))
                    .map(|(i, _)| i)
                    .nth(call.position),
            };
            Some(SignatureHelp {
                label,
                parameters: spans,
                active,
            })
        })
}

// ---- quick fixes --------------------------------------------------------

/// A quick fix: replace `range` with `new_text`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Action {
    pub title: String,
    pub range: Range,
    #[serde(rename = "newText")]
    pub new_text: String,
}

/// Options for the quick fixes' search: the simplest closer alone if one
/// closes the goal (SW-2966); else the top three, within 5 s, and no more
/// candidates once `wanted` have closed the goal.
pub fn action_options(wanted: usize) -> AtOptions {
    AtOptions {
        limit: 3,
        stop_after_closing: Some(wanted),
        simplest_first: true,
        time: Duration::from_secs(5),
        ..Default::default()
    }
}

/// The quick fixes for what `search --at` found at the `?` at `range` of
/// `text`: each tactic that closes it alone, then the top three closing
/// proofs, written as they go there (in brackets where the `?` is an
/// argument). A closing proof that only ends in one of those tactics after
/// a lemma is left out ([`detours_through_a_closer`]).
pub fn actions_from(report: &AtReport, text: &str, range: Range) -> Vec<Action> {
    let span = (
        offset_at(text, range[0], range[1]),
        offset_at(text, range[2], range[3]),
    );
    let action = |title: String, proof: &str| Action {
        title,
        range,
        new_text: paste_text(text, span, proof),
    };
    let mut actions: Vec<Action> = (report.tactics.iter())
        .map(|t| {
            let proof = tactic_proof(report, t);
            action(
                format!("Replace ? with `{proof}` (closes it alone)"),
                &proof,
            )
        })
        .collect();
    for s in report
        .results
        .iter()
        .filter(|s| s.class != "applicable")
        .filter(|s| !detours_through_a_closer(report, s))
        .take(3)
    {
        actions.push(action(
            format!("Replace ? with `{}` ({}, {})", s.proof, s.class, s.name),
            &s.proof,
        ));
    }
    actions
}

fn goal_line(range: Range) -> GoalAt {
    GoalAt::Line(range[0] as usize + 1, Some(range[1] as usize + 1))
}

/// The quick fixes that replace the goal `?` at `range` of `text` (a file
/// on its own, named `name`) with a proof that closes it; `cache` is the
/// check cache's folder, if one is used. `None` if the search can't run.
pub fn actions_at_text(
    new_session: &dyn Fn() -> Session,
    name: &str,
    text: &str,
    range: Range,
    options: &AtOptions,
    cache: Option<&std::path::Path>,
) -> Option<Vec<Action>> {
    let report = search_at_text(new_session, name, text, goal_line(range), options, cache).ok()?;
    Some(actions_from(&report, text, range))
}

/// [`actions_at_text`] searching in `session`, which a host keeps with the
/// library loaded (SW-1241); `new_session` makes the checking session.
pub fn actions_at_text_in(
    session: &mut Session,
    new_session: &dyn Fn() -> Session,
    name: &str,
    text: &str,
    range: Range,
    options: &AtOptions,
) -> Option<Vec<Action>> {
    let report = search_at_text_in(
        session,
        new_session,
        name,
        text,
        goal_line(range),
        options,
        None,
    )
    .ok()?;
    Some(actions_from(&report, text, range))
}

impl Session {
    /// [`actions_at_text`] for a goal in the file `path` of a project, whose
    /// files are `files` (the editor's unsaved text laid over the disk's,
    /// say): the project's namespaces through its check cache, the goal
    /// read and the proofs checked in the file's namespace, as `search
    /// --at` does ([`Session::search_at_project`]). `text` is the file's
    /// text as the editor has it.
    #[allow(clippy::too_many_arguments)]
    pub fn actions_at_project(
        &mut self,
        project: &str,
        files: &dyn Files,
        path: &str,
        cache: Option<&std::path::Path>,
        text: &str,
        range: Range,
        options: &AtOptions,
    ) -> Option<Vec<Action>> {
        let goal = ProjectGoal {
            project,
            files,
            path,
            cache,
            at: goal_line(range),
        };
        let report = self.search_at_project(&goal, options).ok()?;
        Some(actions_from(&report, text, range))
    }
}

// ---- context -----------------------------------------------------------

/// A project's file loaded with a probe: its text, the project's namespaces,
/// its id, and what checking its namespace found.
type ProbedFile = (
    String,
    Vec<String>,
    stitchwort_syntax::FileId,
    Vec<stitchwort_syntax::Diagnostic>,
);

/// What checking a file finds ([`Session::check_file_at_text`]): enough to
/// write an edit of its variables, and to compare the file with what an edit
/// makes of it.
#[derive(Clone, Debug)]
pub struct FileCheck {
    /// The context at the position asked, if checking got there.
    pub context: Option<Context>,
    /// The errors, warnings and hints.
    pub found: Vec<FoundAt>,
    /// Each place in the file that names a local variable.
    pub locals: Vec<LocalUse>,
}

/// One of the diagnostics of a [`FileCheck`].
#[derive(Clone, Debug)]
pub struct FoundAt {
    pub severity: Severity,
    pub code: &'static str,
    /// Its line in the file; `None` for one of another file.
    pub line: Option<u32>,
}

/// A place that names a local variable, in bytes of the file's text.
#[derive(Clone, Debug)]
pub struct LocalUse {
    /// Where the variable is bound.
    pub binder: std::ops::Range<usize>,
    pub at: std::ops::Range<usize>,
    /// A record's field and the variable at once, `{ name }`.
    pub pun: bool,
}

/// What is known at a cursor: the type of the smallest expression there,
/// and the names in scope; or, on a step of a proof, the goal after it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Context {
    /// The expression (or step) the answer is about.
    pub range: Range,
    /// Its type: what it was checked against when `checked` (the expected
    /// type), else the type found for it.
    #[serde(rename = "type")]
    pub ty: String,
    /// What `ty` computes to, when that prints differently (D3522: `ty` is
    /// as written).
    #[serde(rename = "typeComputed")]
    pub ty_computed: Option<String>,
    pub checked: bool,
    /// Whether `ty` is a proposition: the answer is a goal to prove, not the
    /// type of a program's expression.
    pub proof: bool,
    /// The type found for the expression, when it isn't `ty`, the one it
    /// was checked against (D3499: `expected T`, `has type U`).
    pub found: Option<String>,
    /// The names in scope there, a variable before anything whose type
    /// mentions it; the same list and the same printing as a goal's.
    pub locals: Vec<Local>,
    /// The facts there without a name, as [`Goal::facts`].
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub facts: Vec<String>,
    /// The notes on what is listed, as a `?` there would have them.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    /// The declaration it is in, as written.
    pub declaration: Option<String>,
    /// The step of the proof the cursor is on, if any.
    pub step: Option<Step>,
    /// Every step of the declaration, in source order.
    pub steps: Vec<Step>,
}

/// A step of a proof: a place where its goal changes
/// (docs/proposals/goal-at-any-point.md §3.1).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Step {
    /// `match`, `arm`, `rewriteRule`, `calcLine`, `lambda`, `let`, `if`, or
    /// `statement` in a declaration's signature (its body's goal).
    pub form: &'static str,
    /// Where it is, as a reader would name it: "rule 2 of 2 of `rewrite`".
    pub description: String,
    /// The text it answers for: a rule, an arm's pattern, a calc line up to
    /// its proof, a parameter, a `let`'s name.
    pub range: Range,
    /// Which of how many, from 1: a rule of its `rewrite`, an arm of its
    /// `match`, a line of its `calc`, `then` (1) or `else` (2).
    pub index: Option<usize>,
    pub of: Option<usize>,
    /// The goal before the step: for a `calc` line, what the lines before
    /// it prove.
    pub before: Option<String>,
    /// What `before` computes to, when that prints differently.
    #[serde(rename = "beforeComputed")]
    pub before_computed: Option<String>,
    /// The goal after it: for a `calc` line, the line's statement.
    pub after: String,
    /// What `after` computes to, when that prints differently.
    #[serde(rename = "afterComputed")]
    pub after_computed: Option<String>,
    /// Whether the goals are propositions.
    pub proof: bool,
    /// The names the step brings into scope.
    pub adds: Vec<String>,
    /// A rewrite rule's equation as used, its unknowns solved.
    pub rule: Option<String>,
    /// For `rewrite … at h`: `h`, whose type the rules rewrite.
    pub target: Option<String>,
    /// The names in scope after the step.
    pub locals: Vec<Local>,
}

impl Step {
    fn of(step: stitchwort_elab::StepAt, text: &str) -> Step {
        use stitchwort_elab::StepForm;
        let (l1, c1) = position_at(text, step.head.start as usize);
        let (l2, c2) = position_at(text, step.head.end as usize);
        let written = (text.get(step.head.start as usize..step.head.end as usize))
            .unwrap_or("")
            .trim()
            .trim_end_matches("=>")
            .trim_end_matches(":=")
            .trim();
        let numbered = |what: &str| match step.index {
            Some((i, n)) => format!("{what} {} of {n}", i + 1),
            None => what.to_string(),
        };
        // A declaration's own body, `name (params): T := body`, is the arm
        // of no `match`: its head is the signature, and what it adds are the
        // parameters, the declaration's own.
        let statement = step.form == StepForm::Arm && !written.starts_with('|');
        let description = match step.form {
            _ if statement => "the statement".into(),
            StepForm::Match => match step.index {
                Some((_, n)) => format!("`match` with {n} arm{}", if n == 1 { "" } else { "s" }),
                None => "`match`".into(),
            },
            StepForm::Arm => format!("{}, `{written}`", numbered("arm")),
            StepForm::RewriteRule => match &step.target {
                Some(h) => format!("{} of `rewrite … at {h}`", numbered("rule")),
                None => format!("{} of `rewrite`", numbered("rule")),
            },
            StepForm::RepeatedRule => {
                format!(
                    "{} of `rewrite repeatedly`, by `{written}`",
                    numbered("step")
                )
            }
            StepForm::CalcLine => format!("{} of `calc`, `{written}`", numbered("line")),
            StepForm::Lambda => format!("parameter `{written}`"),
            StepForm::Let => format!("`let {written}`"),
            StepForm::If => match step.index {
                Some((1, _)) => "`else` of `if`".into(),
                _ => "`then` of `if`".into(),
            },
        };
        let before = match step.before {
            Some(computed) => {
                let (shown, computed) = written_first(computed, step.before_written);
                (Some(shown), computed)
            }
            None => (None, None),
        };
        let after = written_first(step.after, step.after_written);
        Step {
            form: if statement {
                "statement"
            } else {
                step.form.name()
            },
            description,
            range: [l1, c1, l2, c2],
            index: step.index.map(|(i, _)| i + 1),
            of: step.index.map(|(_, n)| n),
            before: before.0,
            before_computed: before.1,
            after: after.0,
            after_computed: after.1,
            proof: step.proof,
            adds: if statement { Vec::new() } else { step.adds },
            rule: step.rule,
            target: step.target,
            locals: step.locals.into_iter().map(Local::of).collect(),
        }
    }
}

/// What a reader sees first and what it computes to, from a goal's computed
/// print and its print as written, if that differs (D3522).
fn written_first(computed: String, written: Option<String>) -> (String, Option<String>) {
    match written {
        Some(written) => (written, Some(computed)),
        None => (computed, None),
    }
}

impl Local {
    fn of(h: stitchwort_syntax::Hypothesis) -> Local {
        Local {
            name: h.name,
            ty: h.ty,
            computed: h.computed,
            value: h.value,
            splits: h.splits,
        }
    }
}

/// The line `computes to …` under a goal printed after `indent` columns,
/// plain (the editors dim it), if short enough to show
/// ([`stitchwort_syntax::computes_to_shown`]).
fn computes_to(out: &mut String, indent: usize, computed: &Option<String>) {
    if let Some(computed) = computed
        .as_deref()
        .and_then(stitchwort_syntax::computes_to_shown)
    {
        out.push_str(&format!("{:indent$}computes to {computed}\n", ""));
    }
}

impl Context {
    /// The answer as the command line prints it: where it is, the names in
    /// scope, then `⊢ goal` in a proof or `expected T` in a program (and
    /// `has type U` when the expression's own type differs); on a step, the
    /// goal before and after it.
    pub fn render_text(&self) -> String {
        let mut out = String::new();
        if let Some(declaration) = &self.declaration {
            match &self.step {
                Some(step) => out.push_str(&format!("in `{declaration}`, {}\n", step.description)),
                None => out.push_str(&format!("in `{declaration}`\n")),
            }
        }
        let added =
            |name: &str| (self.step.as_ref()).is_some_and(|s| s.adds.iter().any(|a| a == name));
        for local in &self.locals {
            let mark = if added(&local.name) { "+ " } else { "" };
            match &local.value {
                Some(value) => out.push_str(&format!(
                    "  {mark}{}: {} := {value}\n",
                    local.name, local.ty
                )),
                None => out.push_str(&format!("  {mark}{}: {}\n", local.name, local.ty)),
            }
            computes_to(&mut out, 4 + mark.len(), &local.computed);
        }
        for fact in &self.facts {
            out.push_str(&format!("  {fact}\n"));
        }
        let goal = |proof: bool| if proof { "⊢" } else { "expected" };
        match &self.step {
            Some(step) => {
                // `rewrite … at h` rewrites `h`'s type, not the goal.
                let target = step.target.as_ref().map(|h| format!("{h}:"));
                let label = target.as_deref().unwrap_or(goal(step.proof));
                match step.form {
                    "calcLine" => {
                        if let Some(before) = &step.before {
                            out.push_str(&format!("  so far {before}\n"));
                            computes_to(&mut out, 9, &step.before_computed);
                        }
                        out.push_str(&format!("  line   {label} {}\n", step.after));
                        computes_to(&mut out, 9, &step.after_computed);
                    }
                    "match" | "statement" => {
                        out.push_str(&format!("  {label} {}\n", step.after));
                        computes_to(&mut out, 2, &step.after_computed);
                    }
                    _ => {
                        let at = 9;
                        if let Some(before) = &step.before {
                            out.push_str(&format!("  before {label} {before}\n"));
                            computes_to(&mut out, at, &step.before_computed);
                        }
                        if let Some(rule) = &step.rule {
                            out.push_str(&format!("  rule   {rule}\n"));
                        }
                        out.push_str(&format!("  after  {label} {}\n", step.after));
                        computes_to(&mut out, at, &step.after_computed);
                    }
                }
            }
            // Nothing was expected: the type is the one found.
            None if !self.checked && !self.proof => {
                out.push_str(&format!("  has type {}\n", self.ty))
            }
            None => {
                out.push_str(&format!("  {} {}\n", goal(self.proof), self.ty));
                computes_to(&mut out, 2, &self.ty_computed);
                if let Some(found) = &self.found {
                    out.push_str(&format!("  has type {found}\n"));
                }
            }
        }
        for note in &self.notes {
            out.push_str(&format!("Note: {note}\n"));
        }
        out
    }
}

/// The context at `(line, character)` of the standard library's file
/// `path` (under `std/`: `Nat/Arith.sw`, `core/Decidable.sw`), checked
/// from source with a probe, so it costs a check of the file and what it
/// uses. A library file's `test`s are checked too (not run), so a
/// position inside a test's body has an answer; a core file has none. A
/// core file is checked at the session's start, with the rest of the
/// core, whose joined text holds it. None where no checked expression
/// contains the position, or `path` isn't a library file.
pub fn context_at_std(stack: usize, path: &str, line: u32, character: u32) -> Option<Context> {
    if path.starts_with("core/") {
        let layout = stitchwort_elab::core_layout();
        let start: usize = (layout.iter())
            .take_while(|(p, _)| *p != path)
            .map(|(_, len)| len)
            .sum();
        let (_, len) = layout.iter().find(|(p, _)| *p == path)?;
        let core = stitchwort_elab::prelude();
        let own = core.get(start..start + len)?;
        let offset = start + offset_at(own, line, character);
        let session = Session::try_probing_core_for_stack(stack, offset as u32).ok()?;
        let mut context = session.probed(core)?;
        // Positions are in the file, not in the core's joined text.
        let before = core[..start].matches('\n').count() as u32;
        context.shift_lines(before);
        return Some(context);
    }
    let index = stitchwort_elab::LibraryIndex::standard(stack).ok()?;
    let file = index.files.iter().skip(1).find(|f| f.path == path)?;
    let mut session = Session::try_navigable_for_stack(stack).ok()?;
    let offset = offset_at(&file.text, line, character);
    session.elab.probe_context(file.id, offset as u32);
    let _ = session
        .elab
        .check_library_targets_with_tests(&[path.to_string()]);
    session.probed(&file.text)
}

impl Context {
    /// Moves every position up by `lines` lines.
    fn shift_lines(&mut self, lines: u32) {
        let up = |r: &mut Range| {
            r[0] -= lines;
            r[2] -= lines;
        };
        up(&mut self.range);
        for step in self.step.iter_mut().chain(self.steps.iter_mut()) {
            up(&mut step.range);
        }
    }
}

impl Session {
    fn probed(&self, text: &str) -> Option<Context> {
        let found = self.elab.take_probed_context()?;
        let (l1, c1) = position_at(text, found.span.start as usize);
        let (l2, c2) = position_at(text, found.span.end as usize);
        let ty = written_first(found.ty, found.ty_written);
        Some(Context {
            range: [l1, c1, l2, c2],
            ty: ty.0,
            ty_computed: ty.1,
            checked: found.checked,
            proof: found.proof,
            found: found.found,
            locals: found.locals.into_iter().map(Local::of).collect(),
            facts: found.facts,
            notes: found.notes,
            declaration: found.declaration,
            step: found.step.map(|s| Step::of(s, text)),
            steps: (found.steps.into_iter())
                .map(|s| Step::of(s, text))
                .collect(),
        })
    }

    /// The context at `(line, character)` of `text`, a file on its own
    /// named `name`, loaded into this session (a fresh one): the file is
    /// checked with a probe at the position ([`stitchwort_elab::Elaborator::
    /// probe_context`]), so it costs a check of the file. None if no
    /// expression that was checked contains the position: it is in a
    /// signature, a pattern, a comment, or a declaration that doesn't parse
    /// or whose checking stopped before reaching it.
    pub fn context_at_text(
        &mut self,
        name: &str,
        text: &str,
        line: u32,
        character: u32,
    ) -> Option<Context> {
        let offset = offset_at(text, line, character) as u32;
        self.ensure_navigation();
        self.elab.probe_context(self.sources.next_id(), offset);
        let _ = self.load(name, text);
        self.probed(text)
    }

    /// [`Session::context_at_text`] for a file of a project, as
    /// [`Session::actions_at_project`] reads one: the project's other
    /// namespaces through the check cache, then the file's namespace with
    /// the probe, its text taken from `files` (the editor's text laid over
    /// the disk's, say).
    pub fn context_at_project(
        &mut self,
        project: &str,
        files: &dyn Files,
        path: &str,
        cache: Option<&std::path::Path>,
        line: u32,
        character: u32,
    ) -> Option<Context> {
        let (text, ..) = self.probe_project(project, files, path, cache, |e, file, text, _| {
            e.probe_context(file, offset_at(text, line, character) as u32);
        })?;
        self.probed(&text)
    }

    /// What checking `text`, a file on its own named `name`, finds, loaded
    /// into this session (a fresh one), with the context at the line and
    /// column `at`.
    pub fn check_file_at_text(
        &mut self,
        name: &str,
        text: &str,
        at: Option<(u32, u32)>,
    ) -> FileCheck {
        self.ensure_navigation();
        let file = self.sources.next_id();
        if let Some((line, character)) = at {
            (self.elab).probe_context(file, offset_at(text, line, character) as u32);
        }
        let warned = self.warnings.len();
        let found = match self.load(name, text) {
            Ok(_) => self.warnings.split_off(warned),
            Err(found) => found,
        };
        self.file_check(file, text, &found)
    }

    /// [`Session::check_file_at_text`] for a file of a project, read as
    /// [`Session::context_at_project`] reads one: what it finds is told of
    /// the file's namespace. `None` if the project doesn't load that far.
    pub fn check_file_at_project(
        &mut self,
        project: &str,
        files: &dyn Files,
        path: &str,
        cache: Option<&std::path::Path>,
        at: Option<(u32, u32)>,
    ) -> Option<FileCheck> {
        let (text, _, file, found) =
            self.probe_project(project, files, path, cache, |e, file, text, _| match at {
                Some((line, character)) => {
                    e.probe_context(file, offset_at(text, line, character) as u32)
                }
                None => e.check_afresh(file),
            })?;
        Some(self.file_check(file, &text, &found))
    }

    /// What [`Session::check_file_at_text`] finds in the declaration on line
    /// `line` of `text`: the theorems that it doesn't use, and nor do the
    /// file's programs, aren't checked, so nothing is told of them.
    pub fn check_declaration_at_text(
        &mut self,
        name: &str,
        text: &str,
        line: u32,
        at: Option<(u32, u32)>,
    ) -> FileCheck {
        self.ensure_navigation();
        let file = stitchwort_syntax::SourceMap::new().add(name, text);
        let (module, _) =
            stitchwort_syntax::parse_module_recovering(file, text, self.elab.options.limits.stack);
        let namespace = (module.namespace.as_ref()).map_or("", |n| n.path.text.as_str());
        self.elab.options.skip_theorems = others_left_out(
            PlanNamespace {
                name: namespace,
                modules: vec![&module],
                pruned: true,
            },
            file,
            text,
            line,
        );
        let found = self.check_file_at_text(name, text, at);
        self.elab.options.skip_theorems.clear();
        found
    }

    /// [`Session::check_declaration_at_text`] for a file of a project.
    /// `None` if the project doesn't load that far.
    pub fn check_declaration_at_project(
        &mut self,
        project: &str,
        files: &dyn Files,
        path: &str,
        cache: Option<&std::path::Path>,
        line: u32,
        at: Option<(u32, u32)>,
    ) -> Option<FileCheck> {
        let (text, _, file, found) =
            self.probe_project(project, files, path, cache, |e, file, text, namespace| {
                e.options.skip_theorems = others_left_out(namespace, file, text, line);
                match at {
                    Some((line, character)) => {
                        e.probe_context(file, offset_at(text, line, character) as u32)
                    }
                    None => e.check_afresh(file),
                }
            })?;
        Some(self.file_check(file, &text, &found))
    }

    fn file_check(
        &self,
        file: stitchwort_syntax::FileId,
        text: &str,
        found: &[stitchwort_syntax::Diagnostic],
    ) -> FileCheck {
        let found = (found.iter())
            .map(|d| {
                let at = d.labels.first().map(|l| l.span).filter(|s| s.file == file);
                FoundAt {
                    severity: d.severity,
                    code: d.code,
                    line: at.map(|s| position_at(text, s.start as usize).0),
                }
            })
            .collect();
        FileCheck {
            context: self.probed(text),
            found,
            locals: crate::nav::locals_of(self, file),
        }
    }

    /// What can be written after the `.` at byte `dot` of `text`, a file
    /// on its own named `name`, loaded into this session (a fresh one): the
    /// file is checked with a dummy name after the dot, which a probe
    /// records the members for ([`stitchwort_elab::Elaborator::
    /// probe_members`]), so it costs a check of the file. `wanted` is the
    /// part of the name typed already, which the dummy replaces. None if
    /// checking never reaches the dot.
    pub fn members_at_text(
        &mut self,
        name: &str,
        text: &str,
        dot: usize,
        wanted: usize,
    ) -> Option<Vec<ScopeName>> {
        let probed = with_dummy(text, dot, wanted);
        self.ensure_navigation();
        self.elab
            .probe_members(self.sources.next_id(), (dot + 1) as u32);
        let _ = self.load(name, &probed);
        self.elab.take_probed_members()
    }

    /// [`Session::members_at_text`] for a file of a project, read as
    /// [`Session::context_at_project`] reads one: `files` give its text
    /// with the dummy written in already ([`with_dummy`]).
    pub fn members_at_project(
        &mut self,
        project: &str,
        files: &dyn Files,
        path: &str,
        cache: Option<&std::path::Path>,
        dot: usize,
    ) -> Option<Vec<ScopeName>> {
        let (text, namespaces, ..) =
            self.probe_project(project, files, path, cache, |e, file, _, _| {
                e.probe_members(file, (dot + 1) as u32);
            })?;
        let mut found = self.elab.take_probed_members()?;
        // After a prefix of the project's namespaces (`Proj.`), those under
        // it, though the file's namespace doesn't use them and they aren't
        // loaded.
        let written = text[..dot]
            .rsplit(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'' || c == '.'))
            .next()
            .unwrap_or_default();
        // A relative prefix (`Other.` in `Proj.Main`) means the namespace
        // beside the file's own.
        let own = text
            .lines()
            .find_map(|l| l.strip_prefix("namespace "))
            .map(str::trim)
            .unwrap_or_default();
        let beside = own.rfind('.').map_or("", |i| &own[..=i]);
        for ns in &namespaces {
            let Some(under) = (ns.strip_prefix(&format!("{written}.")))
                .or_else(|| ns.strip_prefix(&format!("{beside}{written}.")))
            else {
                continue;
            };
            let name = under.split('.').next().unwrap_or_default();
            if !written.is_empty() && !found.iter().any(|n| n.name == name) {
                found.push(ScopeName {
                    name: name.to_string(),
                    key: format!("{written}.{name}"),
                    kind: "namespace",
                    ty: None,
                    own: false,
                    import: None,
                });
            }
        }
        Some(found)
    }

    /// Starts navigation recording when it isn't on already: starting it
    /// again replaces the recorder and drops expression types, which key the
    /// editor's library cache entries (`+nav+ty`) (SW-7171, SW-7174).
    fn ensure_navigation(&mut self) {
        if !self.elab.navigation_enabled() {
            self.elab.enable_navigation();
        }
    }

    /// Turns navigation recording on and loads every library file, as the
    /// probes of a project's file need; false if the library doesn't load.
    /// A session marked ([`Session::mark`]) after this and rewound to the
    /// mark keeps the library, so the probes that follow don't do it again.
    /// A session that records navigation already (the editor's, which also
    /// records expression types) is left as it is: starting the recording
    /// again drops the types, and the library's cache entries, keyed by
    /// those modes, would then all miss (35 s from source, SW-7171).
    pub fn load_libraries_for_probes(&mut self) -> bool {
        if self.elab.all_libraries_loaded() {
            return true;
        }
        self.ensure_navigation();
        self.elab.load_all_libraries().is_ok()
    }

    /// Has the probes of a project's file ([`Session::context_at_project`],
    /// [`Session::members_at_project`]) load the library files that the file
    /// uses, as those of a file on its own do, for a host whose check cache
    /// hasn't got the whole library yet. The context is the same; members
    /// that files not loaded add have no type, and are left out where only
    /// loading would tell whether they are members.
    pub fn probe_on_demand(&mut self) {
        self.probes_on_demand = true;
    }

    /// Loads what the namespace of the project's file `path` uses, and that
    /// namespace with the probe `probe` sets (given the file's id and
    /// text, and the namespace's syntax), if it got that far. Theorems that
    /// `probe` leaves out are left out of this check only.
    fn probe_project(
        &mut self,
        project: &str,
        files: &dyn Files,
        path: &str,
        cache: Option<&std::path::Path>,
        probe: impl FnOnce(
            &mut stitchwort_elab::Elaborator,
            stitchwort_syntax::FileId,
            &str,
            PlanNamespace,
        ),
    ) -> Option<ProbedFile> {
        if let Some(dir) = cache {
            self.use_check_cache(dir);
        }
        if let Some(include) = files.include_files() {
            self.include_from(include);
        }
        if self.probes_on_demand {
            self.ensure_navigation();
        } else {
            self.load_libraries_for_probes().then_some(())?;
        }
        let sources = crate::project::project_sources(files, project, &mut self.sources).ok()?;
        if !sources.iter().any(|(p, _)| p == path) {
            return None;
        }
        let parsed = crate::project::parse_files(self, project, sources);
        let (file_id, text) = (parsed.iter())
            .find(|f| f.path == path)
            .map(|f| (f.id, f.text.clone()))?;
        let analysis = crate::project::analyse_parsed(&mut self.elab, project, parsed);
        let namespace = (analysis.namespaces.iter()).find(|n| n.files.contains(&file_id))?;
        let ns = namespace.name.clone();
        // The probe goes in just before the file's namespace is checked,
        // which the file id keys.
        let syntax = PlanNamespace {
            name: &ns,
            modules: namespace.modules(),
            pruned: true,
        };
        probe(&mut self.elab, file_id, &text, syntax);
        let loaded = self.load_for_probe(project, &analysis, &ns);
        self.elab.options.skip_theorems.clear();
        let loaded = loaded.ok()?;
        Some((
            text,
            analysis.namespaces.iter().map(|n| n.name.clone()).collect(),
            file_id,
            loaded.diagnostics,
        ))
    }

    /// The `rewrite` steps the `rewrite repeatedly` at byte `at` of `text`
    /// (a file on its own named `name`, loaded into this session, a fresh
    /// one) made, as an edit: the range it replaces and its text
    /// ([`stitchwort_elab::expand_call`]), or why it can't be expanded.
    /// The file is checked; a check cache gives only the library. None if no
    /// checked call is there.
    pub fn expansion_at_text(
        &mut self,
        name: &str,
        text: &str,
        at: usize,
    ) -> Option<Result<(std::ops::Range<usize>, String), String>> {
        self.elab.record_expansions();
        let file = self.sources.next_id();
        let _ = self.load(name, text);
        let found = self.elab.take_expansions();
        stitchwort_elab::expand_call(text, file, &found, at)
    }

    /// [`Session::expansion_at_text`] for a file of a project, read as
    /// [`Session::context_at_project`] reads one: only its own namespace is
    /// checked whatever the check cache holds.
    pub fn expansion_at_project(
        &mut self,
        project: &str,
        files: &dyn Files,
        path: &str,
        cache: Option<&std::path::Path>,
        at: usize,
    ) -> Option<Result<(std::ops::Range<usize>, String), String>> {
        self.elab.record_expansions();
        let loaded = self.probe_project(project, files, path, cache, |e, file, _, _| {
            e.check_afresh(file)
        });
        let found = self.elab.take_expansions();
        let (text, _, file, _) = loaded?;
        stitchwort_elab::expand_call(&text, file, &found, at)
    }
}

impl Session {
    /// The patterns that split the variable `local` of `context` into its
    /// constructors (`MissingCases::fills` form), if its type is a data
    /// type ([`stitchwort_elab::Elaborator::constructor_patterns`], found
    /// from the elaborated type, not its printed name).
    pub fn split_patterns(&self, context: &Context, local: &str) -> Option<Vec<String>> {
        context
            .locals
            .iter()
            .rev()
            .find(|l| l.name == local)?
            .splits
            .clone()
    }

    /// The variables of `context` that can be split, each with the
    /// patterns of its type's constructors ([`Session::split_patterns`]),
    /// in scope order. A name that a later variable shadows is not offered.
    pub fn splittable(&self, context: &Context) -> Vec<(String, Vec<String>)> {
        splittable_locals(&context.locals)
    }
}

/// The theorems of `namespace` that a check of the declaration on line `line`
/// of `file`, whose text is `text`, can do without
/// ([`stitchwort_elab::Options::skip_theorems`]).
fn others_left_out(
    namespace: PlanNamespace,
    file: stitchwort_syntax::FileId,
    text: &str,
    line: u32,
) -> std::collections::BTreeMap<String, std::collections::BTreeSet<String>> {
    let wanted = name_at(&namespace.modules, file, text, line);
    let only = match (wanted, namespace.name) {
        (Some(written), "") => vec![written.to_string()],
        (Some(written), ns) => vec![format!("{ns}.{written}")],
        (None, _) => Vec::new(),
    };
    plan_known_theorems(&[namespace], &only).skip
}

/// The name, as it is written, of the declaration on line `line` of `file`,
/// whose text is `text`.
fn name_at<'m>(
    modules: &[&'m stitchwort_syntax::ast::Module],
    file: stitchwort_syntax::FileId,
    text: &str,
    line: u32,
) -> Option<&'m str> {
    use stitchwort_syntax::ast::Decl;
    let start = offset_at(text, line, 0);
    let end = text[start..].find('\n').map_or(text.len(), |n| start + n);
    let found = (modules.iter()).flat_map(|m| &m.decls).find(|d| {
        let span = d.span();
        span.file == file && (span.start as usize) < end && start < span.end as usize
    })?;
    match found {
        Decl::Signature { name, .. } | Decl::Equation { name, .. } => Some(&name.text),
        _ => None,
    }
}

/// Whether line `line` of `text` is in a theorem. Nothing unfolds a proof
/// (docs/core.md, "Theorems are sealed"), so an edit of one makes no other
/// declaration fail, and [`Session::check_declaration_at_text`] finds every
/// error it can give.
pub fn in_theorem(text: &str, line: u32) -> bool {
    use stitchwort_syntax::ast::Decl;
    let file = SourceMap::new().add("input.sw", text);
    let (module, _) = parse_module_recovering(file, text, DEFAULT_STACK);
    let Some(written) = name_at(&[&module], file, text, line) else {
        return false;
    };
    (module.decls.iter())
        .any(|d| matches!(d, Decl::Signature { name, theorem: true, .. } if name.text == written))
}

/// [`Session::splittable`] from the locals alone: a published goal's
/// context carries each variable's constructor patterns, so the splits at
/// a `?` need no session.
pub fn splittable_locals(locals: &[Local]) -> Vec<(String, Vec<String>)> {
    let mut out = Vec::new();
    for (i, local) in locals.iter().enumerate() {
        let shadowed = locals[i + 1..].iter().any(|l| l.name == local.name);
        if shadowed || !local.name.starts_with(|c: char| c.is_lowercase()) {
            continue;
        }
        if let Some(patterns) = &local.splits {
            out.push((local.name.clone(), patterns.clone()));
        }
    }
    out
}

/// The name completion writes after a `.` so that the text parses while
/// the members are found.
pub use stitchwort_elab::COMPLETION_DUMMY as DUMMY;

/// `text` with the `wanted` bytes after the `.` at byte `dot` replaced by
/// [`DUMMY`].
pub fn with_dummy(text: &str, dot: usize, wanted: usize) -> String {
    let after = (dot + 1 + wanted).min(text.len());
    format!("{}{DUMMY}{}", &text[..dot + 1], &text[after..])
}
