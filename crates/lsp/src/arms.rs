//! Splitting a variable or a hole into the arms of its constructors. (The
//! "add the missing arms" fix is `stitchwort_driver::fixes::add_arms`.)

use lsp_types::{Position, Range, TextEdit};
use stitchwort_driver::fixes::{bind, names_in_declaration};

/// A variable in an arm's patterns that the cursor is on, and where the
/// arm's right-hand side starts (where its type can be asked).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, PartialEq, Eq)]
pub struct Split {
    pub name: String,
    /// The arm's line and the variable's columns in it.
    pub line: u32,
    pub columns: (u32, u32),
    /// The start of the arm's right-hand side.
    pub body: (u32, u32),
    /// Whether the arm names it anywhere else: in its guard or right-hand
    /// side, so splitting it takes [`super::split`]'s care.
    pub used: bool,
}

/// A constructor's pattern with its fields as variables.
#[derive(Clone, Debug)]
pub(crate) struct Bound {
    pub text: String,
    /// For a record or a pair, each field's name and its variable.
    pub parts: Vec<(String, String)>,
}

impl Bound {
    /// The pattern as it is written after `before` in an arm: in brackets
    /// as a constructor's argument.
    pub fn pattern_after(&self, before: &str) -> String {
        let before = before.trim_end();
        let whole = before.ends_with(['|', ',', '[', '('])
            || !self.text.contains(' ')
            || self.text.starts_with(['[', '(']);
        if whole {
            self.text.clone()
        } else {
            format!("({})", self.text)
        }
    }
}

/// `pattern` (of `MissingCases::fills`' form) with its holes made variables,
/// each new to `used`. A record, whose constructor has no name to write
/// (`%mk`), is `{ name, age }`, or `{ name = name1, age }` where `name` is
/// taken.
pub(crate) fn bound(pattern: &str, used: &mut Vec<String>) -> Bound {
    let mut words = pattern.split(' ');
    let record = words.next().is_some_and(|w| w.ends_with("%mk"));
    if !record && pattern != "(_, _)" {
        return Bound {
            text: bind(pattern, used),
            parts: Vec::new(),
        };
    }
    if !record {
        let parts = ["fst", "snd"].map(|label| (label.to_string(), bind("_", used)));
        return Bound {
            text: format!("({}, {})", parts[0].1, parts[1].1),
            parts: parts.to_vec(),
        };
    }
    let parts: Vec<(String, String)> = words
        .map(|hole| {
            let label = hole.trim_matches(['‹', '›']).to_string();
            (label, bind(hole, used))
        })
        .collect();
    let fields: Vec<String> = (parts.iter())
        .map(|(label, variable)| match label == variable {
            true => label.clone(),
            false => format!("{label} = {variable}"),
        })
        .collect();
    Bound {
        text: format!("{{ {} }}", fields.join(", ")),
        parts,
    }
}

/// Adds `piece` to `out`, with `rest` to come after it. The items of a list
/// after a `..` go into the list around it: `[x, ..rest]` with `[y, ..xs]`
/// for `rest` is `[x, y, ..xs]`, and with `[]` it is `[x]`.
pub(crate) fn push_spread(out: &mut String, piece: &str, rest: &str) {
    let items = piece.strip_prefix('[').and_then(|p| p.strip_suffix(']'));
    let (Some(items), Some(before)) = (items, out.strip_suffix("..")) else {
        out.push_str(piece);
        return;
    };
    if !items.is_empty() {
        out.truncate(before.len());
        out.push_str(items);
    } else if let Some(before) = before.trim_end().strip_suffix(',') {
        out.truncate(before.len());
    } else if before.ends_with('[') && rest.starts_with(']') {
        out.truncate(before.len());
    } else {
        out.push_str(piece);
    }
}

pub(crate) fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

/// The index in `line.chars()` of the char at UTF-16 column `character`,
/// clamped to the line's end.
fn char_at(line: &str, character: u32) -> usize {
    let mut units = 0u32;
    for (i, c) in line.chars().enumerate() {
        if units >= character {
            return i;
        }
        units += c.len_utf16() as u32;
    }
    line.chars().count()
}

/// The variable of an arm's patterns at `(line, character)`, if the cursor
/// is on one: a lowercase name between the arm's `|` and its `=>`.
pub fn split_target(text: &str, line: u32, character: u32) -> Option<Split> {
    let lines: Vec<&str> = text.lines().collect();
    let l = *lines.get(line as usize)?;
    let chars: Vec<char> = l.chars().collect();
    let bar = chars.iter().position(|c| !c.is_whitespace())?;
    if chars.get(bar) != Some(&'|') || chars.get(bar + 1) != Some(&' ') {
        return None;
    }
    let arrow_byte = l.find("=>")?;
    let arrow = l[..arrow_byte].chars().count();
    let at = char_at(l, character);
    let mut start = at.min(chars.len());
    while start > 0 && is_word(chars[start - 1]) {
        start -= 1;
    }
    let mut end = at.min(chars.len());
    while end < chars.len() && is_word(chars[end]) {
        end += 1;
    }
    if start <= bar + 1 || end > arrow || start >= end {
        return None;
    }
    let name: String = chars[start..end].iter().collect();
    if !name.starts_with(|c: char| c.is_lowercase()) {
        return None;
    }
    let (arm_end, _) = arm_extent(&lines, line as usize);
    let mut body = (line, column_of(l, arrow_byte + 2)?);
    let rest = &l[arrow_byte + 2..];
    let mut body_text = rest.to_string();
    if rest.trim().is_empty() {
        let next = (line as usize + 1..=arm_end).find(|&i| !lines[i].trim().is_empty())?;
        body = (
            u32::try_from(next).ok()?,
            column_of(
                lines[next],
                lines[next].len() - lines[next].trim_start().len(),
            )?,
        );
    } else {
        let skip = rest.len() - rest.trim_start().len();
        body.1 = column_of(l, arrow_byte + 2 + skip)?;
    }
    for l in &lines[line as usize + 1..=arm_end] {
        body_text.push(' ');
        body_text.push_str(l);
    }
    let head: String = (chars[bar..start].iter())
        .chain([&' '])
        .chain(&chars[end..arrow])
        .collect();
    let names = |code: &str| code.split(|c: char| !is_word(c)).any(|w| w == name);
    let used = names(&head) || names(&body_text);
    Some(Split {
        name,
        line,
        columns: (u32::try_from(start).ok()?, u32::try_from(end).ok()?),
        body,
        used,
    })
}

/// The last line of the arm that starts at line `first`, and the column of
/// its `|`.
pub(crate) fn arm_extent(lines: &[&str], first: usize) -> (usize, usize) {
    let column = lines[first].len() - lines[first].trim_start().len();
    let mut end = first;
    for (i, line) in lines.iter().enumerate().skip(first + 1) {
        let trimmed = line.trim_start();
        let indent = line.len() - trimmed.len();
        if line.trim().is_empty() || trimmed.starts_with("--") {
            continue;
        }
        if indent > column {
            end = i;
        } else {
            break;
        }
    }
    (end, column)
}

/// The edit that replaces the arm of `split` with one arm per entry of
/// `patterns` (`MissingCases::fills` form), each the arm with the variable
/// written as that pattern.
pub fn split_arm(text: &str, split: &Split, patterns: &[String]) -> Option<TextEdit> {
    let lines: Vec<&str> = text.split('\n').collect();
    let first = split.line as usize;
    let (end, _) = arm_extent(&lines, first);
    let head: Vec<char> = lines[first].chars().collect();
    let (from, to) = (split.columns.0 as usize, split.columns.1 as usize);
    let before: String = head[..from].iter().collect();
    let after: String = head[to..].iter().collect();
    let mut used = names_in_declaration(&lines, first);
    used.retain(|u| *u != split.name);
    let mut out = Vec::new();
    for pattern in patterns {
        let mut names = used.clone();
        let bound = bound(pattern, &mut names).pattern_after(&before);
        let mut arm = before.clone();
        push_spread(&mut arm, &bound, &after);
        out.push(arm + &after);
        out.extend(lines[first + 1..=end].iter().map(|l| l.to_string()));
    }
    let start = Position::new(split.line, 0);
    let stop = Position::new(
        u32::try_from(end).ok()?,
        u32::try_from(lines[end].encode_utf16().count()).ok()?,
    );
    Some(TextEdit::new(Range::new(start, stop), out.join("\n")))
}

/// The byte of `line` at UTF-16 column `character`.
fn byte_at(line: &str, character: u32) -> Option<usize> {
    let mut units = 0u32;
    for (i, c) in line.char_indices() {
        if units == character {
            return Some(i);
        }
        units += u32::try_from(c.len_utf16()).ok()?;
    }
    (units == character).then_some(line.len())
}

/// The UTF-16 column of byte `at` of `line`.
fn column_of(line: &str, at: usize) -> Option<u32> {
    u32::try_from(line[..at].encode_utf16().count()).ok()
}

pub(crate) fn indent_of(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// The name that the cursor is on, where it is written as a binder is, before
/// a colon with nothing but names between them.
pub(crate) fn binder_name(text: &str, line: u32, character: u32) -> Option<String> {
    let cursor = text.lines().nth(line as usize)?;
    let at = byte_at(cursor, character)?;
    let is_word_at = |i: usize| cursor[i..].chars().next().is_some_and(is_word);
    let mut start = at;
    while start > 0 && cursor[..start].chars().next_back().is_some_and(is_word) {
        start -= cursor[..start].chars().next_back()?.len_utf8();
    }
    let mut end = at;
    while end < cursor.len() && is_word_at(end) {
        end += cursor[end..].chars().next()?.len_utf8();
    }
    if start == end {
        return None;
    }
    let name = cursor[start..end].to_string();
    // A binder: names, then a colon.
    let after = &cursor[end..];
    let binder = after
        .trim_start_matches(|c: char| is_word(c) || c == ' ')
        .starts_with(':')
        && !after
            .trim_start_matches(|c: char| is_word(c) || c == ' ')
            .starts_with(":=");
    (binder && name.starts_with(|c: char| c.is_lowercase())).then_some(name)
}

/// The `?` that a cursor on a parameter's name in a declaration's header
/// stands for, when the declaration's body is that one `?`, and the name.
pub fn header_hole(text: &str, line: u32, character: u32) -> Option<(Position, String)> {
    let name = binder_name(text, line, character)?;
    let lines: Vec<&str> = text.lines().collect();
    let at = byte_at(lines[line as usize], character)?;
    let first = (0..=line as usize)
        .rev()
        .find(|&i| indent_of(lines[i]) == 0 && !lines[i].trim().is_empty())?;
    let next = (first + 1..lines.len())
        .find(|&i| {
            indent_of(lines[i]) == 0 && !lines[i].trim().is_empty() && !lines[i].starts_with("--")
        })
        .unwrap_or(lines.len());
    // The last line of code of the declaration must end in `:= ?`.
    let last = (first..next).rev().find(|&i| {
        let t = lines[i].trim();
        !t.is_empty() && !t.starts_with("--")
    })?;
    let code = lines[last]
        .split("--")
        .next()
        .unwrap_or(lines[last])
        .trim_end();
    let hole = code.strip_suffix('?')?.trim_end().strip_suffix(":=")?;
    let hole_byte = hole.len() + code[hole.len()..].find('?')?;
    let before_cursor = (line as usize, at) < (last, hole_byte);
    before_cursor.then_some(())?;
    Some((
        Position::new(
            u32::try_from(last).ok()?,
            column_of(lines[last], hole_byte)?,
        ),
        name,
    ))
}

/// The edits that split the variable `name` at the `?` at `hole`, with one
/// case per entry of `patterns` ([`split_arm`]'s form). The `?` must stand
/// for a whole expression: after `:=` or `=>`, or alone on its line, with
/// nothing but a comment after it.
///
/// If the `?` is a whole arm that already has `name` in its patterns (a
/// variable, or the `_` of a column the `match` scrutinises as `name`), the
/// arm is split as [`split_arm`] does, in place. If it is a whole arm of a
/// `match` that doesn't match `name` yet, `name` becomes a new column of that `match`: the arm turns into one arm
/// per case, and the other arms get `_`. Otherwise the `?` is replaced
/// with a `match` of its own, its arms indented under the line.
pub fn split_hole(
    text: &str,
    hole: Position,
    name: &str,
    patterns: &[String],
) -> Option<Vec<TextEdit>> {
    let lines: Vec<&str> = text.lines().collect();
    let hl = hole.line as usize;
    let line = *lines.get(hl)?;
    let at = byte_at(line, hole.character)?;
    let rest = line[at..].strip_prefix('?')?;
    let before = line[..at].trim_end();
    let comment = rest.trim();
    if !(comment.is_empty() || comment.starts_with("--"))
        || !(before.is_empty() || before.ends_with(":=") || before.ends_with("=>"))
    {
        return None;
    }
    // Alone on its line, the `?` is a whole body only if the code before
    // it ends in `:=` or `=>`: otherwise it is an argument or an element
    // continued on the next line (`n +` / `?`). Blank and comment-only
    // lines don't count (`--` is the only comment form).
    if before.is_empty() {
        let previous = lines[..hl].iter().rev().find_map(|l| {
            let code = l.split("--").next().unwrap_or("").trim_end();
            (!code.trim().is_empty()).then_some(code)
        });
        if !previous.is_some_and(|p| p.ends_with(":=") || p.ends_with("=>")) {
            return None;
        }
    }
    let used = names_in_declaration(&lines, hl);
    let arms = |prefix: &str, edits: &mut Vec<String>, indent: usize| {
        for pattern in patterns {
            let mut names = used.clone();
            edits.push(format!(
                "{}| {prefix}{} => ?",
                " ".repeat(indent),
                bound(pattern, &mut names).text
            ));
        }
    };
    if comment.is_empty()
        && let Some(edit) = expand_arm(&lines, hl, name, patterns)
    {
        return Some(vec![edit]);
    }
    if comment.is_empty()
        && let Some(edits) = extend_match(&lines, hl, name, &arms)
    {
        return Some(edits);
    }
    let indent = indent_of(line);
    let mut out = Vec::new();
    arms("", &mut out, indent + 2);
    let mut head = if before.is_empty() {
        " ".repeat(indent)
    } else {
        format!("{before} ")
    };
    head.push_str(&format!("match {name} with"));
    if !comment.is_empty() {
        head.push(' ');
        head.push_str(comment);
    }
    let new_text = std::iter::once(head)
        .chain(out)
        .collect::<Vec<_>>()
        .join("\n");
    let end = column_of(line, line.len())?;
    Some(vec![TextEdit::new(
        Range::new(Position::new(hole.line, 0), Position::new(hole.line, end)),
        new_text,
    )])
}

/// The edit that splits `name` in the arm on line `hl` (`| patterns => ?`)
/// in place, when `name` is a variable of its patterns, or the `_` in the
/// column of a `match` scrutinee `name`.
fn expand_arm(lines: &[&str], hl: usize, name: &str, patterns: &[String]) -> Option<TextEdit> {
    let line = lines[hl];
    let arrow = line.find("=>")?;
    let bar = line.find("| ")?;
    if !line.trim_start().starts_with("| ") || !line[arrow + 2..].trim().eq("?") {
        return None;
    }
    let start = bar + 2;
    let region = &line[start..arrow];
    let bytes = region
        .match_indices(name)
        .map(|(i, _)| i)
        .find(|&i| {
            let before = region[..i].chars().next_back();
            let after = region[i + name.len()..].chars().next();
            !before.is_some_and(is_word) && !after.is_some_and(is_word)
        })
        .map(|i| (start + i, start + i + name.len()))
        .or_else(|| {
            let column = indent_of(line);
            let header = (0..hl).rev().find(|&i| {
                let t = lines[i].trim();
                !t.is_empty() && !t.starts_with("--") && indent_of(lines[i]) < column
            })?;
            let head = lines[header];
            let with = head.trim_end().strip_suffix(" with")?.len();
            let scrutinees = &head[head[..with].rfind("match ")? + "match ".len()..with];
            let index = scrutinees.split(',').position(|s| s.trim() == name)?;
            let (mut depth, mut from) = (0i32, 0);
            let mut pieces = Vec::new();
            for (i, c) in region.char_indices() {
                match c {
                    '(' | '[' => depth += 1,
                    ')' | ']' => depth -= 1,
                    ',' if depth == 0 => {
                        pieces.push((from, i));
                        from = i + 1;
                    }
                    _ => {}
                }
            }
            pieces.push((from, region.len()));
            let (a, b) = *pieces.get(index)?;
            let piece = &region[a..b];
            (piece.trim() == "_").then(|| {
                let lead = piece.len() - piece.trim_start().len();
                (start + a + lead, start + a + lead + 1)
            })
        })?;
    let columns = (
        u32::try_from(line[..bytes.0].chars().count()).ok()?,
        u32::try_from(line[..bytes.1].chars().count()).ok()?,
    );
    let split = Split {
        name: name.to_string(),
        line: u32::try_from(hl).ok()?,
        columns,
        body: (0, 0),
        used: false,
    };
    let text = lines.join("\n");
    split_arm(&text, &split, patterns)
}

/// The edits that add `name` as a column of the `match` whose arm is on
/// line `hl` (`| patterns => ?`), `None` if it isn't a whole arm of a
/// `match ... with` that doesn't have `name` as a scrutinee already, or
/// some arm's patterns aren't all on its first line. `arms` writes the
/// replacement arms given the patterns before the new column and their
/// indent.
fn extend_match(
    lines: &[&str],
    hl: usize,
    name: &str,
    arms: &dyn Fn(&str, &mut Vec<String>, usize),
) -> Option<Vec<TextEdit>> {
    let line = lines[hl];
    let column = indent_of(line);
    let arrow = line.find("=>")?;
    if !line.trim_start().starts_with("| ") || !line[arrow + 2..].trim().eq("?") {
        return None;
    }
    let header = (0..hl).rev().find(|&i| {
        let t = lines[i].trim();
        !t.is_empty() && !t.starts_with("--") && indent_of(lines[i]) < column
    })?;
    let head = lines[header];
    let with = head.trim_end().strip_suffix(" with")?.len();
    let scrutinees = &head[head[..with].rfind("match ")? + "match ".len()..with];
    // A variable the arm binds isn't in scope for the scrutinee.
    let bound = &line[..arrow];
    if scrutinees.split(',').any(|s| s.trim() == name)
        || bound.split(|c: char| !is_word(c)).any(|w| w == name)
    {
        return None;
    }
    let mut edits = Vec::new();
    let mut i = header + 1;
    while i < lines.len() {
        let l = lines[i];
        let t = l.trim();
        if t.is_empty() || t.starts_with("--") {
            i += 1;
            continue;
        }
        let indent = indent_of(l);
        if indent < column || (indent == column && !t.starts_with("| ")) {
            break;
        }
        if indent == column {
            let arrow = l.find("=>")?;
            let patterns = l[..arrow].trim_end();
            let here = u32::try_from(i).ok()?;
            if i == hl {
                let mut out = Vec::new();
                arms(
                    &format!("{}, ", patterns.trim_start().strip_prefix("| ")?),
                    &mut out,
                    column,
                );
                let end = column_of(l, l.len())?;
                edits.push(TextEdit::new(
                    Range::new(Position::new(here, 0), Position::new(here, end)),
                    out.join("\n"),
                ));
            } else {
                let at = Position::new(here, column_of(l, patterns.len())?);
                edits.push(TextEdit::new(Range::new(at, at), ", _".to_string()));
            }
        }
        i += 1;
    }
    let at = Position::new(u32::try_from(header).ok()?, column_of(head, with)?);
    edits.push(TextEdit::new(Range::new(at, at), format!(", {name}")));
    Some(edits)
}

/// `text` with `edits`, which don't overlap, applied.
pub(crate) fn applied(text: &str, edits: &[TextEdit]) -> String {
    let mut edits: Vec<&TextEdit> = edits.iter().collect();
    edits.sort_by_key(|e| std::cmp::Reverse((e.range.start.line, e.range.start.character)));
    let mut out = text.to_string();
    for edit in edits {
        let at = |p| super::offset_at(text, p);
        out.replace_range(at(edit.range.start)..at(edit.range.end), &edit.new_text);
    }
    out
}

/// The edit that makes `text` into `edited`, which differs from it in the
/// declaration that has line `line` only, with that declaration as the
/// formatter prints it. It replaces only the lines that differ.
pub(crate) fn edits_between(text: &str, edited: &str, line: usize) -> Option<Vec<TextEdit>> {
    let formatted = stitchwort_fmt::format(edited).ok();
    let starts = stitchwort_driver::fixes::line_starts(text);
    let start = *starts.get(line)?;
    let declaration = || {
        let formatted = formatted.as_deref()?;
        let (old, new) = (super::decl_regions(text)?, super::decl_regions(formatted)?);
        let i = old
            .iter()
            .position(|d| d.start <= start && start <= d.end)?;
        (old.len() == new.len()).then(|| (old[i].clone(), &formatted[new[i].clone()]))
    };
    // A file with a syntax error elsewhere isn't formatted.
    let (old, new) = match declaration() {
        Some(found) => found,
        None => (0..text.len(), edited),
    };
    let was: Vec<&str> = text[old.clone()].split('\n').collect();
    let now: Vec<&str> = new.split('\n').collect();
    let most = was.len().min(now.len()) - 1;
    let same =
        |pairs: &mut dyn Iterator<Item = (&&str, &&str)>| pairs.take_while(|(a, b)| a == b).count();
    let before = same(&mut was.iter().zip(&now)).min(most);
    let after = same(&mut was.iter().rev().zip(now.iter().rev())).min(most - before);
    let from = old.start + was[..before].iter().map(|l| l.len() + 1).sum::<usize>();
    let to = old.end
        - was[was.len() - after..]
            .iter()
            .map(|l| l.len() + 1)
            .sum::<usize>();
    Some(vec![TextEdit::new(
        Range::new(super::position_at(text, from), super::position_at(text, to)),
        now[before..now.len() - after].join("\n"),
    )])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_the_variable_under_the_cursor() {
        let text = "def f: Option (Option Nat) -> Nat\n  | Some o => ?\n  | None => 0\n";
        let split = split_target(text, 1, 9).unwrap();
        assert_eq!(split.name, "o");
        assert_eq!(split.body, (1, 14));
        let cases = ["None".to_string(), "Some ‹value›".to_string()];
        let edit = split_arm(text, &split, &cases).unwrap();
        assert_eq!(edit.range.start, Position::new(1, 0));
        assert_eq!(
            edit.new_text,
            "  | Some None => ?\n  | Some (Some value) => ?"
        );
    }

    #[test]
    fn a_variable_the_arm_names_again_is_marked_as_used() {
        let used = |text| split_target(text, 1, 4).unwrap().used;
        assert!(used("def f: Nat -> Nat\n  | n => n\n"));
        assert!(used("def f: Nat -> Nat\n  | n if n > 2 => 0\n"));
        assert!(!used("def f: Nat -> Nat\n  | n => 0\n"));
        assert!(split_target("def f: Nat -> Nat\n  | Succ n => 0\n", 1, 2).is_none());
    }

    #[test]
    fn a_split_rest_of_a_list_joins_the_list() {
        let joined = |before: &str, piece: &str, rest: &str| {
            let mut out = before.to_string();
            push_spread(&mut out, piece, rest);
            out + rest
        };
        assert_eq!(joined("[x, ..", "[]", "]"), "[x]");
        assert_eq!(joined("[x, ..", "[y, ..xs]", "]"), "[x, y, ..xs]");
        assert_eq!(joined("[..", "[]", "]"), "[]");
        assert_eq!(joined("[..", "[]", ", 1]"), "[..[], 1]");
        assert_eq!(joined("f ", "[]", ""), "f []");
    }

    #[test]
    fn split_target_converts_lsp_utf16_columns_at_the_boundary() {
        let text = "def f: Nat -> Nat\n  | 😀 o => 0\n";
        let split = split_target(text, 1, 8).unwrap();
        assert_eq!(split.name, "o");
        assert_eq!(split.body, (1, 12));
    }

    #[test]
    fn split_arm_keeps_crlf_line_endings() {
        let text = "def f: Option Nat -> Nat\r\n  | Some o => 0\r\n  | None => 0\r\n";
        let split = split_target(text, 1, 10).unwrap();
        let edit = split_arm(text, &split, &["a".to_string(), "b".to_string()]).unwrap();
        assert_eq!(edit.range.end, Position::new(1, 16));
        assert_eq!(edit.new_text, "  | Some a => 0\r\n  | Some b => 0\r");
    }
}
