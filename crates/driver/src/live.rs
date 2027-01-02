//! A project, or a file on its own, kept checked in memory while its text
//! changes: the language server's engine (docs/proposals/language-server.md
//! §4.1, level 1).
//!
//! A [`LiveProject`] checks the project's namespaces one at a time
//! ([`LiveProject::step`]), marking the session before each. When a file's
//! text changes, it rewinds to the mark before the first namespace whose
//! files changed. The session's rewind is a stack, so every namespace
//! checked after that mark goes with it. The edited namespaces are checked
//! again first, with what they use, so that their diagnostics come at once;
//! then what uses them, and last those that neither changed nor use what
//! did (replayed from the check cache, when the session has one).
//!
//! With a focus (the file being edited, [`LiveProject::set_focus`], and the
//! `also` files), the steps are kept in the order `[rest] [cone]`: the
//! *cone* is the focus's namespaces and every namespace that uses one of
//! them, and nothing in the rest uses the cone. An edit in the cone then
//! rewinds into the cone only, and re-checks the cone alone. The rest of
//! the project (the sweep) goes under the cone: before a step of it, the
//! cone's steps are taken off the stack, and once the sweep is done they
//! are checked again on top (docs/proposals/incremental-recheck.md §3.1).
//! The caller decides when to stop between steps, and takes what to show
//! ([`LiveProject::answers`]) whenever it likes: diagnostics and navigation,
//! as plain data with LSP positions.
//!
//! Nothing here reads files or starts threads (D498): texts come in, and
//! answers go out.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;
use stitchwort_core::budget::Instant;

use stitchwort_core::collections::HashMap;
pub use stitchwort_elab::ScopeName;
use stitchwort_elab::project::{FileSketch, IncludeFiles, NamespaceSyntax, SourceUnit};
use stitchwort_syntax::{
    Diagnostic, FileId, GoalData, Limit, MissingCases, Severity, SourceMap, Span, SuggestedImport,
    parse_module_recovering, parse_namespace_line,
};

use crate::driver::Session;
use crate::marks::Lines;
use crate::nav::{Index, Range, RefTarget, index_data, index_data_within};
use crate::project::{
    Analysis, Namespace, NamespaceOutcome, NamespaceSources, ParsedFile, analyse, analyse_kept,
    canonical_order, closure, cycle_diagnostic, dependents, namespace_keys, sketch_of,
};
use crate::reliance::as_path;
use crate::rewind::{Cancelled, Mark};

pub(crate) mod term_diff;
pub(crate) mod trial;
pub use term_diff::Difference;
pub use trial::{
    AddedLoads, ChangedMeaning, Edit, ErrorFound, LintFinding, MemberRename, NameMap,
    NewDiagnostic, Problems, Promise, Refusal, ToldChange, Trial, TrialOutcome, apply_edits,
    equation_segment_renamed,
};

/// A file an answer is about.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Place {
    /// A file of the program: its path within the project, or for a file on
    /// its own, its name.
    Program(String),
    /// An embedded library file, by its path under `std/` (`List/Toolkit.sw`;
    /// `core/Data.sw` is a file of the core).
    Library(String),
}

/// A range in a file.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Loc {
    pub place: Place,
    pub range: Range,
}

/// A name written in a file, and what it refers to.
#[derive(Clone, Debug)]
pub struct LiveRef {
    /// The declaration's name as the file writes it, for hover.
    pub written: Option<String>,
    pub range: Range,
    /// The declaration's name, or the local variable's binder.
    pub target: Loc,
    /// The declaration's full name, or the local's.
    pub name: String,
    /// The declaration's kind (`def`, `ctor`, ...), or `local`.
    pub kind: &'static str,
    pub ty: Option<String>,
    /// Of a local variable: how many cases a split of it has, 0 where a
    /// split has no use; `None` if that isn't known.
    pub cases: Option<u32>,
    /// The type with an outermost `Not`, if it has one, written as
    /// `p → Void` (`NavRef::unfolded`), for hover.
    pub unfolded: Option<String>,
    /// For a function, its parameters with their names
    /// (`(low: Nat) -> [n: Nat] -> Nat`).
    pub signature: Option<String>,
    /// For a function: its name as the file writes it, then its header, as its declaration
    /// writes it (`(what: Text): {Parse t} t`), for hover.
    pub header: Option<String>,
    /// The declaration's doc (docs/proposals/documentation.md §4), for hover.
    pub doc: Option<String>,
    /// For a definition: its generated equations, for hover.
    pub equations: Option<String>,
    /// For the head of a call that left defaulted parameters out: the
    /// defaults it used, "`step` left out: its default `1`".
    pub defaults: Option<String>,
    /// What a rename of the target edits: the last component of the written
    /// name (`map` in `List.map`; `range` covers the whole name).
    pub name_range: Range,
    /// The text written here is not the target's name (a use of an import's
    /// alias, or an operator's symbol): a rename of the target leaves it.
    pub alias: bool,
    /// A punned record field `{ name }`: this and another reference (the
    /// field, the variable) have one range. A rename edits it to
    /// `{ label = name }` (the field) or `{ name = who }` (the variable).
    pub pun: bool,
    /// A local variable's binding, not a use of it.
    pub binding: bool,
}

/// A declaration of a file, for its outline.
#[derive(Clone, Debug)]
pub struct OutlineItem {
    /// Its full name.
    pub name: String,
    pub kind: &'static str,
    pub ty: Option<String>,
    /// Whether its type is a function type (a Pi), so the editor colours the
    /// declaration as a function. Not read from the printed `ty`, whose arrow
    /// is whatever the printer writes.
    pub function: bool,
    /// Its name.
    pub range: Range,
    /// The whole declaration.
    pub full_range: Range,
    /// Whether its body didn't parse, so `full_range` stops at its header
    /// (SW-3199). The editor extends it to the declaration's column-0 end.
    pub body_error: bool,
    /// The item it's declared in (a constructor's type), by index.
    pub parent: Option<usize>,
}

/// A top-level declaration of a namespace, as `LiveProject::declared` has it.
struct Declared {
    namespace: String,
    kind: &'static str,
    ty: Option<String>,
}

#[derive(Clone, Debug)]
pub struct LiveDiagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub range: Range,
    /// Every label, the first (where the diagnostic is) included.
    pub labels: Vec<(Loc, String)>,
    pub notes: Vec<String>,
    /// For a goal: its hypotheses and target, each printed alone.
    pub goal: Option<GoalData>,
    /// For an unknown name an import brings in: the import to add.
    pub import: Option<SuggestedImport>,
    /// The name probably meant, for the span of the diagnostic.
    pub replacement: Option<String>,
    /// For a non-exhaustive `match`: the arms it lacks.
    pub missing: Option<MissingCases>,
}

/// What is said of a declaration that relies on another's open goal or error,
/// or can't be checked until one is filled or fixed
/// ([`crate::reliance::GoalMark`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveGoalMark {
    /// The declaration's full name.
    pub name: String,
    /// Where its name is written (of a test, `test "…"`).
    pub range: Range,
    /// The whole declaration.
    pub full_range: Range,
    /// Of open goals: "relies on an open goal: `addComm`'s (src/a.sw:3:46)".
    /// It is also a diagnostic on the name.
    pub line: Option<String>,
    /// Of errors, for a hover and the Goals panel only: "relies on `beats`,
    /// which has an error (src/a.sw:9:1)".
    pub error: Option<String>,
    /// For one that waits: "needs `half`'s goal (src/a.sw:5:27)".
    pub waits: Option<String>,
    /// The places `line` and `error` give, as they write them, and where
    /// each is.
    pub places: Vec<(String, Loc)>,
}

impl LiveGoalMark {
    /// All there is to say of it, in one line: of errors, then of open goals,
    /// as `audit` does.
    pub fn whole(&self) -> String {
        let both: Vec<&str> = (self.error.iter().chain(&self.line))
            .map(String::as_str)
            .collect();
        both.join("; ")
    }
}

/// Everything known about one file.
#[derive(Clone, Debug, Default)]
pub struct FileAnswers {
    /// Sorted by position.
    pub refs: Vec<LiveRef>,
    /// The function each operation (`a % b`) calls, each with the range of
    /// the whole operation. Apart from `refs`: it is not written at that
    /// range, so a search for uses or a rename must not see it.
    pub operators: Vec<LiveRef>,
    /// The type of each expression, sorted by start, then longest first
    /// (empty unless the session records them), and that type with an
    /// outermost `Not` written as `p → Void`, when it has one.
    pub exprs: Vec<(Range, String, Option<String>)>,
    /// The comprehension sources that aren't lists and were read through
    /// their type's `ToList` instance.
    pub read_as_lists: Vec<Range>,
    pub outline: Vec<OutlineItem>,
    pub diagnostics: Vec<LiveDiagnostic>,
    /// Its declarations that rely on or wait for open goals or errors. Not among
    /// `diagnostics`, whose other readers (a rename, a fix tried) look there
    /// for problems.
    pub goal_marks: Vec<LiveGoalMark>,
    /// The names the file can write unqualified, its own first (empty
    /// for a file whose namespace was last checked as a dependency, not
    /// as the file being edited).
    pub names: Vec<ScopeName>,
}

/// Whether range `outer` contains range `inner`.
fn contains(outer: Range, inner: Range) -> bool {
    (outer[0], outer[1]) <= (inner[0], inner[1]) && (inner[2], inner[3]) <= (outer[2], outer[3])
}

/// A sort key putting the inner of two nested ranges first.
fn innermost_first(r: Range) -> (std::cmp::Reverse<(u32, u32)>, (u32, u32)) {
    (std::cmp::Reverse((r[0], r[1])), (r[2], r[3]))
}

impl FileAnswers {
    /// The smallest expression whose range contains `range`, with its
    /// type. Of two expressions with the same range (an application and
    /// its last step) the outer one is found first and the type is the
    /// same anyway.
    pub fn expr_covering(&self, range: Range) -> Option<(Range, &str, Option<&str>)> {
        self.exprs
            .iter()
            .filter(|(r, _, _)| contains(*r, range))
            .min_by_key(|(r, _, _)| innermost_first(*r))
            .map(|(r, ty, unfolded)| (*r, ty.as_str(), unfolded.as_deref()))
    }

    /// The ranges of the expressions containing `range`, smallest first,
    /// each once: what Expand Selection steps through.
    pub fn expr_chain(&self, range: Range) -> Vec<Range> {
        let mut chain: Vec<Range> = self
            .exprs
            .iter()
            .map(|(r, _, _)| *r)
            .filter(|r| contains(*r, range))
            .collect();
        // Nested ranges: the later the start, then the earlier the end,
        // the smaller.
        chain.sort_by_key(|r| innermost_first(*r));
        chain.dedup();
        chain
    }

    /// A local variable's name and type, as a reference at its binder in the
    /// file `place`, for a hover there (a binder is only a reference in the
    /// index when something uses it). The binder is the one whose range
    /// satisfies `at`.
    fn binder_where(&self, place: &Place, at: impl Fn(Range) -> bool) -> Option<LiveRef> {
        let matching: Vec<&LiveRef> = self
            .refs
            .iter()
            .filter(|r| r.kind == "local" && r.target.place == *place && at(r.target.range))
            .collect();
        // The binder's own reference, where it has a type, is what was
        // recorded for the binder itself. The uses know the type too, and
        // the binder's may not: then the last typed use. They should
        // agree; if one disagrees (a type noted at the wrong span), the
        // binder's own wins rather than whichever use came last.
        let typed = |r: &&&LiveRef| r.ty.is_some();
        let own = matching
            .iter()
            .filter(typed)
            .find(|r| r.range == r.target.range);
        debug_assert!(
            matching
                .iter()
                .filter(typed)
                .all(|r| r.ty == matching.iter().find(typed).and_then(|f| f.ty.clone())),
            "the uses of one local variable disagree on its type: {:?}",
            matching
                .iter()
                .map(|r| (&r.name, &r.ty))
                .collect::<Vec<_>>()
        );
        own.copied()
            .or_else(|| matching.iter().rev().find(typed).copied())
            .or_else(|| matching.last().copied())
            .map(|r| LiveRef {
                range: r.target.range,
                ..r.clone()
            })
    }

    /// The local variable whose binder, in the file `place`, contains the
    /// position.
    pub fn binder_at(&self, place: &Place, line: u32, character: u32) -> Option<LiveRef> {
        self.binder_where(place, |r| {
            (r[0], r[1]) <= (line, character) && (line, character) < (r[2], r[3])
        })
    }

    /// The local variable whose binder, in the file `place`, is exactly
    /// `range`.
    pub fn binder_exactly(&self, place: &Place, range: Range) -> Option<LiveRef> {
        self.binder_where(place, |r| r == range)
    }

    /// The reference whose range contains the position: the innermost, if
    /// ranges nest. (The VS Code extension's `refAt` searched by binary
    /// search, which assumes they don't.)
    pub fn ref_at(&self, line: u32, character: u32) -> Option<&LiveRef> {
        let at = (line, character);
        // A file has thousands of references at most: a scan takes
        // microseconds.
        self.refs
            .iter()
            .filter(|r| (r.range[0], r.range[1]) <= at && at < (r.range[2], r.range[3]))
            .min_by_key(|r| {
                (
                    (r.range[2], r.range[3]),
                    std::cmp::Reverse((r.range[0], r.range[1])),
                    // Of two references to the same name, the local one: a punned
                    // field `{ x }` is a field and a use of the local `x`.
                    r.kind != "local",
                )
            })
    }
}

/// What one step of checking did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Progress {
    /// Everything is checked.
    Done,
    /// A namespace (or the file) was checked. `focus`: it's the namespace of
    /// the file last edited; `done`: nothing is left to check.
    Checked { focus: bool, done: bool },
    /// The next namespace would have to be elaborated, or needs a library
    /// file that isn't loaded, while the project has only part of the
    /// library ([`LiveProject::new_partial`]): nothing more is checked
    /// until [`LiveProject::complete_library`].
    Waiting,
}

/// The answers of a check: for each file, what to show now, replacing
/// whatever was shown for it before. Files not listed keep theirs.
pub type Answers = BTreeMap<Place, FileAnswers>;

/// Answers from `index`, for the program's files `wanted` (each listed,
/// empty if the index has nothing) and every library file the index has
/// references in. A diagnostic with no place goes on `unplaced`, at its
/// start.
pub fn answers_from(index: &Index, wanted: &BTreeSet<String>, unplaced: &str) -> Answers {
    answers_from_with(index, wanted, unplaced, |_| None)
}

/// [`answers_from`], with the text of each program file (by its path) for
/// the outlines of declarations whose bodies didn't parse: those cover the
/// whole declaration, not only its header (SW-3199).
fn answers_from_with<'t>(
    index: &Index,
    wanted: &BTreeSet<String>,
    unplaced: &str,
    text_of: impl Fn(&str) -> Option<&'t str>,
) -> Answers {
    let place = |f: usize| match &index.files[f].std {
        Some(std) => Place::Library(std.clone()),
        None => Place::Program(index.files[f].path.clone()),
    };
    let keep = |p: &Place| match p {
        Place::Library(_) => true,
        Place::Program(path) => wanted.contains(path) || path == unplaced,
    };
    let mut out: Answers = wanted
        .iter()
        .chain(std::iter::once(&unplaced.to_string()))
        .map(|p| (Place::Program(p.clone()), FileAnswers::default()))
        .collect();
    for (file, range, ty, unfolded) in &index.exprs {
        let at = place(*file);
        if keep(&at) {
            out.entry(at)
                .or_default()
                .exprs
                .push((*range, ty.clone(), unfolded.clone()));
        }
    }
    for (file, range) in &index.read_as_lists {
        let at = place(*file);
        if keep(&at) {
            out.entry(at).or_default().read_as_lists.push(*range);
        }
    }
    for (r, operation) in
        (index.refs.iter().map(|r| (r, false))).chain(index.operators.iter().map(|r| (r, true)))
    {
        let at = place(r.file);
        if !keep(&at) {
            continue;
        }
        let mut signature = None;
        let mut header = None;
        let mut written = None;
        let mut doc = None;
        let mut equations = None;
        let (target, name, kind, ty, unfolded) = match &r.target {
            RefTarget::Symbol(s) => {
                let s = &index.symbols[*s];
                signature = s.signature.clone();
                header = s.header.clone();
                written = s.written.clone();
                equations = s.equations.clone();
                doc = s.doc.as_ref().map(|d| d.text.clone());
                let target = Loc {
                    place: place(s.file),
                    range: s.range,
                };
                (
                    target,
                    s.name.clone(),
                    s.kind,
                    r.ty.clone().or(s.ty.clone()),
                    r.unfolded.clone().or(s.unfolded.clone()),
                )
            }
            RefTarget::Binder { name, file, range } => {
                let target = Loc {
                    place: place(*file),
                    range: *range,
                };
                (
                    target,
                    name.clone(),
                    "local",
                    r.ty.clone(),
                    r.unfolded.clone(),
                )
            }
        };
        let answers = out.entry(at).or_default();
        let found = LiveRef {
            written,
            range: r.range,
            target,
            name,
            kind,
            ty,
            cases: r.cases,
            unfolded,
            signature,
            header,
            doc,
            equations,
            defaults: r.defaults.clone(),
            name_range: r.name_range,
            alias: r.alias,
            pun: r.pun,
            binding: r.binding,
        };
        if operation {
            answers.operators.push(found);
        } else {
            answers.refs.push(found);
        }
    }
    // The outline: the program's declarations, by file.
    let mut local: BTreeMap<usize, usize> = BTreeMap::new();
    for (i, s) in index.symbols.iter().enumerate() {
        let at = place(s.file);
        let (Some(full_range), Place::Program(_)) = (s.full_range, &at) else {
            continue;
        };
        if !keep(&at) {
            continue;
        }
        let items = &mut out.entry(at).or_default().outline;
        local.insert(i, items.len());
        items.push(OutlineItem {
            name: s.name.clone(),
            kind: s.kind,
            ty: s.ty.clone(),
            function: s.signature.is_some(),
            range: s.range,
            full_range,
            body_error: s.body_error,
            parent: s.container,
        });
    }
    for answers in out.values_mut() {
        for item in &mut answers.outline {
            item.parent = item.parent.and_then(|c| local.get(&c).copied());
        }
    }
    for d in &index.diagnostics {
        let (at, range) = match d.at {
            Some((file, range)) => (place(file), range),
            None => (Place::Program(unplaced.to_string()), [0; 4]),
        };
        if matches!(at, Place::Library(_)) || !keep(&at) {
            continue;
        }
        let labels = d
            .labels
            .iter()
            .map(|(file, range, message)| {
                let loc = Loc {
                    place: place(*file),
                    range: *range,
                };
                (loc, message.clone())
            })
            .collect();
        out.entry(at).or_default().diagnostics.push(LiveDiagnostic {
            severity: d.severity,
            code: d.code,
            message: d.message.clone(),
            range,
            labels,
            notes: d.notes.clone(),
            goal: d.goal.clone(),
            import: d.import.clone(),
            replacement: d.replacement.clone().or_else(|| {
                let messages = d.labels.iter().map(|(_, _, m)| m.as_str());
                stitchwort_elab::lint::fix_data_of(d.code, messages)
            }),
            missing: d.missing.clone(),
        });
    }
    // A declaration whose body didn't parse keeps only its signature's
    // range; its outline item covers the whole declaration.
    for (place, file) in &mut out {
        if !file.outline.iter().any(|item| item.body_error) {
            continue;
        }
        let Place::Program(path) = place else {
            continue;
        };
        let Some(text) = text_of(path) else {
            continue;
        };
        let starts = declaration_starts(text);
        for item in &mut file.outline {
            if item.body_error {
                extend_failed_outline(text, &starts, item);
            }
        }
    }
    out
}

/// Where the name of the test written at `start` of `text` ends, after its
/// closing quote.
fn test_name_end(text: &str, start: usize) -> Option<usize> {
    let open = start + text.get(start..)?.find('"')? + 1;
    let mut escaped = false;
    for (at, c) in text[open..].char_indices() {
        match c {
            '"' if !escaped => return Some(open + at + 1),
            _ => escaped = c == '\\' && !escaped,
        }
    }
    None
}

/// Adds to the program files of `answers` (their names in the session start
/// with `root`) what relies on or waits for open goals and errors in each.
/// `shown` is what to call a file.
fn mark_goals(
    session: &Session,
    root: &str,
    answers: &mut Answers,
    shown: impl Fn(&str) -> String,
) {
    let path_of = |file: FileId| session.sources.get(file).name.strip_prefix(root);
    let answered: BTreeSet<&str> = (answers.keys())
        .filter_map(|place| match place {
            Place::Program(path) => Some(path.as_str()),
            Place::Library(_) => None,
        })
        .collect();
    let marks = session.goal_marks(
        |file| path_of(file).is_some_and(|path| answered.contains(path)),
        shown,
    );
    if marks.is_empty() {
        return;
    }
    // Many may rely on the same one, and its place is counted out of its
    // file's text.
    let mut found: HashMap<Span, Option<Loc>> = HashMap::default();
    let mut live =
        |mark: &crate::reliance::GoalMark, range: Range, full_range: Range| LiveGoalMark {
            name: mark.name.clone(),
            range,
            full_range,
            line: mark.line.clone(),
            error: mark.error.clone(),
            waits: mark.waits.clone(),
            places: (mark.gaps.iter())
                .filter_map(|(gap, span)| {
                    let loc = found.entry(*span).or_insert_with(|| {
                        let text = &session.sources.get(span.file).text;
                        Some(Loc {
                            place: Place::Program(path_of(span.file)?.to_string()),
                            range: lsp_range(text, span.start as usize, span.end as usize),
                        })
                    });
                    Some((gap.place(), loc.clone()?))
                })
                .collect(),
        };
    let mut marks: BTreeMap<&str, &crate::reliance::GoalMark> =
        marks.iter().map(|m| (m.name.as_str(), m)).collect();
    for (place, file) in answers.iter_mut() {
        if !matches!(place, Place::Program(_)) {
            continue;
        }
        for item in &file.outline {
            let Some(mark) = marks.remove(item.name.as_str()) else {
                continue;
            };
            file.goal_marks
                .push(live(mark, item.range, item.full_range));
        }
    }
    // The outline leaves tests out.
    if !marks.keys().any(|name| name.contains("test \"")) {
        return;
    }
    let ev = session.elab.ev();
    let checked = (ev.env.defs().iter())
        .filter(|def| def.path().contains("test \""))
        .map(|def| (def.path().to_string(), def.span()));
    // One that uses what has an error has no definition.
    let broken = (session.elab.broken_tests().iter())
        .map(|test| (as_path(&test.namespace, test.full_name()), test.span));
    for (name, span) in checked.chain(broken) {
        let Some(mark) = marks.remove(name.as_str()) else {
            continue;
        };
        let place = path_of(span.file).map(|path| Place::Program(path.to_string()));
        let Some(file) = place.and_then(|place| answers.get_mut(&place)) else {
            continue;
        };
        let text = &session.sources.get(span.file).text;
        let (start, end) = (span.start as usize, span.end as usize);
        file.goal_marks.push(live(
            mark,
            lsp_range(text, start, test_name_end(text, start).unwrap_or(end)),
            lsp_range(text, start, end),
        ));
    }
}

/// An error met in the middle of a step, for an editor: the path of its
/// file, that file's text as checked, and the error, without what only a
/// finished check knows (fixes, the goal as data). `prefix` is what the
/// names of a project's files start with ([`LiveProject::name_prefix`]);
/// `None` for a file on its own. `None` if it isn't in one of those files.
pub fn held_diagnostic<'s>(
    sources: &'s stitchwort_syntax::RecordedSources,
    prefix: Option<&str>,
    error: &Diagnostic,
) -> Option<(String, &'s str, LiveDiagnostic)> {
    let place = |span: Span| {
        let file = sources.file(span.file)?;
        let path = match prefix {
            Some(prefix) => file.name.strip_prefix(prefix)?,
            None => &file.name,
        };
        let range = lsp_range(&file.text, span.start as usize, span.end as usize);
        Some((path.to_string(), file.text.as_str(), range))
    };
    let (path, text, range) = place(error.labels.first()?.span)?;
    let labels = (error.labels.iter())
        .filter_map(|label| {
            let (path, _, range) = place(label.span)?;
            let place = Place::Program(path);
            Some((Loc { place, range }, label.message.clone()))
        })
        .collect();
    let live = LiveDiagnostic {
        severity: error.severity,
        code: error.code,
        message: error.message.clone(),
        range,
        labels,
        notes: error.notes.clone(),
        goal: None,
        import: None,
        replacement: None,
        missing: None,
    };
    Some((path, text, live))
}

/// The start of each top-level declaration in `text`, from its lossless
/// tree (a declaration that failed to parse is an `Error` root): the
/// declaration's first token's byte.
fn declaration_starts(text: &str) -> Vec<usize> {
    let mut sources = SourceMap::new();
    let id = sources.add(String::new(), text.to_string());
    let tree = stitchwort_syntax::parse_tree(id, text, stitchwort_syntax::DEFAULT_STACK);
    (tree.decls())
        .filter_map(|root| {
            // A declaration that didn't lex holds no tokens, only raw bytes.
            if let Some(raw) = root.raw_text_range() {
                return Some(raw.start);
            }
            let range = root.token_range();
            tree.tokens()
                .get(range.start)
                .map(|t| t.span.start as usize)
        })
        .collect()
}

/// The end of a declaration whose body didn't parse: `end`, the start of
/// the next declaration's line (or the end of the file), without its
/// trailing blank lines.
fn declaration_end(text: &str, end: usize) -> u32 {
    let mut end = end.min(text.len());
    while end > 0 {
        let line_start = text[..end].rfind('\n').map_or(0, |n| n + 1);
        let line = &text[line_start..end];
        if line.trim().is_empty() {
            if line_start == 0 {
                return 0;
            }
            end = line_start - 1;
        } else {
            return (line_start + line.trim_end().len()) as u32;
        }
    }
    0
}

/// Extends `item` (whose body didn't parse) to the end of its declaration:
/// the start of the next declaration's line in `starts`, or the end of the
/// file, without trailing blank lines (SW-3199).
fn extend_failed_outline(text: &str, starts: &[usize], item: &mut OutlineItem) {
    let line = item.full_range[0] as usize;
    let start = if line == 0 {
        0
    } else {
        text.match_indices('\n')
            .nth(line - 1)
            .map_or(text.len(), |(at, _)| at + 1)
    };
    let Some(at) = starts.iter().position(|&start_at| start_at == start) else {
        return;
    };
    let next = starts.get(at + 1).copied().unwrap_or(text.len());
    let [l1, c1, l2, c2] = lsp_range(text, start, declaration_end(text, next) as usize);
    if (l2, c2) > (item.full_range[2], item.full_range[3]) {
        item.full_range = [l1, c1, l2, c2];
    }
}

// ---- projects -----------------------------------------------------------

/// A namespace checked, and the mark before it.
struct Step {
    name: String,
    mark: Mark,
    /// Its files as checked: (path, text), by path.
    files: Vec<(String, String)>,
    outcome: NamespaceOutcome,
    /// It was left unchecked for want of resources ([`Exhausted`]), or
    /// because a namespace it imports was: those that import it are left
    /// unchecked too, each with one diagnostic on the import.
    unchecked: bool,
    diagnostics: Vec<Diagnostic>,
    /// The data types and definitions it added to the kernel's environment,
    /// by index, in the order they were added.
    datas: std::ops::Range<usize>,
    defs: std::ops::Range<usize>,
}

/// What each definition mentions, by full name.
pub type DeclarationUses = BTreeMap<String, Vec<String>>;

/// A project kept checked in memory.
pub struct LiveProject {
    pub session: Session,
    /// Its name, for display (`aoc`).
    project: String,
    /// The text of `stitchwort.yaml`.
    config: Option<String>,
    /// Every source file's text now, by path within the project.
    texts: BTreeMap<String, String>,
    /// The file last edited.
    focus: Option<String>,
    /// Files the editor wants checked and published next to the focus's
    /// ([`LiveProject::set_also`]).
    also: Vec<String>,
    /// The session before anything of the project: always there but while
    /// [`LiveProject::rebase`] moves it.
    base: Option<Mark>,
    /// The library files left to load on demand ([`LiveProject::new_except`]).
    skip: BTreeSet<String>,
    /// Only part of the library is loaded, and the session only replays
    /// ([`LiveProject::new_partial`]).
    partial: bool,
    /// The library files still to load into the base, in order
    /// ([`LiveProject::new_growing`], [`LiveProject::grow_library`]).
    /// Meanwhile a namespace loads those it needs itself.
    left: VecDeque<usize>,
    /// A step was held while `partial`: nothing is checked until the
    /// texts change or the rest of the library arrives.
    waiting: bool,
    /// The rest of the library was loaded on top of this many steps
    /// ([`LiveProject::complete_library`]): rewinding below them would
    /// unload it, so such a rewind goes back to the base and loads it
    /// there instead.
    rest_above: Option<usize>,
    /// The namespaces checked, in the order they were.
    steps: Vec<Step>,
    /// The namespaces to check next, in order.
    plan: VecDeque<String>,
    /// Whether the texts changed since the plan was made.
    dirty: bool,
    /// What the project's files declare and use, read from their texts
    /// (with spans in `scratch`, so only the names are used).
    analysis: Option<Analysis>,
    /// Every namespace in canonical order.
    canonical: Vec<String>,
    /// Each namespace's files, by path: (path, text).
    namespace_files: BTreeMap<String, Vec<(String, String)>>,
    /// Problems that stop the whole project (a file without a namespace
    /// line, a cycle): with them, nothing is checked.
    fatal: Vec<Diagnostic>,
    /// The files as parsed to find the namespaces, kept while their text is
    /// the same; their spans are in `scratch`, not the session.
    scratch: SourceMap,
    /// Whether [`LiveProject::answers`] has given the library files' answers:
    /// they never change (the library is loaded before the first mark), so
    /// later answers leave them out, which halves their cost.
    library_answered: bool,
    parsed: BTreeMap<String, ParsedFile>,
    /// Each file's sketch as a scan through the check cache had it
    /// ([`LiveProject::use_scan`]): by path, the hash of the text it was
    /// made from and the sketch, encoded.
    scanned: BTreeMap<String, ([u8; 32], Vec<u8>)>,
    /// The files of `parsed` read from `scanned` alone: their `module` is
    /// empty and their outline missing until something reads their syntax
    /// ([`LiveProject::parse_sketched`], [`LiveProject::syntax`]). A scan
    /// keeps no sketch of a file with syntax errors, so they have none.
    sketched_only: BTreeSet<String>,
    /// What the project analysis reads of each of `parsed`'s files that has
    /// no syntax errors, made when it was parsed.
    sketches: BTreeMap<String, FileSketch>,
    /// The syntactic outline of each of `parsed`'s files.
    outlines: BTreeMap<String, Vec<OutlineItem>>,
    /// Whether the files were read again since [`LiveProject::take_outlines`].
    outlines_stale: bool,
    /// The top-level declarations of every namespace, by name, each with
    /// its namespace, kind and written signature: what
    /// `importable_from_project` filters for each file. Made from the
    /// syntax on the first answers after the files are read again.
    declared: Option<BTreeMap<String, Vec<Declared>>>,
    /// The digest of the project's namespaces' names when the steps kept
    /// were planned ([`stitchwort_elab::Elaborator::doc_link_names_digest`]).
    doc_names: Option<u64>,
    /// The names in scope in each file of the namespaces checked as the
    /// focus's, by path: what the session knows only while it is still in
    /// that namespace.
    names: BTreeMap<String, Vec<ScopeName>>,
    /// [`LiveProject::next_namespace`] made the plan the next step uses:
    /// that step counts as the one that planned.
    planned_ahead: bool,
    /// How many of the first steps [`LiveProject::fresh_answers`] has
    /// answered since they were checked.
    answered: usize,
    /// The focus's cone ([`LiveProject::cone`]), while the focus and the
    /// analysis it was made from stay the same.
    cone: Option<BTreeSet<String>>,
    /// Namespaces of the cone taken off the stack to sweep under them
    /// ([`LiveProject::lift_cone`]), to be checked again at the end of the
    /// plan. Their answers were given before they were taken off, and the
    /// sweep can't change them, so checking them again doesn't count as
    /// checking the focus: it isn't published on its own.
    lifted: BTreeSet<String>,
    /// Namespaces to leave unchecked: see [`Exhausted`].
    exhausted: std::sync::Arc<Exhausted>,
    /// The part of the project to check, if not all of it
    /// ([`LiveProject::set_scope`]).
    scope: Option<Scope>,
    /// What fills the check cache ahead of the steps
    /// ([`LiveProject::fill_ahead_with`]).
    fill_ahead: Option<FillAhead>,
    /// Whether the plan has been filled ahead already.
    filled_ahead: bool,
    /// What each fill ahead did.
    fills: Vec<crate::parallel::Fill>,
    /// The caller clears the cancellation flag, not each step
    /// ([`LiveProject::caller_clears_cancel`]).
    caller_clears_cancel: bool,
    /// Namespaces a trial's edits are sure to make elaborate again (the
    /// edited ones and what uses them), while it checks them: a fill ahead
    /// counts them, not only the users of the step it follows.
    expect_fresh: BTreeSet<String>,
    /// What each definition mentions, by full name
    /// ([`LiveProject::declaration_uses`]), made when first asked for and
    /// forgotten by the next step.
    uses_cache: std::cell::RefCell<Option<Rc<DeclarationUses>>>,
}

/// Fills the check cache for checking the namespaces named, and what they
/// use, of the project in the files given (its name for display second),
/// as `check --jobs` does before its check ([`crate::parallel::fill`]):
/// what [`LiveProject::fill_ahead_with`] takes. The host makes it
/// ([`crate::parallel::fill_ahead`]), so starting threads is the host's
/// choice, not this module's.
pub type FillAhead = Box<
    dyn FnMut(
        &(dyn crate::project::Files + Sync),
        &str,
        &crate::project::Target,
    ) -> crate::parallel::Fill,
>;

/// How many namespaces left to check must use the one a step has just
/// written for [`LiveProject::fill_ahead_with`] to fill: they are the ones
/// likely to lack an entry. A fill costs about 0.4 s more than its
/// longest namespace (a session per worker, which loads the library files
/// the namespaces use, and the project's analysis), and an AoC namespace
/// takes about 0.2 s to elaborate, so a few are checked faster one at a
/// time. An AoC day has at most four namespaces, so a rename within one
/// day never fills (SW-5302).
const MIN_FILL_AHEAD: usize = 6;

/// A project's files as a [`LiveProject`] has them, for a fill: the texts
/// and the configuration. `include` reads none of them: the sessions the
/// host makes for the fill read its own files.
struct LiveFiles(crate::project::MemoryFiles);

impl crate::project::Files for LiveFiles {
    fn entries(&self, dir: &str) -> std::io::Result<Vec<crate::project::Entry>> {
        crate::project::Files::entries(&self.0, dir)
    }

    fn read(&self, path: &str) -> std::io::Result<String> {
        crate::project::Files::read(&self.0, path)
    }
}

/// A part of a project to check ([`LiveProject::set_scope`]): the
/// namespaces named, those of the files named, every namespace that uses
/// one of these, directly or not, and everything those use. Names that are
/// no namespace of the project, and paths that are no file of it, add
/// nothing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scope {
    pub namespaces: BTreeSet<String>,
    pub files: BTreeSet<String>,
}

/// Namespaces whose check ran the host's own stack out (the playground's
/// WebAssembly engine, whose limit the checker's stack guard only
/// estimates, SW-4862). The host recovers with a fresh server, which would
/// check the same namespace and overflow again, so it names the namespace
/// here: the server then reports `E-RESOURCE` for it, without checking,
/// until the text of its files changes.
#[derive(Default, Debug)]
pub struct Exhausted(std::sync::Mutex<BTreeMap<String, Option<NamespaceTexts>>>);

/// A namespace's files: (path, text).
type NamespaceTexts = Vec<(String, String)>;

impl Exhausted {
    /// `name` overflowed: leave it unchecked, as its files are when it is
    /// next reached.
    pub fn insert(&self, name: &str) {
        self.0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(name.to_string(), None);
    }

    /// Whether `name`, with `files` (path, text), is to be left unchecked.
    /// The first time a namespace is asked about, its files are remembered;
    /// when they differ later, the namespace is forgotten.
    fn skips(&self, name: &str, files: &[(String, String)]) -> bool {
        let mut map = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let Some(seen) = map.get_mut(name) else {
            return false;
        };
        match seen {
            None => {
                *seen = Some(files.to_vec());
                true
            }
            Some(same) if same == files => true,
            Some(_) => {
                map.remove(name);
                false
            }
        }
    }
}

/// The diagnostic for a namespace left unchecked ([`Exhausted`]), on the
/// first line of its first file.
fn exhausted_diagnostic(span: Option<Span>) -> Diagnostic {
    let d = Diagnostic::resource(
        Limit::Depth,
        "ran out of resources: the browser's stack ran out while checking this namespace",
    );
    let d = match span {
        Some(span) => d.with_label(span, "the browser ran out of stack here"),
        None => d,
    };
    d.with_note(stitchwort_core::budget::NO_ANSWER).with_note(
        "the browser's own limit came before the checker's guard; \
         it isn't checked again until its text changes",
    )
}

/// The diagnostic for a namespace that imports one left unchecked, on its
/// import of it.
fn uses_exhausted_diagnostic(used: &str, at: Span) -> Diagnostic {
    Diagnostic::resource(
        Limit::Depth,
        format!("ran out of resources: `{used}`, which this imports, ran out of resources"),
    )
    .with_label(at, format!("`{used}` ran out of resources"))
    .with_note(stitchwort_core::budget::NO_ANSWER)
    .with_note("this isn't checked until that namespace is: it waits until its text changes")
}

impl LiveProject {
    /// Shares `exhausted` with the host, which names namespaces in it.
    pub fn share_exhausted(&mut self, exhausted: std::sync::Arc<Exhausted>) {
        self.exhausted = exhausted;
    }

    /// A project called `project` (for display), in `session` (made with
    /// navigation on; the caller sets up its check cache and `include`).
    /// `files` are (path within the project, text). Nothing is checked
    /// until [`LiveProject::step`].
    pub fn new(
        session: Session,
        project: &str,
        config: Option<String>,
        files: BTreeMap<String, String>,
    ) -> Self {
        Self::new_except(session, project, config, files, &BTreeSet::new())
    }

    /// [`LiveProject::new`], loading each library file only when a
    /// namespace first needs it, as `check` does: for a project checked once
    /// and rewound at most once or twice (the command line's `rename`), where
    /// loading the files no namespace in reach needs would cost more than
    /// loading a few again after a rewind. On a cold check cache, every
    /// library file is elaborated from source, which takes seconds each.
    pub fn new_loading_on_demand(
        session: Session,
        project: &str,
        config: Option<String>,
        files: BTreeMap<String, String>,
    ) -> Self {
        let all: BTreeSet<String> = (stitchwort_elab::library_files().iter())
            .map(|(path, _)| path.to_string())
            .collect();
        Self::new_except(session, project, config, files, &all)
    }

    /// [`LiveProject::new`], leaving the library files `skip` (paths under
    /// `std/`) and those that need them to load when a namespace needs
    /// them: those that don't check under the session's limits (a
    /// [`LibraryBundle`](crate::check_cache::LibraryBundle)'s `left_out`),
    /// which would only spend the first check's time failing.
    pub fn new_except(
        mut session: Session,
        project: &str,
        config: Option<String>,
        files: BTreeMap<String, String>,
        skip: &BTreeSet<String>,
    ) -> Self {
        // Every library file now, before the first mark, so that rewinding
        // never unloads one: loaded on demand, a library file a namespace
        // uses would be loaded again (from the check cache, but running the
        // kernel) each time the namespace is re-checked; `Mod` made
        // re-checking `Aoc.Year2025.Day01` take 140 ms instead of 30. Loading them
        // all changes nothing a check reports (`tests/std_library.rs`).
        let began = Instant::now();
        let library = session.elab.load_libraries_except(skip);
        phases::add("load library", began.elapsed());
        let mut live = Self::over(session, project, config, files, skip);
        live.fatal = library.err().unwrap_or_default();
        live
    }

    /// [`LiveProject::new_except`] for a session whose check cache has only
    /// part of the library's entries so far (a `LibraryBundle` arriving in
    /// parts): it loads only the library files `list` names (paths under
    /// `std/`) with what they need, and the session only replays
    /// (`Elaborator::set_replay_only`). A namespace that would have to be
    /// elaborated, or that needs a library file not loaded whose entry
    /// hasn't arrived, waits ([`Progress::Waiting`]): a miss then may only
    /// mean the entry is still to come, and elaborating against part of
    /// the library could make a step-count function (`f.time`) before the
    /// entry that holds it arrives, which would then miss for good. So
    /// what replays (an AoC day from its shipped entries, with the
    /// library files its list names) is checked and answered as before,
    /// and the rest, edits included, once
    /// [`LiveProject::complete_library`] is called
    /// (docs/reviews/SW-5693-std-cache-split-sizing.md §6).
    ///
    /// `list` is the closure a session loading on demand loaded for the
    /// namespaces wanted first (`stitchwort_lsp::project_library_files`);
    /// an empty one loads nothing, and every namespace that needs a
    /// library file waits. A listed file whose entry hasn't arrived isn't
    /// loaded, nor what needs it.
    pub fn new_partial(
        mut session: Session,
        project: &str,
        config: Option<String>,
        files: BTreeMap<String, String>,
        skip: &BTreeSet<String>,
        list: &[String],
    ) -> Self {
        let began = Instant::now();
        session.elab.set_replay_only(true);
        for path in list {
            // One at a time, so that one held leaves the rest to load. A
            // file held, or one that doesn't exist, is no error of the
            // project's: what needs it is held in its turn.
            let _ = session
                .elab
                .check_library_targets(std::slice::from_ref(path));
        }
        phases::add("load library", began.elapsed());
        let mut live = Self::over(session, project, config, files, skip);
        live.partial = true;
        live
    }

    /// [`LiveProject::new_except`] for a host that shows the project's
    /// first answers as soon as it can: when the session's check cache lacks
    /// a library file, that file and those after it aren't loaded yet, as
    /// checking them takes minutes. The focus is then checked as `check`
    /// checks it, loading what it needs, and the host has the rest loaded by
    /// calling [`LiveProject::grow_library`] until
    /// [`LiveProject::growing`] is false. The project's answers are the
    /// same before and after: what a program loads of the library changes
    /// nothing that is reported about it (`lazy_loading_changes_nothing_*`
    /// in `tests/library/std_library.rs`). With every entry there, it is
    /// `new_except`.
    pub fn new_growing(
        mut session: Session,
        project: &str,
        config: Option<String>,
        files: BTreeMap<String, String>,
        skip: &BTreeSet<String>,
    ) -> Self {
        let began = Instant::now();
        let held = session.elab.check_cache_stats().held;
        session.elab.set_replay_only(true);
        let library = session.elab.load_libraries_except(skip);
        session.elab.set_replay_only(false);
        phases::add("load library", began.elapsed());
        let left = if session.elab.check_cache_stats().held > held {
            session.elab.library_files_left(skip)
        } else {
            Vec::new()
        };
        let mut live = Self::over(session, project, config, files, skip);
        if left.is_empty() {
            live.fatal = library.err().unwrap_or_default();
        }
        live.left = left.into();
        live
    }

    /// The project over `session` as it is now, its base.
    fn over(
        mut session: Session,
        project: &str,
        config: Option<String>,
        files: BTreeMap<String, String>,
        skip: &BTreeSet<String>,
    ) -> Self {
        let base = session.mark();
        LiveProject {
            session,
            project: project.to_string(),
            config,
            texts: files,
            focus: None,
            also: Vec::new(),
            base: Some(base),
            skip: skip.clone(),
            partial: false,
            left: VecDeque::new(),
            waiting: false,
            rest_above: None,
            steps: Vec::new(),
            plan: VecDeque::new(),
            dirty: true,
            analysis: None,
            canonical: Vec::new(),
            namespace_files: BTreeMap::new(),
            fatal: Vec::new(),
            scratch: SourceMap::new(),
            library_answered: false,
            parsed: BTreeMap::new(),
            scanned: BTreeMap::new(),
            sketched_only: BTreeSet::new(),
            sketches: BTreeMap::new(),
            outlines: BTreeMap::new(),
            outlines_stale: true,
            declared: None,
            doc_names: None,
            names: BTreeMap::new(),
            planned_ahead: false,
            answered: 0,
            cone: None,
            lifted: BTreeSet::new(),
            exhausted: Default::default(),
            scope: None,
            fill_ahead: None,
            filled_ahead: false,
            fills: Vec::new(),
            caller_clears_cancel: false,
            expect_fresh: BTreeSet::new(),
            uses_cache: std::cell::RefCell::new(None),
        }
    }

    /// Leaves the session's cancellation flag to the caller to clear: a
    /// step no longer clears it as it begins, so a request made while it
    /// plans, before it elaborates anything, stops it too. For a caller
    /// that sets the flag for each edit and clears it as it applies the
    /// edits waiting (the language server); one that doesn't would see
    /// every step after a request cancelled.
    pub fn caller_clears_cancel(&mut self) {
        self.caller_clears_cancel = true;
    }

    /// Fills the check cache in parallel with `fill` once a step has
    /// elaborated a namespace and written its entry, and enough of the
    /// namespaces left to check use it ([`MIN_FILL_AHEAD`]): once per plan
    /// (a change of the texts or the scope makes a new one). The steps then
    /// replay what the fill wrote, so what they report, declare and answer
    /// is what they would without it, and the entries are those the steps
    /// would write: the
    /// fill's sessions must be made as this project's is (navigation, the
    /// store, `include`), and checked namespaces that fail write nothing in
    /// either. It only decides how many entries the steps find (as `check
    /// --jobs` does, docs/proposals/parallel-checking.md §9.4). `None`, the
    /// default, checks one namespace at a time. The session's cancellation
    /// flag doesn't reach a fill, which runs to its end: not for a caller
    /// that cancels steps (the language server).
    ///
    /// An elaboration is what starts it: until then every step has
    /// replayed, so the rest likely will too, and a fill that only plans
    /// costs more than their replays (a session and the project's
    /// analysis). What uses a namespace just elaborated likely lacks an
    /// entry, its key covering that namespace's interface. After an edit,
    /// the first namespace elaborated is the edited one, below everything
    /// the edit makes elaborate again.
    pub fn fill_ahead_with(&mut self, fill: Option<FillAhead>) {
        self.fill_ahead = fill;
    }

    /// What each fill ahead did, in order.
    pub fn fills(&self) -> &[crate::parallel::Fill] {
        &self.fills
    }

    /// Fills the check cache for the rest of the plan, if
    /// [`LiveProject::fill_ahead_with`] says to, and enough of it uses the
    /// namespace the last step wrote, or is one a trial's edits make
    /// elaborate again ([`MIN_FILL_AHEAD`]).
    fn fill_rest(&mut self) {
        if self.filled_ahead || self.fill_ahead.is_none() {
            return;
        }
        let (Some(last), Some(analysis)) = (self.steps.last(), self.analysis.as_ref()) else {
            return;
        };
        let mut users: BTreeSet<String> = dependents(analysis, &last.name).into_iter().collect();
        users.extend(self.expect_fresh.iter().cloned());
        if self.plan.iter().filter(|n| users.contains(*n)).count() < MIN_FILL_AHEAD {
            return;
        }
        let (Some(fill), Some(config)) = (self.fill_ahead.as_mut(), self.config.as_ref()) else {
            return;
        };
        self.filled_ahead = true;
        let began = Instant::now();
        let mut files = self.texts.clone();
        files.insert(crate::project::CONFIG.to_string(), config.clone());
        let files = LiveFiles(crate::project::MemoryFiles {
            files,
            reversed: false,
        });
        let target = crate::project::Target::Namespaces(self.plan.iter().cloned().collect());
        let done = fill(&files, &self.project, &target);
        self.fills.push(done);
        phases::add("fill ahead", began.elapsed());
    }

    /// Checks only `scope` of the project from now on, or all of it with
    /// `None` (the default). A namespace outside the scope uses nothing in
    /// it, so what it reports and declares is the same whatever happens
    /// inside. A scope only widens what is checked: namespaces checked
    /// already stay checked, and answered.
    pub fn set_scope(&mut self, scope: Option<Scope>) {
        if self.scope != scope {
            self.scope = scope;
            self.dirty = true;
        }
    }

    /// Leaves the library files out of [`LiveProject::answers`], as every
    /// answers after the first do: for a caller that asks only about the
    /// project's files, which saves indexing the whole library.
    pub fn skip_library_answers(&mut self) {
        self.library_answered = true;
    }

    /// The library files' answers alone, as the first
    /// [`LiveProject::answers`] gives them: for a caller that called
    /// [`LiveProject::skip_library_answers`] so that the project's own
    /// answers didn't wait for the index of the whole library, and now
    /// needs it (navigation inside a library file, or the references to a
    /// declaration from the library's files).
    pub fn library_answers(&mut self) -> Answers {
        let began = Instant::now();
        self.library_answered = false;
        let all: BTreeSet<usize> = (0..self.steps.len()).collect();
        let (mut answers, _) = self.answers_of(&all, false);
        self.library_answered = true;
        answers.retain(|place, _| matches!(place, Place::Library(_)));
        phases::add("library answers", began.elapsed());
        answers
    }

    /// What the session's check cache has done so far.
    pub fn check_cache_stats(&self) -> stitchwort_elab::cache::Stats {
        self.session.elab.check_cache_stats()
    }

    /// Reads the project's files from `scan` where their text is the same,
    /// before the first step: a file whose sketch it has is parsed only if
    /// something reads more of its syntax than the analysis does (for the
    /// command line's `rename`, whose scope is a few namespaces of many).
    pub fn use_scan(&mut self, scan: &crate::project::Scan) {
        if scan.stack() != self.session.elab.options.limits.stack {
            return;
        }
        for (path, text, sketch) in scan.sketches() {
            if let Some(sketch) = sketch {
                let hash = *blake3::hash(text.as_bytes()).as_bytes();
                self.scanned
                    .insert(path.to_string(), (hash, sketch.to_vec()));
            }
        }
    }

    /// Parses the files read from their sketches alone.
    fn parse_sketched(&mut self) {
        let stack = self.session.elab.options.limits.stack;
        for path in std::mem::take(&mut self.sketched_only) {
            let file = self.parsed.get_mut(&path).expect("kept with its file");
            let (module, errors) = parse_module_recovering(file.id, &file.text, stack);
            file.module = module;
            file.errors = errors;
            self.outlines.insert(path, syntactic_outline(file, None));
        }
    }

    /// The file at `path` as parsed, parsing it now if it was read from
    /// its sketch alone.
    pub(crate) fn syntax(&self, path: &str) -> Option<std::borrow::Cow<'_, ParsedFile>> {
        let file = self.parsed.get(path)?;
        if !self.sketched_only.contains(path) {
            return Some(std::borrow::Cow::Borrowed(file));
        }
        let stack = self.session.elab.options.limits.stack;
        let (module, errors) = parse_module_recovering(file.id, &file.text, stack);
        Some(std::borrow::Cow::Owned(ParsedFile {
            module,
            errors,
            ..file.clone()
        }))
    }

    /// The scope set ([`LiveProject::set_scope`]).
    pub fn scope(&self) -> Option<&Scope> {
        self.scope.as_ref()
    }

    /// The text of the file at `path` is now `text`; `None` removes it.
    pub fn set_text(&mut self, path: &str, text: Option<String>) {
        let changed = match text {
            Some(text) => self.texts.insert(path.to_string(), text.clone()).as_ref() != Some(&text),
            None => self.texts.remove(path).is_some(),
        };
        self.dirty |= changed;
    }

    /// The file at `path` is the one being edited: when its namespace has to
    /// be checked, it is checked as soon as what it uses has been, before
    /// any other namespace, so that its diagnostics come first.
    pub fn set_focus(&mut self, path: &str) {
        if self.focus.as_deref() != Some(path) {
            self.focus = Some(path.to_string());
            self.cone = None;
            // Without a plan, there is none to find the new focus in.
            self.dirty |= self.growing();
        }
    }

    /// The files whose namespaces are wanted along with the focus's (the
    /// files of the day an editor shows, say): each is checked as soon as
    /// what it uses has been, together with the focus and before any other
    /// namespace, and its diagnostics are published as it is. Replaces the
    /// files given before.
    pub fn set_also(&mut self, paths: Vec<String>) {
        if self.also == paths {
            return;
        }
        self.also = paths;
        self.cone = None;
        self.dirty |= self.growing();
        if self.dirty || self.plan.is_empty() {
            return;
        }
        // The plan is made: order what is left of it again. The new files
        // want publishing, so nothing waits as lifted.
        let Some(analysis) = self.analysis.take() else {
            return;
        };
        self.lifted.clear();
        let rest: BTreeSet<String> = self.plan.iter().cloned().collect();
        self.plan = self.order_plan(&analysis, &rest, &rest).into();
        self.analysis = Some(analysis);
    }

    pub fn text(&self, path: &str) -> Option<&str> {
        self.texts.get(path).map(String::as_str)
    }

    pub fn paths(&self) -> impl Iterator<Item = &str> {
        self.texts.keys().map(String::as_str)
    }

    /// Reads the files not read yet, as a check's first step would: from
    /// their sketches in the scan ([`LiveProject::use_scan`]) where it has
    /// them, else by parsing. [`LiveProject::namespace_of`] then answers for
    /// every file, before anything is checked.
    pub fn read_files(&mut self) {
        self.parse_scratch();
    }

    /// Whether, as far as the syntax of its files tells, `namespace` may
    /// declare `rest` (a name without the namespace and its `.`): one of
    /// its files declares a name whose first component is `rest`'s. False
    /// for a namespace the project doesn't have. A key a file's syntax
    /// can't settle (behind an import's local name) may be missed, so a
    /// caller treats false as a guess.
    pub(crate) fn may_declare(&mut self, namespace: &str, rest: &str) -> bool {
        self.read_files();
        let first = rest.split('.').next().unwrap_or(rest);
        let first_of = |key: &str| key.split('.').next() == Some(first);
        (self.texts.keys()).any(|path| {
            self.namespace_of(path) == Some(namespace)
                && self.sketches.get(path).is_none_or(|sketch| {
                    (sketch.declared.iter().map(|(k, _)| k).chain(&sketch.names))
                        .any(|k| first_of(k))
                })
        })
    }

    /// Whether [`LiveProject::step`] has work to do: not while it waits
    /// for the rest of the library ([`Progress::Waiting`]) and the texts
    /// are as they were.
    ///
    /// While the library is growing ([`LiveProject::growing`]) only the
    /// focus and the `also` files are checked: the rest of the project
    /// waits, as each file added to the base takes the steps above it away.
    pub fn pending(&self) -> bool {
        if self.growing() {
            return self.focus_pending();
        }
        self.dirty || (!self.plan.is_empty() && !self.waiting)
    }

    /// Whether library files are still to be loaded into the base
    /// ([`LiveProject::new_growing`]).
    pub fn growing(&self) -> bool {
        !self.left.is_empty()
    }

    /// Whether everything is checked, with the whole library loaded: what a
    /// request that reads the steps themselves needs (a rename), as while
    /// the library grows there may be none.
    pub fn settled(&self) -> bool {
        !self.pending() && !self.growing()
    }

    /// Loads the next library file into the base, for a project made with
    /// [`LiveProject::new_growing`]. It is cancelled as a step is, and then
    /// nothing is lost but that file. The steps go, as they are above the
    /// base: those answered already stay answered, an edit has the focus
    /// checked again on the library as far as it has come, and once the last
    /// file is loaded the whole project is planned again. A library file
    /// that doesn't check is the project's error, as it is for
    /// [`LiveProject::new_except`].
    pub fn grow_library(&mut self) -> Result<(), Cancelled> {
        let Some(&next) = self.left.front() else {
            return Ok(());
        };
        let began = Instant::now();
        self.drop_steps();
        let base = self.base.take().expect("a base");
        self.session.rewind(&base);
        let load = |s: &mut Session| s.elab.load_library_number(next);
        let loaded = if self.caller_clears_cancel {
            self.session.watching_at(&base, load)
        } else {
            self.session.cancellable_at(&base, load)
        };
        let loaded = match loaded {
            Ok(loaded) => loaded,
            Err(Cancelled) => {
                self.base = Some(base);
                // The rewind leaves the logs of what failed: the half-made
                // file's go here.
                (self.session.elab).retain_broken_tests(|_| false);
                return Err(Cancelled);
            }
        };
        self.session.release(base);
        self.base = Some(self.session.mark());
        self.left.pop_front();
        if let Err(errors) = loaded {
            self.left.clear();
            self.fatal = errors;
        }
        if self.left.is_empty() {
            self.dirty = true;
        }
        phases::add("grow library", began.elapsed());
        Ok(())
    }

    /// Whether the project has only part of the library
    /// ([`LiveProject::new_partial`]) until
    /// [`LiveProject::complete_library`].
    pub fn library_partial(&self) -> bool {
        self.partial
    }

    /// Whether a step waits for the rest of the library
    /// ([`Progress::Waiting`]).
    pub fn waiting(&self) -> bool {
        self.waiting
    }

    /// For a project made with [`LiveProject::new_partial`], once the
    /// session's check cache has every library entry: loads the rest of
    /// the library and lets the session elaborate again, so the steps that
    /// waited carry on. Nothing if the library is whole already.
    ///
    /// The rest is loaded on top of what has been checked, which keeps it:
    /// the bundle's entries replay in any order (SW-5807). Should one miss
    /// all the same (it would have to be elaborated over the project's
    /// namespaces), it goes back to the base instead, loads the rest there
    /// and checks the project again from its entries. And as rewinding
    /// below where the rest was loaded would unload it, a later edit that
    /// rewinds that far does the same ([`LiveProject::rewind_to`]).
    pub fn complete_library(&mut self) {
        if !self.partial {
            return;
        }
        let began = Instant::now();
        self.partial = false;
        self.waiting = false;
        if self.steps.is_empty() {
            self.rebase();
            self.dirty = true;
        } else {
            let mark = self.session.mark();
            let held = self.session.elab.check_cache_stats().held;
            let loaded = self.session.elab.load_libraries_except(&self.skip);
            if loaded.is_err() || self.session.elab.check_cache_stats().held > held {
                self.session.rewind(&mark);
                self.session.release(mark);
                self.rebase();
                self.dirty = true;
            } else {
                self.session.release(mark);
                self.session.elab.set_replay_only(false);
                self.rest_above = Some(self.steps.len());
            }
        }
        phases::add("load rest of library", began.elapsed());
    }

    /// Goes back to before the project, loads the library there (all of
    /// it but `skip`), and marks the base again: every step goes, and is
    /// checked again (from the check cache where it can be) once the
    /// caller plans.
    fn rebase(&mut self) {
        let base = self.base.take().expect("a base");
        self.session.rewind(&base);
        self.session.release(base);
        self.drop_steps();
        self.session.elab.set_replay_only(false);
        let library = self.session.elab.load_libraries_except(&self.skip);
        self.fatal = library.err().unwrap_or_default();
        self.base = Some(self.session.mark());
    }

    /// Forgets the steps and the plan; the caller rewinds the session.
    fn drop_steps(&mut self) {
        self.steps.clear();
        self.answered = 0;
        self.plan.clear();
        self.lifted.clear();
        self.rest_above = None;
        self.analysis = None;
        (self.session.elab).retain_broken_tests(|_| false);
    }

    /// Whether the namespaces of the focus and the `also` files, which are
    /// checked first, still have to be checked (or the files changed since).
    pub fn focus_pending(&self) -> bool {
        if self.dirty {
            return true;
        }
        let focus = self.focus_namespaces();
        (self.plan.iter()).any(|n| focus.contains(n) && !self.lifted.contains(n))
    }

    /// The namespace the next step checks, if any; planning it first if
    /// the texts changed, as the step would.
    pub fn next_namespace(&mut self) -> Option<&str> {
        if self.dirty {
            self.make_plan();
            self.planned_ahead = true;
        }
        self.plan.front().map(String::as_str)
    }

    /// The namespace the last step checked.
    pub fn last_checked(&self) -> Option<&str> {
        self.steps.last().map(|s| s.name.as_str())
    }

    /// How many namespaces are checked, and how many there are to check
    /// in all: those checked and those planned.
    pub fn progress(&self) -> (usize, usize) {
        (self.steps.len(), self.steps.len() + self.plan.len())
    }

    /// The namespaces in the order they're checked: those checked, then
    /// those still to check.
    pub fn order(&self) -> Vec<String> {
        let checked = self.steps.iter().map(|s| s.name.clone());
        checked.chain(self.plan.iter().cloned()).collect()
    }

    /// What the name of each of the project's files starts with, in a
    /// diagnostic.
    pub fn name_prefix(&self) -> String {
        format!("{}/", self.project)
    }

    /// Checks the next namespace. Cancelled through the session's flag,
    /// the session is as before the step, and the namespace is checked again
    /// by the next.
    pub fn step(&mut self) -> Result<Progress, Cancelled> {
        let began = Instant::now();
        *self.uses_cache.borrow_mut() = None;
        let before = self.session.elab.check_cache_stats();
        stitchwort_syntax::stack::probe::take();
        let result = self.step_inner();
        phases::end();
        let (stack, _) = stitchwort_syntax::stack::probe::take();
        let mut wrote = false;
        if let Ok(Progress::Checked { .. }) = &result {
            let after = self.session.elab.check_cache_stats();
            wrote = after.namespace_written > before.namespace_written;
            let how = if after.namespace_rechecked > before.namespace_rechecked {
                "carried over, checked again by the kernel"
            } else if after.namespace_carried > before.namespace_carried {
                "carried over"
            } else if after.namespace_hits > before.namespace_hits {
                "replayed"
            } else if after.late_misses > before.late_misses {
                "late miss"
            } else if after.namespace_uncacheable > before.namespace_uncacheable {
                "uncacheable"
            } else if after.namespace_waiting_on_error > before.namespace_waiting_on_error {
                "waiting on error"
            } else if after.namespace_written > before.namespace_written {
                "elaborated, written"
            } else {
                "elaborated, not cached"
            };
            let why = self
                .steps
                .last()
                .map(|s| {
                    let bad: Vec<_> = (s.diagnostics.iter())
                        .filter(|d| !matches!(d.severity, stitchwort_syntax::Severity::Warning))
                        .collect();
                    match bad.first() {
                        Some(d) => format!(
                            " [{} non-warnings, first {:?}: {}]",
                            bad.len(),
                            d.severity,
                            d.message.chars().take(100).collect::<String>()
                        ),
                        None => String::new(),
                    }
                })
                .unwrap_or_default();
            let name = format!("{} ({how}){why}", self.last_checked().unwrap_or_default());
            phases::step(&name, !why.is_empty(), stack, began.elapsed());
            phases::add(how, began.elapsed());
        }
        if wrote {
            self.fill_rest();
        }
        result
    }

    fn step_inner(&mut self) -> Result<Progress, Cancelled> {
        let planned = self.dirty || std::mem::take(&mut self.planned_ahead);
        if self.dirty {
            self.make_plan();
            self.waiting = false;
        }
        if self.waiting {
            return Ok(Progress::Waiting);
        }
        self.lift_cone();
        let Some(name) = self.plan.pop_front() else {
            // A project that can't be analysed has nothing to check; its
            // errors are the answer, and are published like any other.
            if planned && !self.fatal.is_empty() {
                return Ok(Progress::Checked {
                    focus: true,
                    done: true,
                });
            }
            return Ok(Progress::Done);
        };
        phases::begin(&name);
        let focus = self.focus_namespaces().contains(&name);
        let put_back = self.lifted.contains(&name);
        let mark = self.session.mark();
        let files = self.namespace_files.get(&name).cloned().unwrap_or_default();
        let project = self.project.clone();
        let analysis = self.analysis.as_ref().expect("a plan has an analysis");
        let first = self.env_sizes();
        let skip = self.exhausted.skips(&name, &files);
        let unchecked: BTreeSet<String> = (self.steps.iter())
            .filter(|s| s.unchecked)
            .map(|s| s.name.clone())
            .collect();
        let held = self.session.elab.check_cache_stats().held;
        let check = |s: &mut Session| {
            let began = Instant::now();
            let ns = parse_namespace(s, &project, &name, &files);
            phases::add("parse", began.elapsed());
            let began = Instant::now();
            // Neither is entered, so there is nothing to leave.
            if skip {
                let first_line = ns.files.first().map(|id| {
                    let text = &s.sources.get(*id).text;
                    Span {
                        file: *id,
                        start: 0,
                        end: text.find('\n').unwrap_or(text.len()) as u32,
                    }
                });
                return (
                    (
                        vec![exhausted_diagnostic(first_line)],
                        crate::project::NamespaceOutcome::Failed,
                    ),
                    Vec::new(),
                    true,
                );
            }
            // An unchecked namespace declares nothing, so checking this one
            // would only report what it uses of it as missing.
            let used: Vec<Diagnostic> = (ns.edges.iter())
                .filter(|e| unchecked.contains(&e.target))
                .map(|e| uses_exhausted_diagnostic(&e.target, e.span))
                .collect();
            if !used.is_empty() {
                return (
                    (used, crate::project::NamespaceOutcome::Failed),
                    Vec::new(),
                    true,
                );
            }
            let found = s.check_project_namespace(analysis, &ns);
            crate::project::assert_holds_no_unproved_theorem(s);
            phases::add("check", began.elapsed());
            let mut names: Vec<(String, Vec<ScopeName>)> = Vec::new();
            if focus {
                for ((path, _), id) in files.iter().zip(&ns.files) {
                    if s.elab.use_file_scope(*id) {
                        names.push((path.clone(), s.elab.names_in_scope()));
                    }
                }
            }
            s.elab.leave_namespace();
            (found, names, false)
        };
        let checked = if self.caller_clears_cancel {
            self.session.watching_at(&mark, check)
        } else {
            self.session.cancellable_at(&mark, check)
        };
        if checked.is_ok() && self.session.elab.check_cache_stats().held > held {
            // It needs what only the rest of the library makes possible:
            // what it did is undone, and it is first again once that comes.
            self.session.rewind(&mark);
            self.session.release(mark);
            // The rewind leaves the logs of failed declarations and broken
            // tests: what this attempt logged goes.
            (self.session.elab).retain_broken_tests(|ns| ns != name);
            self.plan.push_front(name);
            self.waiting = true;
            return Ok(Progress::Waiting);
        }
        let (diagnostics, outcome, unchecked) = match checked {
            Ok(((diagnostics, outcome), names, unchecked)) => {
                self.names.extend(names);
                (diagnostics, outcome, unchecked)
            }
            Err(Cancelled) => {
                // Rewound to it, and checked again from a new one.
                self.session.release(mark);
                // As above: the half-made check's logs go with it.
                (self.session.elab).retain_broken_tests(|ns| ns != name);
                self.plan.push_front(name);
                return Err(Cancelled);
            }
        };
        let last = self.env_sizes();
        self.lifted.remove(&name);
        self.steps.push(Step {
            name,
            mark,
            files,
            outcome,
            unchecked,
            diagnostics,
            datas: first.0..last.0,
            defs: first.1..last.1,
        });
        Ok(Progress::Checked {
            focus: focus && !put_back,
            done: self.plan.is_empty(),
        })
    }

    /// The focus's cone: the namespaces of the focus and the `also` files,
    /// and every namespace that uses one of them, directly or not. Empty
    /// without a focus, or before the first plan.
    fn cone(&mut self) -> &BTreeSet<String> {
        if self.cone.is_none() {
            let mut cone = BTreeSet::new();
            if let Some(analysis) = &self.analysis {
                for name in self.focus_namespaces() {
                    cone.extend(dependents(analysis, &name));
                }
            }
            self.cone = Some(cone);
        }
        self.cone.as_ref().expect("made above")
    }

    /// Before a step of the sweep (a namespace outside the cone), takes the
    /// cone's steps off the stack, so that the sweep goes under them: the
    /// steps from the first of the cone's on are rewound, those outside the
    /// cone are checked with the sweep, and the cone's again after it, as
    /// [`LiveProject::lifted`]. Nothing outside the cone uses the cone, so
    /// the order stays one the imports allow, and what the sweep checks is
    /// what it would have with the cone below it. The next edit in the cone
    /// then rewinds no further than the cone.
    fn lift_cone(&mut self) {
        let Some(next) = self.plan.front().cloned() else {
            return;
        };
        if self.analysis.is_none() || self.cone().contains(&next) {
            return;
        }
        let cone = self.cone().clone();
        // Not while the cone is still being checked: what it uses outside
        // it may come after some of it.
        if (self.plan.iter()).any(|n| cone.contains(n) && !self.lifted.contains(n)) {
            return;
        }
        let Some(first) = self.steps.iter().position(|s| cone.contains(&s.name)) else {
            return;
        };
        // Not if that would unload the rest of the library, loaded on top
        // of the steps (`complete_library`).
        if self.rest_above.is_some_and(|above| first < above) {
            return;
        }
        let began = Instant::now();
        let dropped: Vec<String> = self.steps[first..].iter().map(|s| s.name.clone()).collect();
        let plan = std::mem::take(&mut self.plan);
        self.rewind_to(first);
        let analysis = self.analysis.take().expect("checked above");
        self.lifted
            .extend(dropped.iter().filter(|n| cone.contains(*n)).cloned());
        let (back, sweep): (BTreeSet<String>, BTreeSet<String>) =
            (dropped.into_iter().chain(plan)).partition(|n| cone.contains(n));
        let ordered = |among: &BTreeSet<String>| {
            canonical_order(&analysis, among).expect("a part of an acyclic project is acyclic")
        };
        let mut order = ordered(&sweep);
        order.extend(ordered(&back));
        self.plan = order.into();
        self.analysis = Some(analysis);
        phases::add("lift cone", began.elapsed());
    }

    /// What the namespaces checked so far found, for their files and the
    /// library files the session has references in (or for every file, if
    /// the project can't be checked). Diagnostics with no place go on
    /// `stitchwort.yaml`. Every file of a namespace checked is answered
    /// again, not only those just checked: a namespace checked later can
    /// add to an earlier one's answers (a use of a generated declaration
    /// such as a record's `ext` makes it a symbol, at its declaration).
    pub fn answers(&mut self) -> Answers {
        let began = Instant::now();
        let answers = self.answers_inner(None);
        phases::add("answers", began.elapsed());
        answers
    }

    /// [`LiveProject::answers`] for the files of the namespaces checked
    /// since the last call (all of them, the first time): what a caller
    /// that keeps the answers it was given publishes after each step it
    /// publishes, so that its cost follows the namespaces just checked, not
    /// the project (docs/proposals/incremental-recheck.md §3.2). A step
    /// below them is unchanged, so are its answers, but for one case: a
    /// reference to a generated declaration (a record's `ext`) makes it a
    /// symbol at its declaration, in an earlier file, whose namespace is
    /// then answered too. Diagnostics with no place are all given, on
    /// `stitchwort.yaml`, as [`LiveProject::answers`] gives them.
    pub fn fresh_answers(&mut self) -> Answers {
        let began = Instant::now();
        let since = std::mem::replace(&mut self.answered, self.steps.len());
        let since = (since > 0 && self.fatal.is_empty()).then_some(since);
        let answers = self.answers_inner(since);
        phases::add("answers", began.elapsed());
        answers
    }

    /// The answers of the steps from `since` on (with the namespaces of the
    /// files their references add to), or of all of them.
    fn answers_inner(&mut self, since: Option<usize>) -> Answers {
        let mut chosen: BTreeSet<usize> = match since {
            Some(since) => (since..self.steps.len()).collect(),
            None => (0..self.steps.len()).collect(),
        };
        loop {
            let (mut answers, outside) = self.answers_of(&chosen, since.is_some());
            let more: Vec<usize> = (0..self.steps.len())
                .filter(|k| !chosen.contains(k))
                .filter(|k| (self.steps[*k].files.iter()).any(|(p, _)| outside.contains(p)))
                .collect();
            if more.is_empty() {
                let began = Instant::now();
                let root = format!("{}/", self.project);
                mark_goals(&self.session, &root, &mut answers, str::to_string);
                phases::add("answers: goals relied on", began.elapsed());
                return answers;
            }
            chosen.extend(more);
        }
    }

    /// The answers of the files of the steps `chosen`, with only their
    /// files indexed if `within`; and the program's files outside them that
    /// their references add to ([`crate::nav::Index::outside`]).
    fn answers_of(&mut self, chosen: &BTreeSet<usize>, within: bool) -> (Answers, Vec<String>) {
        let (diagnostics, wanted): (Vec<Diagnostic>, BTreeSet<String>) = if self.fatal.is_empty() {
            let mut diagnostics = Vec::new();
            let mut wanted = BTreeSet::new();
            for (k, step) in self.steps.iter().enumerate() {
                if chosen.contains(&k) {
                    diagnostics.extend(step.diagnostics.iter().cloned());
                    wanted.extend(step.files.iter().map(|(p, _)| p.clone()));
                } else {
                    // Those with no place all go on `stitchwort.yaml`.
                    diagnostics.extend(
                        (step.diagnostics.iter())
                            .filter(|d| d.labels.is_empty())
                            .cloned(),
                    );
                }
            }
            (diagnostics, wanted)
        } else {
            (self.fatal.clone(), self.texts.keys().cloned().collect())
        };
        // The project's lint levels, applied as `check` applies them.
        let mut diagnostics = diagnostics;
        if let Some(text) = &self.config
            && let Ok(config) = crate::project::parse_config(
                SourceMap::new().add("stitchwort.yaml", text.as_str()),
                "stitchwort.yaml",
                text,
            )
        {
            config.lint.apply(&self.session.sources, &mut diagnostics);
        }
        let root = format!("{}/", self.project);
        // The library's answers come with the first answers of the whole
        // project, never with a part's.
        let library = !self.library_answered && !within;
        let began = Instant::now();
        let is_wanted = |name: &str| name.strip_prefix(&root).is_some_and(|p| wanted.contains(p));
        let ids: stitchwort_core::collections::HashSet<FileId> = (self.session.sources.iter())
            .filter(|(_, file)| is_wanted(&file.name))
            .map(|(id, _)| id)
            .collect();
        let in_files = |file: FileId| ids.contains(&file);
        let in_files: Option<&dyn Fn(FileId) -> bool> = within.then_some(&in_files);
        let mut index = index_data_within(&self.session, &root, &diagnostics, library, in_files);
        phases::add("answers: index", began.elapsed());
        self.library_answered |= library;
        let outside = std::mem::take(&mut index.outside);
        let began = Instant::now();
        let mut answers = answers_from_with(&index, &wanted, "stitchwort.yaml", |path| {
            self.texts.get(path).map(String::as_str)
        });
        phases::add("answers: by file", began.elapsed());
        let began = Instant::now();
        if (answers.keys())
            .any(|p| matches!(p, Place::Program(path) if self.names.contains_key(path)))
        {
            self.declared_names();
        }
        for (place, file) in answers.iter_mut() {
            if let Place::Program(path) = place
                && let Some(names) = self.names.get(path)
            {
                file.names = names.clone();
                let others = self.importable_from_project(path, names);
                file.names.extend(others);
            }
        }
        phases::add("answers: names", began.elapsed());
        if !library {
            // The index left out the library files' references, bar a few
            // that remain (some 300 of Set.sw's 640, SW-1110); published,
            // those would replace the full answers given before, and
            // navigation inside a library document would stop working.
            answers.retain(|place, _| !matches!(place, Place::Library(_)));
        }
        (answers, outside)
    }

    /// The declarations of the project's other namespaces that the file at
    /// `path` (whose names in scope are `names`) could import: each with
    /// the import that brings it, and no type (the namespace may not be
    /// checked). Left out: names already in scope, names two namespaces
    /// declare (which import would it be?), and any namespace that uses the
    /// file's own, directly or not: importing it would make a cycle.
    fn importable_from_project(&self, path: &str, names: &[ScopeName]) -> Vec<ScopeName> {
        let Some(analysis) = &self.analysis else {
            return Vec::new();
        };
        let Some(own) = (self.namespace_files.iter())
            .find(|(_, files)| files.iter().any(|(p, _)| p == path))
            .map(|(name, _)| name)
        else {
            return Vec::new();
        };
        let Some(declared) = &self.declared else {
            return Vec::new();
        };
        let cyclic: BTreeSet<String> = dependents(analysis, own).into_iter().collect();
        // The library's importable names are among `names`: a project name
        // that one shares is still offered, ahead of it.
        let visible: BTreeSet<&str> = (names.iter())
            .filter(|n| n.import.is_none())
            .map(|n| n.name.as_str())
            .collect();
        declared
            .iter()
            .filter(|(name, _)| !visible.contains(name.as_str()))
            .filter_map(|(name, found)| {
                let mut usable = found.iter().filter(|d| !cyclic.contains(&d.namespace));
                match (usable.next(), usable.next()) {
                    (Some(d), None) => Some(ScopeName {
                        key: format!("{}.{name}", d.namespace),
                        import: Some((d.namespace.clone(), name.clone())),
                        name: name.clone(),
                        kind: d.kind,
                        ty: d.ty.clone(),
                        own: false,
                    }),
                    _ => None,
                }
            })
            .collect()
    }

    /// Makes `declared`, if the files were read again since it was.
    fn declared_names(&mut self) {
        if self.declared.is_some() {
            return;
        }
        self.parse_sketched();
        let mut declared: BTreeMap<String, Vec<Declared>> = BTreeMap::new();
        for (path, parsed) in &self.parsed {
            let Some(namespace) = &parsed.module.namespace else {
                continue;
            };
            let namespace = namespace.path.text.as_str();
            for item in self.outlines[path].iter().cloned() {
                let Some(name) = item
                    .name
                    .strip_prefix(namespace)
                    .and_then(|n| n.strip_prefix('.'))
                else {
                    continue;
                };
                if item.parent.is_none() && item.kind != "test" && !name.contains('.') {
                    declared
                        .entry(name.to_string())
                        .or_default()
                        .push(Declared {
                            namespace: namespace.to_string(),
                            kind: item.kind,
                            ty: item.ty,
                        });
                }
            }
        }
        self.declared = Some(declared);
    }

    /// The outline of every file of the project, read from its syntax alone
    /// (so it covers namespaces not checked yet), if the files were read
    /// again since the last call. Files without a namespace line have none.
    pub fn take_outlines(&mut self) -> Option<BTreeMap<String, Vec<OutlineItem>>> {
        if !std::mem::take(&mut self.outlines_stale) {
            return None;
        }
        self.parse_sketched();
        Some(
            self.outlines
                .iter()
                .map(|(path, items)| (path.clone(), items.clone()))
                .collect(),
        )
    }

    /// The namespaces of the file being edited and of the `also` files.
    fn focus_namespaces(&self) -> BTreeSet<String> {
        let wanted: BTreeSet<&str> = self
            .focus
            .iter()
            .chain(&self.also)
            .map(String::as_str)
            .collect();
        self.namespace_files
            .iter()
            .filter(|(_, files)| files.iter().any(|(p, _)| wanted.contains(p.as_str())))
            .map(|(name, _)| name.clone())
            .collect()
    }

    /// The order to check `rest` in, where `front` (a part of `rest` that
    /// holds what each of its namespaces uses in `rest`) wants checking
    /// before the others. First the focus's cone ([`LiveProject::cone`]):
    /// the focus's own namespaces as soon as what they use is checked, so
    /// that an edit's diagnostics come at once; then what the rest of the
    /// cone uses outside it, and the rest of the cone. Then the sweep: the
    /// rest of `front`, then the others. Each part uses nothing in a later
    /// one. What the cone uses outside it is checked again with the sweep
    /// if it came after some of the cone, when the cone is taken off the
    /// stack ([`LiveProject::lift_cone`]); after that it stays below.
    fn order_plan(
        &self,
        analysis: &Analysis,
        rest: &BTreeSet<String>,
        front: &BTreeSet<String>,
    ) -> Vec<String> {
        let ordered = |among: &BTreeSet<String>| {
            canonical_order(analysis, among).expect("a part of an acyclic project is acyclic")
        };
        let in_rest = |names: Vec<String>| -> BTreeSet<String> {
            names.into_iter().filter(|n| rest.contains(n)).collect()
        };
        let focus: Vec<String> = self.focus_namespaces().into_iter().collect();
        let cone = in_rest(focus.iter().flat_map(|n| dependents(analysis, n)).collect());
        let all: BTreeSet<String> =
            in_rest(closure(analysis, &cone.iter().cloned().collect::<Vec<_>>()));
        let needs: BTreeSet<String> = all.difference(&cone).cloned().collect();
        let own: BTreeSet<String> = in_rest(closure(analysis, &focus))
            .intersection(&cone)
            .cloned()
            .collect();
        let own_needs: BTreeSet<String> = in_rest(closure(analysis, &focus))
            .difference(&cone)
            .cloned()
            .collect();
        let mut plan = ordered(&own_needs);
        plan.extend(ordered(&own));
        plan.extend(ordered(&needs.difference(&own_needs).cloned().collect()));
        plan.extend(ordered(&cone.difference(&own).cloned().collect()));
        plan.extend(ordered(&front.difference(&all).cloned().collect()));
        plan.extend(ordered(
            &(rest.iter())
                .filter(|n| !front.contains(*n) && !all.contains(*n))
                .cloned()
                .collect(),
        ));
        plan
    }

    /// [`LiveProject::plan_steps`], timed as the phase `plan`.
    fn make_plan(&mut self) {
        let began = Instant::now();
        self.plan_steps();
        phases::add("plan", began.elapsed());
    }

    /// Rewinds to the steps that are still good, and plans the rest.
    fn plan_steps(&mut self) {
        self.dirty = false;
        self.filled_ahead = false;
        self.parse_scratch();
        self.outlines_stale = true;
        self.declared = None;
        let mut namespace_files: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
        for (path, parsed) in &self.parsed {
            let name = if self.sketched_only.contains(path) {
                (self.sketches[path].namespace.as_ref()).map(|(name, _)| name.text.clone())
            } else if parsed.errors.is_empty() {
                (parsed.module.namespace.as_ref()).map(|n| n.path.text.clone())
            } else {
                parse_namespace_line(
                    parsed.id,
                    &parsed.text,
                    self.session.elab.options.limits.stack,
                )
                .ok()
                .flatten()
                .map(|n| n.path.text)
            };
            if let Some(name) = name {
                namespace_files
                    .entry(name)
                    .or_default()
                    .push((path.clone(), parsed.text.clone()));
            }
        }
        // The first step whose files changed; with a namespace more or
        // less, everything.
        let same_names = self.namespace_files.keys().eq(namespace_files.keys());
        let keep = if same_names && self.fatal.is_empty() {
            self.steps
                .iter()
                .position(|s| namespace_files.get(&s.name) != Some(&s.files))
                .unwrap_or(self.steps.len())
        } else {
            0
        };
        // What the rewind throws away, and of it what the edit changed.
        // The rewind is a stack, so the steps after the first changed one
        // go with it, whether or not they use it; those that don't (the
        // settled ones) are checked again after the edited namespace.
        let changed: Vec<String> = if same_names && self.fatal.is_empty() {
            (self.steps.iter())
                .filter(|s| namespace_files.get(&s.name) != Some(&s.files))
                .map(|s| s.name.clone())
                .collect()
        } else {
            Vec::new()
        };
        let mut settled: BTreeSet<String> = (self.steps.iter().skip(keep))
            .map(|s| s.name.clone())
            .filter(|n| !changed.contains(n))
            .collect();
        let old_analysis = self.analysis.take();
        self.namespace_files = namespace_files;
        self.rewind_to(keep);
        let analysis = loop {
            let files = (self.parsed.iter()).map(|(path, f)| (f, self.sketches.get(path)));
            let analysis = analyse_kept(&mut self.session.elab, &self.project, files);
            if !analysis.diagnostics.is_empty() {
                return self.fail();
            }
            // The steps kept must still use only namespaces before them
            // (what a namespace uses can change when another's names do).
            let valid = self.steps.iter().enumerate().all(|(k, s)| {
                analysis.namespace(&s.name).is_some_and(|ns| {
                    ns.edges
                        .iter()
                        .all(|e| self.steps[..k].iter().any(|p| p.name == e.target))
                })
            });
            // Doc links add no dependency, so a kept step's `W-DOC-LINK`
            // warnings were worked out against the names of the other
            // namespaces as they were: once those change, a step with a
            // doc link is checked again, and what comes before it stays.
            let digest = self.session.elab.doc_link_names_digest();
            let stale_links = if self.doc_names == Some(digest) {
                None
            } else {
                self.steps.iter().position(|s| {
                    analysis
                        .namespace(&s.name)
                        .is_some_and(|ns| ns.modules().iter().any(|m| !m.doc_links.is_empty()))
                })
            };
            if valid && stale_links.is_none() {
                self.doc_names = Some(digest);
                break analysis;
            }
            // Rewinding puts back the project's tables, so read it again.
            self.rewind_to(if valid { stale_links.unwrap_or(0) } else { 0 });
        };
        let mut all: BTreeSet<String> = self.namespace_files.keys().cloned().collect();
        if let Some(scope) = &self.scope {
            let roots = (scope.namespaces.iter())
                .filter(|n| all.contains(*n))
                .chain(
                    scope
                        .files
                        .iter()
                        .filter_map(|f| analysis.file_namespaces.get(f)),
                );
            let users: Vec<String> = roots.flat_map(|r| dependents(&analysis, r)).collect();
            let mut wanted: BTreeSet<String> = closure(&analysis, &users).into_iter().collect();
            // Kept steps use only steps before them, so this stays closed
            // under what each namespace uses.
            wanted.extend(self.steps.iter().map(|s| s.name.clone()));
            all = wanted;
        }
        let Ok(canonical) = canonical_order(&analysis, &all) else {
            return self.fail();
        };
        let done: BTreeSet<&str> = self.steps.iter().map(|s| s.name.as_str()).collect();
        let rest: BTreeSet<String> = all
            .iter()
            .filter(|n| !done.contains(n.as_str()))
            .cloned()
            .collect();
        // Settled: thrown away but not changed, and not using anything
        // changed, under the edited texts' uses or the ones before.
        let mut affected: BTreeSet<String> = BTreeSet::new();
        for name in &changed {
            affected.extend(dependents(&analysis, name));
            if let Some(old) = &old_analysis {
                affected.extend(dependents(old, name));
            }
        }
        settled.retain(|n| rest.contains(n) && !affected.contains(n));
        // A settled namespace must not use one that isn't (one never
        // checked, say): the order below puts it first.
        while let Some(bad) = settled
            .iter()
            .find(|n| {
                analysis.namespace(n).is_some_and(|ns| {
                    ns.edges
                        .iter()
                        .any(|e| rest.contains(&e.target) && !settled.contains(&e.target))
                })
            })
            .cloned()
        {
            settled.remove(&bad);
        }
        // What the edit changed is checked first, with what it uses, so
        // that its diagnostics come at once; the settled steps (checked
        // again from the cache, or in full without one: minutes, for a
        // large project) follow, but for those in the focus's cone, which
        // stay with it (`order_plan`). None of them uses the first part, as
        // `settled` was made above.
        let mut front: BTreeSet<String> = rest.difference(&settled).cloned().collect();
        front.extend(
            self.focus_namespaces()
                .into_iter()
                .filter(|n| rest.contains(n)),
        );
        let needed: Vec<String> = front.iter().cloned().collect();
        let front: BTreeSet<String> = (closure(&analysis, &needed).into_iter())
            .filter(|n| rest.contains(n))
            .chain(front)
            .collect();
        let plan = self.order_plan(&analysis, &rest, &front);
        if self.session.elab.uses_check_cache() {
            let namespaces: Vec<NamespaceSources> = analysis
                .namespaces
                .iter()
                .map(|ns| NamespaceSources {
                    name: ns.name.as_str(),
                    parsed: ns.parse_errors.is_empty(),
                    // By display name, as the command line's are.
                    files: self
                        .namespace_files
                        .get(&ns.name)
                        .into_iter()
                        .flatten()
                        .map(|(path, text)| (format!("{}/{path}", self.project), text.as_str()))
                        .collect(),
                })
                .collect();
            let keys = namespace_keys(self.config.as_deref(), &namespaces);
            self.session.elab.set_namespace_sources(keys);
        }
        self.fatal.clear();
        self.analysis = Some(analysis);
        self.cone = None;
        self.lifted.clear();
        self.canonical = canonical;
        self.plan = plan.into();
    }

    /// Keeps the first `keep` steps, rewinding the session to the mark
    /// after them. That mark is released, and the later ones were dropped
    /// by the rewind: the session holds a mark for each step kept and the
    /// base, so its journal holds what they need and no more.
    fn rewind_to(&mut self, keep: usize) {
        if self.rest_above.is_some_and(|above| keep < above) {
            // Below the rest of the library: that goes back to the base
            // and loads it there, and every step is checked again.
            self.rebase();
        } else if keep < self.steps.len() {
            self.session.rewind(&self.steps[keep].mark);
            self.steps.truncate(keep + 1);
            let step = self.steps.pop().expect("the step rewound to");
            self.session.release(step.mark);
        } else if self.steps.is_empty() {
            // What a failed plan read.
            self.session.rewind(self.base.as_ref().expect("a base"));
        }
        self.steps.truncate(keep);
        self.answered = self.answered.min(keep);
        self.plan.clear();
        // The logs of failed declarations and broken tests aren't rewound
        // with the session; those of the namespaces dropped go here.
        let kept: BTreeSet<&str> = self.steps.iter().map(|s| s.name.as_str()).collect();
        (self.session.elab).retain_broken_tests(|ns| kept.contains(ns));
    }

    /// Why the project can't be checked at all (an unreadable file, a
    /// cycle of namespaces), if it can't.
    pub fn fatal(&self) -> &[Diagnostic] {
        &self.fatal
    }

    /// The project can't be checked: reads it again into the session (so
    /// that the diagnostics' spans are the session's) for what's wrong.
    fn fail(&mut self) {
        self.rewind_to(0);
        let files: Vec<(String, String)> = self
            .texts
            .iter()
            .map(|(p, t)| (p.clone(), t.clone()))
            .collect();
        let analysis = analyse(&mut self.session, &self.project, files);
        self.fatal = if analysis.diagnostics.is_empty() {
            let all: BTreeSet<String> =
                analysis.namespaces.iter().map(|n| n.name.clone()).collect();
            match canonical_order(&analysis, &all) {
                Ok(_) => Vec::new(),
                Err(cycles) => cycles
                    .iter()
                    .map(|c| cycle_diagnostic(&analysis, c))
                    .collect(),
            }
        } else {
            analysis.diagnostics
        };
        self.analysis = None;
    }

    /// Parses the files whose text changed into `scratch`.
    fn parse_scratch(&mut self) {
        // Edited texts pile up in the scratch source map: start it again
        // once most of it is old.
        if self.scratch.len() > 2 * self.texts.len() + 64 {
            self.scratch = SourceMap::new();
            self.parsed.clear();
        }
        self.parsed
            .retain(|path, p| self.texts.get(path) == Some(&p.text));
        self.sketches
            .retain(|path, _| self.parsed.contains_key(path));
        self.outlines
            .retain(|path, _| self.parsed.contains_key(path));
        self.sketched_only
            .retain(|path| self.parsed.contains_key(path));
        let stack = self.session.elab.options.limits.stack;
        for (path, text) in &self.texts {
            if self.parsed.contains_key(path) {
                continue;
            }
            let display = format!("{}/{path}", self.project);
            let id = self.scratch.add(display.clone(), text.clone());
            let scanned = (self.scanned.get(path))
                .filter(|(hash, _)| *hash == *blake3::hash(text.as_bytes()).as_bytes())
                .and_then(|(_, bytes)| {
                    let mut rest = bytes.as_slice();
                    FileSketch::decode(&mut rest, id).filter(|_| rest.is_empty())
                });
            if let Some(sketch) = scanned {
                self.sketches.insert(path.clone(), sketch);
                self.sketched_only.insert(path.clone());
                self.parsed.insert(
                    path.clone(),
                    ParsedFile {
                        path: path.clone(),
                        display,
                        id,
                        text: text.clone(),
                        module: Default::default(),
                        errors: Vec::new(),
                    },
                );
                continue;
            }
            let (module, errors) = parse_module_recovering(id, text, stack);
            if errors.is_empty() {
                self.sketches.insert(path.clone(), sketch_of(&module));
            }
            let file = ParsedFile {
                path: path.clone(),
                display,
                id,
                text: text.clone(),
                module,
                errors,
            };
            self.outlines
                .insert(path.clone(), syntactic_outline(&file, None));
            self.parsed.insert(path.clone(), file);
        }
    }
}

/// Adds the files of namespace `name` to the session and parses them, as
/// [`analyse`] does.
fn parse_namespace(
    session: &mut Session,
    project: &str,
    name: &str,
    files: &[(String, String)],
) -> Namespace {
    let mut ids = Vec::new();
    let mut displays = Vec::new();
    let mut modules = Vec::new();
    let mut parse_errors = Vec::new();
    for (path, text) in files {
        let display = format!("{project}/{path}");
        let id = session.sources.add(display.clone(), text.clone());
        session.elab.set_include_location(id, path.clone(), text);
        let (module, errors) = parse_module_recovering(id, text, session.elab.options.limits.stack);
        ids.push(id);
        displays.push(display);
        modules.push(module);
        parse_errors.extend(errors);
    }
    let edges = if modules.is_empty() {
        Vec::new()
    } else {
        let syntax = NamespaceSyntax {
            name: name.to_string(),
            files: displays
                .iter()
                .zip(&ids)
                .zip(&modules)
                .map(|((display, id), module)| SourceUnit {
                    file: Some(*id),
                    name: display,
                    module,
                })
                .collect(),
        };
        session.elab.namespace_edges(&syntax)
    };
    let modules = (ids.iter().zip(modules))
        .map(|(id, module)| crate::project::LazyModule::parsed(*id, module))
        .collect();
    Namespace::new(name.to_string(), ids, modules, parse_errors, edges)
}

// ---- a file on its own --------------------------------------------------

/// A file on its own (not in a project), kept checked in memory.
pub struct LiveFile {
    pub session: Session,
    /// Its name: its path, as the caller names it.
    name: String,
    text: String,
    /// Where `include` reads from, and the file's name there.
    include: Option<(Rc<dyn IncludeFiles>, String)>,
    base: Mark,
    dirty: bool,
    diagnostics: Vec<Diagnostic>,
    /// The names in scope in the file, as last checked.
    names: Vec<ScopeName>,
    /// The file is left unchecked if named here ([`Exhausted`]), by its name.
    exhausted: std::sync::Arc<Exhausted>,
    /// [`LiveProject::caller_clears_cancel`], for this file.
    caller_clears_cancel: bool,
}

impl LiveFile {
    /// Shares `exhausted` with the host, which names files in it.
    pub fn share_exhausted(&mut self, exhausted: std::sync::Arc<Exhausted>) {
        self.exhausted = exhausted;
    }

    /// Leaves the cancellation flag to the caller to clear, as
    /// [`LiveProject::caller_clears_cancel`] does.
    pub fn caller_clears_cancel(&mut self) {
        self.caller_clears_cancel = true;
    }

    pub fn new(
        mut session: Session,
        name: &str,
        text: String,
        include: Option<(Rc<dyn IncludeFiles>, String)>,
    ) -> Self {
        let base = session.mark();
        LiveFile {
            session,
            name: name.to_string(),
            text,
            include,
            base,
            dirty: true,
            diagnostics: Vec::new(),
            names: Vec::new(),
            exhausted: Default::default(),
            caller_clears_cancel: false,
        }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    /// What the check cache has given the session.
    pub fn check_cache_stats(&self) -> stitchwort_elab::cache::Stats {
        self.session.elab.check_cache_stats()
    }

    pub fn set_text(&mut self, text: String) {
        if text != self.text {
            self.text = text;
            self.dirty = true;
        }
    }

    pub fn pending(&self) -> bool {
        self.dirty
    }

    /// Checks the file again, if its text changed.
    pub fn step(&mut self) -> Result<Progress, Cancelled> {
        if !self.dirty {
            return Ok(Progress::Done);
        }
        self.session.rewind(&self.base);
        if let Some((files, name)) = &self.include {
            self.session.include_in_folder(files.clone(), name);
        }
        let (name, text) = (self.name.clone(), self.text.clone());
        phases::begin(&name);
        let skip = self.exhausted.skips(&name, &[(name.clone(), text.clone())]);
        let load = |s: &mut Session| {
            if skip {
                let id = s.sources.add(name.clone(), text.clone());
                let first_line = Span {
                    file: id,
                    start: 0,
                    end: text.find('\n').unwrap_or(text.len()) as u32,
                };
                return Err(vec![exhausted_diagnostic(Some(first_line))]);
            }
            s.load_file(&name, &text, None)
        };
        let loaded = if self.caller_clears_cancel {
            self.session.watching_at(&self.base, load)
        } else {
            self.session.cancellable_at(&self.base, load)
        };
        phases::end();
        match loaded {
            Err(Cancelled) => Err(Cancelled),
            Ok(loaded) => {
                self.diagnostics = match loaded {
                    Ok(_) => self.session.warnings_since(&self.base),
                    Err(diagnostics) => diagnostics,
                };
                self.names = self.session.elab.names_in_scope();
                self.dirty = false;
                Ok(Progress::Checked {
                    focus: true,
                    done: true,
                })
            }
        }
    }

    pub fn answers(&mut self) -> Answers {
        let index = index_data(&self.session, "", &self.diagnostics);
        let wanted = BTreeSet::from([self.name.clone()]);
        let mut answers = answers_from_with(&index, &wanted, &self.name, |path| {
            (path == self.name).then_some(self.text.as_str())
        });
        if let Some(file) = answers.get_mut(&Place::Program(self.name.clone())) {
            file.names = self.names.clone();
        }
        // The file's name is its whole path; as `check` is given it, it is
        // seldom more than the last part.
        mark_goals(&self.session, "", &mut answers, |name| {
            name.rsplit('/').next().unwrap_or(name).to_string()
        });
        answers
    }
}

// ---- outlines from syntax alone -------------------------------------------

/// `[line, UTF-16 column, line, column]` of the byte offsets `start` and
/// `end` in `text`.
pub(crate) fn lsp_range(text: &str, start: usize, end: usize) -> Range {
    let position = |offset: usize| {
        let mut offset = offset.min(text.len());
        while !text.is_char_boundary(offset) {
            offset -= 1;
        }
        let before = &text[..offset];
        let line = before.matches('\n').count();
        let from = before.rfind('\n').map_or(0, |i| i + 1);
        (line as u32, before[from..].encode_utf16().count() as u32)
    };
    let (l1, c1) = position(start);
    let (l2, c2) = position(end);
    [l1, c1, l2, c2]
}

/// What a definition's header writes after its name (`(b: Box): Nat`, or
/// just the type, `Nat`, with no parameters), on one line.
fn written_signature(
    text: &str,
    name: &stitchwort_syntax::ast::Name,
    span: stitchwort_syntax::Span,
) -> Option<String> {
    let header = text.get(name.span.end as usize..span.end as usize)?;
    // The `:=` that starts the body is outside every bracket: one inside is
    // a default value, `(n: Nat := 1)`.
    let mut depth = 0usize;
    let mut body = header.len();
    for (at, c) in header.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ':' if depth == 0 && header[at..].starts_with(":=") => {
                body = at;
                break;
            }
            _ => {}
        }
    }
    let header = &header[..body];
    let header = header.split_whitespace().collect::<Vec<_>>().join(" ");
    let header = header.strip_prefix(": ").map_or(header.as_str(), |t| t);
    (!header.is_empty()).then(|| header.to_string())
}

/// The outline of program text, read from its syntax alone, for a file
/// asked about before its first check has finished.
pub fn outline_of_text(text: &str, stack: usize) -> Vec<OutlineItem> {
    // A file on its own, without a namespace line, is the namespace `Main`.
    outline_of_text_in(text, "Main", stack)
}

/// The outline of a library file's text ([`outline_of_text`]): what it
/// declares is under `Std`, whether or not it has a namespace line.
pub fn outline_of_library_text(text: &str, stack: usize) -> Vec<OutlineItem> {
    library_items(&parsed_alone(text, stack))
}

/// [`outline_of_library_text`] for the editor to show: each declaration's
/// range is all its lines, and a definition whose written type is a
/// function's is one.
pub fn shown_outline_of_library_text(text: &str, stack: usize) -> Vec<OutlineItem> {
    use stitchwort_syntax::ast::{Decl, Expr};
    let file = parsed_alone(text, stack);
    let mut items = library_items(&file);
    // Each declaration but an equation, which belongs to the one before it,
    // is one item of the outline that is in no other.
    let mut declared: Vec<(Span, bool)> = Vec::new();
    for decl in &file.module.decls {
        match decl {
            Decl::Equation { span, .. } => {
                if let Some((last, _)) = declared.last_mut() {
                    last.end = last.end.max(span.end);
                }
            }
            Decl::Signature { ty, span, .. } => {
                let function = matches!(ty, Expr::Arrow(..) | Expr::Pi { .. });
                declared.push((*span, function));
            }
            Decl::Data { span, .. }
            | Decl::Test { span, .. }
            | Decl::Rules { span, .. }
            | Decl::Ability { span, .. } => declared.push((*span, false)),
        }
    }
    let lines = Lines::new(text);
    let own = items.iter_mut().filter(|item| item.parent.is_none());
    for (item, (span, function)) in own.zip(declared) {
        item.function = function;
        if !item.body_error {
            item.full_range = lines.range(span.start as usize, span.end as usize);
        }
    }
    items
}

fn library_items(file: &ParsedFile) -> Vec<OutlineItem> {
    let mut items = syntactic_outline(file, Some("Std"));
    for item in &mut items {
        if !item.name.starts_with("Std.") {
            item.name = format!("Std.{}", item.name);
        }
    }
    items
}

fn outline_of_text_in(text: &str, implicit_namespace: &str, stack: usize) -> Vec<OutlineItem> {
    syntactic_outline(&parsed_alone(text, stack), Some(implicit_namespace))
}

/// `text` parsed as a file of no name.
fn parsed_alone(text: &str, stack: usize) -> ParsedFile {
    let mut sources = stitchwort_syntax::SourceMap::new();
    let id = sources.add("outline".to_string(), text.to_string());
    let (module, errors) = parse_module_recovering(id, text, stack);
    ParsedFile {
        path: String::new(),
        display: String::new(),
        id,
        text: text.to_string(),
        module,
        errors,
    }
}

/// The outline of a parsed file, read from its syntax alone: the
/// declarations as written (not the generated ones), named as the checked
/// outline names them. It exists before the file is checked, which lets a
/// workspace search cover the namespaces the checker hasn't reached yet.
/// A file without a namespace line has none, unless `implicit_namespace`
/// names the one it gets.
fn syntactic_outline(file: &ParsedFile, implicit_namespace: Option<&str>) -> Vec<OutlineItem> {
    use stitchwort_syntax::ast::{Decl, Name};
    let namespace = match &file.module.namespace {
        Some(namespace) => namespace.path.text.as_str(),
        None => match implicit_namespace {
            Some(name) => name,
            None => return Vec::new(),
        },
    };
    let prefix = format!("{namespace}.");
    let text = &file.text;
    let lines = Lines::new(text);
    // A name's range: the last component of a dotted name, as the checked
    // outline has it.
    let name_range = |name: &Name| {
        let (start, end) = (name.span.start as usize, name.span.end as usize);
        let last = name.text.rsplit('.').next().unwrap_or_default();
        let ends_with_last = text.get(start..end).is_some_and(|w| w.ends_with(last));
        let start = if end - start > last.len() && ends_with_last {
            end - last.len()
        } else {
            start
        };
        lines.range(start, end)
    };
    let mut out: Vec<OutlineItem> = Vec::new();
    let item = |out: &mut Vec<OutlineItem>,
                name: String,
                kind: &'static str,
                range: Range,
                parent: Option<usize>,
                ty: Option<String>| {
        out.push(OutlineItem {
            name,
            kind,
            ty,
            function: false,
            range,
            full_range: range,
            body_error: false,
            parent,
        });
        out.len() - 1
    };
    for decl in &file.module.decls {
        match decl {
            Decl::Data {
                name,
                ctors,
                record,
                interface,
                ..
            } => {
                let kind = if *interface {
                    "interface"
                } else if *record {
                    "record"
                } else {
                    "data"
                };
                let full = format!("{prefix}{}", name.text);
                let owner = item(&mut out, full, kind, name_range(name), None, None);
                for ctor in ctors {
                    if *record {
                        for binder in &ctor.fields {
                            let field = &binder.name;
                            let full = format!("{prefix}{}.{}", name.text, field.text);
                            item(
                                &mut out,
                                full,
                                "field",
                                name_range(field),
                                Some(owner),
                                None,
                            );
                        }
                    } else {
                        let full = format!("{prefix}{}", ctor.name.text);
                        item(
                            &mut out,
                            full,
                            "ctor",
                            name_range(&ctor.name),
                            Some(owner),
                            None,
                        );
                    }
                }
            }
            Decl::Signature {
                name,
                theorem,
                instance,
                synonym,
                syntax_error,
                span,
                ..
            } => {
                let kind = if *theorem {
                    "theorem"
                } else if *instance {
                    "instance"
                } else if *synonym {
                    "data"
                } else {
                    "def"
                };
                let full = format!("{prefix}{}", name.text);
                let ty = (!*synonym)
                    .then(|| written_signature(text, name, *span))
                    .flatten();
                let owner = item(&mut out, full, kind, name_range(name), None, ty);
                // Its range is extended to the declaration's end below.
                out[owner].body_error = syntax_error.is_some();
            }
            Decl::Ability { name, ops, .. } => {
                let full = format!("{prefix}{}", name.text);
                let owner = item(&mut out, full, "ability", name_range(name), None, None);
                for (op, _) in ops {
                    let full = format!("{prefix}{}.{}", name.text, op.text);
                    item(&mut out, full, "op", name_range(op), Some(owner), None);
                }
            }
            Decl::Test { name, span, .. } => {
                let range = lines.range(span.start as usize, span.end as usize);
                item(
                    &mut out,
                    format!("{prefix}{name}"),
                    "test",
                    range,
                    None,
                    None,
                );
            }
            Decl::Rules { name, .. } => {
                let full = format!("{prefix}{}", name.text);
                item(&mut out, full, "rules", name_range(name), None, None);
            }
            Decl::Equation { .. } => {}
        }
    }
    if out.iter().any(|item| item.body_error) {
        let starts = declaration_starts(text);
        for item in &mut out {
            if item.body_error {
                extend_failed_outline(text, &starts, item);
            }
        }
    }
    out
}

/// Wall-clock totals per phase of a project check (SW-3113), read by the
/// playground's stats (`phases::take`). Bounded: the native language server
/// never calls `take`, so only the slowest steps and the first failing ones
/// are kept between calls.
pub mod phases {
    use std::collections::BTreeMap;
    use std::sync::Mutex;
    use std::time::Duration;

    /// How many of the slowest steps are kept, and of the failing ones.
    const KEEP: usize = 12;
    const KEEP_FAILED: usize = 40;

    struct State {
        totals: BTreeMap<&'static str, (u64, f64)>,
        count: u64,
        ms: f64,
        /// The namespace being checked, for a crash's report.
        current: String,
        slowest: Vec<(String, f64)>,
        deepest: Vec<(String, usize)>,
        failed: Vec<String>,
    }
    static STATE: Mutex<State> = Mutex::new(State {
        totals: BTreeMap::new(),
        count: 0,
        ms: 0.0,
        current: String::new(),
        slowest: Vec::new(),
        deepest: Vec::new(),
        failed: Vec::new(),
    });

    /// The namespace a step is about to check.
    pub fn begin(name: &str) {
        let mut s = STATE.lock().unwrap_or_else(|e| e.into_inner());
        s.current.clear();
        s.current.push_str(name);
    }

    /// The step that began has ended: nothing is being checked, so a crash's
    /// report doesn't blame the last namespace for work that wasn't its own.
    pub fn end() {
        STATE
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .current
            .clear();
    }

    /// The namespace being checked: after a crash, the one that crashed,
    /// or empty if the crash wasn't in a step.
    pub fn current() -> String {
        STATE
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .current
            .clone()
    }

    pub fn add(phase: &'static str, d: Duration) {
        let mut s = STATE.lock().unwrap_or_else(|e| e.into_inner());
        let e = s.totals.entry(phase).or_default();
        e.0 += 1;
        e.1 += d.as_secs_f64() * 1000.0;
    }

    /// A step that took `d` and reached `stack` bytes of stack (0 unless
    /// built with `STITCHWORT_STACK_PROBE`); `failed` if it reported an error.
    pub fn step(name: &str, failed: bool, stack: usize, d: Duration) {
        let mut s = STATE.lock().unwrap_or_else(|e| e.into_inner());
        let ms = d.as_secs_f64() * 1000.0;
        s.count += 1;
        s.ms += ms;
        if failed && s.failed.len() < KEEP_FAILED {
            s.failed.push(name.to_string());
        }
        if s.slowest.len() < KEEP || s.slowest.last().is_some_and(|l| l.1 < ms) {
            s.slowest.push((name.to_string(), ms));
            s.slowest.sort_by(|a, b| b.1.total_cmp(&a.1));
            s.slowest.truncate(KEEP);
        }
        if stack > 0 && (s.deepest.len() < KEEP || s.deepest.last().is_some_and(|l| l.1 < stack)) {
            s.deepest.push((name.to_string(), stack));
            s.deepest.sort_by_key(|d| std::cmp::Reverse(d.1));
            s.deepest.truncate(KEEP);
        }
    }

    /// The totals since the last call, as JSON: `{"steps": n, "stepsMs",
    /// "totals": {phase: [count, ms]}, "top": [[name, ms]], "failed": [name]}`
    /// (the slowest steps first).
    pub fn take() -> String {
        let mut s = STATE.lock().unwrap_or_else(|e| e.into_inner());
        let totals = std::mem::take(&mut s.totals);
        let slowest = std::mem::take(&mut s.slowest);
        let failed = std::mem::take(&mut s.failed);
        let deepest = std::mem::take(&mut s.deepest);
        let (n, all) = (std::mem::take(&mut s.count), std::mem::take(&mut s.ms));
        let quote = |k: &str| {
            k.replace('\\', "\\\\")
                .replace('"', "\\\"")
                .replace('\n', " ")
        };
        let totals: Vec<String> = totals
            .iter()
            .map(|(k, (c, ms))| format!("\"{k}\":[{c},{ms:.1}]"))
            .collect();
        let top: Vec<String> = slowest
            .iter()
            .map(|(k, ms)| format!("[\"{}\",{ms:.1}]", quote(k)))
            .collect();
        let failed: Vec<String> = failed.iter().map(|k| format!("\"{}\"", quote(k))).collect();
        let deepest: Vec<String> = deepest
            .iter()
            .map(|(k, b)| format!("[\"{}\",{}]", quote(k), b / 1024))
            .collect();
        format!(
            "{{\"steps\":{n},\"stepsMs\":{all:.1},\"totals\":{{{}}},\"top\":[{}],\"failed\":[{}],\"deepestKiB\":[{}]}}",
            totals.join(","),
            top.join(","),
            failed.join(","),
            deepest.join(",")
        )
    }
}

#[cfg(test)]
mod written_signature_tests {
    use super::outline_of_text;

    /// A default value's `:=` is inside brackets; only the one outside them
    /// starts the body (SW-1606).
    #[test]
    fn a_default_value_does_not_end_the_signature() {
        let outline = outline_of_text("def f (n: Nat := 1): Nat := n\n", 64 << 20);
        let f = outline.iter().find(|i| i.name == "Main.f").expect("f");
        assert_eq!(f.ty.as_deref(), Some("(n: Nat := 1): Nat"));
    }
}
