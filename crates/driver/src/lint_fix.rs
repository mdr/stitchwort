//! Applying lints' fixes in bulk, `stitchwort lint --fix`
//! (docs/proposals/lint.md §3): each fix is tried on the checked project
//! ([`LiveProject::trial`]) with the promise its lint's class makes, and
//! kept only if the trial finds nothing.
//!
//! The classes are tried one after another, the safest first, each on the
//! project as the classes before it left it, so a fix is always computed
//! from the text it edits. Within a class every fix is tried at once; a
//! fix the trial blames for a problem (a new diagnostic in its declaration,
//! or its declaration's hash moving against the promise) is refused, with
//! the other fixes of its lint in that declaration, and the rest are tried
//! again, as `stitchwort sweep` does, up to [`MAX_ROUNDS`]. A problem no
//! fix accounts for is a bug in a lint and stops the run.
//!
//! Rules that hold for every class: a fix inside a theorem's statement is
//! applied only if it is same term (its trial keeps every hash, so the
//! statement means what it did) or `theorem-binders` (it keeps the
//! statement); the editor offers the others; a file `lint: exclude:` lists is
//! never touched; and after the edits only the declarations they touched
//! are formatted, each only if it was formatted before the fix, and so are
//! the imports if a fix changed them and they were formatted before; what
//! wasn't is left as the fix wrote it and reported, so a fix's diff is
//! about the fix and never reformats code it didn't mean to touch.

use std::collections::{BTreeMap, BTreeSet};

use stitchwort_elab::lint::{FixClass, Level, Lint};
use stitchwort_syntax::ast::Decl;
use stitchwort_syntax::{DEFAULT_STACK, SourceMap, Span, parse_module_within};

use crate::at::{offset_at, position_at};
use crate::fixes::{self, FixKind};
use crate::live::{LintFinding, LiveProject, Place, Problems, Promise, TrialOutcome};
use crate::rewind::Cancelled;

/// Rounds of trial and refusal per class before giving up.
pub const MAX_ROUNDS: usize = 12;

/// The classes in the order they are tried.
const CLASSES: [FixClass; 4] = [
    FixClass::SameTerm,
    FixClass::SameStatement,
    FixClass::Convertible,
    FixClass::ProvedEqual,
];

/// Which fixes to apply.
#[derive(Clone, Copy, Debug)]
pub enum Selection {
    /// `--fix`: those of lints at level `warning` or `error` whose class
    /// [`FixClass::fixed_unasked`].
    Unasked,
    /// `--fix=NAME`: every fix of this lint, at any level and of any class.
    Named(&'static str),
    /// `--fix=NAME,NAME…`: every fix of each of these lints. The fixes of
    /// all of them are found together each round; two whose edits overlap
    /// are not applied together (the first is, the other found again in the
    /// next round, in the text as it is then).
    Listed(&'static [&'static str]),
}

impl Selection {
    fn wants(self, lint: &str, class: FixClass, level: Level) -> bool {
        match self {
            Selection::Unasked => {
                class.fixed_unasked() && matches!(level, Level::Warning | Level::Error)
            }
            Selection::Named(name) => name == lint,
            Selection::Listed(names) => names.contains(&lint),
        }
    }
}

/// One fix to try: a lint's edits of one file.
#[derive(Clone, Debug)]
pub struct Candidate {
    /// The lint's name, `match-some`.
    pub lint: &'static str,
    pub class: FixClass,
    pub level: Level,
    /// The file, as the project names it.
    pub path: String,
    /// Where the lint fired, for a fix with no edits.
    pub at: crate::nav::Range,
    /// The edits, in the file's text as it is now; they don't overlap. None
    /// if the lint has a fix but not for this code (its text is laid out in
    /// a way the fix doesn't handle): the candidate is reported as skipped.
    pub edits: Vec<fixes::Edit>,
}

/// Finds the fixes the project has now. [`lint_candidates`] is the lints';
/// a test can bring its own.
pub type Finder<'a> = dyn Fn(&LiveProject) -> Vec<Candidate> + 'a;

/// A fix as reported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fixed {
    pub lint: &'static str,
    pub class: FixClass,
    pub path: String,
    /// The top-level declaration it is in, as named in its file.
    pub declaration: Option<String>,
    /// From 1, in the text the fix was found in.
    pub line: u32,
    /// From 1, in UTF-16 units, where the fix starts. It is the column the
    /// fix had in the text of the round that found it: unlike the line, it
    /// isn't mapped back through earlier rounds, so a fix on a line an
    /// earlier round rewrote may be a few columns off the original file's.
    pub column: u32,
    /// Why it was left out (refused or skipped); empty for an applied fix.
    pub reason: String,
}

/// What a run did.
#[derive(Debug, Default)]
pub struct Report {
    pub applied: Vec<Fixed>,
    /// Fixes a trial refused.
    pub refused: Vec<Fixed>,
    /// Fixes not tried: in a statement, or overlapping another fix.
    pub skipped: Vec<Fixed>,
    /// Problems no fix accounts for: a bug in a lint. The run stopped.
    pub leftover: Vec<String>,
    /// Trials run.
    pub rounds: usize,
    /// Per file, [`line_map`] of each kept round, so every line reported is
    /// against the file as the run found it, not the text a round left.
    history: BTreeMap<String, Vec<Vec<Option<usize>>>>,
    /// The edited files' texts before and after, by path.
    pub before: BTreeMap<String, String>,
    pub after: BTreeMap<String, String>,
    /// Files whose imports a fix changed but that were not formatted
    /// before it: left as the fix wrote them, so the diff is the fix's alone.
    pub header_unformatted: BTreeSet<String>,
    /// Declarations a fix changed that were not formatted before it,
    /// as (file, line before the run, name): left as the fix wrote them.
    pub unit_unformatted: BTreeSet<(String, u32, String)>,
}

impl Report {
    /// Whether every trial ended clean, so the texts in `after` can be
    /// written.
    pub fn clean(&self) -> bool {
        self.leftover.is_empty()
    }
}

/// Why the project can't be fixed at all.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FixError {
    /// The trial refused to run (the project doesn't check, a file doesn't
    /// parse): its messages.
    Refused(Vec<String>),
    Cancelled,
}

impl From<Cancelled> for FixError {
    fn from(_: Cancelled) -> Self {
        FixError::Cancelled
    }
}

/// The promise a class's trial holds its fixes to.
pub fn promise_of(class: FixClass) -> Promise {
    match class {
        FixClass::SameTerm | FixClass::None => Promise::SameMeaning {
            renames: BTreeMap::new(),
        },
        FixClass::SameStatement => Promise::ProofsOnly {
            renames: BTreeMap::new(),
        },
        FixClass::Convertible => Promise::Convertible {
            renames: BTreeMap::new(),
        },
        FixClass::ProvedEqual => Promise::NoNewDiagnostics,
    }
}

/// The lints' fixes in the project now, in the files `files` allows.
pub fn lint_candidates(live: &LiveProject, files: &dyn Fn(&str) -> bool) -> Vec<Candidate> {
    candidates_from(
        live.lint_findings(),
        &|path| live.text(path).map(str::to_string),
        files,
    )
}

/// The hint-level lints that have a fix and that a bare `--fix` leaves
/// alone, in the files `files` allows: each lint's name with how many places
/// it was found in.
pub fn hints_left(
    live: &LiveProject,
    files: &dyn Fn(&str) -> bool,
) -> BTreeMap<&'static str, usize> {
    let mut seen = BTreeSet::new();
    let mut out = BTreeMap::new();
    for finding in live.lint_findings() {
        if finding.level == Level::Hint
            && finding.lint.class != FixClass::None
            && files(&finding.path)
            && seen.insert((finding.lint.name, finding.path, finding.range))
        {
            *out.entry(finding.lint.name).or_insert(0) += 1;
        }
    }
    out
}

/// The fixes of `findings`, in the files `files` allows, `text` giving each
/// file's text.
pub fn candidates_from(
    findings: Vec<LintFinding>,
    text: &dyn Fn(&str) -> Option<String>,
    files: &dyn Fn(&str) -> bool,
) -> Vec<Candidate> {
    let mut out = Vec::new();
    for finding in findings {
        if !files(&finding.path) || finding.lint.class == FixClass::None {
            continue;
        }
        let Some(text) = text(&finding.path) else {
            continue;
        };
        let fix = fixes::fixes_for(
            &text,
            finding.lint.code,
            finding.range,
            &[],
            None,
            finding.data.as_deref(),
        )
        .into_iter()
        .find(|f| f.kind == FixKind::Lint);
        out.push(Candidate {
            lint: finding.lint.name,
            class: fixes::fix_class(finding.lint.code, &text, finding.range)
                .unwrap_or(finding.lint.class),
            level: finding.level,
            path: finding.path,
            at: finding.range,
            edits: fix.map(|f| f.edits).unwrap_or_default(),
        });
    }
    out
}

/// Applies the lints' fixes that `selection` picks to the files `files`
/// allows, as the module says. The project must be checked; it is left
/// checked with the applied fixes, and the texts to write are the report's
/// `after` (when it is [`Report::clean`]).
pub fn fix(
    live: &mut LiveProject,
    selection: Selection,
    files: &dyn Fn(&str) -> bool,
) -> Result<Report, FixError> {
    fix_with(live, selection, &|live: &LiveProject| {
        lint_candidates(live, files)
    })
}

/// [`fix`] with the fixes `find` finds.
pub fn fix_with(
    live: &mut LiveProject,
    selection: Selection,
    find: &Finder,
) -> Result<Report, FixError> {
    fix_host(live, selection, find)
}

/// Where fixes are tried: a checked project ([`LiveProject`]), or the
/// library (`stitchwort lint --std --fix`), whose trial checks an edited
/// copy and compares declaration hashes.
pub trait FixHost {
    /// What [`Self::attempt`] leaves to keep or undo.
    type Attempt;

    /// The text of the file at `path`, as it is now.
    fn text(&self, path: &str) -> Option<String>;

    /// Whether the file is never touched (`lint: exclude:`).
    fn excluded(&self, path: &str) -> bool;

    /// Why this host's trial can't judge the fixes of `class`, if it can't:
    /// they are reported as skipped, not tried.
    fn convertible_reason(&self) -> &'static str {
        "its new term isn't convertible with the old"
    }

    fn unjudged(&self, _class: FixClass, _path: &str) -> Option<&'static str> {
        None
    }

    /// Replaces the texts of the files `(path, new text)` and checks them
    /// against the promise of `class`.
    fn attempt(
        &mut self,
        files: &[(String, String)],
        class: FixClass,
    ) -> Result<(Problems, Self::Attempt), FixError>;

    /// Tells whoever waits what the run is doing (a long run over the
    /// library shows nothing otherwise); by default nothing.
    fn progress(&self, _message: &str) {}

    /// The declarations (written as the files do) that `declaration`
    /// mentions, as they were before the trial's edits. Where it is known,
    /// a library that no longer loads at a declaration no fix is in is
    /// blamed on the one fix among those it reaches, without halving.
    fn uses(&self, _declaration: &str) -> Vec<String> {
        Vec::new()
    }

    /// The name [`Self::uses`] knows the declaration `declaration` of the
    /// file at `path` by. Where names are unique as the files write them (the
    /// library), the same name.
    fn qualified(&self, _path: &str, declaration: &str) -> String {
        declaration.to_string()
    }

    /// Keeps the edits of an attempt that found no problem.
    fn keep(&mut self, attempt: Self::Attempt);

    /// Told after [`Self::keep`] which files (path, whole new text) the kept
    /// attempt changed, so a host can save them at once: by default nothing.
    /// Each kept attempt was checked on top of the ones before it, so the
    /// texts it names are a state that checked; written in order, whatever
    /// is on disk when a run stops is the last one kept.
    fn kept_files(&mut self, _files: &[(String, String)]) -> Result<(), FixError> {
        Ok(())
    }

    /// Puts the texts from before an attempt back.
    fn restore(&mut self, attempt: Self::Attempt) -> Result<(), FixError>;
}

impl FixHost for LiveProject {
    type Attempt = crate::live::Trial;

    fn text(&self, path: &str) -> Option<String> {
        LiveProject::text(self, path).map(str::to_string)
    }

    fn excluded(&self, path: &str) -> bool {
        self.lint_excluded(path)
    }

    fn attempt(
        &mut self,
        files: &[(String, String)],
        class: FixClass,
    ) -> Result<(Problems, Self::Attempt), FixError> {
        let edits: Vec<crate::live::Edit> = files
            .iter()
            .map(|(path, new)| {
                let old = LiveProject::text(self, path).expect("an edited file is in the project");
                whole_file(path, old, new)
            })
            .collect();
        match self.trial(&edits, &promise_of(class))? {
            TrialOutcome::Checked(trial) => Ok((trial.problems.clone(), trial)),
            TrialOutcome::Refused(refusals) => {
                let doing = format!("fixing the {} lints", class.name());
                Err(FixError::Refused(
                    refusals.iter().map(|r| r.describe(&doing)).collect(),
                ))
            }
        }
    }

    fn qualified(&self, path: &str, declaration: &str) -> String {
        match self.namespace_of(path) {
            Some(namespace) if !namespace.is_empty() => format!("{namespace}.{declaration}"),
            _ => declaration.to_string(),
        }
    }

    fn uses(&self, declaration: &str) -> Vec<String> {
        self.declaration_uses()
            .get(declaration)
            .cloned()
            .unwrap_or_default()
    }

    fn keep(&mut self, attempt: Self::Attempt) {
        LiveProject::keep(self, attempt);
    }

    fn restore(&mut self, attempt: Self::Attempt) -> Result<(), FixError> {
        Ok(LiveProject::restore(self, attempt)?)
    }
}

/// [`fix_with`], saving each kept round's files as it goes: `save` is given
/// the (path, whole new text) of every file a kept trial changed (a dry run's
/// does nothing), and progress goes to stderr. A run that stops partway (interrupted, or
/// stopped by a problem no fix accounts for) leaves what it had kept.
pub fn fix_saving(
    live: &mut LiveProject,
    selection: Selection,
    find: &Finder,
    save: &mut dyn FnMut(&str, &str) -> Result<(), String>,
) -> Result<Report, FixError> {
    let mut host = Saving { live, save };
    fix_host(&mut host, selection, &|host: &Saving| find(&*host.live))
}

/// A [`LiveProject`] host that saves what each kept trial changed.
struct Saving<'a> {
    live: &'a mut LiveProject,
    save: &'a mut dyn FnMut(&str, &str) -> Result<(), String>,
}

impl FixHost for Saving<'_> {
    type Attempt = crate::live::Trial;

    fn text(&self, path: &str) -> Option<String> {
        FixHost::text(&*self.live, path)
    }

    fn excluded(&self, path: &str) -> bool {
        FixHost::excluded(&*self.live, path)
    }

    fn attempt(
        &mut self,
        files: &[(String, String)],
        class: FixClass,
    ) -> Result<(Problems, Self::Attempt), FixError> {
        self.live.attempt(files, class)
    }

    fn progress(&self, message: &str) {
        eprintln!("{message}");
    }

    fn qualified(&self, path: &str, declaration: &str) -> String {
        FixHost::qualified(&*self.live, path, declaration)
    }

    fn uses(&self, declaration: &str) -> Vec<String> {
        FixHost::uses(&*self.live, declaration)
    }

    fn keep(&mut self, attempt: Self::Attempt) {
        FixHost::keep(&mut *self.live, attempt);
    }

    fn kept_files(&mut self, files: &[(String, String)]) -> Result<(), FixError> {
        for (path, text) in files {
            (self.save)(path, text).map_err(|e| FixError::Refused(vec![e]))?;
        }
        Ok(())
    }

    fn restore(&mut self, attempt: Self::Attempt) -> Result<(), FixError> {
        FixHost::restore(&mut *self.live, attempt)
    }
}

/// [`fix_with`] on any host.
pub fn fix_host<H: FixHost>(
    host: &mut H,
    selection: Selection,
    find: &dyn Fn(&H) -> Vec<Candidate>,
) -> Result<Report, FixError> {
    let mut report = Report::default();
    let mut raised = BTreeSet::new();
    for class in CLASSES {
        fix_class(host, selection, class, find, &mut raised, &mut report)?;
        if !report.clean() {
            break;
        }
    }
    report
        .before
        .retain(|path, text| host.text(path).is_some_and(|now| now != *text));
    for path in report.before.keys() {
        if let Some(now) = host.text(path) {
            report.after.insert(path.clone(), now);
        }
    }
    Ok(report)
}

/// Where a fix is: its declaration and line, and whether it is in a
/// theorem's statement.
struct Located {
    declaration: Option<String>,
    line: u32,
    column: u32,
    in_statement: bool,
    /// The top-level declaration's index, for formatting.
    unit: Option<usize>,
    start: usize,
    end: usize,
}

/// A declaration of a file: its signature and equations together, as
/// the byte span they cover and its name.
struct Unit {
    name: Option<String>,
    span: (usize, usize),
    /// The spans of the theorem statements in it.
    statements: Vec<(usize, usize)>,
}

/// The top-level declarations of `text`, in order, or none if it doesn't
/// parse.
fn units(text: &str) -> Option<Vec<Unit>> {
    let file = SourceMap::new().add("fix.sw", text);
    let module = parse_module_within(file, text, DEFAULT_STACK).ok()?;
    let mut out: Vec<Unit> = Vec::new();
    let range = |s: Span| (s.start as usize, s.end as usize);
    for decl in &module.decls {
        let (name, statement) = match decl {
            Decl::Signature {
                name, ty, theorem, ..
            } => (Some(name.text.clone()), theorem.then(|| range(ty.span()))),
            Decl::Equation { name, .. }
            | Decl::Data { name, .. }
            | Decl::Ability { name, .. }
            | Decl::Rules { name, .. } => (Some(name.text.clone()), None),
            Decl::Test { .. } => (None, None),
        };
        let span = range(decl.span());
        match out.last_mut() {
            // A definition's equations follow its signature.
            Some(last)
                if name.is_some() && last.name == name && matches!(decl, Decl::Equation { .. }) =>
            {
                last.span.1 = last.span.1.max(span.1);
            }
            _ => out.push(Unit {
                name,
                span,
                statements: Vec::new(),
            }),
        }
        if let (Some(s), Some(last)) = (statement, out.last_mut()) {
            last.statements.push(s);
        }
    }
    Some(out)
}

/// The names of the top-level declarations of `text` that have one, in
/// order; none if it doesn't parse.
pub fn declaration_names(text: &str) -> Vec<String> {
    units(text)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|u| u.name)
        .collect()
}

/// The top-level declaration of `text` that line `line` (from 0) is in.
pub fn declaration_at(text: &str, line: u32) -> Option<String> {
    let offset = offset_at(text, line, 0);
    units(text)?
        .into_iter()
        .rfind(|u| u.span.0 <= offset)
        .and_then(|u| u.name)
}

fn locate(units: Option<&[Unit]>, text: &str, c: &Candidate) -> Located {
    let ranges: Vec<crate::nav::Range> = if c.edits.is_empty() {
        vec![c.at]
    } else {
        c.edits.iter().map(|e| e.range).collect()
    };
    let start = ranges
        .iter()
        .map(|r| offset_at(text, r[0], r[1]))
        .min()
        .unwrap_or(0);
    let end = ranges
        .iter()
        .map(|r| offset_at(text, r[2], r[3]))
        .max()
        .unwrap_or(start);
    let found = units.and_then(|units| units.iter().enumerate().rfind(|(_, u)| u.span.0 <= start));
    let in_statement = found.is_some_and(|(_, u)| {
        u.statements
            .iter()
            .any(|&(from, to)| start < to && from < end.max(start + 1))
    });
    let (line, column) = position_at(text, start.min(text.len()));
    Located {
        declaration: found.and_then(|(_, u)| u.name.clone()),
        line: line + 1,
        column: column + 1,
        in_statement,
        unit: found.map(|(i, _)| i),
        start,
        end,
    }
}

/// A fix the trial refused, by what is refused with it: its lint in its
/// declaration of its file.
type Key = (String, &'static str, Option<String>);

/// Applies the fixes of `class` that `selection` picks, and those of the
/// findings `raised`: what a fix of an earlier class left behind, whose own
/// fix is made in the same run whether or not it was asked for.
fn fix_class<H: FixHost>(
    host: &mut H,
    selection: Selection,
    class: FixClass,
    find: &dyn Fn(&H) -> Vec<Candidate>,
    raised: &mut BTreeSet<Key>,
    report: &mut Report,
) -> Result<(), FixError> {
    let mut refused: BTreeSet<Key> = BTreeSet::new();
    // Fixes already reported as skipped, so a later round doesn't again.
    let mut skipped: BTreeSet<(String, u32, &'static str)> = BTreeSet::new();
    // Once a trial finds a problem no fix's declaration accounts for (a
    // proof about a declaration that a proved-equal fix changed, say), the
    // fixes are tried in smaller groups, halving the group each time, down
    // to one, so the problem has a fix to blame without a round per fix.
    let mut limit = usize::MAX;
    // The halvings still allowed for the group the library's error cascade
    // blamed together: set when one starts (see `bisect_budget`), spent one
    // per halving, and dropped when a group that was all that was left passes.
    let mut halvings_left: Option<usize> = None;
    let mut rounds = 0;
    loop {
        rounds += 1;
        if (rounds > MAX_ROUNDS && limit == usize::MAX) || rounds > 50 * MAX_ROUNDS {
            report.leftover.push(format!(
                "the {} fixes didn't settle in {MAX_ROUNDS} rounds",
                class.name()
            ));
            return Ok(());
        }
        let mut by_file: BTreeMap<String, Vec<(Candidate, Located)>> = BTreeMap::new();
        let mut layouts: BTreeMap<String, Option<Vec<Unit>>> = BTreeMap::new();
        for c in find(host) {
            let wanted = selection.wants(c.lint, c.class, c.level);
            if c.class != class || !(wanted || raised.iter().any(|(_, lint, _)| *lint == c.lint)) {
                continue;
            }
            if host.excluded(&c.path) {
                continue;
            }
            let Some(text) = host.text(&c.path) else {
                continue;
            };
            let layout = layouts
                .entry(c.path.clone())
                .or_insert_with(|| units(&text));
            let at = locate(layout.as_deref(), &text, &c);
            let key = (c.path.clone(), c.lint, at.declaration.clone());
            if !wanted && !raised.contains(&key) {
                continue;
            }
            if let Some(why) = host.unjudged(class, &c.path) {
                if skipped.insert((c.path.clone(), at.line, c.lint)) {
                    report.skipped.push(fixed(&c, &at, why, &report.history));
                }
                continue;
            }
            if c.edits.is_empty() {
                if skipped.insert((c.path.clone(), at.line, c.lint)) {
                    report.skipped.push(fixed(
                        &c,
                        &at,
                        "the lint has no fix for the code written here: the editor offers none either",
                        &report.history,
                    ));
                }
                continue;
            }
            if refused.contains(&key) {
                if skipped.insert((c.path.clone(), at.line, c.lint)) {
                    report.refused.push(fixed(
                        &c,
                        &at,
                        "refused with the other fixes of its lint in this declaration",
                        &report.history,
                    ));
                }
                continue;
            }
            // A same-term fix only respells the statement: the trial refuses
            // it if any hash moves. Moving `∀` before the colon rewrites the
            // spelling and keeps the statement itself (the class's promise).
            // Convertible and proved-equal fixes can change what callers see.
            if at.in_statement && c.class != FixClass::SameTerm && c.lint != "theorem-binders" {
                if skipped.insert((c.path.clone(), at.line, c.lint)) {
                    report.skipped.push(fixed(
                        &c,
                        &at,
                        "it is in a theorem's statement: the editor offers it",
                        &report.history,
                    ));
                }
                continue;
            }
            // A fix whose text wouldn't parse is a bug in the fix, and a
            // library trial can't blame it: it is left out and reported.
            if layout.is_some() && !edited_text_parses(&text, &c) {
                if skipped.insert((c.path.clone(), at.line, c.lint)) {
                    report.skipped.push(fixed(
                        &c,
                        &at,
                        "the text the fix would write doesn't parse: not applied (a bug in the fix)",
                        &report.history,
                    ));
                }
                continue;
            }
            by_file.entry(c.path.clone()).or_default().push((c, at));
        }
        // Of overlapping fixes the first is tried; the others are found
        // again in the text it leaves, in the next round.
        let mut tried: Vec<(Candidate, Located)> = Vec::new();
        let mut edits = Vec::new();
        let mut olds: BTreeMap<String, String> = BTreeMap::new();
        let mut header_unformatted: BTreeSet<String> = BTreeSet::new();
        let mut unit_unformatted: Vec<(String, u32, String)> = Vec::new();
        for (path, mut found) in by_file {
            if tried.len() >= limit {
                break;
            }
            found.sort_by_key(|(_, at)| (at.start, at.end));
            let mut kept: Vec<(Candidate, Located)> = Vec::new();
            for (c, at) in found {
                if kept.last().is_some_and(|(_, last)| at.start < last.end) {
                    continue;
                }
                kept.push((c, at));
            }
            kept.truncate(limit - tried.len());
            let text = host.text(&path).expect("found in it");
            let mut left = Left::default();
            let Some(new) = apply(&text, &kept, layouts[&path].as_deref(), &mut left) else {
                continue;
            };
            let header_left = left.header;
            if new == text {
                continue;
            }
            report
                .before
                .entry(path.clone())
                .or_insert_with(|| text.clone());
            olds.insert(path.clone(), text);
            if header_left {
                header_unformatted.insert(path.clone());
            }
            for (line, name) in left.units {
                unit_unformatted.push((path.clone(), line, name));
            }
            edits.push((path.clone(), new));
            tried.extend(kept);
        }
        if edits.is_empty() {
            return Ok(());
        }
        report.rounds += 1;
        host.progress(&format!(
            "{} fixes, round {}: trying {} fixes in {} files",
            class.name(),
            report.rounds,
            tried.len(),
            edits.len()
        ));
        let started = std::time::Instant::now();
        let (mut problems, attempt) = host.attempt(&edits, class)?;
        let raises = take_fixed_later(&mut problems, &tried, class);
        host.progress(&format!(
            "  {} ({:.1} s)",
            if problems.is_empty() {
                "kept".to_string()
            } else {
                format!("refused: {} problems", problems.len())
            },
            started.elapsed().as_secs_f64()
        ));
        if problems.is_empty() {
            if tried.len() < limit {
                halvings_left = None;
            }
            // The group that got through was found by halving: the fixes
            // left have probably no problem of their own, so the next group
            // is twice as large (until it is all of them), not one trial
            // per fix.
            if limit != usize::MAX {
                limit = limit.saturating_mul(2);
            }
            host.keep(attempt);
            raised.extend(raises);
            host.kept_files(&edits)?;
            report.header_unformatted.extend(header_unformatted);
            for (path, line, name) in unit_unformatted {
                let line = original_line(report.history.get(&path), line);
                report.unit_unformatted.insert((path, line, name));
            }
            for (c, at) in &tried {
                report.applied.push(fixed(c, at, "", &report.history));
            }
            for (path, new) in &edits {
                if let Some(old) = olds.get(path) {
                    report
                        .history
                        .entry(path.clone())
                        .or_default()
                        .push(line_map(old, new));
                }
            }
            // Fixes that overlapped these are found in the new text.
            continue;
        }
        host.restore(attempt)?;
        let doing = format!("fixing the {} lints", class.name());
        let mut blamed = blame(&problems, &tried, class, host.convertible_reason());
        // A library that doesn't load reports every declaration that
        // depends on the broken one, so several fixes blamed together may
        // be innocent: halve the group to find the bad ones, within a bound.
        if blamed.len() > 1 && problems.diagnostics.iter().any(|d| d.code == "E-STD") {
            let left =
                halvings_left.get_or_insert_with(|| bisect_budget(tried.len(), blamed.len()));
            if *left > 0 {
                *left -= 1;
                limit = (tried.len() / 2).max(1);
                continue;
            }
        }
        if blamed.is_empty() {
            blamed = blame_by_uses(host, &problems, &tried, &doing);
        }
        if blamed.is_empty() {
            // A same-term or same-statement fix changes nothing outside
            // its own declaration: a problem elsewhere is a bug in a lint.
            // A library that no longer loads (`E-STD`) can be broken by any
            // fix, since its files use each other: it is not a bug in a lint.
            // An import is in no declaration, and every declaration of its
            // file may need it, so a problem anywhere may be its fix's.
            let elsewhere_allowed = !class.needs_no_trial()
                || !problems.loads.is_empty()
                || problems.diagnostics.iter().any(|d| d.code == "E-STD")
                || tried.iter().any(|(c, _)| c.lint == "unused-import");
            match tried.len() {
                1 if elsewhere_allowed => {
                    let reason = problems.describe(&doing).join("; ");
                    blamed.push((0, reason));
                }
                n if n > 1 && elsewhere_allowed => {
                    limit = n / 2;
                    continue;
                }
                _ => {
                    report.leftover = problems.describe(&doing);
                    return Ok(());
                }
            }
        }
        for (index, reason) in blamed {
            let (c, at) = &tried[index];
            skipped.insert((c.path.clone(), at.line, c.lint));
            if refused.insert((c.path.clone(), c.lint, at.declaration.clone())) {
                report.refused.push(fixed(c, at, &reason, &report.history));
            }
        }
    }
}

/// Takes out of `problems` each finding, in a declaration that `tried` fixed,
/// of a lint whose own fix a later class of the run makes and which keeps the
/// statement: moving a `∀` before the colon, once `forall-arrow` has written
/// it at the start of a theorem's statement.
fn take_fixed_later(
    problems: &mut Problems,
    tried: &[(Candidate, Located)],
    class: FixClass,
) -> Vec<Key> {
    let order = |class: FixClass| CLASSES.iter().position(|c| *c == class);
    let mut later = Vec::new();
    problems.diagnostics.retain(|d| {
        let Some(lint) = stitchwort_elab::lint::by_code(d.code) else {
            return true;
        };
        let fixed =
            (tried.iter()).any(|(c, at)| c.path == d.path && at.declaration == d.declaration);
        let taken = fixed
            && d.declaration.is_some()
            && lint.class == FixClass::SameStatement
            && order(class) < order(lint.class);
        if taken {
            later.push((d.path.clone(), lint.name, d.declaration.clone()));
        }
        !taken
    });
    later
}

/// How many extra halving trials to spend on `blamed` of `tried` fixes
/// blamed together: two per level of the halving for each fix that may be bad
/// (at most `blamed` are), and a few more. Past it the blamed are all refused.
fn bisect_budget(tried: usize, blamed: usize) -> usize {
    let levels = (usize::BITS - tried.saturating_sub(1).leading_zeros()) as usize;
    2 * levels * blamed + 8
}

fn fixed(
    c: &Candidate,
    at: &Located,
    reason: &str,
    history: &BTreeMap<String, Vec<Vec<Option<usize>>>>,
) -> Fixed {
    Fixed {
        lint: c.lint,
        class: c.class,
        path: c.path.clone(),
        declaration: at.declaration.clone(),
        line: original_line(history.get(&c.path), at.line),
        column: at.column,
        reason: reason.to_string(),
    }
}

/// Where each line of a text is in the text before: `None` for a line the
/// change wrote, by the longest common subsequence of lines.
fn line_map(before: &str, after: &str) -> Vec<Option<usize>> {
    let old: Vec<&str> = before.lines().collect();
    let new: Vec<&str> = after.lines().collect();
    let (n, m) = (old.len(), new.len());
    let mut table = vec![vec![0u32; m + 1]; n + 1];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            table[i][j] = if old[i] == new[j] {
                table[i + 1][j + 1] + 1
            } else {
                table[i + 1][j].max(table[i][j + 1])
            };
        }
    }
    let mut map = vec![None; m];
    let (mut i, mut j) = (0, 0);
    while i < n && j < m {
        if old[i] == new[j] {
            map[j] = Some(i);
            i += 1;
            j += 1;
        } else if table[i + 1][j] >= table[i][j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    map
}

/// `line` (from 1) of a file's text after the kept rounds `maps` ([`line_map`]
/// of each, in order), as it is in the file as the run found it. A line a
/// round wrote is put at the nearest line before it that it kept.
fn original_line(maps: Option<&Vec<Vec<Option<usize>>>>, line: u32) -> u32 {
    let mut at = line.saturating_sub(1) as usize;
    for map in maps.into_iter().flatten().rev() {
        let Some(last) = map.len().checked_sub(1) else {
            return 1;
        };
        at = (0..=at.min(last)).rev().find_map(|k| map[k]).unwrap_or(0);
    }
    at as u32 + 1
}

/// The fixes among `tried` that `problems` lead back to, by index, each
/// with why: a new diagnostic in a fixed declaration, or a fixed
/// declaration whose meaning changed against the promise. A changed
/// declaration that only uses another changed one is not blamed on its
/// own fixes: it may have moved because of the other.
fn blame(
    problems: &Problems,
    tried: &[(Candidate, Located)],
    class: FixClass,
    convertible_reason: &str,
) -> Vec<(usize, String)> {
    let mut out: BTreeMap<usize, String> = BTreeMap::new();
    let in_declaration = |path: &str, name: &str| -> Vec<usize> {
        tried
            .iter()
            .enumerate()
            .filter(|(_, (c, at))| {
                c.path == path
                    && at.declaration.as_deref().is_some_and(|d| {
                        d == name
                            || name
                                .strip_prefix(d)
                                .is_some_and(|rest| rest.starts_with('.'))
                    })
            })
            .map(|(i, _)| i)
            .collect()
    };
    for d in &problems.diagnostics {
        let Some(name) = &d.declaration else { continue };
        for i in in_declaration(&d.path, name) {
            out.entry(i)
                .or_insert_with(|| format!("it would cause {}: {}", d.code, d.message));
        }
    }
    for c in &problems.changed {
        if c.uses.is_some() {
            continue;
        }
        let Some(path) = &c.path else { continue };
        let what = match class {
            _ if c.undecided => "it ran out of steps: it can't be told whether it means the same",
            FixClass::Convertible => convertible_reason,
            _ => "it would change what the declaration means",
        };
        for i in in_declaration(path, &c.name) {
            out.entry(i).or_insert_with(|| what.to_string());
        }
    }
    // Which of several fixes in a file made it load more isn't known: they
    // are halved.
    for l in &problems.loads {
        let mut inside = (tried.iter().enumerate()).filter(|(_, (c, _))| c.path == l.path);
        if let (Some((only, _)), None) = (inside.next(), inside.next()) {
            out.entry(only)
                .or_insert_with(|| format!("it {}", l.describe()));
        }
    }
    out.into_iter().collect()
}

/// The one fix among `tried` that a library error at a declaration leads
/// back to through what declarations mention, if there is exactly one:
/// only a fix in the declaration, or in one it mentions, can have broken it.
/// With several, nothing is blamed (the batch is halved).
fn blame_by_uses<H: FixHost>(
    host: &H,
    problems: &Problems,
    tried: &[(Candidate, Located)],
    doing: &str,
) -> Vec<(usize, String)> {
    // A fix outside any declaration (an import) can break any of them.
    if tried.iter().any(|(_, at)| at.declaration.is_none()) {
        return Vec::new();
    }
    let mut reached: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<String> = problems
        .diagnostics
        .iter()
        .filter_map(|d| Some(host.qualified(&d.path, d.declaration.as_deref()?)))
        .collect();
    while let Some(name) = todo.pop() {
        if reached.insert(name.clone()) {
            todo.extend(host.uses(&name));
        }
    }
    let suspects: Vec<usize> = tried
        .iter()
        .enumerate()
        .filter(|(_, (c, at))| {
            at.declaration.as_deref().is_some_and(|d| {
                let d = host.qualified(&c.path, d);
                reached.iter().any(|n| {
                    *n == d || n.strip_prefix(&d).is_some_and(|rest| rest.starts_with('.'))
                })
            })
        })
        .map(|(i, _)| i)
        .collect();
    // None leads back where the problem isn't a declaration's failing: a file
    // would load another, whose declarations are then new, say.
    if !suspects.is_empty() {
        host.progress(&format!(
            "  {} of {} fixes are in or reachable from the failing declarations",
            suspects.len(),
            tried.len()
        ));
    }
    match suspects[..] {
        [only] => vec![(only, problems.describe(doing).join("; "))],
        _ => Vec::new(),
    }
}

/// Whether `text` still parses with the edits of `c` applied.
fn edited_text_parses(text: &str, c: &Candidate) -> bool {
    let mut edits: Vec<(usize, usize, &str)> = c
        .edits
        .iter()
        .map(|e| {
            (
                offset_at(text, e.range[0], e.range[1]),
                offset_at(text, e.range[2], e.range[3]),
                e.new_text.as_str(),
            )
        })
        .collect();
    edits.sort_by_key(|&(start, end, _)| (start, end));
    if edits
        .iter()
        .any(|&(start, end, _)| end < start || end > text.len())
    {
        return false;
    }
    let mut out = text.to_string();
    for (start, end, new) in edits.into_iter().rev() {
        out.replace_range(start..end, new);
    }
    let file = SourceMap::new().add("fix.sw", &out);
    parse_module_within(file, &out, DEFAULT_STACK).is_ok()
}

/// What a fix touched but `apply` left unformatted because it wasn't
/// formatted before.
#[derive(Default)]
struct Left {
    header: bool,
    /// (line in the text before, name) of each declaration.
    units: Vec<(u32, String)>,
}

/// `text` with the fixes `kept` applied, then the declarations they are
/// in formatted, each only if it was formatted before. `None` if an edit
/// doesn't fit the text.
fn apply(
    text: &str,
    kept: &[(Candidate, Located)],
    layout: Option<&[Unit]>,
    left: &mut Left,
) -> Option<String> {
    let mut edits: Vec<(usize, usize, &str)> = Vec::new();
    for (c, _) in kept {
        for e in &c.edits {
            let start = offset_at(text, e.range[0], e.range[1]);
            let end = offset_at(text, e.range[2], e.range[3]);
            if end < start || end > text.len() {
                return None;
            }
            edits.push((start, end, &e.new_text));
        }
    }
    edits.sort_by_key(|&(start, end, _)| (start, end));
    if edits.windows(2).any(|w| w[1].0 < w[0].1) {
        return None;
    }
    let mut out = text.to_string();
    for (start, end, new) in edits.into_iter().rev() {
        out.replace_range(start..end, new);
    }
    let mut touched: BTreeSet<usize> = kept.iter().filter_map(|(_, at)| at.unit).collect();
    if layout.is_some() {
        let formatted = formatted_units(text);
        let now = units(text);
        touched.retain(|&i| {
            if formatted.as_ref().is_some_and(|f| f.contains(&i)) {
                return true;
            }
            if let Some(u) = now.as_ref().and_then(|n| n.get(i)) {
                let line = text[..u.span.0].matches('\n').count() as u32 + 1;
                let name = u.name.clone().unwrap_or_else(|| "test".to_string());
                left.units.push((line, name));
            }
            false
        });
    }
    // A fix above the first declaration is in the imports: they are
    // formatted too, but only if they were before the fix, so the diff
    // stays about the fix.
    let header = kept.iter().any(|(_, at)| at.unit.is_none());
    let header_formatted = header && header_is_formatted(text);
    if header && !header_formatted {
        left.header = true;
    }
    Some(match layout {
        Some(layout) => format_parts(&out, layout.len(), &touched, header_formatted),
        None => out,
    })
}

/// The indices of the declarations of `text` that are as the formatter
/// writes them; none if it doesn't format or they don't line up.
fn formatted_units(text: &str) -> Option<BTreeSet<usize>> {
    let formatted = stitchwort_fmt::format(text).ok()?;
    let (now, tidy) = (units(text)?, units(&formatted)?);
    if now.len() != tidy.len() {
        return None;
    }
    Some(
        (0..now.len())
            .filter(|&i| {
                text[now[i].span.0..now[i].span.1] == formatted[tidy[i].span.0..tidy[i].span.1]
            })
            .collect(),
    )
}

/// Whether what `text` has before its first declaration (namespace and
/// imports, with their comments) is as the formatter writes it.
fn header_is_formatted(text: &str) -> bool {
    let Ok(formatted) = stitchwort_fmt::format(text) else {
        return false;
    };
    let (Some(now), Some(tidy)) = (units(text), units(&formatted)) else {
        return false;
    };
    match (now.first(), tidy.first()) {
        (Some(a), Some(b)) => text[..a.span.0] == formatted[..b.span.0],
        _ => false,
    }
}

/// `text` with its top-level declarations `touched` (by index) formatted,
/// and the rest as written. As it is if the formatter refuses the file or
/// the declarations don't line up with those of the text the indices were
/// taken from (`count` of them).
pub fn format_units(text: &str, count: usize, touched: &BTreeSet<usize>) -> String {
    format_parts(text, count, touched, false)
}

/// [`format_units`], and also what comes before the first declaration if
/// `header`.
fn format_parts(text: &str, count: usize, touched: &BTreeSet<usize>, header: bool) -> String {
    let Ok(formatted) = stitchwort_fmt::format(text) else {
        return text.to_string();
    };
    let (Some(now), Some(tidy)) = (units(text), units(&formatted)) else {
        return text.to_string();
    };
    if now.len() != count || tidy.len() != count {
        return text.to_string();
    }
    let mut out = text.to_string();
    for &i in touched.iter().rev() {
        let (from, to) = now[i].span;
        let (tidy_from, tidy_to) = tidy[i].span;
        out.replace_range(from..to, &formatted[tidy_from..tidy_to]);
    }
    if header && let (Some(a), Some(b)) = (now.first(), tidy.first()) {
        out.replace_range(..a.span.0, &formatted[..b.span.0]);
    }
    out
}

/// An edit replacing all of `old` with `new`.
pub fn whole_file(path: &str, old: &str, new: &str) -> crate::live::Edit {
    let lines = old.split('\n').count() as u32 - 1;
    let last = old.rsplit('\n').next().unwrap_or("");
    crate::live::Edit {
        place: Place::Program(path.to_string()),
        range: [0, 0, lines, last.encode_utf16().count() as u32],
        new_text: new.to_string(),
    }
}

/// The lints `--fix=NAME,NAME…` names, in the order written and each once,
/// or what's wrong with the first bad name.
pub fn named_list(list: &str) -> Result<Vec<&'static Lint>, String> {
    let mut out: Vec<&'static Lint> = Vec::new();
    for name in list.split(',') {
        let lint = named(name.trim())?;
        if !out.iter().any(|seen| seen.name == lint.name) {
            out.push(lint);
        }
    }
    Ok(out)
}

/// The lint `name` names, for `--fix=NAME`, or what's wrong with it. The code
/// that `lint` prints (`L-UNUSED-IMPORT`) names its lint too.
pub fn named(name: &str) -> Result<&'static Lint, String> {
    use stitchwort_elab::lint::{by_code, by_name};
    match by_name(name).or_else(|| by_code(name)) {
        Some(lint) if lint.class != FixClass::None => Ok(lint),
        Some(_) => Err(format!("`{name}` has no fix")),
        None => Err(match stitchwort_elab::lint::nearest(name) {
            Some(near) => format!("`{name}` isn't a lint: did you mean `{near}`?"),
            None => format!(
                "`{name}` isn't a lint; the lints are {}",
                stitchwort_elab::lint::names()
            ),
        }),
    }
}

/// The lines of `before` and `after` that differ, as a unified diff with
/// one hunk per run of changes and no context: for `--dry-run`.
pub fn diff(path: &str, before: &str, after: &str) -> String {
    let old: Vec<&str> = before.lines().collect();
    let new: Vec<&str> = after.lines().collect();
    let mut out = format!("--- {path}\n+++ {path}\n");
    // The longest common subsequence of lines, by dynamic programming:
    // files are small and only the edited ones are compared.
    let (n, m) = (old.len(), new.len());
    let mut table = vec![vec![0u32; m + 1]; n + 1];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            table[i][j] = if old[i] == new[j] {
                table[i + 1][j + 1] + 1
            } else {
                table[i + 1][j].max(table[i][j + 1])
            };
        }
    }
    let (mut i, mut j) = (0, 0);
    let mut hunk: Option<(usize, usize, Vec<String>)> = None;
    let flush = |hunk: &mut Option<(usize, usize, Vec<String>)>, out: &mut String| {
        if let Some((a, b, lines)) = hunk.take() {
            let removed = lines.iter().filter(|l| l.starts_with('-')).count();
            let added = lines.len() - removed;
            out.push_str(&format!("@@ -{},{removed} +{},{added} @@\n", a + 1, b + 1));
            for l in lines {
                out.push_str(&l);
                out.push('\n');
            }
        }
    };
    while i < n || j < m {
        if i < n && j < m && old[i] == new[j] {
            flush(&mut hunk, &mut out);
            i += 1;
            j += 1;
        } else if i < n && (j == m || table[i + 1][j] >= table[i][j + 1]) {
            hunk.get_or_insert_with(|| (i, j, Vec::new()))
                .2
                .push(format!("-{}", old[i]));
            i += 1;
        } else {
            hunk.get_or_insert_with(|| (i, j, Vec::new()))
                .2
                .push(format!("+{}", new[j]));
            j += 1;
        }
    }
    flush(&mut hunk, &mut out);
    out
}
