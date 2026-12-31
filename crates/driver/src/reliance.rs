//! What relies on which open goal (docs/proposals/using-unfinished-proofs.md
//! §5, D3504-D3507): `check`'s summary, `stitchwort goal`, `audit` and
//! `axioms` all read it from here.
//!
//! Reliance is read off the checked terms (`Elaborator::goals_relied_on`),
//! and a goal is named from its assumption's label and span, never from the
//! elaborator's bookkeeping. A declaration that was not checked because a
//! computation it needs is stuck on a goal is *blocked* on it
//! (`Elaborator::blocked_on`).
//!
//! The same for errors, which are declarations' own (docs/proposals/
//! tests-with-errors.md §4.3): [`Errors`] says which declarations have one
//! and which can't be checked until one is fixed.

use std::collections::BTreeSet;

use serde::Serialize;
use stitchwort_core::DefId;
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_elab::HeldBack;
use stitchwort_syntax::{Diagnostic, FileId, Kind, Severity, Span};

use crate::audit::Generated;
use crate::driver::Session;

/// One gap's place: where its `?` or error is and which declaration it is
/// in.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct GoalPlace {
    /// The full name of the declaration the gap is in.
    pub declaration: String,
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub kind: GapKind,
}

/// What an assumption stands for: an open goal, or a declaration with an
/// error whose statement checked (its stand-in, D3527).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum GapKind {
    Goal,
    Error,
}

impl GoalPlace {
    /// `file:line:column`.
    pub fn place(&self) -> String {
        format!("{}:{}:{}", self.file, self.line, self.column)
    }

    /// The declaration's own name, without its namespace: `addComm`.
    pub fn short(&self) -> &str {
        short_name(&self.declaration)
    }

    /// "`addComm`'s goal (src/Demo/Demo.sw:3:46)", or without "goal" if
    /// `word` is false; for an error, "`beats`, which has an error (…)".
    pub fn describe(&self, word: bool) -> String {
        if self.is_error() {
            return format!("`{}`, which has an error ({})", self.short(), self.place());
        }
        let goal = if word { " goal" } else { "" };
        format!("`{}`'s{goal} ({})", self.short(), self.place())
    }

    /// Whether it is a declaration with an error, not an open goal.
    pub fn is_error(&self) -> bool {
        self.kind == GapKind::Error
    }
}

/// `name` without its namespace: the part after the last `.`, except that
/// a test's name is written in quotes and may contain dots.
pub fn short_name(name: &str) -> &str {
    // A failed import, which waiting declarations name (`import A.B (..)`).
    if name.starts_with("import ") {
        return name;
    }
    if let Some(i) = name.find("test \"") {
        return &name[i..];
    }
    name.rsplit_once('.').map_or(name, |(_, last)| last)
}

/// The full name `name` of a declaration of the elaborator's log of failures,
/// as its definition's path would be: that of a file with no `namespace`, which
/// the log leaves empty, starts with `Main`.
pub(crate) fn as_path(namespace: &str, name: String) -> String {
    match namespace {
        "" => format!("Main.{name}"),
        _ => name,
    }
}

/// Up to the first three goals, then "and N more".
pub fn describe_goals(goals: &[GoalPlace], word: bool) -> String {
    let mut parts: Vec<String> = (goals.iter().take(3)).map(|g| g.describe(word)).collect();
    if goals.len() > 3 {
        parts.push(format!("and {} more", goals.len() - 3));
    }
    parts.join(", ")
}

/// What must happen before a declaration waiting for `gaps` can be
/// checked: "`half`'s goal (…) is filled", "`beats` (…) is fixed", or
/// both, joined by "and".
pub fn until(gaps: &[GoalPlace]) -> String {
    let (errors, goals): (Vec<GoalPlace>, Vec<GoalPlace>) =
        gaps.iter().cloned().partition(GoalPlace::is_error);
    let verb = |n: usize| if n == 1 { "is" } else { "are" };
    let mut parts = Vec::new();
    if !goals.is_empty() {
        parts.push(format!(
            "{} {} filled",
            describe_goals(&goals, true),
            verb(goals.len())
        ));
    }
    if !errors.is_empty() {
        let mut named: Vec<String> = (errors.iter().take(3))
            .map(|g| format!("`{}` ({})", g.short(), g.place()))
            .collect();
        if errors.len() > 3 {
            named.push(format!("and {} more", errors.len() - 3));
        }
        parts.push(format!("{} {} fixed", named.join(", "), verb(errors.len())));
    }
    parts.join(" and ")
}

/// "relies on an open goal: `addComm`'s (src/a.sw:3:46)", for goals that are
/// another declaration's; at least one.
pub fn relies_on(goals: &[GoalPlace]) -> String {
    let count = match goals.len() {
        1 => "an open goal".to_string(),
        n => format!("{n} open goals"),
    };
    format!("relies on {count}: {}", describe_goals(goals, false))
}

/// "relies on `beats`, which has an error (src/a.sw:9:1)", for declarations
/// with an error, which stand in for their statements (D3527); at least one.
pub fn relies_on_errors(errors: &[GoalPlace]) -> String {
    format!("relies on {}", describe_goals(errors, false))
}

/// The lines `check` ends with for what relies on open goals (`relying`
/// declarations) and what waits for one (`blocked`: each one's name and why,
/// [`Waits::in_words`]); none for none. `listed` says where the rest are
/// listed, `` (`stitchwort goal` lists them)``, or is empty.
pub fn summary_lines(relying: usize, blocked: &[(String, String)], listed: &str) -> Vec<String> {
    const SHOWN: usize = 20;
    let mut lines = Vec::new();
    if relying > 0 {
        let (s, rely) = if relying == 1 {
            ("", "relies")
        } else {
            ("s", "rely")
        };
        lines.push(format!(
            "{relying} declaration{s} {rely} on open goals, checked assuming they hold{listed}"
        ));
    }
    if !blocked.is_empty() {
        let s = if blocked.len() == 1 { "" } else { "s" };
        lines.push(format!(
            "{} declaration{s} can't be checked until a goal is filled (not checked at all):",
            blocked.len()
        ));
        let width = blocked
            .iter()
            .map(|(name, _)| name.len())
            .max()
            .unwrap_or(0);
        for (name, why) in blocked.iter().take(SHOWN) {
            lines.push(format!("  {name:width$}  {why}"));
        }
        if blocked.len() > SHOWN {
            lines.push(format!("  and {} more{listed}", blocked.len() - SHOWN));
        }
    }
    lines
}

/// What an editor says of a declaration that relies on another's open goal or
/// error, or that can't be checked until one is filled or fixed
/// ([`Session::goal_marks`]). At least one of `line` and `error` is there.
#[derive(Clone, Debug)]
pub struct GoalMark {
    /// The declaration's full name.
    pub name: String,
    /// Of open goals: "relies on an open goal: …", or "can't be checked until
    /// … is filled", which also names the errors it waits for.
    pub line: Option<String>,
    /// Of errors, where `line` doesn't tell of them: "relies on `beats`, which
    /// has an error (…)", or "can't be checked until `beats` (…) is fixed".
    /// Shown only where the reader asks (a hover, the Goals panel): errors
    /// come and go at each keystroke, and a mark on a name would too.
    pub error: Option<String>,
    /// For one that waits for a goal, why, as `check` lists it: "needs
    /// `half`'s goal (…)".
    pub waits: Option<String>,
    /// The gaps `line` and `error` tell of, with where each is written.
    pub gaps: Vec<(GoalPlace, Span)>,
}

/// The declarations written in source that rely on goals, those that wait
/// for one, and the generated ones that rely on goals.
struct Dependents {
    relying: Vec<(String, BTreeSet<DefId>)>,
    blocked: Vec<(String, BTreeSet<DefId>)>,
    generated: Vec<(String, BTreeSet<DefId>)>,
}

/// A declaration, written in source, and the goals it relies on or waits
/// for.
#[derive(Clone, Debug)]
pub struct Dependent {
    pub name: String,
    pub goals: Vec<GoalPlace>,
    /// Of one that waits: whether something it uses does.
    pub why: Waits,
}

/// One open goal, as `stitchwort goal` lists it.
#[derive(Clone, Debug)]
pub struct OpenGoal {
    pub place: GoalPlace,
    /// What must be shown, as after `⊢`, as written (D3522).
    pub target: String,
    /// What it computes to, when that prints differently.
    pub computed: Option<String>,
    /// The declarations written in source that rely on it, checked
    /// assuming it holds.
    pub relied_on_by: Vec<String>,
    /// The declarations that can't be checked until it is filled.
    pub blocking: Vec<String>,
    /// The equation lemmas (`half.eq1`) made for the definition with the
    /// `?`, unfinished too.
    pub equations: Vec<String>,
}

/// Every open goal, and what relies on or waits for goals.
#[derive(Clone, Debug, Default)]
pub struct Reliance {
    pub goals: Vec<OpenGoal>,
    /// Declarations checked assuming goals hold (not the ones that have
    /// the goal themselves: they're the goal's own).
    pub relying: Vec<Dependent>,
    /// Declarations not checked, waiting for a goal.
    pub blocked: Vec<Dependent>,
}

/// Where an error is reported, and the declaration it is in.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ErrorPlace {
    /// The full name of the declaration with the error.
    pub declaration: String,
    /// Its place, if the error has one.
    pub file: Option<String>,
    pub line: Option<usize>,
    pub column: Option<usize>,
}

impl ErrorPlace {
    /// `file:line:column`, empty if the error has no place.
    pub fn place(&self) -> String {
        match (&self.file, self.line, self.column) {
            (Some(file), Some(line), Some(column)) => format!("{file}:{line}:{column}"),
            _ => String::new(),
        }
    }

    /// The declaration's own name, without its namespace.
    pub fn short(&self) -> &str {
        short_name(&self.declaration)
    }

    /// "`broken` (src/a.sw:5:29)", or just the name if it has no place.
    pub fn describe(&self) -> String {
        match self.place().as_str() {
            "" => format!("`{}`", self.short()),
            place => format!("`{}` ({place})", self.short()),
        }
    }
}

/// A declaration that can't be checked until an error is fixed.
#[derive(Clone, Debug)]
pub struct WaitingForError {
    /// Its full name.
    pub name: String,
    pub theorem: bool,
    pub test: bool,
    /// The declaration with the error it needs, and where the error is.
    pub needs: ErrorPlace,
    pub why: Waits,
}

/// Why a declaration waits for one with an error, or for an open goal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Waits {
    /// It uses that one, or something that does; or it relies on the goal.
    Needs,
    /// It is checked together with this one, which has the error or needs
    /// what has, and wasn't seen to use it (`stitchwort_elab::HeldBack`).
    Together(String),
    /// It uses the first, which waits for the second in that way.
    NeedsTogether(String, String),
}

impl Waits {
    /// Why `name` waits, which `held` says if nothing it uses does.
    fn new(name: &str, held: Option<&HeldBack>) -> Waits {
        match held {
            None => Waits::Needs,
            // `name` has its namespace before its own name.
            Some(held) if name == held.name || name.ends_with(&format!(".{}", held.name)) => {
                Waits::Together(held.with.clone())
            }
            Some(held) => Waits::NeedsTogether(held.name.clone(), held.with.clone()),
        }
    }

    /// What follows the name of a declaration that waits for `needs`: "needs
    /// `half`'s goal (src/a.sw:5:29)".
    pub fn in_words(&self, needs: &str) -> String {
        match self {
            Waits::Needs => format!("needs {needs}"),
            Waits::Together(with) => {
                format!("is checked together with `{with}`, which needs {needs}")
            }
            Waits::NeedsTogether(used, with) => format!(
                "needs `{used}`, which is checked together with `{with}`, which needs {needs}"
            ),
        }
    }
}

impl WaitingForError {
    /// What follows its name in the list: "needs `broken` (src/a.sw:5:29)".
    pub fn in_words(&self) -> String {
        let (Waits::Together(with) | Waits::NeedsTogether(_, with)) = &self.why else {
            return self.why.in_words(&self.needs.describe());
        };
        if *with != self.needs.declaration {
            return self.why.in_words(&self.needs.describe());
        }
        // The one it is checked together with has the error. Both names are
        // whole, since such definitions often share the last part: `Box.size`
        // and `Tree.size`.
        let used = match &self.why {
            Waits::NeedsTogether(used, _) => format!("needs `{used}`, which "),
            _ => String::new(),
        };
        let at = match self.needs.place().as_str() {
            "" => String::new(),
            place => format!(" ({place})"),
        };
        format!("{used}is checked together with `{with}`{at}")
    }
}

/// The errors of the last load: which declarations have one, and which
/// can't be checked until one is fixed. Errors in declarations that don't
/// parse are counted, with no place if the parser gave none.
#[derive(Clone, Debug, Default)]
pub struct Errors {
    /// Declarations with an error of their own, in the order checked.
    pub has: Vec<ErrorPlace>,
    pub waiting: Vec<WaitingForError>,
    /// How many more declarations with an error of their own a `check` left
    /// out after a syntax error (`W-AFTER-SYNTAX-ERROR`); not in `has`.
    pub hidden: usize,
}

impl Errors {
    pub fn is_empty(&self) -> bool {
        self.has.is_empty() && self.waiting.is_empty()
    }
}

/// Whether `d` reports an open goal, as an error-level goal or, under
/// `check: open-goals: warn`, a warning.
pub fn is_goal(d: &Diagnostic) -> bool {
    d.severity == Severity::Goal || (d.severity == Severity::Warning && d.code == "GOAL")
}

impl Session {
    /// The errors the last load found and what waits for them.
    pub fn errors(&self) -> Errors {
        let place = |declaration: String, span: Option<stitchwort_syntax::Span>| {
            let at = span
                .filter(|s| s.file.index() < self.sources.len())
                .map(|span| {
                    let file = self.sources.get(span.file);
                    let before = &file.text[..(span.start as usize).min(file.text.len())];
                    (
                        file.name.clone(),
                        before.matches('\n').count() + 1,
                        before.rsplit('\n').next().unwrap_or("").chars().count() + 1,
                    )
                });
            ErrorPlace {
                declaration,
                file: at.as_ref().map(|a| a.0.clone()),
                line: at.as_ref().map(|a| a.1),
                column: at.as_ref().map(|a| a.2),
            }
        };
        let mut errors = Errors::default();
        let library_files = self.elab.std_file_count();
        // An author can mend only the program. A check of the library's own
        // files has no others.
        let program = self.sources.len() > library_files;
        for f in self.elab.failed_decls() {
            if f.hidden {
                errors.hidden += 1;
            } else if f.library && program && !f.own {
                // The error it waits for is told, and what of the program does.
            } else if f.own {
                errors.has.push(place(f.full_name(), f.error_at));
            } else {
                let name = f.full_name();
                let needs = place(f.root.clone(), f.error_at);
                // A marked type and its generated instance share a name:
                // listed once.
                if !(errors.waiting.iter()).any(|w| w.name == name && w.needs == needs) {
                    errors.waiting.push(WaitingForError {
                        name,
                        theorem: f.theorem,
                        test: f.test,
                        needs,
                        why: match (&f.held_back, f.held_itself()) {
                            (None, _) => Waits::Needs,
                            (Some(held), Some(_)) => Waits::Together(held.with.clone()),
                            (Some(held), None) => {
                                Waits::NeedsTogether(held.name.clone(), held.with.clone())
                            }
                        },
                    });
                }
            }
        }
        // The instance generated for a marked type goes by the type's name,
        // and one that waits for the type's own error says nothing the error
        // line doesn't.
        let has = &errors.has;
        (errors.waiting).retain(|w| {
            !(has.iter()).any(|h| {
                h.declaration == w.name && h.file == w.needs.file && {
                    (h.line, h.column) == (w.needs.line, w.needs.column)
                }
            })
        });
        // What waits for a declaration with an error that stands in for its
        // statement (D3527): it was checked as far as computing through the
        // stand-in, so it is blocked on it, not failed.
        let g = &self.elab.ev();
        for d in self.reliance(&[]).blocked {
            let Some(gap) = d.goals.iter().find(|gap| gap.is_error()) else {
                continue;
            };
            if errors.waiting.iter().any(|w| w.name == d.name) {
                continue;
            }
            let mut named = (g.env.defs().iter()).filter(|def| **def.path() == *d.name);
            if program
                && named
                    .clone()
                    .any(|def| def.span().file.index() < library_files)
            {
                continue;
            }
            let theorem = named.any(|def| def.theorem());
            errors.waiting.push(WaitingForError {
                test: short_name(&d.name).starts_with("test \""),
                theorem,
                needs: ErrorPlace {
                    declaration: gap.short().to_string(),
                    file: Some(gap.file.clone()),
                    line: Some(gap.line),
                    column: Some(gap.column),
                },
                why: d.why,
                name: d.name,
            });
        }
        errors
    }

    /// Where assumption `id`'s `?` or error is written.
    pub fn goal_place(&self, id: DefId) -> GoalPlace {
        let kind = match self.elab.is_error_stand_in(id) {
            true => GapKind::Error,
            false => GapKind::Goal,
        };
        let declaration = self.elab.assumption_owner(id).unwrap_or_default();
        self.gap_at(declaration, self.elab.assumption_span(id), kind)
    }

    /// The gap of `declaration` that is written at `span`.
    fn gap_at(&self, declaration: String, span: Span, kind: GapKind) -> GoalPlace {
        let file = self.sources.get(span.file);
        let before = &file.text[..(span.start as usize).min(file.text.len())];
        GoalPlace {
            declaration,
            file: file.name.clone(),
            line: before.matches('\n').count() + 1,
            column: before.rsplit('\n').next().unwrap_or("").chars().count() + 1,
            kind,
        }
    }

    /// Assumption `id`'s goal as a type, `(n m: Nat) -> n + m = m + n`.
    pub fn goal_type_text(&self, id: DefId) -> String {
        let g = &self.elab.ev();
        stitchwort_core::pretty::term(g, &[], g.def(id).ty())
    }

    /// The places of `ids`, in source order.
    pub fn goal_places(&self, ids: &BTreeSet<DefId>) -> Vec<GoalPlace> {
        let mut places: Vec<GoalPlace> = ids.iter().map(|id| self.goal_place(*id)).collect();
        places.sort();
        places.dedup();
        places
    }

    /// `error`, why an expression typed in isn't evaluated, with the open
    /// goals named that it waits for, if that is why.
    pub fn naming_goals(&self, error: Diagnostic) -> Diagnostic {
        if error.kind != Kind::OpenGoal {
            return error;
        }
        let goals = self.goal_places(&self.elab.goals_awaited());
        if goals.is_empty() {
            return error;
        }
        error.with_note(format!("it waits until {}", until(&goals)))
    }

    /// Whether `id` is a declaration written in source, as opposed to one
    /// the compiler made (an equation lemma, a lifted `match`).
    fn written(&self, generated: &Generated, id: DefId) -> bool {
        let g = &self.elab.ev();
        let def = g.def(id);
        def.assumption().is_none() && !def.path().contains('%') && !generated.contains(g, id)
    }

    /// What relies on or waits for `assumptions`, all there are, among the
    /// declarations of the files `within` keeps, and those without a
    /// definition, whose file isn't known.
    fn dependents(&self, assumptions: &[DefId], within: impl Fn(FileId) -> bool) -> Dependents {
        let defs = self.elab.ev().env.defs().len();
        // Asked of every definition, and an editor's `within` looks a path up.
        let kept: Vec<bool> = self.sources.iter().map(|(file, _)| within(file)).collect();
        let kept = |file: FileId| kept.get(file.index()).copied().unwrap_or(true);
        let made = Generated::within(&self.elab.ev(), kept);
        let mut relying: Vec<(DefId, BTreeSet<DefId>)> = Vec::new();
        let mut blocked: Vec<(DefId, BTreeSet<DefId>)> = Vec::new();
        let mut generated: Vec<(DefId, BTreeSet<DefId>)> = Vec::new();
        if let Some(first) = assumptions.first() {
            for i in first.0..defs {
                let id = DefId(i);
                if !kept(self.elab.ev().def(id).span().file) {
                    continue;
                }
                if !self.written(&made, id) {
                    if self.elab.relies_on_goal(id) && made.contains(&self.elab.ev(), id) {
                        generated.push((id, self.elab.goals_relied_on(id)));
                    }
                    continue;
                }
                let waits: BTreeSet<DefId> = self.elab.blocked_on(id).into_iter().collect();
                if !waits.is_empty() {
                    blocked.push((id, waits));
                } else if self.elab.relies_on_goal(id)
                    // One with an error of its own is reported as that,
                    // not as relying on another's.
                    && self.elab.ev().def(id).state() == stitchwort_core::globals::State::Final
                {
                    let goals = self.elab.goals_relied_on(id);
                    // A declaration with a `?` relies on its own goal.
                    let own = |a: &DefId| {
                        self.elab.assumption_owner(*a).as_deref()
                            == Some(&*self.elab.ev().def(id).path().to_string())
                    };
                    if !goals.iter().all(own) {
                        relying.push((id, goals));
                    }
                }
            }
        }
        let name = |id: &DefId| self.elab.ev().def(*id).path().to_string();
        let named = |list: Vec<(DefId, BTreeSet<DefId>)>| -> Vec<(String, BTreeSet<DefId>)> {
            list.into_iter()
                .map(|(id, goals)| (name(&id), goals))
                .collect()
        };
        let (relying, generated) = (named(relying), named(generated));
        let mut blocked = named(blocked);
        // A declaration whose signature waited has no definition (nor has
        // what the compiler makes of it, such as an ability's `%elim`).
        blocked.extend(
            (self.elab.waiting_without_definition().into_iter())
                .filter(|(name, _)| !name.contains('%'))
                .map(|(name, waits)| (name, waits.goals.iter().copied().collect())),
        );
        blocked.sort_by(|a, b| a.0.cmp(&b.0));
        Dependents {
            relying,
            blocked,
            generated,
        }
    }

    /// What an editor says of the declarations in the files `within` keeps
    /// (and of those without a definition, wherever they are), with each file
    /// called what `shown` makes of its name. A declaration's own goals and
    /// errors aren't told, since they show where they are.
    pub fn goal_marks(
        &self,
        within: impl Fn(FileId) -> bool,
        shown: impl Fn(&str) -> String,
    ) -> Vec<GoalMark> {
        let assumptions = self.elab.assumptions();
        let mut marks = match assumptions.is_empty() {
            true => Vec::new(),
            false => self.assuming_marks(&assumptions, within, &shown),
        };
        self.add_failed_marks(&mut marks, &shown);
        marks
    }

    /// [`Self::goal_marks`] of what relies on or waits for `assumptions`, all
    /// there are: open goals, and declarations with an error that stand in for
    /// their statements (D3527).
    fn assuming_marks(
        &self,
        assumptions: &[DefId],
        within: impl Fn(FileId) -> bool,
        shown: impl Fn(&str) -> String,
    ) -> Vec<GoalMark> {
        let Dependents {
            relying, blocked, ..
        } = self.dependents(assumptions, within);
        // Many may rely on the same one, and its place is counted out of its
        // file's text.
        let mut places: HashMap<DefId, (GoalPlace, Span)> = HashMap::default();
        // In source order, each place once.
        let mut placed = |ids: &BTreeSet<DefId>| {
            let mut gaps: Vec<(GoalPlace, Span)> = (ids.iter())
                .map(|id| {
                    let gap = places.entry(*id).or_insert_with(|| {
                        let mut place = self.goal_place(*id);
                        place.file = shown(&place.file);
                        (place, self.elab.assumption_span(*id))
                    });
                    gap.clone()
                })
                .collect();
            gaps.sort_by(|a, b| a.0.cmp(&b.0));
            gaps.dedup_by(|a, b| a.0 == b.0);
            gaps
        };
        // The open goals, and the errors.
        let kinds = |gaps: &[(GoalPlace, Span)]| -> (Vec<GoalPlace>, Vec<GoalPlace>) {
            (gaps.iter().map(|(place, _)| place.clone())).partition(|place| !place.is_error())
        };
        let mut marks = Vec::new();
        for (name, ids) in relying {
            let mut gaps = placed(&ids);
            gaps.retain(|(gap, _)| gap.declaration != name);
            let (open, errors) = kinds(&gaps);
            if !gaps.is_empty() {
                marks.push(GoalMark {
                    line: (!open.is_empty()).then(|| relies_on(&open)),
                    error: (!errors.is_empty()).then(|| relies_on_errors(&errors)),
                    waits: None,
                    name,
                    gaps,
                });
            }
        }
        for (name, ids) in blocked {
            let gaps = placed(&ids);
            let (open, errors) = kinds(&gaps);
            let all: Vec<GoalPlace> = gaps.iter().map(|(place, _)| place.clone()).collect();
            let line = format!("can't be checked until {}", until(&all));
            if !open.is_empty() {
                let why = Waits::new(&name, self.elab.held_waiting(&name));
                marks.push(GoalMark {
                    line: Some(line),
                    error: None,
                    waits: Some(why.in_words(&describe_goals(&open, true))),
                    name,
                    gaps,
                });
            } else if !errors.is_empty() {
                marks.push(GoalMark {
                    line: None,
                    error: Some(line),
                    waits: None,
                    name,
                    gaps,
                });
            }
        }
        marks
    }

    /// Adds to `marks` the declarations of the program that failed only
    /// because of an error in another.
    fn add_failed_marks(&self, marks: &mut Vec<GoalMark>, shown: impl Fn(&str) -> String) {
        let failed = self.elab.failed_decls();
        if failed.iter().all(|f| f.own || f.library) {
            return;
        }
        let own: HashSet<String> = (failed.iter().filter(|f| f.own))
            .map(|f| as_path(&f.namespace, f.full_name()))
            .collect();
        // A marked type and the instance made for it share a name, so one may
        // be there already.
        let mut at: HashMap<String, usize> = (marks.iter().enumerate())
            .map(|(i, mark)| (mark.name.clone(), i))
            .collect();
        let mut places: HashMap<(&str, Span), GoalPlace> = HashMap::default();
        for f in failed.iter().filter(|f| !f.own && !f.library) {
            let name = as_path(&f.namespace, f.full_name());
            if own.contains(&name) {
                continue;
            }
            let span = (f.error_at).filter(|span| span.file.index() < self.sources.len());
            let gap = span.map(|span| {
                let place = places.entry((&f.root, span)).or_insert_with(|| {
                    let mut place = self.gap_at(f.root.clone(), span, GapKind::Error);
                    place.file = shown(&place.file);
                    place
                });
                (place.clone(), span)
            });
            let until = match &gap {
                Some((place, _)) => until(std::slice::from_ref(place)),
                None => format!("`{}` is fixed", short_name(&f.root)),
            };
            let error = format!("can't be checked until {until}");
            match at.get(&name) {
                Some(i) if marks[*i].error.is_some() => {}
                Some(i) => {
                    marks[*i].error = Some(error);
                    marks[*i].gaps.extend(gap);
                }
                None => {
                    at.insert(name.clone(), marks.len());
                    marks.push(GoalMark {
                        name,
                        line: None,
                        error: Some(error),
                        waits: None,
                        gaps: gap.into_iter().collect(),
                    });
                }
            }
        }
    }

    /// The goals `reported` lists, and what relies on or waits for them.
    /// Goals the elaborator couldn't state as an assumption (see
    /// `assume.rs`) are listed with nothing that relies on them. Only
    /// definitions and theorems are listed in `relied_on_by` and the rely
    /// counts, never types.
    pub fn reliance(&self, reported: &[Diagnostic]) -> Reliance {
        let assumptions = self.elab.assumptions();
        let Dependents {
            relying,
            blocked,
            generated,
        } = self.dependents(&assumptions, |_| true);
        // Each reported goal, with the assumption made for it, if any.
        let mut goals: Vec<OpenGoal> = Vec::new();
        for d in reported.iter().filter(|d| is_goal(d)) {
            let (Some(span), Some(data)) = (d.primary_span(), d.goal_data()) else {
                continue;
            };
            let assumption = assumptions
                .iter()
                .copied()
                .find(|a| self.elab.assumption_span(*a) == span);
            let place = match assumption {
                Some(a) => self.goal_place(a),
                None => {
                    let file = self.sources.get(span.file);
                    let before = &file.text[..(span.start as usize).min(file.text.len())];
                    GoalPlace {
                        declaration: data.owner.replace('`', ""),
                        file: file.name.clone(),
                        line: before.matches('\n').count() + 1,
                        column: before.rsplit('\n').next().unwrap_or("").chars().count() + 1,
                        kind: GapKind::Goal,
                    }
                }
            };
            let names_for = |list: &[(String, BTreeSet<DefId>)]| -> Vec<String> {
                match assumption {
                    Some(a) => (list.iter())
                        .filter(|(_, goals)| goals.contains(&a))
                        .map(|(name, _)| name.clone())
                        .filter(|n| *n != place.declaration)
                        .collect(),
                    None => Vec::new(),
                }
            };
            goals.push(OpenGoal {
                relied_on_by: names_for(&relying),
                blocking: names_for(&blocked),
                equations: names_for(&generated)
                    .into_iter()
                    .filter(|e| {
                        e.strip_prefix(place.declaration.as_str())
                            .is_some_and(|rest| rest.starts_with(".eq"))
                    })
                    .collect(),
                target: data.shown().to_string(),
                computed: data.computed().map(str::to_string),
                place,
            });
        }
        goals.sort_by(|a, b| a.place.cmp(&b.place));
        let dependents = |list: Vec<(String, BTreeSet<DefId>)>| -> Vec<Dependent> {
            list.into_iter()
                .map(|(name, goals)| Dependent {
                    why: Waits::new(&name, self.elab.held_waiting(&name)),
                    name,
                    goals: self.goal_places(&goals),
                })
                .collect()
        };
        Reliance {
            goals,
            relying: dependents(relying),
            blocked: dependents(blocked),
        }
    }
}
