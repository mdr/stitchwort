//! [`ProjectNames`]: what the host tells the elaborator about a project's
//! namespaces, and the one way to read it.
//!
//! A project namespace's check-cache entry isn't keyed to the list of the
//! project's namespaces. Instead, while the namespace is elaborated, every
//! read of the list is recorded as a [`Question`], and the entry keeps each
//! question with its answer; the entry is reused only while every question
//! has the same answer (docs/proposals/cache-namespace-list.md §4,
//! docs/proposals/cache-end-state.md §4.3, row N). So a new namespace that
//! nothing asked about leaves every entry valid, and one that changes what
//! existing code means (an empty `P.Own.Parse.Deep` makes `Parse.one` in
//! `P.Own` stop meaning `P.Own`'s own) misses.
//!
//! That is only sound if every read is recorded. The tables are private to
//! this module, and each accessor records the question it answers; a read
//! that can't be put as a narrower question ([`ProjectNames::iter`]) records
//! [`Question::Whole`], which any change to the list answers differently.
//! The one unrecorded view is [`ProjectNames::for_doc_links`]: doc links
//! are worked out afresh at every check and replay, never taken from an
//! entry.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use stitchwort_core::collections::HashMap;
use stitchwort_syntax::Span;

use crate::project::KeyKind;

/// A question put to the project's namespace list. Its answer is a
/// function of the tables the host set ([`ProjectNames::answer`]).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Question {
    /// Whether `k` is a project namespace.
    Namespace(String),
    /// Whether `p` is a project namespace or the start of one (`P` of
    /// `P.Own`).
    Prefix(String),
    /// The longest project namespace `Q` with `key` starting `Q.`.
    Owner(String),
    /// What `import k (..)` brings from project namespace `k`, if its files
    /// parsed (which is also whether it has a syntax error).
    Names(String),
    /// The whole sorted list: a read no narrower question describes.
    Whole,
    /// Which definitions (`def`s, not constructors, fields, methods or
    /// theorems) the project's namespaces declare, as their files' syntax
    /// tells, whose key's last part is `f`: what an unknown field's note
    /// offers from namespaces the module doesn't import.
    Ending(String),
    /// Which definitions the project's namespaces declare with a written
    /// type headed by a name whose last part is `i`: what a missing
    /// instance's note offers from namespaces the module doesn't import.
    Headed(String),
    /// Which project namespaces project namespace `k` uses directly: so
    /// those notes don't offer a namespace that would make a cycle.
    Uses(String),
    /// Which definitions and theorems the project's namespaces declare, as
    /// their files' syntax tells, written `T.f` for a `T` the namespace
    /// doesn't declare itself, that add `f` to exactly the type of the
    /// target `ty.f` asked (`T` imported as `ty`, or, for a `ty` no project
    /// namespace owns, written as `ty`'s last part): what an unknown
    /// field's note offers to import.
    Extends(String),
    /// [`Question::Ending`] of the target `ty.f`'s `f`, leaving out the
    /// extensions of a project data type other than `ty` (a type synonym,
    /// or a type whose kind isn't known, such as a std one, may be `ty`
    /// under another name): what an unknown field's hedged note offers.
    EndingOn(String),
    /// Which project namespaces declare `name`: written with a dot
    /// (`Items.table`), under a first part that isn't another namespace's
    /// type; without one, as itself or as a constructor of a type. What an
    /// unknown name's note offers to import.
    Declares(String),
    /// Which record types the project's namespaces declare with exactly
    /// these fields, sorted and joined by spaces: what the note on a record
    /// literal of no known type offers to import.
    Record(String),
}

impl Question {
    fn tag(&self) -> u8 {
        match self {
            Question::Namespace(_) => 0,
            Question::Prefix(_) => 1,
            Question::Owner(_) => 2,
            Question::Names(_) => 3,
            Question::Whole => 4,
            Question::Ending(_) => 5,
            Question::Headed(_) => 6,
            Question::Uses(_) => 7,
            Question::Extends(_) => 9,
            Question::EndingOn(_) => 10,
            Question::Declares(_) => 11,
            Question::Record(_) => 12,
        }
    }

    fn text(&self) -> &str {
        match self {
            Question::Namespace(s)
            | Question::Prefix(s)
            | Question::Owner(s)
            | Question::Names(s)
            | Question::Ending(s)
            | Question::Headed(s)
            | Question::Uses(s)
            | Question::Extends(s)
            | Question::EndingOn(s)
            | Question::Declares(s)
            | Question::Record(s) => s,
            Question::Whole => "",
        }
    }

    /// The question's encoding in an entry: a tag and a string.
    pub(crate) fn parts(&self) -> (u8, &str) {
        (self.tag(), self.text())
    }

    /// The question [`Self::parts`] encoded, if it is one.
    pub(crate) fn from_parts(tag: u8, text: String) -> Option<Question> {
        Some(match tag {
            0 => Question::Namespace(text),
            1 => Question::Prefix(text),
            2 => Question::Owner(text),
            3 => Question::Names(text),
            4 if text.is_empty() => Question::Whole,
            5 => Question::Ending(text),
            6 => Question::Headed(text),
            7 => Question::Uses(text),
            // 8 was `Extends` of a field's name alone, matched by the type's
            // short name; an entry that asked it is a miss.
            9 => Question::Extends(text),
            10 => Question::EndingOn(text),
            11 => Question::Declares(text),
            12 => Question::Record(text),
            _ => return None,
        })
    }
}

impl std::fmt::Display for Question {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Question::Namespace(k) => write!(f, "is `{k}` a project namespace"),
            Question::Prefix(p) => write!(f, "does a project namespace start `{p}`"),
            Question::Owner(k) => write!(f, "which project namespace owns `{k}`"),
            Question::Names(k) => write!(f, "what does `import {k} (..)` bring"),
            Question::Whole => write!(f, "the whole list of project namespaces"),
            Question::Ending(n) => write!(f, "which project definitions end `.{n}`"),
            Question::Extends(t) => write!(f, "which project namespaces add `{t}`"),
            Question::EndingOn(t) => write!(f, "which project definitions may be `{t}`"),
            Question::Headed(i) => write!(f, "which project definitions have a type headed `{i}`"),
            Question::Uses(k) => write!(f, "which project namespaces does `{k}` use"),
            Question::Declares(n) => write!(f, "which project namespaces declare `{n}`"),
            Question::Record(names) => {
                write!(f, "which project records have the fields `{names}`")
            }
        }
    }
}

/// The tables, set whole by the host before the pre-pass and checking.
#[derive(Default, Clone)]
struct Tables {
    namespaces: BTreeSet<String>,
    /// Every prefix of a namespace's name, the name included.
    prefixes: BTreeSet<String>,
    /// What `import N (..)` brings from each namespace whose files parsed.
    names: BTreeMap<String, BTreeSet<String>>,
    /// The keys each namespace whose files parsed declares, as its files'
    /// syntax tells: what doc links see of a project namespace, loaded or
    /// not (SW-4827).
    declared: BTreeMap<String, HashMap<String, KeyKind>>,
    /// The definitions each namespace whose files parsed declares with a
    /// written type headed by a name, as `(key, head as written)`
    /// (`project::typed_in`, with the namespace).
    typed: BTreeMap<String, Vec<(String, String)>>,
    /// The project namespaces each one uses directly.
    uses: BTreeMap<String, BTreeSet<String>>,
    /// The type each key written `T.f` for another namespace's `T`
    /// extends: the project type its file imports as `T`, or `None` for
    /// none (`Elaborator::namespace_extensions_of`).
    extended: BTreeMap<String, Option<String>>,
    /// For each namespace with syntax errors, where the first one is.
    syntax_errors: BTreeMap<String, Option<Span>>,
    /// The names each of those seems to declare and doesn't, relative to it,
    /// with where they are written (`crate::lost_names`). A file on its own
    /// without a namespace line has them under the empty name.
    lost: BTreeMap<String, Vec<(String, Span)>>,
}

/// The project's namespaces, as the host set them, behind accessors that
/// record what they are asked (module doc).
#[derive(Default)]
pub(crate) struct ProjectNames {
    tables: Arc<Tables>,
    /// The questions asked since [`Self::start_recording`], while a
    /// namespace whose entry may be written is elaborated.
    recording: RefCell<Option<BTreeSet<Question>>>,
    /// The questions asked since [`Self::start_proof_recording`], while a
    /// proof whose record may be written is elaborated: kept beside the
    /// namespace's recording, which goes on unchanged.
    proof_recording: RefCell<Option<BTreeSet<Question>>>,
}

/// What a rewind mark keeps of [`ProjectNames`]: the tables, shared.
#[derive(Clone)]
pub(crate) struct Mark(Arc<Tables>);

impl ProjectNames {
    pub(crate) fn mark(&self) -> Mark {
        Mark(self.tables.clone())
    }

    /// Puts back the tables; what is being recorded is kept (a question
    /// asked by an attempt that was rewound is still asked).
    pub(crate) fn rewind(&mut self, mark: &Mark) {
        self.tables = mark.0.clone();
    }

    pub(crate) fn set_namespaces(&mut self, namespaces: BTreeSet<String>) {
        let tables = Arc::make_mut(&mut self.tables);
        tables.prefixes = (namespaces.iter())
            .flat_map(|name| {
                name.match_indices('.')
                    .map(|(i, _)| name[..i].to_string())
                    .chain(std::iter::once(name.clone()))
                    .collect::<Vec<_>>()
            })
            .collect();
        tables.namespaces = namespaces;
    }

    /// Adds `namespace` to the list, if the host set one: a file loaded
    /// beside a project declares a namespace outside it, whose own qualified
    /// names must resolve as a project's do (SW-6493).
    pub(crate) fn add_namespace(&mut self, namespace: &str) {
        if self.tables.namespaces.is_empty() || self.tables.namespaces.contains(namespace) {
            return;
        }
        let mut all = self.tables.namespaces.clone();
        all.insert(namespace.to_string());
        self.set_namespaces(all);
    }

    pub(crate) fn set_names(&mut self, names: BTreeMap<String, BTreeSet<String>>) {
        Arc::make_mut(&mut self.tables).names = names;
    }

    pub(crate) fn set_declared(&mut self, declared: BTreeMap<String, HashMap<String, KeyKind>>) {
        Arc::make_mut(&mut self.tables).declared = declared;
    }

    pub(crate) fn set_typed(&mut self, typed: BTreeMap<String, Vec<(String, String)>>) {
        Arc::make_mut(&mut self.tables).typed = typed;
    }

    pub(crate) fn set_uses(&mut self, uses: BTreeMap<String, BTreeSet<String>>) {
        Arc::make_mut(&mut self.tables).uses = uses;
    }

    pub(crate) fn set_extended(&mut self, extended: BTreeMap<String, Option<String>>) {
        Arc::make_mut(&mut self.tables).extended = extended;
    }

    pub(crate) fn set_syntax_errors(&mut self, errors: BTreeMap<String, Option<Span>>) {
        Arc::make_mut(&mut self.tables).syntax_errors = errors;
    }

    pub(crate) fn set_lost_names(&mut self, lost: BTreeMap<String, Vec<(String, Span)>>) {
        Arc::make_mut(&mut self.tables).lost = lost;
    }

    /// Starts recording the questions asked, dropping any being recorded.
    pub(crate) fn start_recording(&self) {
        *self.recording.borrow_mut() = Some(BTreeSet::new());
    }

    /// Stops recording: the questions asked since [`Self::start_recording`],
    /// with their answers now, sorted; `None` if nothing was recording.
    pub(crate) fn take_recording(&self) -> Option<Vec<(Question, [u8; 32])>> {
        let asked = self.recording.borrow_mut().take()?;
        Some(
            asked
                .into_iter()
                .map(|q| {
                    let answer = self.answer(&q);
                    (q, answer)
                })
                .collect(),
        )
    }

    /// Sets aside what is being recorded while a nested unit (a library
    /// file loaded part way through a namespace) is elaborated: that unit's
    /// reads are its own, not the namespace's, and whether it is replayed
    /// or elaborated mustn't change the namespace's entry. For
    /// [`Self::resume`].
    pub(crate) fn pause(&self) -> Option<BTreeSet<Question>> {
        self.recording.borrow_mut().take()
    }

    /// Puts back what [`Self::pause`] set aside.
    pub(crate) fn resume(&self, recording: Option<BTreeSet<Question>>) {
        *self.recording.borrow_mut() = recording;
    }

    /// Starts recording the questions a proof asks, for its record
    /// (`cache::proof_record`). One recording is open at a time, from a
    /// component's start to its finish: a nested unit (a library file
    /// loaded part way through a proof) pauses the namespace's recording
    /// but not this one, so a component of its own starting here would wipe
    /// the outer component's questions, and its record would miss them
    /// (SW-6350, SW-6352).
    pub(crate) fn start_proof_recording(&self) {
        let mut recording = self.proof_recording.borrow_mut();
        debug_assert!(
            recording.is_none(),
            "a proof recording starts while another component's is open"
        );
        *recording = Some(BTreeSet::new());
    }

    /// Stops recording a proof's questions: those asked since
    /// [`Self::start_proof_recording`], with their answers now, sorted.
    pub(crate) fn take_proof_recording(&self) -> Option<Vec<(Question, [u8; 32])>> {
        let asked = self.proof_recording.borrow_mut().take()?;
        Some(
            asked
                .into_iter()
                .map(|q| {
                    let answer = self.answer(&q);
                    (q, answer)
                })
                .collect(),
        )
    }

    /// Records `question` as asked, as if it had been: a replayed proof's
    /// questions, which its namespace's entry must hold too.
    pub(crate) fn note_asked(&self, question: &Question) {
        self.record(|| question.clone());
    }

    fn record(&self, question: impl FnOnce() -> Question) {
        let mut recording = self.recording.borrow_mut();
        let mut proof = self.proof_recording.borrow_mut();
        let shadow = crate::reads::on();
        if recording.is_none() && proof.is_none() && !shadow {
            return;
        }
        let question = question();
        if shadow {
            crate::reads::note(
                || crate::reads::Ask::Project(question.clone()),
                || self.answer(&question),
            );
        }
        if let Some(asked) = proof.as_mut() {
            asked.insert(question.clone());
        }
        if let Some(asked) = recording.as_mut() {
            asked.insert(question);
        }
    }

    /// The answer to `question` from the tables now, hashed; never
    /// recorded. What an entry's recorded answers are compared with.
    pub(crate) fn answer(&self, question: &Question) -> [u8; 32] {
        let t = &*self.tables;
        let mut h = blake3::Hasher::new();
        let mut part = |bytes: &[u8]| {
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        };
        match question {
            Question::Namespace(k) => part(&[t.namespaces.contains(k) as u8]),
            Question::Prefix(p) => part(&[t.prefixes.contains(p) as u8]),
            Question::Owner(k) => match longest_owner(&t.namespaces, k) {
                Some(q) => part(q.as_bytes()),
                None => part(b"\xffnone"),
            },
            Question::Names(k) => match t.names.get(k) {
                Some(names) => {
                    part(&(names.len() as u64).to_le_bytes());
                    names.iter().for_each(|n| part(n.as_bytes()));
                }
                None => part(b"\xffnone"),
            },
            Question::Whole => {
                part(&(t.namespaces.len() as u64).to_le_bytes());
                t.namespaces.iter().for_each(|n| part(n.as_bytes()));
            }
            Question::Ending(_)
            | Question::Headed(_)
            | Question::Extends(_)
            | Question::EndingOn(_)
            | Question::Declares(_)
            | Question::Record(_) => {
                let found = found(t, question);
                part(&(found.len() as u64).to_le_bytes());
                for (ns, key) in &found {
                    part(ns.as_bytes());
                    part(key.as_bytes());
                }
            }
            Question::Uses(k) => {
                let uses = t.uses.get(k).into_iter().flatten();
                part(&(uses.clone().count() as u64).to_le_bytes());
                uses.for_each(|n| part(n.as_bytes()));
            }
        }
        *h.finalize().as_bytes()
    }

    /// The definitions project namespaces declare whose key's last part is
    /// `f`, as `(namespace, key)`, sorted by key.
    #[cfg(test)]
    pub(crate) fn ending(&self, f: &str) -> Vec<(String, String)> {
        let question = Question::Ending(f.to_string());
        self.record(|| question.clone());
        found(&self.tables, &question)
    }

    /// The definitions project namespaces declare with a written type
    /// headed by a name whose last part is `i`, as `(namespace, key)`,
    /// sorted by key.
    pub(crate) fn headed(&self, i: &str) -> Vec<(String, String)> {
        let question = Question::Headed(i.to_string());
        self.record(|| question.clone());
        found(&self.tables, &question)
    }

    /// [`Self::ending`] of the field of `target`, `ty.f`, leaving out the
    /// extensions of a project data type other than `ty`
    /// ([`Question::EndingOn`]).
    pub(crate) fn ending_on(&self, target: &str) -> Vec<(String, String)> {
        let question = Question::EndingOn(target.to_string());
        self.record(|| question.clone());
        found(&self.tables, &question)
    }

    /// The definitions and theorems project namespaces declare as `T.f`
    /// for a `T` of another namespace that add `f` to the type of
    /// `target`, `ty.f` ([`Question::Extends`]), as `(namespace, key)`,
    /// sorted by key.
    pub(crate) fn extends(&self, target: &str) -> Vec<(String, String)> {
        let question = Question::Extends(target.to_string());
        self.record(|| question.clone());
        found(&self.tables, &question)
    }

    /// The project namespaces that declare `name` ([`Question::Declares`]),
    /// sorted, each with what it declares: `name`, or `T.name` for a
    /// constructor of its type `T`.
    pub(crate) fn declaring(&self, name: &str) -> Vec<(String, String)> {
        let question = Question::Declares(name.to_string());
        self.record(|| question.clone());
        (found(&self.tables, &question).into_iter())
            .map(|(ns, key)| {
                let declared = key[ns.len() + 1..].to_string();
                (ns, declared)
            })
            .collect()
    }

    /// The record types project namespaces declare with exactly `fields`,
    /// sorted and joined by spaces ([`Question::Record`]), as `(namespace,
    /// key)`, sorted by key.
    pub(crate) fn records_with(&self, fields: String) -> Vec<(String, String)> {
        let question = Question::Record(fields);
        self.record(|| question.clone());
        found(&self.tables, &question)
    }

    /// Whether what project namespace `ns` declares as `name` is a type (an
    /// interface is one), for a name that [`Self::declaring`] gave.
    pub(crate) fn declares_type(&self, ns: &str, name: &str) -> bool {
        let kind =
            (self.tables.declared.get(ns)).and_then(|keys| keys.get(&format!("{ns}.{name}")));
        matches!(kind, Some(KeyKind::Type | KeyKind::Interface))
    }

    /// Whether what project namespace `ns` declares as `name` is an ability,
    /// for a name that [`Self::declaring`] gave (which records the question).
    pub(crate) fn declares_ability(&self, ns: &str, name: &str) -> bool {
        let kind =
            (self.tables.declared.get(ns)).and_then(|keys| keys.get(&format!("{ns}.{name}")));
        kind == Some(&KeyKind::Ability)
    }

    /// The project namespaces project namespace `k` uses directly, sorted.
    pub(crate) fn uses(&self, k: &str) -> Vec<String> {
        self.record(|| Question::Uses(k.to_string()));
        (self.tables.uses.get(k).into_iter().flatten())
            .cloned()
            .collect()
    }

    /// Whether `k` is a project namespace.
    pub(crate) fn is_namespace(&self, k: &str) -> bool {
        self.record(|| Question::Namespace(k.to_string()));
        self.tables.namespaces.contains(k)
    }

    /// Whether `p` is a project namespace or the start of one.
    pub(crate) fn is_prefix(&self, p: &str) -> bool {
        self.record(|| Question::Prefix(p.to_string()));
        self.tables.prefixes.contains(p)
    }

    /// The longest project namespace `Q` with `key` starting `Q.`.
    pub(crate) fn owner(&self, key: &str) -> Option<String> {
        self.record(|| Question::Owner(key.to_string()));
        longest_owner(&self.tables.namespaces, key).map(str::to_string)
    }

    /// What `import k (..)` brings from project namespace `k`, if its files
    /// parsed.
    pub(crate) fn names_of(&self, k: &str) -> Option<&BTreeSet<String>> {
        self.record(|| Question::Names(k.to_string()));
        self.tables.names.get(k)
    }

    /// Where namespace `k`'s first syntax error is, if it has one (`Some`
    /// of `None` for an error without a place). Recorded as
    /// [`Question::Names`]: a namespace has names exactly when its files
    /// parsed; the place itself is only ever shown in an error, and an
    /// entry is never written for a namespace with an error.
    pub(crate) fn syntax_error(&self, k: &str) -> Option<Option<Span>> {
        self.record(|| Question::Names(k.to_string()));
        self.tables.syntax_errors.get(k).copied()
    }

    /// The namespace with a syntax error that seems to declare `name`, as
    /// namespace `own` may write it, with the lost name that `name` is or
    /// starts with and where it is written: `own` first, then the first of the
    /// others that `brings` accepts. Recorded as [`Self::syntax_error`] is.
    pub(crate) fn lost_name(
        &self,
        own: &str,
        name: &str,
        brings: &dyn Fn(&str) -> bool,
    ) -> Option<(&str, &str, Span)> {
        let starts = |written: &str, lost: &str| {
            (written.strip_prefix(lost))
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        let of = |namespace: &str| {
            let (namespace, names) = self.tables.lost.get_key_value(namespace)?;
            self.record(|| Question::Names(namespace.clone()));
            let inside = (name.strip_prefix(namespace.as_str())).and_then(|n| n.strip_prefix('.'));
            (names.iter())
                .find(|(lost, _)| starts(name, lost) || inside.is_some_and(|n| starts(n, lost)))
                .map(|(lost, at)| (namespace.as_str(), lost.as_str(), *at))
        };
        of(own).or_else(|| {
            (self.tables.lost.keys())
                .filter(|namespace| *namespace != own)
                .find_map(|namespace| of(namespace).filter(|_| brings(namespace)))
        })
    }

    /// Every project namespace, sorted. Depends on the whole list.
    pub(crate) fn iter(&self) -> impl Iterator<Item = &String> {
        self.record(|| Question::Whole);
        self.tables.namespaces.iter()
    }

    /// The tables as doc links read them, unrecorded: links are never
    /// taken from an entry, but worked out at every check and replay
    /// (SW-1045), so no entry depends on them.
    pub(crate) fn for_doc_links(&self) -> DocLinkView<'_> {
        DocLinkView(&self.tables)
    }
}

/// [`ProjectNames::for_doc_links`].
pub(crate) struct DocLinkView<'a>(&'a Tables);

impl<'a> DocLinkView<'a> {
    pub(crate) fn is_namespace(&self, k: &str) -> bool {
        self.0.namespaces.contains(k)
    }

    pub(crate) fn is_prefix(&self, p: &str) -> bool {
        self.0.prefixes.contains(p)
    }

    /// Whether the project has no namespaces at all: a single file loaded
    /// on its own, which has no list. Unrecorded: it is the same for a
    /// whole run.
    pub(crate) fn is_empty(&self) -> bool {
        self.0.namespaces.is_empty()
    }

    pub(crate) fn declared(&self, ns: &str) -> Option<&'a HashMap<String, KeyKind>> {
        self.0.declared.get(ns)
    }

    pub(crate) fn all_declared(
        &self,
    ) -> impl Iterator<Item = (&'a String, &'a HashMap<String, KeyKind>)> {
        self.0.declared.iter()
    }
}

/// The answer to [`Question::Ending`], [`Question::Headed`],
/// [`Question::Extends`], [`Question::Declares`] or [`Question::Record`], as `(namespace, key)` sorted by key; empty for
/// any other question.
fn found(t: &Tables, question: &Question) -> Vec<(String, String)> {
    let last = |s: &str| s.rsplit('.').next().unwrap_or(s).to_string();
    let mut out: Vec<(String, String)> = match question {
        Question::Ending(f) => ending(t, f, None),
        Question::EndingOn(target) => {
            let (ty, f) = target.rsplit_once('.').unwrap_or(("", target));
            ending(t, f, Some(ty))
        }
        // `ns.T.f`, where `ns.T` isn't one of `ns`'s own keys: `T` is
        // another namespace's. It extends `ty` if its file imports `ty` as
        // `T`, or, when no project import brings a `T`, if `ty` is no
        // project namespace's (a std type) and is called `T`.
        Question::Extends(target) => {
            let Some((ty, f)) = target.rsplit_once('.') else {
                return Vec::new();
            };
            let std_type = longest_owner(&t.namespaces, ty).is_none();
            (t.declared.iter())
                .flat_map(|(ns, keys)| {
                    (keys.iter())
                        .filter(move |(k, kind)| {
                            let Some(written) = (k.strip_prefix(ns.as_str()))
                                .and_then(|r| r.strip_prefix('.'))
                                .and_then(|r| r.strip_suffix(f))
                                .and_then(|r| r.strip_suffix('.'))
                                .filter(|w| !w.is_empty() && !w.contains('.'))
                            else {
                                return false;
                            };
                            matches!(kind, KeyKind::Definition | KeyKind::Theorem)
                                && !keys.contains_key(&format!("{ns}.{written}"))
                                && match t.extended.get(k.as_str()) {
                                    Some(Some(full)) => full == ty,
                                    _ => std_type && last(ty) == written,
                                }
                        })
                        .map(move |(k, _)| (ns.clone(), k.clone()))
                })
                .collect()
        }
        Question::Headed(i) => (t.typed.iter())
            .flat_map(|(ns, defs)| {
                (defs.iter())
                    .filter(|(_, head)| last(head) == *i)
                    .map(move |(k, _)| (ns.clone(), k.clone()))
            })
            .collect(),
        Question::Declares(name) => (t.declared.iter())
            .flat_map(|(ns, keys)| {
                let key = format!("{ns}.{name}");
                if keys.contains_key(&key) {
                    let extends = matches!(t.extended.get(&key), Some(Some(_)));
                    return if extends {
                        vec![]
                    } else {
                        vec![(ns.clone(), key)]
                    };
                }
                if name.contains('.') {
                    return vec![];
                }
                (keys.iter())
                    .filter(|(k, kind)| **kind == KeyKind::Constructor && last(k) == *name)
                    .map(|(k, _)| (ns.clone(), k.clone()))
                    .collect()
            })
            .collect(),
        Question::Record(fields) => (t.declared.iter())
            .flat_map(|(ns, keys)| {
                // The fields of each type, which are its keys' last parts.
                let mut of: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
                for (k, _) in keys.iter().filter(|(_, kind)| **kind == KeyKind::Field) {
                    if let Some((ty, field)) = k.rsplit_once('.') {
                        of.entry(ty).or_default().insert(field);
                    }
                }
                (of.into_iter())
                    .filter(|(ty, has)| {
                        keys.get(*ty) == Some(&KeyKind::Type)
                            && has.iter().copied().eq(fields.split(' '))
                    })
                    .map(|(ty, _)| (ns.clone(), ty.to_string()))
                    .collect::<Vec<_>>()
            })
            .collect(),
        _ => Vec::new(),
    };
    out.sort_by(|a, b| a.1.cmp(&b.1));
    out.dedup();
    out
}

/// The definitions whose key's last part is `f`, as `(namespace, key)`;
/// with `on`, not those that extend a project data type other than it.
fn ending(t: &Tables, f: &str, on: Option<&str>) -> Vec<(String, String)> {
    let last = |s: &str| s.rsplit('.').next().unwrap_or(s).to_string();
    // Whether `full` is a type project namespaces declare, as data.
    let data = |full: &str| {
        longest_owner(&t.namespaces, full)
            .and_then(|ns| t.declared.get(ns))
            .and_then(|keys| keys.get(full))
            == Some(&KeyKind::Type)
    };
    (t.declared.iter())
        .flat_map(|(ns, keys)| {
            (keys.iter())
                .filter(|(k, kind)| {
                    **kind == KeyKind::Definition
                        && k.contains('.')
                        && last(k) == f
                        && on.is_none_or(|ty| match t.extended.get(k.as_str()) {
                            Some(Some(full)) => full == ty || !data(full),
                            _ => true,
                        })
                })
                .map(move |(k, _)| (ns.clone(), k.clone()))
        })
        .collect()
}

/// The longest of `namespaces` that `key` starts with followed by a `.`.
fn longest_owner<'a>(namespaces: &'a BTreeSet<String>, key: &str) -> Option<&'a str> {
    key.rmatch_indices('.')
        .map(|(i, _)| &key[..i])
        .find_map(|q| namespaces.get(q).map(String::as_str))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(list: &[&str]) -> ProjectNames {
        let mut p = ProjectNames::default();
        p.set_namespaces(list.iter().map(|s| s.to_string()).collect());
        p
    }

    #[test]
    fn endings_offer_definitions_and_extensions_other_namespaces_types() {
        let mut p = names(&["P.Shapes", "P.Area", "P.Tiles", "P.Tiling"]);
        let keys = |list: &[(&str, KeyKind)]| -> HashMap<String, KeyKind> {
            list.iter()
                .map(|(k, kind)| (k.to_string(), *kind))
                .collect()
        };
        p.set_declared(BTreeMap::from([
            (
                "P.Shapes".to_string(),
                keys(&[
                    ("P.Shapes.Shape", KeyKind::Type),
                    ("P.Shapes.Shape.area", KeyKind::Field),
                    ("P.Shapes.Shape.size", KeyKind::Definition),
                ]),
            ),
            (
                "P.Area".to_string(),
                keys(&[
                    ("P.Area.Shape.area", KeyKind::Definition),
                    ("P.Area.Shape.areaPos", KeyKind::Theorem),
                    ("P.Area.Grid.area", KeyKind::Constructor),
                    ("P.Area.List.area", KeyKind::Definition),
                    ("P.Area.Alias.area", KeyKind::Definition),
                ]),
            ),
            (
                "P.Tiles".to_string(),
                keys(&[
                    ("P.Tiles.Shape", KeyKind::Type),
                    ("P.Tiles.Grid", KeyKind::Synonym),
                ]),
            ),
            (
                "P.Tiling".to_string(),
                keys(&[("P.Tiling.Shape.area", KeyKind::Definition)]),
            ),
        ]));
        p.set_extended(BTreeMap::from([
            (
                "P.Area.Shape.area".to_string(),
                Some("P.Shapes.Shape".to_string()),
            ),
            (
                "P.Area.Shape.areaPos".to_string(),
                Some("P.Shapes.Shape".to_string()),
            ),
            ("P.Area.List.area".to_string(), None),
            (
                "P.Area.Alias.area".to_string(),
                Some("P.Tiles.Grid".to_string()),
            ),
            (
                "P.Tiling.Shape.area".to_string(),
                Some("P.Tiles.Shape".to_string()),
            ),
        ]));
        let pairs = |list: &[(&str, &str)]| -> Vec<(String, String)> {
            (list.iter())
                .map(|(ns, k)| (ns.to_string(), k.to_string()))
                .collect()
        };
        assert_eq!(
            p.ending("area"),
            pairs(&[
                ("P.Area", "P.Area.Alias.area"),
                ("P.Area", "P.Area.List.area"),
                ("P.Area", "P.Area.Shape.area"),
                ("P.Tiling", "P.Tiling.Shape.area")
            ])
        );
        assert_eq!(
            p.ending("size"),
            pairs(&[("P.Shapes", "P.Shapes.Shape.size")])
        );
        // Of `Shape.area`s, only the extensions that may be of the type
        // asked: not those of another data type (`P.Tiles.Shape`), but
        // those of a std type (`List`, unknown) or a synonym (`P.Tiles.Grid`)
        // are kept.
        assert_eq!(
            p.ending_on("P.Shapes.Shape.area"),
            pairs(&[
                ("P.Area", "P.Area.Alias.area"),
                ("P.Area", "P.Area.List.area"),
                ("P.Area", "P.Area.Shape.area")
            ])
        );
        // Each `Shape.area` is offered only for the `Shape` it extends.
        assert_eq!(
            p.extends("P.Shapes.Shape.area"),
            pairs(&[("P.Area", "P.Area.Shape.area")])
        );
        assert_eq!(
            p.extends("P.Tiles.Shape.area"),
            pairs(&[("P.Tiling", "P.Tiling.Shape.area")])
        );
        assert_eq!(
            p.extends("P.Shapes.Shape.areaPos"),
            pairs(&[("P.Area", "P.Area.Shape.areaPos")])
        );
        // A `T` no project import brings is a std type's.
        assert_eq!(
            p.extends("List.area"),
            pairs(&[("P.Area", "P.Area.List.area")])
        );
        assert_eq!(p.extends("P.Tiles.List.area"), pairs(&[]));
        // `P.Shapes` declares `Shape`: its `Shape.size` is its own type's.
        assert_eq!(p.extends("P.Shapes.Shape.size"), pairs(&[]));
    }

    fn owned(pairs: &[(&str, &str)]) -> Vec<(String, String)> {
        (pairs.iter())
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect()
    }

    #[test]
    fn a_dotted_name_is_found_where_no_other_type_is_extended() {
        let mut p = names(&["P.Tables", "P.Area", "P.Use"]);
        let one = |key: &str| HashMap::from_iter([(key.to_string(), KeyKind::Definition)]);
        p.set_declared(BTreeMap::from([
            ("P.Tables".to_string(), one("P.Tables.Items.table")),
            ("P.Area".to_string(), one("P.Area.Shape.area")),
        ]));
        p.set_extended(BTreeMap::from([
            ("P.Tables.Items.table".to_string(), None),
            (
                "P.Area.Shape.area".to_string(),
                Some("P.Shapes.Shape".to_string()),
            ),
        ]));
        assert_eq!(
            p.declaring("Items.table"),
            owned(&[("P.Tables", "Items.table")])
        );
        assert!(p.declaring("table").is_empty());
        assert!(p.declaring("Shape.area").is_empty());
    }

    #[test]
    fn a_name_without_a_dot_is_found_as_itself_and_as_a_constructor() {
        let mut p = names(&["P.Doors", "P.Shops", "P.Use"]);
        let keys = |keys: &[(&str, KeyKind)]| {
            HashMap::from_iter(keys.iter().map(|(k, kind)| (k.to_string(), *kind)))
        };
        p.set_declared(BTreeMap::from([
            (
                "P.Doors".to_string(),
                keys(&[
                    ("P.Doors.Door", KeyKind::Type),
                    ("P.Doors.Door.Open", KeyKind::Constructor),
                    ("P.Doors.Door.width", KeyKind::Field),
                ]),
            ),
            (
                "P.Shops".to_string(),
                keys(&[("P.Shops.Open", KeyKind::Definition)]),
            ),
        ]));
        assert_eq!(p.declaring("Door"), owned(&[("P.Doors", "Door")]));
        assert_eq!(
            p.declaring("Open"),
            owned(&[("P.Doors", "Door.Open"), ("P.Shops", "Open")])
        );
        assert!(p.declaring("width").is_empty());
    }

    #[test]
    fn reads_are_recorded_only_while_recording() {
        let p = names(&["P.Own", "P.Types"]);
        assert!(p.is_namespace("P.Own"));
        p.start_recording();
        assert!(p.is_prefix("P"));
        assert_eq!(p.owner("P.Types.Grid.area").as_deref(), Some("P.Types"));
        let asked: Vec<Question> = p
            .take_recording()
            .unwrap()
            .into_iter()
            .map(|(q, _)| q)
            .collect();
        assert_eq!(
            asked,
            vec![
                Question::Prefix("P".into()),
                Question::Owner("P.Types.Grid.area".into())
            ]
        );
        assert!(p.take_recording().is_none());
    }

    #[test]
    fn a_scan_records_the_whole_list() {
        let p = names(&["P.Own"]);
        p.start_recording();
        let _ = p.iter().count();
        let asked = p.take_recording().unwrap();
        assert_eq!(asked.len(), 1);
        assert_eq!(asked[0].0, Question::Whole);
        // Any change to the list changes its answer.
        let q = names(&["P.Own", "P.Other"]);
        assert_ne!(q.answer(&Question::Whole), asked[0].1);
    }

    #[test]
    fn answers_change_only_with_what_they_ask() {
        let before = names(&["P.Own", "P.Types"]);
        let unrelated = names(&["P.Own", "P.Types", "P.Other"]);
        let nested = names(&["P.Own", "P.Types", "P.Own.Parse.Deep"]);
        let prefix = Question::Prefix("P.Own.Parse".into());
        let owner = Question::Owner("P.Types.Grid.area".into());
        assert_eq!(before.answer(&prefix), unrelated.answer(&prefix));
        assert_eq!(before.answer(&owner), unrelated.answer(&owner));
        assert_ne!(before.answer(&prefix), nested.answer(&prefix));
        let moved = names(&["P.Own", "P.Types", "P.Types.Grid"]);
        assert_ne!(before.answer(&owner), moved.answer(&owner));
    }

    #[test]
    fn questions_round_trip_through_their_parts() {
        for q in [
            Question::Namespace("A".into()),
            Question::Prefix("A.B".into()),
            Question::Owner("A.B.c".into()),
            Question::Names("A".into()),
            Question::Whole,
            Question::Ending("extra".into()),
            Question::Headed("Area".into()),
            Question::Uses("A".into()),
            Question::Extends("area".into()),
            Question::EndingOn("P.Shape.area".into()),
        ] {
            let (tag, text) = q.parts();
            assert_eq!(Question::from_parts(tag, text.to_string()), Some(q.clone()));
        }
    }
}
