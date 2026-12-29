//! The read recorder (docs/proposals/cache-end-state.md §4.3, stage 3):
//! while a component of a project namespace is checked with a check cache,
//! the questions its elaboration put to the session, each with the answer
//! it got. Stage 3 runs it in shadow (`cache/shadow.rs`): the lists are
//! written beside the blunt key and compared, and decide nothing.
//!
//! Every reader of the session's tables records here, through the one
//! accessor its row of §4.3 names; a read no exact question describes
//! records [`Ask::Scan`], the coarse question, never nothing:
//!
//! - **N**, names: `Scope`'s reads of its tables, by key ([`Ask::Key`],
//!   [`Ask::Followers`], [`Ask::StdRoot`], [`Ask::Namespace`],
//!   [`Ask::Member`], [`Ask::Extensions`], [`Ask::Extended`],
//!   [`Ask::HelperKey`]) and by file ([`Ask::Import`], [`Ask::Wildcard`],
//!   [`Ask::Renamed`], [`Ask::ImportTable`], [`Ask::Extenders`]); a loop
//!   over them is a scan. A file is its index in the module's files here,
//!   and its name in a list as written (`cache/shadow.rs`), so that a file
//!   added to the namespace doesn't redirect a question to another file.
//!   The project's namespace list keeps its own questions
//!   (`state/project_names.rs`), which go into the list too.
//! - **M**, the module's own items, which are syntax: whether it declares
//!   an item of a name ([`Ask::Declares`]) or an instance for one of its
//!   types ([`Ask::OwnInstance`]), which deriving leaves out, and whether
//!   the file writes a name ([`Ask::Referenced`]), which says whether a
//!   constructor hides one the file still reaches for (`W-CTOR-HIDES`).
//!   And what the module's needs switch on for all of it: whether `auto`
//!   may use `arithmetic` ([`Ask::ArithmeticForAuto`]). The unit's plain
//!   fields are classified in `Unit::asked` (`state/unit.rs`).
//! - **D**, declarations: the kernel environment's read mark
//!   (`stitchwort_core::env::Env::start_reads`), answered at the end with
//!   each declaration's interface hash ([`Ask::Def`], [`Ask::Data`]).
//! - **R**, table rows keyed by a declaration: `OwnedBy`'s reads, and the
//!   memo tables keyed by a declaration, note the declaration
//!   ([`note_row`]); its answer covers its rows. Two tables not keyed by
//!   a declaration have whole-table questions instead of a scan: the
//!   abilities ([`Ask::Abilities`]) and a definition's skipped equations
//!   ([`Ask::Skips`]).
//! - **I**, instances: `Instances`' keyed reads ([`Ask::Instance`]); a loop
//!   over them is a scan.
//! - **S** and **P**, scans: the environment's slices
//!   (`Env::defs`, `Env::datas`), the tables' loops, the memo tables
//!   that keep a scan's result: [`Ask::Scan`], answered with a digest of
//!   everything the namespace has admitted so far and what is written
//!   above the component (the blunt key's coarse parts).
//! - **F**, files: `include`, through the unit's include trace
//!   ([`Ask::File`]).

use std::cell::RefCell;

use stitchwort_core::DataId;
use stitchwort_core::collections::HashMap;
use stitchwort_core::globals::HashKey;

/// A question a component's elaboration put to the session.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Ask {
    /// N: what kind of thing `key` names, if anything (`Scope::entry`,
    /// `get`, `stored`, `has`).
    Key(String),
    /// N: the constructors and operations with short name `x`.
    Followers(String),
    /// N: what the library's root calls `x`.
    StdRoot(String),
    /// N: whether `k` is a namespace of the scope.
    Namespace(String),
    /// N: whether `k` is a member of its type's own declaration.
    Member(String),
    /// N: the extensions of target `.0` that project namespace `.1`
    /// declares (not every one the session holds, which depends on what
    /// else it loaded).
    Extensions(String, String),
    /// N: what extension `k` extends.
    Extended(String),
    /// N: whether `k` is a local definition's key.
    HelperKey(String),
    /// N: what file `file`'s `import N (x)` items bring under `x`.
    Import(usize, String),
    /// N: what file `file`'s `import N (..)` bring under `x`.
    Wildcard(usize, String),
    /// N: the names file `file` gives the key `k` (`import M (k as y)`).
    Renamed(usize, String),
    /// N: everything file `file`'s named imports bring.
    ImportTable(usize),
    /// N: the project namespaces file `file`'s `(..)` imports extend.
    Extenders(usize),
    /// I: the global instance of interface `.0` for head `.1` (paths).
    Instance(String, String),
    /// D, R: definition `path`: its interface hash, state and rows.
    Def(String),
    /// D, R: data type `path`, the same.
    Data(String),
    /// N: every name file `file` imports under another name (`aliases`).
    Aliases(usize),
    /// R: every abstract type's home (`Tables::abstract_homes_all`), which
    /// sealing asks of every declaration.
    AbstractHomes,
    /// D: the sealed definitions that the declaration keyed `path`, in an
    /// abstract type's home, unfolds: those of the home that were admitted
    /// before the component, in order, with what they unfold in turn, each
    /// by its path and content (`Elaborator::sealed_before`). All of them,
    /// whatever the declaration goes on to use: any may decide a conversion,
    /// and one added, removed or moved changes what the kernel is given.
    Sealed(String),
    /// F: the text of included file `path`.
    File(String),
    /// M: whether library definition `key`'s equations, made on demand by
    /// whichever declaration names them first, are made already
    /// (`Elaborator::ensure_equations`). A time function made on demand is
    /// a name, so asked as [`Ask::Key`]. In a project check, equations are
    /// made for a namespace's needs before its first component, or while a
    /// library file loads, so no component's list holds this (SW-6374).
    Made(String),
    /// R: every ability declared before the component, whole and in order
    /// (`state::tables::Abilities`): any read of the abilities table.
    Abilities,
    /// R: the equations of definition `path` recorded as skipped before
    /// the component, with their reasons
    /// (`Elaborator::equation_skips_of`).
    Skips(String),
    /// R: the `@[reading]` theorems declared before the component for
    /// polarity `.0` and test head `.1` (a definition's path, or `&&` or
    /// `||`), by path (`Elaborator::reading_for`). Each theorem's own
    /// content is a read of its rows.
    Reading(bool, String),
    /// R: the decision procedures `auto` tries from item `.0` (by name;
    /// empty outside an item), declared before the component, by path in
    /// the order tried (`auto::decision_procedures`). A procedure's content
    /// is read when it is tried.
    Deciders(String),
    /// R: whether the namespace declared a test called `name` before the
    /// component (`E-DUPLICATE`).
    Test(String),
    /// N: the keys `owner.x` the module can see whose owner is a
    /// definition (an alias's functions called `x`, `dot::alias_fits`),
    /// declared before the component, sorted.
    AliasMembers(String),
    /// D: whether a definition the module can see (`auto::visible`),
    /// declared before the component, is opaque: asked by the shortcut
    /// that finds none in the session ([`crate::opaque::none_opaque`]),
    /// where reading the terms' definitions one by one would have found
    /// none either.
    Opaque,
    /// R, N: the record types declared before the component whose fields
    /// are exactly these names (sorted, joined by spaces), interfaces left
    /// out, that the module sees by their short name, by path in
    /// declaration order (the field-name rule, `records::with_field_names`).
    FieldNames(String),
    /// R, D: the generated equations declared before the component that
    /// the module sees (`auto::visible`) whose proofs go
    /// through a branch of the lifted `match`es' helpers named (joined by
    /// spaces), by name in declaration order (`equation_notes::branch_note`).
    BranchEquations(String),
    /// M: whether the module declares an instance of interface `.0` (a
    /// path) for its item called `.1`, whatever component it is in
    /// (`Elaborator::item_declares_instance`).
    OwnInstance(String, String),
    /// M: whether the module declares an item called `name`
    /// (`Elaborator::module_declares`).
    Declares(String),
    /// M: whether the module's text writes the name `key` (`Option.None`),
    /// as far as it resolves (`ModuleState::referenced`): whether a
    /// constructor hides one the file still reaches for (`W-CTOR-HIDES`).
    Referenced(String),
    /// M: whether `auto` may prove by `arithmetic` what it can't decide:
    /// whether the module's needs, found from all of its syntax, load
    /// `arithmetic`'s library (`Unit::asked`, read by `auto::from_facts`).
    /// A declaration anywhere in the namespace can change it (SW-7318).
    ArithmeticForAuto,
    /// The project's namespace list (stage 1's questions).
    Project(crate::state::project_names::Question),
    /// S, P, and any read nothing narrower describes: everything the
    /// namespace admitted before the component, which of it is written
    /// above, and the namespaces and library it reaches.
    Scan,
}

/// What a recording has gathered.
#[derive(Default)]
pub(crate) struct Reads {
    /// Questions answered when read (N, I), with the first answer. Hashed,
    /// not sorted: it is asked on every lookup, and sorted once when the
    /// list is written.
    pub(crate) asked: HashMap<Ask, [u8; 32]>,
    /// Declarations whose rows were read (R), answered with the
    /// declarations the kernel marked.
    pub(crate) rows: Vec<HashKey>,
    /// Instance searches (I), by interface and head, answered at the end.
    pub(crate) instances: Vec<(DataId, DataId)>,
    /// Where the first scan was, if one was made.
    pub(crate) scanned: Option<&'static std::panic::Location<'static>>,
    /// Where the first scan made while wording a diagnostic was
    /// ([`for_diagnostic`]): it counts as a scan only if the component
    /// reports a diagnostic, since one that is built and thrown away (a
    /// speculative lookup that failed) leaves what the component makes as
    /// it was.
    pub(crate) diagnostic_scanned: Option<&'static std::panic::Location<'static>>,
    /// Which recording this is, unique in the thread ([`recording`]).
    id: u64,
}

thread_local! {
    static READS: RefCell<Option<Reads>> = const { RefCell::new(None) };
    static RECORDINGS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// How many [`for_diagnostic`] calls are running.
    static WORDING: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Starts a recording, replacing any.
pub(crate) fn start() {
    let id = RECORDINGS.with(|n| {
        n.set(n.get() + 1);
        n.get()
    });
    READS.with(|r| {
        *r.borrow_mut() = Some(Reads {
            id,
            ..Reads::default()
        })
    });
}

/// Which recording is on, if one is and `env`'s read mark is too: for a
/// memo to keep with what it remembers, so that a later use can tell
/// whether the reads that worked it out are on this recording's list
/// already ([`note_memo_hit`]).
pub(crate) fn recording(env: &stitchwort_core::env::Env) -> Option<u64> {
    if !env.recording_reads() {
        return None;
    }
    READS.with(|r| r.borrow().as_ref().map(|reads| reads.id))
}

/// Records the use of a memo's result worked out in recording `filled`
/// ([`recording`] then): nothing if that is the recording on now, whose
/// list has the reads that worked it out; otherwise a scan, the coarse
/// question, since what the result depends on wasn't recorded here.
#[track_caller]
pub(crate) fn note_memo_hit(filled: Option<u64>, env: &stitchwort_core::env::Env) {
    let now = READS.with(|r| r.borrow().as_ref().map(|reads| reads.id));
    if now.is_some() && (filled != now || !env.recording_reads()) {
        note_scan();
    }
}

/// Ends the recording: what it gathered.
pub(crate) fn take() -> Option<Reads> {
    READS.with(|r| r.borrow_mut().take())
}

/// Takes up a recording [`take`] set aside.
pub(crate) fn resume(reads: Reads) {
    READS.with(|r| *r.borrow_mut() = Some(reads));
}

/// Whether a recording is on.
pub(crate) fn on() -> bool {
    READS.with(|r| r.borrow().is_some())
}

/// Records `ask`, with the answer `answer` gives, if a recording is on
/// and hasn't asked it yet.
pub(crate) fn note(ask: impl FnOnce() -> Ask, answer: impl FnOnce() -> [u8; 32]) {
    READS.with(|r| {
        if let Some(reads) = r.borrow_mut().as_mut() {
            reads.asked.entry(ask()).or_insert_with(answer);
        }
    });
}

/// `f`'s result, with both recorders (this one and `env`'s read mark) off
/// while it runs, unless `record`: for a read that can't change what the
/// component makes, so must not put the session's other contents on its
/// list.
pub(crate) fn unrecorded_unless<T>(
    record: bool,
    env: &stitchwort_core::env::Env,
    f: impl FnOnce() -> T,
) -> T {
    if record {
        return f();
    }
    let paused = env.pause_reads();
    let saved = take();
    let result = f();
    if let Some(saved) = saved {
        resume(saved);
    }
    env.resume_reads(paused);
    result
}

/// Records a read of `key`'s rows (R).
pub(crate) fn note_row(key: HashKey) {
    READS.with(|r| {
        if let Some(reads) = r.borrow_mut().as_mut() {
            reads.rows.push(key);
        }
    });
}

/// Records a search for the instance of interface `key.0` for head `key.1`
/// (I).
pub(crate) fn note_instance(key: (DataId, DataId)) {
    READS.with(|r| {
        if let Some(reads) = r.borrow_mut().as_mut() {
            reads.instances.push(key);
        }
    });
}

/// Records a scan (S): the coarse question. While a diagnostic is being
/// worded ([`for_diagnostic`]) it goes to [`Reads::diagnostic_scanned`]
/// instead.
#[track_caller]
pub(crate) fn note_scan() {
    let at = std::panic::Location::caller();
    let wording = WORDING.with(|w| w.get() > 0);
    READS.with(|r| {
        if let Some(reads) = r.borrow_mut().as_mut() {
            if wording {
                reads.diagnostic_scanned.get_or_insert(at);
            } else {
                reads.scanned.get_or_insert(at);
            }
        }
    });
}

/// A scan made only to word a diagnostic: as [`note_scan`] inside
/// [`for_diagnostic`].
#[track_caller]
pub(crate) fn note_scan_for_diagnostic() {
    let at = std::panic::Location::caller();
    READS.with(|r| {
        if let Some(reads) = r.borrow_mut().as_mut() {
            reads.diagnostic_scanned.get_or_insert(at);
        }
    });
}

/// `f`'s result, where `f` only words a diagnostic (suggestions, notes
/// from a scan of the names in scope): the scans it makes are kept apart,
/// and count only if the component reports a diagnostic. A diagnostic
/// that is built and discarded, such as the error of a constructor lookup
/// that was only a guess, would otherwise make the component's cached
/// entry miss on any edit (SW-6476, SW-6489). Reads that decide what is
/// accepted must not be made inside `f`; the exact reads (`Ask::Key` and
/// the like) are recorded as usual.
pub(crate) fn for_diagnostic<T>(f: impl FnOnce() -> T) -> T {
    WORDING.with(|w| w.set(w.get() + 1));
    let result = f();
    WORDING.with(|w| w.set(w.get() - 1));
    result
}

/// A hash of `parts`, each length-prefixed.
pub(crate) fn answer_of<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p);
    }
    *h.finalize().as_bytes()
}

/// A hash of a list of strings.
pub(crate) fn answer_strs<'a>(strs: impl IntoIterator<Item = &'a str>) -> [u8; 32] {
    answer_of(strs.into_iter().map(str::as_bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_are_recorded_only_while_recording() {
        note(|| Ask::Key("a".into()), || [1; 32]);
        assert!(!on());
        start();
        note(|| Ask::Key("a".into()), || [1; 32]);
        note(|| Ask::Key("a".into()), || [2; 32]);
        let saved = take().expect("recording");
        note(|| Ask::Key("b".into()), || [3; 32]);
        resume(saved);
        note_scan();
        let reads = take().expect("recording");
        assert_eq!(reads.asked.len(), 1, "one question, asked once");
        assert_eq!(
            reads.asked[&Ask::Key("a".into())],
            [1; 32],
            "the first answer"
        );
        assert!(reads.scanned.is_some());
        assert!(!on());
    }

    #[test]
    fn scans_that_word_a_diagnostic_are_kept_apart() {
        start();
        for_diagnostic(|| {
            note_scan();
            for_diagnostic(note_scan);
        });
        note_scan_for_diagnostic();
        let reads = take().expect("recording");
        assert!(
            reads.scanned.is_none(),
            "a diagnostic that may be thrown away records no scan"
        );
        assert!(reads.diagnostic_scanned.is_some());
        start();
        for_diagnostic(|| ());
        note_scan();
        let reads = take().expect("recording");
        assert!(
            reads.scanned.is_some(),
            "the nesting ended with the closure"
        );
        assert!(reads.diagnostic_scanned.is_none());
    }
}
