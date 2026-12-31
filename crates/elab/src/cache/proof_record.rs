//! Proof records (docs/proposals/cache-end-state.md §4.2, §4.5, stage 2;
//! docs/proposals/declaration-cache.md §5; D4020 to D4022): a theorem's
//! proof, kept on its own, so that an edit to a project namespace
//! elaborates again only the proofs it can affect. Definitions and
//! statements are always checked fresh; a record replaces only what
//! elaborating the proof would do.
//!
//! **Which theorems.** A component of theorems whose proofs an interface
//! pass may leave out (`deferral.rs`: plain theorems only), not recursive,
//! in a project namespace checked with a check cache, without navigation.
//!
//! **The key** (stage 4, SW-6401): the format, the modes, the build's
//! library index; the namespace; the members' paths, file and parsed
//! source with positions measured from the component's start (so a comment
//! that moves a token within it misses, and one above it doesn't), with
//! the names their dependency pass found; the hashes of the statements
//! just checked; and the hash of the component's read list (`shadow.rs`),
//! which the same check wrote. Before the component is checked, the list
//! filed under its text is looked up and every question on it asked again
//! (a name, a declaration's interface, an instance, a file, a table asked
//! whole); only when every answer is the recorded one is the record looked
//! for, under that list's hash (`filed_under`). So an edit replays every
//! proof that read nothing it changed, in this namespace or any above it.
//! A list with a scan asks the coarse question, which is what the blunt
//! key of stage 2 covered: the namespace's dependencies' digests, the
//! library files in its reach with their keys, everything checked before
//! the component but the proofs of such theorems (`note_checked_component`),
//! and which of that is written above it in its file (`auto` reads that).
//! A component with no list (the recorder found a hole) gets no record.
//!
//! **Why the reach, not the files loaded.** A `--jobs` worker and a session
//! checking everything load different library files, and a key over the
//! files loaded found no record across them (SW-6361). The coarse question
//! covers the namespace's reach instead (`set_library_reach`: the files its needs name,
//! with the files those need, and its closure's reaches), a function of its
//! syntax and its dependencies' alone. That is enough because elaborating a
//! proof in a project namespace sees a library declaration only through the
//! reach; every way it reads the library:
//! - Name lookup resolves through the library index, which lists every
//!   library name loaded or not (the build's index is in the key), so a name
//!   means the same whatever is loaded; a name the proof writes is in its
//!   needs (`note_library_use`), so its file is in the reach, and so are a
//!   dot call's targets (`needed_roots`, `LibraryIndex::resolve_needs`).
//! - `auto`'s candidates and decision procedures, walk lemmas and readings
//!   are filtered by the reach (`auto::earlier_candidates`,
//!   `auto::visible`) and sorted by path, so neither other loaded files
//!   nor the order they loaded in count.
//! - Instance search looks up the one instance of an interface for a type
//!   (`interfaces.rs`, step 5), which the library declares beside the type
//!   or the interface (`library::instances_beside`); both are in the reach
//!   wherever the goal names them, since a library file's declarations name
//!   only what its own needs reach. Congruence lemmas likewise sit beside
//!   their function (`library::congruence_lemmas_beside`). Guessing an
//!   instance from the expected type tries only those `auto::visible`
//!   admits (`interfaces::unify_guessing_instance`).
//! - The kernel unfolds only definitions a term names, so only what the
//!   above reached; it never looks through the environment.
//! - A file loaded part way through a proof (on demand, by a tactic) isn't
//!   in the key, so such a proof isn't recorded (`encode_proof_record`
//!   compares the count of loaded files). A record that names a declaration
//!   of a file loaded outside the reach is refused at a hit where the file
//!   isn't loaded (V2).
//!
//! The namespace entry relies on the same: its key names no library file,
//! and its `PreOut::library` holds the reach.
//!
//! **What a record holds**: everything checking the proof wrote, measured
//! from just after the statements: the kernel's new definitions (the
//! proofs, and the helpers private to them), the rows of the elaborator's
//! tables (`Tables::encode_since`), the names it declared, the imports its
//! lookups used, which item declared each helper, the hashes of its
//! declarations, and its warnings; and what the proofs read besides
//! declarations: the files they `include`d (path and text hash) and the
//! questions they asked of the project's namespace list (with answers).
//! Declarations outside it are named by
//! path and interface hash; positions are kept from the start of the
//! theorem's text, and one in another file the record names (a library
//! file, such as the core, or a project file such as the one a type came
//! from) is written as a reference to that file and position, with the
//! file's text hash kept and checked at replay. A position in any other
//! file can't be written. A record is written as soon as the component is
//! checked (no error, no open goal, not relying on one), whatever the rest
//! of the namespace does (D4022).
//!
//! **In an abstract type's home** (SW-9047) a theorem unfolds the home's
//! sealed definitions that come before it (`Elaborator::sealed_before`),
//! and the helpers lifted from its proof are opaque and unfold them too. The
//! kernel accepted the proof under exactly that list, so the record is tied
//! to it: the hash of the statement, part of the key and checked at a hit
//! (V1), covers the list just worked out, in order, and what else the kernel
//! unfolds for it (`Elaborator::brought_by`), each definition by path and
//! interface hash. The list alone isn't enough: a sealed definition's
//! interface hash covers its body, that it is opaque, and what of its own
//! list checking it can meet, but not the rest of that list, which the proof
//! may meet (SW-9114). The record holds each definition's list and whether
//! it is opaque, and is refused unless a statement's list is the one it has
//! now followed by helpers of the record. The lists are given to the kernel
//! before the trusted admission, which works the transparency sets out from
//! them again.
//!
//! **At a hit** (D4021), before anything changes: the seal and the build
//! (V3, V4); every declaration the record names is there, final, not a
//! stand-in and not unfinished, with the interface hash it had (V2); the
//! statements the record was made with hash as the ones just checked do
//! (V1); every file the record included has the text it had, and every
//! question it asked has the answer it had (as a namespace entry's are
//! checked). Then the helpers are declared and every proof admitted through
//! the kernel's trusted admission (`check::admit_trusted_def`,
//! `check::admit_trusted_group`), and the rest is put back, the included
//! files and the questions too: they go into the unit's include trace and
//! the namespace's recording, so the namespace's entry written afterwards
//! lists them as if the proofs had been elaborated (SW-6350). A refusal is
//! undone and the proof elaborated. `check --recheck` reads no record.
//! The record's warnings include its lints, which aren't found again:
//! some read facts noted while the proof was elaborated.
//!
//! **What a namespace entry's `PreOut` keeps, against a replay.** Each of
//! its fields is either put back by replay or doesn't depend on proofs:
//! - `includes` and `questions`: in the record, checked and put back
//!   (above).
//! - `needs_files`, `dots`, `equations`: the namespace's `Needs`, found
//!   from its syntax by the dependency pass before anything is elaborated
//!   (`module.rs`, `dependencies`), so the same whether a proof is
//!   elaborated or replayed.
//! - `library`: the roots those needs name and the library reach, set from
//!   the same needs (`set_library_reach`), with their keys; the same. A
//!   library file loaded part way through (by a proof, say) is no part of
//!   it: the entry isn't written then (`namespace_parts`), and such a
//!   file's declarations aren't private to the proof, so no record holds
//!   them.
//!
//! **`check --verify-cache`** reads the record, elaborates the proof
//! anyway, and compares the record it would write with the one kept: a
//! difference is `E-CACHE-STALE`, and so is a record kept for a proof
//! that now fails or can't be recorded (SW-6349 finding 3). Verifying
//! replays nothing, so it never sees a session in which earlier proofs
//! were replayed; two other checks cover that. A namespace entry written
//! after a walk with replays is compared with the one verifying writes
//! (`an_entry_written_after_a_replay_keeps_the_proofs_includes`), and in
//! an ordinary warm check the read lists (`shadow.rs`) compare every
//! component checked after earlier replays with what its list held.

use std::cell::RefCell;

use super::*;
use crate::state::Logs;
use stitchwort_syntax::ast::Decl;

/// Part of every record's key: a change to what a record holds or how it
/// is written bumps it.
const RECORD_FORMAT: u32 = 11;

/// The prefix of a proof record's unit, before its first theorem's path.
pub const UNIT_PREFIX: &str = "pr.";

/// A record's unit, key, statement hashes, origin (the file and the extent
/// of the component's text, from whose start its positions count), and,
/// under `STITCHWORT_CACHE_DEBUG`, a hash of each part of its key.
type RecordKey = (String, Key, Vec<Key>, (FileId, u32, u32), String);

/// A record's key being hashed: all of it, and, when `debugging`, each
/// named part on its own, so that a miss can say which part differs from
/// another run's.
struct KeyParts {
    all: blake3::Hasher,
    debugging: bool,
    part: blake3::Hasher,
    parts: Vec<String>,
}

impl KeyParts {
    fn new(debugging: bool) -> Self {
        KeyParts {
            all: blake3::Hasher::new(),
            debugging,
            part: blake3::Hasher::new(),
            parts: Vec::new(),
        }
    }

    fn part(&mut self, bytes: &[u8]) {
        for h in std::iter::once(&mut self.all).chain(self.debugging.then_some(&mut self.part)) {
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        }
    }

    /// Ends the part named `name`.
    fn end(&mut self, name: &str) {
        if self.debugging {
            let h = std::mem::replace(&mut self.part, blake3::Hasher::new()).finalize();
            self.parts.push(format!("{name} {}", &h.to_hex()[..8]));
        }
    }
}

/// A theorem component whose proof may come from a record or go to one:
/// made where its proof is about to be elaborated, and settled once its
/// status is known ([`Elaborator::finish_proof_record`]).
pub(crate) struct ProofPending {
    unit: String,
    /// What the record is looked up under: its own key with the read list
    /// that held at the start of the component ([`filed_under`]); `None`
    /// if no list held, when no record can fit.
    key: Option<Key>,
    /// The record's own key: its text and statements, with the build.
    own: Key,
    /// The definitions and data types there were before the statements.
    base: (usize, usize),
    /// How many of the component's own definitions came before its proofs.
    statements: usize,
    statement_hashes: Vec<Key>,
    origin: (FileId, u32, u32),
    /// The members' items, in order.
    items: Vec<usize>,
    tables: state::TablesMark,
    table_logs: state::TablesPositions,
    scope_logs: crate::scope::Positions,
    /// How long the unit's include trace was before the proofs: what they
    /// included is the rest.
    includes_from: usize,
    /// How many time functions the namespace had asked for before the proofs
    /// (`Elaborator::times_asked`): the rest are theirs.
    times_from: usize,
    /// Replayed from a record: nothing to write.
    replayed: bool,
    /// The proof is of the statement read again (`statement_again.rs`), so
    /// `statement_hashes` aren't of what it proves.
    of_another_statement: std::cell::Cell<bool>,
    /// How many library files were loaded before the proofs: a proof that
    /// loads one isn't recorded (the key covers only the reach).
    library_loaded: usize,
    /// How many of the component's diagnostics came before its proofs
    /// (the statements'), which are made fresh at every run.
    skip: usize,
    /// In verify mode, the record found, to compare with the one this
    /// check would write.
    found: Option<Vec<u8>>,
    /// The diagnostics elaborating the component gave, once it has
    /// returned with no error.
    warnings: RefCell<Option<Vec<(usize, Diagnostic)>>>,
}

/// The key a record is filed under: its own (`own`, its text, statements
/// and build) and the hash of the component's read list (`shadow.rs`)
/// written by the same check. A list is looked up by the component's text
/// and asked again before the component is checked; only when every
/// answer holds is its hash known, and so the record found. That is
/// stage 4's rule (cache-end-state.md §7): a proof is replayed when its
/// text, its statements and every answer it read are unchanged, wherever
/// the edit was.
fn filed_under(own: &Key, list: &Key) -> Key {
    let mut h = blake3::Hasher::new();
    h.update(own);
    h.update(list);
    *h.finalize().as_bytes()
}

/// A record's own definition, read.
struct RecordDef {
    name: Name,
    path: Name,
    theorem: bool,
    opaque: bool,
    span: Span,
    ty: Term,
    body: Term,
    group: Vec<usize>,
    /// The opaque definitions its body may unfold, as the kernel was given
    /// them (`check::set_unfolding`): a statement's are the ones worked out
    /// for it before its proof, then helpers of the proof.
    unfolding: Vec<DefId>,
    hash: Option<ContentHash>,
}

/// A record, read and validated, before anything is changed.
struct RecordIn {
    defs: Vec<RecordDef>,
    tables: state::TablesDelta,
    names: Vec<(String, usize, Span)>,
    imports: Vec<ImportMark>,
    helpers: Vec<(usize, usize)>,
    warnings: Vec<(usize, Diagnostic)>,
    includes: Vec<(String, Key)>,
    questions: Vec<(Question, Key)>,
    times: Vec<DefId>,
}

/// How a statement is hashed: other declarations by path and interface
/// hash, the component's own by their place, positions left out.
struct StatementRefs<'g> {
    g: &'g Ev<'g>,
    base: (usize, usize),
    /// Why a declaration it mentions has no hash.
    failed: Option<String>,
}

impl codec::Refs for StatementRefs<'_> {
    fn def(&mut self, w: &mut Writer, id: DefId) {
        if id.0 >= self.base.0 {
            w.u8(0);
            w.usize(id.0 - self.base.0);
            return;
        }
        w.u8(1);
        let path = self.g.def(id).path();
        w.str(path);
        match hashed(path, interface_hash(self.g, id)) {
            Ok(h) => w.raw(&h.0),
            Err(why) => self.failed = Some(why),
        }
    }

    fn data(&mut self, w: &mut Writer, id: DataId) {
        if id.0 >= self.base.1 {
            w.u8(0);
            w.usize(id.0 - self.base.1);
            return;
        }
        w.u8(1);
        let path = self.g.data(id).path();
        w.str(path);
        match hashed(path, data_hash(self.g, id)) {
            Ok(h) => w.raw(&h.0),
            Err(why) => self.failed = Some(why),
        }
    }

    fn span(&mut self, _: &mut Writer, _: Span) {}

    fn span_after(&mut self, _: &mut Writer, _: Span, _: &mut u32) {}
}

impl Elaborator {
    /// `check --verify-cache` (D2802): from now on nothing is replayed from
    /// the check cache and no namespace is left out; each namespace and
    /// each theorem with a proof record is elaborated, and what the cache
    /// holds for it is compared with the result: a namespace entry or proof
    /// record that differs is `E-CACHE-STALE`. Nothing is written.
    pub fn set_verify_cache(&mut self, on: bool) {
        self.options.verify_cache = on;
    }

    /// Whether [`Self::set_verify_cache`] is on.
    pub fn verifies_cache(&self) -> bool {
        self.options.verify_cache
    }

    /// For tests: each proof record written from now on holds a warning
    /// its theorem never gave (`W-TEST-CORRUPT`), as a record made wrong
    /// would, so that replaying it shows, and verifying it differs.
    #[doc(hidden)]
    pub fn corrupt_proof_records(&mut self) {
        self.options.corrupt_proof_records = true;
    }

    /// Whether the component being checked, `members` with statements
    /// `ids` made from `base` on, may have a proof record: if so, what its
    /// record is filed under, and, outside verify mode and `--recheck`,
    /// whether one fits. `Some` with the proofs' diagnostics if a record was
    /// replayed (the component is then checked); `None` to elaborate them,
    /// with the record to write noted for [`Self::finish_proof_record`].
    pub(crate) fn proof_record_start(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        ids: &[DefId],
        base: (usize, usize),
        skip: usize,
    ) -> Option<Vec<(usize, Diagnostic)>> {
        self.unit.module.proof_pending = None;
        // The record's key and its replay read for the cache, not for the
        // component's elaboration: no part of its read list (`crate::reads`).
        let paused = self.kernel.env.pause_reads();
        let saved = crate::reads::take();
        let found = self.proof_record_start_unrecorded(members, ids, base, skip);
        if let Some(saved) = saved {
            crate::reads::resume(saved);
        }
        self.kernel.env.resume_reads(paused);
        found
    }

    fn proof_record_start_unrecorded(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        ids: &[DefId],
        base: (usize, usize),
        skip: usize,
    ) -> Option<Vec<(usize, Diagnostic)>> {
        // A record holds what the logs hold (as `def_record_start`'s).
        if !self.session.journal.is_open() {
            return None;
        }
        let (unit, own, statement_hashes, origin, parts) =
            self.proof_record_key(members, ids, base)?;
        self.scope.begin_component_uses();
        let mut pending = ProofPending {
            unit,
            key: (self.unit.module.shadow_hit.as_ref()).map(|list| filed_under(&own, list)),
            own,
            base,
            statements: self.kernel.env.def_count() - base.0,
            statement_hashes,
            origin,
            items: members.iter().map(|(item, ..)| *item).collect(),
            // A row the proofs write for a statement is one for an older
            // declaration, which a record can't hold.
            tables: self.tables.mark(self.ids()),
            table_logs: self.tables.positions(),
            scope_logs: self.scope.positions(),
            includes_from: self.unit.include_trace.borrow().len(),
            times_from: self.times_asked_len(),
            replayed: false,
            of_another_statement: std::cell::Cell::new(false),
            library_loaded: self.loaded_library_files().len(),
            skip,
            found: None,
            warnings: RefCell::new(None),
        };
        let store = self.options.check_cache.clone().expect("a cache is set");
        let found = (pending.key.as_ref()).and_then(|key| store.read(&pending.unit, key));
        if found.is_none() {
            let why = match pending.key {
                Some(_) => "no record under its key",
                None => "its read list has another answer, or there is none",
            };
            debug(&format!("{}: {why} ({parts})", pending.unit));
        }
        if self.options.verify_cache {
            // Only a record a plain check would replay can be stale: one
            // whose files or dependencies changed is a miss there.
            pending.found = found.filter(|bytes| {
                let holds = self.proof_record_holds(&pending, bytes, store.salt(&pending.unit));
                self.session.cache_stats.verify_not_held += usize::from(!holds);
                holds
            });
        } else if let Some(bytes) = found
            && !self.options.recheck
        {
            match self.replay_proof_record(&pending, &bytes, store.salt(&pending.unit)) {
                Ok(warnings) => {
                    self.session.cache_stats.proof_hits += 1;
                    debug(&format!("{}: replayed", pending.unit));
                    pending.replayed = true;
                    self.unit.module.proof_pending = Some(Rc::new(pending));
                    return Some(warnings);
                }
                Err(Bad(why)) => debug(&format!("{}: a miss: {why}", pending.unit)),
            }
        }
        self.session.cache_stats.proof_misses += 1;
        self.session.project.start_proof_recording();
        self.unit.module.proof_pending = Some(Rc::new(pending));
        None
    }

    /// After `group_checked` returned `found` for the component being
    /// checked: kept with its record to write, if it gave no error.
    /// Whether the component being checked took its proofs from a record,
    /// whose diagnostics hold its lints: they read facts noted while the
    /// proofs were elaborated, which replay doesn't note.
    pub(crate) fn proofs_replayed(&self) -> bool {
        self.unit
            .module
            .proof_pending
            .as_ref()
            .is_some_and(|p| p.replayed)
    }

    /// The proof being checked is of the statement read again: it gets no
    /// record, whose key has the statement as first read.
    pub(crate) fn proof_not_recorded(&self) {
        if let Some(pending) = &self.unit.module.proof_pending {
            pending.of_another_statement.set(true);
        }
    }

    pub(crate) fn note_proof_diagnostics(&self, found: &[(usize, Diagnostic)]) {
        let Some(pending) = &self.unit.module.proof_pending else {
            return;
        };
        if !found.iter().any(|(_, d)| d.severity == Severity::Error) {
            *pending.warnings.borrow_mut() = found.get(pending.skip..).map(<[_]>::to_vec);
        }
    }

    /// Once the component's status is known: writes its proof record if it
    /// was elaborated and `checked` (no error, no open goal, not relying on
    /// one), or in verify mode compares it with the one kept, giving
    /// `E-CACHE-STALE` if they differ. `list` is the hash of the read list
    /// the component now has in the cache ([`Self::shadow_finish`]): a
    /// record is filed under it, so without one none is written.
    pub(crate) fn finish_proof_record(
        &mut self,
        checked: bool,
        list: Option<Key>,
    ) -> Option<Diagnostic> {
        let pending = self.unit.module.proof_pending.take()?;
        if pending.replayed {
            return None;
        }
        let questions = self.session.project.take_proof_recording()?;
        // A cancelled check isn't a result.
        if self.kernel.machine.budget.cancelled() {
            return None;
        }
        // `check --verify-cache`: a record kept where checking now makes
        // none (the proof fails, relies on a goal, or can't be recorded) is
        // as stale as one that differs.
        let none_now = |this: &mut Self, why: &str| {
            pending.found.as_ref()?;
            Some(this.proof_stale(&pending, why))
        };
        if !checked {
            return none_now(self, "checking the proof now fails or leaves a goal");
        }
        if pending.of_another_statement.get() {
            self.session.cache_stats.proof_uncacheable += 1;
            return none_now(self, "the proof is of its statement read again");
        }
        let Some(warnings) = pending.warnings.borrow_mut().take() else {
            return none_now(self, "checking the proof now gives an error");
        };
        let store = self.options.check_cache.clone().expect("a cache is set");
        let salt = store.salt(&pending.unit);
        // In verify mode the record is compared with the one found, under
        // the key it was found under; otherwise it is filed under the list
        // just written.
        let key = match (self.options.verify_cache, pending.key, list) {
            (true, Some(key), _) => key,
            (true, None, _) => return None,
            (false, _, Some(list)) => filed_under(&pending.own, &list),
            (false, _, None) => {
                debug(&format!("{}: no read list, so no record", pending.unit));
                self.session.cache_stats.proof_uncacheable += 1;
                return None;
            }
        };
        let bytes = match self.encode_proof_record(&pending, &key, &warnings, &questions, salt) {
            Ok(bytes) => bytes,
            Err(why) => {
                debug(&format!("{}: can't be recorded: {why}", pending.unit));
                self.session.cache_stats.proof_uncacheable += 1;
                return none_now(self, "what checking the proof now gives can't be recorded");
            }
        };
        if self.options.verify_cache {
            let found = pending.found.as_ref()?;
            if *found == bytes {
                return None;
            }
            return Some(self.proof_stale(&pending, "it isn't what checking it gives"));
        }
        store.write(&pending.unit, &key, &bytes);
        self.session.cache_stats.proof_written += 1;
        None
    }

    /// `E-CACHE-STALE` for `pending`'s record, kept in the cache, which
    /// `why` isn't what a plain check would have replayed.
    fn proof_stale(&mut self, pending: &ProofPending, why: &str) -> Diagnostic {
        self.session.cache_stats.proof_stale += 1;
        let path = self.kernel.def(DefId(pending.base.0)).path().to_string();
        Diagnostic::error(
            "E-CACHE-STALE",
            format!("the check cache's record of `{path}`'s proof is stale: {why}"),
        )
        .with_note(format!(
            "the cache's record (unit `{}`) would have been used in its place; \
             `check --no-cache` is the full check",
            pending.unit
        ))
    }

    /// The record of the component `members`, if it may have one.
    fn proof_record_key(
        &self,
        members: &[(usize, &Decl, &[Decl])],
        ids: &[DefId],
        base: (usize, usize),
    ) -> Option<RecordKey> {
        let ns = self.unit.module.namespace.as_deref()?;
        self.unit.module.closure.as_deref()?;
        if !self.cache_usable()
            || self.unit.loading_prelude
            || !self.library_stack_is_empty()
            || self.interface_pass_of(ns)
            || self.present.nav.is_some()
            || self.options.skip_theorems.contains_key(ns)
            || self.carried_anything()
            || !members.iter().all(|(_, s, _)| deferral::may_defer(s))
        {
            return None;
        }
        let store = self.options.check_cache.as_ref()?;
        let module = &self.unit.module;
        let file = module.items[members[0].0].file;
        if members
            .iter()
            .any(|(item, ..)| module.items[*item].file != file)
        {
            return None;
        }
        let file_id = module.files.get(file)?.id?;
        let spans = || {
            (members.iter())
                .flat_map(|(_, s, eqs)| std::iter::once(s.span()).chain(eqs.iter().map(Decl::span)))
        };
        let origin = (
            file_id,
            spans().map(|s| s.start).min()?,
            spans().map(|s| s.end).max()?,
        );
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);
        // Every declaration made so far in the component: the statements,
        // and what elaborating them made (a `match` lifted out of one).
        if ids.iter().any(|id| id.0 < base.0) {
            return None;
        }
        let mut statement_hashes = Vec::with_capacity(ids.len());
        for id in (base.0..g.env.def_count()).map(DefId) {
            let mut refs = StatementRefs {
                g,
                base,
                failed: None,
            };
            let mut terms = TermWriter::by_content();
            let def = g.def(id);
            let ty = terms.term(&mut refs, def.ty()).ok()?;
            let body = match def.body() {
                Some(body) => terms.term(&mut refs, body).ok()?,
                None => u32::MAX,
            };
            // What the proof may unfold: the list in order, and what else
            // that brings, which the hashes of the listed don't say. The
            // same term checks or not by it.
            let mut unfolding = Writer::default();
            for ids in [&def.unfolding()[..], &self.brought_by(def.unfolding())] {
                unfolding.usize(ids.len());
                for &unfolded in ids {
                    codec::Refs::def(&mut refs, &mut unfolding, unfolded);
                }
            }
            if let Some(why) = refs.failed {
                debug(&format!("{}: no proof record: {why}", def.path()));
                return None;
            }
            let mut h = blake3::Hasher::new();
            h.update(def.path().as_bytes());
            h.update(&[
                u8::from(def.theorem()),
                def.state() as u8,
                u8::from(def.opaque()),
            ]);
            for s in &terms.strings {
                h.update(s.as_bytes());
                h.update(&[0]);
            }
            h.update(&terms.nodes.bytes);
            h.update(&ty.to_le_bytes());
            h.update(&body.to_le_bytes());
            h.update(&unfolding.bytes);
            statement_hashes.push(*h.finalize().as_bytes());
        }
        let mut k = KeyParts::new(cache_debug());
        k.part(b"stitchwort check cache: proof record");
        k.part(&FORMAT.to_le_bytes());
        k.part(&RECORD_FORMAT.to_le_bytes());
        k.part(self.namespace_modes().as_bytes());
        k.part(&self.library_interface());
        k.part(store.compiler().as_bytes());
        k.part(ns.as_bytes());
        k.end("build");
        // What the namespace's key covers but its own text, everything
        // checked before, and which of that is written above the
        // component (the blunt key's K1 and K4) are on its read list
        // instead: the list's hash is part of the key it is filed under
        // (`filed_under`).
        // K2: the component itself, with its positions relative to its
        // start, which is where the record's positions are measured from.
        k.part(module.files[file].name.as_bytes());
        for (item, signature, equations) in members {
            for layout in [
                stitchwort_syntax::equivalence::value_layout(*signature, file_id, origin.1),
                stitchwort_syntax::equivalence::value_layout(*equations, file_id, origin.1),
            ] {
                k.part(layout.as_bytes());
            }
            for dep in &module.items[*item].deps {
                k.part(module.items[dep.item].name.as_bytes());
                k.part(&[u8::from(dep.in_header), u8::from(dep.speculative.is_some())]);
            }
        }
        for id in ids {
            k.part(g.def(*id).path().as_bytes());
        }
        k.end("source");
        // K3: the statements just checked.
        for s in &statement_hashes {
            k.part(s);
        }
        k.end("statements");
        let nav = self.nav_tag();
        let unit = format!("{UNIT_PREFIX}{}{nav}", g.def(ids[0]).path());
        let parts = k.parts.join(", ");
        Some((
            unit,
            *k.all.finalize().as_bytes(),
            statement_hashes,
            origin,
            parts,
        ))
    }

    /// The record of what elaborating `pending`'s proofs wrote, with
    /// `warnings`, or why there can be none.
    fn encode_proof_record(
        &self,
        pending: &ProofPending,
        key: &Key,
        warnings: &[(usize, Diagnostic)],
        questions: &[(Question, Key)],
        salt: [u8; 16],
    ) -> Result<Vec<u8>, String> {
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);
        let (base, base_datas) = pending.base;
        let defs = base..g.env.def_count();
        if g.env.data_count() != base_datas {
            return Err("a data type was declared".to_string());
        }
        if self.loaded_library_files().len() != pending.library_loaded {
            return Err("a library file loaded part way through".to_string());
        }
        let member_paths: Vec<String> = (base..base + pending.statements)
            .map(|i| g.def(DefId(i)).path().to_string())
            .collect();
        for id in defs.clone().map(DefId) {
            let def = g.def(id);
            if def.state() != State::Final || def.body().is_none() {
                return Err(format!("`{}` isn't admitted with a body", def.path()));
            }
            if def.instance()
                || def.fold()
                || def.tailrec()
                || def.export()
                || !def.validators().is_empty()
                || def.own_run_body().is_some()
                || def.stated()
                || def.assumption().is_some()
                || g.env.builtins().primitive(id).is_some()
                || g.env.builtins().float_primitive(id).is_some()
            {
                return Err(format!("`{}` has a mark a record can't hold", def.path()));
            }
            // A helper is its proof's own: named under its theorem. What
            // another declaration names first (a library equation, a time
            // function) can't be in a record.
            if id.0 >= base + pending.statements
                && !member_paths.iter().any(|p| {
                    def.path()
                        .strip_prefix(p.as_str())
                        .is_some_and(|r| r.starts_with('.'))
                })
            {
                return Err(format!("`{}` isn't private to the proof", def.path()));
            }
            if def
                .group()
                .as_ref()
                .is_none_or(|group| group.iter().any(|m| m.0 < base))
            {
                return Err(format!("`{}`'s group is older", def.path()));
            }
        }
        if !bound_builtins(g, base, base_datas).is_empty() {
            return Err("a built-in was bound".to_string());
        }
        let file_names = self.namespace_file_names();
        self.session.paths.borrow_mut().sync(g.env);
        let mut e = Encoding {
            out: Out {
                g,
                own: OwnDefs::since(base),
                base_datas,
                ext_defs: HashMap::default(),
                ext_datas: HashMap::default(),
                deps: Vec::new(),
                paths: self.session.paths.borrow(),
                names: file_names,
                files: Vec::new(),
                file_ids: HashMap::default(),
                problem: None,
                digest: false,
                span_bytes: 0,
                stage: None,
                origin: Some(pending.origin),
                foreign_spans: true,
                marked_after_statements: true,
            },
            terms: TermWriter::default(),
            w: Writer::default(),
        };
        e.w.usize(pending.statements);
        for h in &pending.statement_hashes {
            e.w.raw(h);
        }
        e.w.usize(defs.len());
        for id in defs.clone().map(DefId) {
            let def = g.def(id);
            e.str(def.name());
            e.str(def.path());
            e.w.bool(def.theorem());
            e.w.bool(def.opaque());
            e.span(def.span());
            e.term(def.ty());
            e.term(def.body().expect("checked above"));
            let group = def.group().as_ref().expect("checked above");
            e.w.usize(group.len());
            for m in group.iter() {
                e.w.usize(m.0 - base);
            }
            e.w.usize(def.unfolding().len());
            for &unfolded in def.unfolding().iter() {
                e.def(unfolded);
            }
            e.hash(def.path(), def_hash(g, id));
        }
        // The tables' rows and the names, as an entry's write-set holds
        // them (§4.8.3), from just after the statements.
        let table_writes = self
            .tables
            .writes(|pick| vec![(pick(&pending.table_logs), None)]);
        self.tables
            .encode_since(&pending.tables, &table_writes, &mut e, |_| {})?;
        let scope_writes = self
            .scope
            .writes(|pick| vec![(pick(&pending.scope_logs), None)]);
        if !scope_writes.members.is_empty() {
            return Err("a follower was declared".to_string());
        }
        let mut names = Vec::new();
        for (key, old) in &scope_writes.entries {
            if old.is_some() {
                return Err(format!("`{key}` was declared again"));
            }
            match self.scope.stored(key) {
                Some(&(Global::Def(id), span)) if id.0 >= base + pending.statements => {
                    names.push((key.as_str(), id, span));
                }
                // Declared and gone again: nothing to put back.
                None => {}
                Some(_) => return Err(format!("`{key}` isn't a helper of the proof")),
            }
        }
        names.sort_by_key(|(key, ..)| *key);
        e.w.usize(names.len());
        for (key, id, span) in names {
            e.str(key);
            e.def(id);
            e.span(span);
        }
        // The import items the proofs' lookups reached, whichever earlier
        // component reached them too: what `L-UNUSED-IMPORT` asks.
        self.write_import_marks(&mut e.w, &self.scope.component_uses());
        // Which member declared each helper.
        let mut helpers = Vec::new();
        for id in (base + pending.statements..defs.end).map(DefId) {
            if let Some(item) = self.unit.module.def_items.get(&id) {
                let Some(m) = pending.items.iter().position(|i| i == item) else {
                    return Err(format!(
                        "`{}` was declared by another item",
                        g.def(id).path()
                    ));
                };
                helpers.push((id.0 - base, m));
            }
        }
        e.w.usize(helpers.len());
        for (k, m) in helpers {
            e.w.usize(k);
            e.w.usize(m);
        }
        let corrupt = self.options.corrupt_proof_records.then(|| {
            (
                pending.items[0],
                Diagnostic::warning("W-TEST-CORRUPT", "a warning only a corrupt record gives"),
            )
        });
        let warnings: Vec<&(usize, Diagnostic)> = warnings.iter().chain(&corrupt).collect();
        e.w.usize(warnings.len());
        for (item, d) in warnings {
            let Some(m) = pending.items.iter().position(|i| i == item) else {
                return Err("a warning for another item".to_string());
            };
            if !matches!(d.severity, Severity::Warning | Severity::Hint)
                || !d.has_at_most_a_replacement()
            {
                return Err("a message a record can't hold".to_string());
            }
            e.w.usize(m);
            e.w.bool(d.severity == Severity::Hint);
            e.str(d.code);
            e.str(&d.message);
            e.w.usize(d.labels.len());
            for label in &d.labels {
                e.span(label.span);
                e.str(&label.message);
            }
            e.w.usize(d.notes.len());
            for note in &d.notes {
                e.str(note);
            }
            e.str(d.replacement_data().unwrap_or_default());
        }
        // What the proofs read besides declarations, which replay checks
        // and then notes as read, for the namespace's entry: the files
        // they included, the questions they asked of the project's
        // namespace list and the time functions they asked for.
        let trace = self.unit.include_trace.borrow();
        let Some(included) = trace.get(pending.includes_from..) else {
            return Err("the include trace was cleared".to_string());
        };
        let includes: BTreeSet<&(String, Key)> = included.iter().collect();
        e.w.usize(includes.len());
        for (path, hash) in includes {
            e.str(path);
            e.w.raw(hash);
        }
        drop(trace);
        e.w.usize(questions.len());
        for (question, answer) in questions {
            let (tag, text) = question.parts();
            e.w.u8(tag);
            e.str(text);
            e.w.raw(answer);
        }
        let times = self.times_asked(pending.times_from);
        e.w.usize(times.len());
        for time in times {
            e.def(time);
        }
        if let Some(why) = e.out.problem.take() {
            return Err(why);
        }
        // Every file a position in the record's own text isn't in, with its
        // text's hash, so a replay misses when one changes.
        let mut ids: Vec<(usize, FileId)> =
            e.out.file_ids.iter().map(|(&id, &i)| (i, id)).collect();
        ids.sort_by_key(|&(i, _)| i);
        let mut foreign = Vec::with_capacity(ids.len());
        for (i, id) in ids {
            let Some(hash) = self.foreign_file_hash(id) else {
                return Err("a position in a file that can't be named".to_string());
            };
            foreign.push((i, hash));
        }
        let mut body = Writer::default();
        body.usize(e.terms.strings.len());
        for s in &e.terms.strings {
            body.str(s);
        }
        body.usize(e.out.files.len());
        for name in &e.out.files {
            body.str(name);
        }
        body.usize(foreign.len());
        for (i, hash) in &foreign {
            body.usize(*i);
            body.raw(hash);
        }
        body.usize(e.terms.node_count());
        body.raw(&e.terms.nodes.bytes);
        body.raw(&e.w.bytes);
        let store = self.options.check_cache.as_ref().expect("a cache is set");
        let stamp = Stamp {
            kernel: store.kernel().to_string(),
            compiler: store.compiler().to_string(),
            interface: self.library_interface(),
            exact: true,
            digest: [0; 32],
        };
        Ok(seal(key, salt, &stamp, &e.out.deps, &body.bytes))
    }

    /// Whether the record `bytes` passes every check
    /// [`Self::replay_proof_record`] makes before it admits anything.
    fn proof_record_holds(&self, pending: &ProofPending, bytes: &[u8], salt: [u8; 16]) -> bool {
        let store = self.options.check_cache.clone().expect("a cache is set");
        let Some(key) = &pending.key else {
            return false;
        };
        let Ok((stamp, deps, body)) = open(bytes, key, salt) else {
            return false;
        };
        self.exact_hit(&stamp, &*store).is_ok()
            && self.read_proof_record(pending, &deps, body).is_ok()
    }

    /// Replays the record `bytes` for `pending`'s component, whose
    /// statements were just checked: its diagnostics. On a problem found
    /// before admission, or any refusal by the kernel, nothing has changed:
    /// the helpers are forgotten, and a refused trusted group leaves its
    /// members as they were (`check::admit_trusted_group`), so the
    /// statements, admitted last, stay pending for the proof to be
    /// elaborated (SW-6416).
    fn replay_proof_record(
        &mut self,
        pending: &ProofPending,
        bytes: &[u8],
        salt: [u8; 16],
    ) -> Read<Vec<(usize, Diagnostic)>> {
        let store = self.options.check_cache.clone().expect("a cache is set");
        let Some(key) = &pending.key else {
            return bad("no read list held");
        };
        let (stamp, deps, body) = open(bytes, key, salt)?;
        // V3, V4.
        self.exact_hit(&stamp, &*store)?;
        let record = self.read_proof_record(pending, &deps, body)?;
        let (base, base_datas) = pending.base;
        let mark = self.kernel.mark();
        let admitted = self.admit_proof_record(pending, &record.defs);
        if let Err(why) = admitted {
            if !self.kernel.machine.budget.cancelled() {
                self.session.cache_stats.refused += 1;
            }
            self.forget_globals_since(&mark);
            let ids = state::Ids {
                defs: base + pending.statements,
                datas: base_datas,
            };
            self.session.owners.truncate(ids);
            self.session.paths.get_mut().truncate(ids);
            return Err(why);
        }
        let mut hashes = self.kernel.caches.hashes.borrow_mut();
        for (k, def) in record.defs.iter().enumerate() {
            if let Some(h) = def.hash {
                hashes.insert(HashKey::Def(DefId(base + k)), h);
            }
        }
        drop(hashes);
        self.tables.replay(record.tables, &self.session.owners);
        for (key, k, span) in &record.names {
            self.scope
                .insert(key, Global::Def(DefId(base + k)), *span, false);
        }
        self.replay_import_marks(&record.imports);
        for (k, m) in record.helpers {
            self.unit.module.note_def(DefId(base + k), pending.items[m]);
        }
        // Read as elaborating the proofs would have, so that the
        // namespace's entry written after this lists them.
        self.unit.include_trace.borrow_mut().extend(record.includes);
        for (question, _) in &record.questions {
            self.session.project.note_asked(question);
        }
        self.note_times_asked(&record.times);
        Ok(record.warnings)
    }

    /// The record `body` read against this session: every dependency is
    /// there as it was (V2), and the statements are the ones just checked
    /// (V1).
    fn read_proof_record(
        &self,
        pending: &ProofPending,
        deps: &[Dep],
        body: &[u8],
    ) -> Read<RecordIn> {
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);
        let (base, base_datas) = pending.base;
        if g.env.def_count() != base + pending.statements || g.env.data_count() != base_datas {
            return bad("the statements made other declarations");
        }
        // V2.
        self.session.paths.borrow_mut().sync(g.env);
        let paths = self.session.paths.borrow();
        let mut ext_defs = vec![DefId(usize::MAX); deps.len()];
        let mut ext_datas = vec![DataId(usize::MAX); deps.len()];
        for (i, (kind, path, hash)) in deps.iter().enumerate() {
            let found = match kind {
                0 => paths.unique_def(path).map(DefId).and_then(|id| {
                    ext_defs[i] = id;
                    let def = g.def(id);
                    let usable = def.state() == State::Final
                        && def.assumption().is_none()
                        && !self.tables.is_unfinished(HashKey::Def(id));
                    usable.then(|| interface_hash(g, id))
                }),
                1 => paths.unique_data(path).map(DataId).and_then(|id| {
                    ext_datas[i] = id;
                    let usable = g.data(id).state() == State::Final
                        && !self.tables.is_unfinished(HashKey::Data(id));
                    usable.then(|| data_hash(g, id))
                }),
                _ => return bad("an unknown kind of dependency"),
            };
            if let Some(Err(why)) = found {
                return bad(hashing_stopped(path, why));
            }
            if found != Some(Ok(Some(*hash))) {
                return bad(format!("`{path}` isn't what the record was made with"));
            }
        }
        drop(paths);
        let mut r = Reader::new(body);
        let strings = Terms::read_strings(&mut r)?;
        let file_ids: HashMap<String, FileId> = self
            .namespace_file_names()
            .into_iter()
            .map(|(id, name)| (name, id))
            .collect();
        let n = r.count(1)?;
        let mut files = Vec::with_capacity(n);
        for _ in 0..n {
            let name = r.string()?;
            match file_ids.get(&name) {
                Some(&id) => files.push(id),
                None => return bad(format!("no file `{name}`")),
            }
        }
        let n = r.count(33)?;
        let mut foreign = Vec::with_capacity(n);
        for _ in 0..n {
            let Some(&id) = files.get(r.usize()?) else {
                return bad("a file out of range");
            };
            foreign.push((id, r.array::<32>()?));
        }
        self.foreign_hashes_unchanged(&foreign)?;
        let node_count = r.count(1)?;
        let (file, start, _) = pending.origin;
        let mut body = Body {
            r,
            terms: Terms {
                nodes: Vec::new(),
                strings,
            },
            refs: In {
                base_defs: base,
                base_datas,
                n_defs: usize::MAX >> 2,
                n_datas: 0,
                ext_defs,
                ext_datas,
                files,
                origin: Some((file, start)),
            },
        };
        let Body { r, terms, refs } = &mut body;
        terms.read_nodes(r, refs, node_count)?;
        // V1.
        if body.count()? != pending.statements {
            return bad("other statements");
        }
        for h in &pending.statement_hashes {
            if body.r.array::<32>()? != *h {
                return bad("a statement isn't the one checked now");
            }
        }
        let n = body.count()?;
        if n < pending.statements {
            return bad("fewer definitions than statements");
        }
        let mut defs = Vec::with_capacity(n);
        for k in 0..n {
            let def = RecordDef {
                name: body.str()?,
                path: body.str()?,
                theorem: body.r.bool()?,
                opaque: body.r.bool()?,
                span: body.span()?,
                ty: body.term()?,
                body: body.term()?,
                group: {
                    let m = body.count()?;
                    let mut group = Vec::with_capacity(m);
                    for _ in 0..m {
                        let i = body.r.usize()?;
                        if i >= n {
                            return bad("a group member out of range");
                        }
                        group.push(i);
                    }
                    group
                },
                unfolding: {
                    let m = body.count()?;
                    let mut unfolding = Vec::with_capacity(m);
                    for _ in 0..m {
                        let id = body.def()?;
                        if id.0 >= base + n {
                            return bad("an unfolded definition out of range");
                        }
                        unfolding.push(id);
                    }
                    unfolding
                },
                hash: body.hash()?,
            };
            if !def.group.contains(&k) {
                return bad("a definition outside its own group");
            }
            if k < pending.statements {
                let fresh = g.def(DefId(base + k));
                if **fresh.path() != *def.path
                    || fresh.theorem() != def.theorem
                    || fresh.opaque() != def.opaque
                {
                    return bad("a statement isn't the one checked now");
                }
                let helper = |id: &DefId| id.0 >= base + pending.statements;
                let rest = def.unfolding.strip_prefix(&fresh.unfolding()[..]);
                if !rest.is_some_and(|rest| rest.iter().all(helper)) {
                    return bad("a statement unfolds other definitions now");
                }
            }
            defs.push(def);
        }
        // Every reference to the record's own definitions is in range.
        for def in &defs {
            let (mut def_out, mut data_out) = (false, false);
            for t in [&def.ty, &def.body] {
                codec::references(t, &mut |id| def_out |= id.0 >= base + n, &mut |d| {
                    data_out |= d.0 >= base_datas
                });
            }
            if def_out || data_out {
                return bad("a reference out of range");
            }
        }
        let tables = state::Tables::decode(&mut body, |_| Ok(()))?;
        if !tables.tests.is_empty() || !tables.abilities.is_empty() {
            return bad("a record with tests or abilities");
        }
        let mut names = Vec::new();
        for _ in 0..body.count()? {
            let key = body.string()?;
            let id = body.def()?;
            if id.0 < base + pending.statements || id.0 >= base + n {
                return bad("a name for something not the record's");
            }
            if self.scope.get(&key).is_some() {
                return bad(format!("`{key}` is in scope already"));
            }
            names.push((key, id.0 - base, body.span()?));
        }
        let imports = Self::read_import_marks(&mut body.r)?;
        let mut helpers = Vec::new();
        for _ in 0..body.count()? {
            let k = body.r.usize()?;
            let m = body.r.usize()?;
            if k < pending.statements || k >= n || m >= pending.items.len() {
                return bad("a helper out of range");
            }
            helpers.push((k, m));
        }
        let mut warnings = Vec::new();
        for _ in 0..body.count()? {
            let m = body.r.usize()?;
            let Some(&item) = pending.items.get(m) else {
                return bad("a warning for an item out of range");
            };
            let hint = body.r.bool()?;
            let code = static_code(&body.string()?);
            let message = body.string()?;
            let mut d = if hint {
                Diagnostic::hint(code, message)
            } else {
                Diagnostic::warning(code, message)
            };
            for _ in 0..body.count()? {
                let span = body.span()?;
                d = d.with_label(span, body.string()?);
            }
            for _ in 0..body.count()? {
                d = d.with_note(body.string()?);
            }
            d = super::with_replacement(d, body.string()?);
            warnings.push((item, d));
        }
        let mut includes = Vec::new();
        for _ in 0..body.count()? {
            includes.push((body.string()?, body.r.array::<32>()?));
        }
        let mut questions = Vec::new();
        for _ in 0..body.count()? {
            let tag = body.r.u8()?;
            let Some(question) = Question::from_parts(tag, body.string()?) else {
                return bad("an unknown question about the project's namespaces");
            };
            questions.push((question, body.r.array::<32>()?));
        }
        let mut times = Vec::new();
        for _ in 0..body.count()? {
            times.push(body.def()?);
        }
        if !body.r.done() {
            return bad("bytes after the record");
        }
        self.files_unchanged(&includes)?;
        self.answers_unchanged(&questions)?;
        Ok(RecordIn {
            defs,
            tables,
            names,
            imports,
            helpers,
            warnings,
            includes,
            questions,
            times,
        })
    }

    /// Declares the record's helpers and admits every proof, in an order
    /// where what each group's bodies name of the record is admitted first,
    /// through the kernel's trusted admission. The order is worked out
    /// before the kernel is called ([`admission_order`]), and the statements'
    /// groups come last: a statement is older than the caller's mark, so
    /// its body, once admitted, can't be undone, and a refusal before that
    /// leaves only helpers, which the mark removes.
    fn admit_proof_record(&mut self, pending: &ProofPending, defs: &[RecordDef]) -> Read<()> {
        let base = pending.base.0;
        let refused = |d: Diagnostic| {
            let detail = d
                .labels
                .first()
                .map(|l| format!(" ({})", l.message))
                .unwrap_or_default();
            Bad(format!("refused: {}{detail}", d.message))
        };
        // What checking the statements made final already (a `match`
        // lifted out of one) is the session's own.
        let done: Vec<bool> = (0..defs.len())
            .map(|k| {
                k < pending.statements && self.kernel.def(DefId(base + k)).state() == State::Final
            })
            .collect();
        for step in admission_order(base, pending.statements, defs, done)? {
            match step {
                Step::Declare(k) => {
                    let def = &defs[k];
                    let id = self
                        .kernel_op(|g| {
                            kernel::admit_trusted_def(
                                g,
                                &def.name,
                                &def.path,
                                &def.ty,
                                def.theorem,
                                def.span,
                            )
                        })
                        .map_err(refused)?;
                    if id.0 != base + k {
                        return bad("a helper declared out of order");
                    }
                    if def.opaque {
                        kernel::mark_opaque(&mut self.kernel, id);
                    }
                    if !def.unfolding.is_empty() {
                        kernel::set_unfolding(&mut self.kernel, id, &def.unfolding);
                    }
                }
                Step::Admit(k) => {
                    let members: Vec<(DefId, Term)> = (defs[k].group.iter())
                        .map(|&m| (DefId(base + m), defs[m].body.clone()))
                        .collect();
                    // A statement unfolds the helpers of its proof too, which
                    // are all admitted by now. A refusal puts its own list
                    // back, for the proof to be elaborated under.
                    let before: Vec<(DefId, Rc<[DefId]>)> = (defs[k].group.iter())
                        .filter(|&&m| m < pending.statements)
                        .map(|&m| {
                            let id = DefId(base + m);
                            (id, self.kernel.def(id).unfolding().clone())
                        })
                        .collect();
                    for (id, _) in &before {
                        kernel::set_unfolding(&mut self.kernel, *id, &defs[id.0 - base].unfolding);
                    }
                    let admitted = self.kernel_op(|g| kernel::admit_trusted_group(g, &members));
                    if let Err(d) = admitted {
                        for (id, unfolding) in &before {
                            kernel::set_unfolding(&mut self.kernel, *id, unfolding);
                        }
                        return Err(refused(d));
                    }
                }
            }
        }
        Ok(())
    }
}

/// A step of a proof record's admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    /// Declare helper `k` (its type).
    Declare(usize),
    /// Admit the group whose first member is `k`.
    Admit(usize),
}

/// The order a proof record's definitions `defs` (numbered from `base`,
/// the first `statements` of them declared already, `done` those final
/// already) are declared and admitted in, worked out with no kernel
/// calls. One helper's type may name another (`%match1` in `%match2`'s
/// type, say), and a trusted declaration only accepts a type that names
/// finished definitions, so helpers are declared and admitted in
/// dependency order rather than all the types first (a group also after
/// what its members unfold, which must be final then); but always in id
/// order, since the kernel gives each the next id. Every helper's group
/// comes before the statements' groups, and there is at most one of
/// those: a record that can't be ordered so is refused.
fn admission_order(
    base: usize,
    statements: usize,
    defs: &[RecordDef],
    mut done: Vec<bool>,
) -> Read<Vec<Step>> {
    let mut declared: Vec<bool> = (0..defs.len()).map(|k| k < statements).collect();
    let mut steps = Vec::new();
    let names_done = |term: &Term, done: &[bool], allowed: &[usize]| {
        let mut ready = true;
        codec::references(
            term,
            &mut |id| {
                if id.0 >= base {
                    let j = id.0 - base;
                    ready &= done.get(j).copied().unwrap_or(false) || allowed.contains(&j);
                }
            },
            &mut |_| {},
        );
        ready
    };
    let group_ready = |k: usize, done: &[bool], declared: &[bool]| -> Read<bool> {
        let def = &defs[k];
        if done[k] || def.group.first() != Some(&k) {
            return Ok(false);
        }
        if def
            .group
            .iter()
            .any(|&m| m >= defs.len() || defs[m].group != def.group)
        {
            return bad("members disagree about their group");
        }
        let unfolded = |&m: &usize| {
            (defs[m].unfolding.iter())
                .filter(|id| id.0 >= base)
                .all(|id| done.get(id.0 - base).copied().unwrap_or(false))
        };
        Ok(def.group.iter().all(|&m| declared[m])
            && def.group.iter().all(unfolded)
            && (def.group.iter()).all(|&m| names_done(&defs[m].body, done, &def.group)))
    };
    // The helpers, declared in id order, each group admitted once it can be.
    let mut next = statements;
    loop {
        let mut progress = false;
        while next < defs.len() && names_done(&defs[next].ty, &done, &[]) {
            steps.push(Step::Declare(next));
            declared[next] = true;
            next += 1;
            progress = true;
        }
        for (k, def) in defs.iter().enumerate().skip(statements) {
            if def.group.iter().any(|&m| m < statements) || !group_ready(k, &done, &declared)? {
                continue;
            }
            steps.push(Step::Admit(k));
            for &m in &def.group {
                done[m] = true;
            }
            progress = true;
        }
        if !progress {
            break;
        }
    }
    // Then the statements' group, last.
    let left: Vec<usize> = (0..defs.len())
        .filter(|&k| !done[k] && defs[k].group.first() == Some(&k))
        .collect();
    match left[..] {
        [] => {}
        [k] if defs[k].group.iter().any(|&m| m < statements)
            && group_ready(k, &done, &declared)? =>
        {
            steps.push(Step::Admit(k));
            for &m in &defs[k].group {
                done[m] = true;
            }
        }
        _ => return bad("groups that can't be ordered with the statements last"),
    }
    if !done.iter().all(|d| *d) {
        return bad("groups that can't be ordered");
    }
    Ok(steps)
}

#[cfg(test)]
mod tests {
    use super::*;
    use stitchwort_core::term::Icit;

    /// A definition of a record numbered from 10, whose type names `ty`
    /// and body names `body` (by number), in group `group`.
    fn def(ty: &[usize], body: &[usize], group: &[usize]) -> RecordDef {
        let naming = |ks: &[usize]| {
            (ks.iter()).fold(Term::Sort(Sort::Prop), |t, &k| {
                Term::App(
                    Rc::new(t),
                    Rc::new(Term::Def(DefId(10 + k))),
                    Icit::Explicit,
                )
            })
        };
        RecordDef {
            name: "d".into(),
            path: "P.d".into(),
            theorem: true,
            opaque: false,
            span: Span::NOWHERE,
            ty: naming(ty),
            body: naming(body),
            group: group.to_vec(),
            unfolding: Vec::new(),
            hash: None,
        }
    }

    /// Helpers `1`, `2` (whose type names `1`) and `3`, after statement
    /// `0`: declared in id order, `2` after `1`'s group, and the
    /// statement's group last (SW-6413). Before, `3` was declared while
    /// `2` waited, at `2`'s id.
    #[test]
    fn helpers_are_declared_in_id_order_and_statements_admitted_last() {
        let defs = [
            def(&[], &[1, 2, 3], &[0]),
            def(&[], &[], &[1]),
            def(&[1], &[], &[2]),
            def(&[], &[], &[3]),
        ];
        let order = admission_order(10, 1, &defs, vec![false; 4]).expect("ordered");
        assert_eq!(
            order,
            [
                Step::Declare(1),
                Step::Admit(1),
                Step::Declare(2),
                Step::Declare(3),
                Step::Admit(2),
                Step::Admit(3),
                Step::Admit(0),
            ]
        );
    }

    /// A helper that unfolds a later one waits for it, though its terms
    /// don't name it: the kernel admits a group only when what it unfolds is
    /// final (SW-9047).
    #[test]
    fn a_group_is_admitted_after_what_it_unfolds() {
        let mut defs = [
            def(&[], &[1, 2], &[0]),
            def(&[], &[], &[1]),
            def(&[], &[], &[2]),
        ];
        defs[1].unfolding = vec![DefId(3), DefId(12)];
        let order = admission_order(10, 1, &defs, vec![false; 3]).expect("ordered");
        let admitted: Vec<Step> = (order.into_iter())
            .filter(|step| matches!(step, Step::Admit(_)))
            .collect();
        assert_eq!(admitted, [Step::Admit(2), Step::Admit(1), Step::Admit(0)]);
        // One that unfolds itself, or a statement, never can be.
        for own in [11, 10] {
            defs[1].unfolding = vec![DefId(own)];
            assert!(admission_order(10, 1, &defs, vec![false; 3]).is_err());
        }
    }

    /// A helper whose proof needs the statement's can't come before it,
    /// and the statement can't be undone once admitted: refused.
    #[test]
    fn a_helper_needing_the_statement_is_refused() {
        let defs = [def(&[], &[1], &[0]), def(&[], &[0], &[1])];
        assert!(admission_order(10, 1, &defs, vec![false; 2]).is_err());
    }
}
