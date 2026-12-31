//! Definition records (docs/proposals/cache-end-state.md §4.2, §4.5,
//! stage 5; D4023): every component of a project namespace that isn't a
//! proof record's (`proof_record.rs`) is kept on its own once it checks,
//! and reused in a later check of the namespace when its text and every
//! answer on its read list (`shadow.rs`) are unchanged. So an edit to a
//! definition elaborates again only the components that read something it
//! changed, in its namespace and in the namespaces above; a re-checked
//! component that comes out the same changes no answer, and what read it
//! is replayed.
//!
//! **Which components.** Data types, abilities, definitions, instances,
//! rule sets, tests, and theorems a proof record can't hold (an instance,
//! a group with a definition, a recursive or mutual group): every
//! component of a project namespace whose reads are recorded
//! (`Elaborator::shadow_possible`), but a lone plain theorem's, outside
//! `check --only` and `--recheck`.
//!
//! **The key**: the format, the modes, the build's library index and
//! compiler; the namespace; the component's text as the read list's own
//! key holds it (its file, its items' names and their parsed source with
//! positions measured from the component's start), with the names its
//! dependency pass found; and the hash of the read list the same check
//! wrote. The list kept for the text is asked again before the component
//! is checked (`Elaborator::shadow_start`); only when every answer holds
//! is its hash known, and so the record found. A list with a scan asks the
//! coarse question; a component whose list has a hole gets none, and so no
//! record.
//!
//! **What a record holds** is what a namespace's entry holds, cut at the
//! component's start and end, in the entry's own format
//! (`Elaborator::encode_pass`, with the component's origin): the kernel's
//! new definitions and data types with every mark, the built-ins bound
//! (refused at replay, as for an entry), the rows of the elaborator's
//! tables the component wrote (instances, records, interfaces, abilities,
//! equations and their skips, tests, field and parameter defaults, and the
//! rest of `Tables`), the names it declared or settled, the members it
//! marked and the extensions it added; and what an entry has no place for:
//! which item declared each definition, the import items its lookups
//! used, its warnings with the item each is about, the files it
//! `include`d and the questions it asked of the project's namespace list.
//! Declarations outside it are named by path and interface hash; a
//! position is measured from the component's start, or, one in another
//! file the record names (a library file such as the core, a file it
//! included, or another file of its own namespace, whose text it keeps a
//! hash of), written as a reference to that file. A position in a file the
//! record can't name can't be written. A time function of a definition from
//! before the namespace, which the component may be the first to name, is
//! outside it too (`Owners::enter_apart`): it is made before the record is
//! looked at, and the record says which ones the component asked for.
//!
//! A record is written only for a component that checked (no error, no
//! open goal, not relying on one), never for an error (D4022), and not
//! where checking it did something a record can't put back: a library
//! file loaded or a nested unit run part way through (a library
//! definition's equations made on demand, not a time function), a data
//! type's `Ord` left waiting for its `DecEq` instance, a derive left
//! waiting, or a failure noted for later.
//!
//! **At a hit**, before anything changes: the seal and the build (V3,
//! V4); every declaration the record names is there, final, not a stand-in
//! and not unfinished, with the interface hash it had (V2); every name it
//! declares is free and every path it makes unused; every file it
//! included has the text it had and every question it asked has the
//! answer it had. Then its declarations are admitted through the kernel's
//! trusted admission (`Elaborator::admit_replayed`, as an entry's are) and
//! the rest put back (`Elaborator::replay_tables`); a refusal is undone and
//! the component elaborated. The status logic after it is the same as for
//! an elaborated component: whether it relies on an open goal is a walk
//! over the live terms, never stored.
//!
//! **What a missed read would do** (cache-end-state.md §5.3): replay a
//! definition as the source meant it before, consistently, until
//! `--no-cache` or `--verify-cache` shows it. `check --verify-cache` reads
//! the record, elaborates the component anyway, and compares the record it
//! would write with the one kept: a difference is `E-CACHE-STALE`.

use std::collections::BTreeSet;

use super::*;
use crate::state::Logs;
use stitchwort_syntax::ast::Decl;

/// Part of every definition record's key: a change to what a record holds
/// or how it is written bumps it.
const DEF_RECORD_FORMAT: u32 = 6;

/// The prefix of a definition record's unit, before its namespace.
pub const UNIT_PREFIX: &str = "dr.";

/// A component's pending record, and the diagnostics of the record
/// replayed in its place, if one was.
type Started = (DefPending, Option<Vec<(usize, Diagnostic)>>);

/// A record read back: what to replay, its extras, the files it included
/// and the namespace-list questions it asked, each with its answer.
type FoundRecord = (Decoded, Extras, Vec<(String, Key)>, Vec<(Question, Key)>);

/// A component whose result may come from a definition record or go to
/// one: made before it is checked, settled once its status is known
/// ([`Elaborator::finish_def_record`]).
pub(crate) struct DefPending {
    unit: String,
    /// What the record is looked up under: its own key with the hash of
    /// the read list that held at the start ([`filed_under`]); `None` if
    /// no list held.
    key: Option<Key>,
    own: Key,
    before: Before,
    /// The component's file and the extent of its text.
    origin: (FileId, u32, u32),
    /// The members' items, and the positions their diagnostics carry.
    items: Vec<usize>,
    positions: Vec<usize>,
    table_logs: state::TablesPositions,
    scope_logs: crate::scope::Positions,
    includes_from: usize,
    library_loaded: usize,
    segments: usize,
    /// How many time functions the namespace had asked for
    /// (`Elaborator::times_asked`): the rest are the component's.
    times_from: usize,
    extensions_before: HashSet<String>,
    /// The sizes of the module's and session's tables that a successful
    /// component never writes and a record can't hold ([`Elaborator::guards`]).
    guards: [usize; 6],
    replayed: bool,
    /// In verify mode, the record found, to compare with the one this
    /// check would write.
    found: Option<Vec<u8>>,
}

impl DefPending {
    /// Whether the component was replayed from its record.
    pub(crate) fn replayed(&self) -> bool {
        self.replayed
    }
}

/// The key a record is filed under: its own and its read list's hash, as
/// for a proof record.
fn filed_under(own: &Key, list: &Key) -> Key {
    let mut h = blake3::Hasher::new();
    h.update(b"definition record");
    h.update(own);
    h.update(list);
    *h.finalize().as_bytes()
}

/// What a record holds beside its entry, read.
struct Extras {
    /// Which member declared each of its definitions, by place.
    def_items: Vec<(usize, usize)>,
    imports: Vec<ImportMark>,
    /// Its warnings, each with the position of its member's item.
    warnings: Vec<(usize, Diagnostic)>,
}

/// A record: its entry, then what an entry has no place for, then a
/// checksum over both (the entry has its own seal).
fn join(entry: &[u8], extras: &[u8]) -> Vec<u8> {
    let mut w = Writer::default();
    w.blob(entry);
    w.blob(extras);
    let sum = *blake3::hash(&w.bytes).as_bytes();
    w.raw(&sum);
    w.bytes
}

fn split(bytes: &[u8]) -> Read<(&[u8], &[u8])> {
    let Some(at) = bytes.len().checked_sub(32) else {
        return bad("a record too short");
    };
    let (body, sum) = bytes.split_at(at);
    if blake3::hash(body).as_bytes() != sum {
        return bad("a record's checksum doesn't match");
    }
    let mut r = Reader::new(body);
    let entry = r.blob()?;
    let extras = r.blob()?;
    if !r.done() {
        return bad("bytes after the record");
    }
    Ok((entry, extras))
}

impl Elaborator {
    /// The sizes of what a component that checks writes nothing to, and a
    /// record couldn't put back: a data type waiting for its module's
    /// `DecEq` instance before its `Ord`, a derive waiting for an instance,
    /// and what failures note for later.
    fn guards(&self) -> [usize; 6] {
        [
            self.unit.module.ord_after_dec_eq.len(),
            self.session.derive_waiting.borrow().len(),
            self.session.broken_tests.len(),
            self.session.failed_decls.len(),
            self.session.waiting_names.borrow().len(),
            self.session.failed_sources.len(),
        ]
    }

    /// Before the component `members` (with the positions its items'
    /// diagnostics carry) is checked, `text` being its read list's own key
    /// if its reads are recorded: whether it may have a definition record,
    /// and if so, outside verify mode and `--recheck`, whether one fits.
    /// The pending record, with the component's diagnostics if it was
    /// replayed (it is then checked); without them, it is to be
    /// elaborated, and [`Self::finish_def_record`] settles it.
    pub(crate) fn def_record_start(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        positions: &[usize],
        text: Option<Key>,
    ) -> Option<Started> {
        let text = text?;
        // The lookup and the replay read for the cache, not for the
        // component's elaboration: no part of its read list.
        let paused = self.kernel.env.pause_reads();
        let saved = crate::reads::take();
        let found = self.def_record_start_unrecorded(members, positions, text);
        if let Some(saved) = saved {
            crate::reads::resume(saved);
        }
        self.kernel.env.resume_reads(paused);
        let (pending, replayed) = found?;
        if replayed.is_none() {
            self.session.cache_stats.def_misses += 1;
            self.session.project.start_proof_recording();
        }
        Some((pending, replayed))
    }

    fn def_record_start_unrecorded(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
        positions: &[usize],
        text: Key,
    ) -> Option<Started> {
        let ns = self.unit.module.namespace.clone()?;
        // Plain theorems are proof records' (`proof_record.rs`), except a
        // recursive component's, which a proof record doesn't take: the
        // same test as `check_component`'s.
        let recursive = members.len() > 1
            || (self.unit.module.items[members[0].0].deps.iter()).any(|d| d.item == members[0].0);
        if (!recursive && members.iter().all(|(_, s, _)| deferral::may_defer(s)))
            || self.options.skip_theorems.contains_key(&ns)
            || !self.library_stack_is_empty()
        {
            return None;
        }
        let store = self.options.check_cache.clone()?;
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
        let mut h = blake3::Hasher::new();
        let mut part = |bytes: &[u8]| {
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        };
        part(b"stitchwort check cache: definition record");
        part(&FORMAT.to_le_bytes());
        part(&DEF_RECORD_FORMAT.to_le_bytes());
        part(self.namespace_modes().as_bytes());
        part(&self.library_interface());
        part(store.compiler().as_bytes());
        part(ns.as_bytes());
        part(&text);
        for (item, ..) in members {
            for dep in &module.items[*item].deps {
                part(module.items[dep.item].name.as_bytes());
                part(&[u8::from(dep.in_header), u8::from(dep.speculative.is_some())]);
            }
        }
        let own = *h.finalize().as_bytes();
        let unit = format!(
            "{UNIT_PREFIX}{ns}.{}{}",
            module.items[members[0].0].name,
            self.nav_tag()
        );
        // The record is what the logs hold from here, which is all the
        // component wrote only if they log every key it writes: the module
        // loop started a new generation for it.
        if !self.session.journal.is_open() {
            return None;
        }
        let key = (self.unit.module.shadow_hit.as_ref()).map(|list| filed_under(&own, list));
        let found = (key.as_ref()).and_then(|key| store.read(&unit, key));
        // Before the component begins: they are no part of it.
        if let (Some(key), Some(bytes)) = (&key, &found)
            && let Ok((entry, _)) = split(bytes)
            && let Ok((_, deps, _)) = open(entry, key, store.salt(&unit))
        {
            self.make_time_dependencies(&deps);
        }
        self.scope.begin_component_uses();
        let mut pending = DefPending {
            unit,
            key,
            own,
            before: self.snapshot(),
            origin,
            items: members.iter().map(|(item, ..)| *item).collect(),
            positions: positions.to_vec(),
            table_logs: self.tables.positions(),
            scope_logs: self.scope.positions(),
            includes_from: self.unit.include_trace.borrow().len(),
            library_loaded: self.loaded_library_files().len(),
            segments: self.session.journal.segments(),
            times_from: self.times_asked_len(),
            extensions_before: (self.own_extensions(false).into_iter())
                .map(|(k, _)| k.clone())
                .collect(),
            guards: self.guards(),
            replayed: false,
            found: None,
        };
        if found.is_none() {
            let why = match pending.key {
                Some(_) => "no record under its key",
                None => "its read list has another answer, or there is none",
            };
            debug(&format!("{}: {why}", pending.unit));
        }
        if self.options.verify_cache {
            pending.found = found.filter(|bytes| {
                let holds = self.def_record_holds(&pending, bytes, store.salt(&pending.unit));
                self.session.cache_stats.verify_not_held += usize::from(!holds);
                holds
            });
        } else if let Some(bytes) = found
            && !self.options.recheck
        {
            match self.replay_def_record(&pending, &bytes, store.salt(&pending.unit)) {
                Ok(warnings) => {
                    self.session.cache_stats.def_hits += 1;
                    debug(&format!("{}: replayed", pending.unit));
                    pending.replayed = true;
                    return Some((pending, Some(warnings)));
                }
                Err(Bad(why)) => debug(&format!("{}: a miss: {why}", pending.unit)),
            }
        }
        Some((pending, None))
    }

    /// Once the component's status is known: writes its definition record
    /// if it was elaborated and `checked`, with the `diagnostics` it gave,
    /// filed under `list`, the hash of the read list the cache now holds
    /// for it; or in verify mode compares it with the one kept, giving
    /// `E-CACHE-STALE` if they differ.
    pub(crate) fn finish_def_record(
        &mut self,
        pending: Option<DefPending>,
        checked: bool,
        list: Option<Key>,
        diagnostics: &[(usize, Diagnostic)],
    ) -> Option<Diagnostic> {
        let pending = pending?;
        if pending.replayed {
            return None;
        }
        let questions = self.session.project.take_proof_recording()?;
        if self.kernel.machine.budget.cancelled() {
            return None;
        }
        let none_now = |this: &mut Self, why: &str| {
            pending.found.as_ref()?;
            Some(this.def_stale(&pending, why))
        };
        if !checked
            || diagnostics
                .iter()
                .any(|(_, d)| d.severity == Severity::Error)
        {
            return none_now(self, "checking it now fails or leaves a goal");
        }
        let store = self.options.check_cache.clone().expect("a cache is set");
        let salt = store.salt(&pending.unit);
        let key = match (self.options.verify_cache, pending.key, list) {
            (true, Some(key), _) => key,
            (true, None, _) => return None,
            (false, _, Some(list)) => filed_under(&pending.own, &list),
            (false, _, None) => {
                debug(&format!("{}: no read list, so no record", pending.unit));
                self.session.cache_stats.def_uncacheable += 1;
                return None;
            }
        };
        self.cancel_while_encoding();
        let bytes = match self.encode_def_record(&pending, &key, &questions, diagnostics, salt) {
            Ok(bytes) => bytes,
            Err(why) => {
                debug(&format!("{}: can't be recorded: {why}", pending.unit));
                self.session.cache_stats.def_uncacheable += 1;
                return none_now(self, "what checking it now gives can't be recorded");
            }
        };
        if self.kernel.machine.budget.cancelled() {
            return None;
        }
        if self.options.verify_cache {
            let found = pending.found.as_ref()?;
            if *found == bytes {
                self.session.cache_stats.def_verified += 1;
                return None;
            }
            return Some(self.def_stale(&pending, "it isn't what checking it gives"));
        }
        store.write(&pending.unit, &key, &bytes);
        self.session.cache_stats.def_written += 1;
        None
    }

    /// `E-CACHE-STALE` for `pending`'s record, which `why` isn't what a
    /// plain check would have replayed.
    fn def_stale(&mut self, pending: &DefPending, why: &str) -> Diagnostic {
        self.session.cache_stats.def_stale += 1;
        let name = &self.unit.module.items[pending.items[0]].name;
        Diagnostic::error(
            "E-CACHE-STALE",
            format!("the check cache's record of `{name}` is stale: {why}"),
        )
        .with_note(format!(
            "the cache's record (unit `{}`) would have been used in its place; \
             `check --no-cache` is the full check",
            pending.unit
        ))
    }

    /// The record of what checking `pending`'s component wrote, with its
    /// `diagnostics` and the `questions` it asked, or why there can be
    /// none.
    fn encode_def_record(
        &self,
        pending: &DefPending,
        key: &Key,
        questions: &[(Question, Key)],
        diagnostics: &[(usize, Diagnostic)],
        salt: [u8; 16],
    ) -> Result<Vec<u8>, String> {
        if self.guards() != pending.guards {
            return Err("it left something waiting".to_string());
        }
        if self.loaded_library_files().len() != pending.library_loaded {
            return Err("a library file loaded part way through".to_string());
        }
        // Its parts of the logs: those of the time functions made apart
        // while it was checked aren't its own (`Owners::enter_apart`). Each
        // begins where its segment does, the first (`None`) where the
        // component did.
        let owners = &self.session.owners;
        let unit = owners.current();
        let nested: Vec<_> = self
            .session
            .journal
            .segments_from(pending.segments)
            .collect();
        if (nested.iter()).any(|&(u, _)| u != unit && !owners.is_apart(u)) {
            return Err("a nested unit ran part way through".to_string());
        }
        let begins: Vec<_> = std::iter::once((unit, None))
            .chain(nested.into_iter().map(|(u, at)| (u, Some(at))))
            .collect();
        let parts: Vec<_> = (begins.iter().enumerate())
            .filter(|(_, (u, _))| *u == unit)
            .map(|(i, &(_, at))| (at, begins.get(i + 1).and_then(|&(_, end)| end)))
            .collect();
        let writes = WriteSet {
            scope: self.scope.writes(|pick| {
                (parts.iter())
                    .map(|(at, end)| {
                        let at = at.map_or(&pending.scope_logs, |at| at.scope());
                        (pick(at), end.map(|end| pick(end.scope())))
                    })
                    .collect()
            }),
            tables: self.tables.writes(|pick| {
                (parts.iter())
                    .map(|(at, end)| {
                        let at = at.map_or(&pending.table_logs, |at| at.tables());
                        (pick(at), end.map(|end| pick(end.tables())))
                    })
                    .collect()
            }),
        };
        // The names, as `namespace_parts` sorts a namespace's: those that
        // were there (its items' own, entered before anything was checked)
        // and changed, then the new ones, each after those of its short
        // name it added before it.
        let mut changed = Vec::new();
        let mut late = Vec::new();
        for &(k, old) in &writes.scope.entries {
            match (old, self.scope.stored(k)) {
                (None, Some(_)) => late.push(k.clone()),
                (None, None) => {}
                (Some(old), Some(now)) if now == old => {}
                (Some(_), Some(_)) => changed.push(k.clone()),
                (Some(_), None) => return Err(format!("`{k}` was removed")),
            }
        }
        changed.sort();
        changed.dedup();
        late.sort();
        late.dedup();
        let own: HashSet<String> = late.iter().cloned().collect();
        late.sort_by_key(|k: &String| {
            let rank = self.scope.followers_before(k).map_or(0, |before| {
                before.iter().filter(|b| own.contains(*b)).count()
            });
            (rank, k.clone())
        });
        let mut members: Vec<String> = (writes.scope.members.iter())
            .filter(|(k, old)| old.is_none() && self.scope.is_member(k))
            .map(|(k, _)| (*k).clone())
            .collect();
        members.sort();
        members.dedup();
        let names = NamesOut {
            changed,
            early: Vec::new(),
            late: late
                .into_iter()
                .map(|k| {
                    let follower = self.scope.follower_position(&k).is_some();
                    (k, follower)
                })
                .collect(),
            members,
        };
        let pre = PreOut {
            includes: {
                let trace = self.unit.include_trace.borrow();
                let Some(included) = trace.get(pending.includes_from..) else {
                    return Err("the include trace was cleared".to_string());
                };
                (included.iter().cloned())
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect()
            },
            questions: questions.to_vec(),
            ..PreOut::default()
        };
        let files = &self.unit.module.files;
        let own = OwnDefs {
            base: pending.before.defs,
            apart: self.made_apart(pending.before.defs),
        };
        let unit = UnitOut {
            file_names: self.namespace_file_names(),
            own_files: files.iter().filter_map(|f| f.id).collect(),
            library: false,
            interface: false,
            core: false,
            apart: own.apart.clone(),
            times: self.times_asked(pending.times_from),
            digest: false,
            record: Some(RecordOut {
                origin: pending.origin,
                extensions_before: pending.extensions_before.clone(),
            }),
        };
        let (entry, ..) = self.encode_stamped(
            &unit,
            &pending.before,
            &writes,
            &names,
            &pre,
            &[],
            key,
            salt,
            None,
        )?;
        let (file, start, end) = pending.origin;
        let mut w = Writer::default();
        // Which member declared each definition.
        let g = &self.ev();
        let mut def_items = Vec::new();
        for id in own.ids(g) {
            if let Some(item) = self.unit.module.def_items.get(&id) {
                let Some(m) = pending.items.iter().position(|i| i == item) else {
                    return Err(format!(
                        "`{}` was declared by another item",
                        g.def(id).path()
                    ));
                };
                def_items.push((own.before(id), m));
            }
        }
        w.usize(def_items.len());
        for (k, m) in def_items {
            w.usize(k);
            w.usize(m);
        }
        // The import items its lookups reached, whichever earlier component
        // reached them too: what `L-UNUSED-IMPORT` asks.
        self.write_import_marks(&mut w, &self.scope.component_uses());
        // Its warnings, by member, positions from the component's start.
        let offset = |span: Span| -> Result<(u64, u64), String> {
            if span.file != file || span.start < start || span.end > end || span.end < span.start {
                return Err("a message about a position outside the component".to_string());
            }
            Ok((
                u64::from(span.start - start),
                u64::from(span.end - span.start),
            ))
        };
        w.usize(diagnostics.len());
        for (position, d) in diagnostics {
            let Some(m) = pending.positions.iter().position(|p| p == position) else {
                return Err("a message about another item".to_string());
            };
            if !matches!(d.severity, Severity::Warning | Severity::Hint)
                || !d.has_at_most_a_replacement()
            {
                return Err("a message a record can't hold".to_string());
            }
            w.usize(m);
            w.bool(d.severity == Severity::Hint);
            w.str(d.code);
            w.str(&d.message);
            w.usize(d.labels.len());
            for label in &d.labels {
                let (at, len) = offset(label.span)?;
                w.uint(at);
                w.uint(len);
                w.str(&label.message);
            }
            w.usize(d.notes.len());
            for note in &d.notes {
                w.str(note);
            }
            w.str(d.replacement_data().unwrap_or_default());
        }
        Ok(join(&entry, &w.bytes))
    }

    /// What a record holds beside its entry, read against `pending`.
    fn read_def_extras(&self, pending: &DefPending, bytes: &[u8]) -> Read<Extras> {
        let mut r = Reader::new(bytes);
        let mut def_items = Vec::new();
        for _ in 0..r.count(2)? {
            let k = r.usize()?;
            let m = r.usize()?;
            if m >= pending.items.len() {
                return bad("a definition's item out of range");
            }
            def_items.push((k, m));
        }
        let imports = Self::read_import_marks(&mut r)?;
        let (file, start, _) = pending.origin;
        let span = |r: &mut Reader| -> Read<Span> {
            let at = r.u32()?;
            let len = r.u32()?;
            let s = start.checked_add(at);
            match s.and_then(|s| Some((s, s.checked_add(len)?))) {
                Some((s, e)) => Ok(Span::new(file, s, e)),
                None => bad("a span out of range"),
            }
        };
        let mut warnings = Vec::new();
        for _ in 0..r.count(4)? {
            let m = r.usize()?;
            let Some(&position) = pending.positions.get(m) else {
                return bad("a message for an item out of range");
            };
            let hint = r.bool()?;
            let code = static_code(&r.string()?);
            let message = r.string()?;
            let mut d = if hint {
                Diagnostic::hint(code, message)
            } else {
                Diagnostic::warning(code, message)
            };
            for _ in 0..r.count(3)? {
                let at = span(&mut r)?;
                d = d.with_label(at, r.string()?);
            }
            for _ in 0..r.count(1)? {
                d = d.with_note(r.string()?);
            }
            d = super::with_replacement(d, r.string()?);
            warnings.push((position, d));
        }
        if !r.done() {
            return bad("bytes after the record's extras");
        }
        Ok(Extras {
            def_items,
            imports,
            warnings,
        })
    }

    /// The record `bytes` read against this session, with nothing changed:
    /// what it holds, and its entry decoded.
    fn read_def_record(
        &self,
        pending: &DefPending,
        bytes: &[u8],
        salt: [u8; 16],
    ) -> Read<FoundRecord> {
        let Some(key) = &pending.key else {
            return bad("no read list held");
        };
        let store = self.options.check_cache.clone().expect("a cache is set");
        let (entry, extras) = split(bytes)?;
        let (stamp, deps, body) = open(entry, key, salt)?;
        // V3, V4.
        self.exact_hit(&stamp, &*store)?;
        if self.kernel.env.def_count() != pending.before.defs
            || self.kernel.env.data_count() != pending.before.datas
        {
            return bad("declarations were made before the component");
        }
        let file_ids: HashMap<String, FileId> = (self.namespace_file_names().into_iter())
            .map(|(id, name)| (name, id))
            .collect();
        let mut head = self.read_head(body, &file_ids)?;
        // The files it holds positions outside its text in (its own
        // aside) must be as they were, or a position may have moved.
        self.foreign_files_unchanged(&head)?;
        let pre = std::mem::take(&mut head.pre);
        if !pre.needs.files.is_empty()
            || !pre.needs.dots.is_empty()
            || !pre.needs.equations.is_empty()
            || !pre.library.is_empty()
            || !pre.early.is_empty()
            || !pre.warnings.is_empty()
        {
            return bad("a record with a namespace's parts");
        }
        self.files_unchanged(&pre.includes)?;
        self.answers_unchanged(&pre.questions)?;
        let (file, start, _) = pending.origin;
        head.origin = Some((file, start));
        let extras = self.read_def_extras(pending, extras)?;
        let d = self.decode(&deps, head, &[], true)?;
        // V2: decode found each dependency with its hash; it must also be
        // usable, as for a proof record.
        let g = &self.ev();
        self.session.paths.borrow_mut().sync(g.env);
        let paths = self.session.paths.borrow();
        for (kind, path, _) in &deps {
            let usable = match kind {
                0 => paths.unique_def(path).map(DefId).is_some_and(|id| {
                    let def = g.def(id);
                    def.state() == State::Final
                        && def.assumption().is_none()
                        && !self.tables.is_unfinished(HashKey::Def(id))
                }),
                _ => paths.unique_data(path).map(DataId).is_some_and(|id| {
                    g.data(id).state() == State::Final
                        && !self.tables.is_unfinished(HashKey::Data(id))
                }),
            };
            if !usable {
                return bad(format!("`{path}` isn't finished"));
            }
        }
        // The names and paths it declares must be free: replaying would
        // put a name over whatever holds it now (a declaration added since,
        // or a derived name a later component wrote), and give a path two
        // declarations. A name it settled was this component's own
        // unchecked item's (a proof record checks its new names the same
        // way). A clash is a miss.
        for (key, ..) in &d.rest.new {
            if self.scope.get(key).is_some() {
                return bad(format!("`{key}` is in scope already"));
            }
        }
        for (key, ..) in &d.rest.changed {
            let own = matches!(
                self.scope.get(key),
                Some((Global::Unchecked(item), _)) if pending.items.contains(&item)
            );
            if !own {
                return bad(format!("`{key}` isn't this component's to settle"));
            }
        }
        for def in &d.defs {
            if paths.has_def(&def.path) {
                return bad(format!("`{}` is declared already", def.path));
            }
        }
        for data in &d.datas {
            if paths.has_data(&data.path) {
                return bad(format!("`{}` is declared already", data.path));
            }
        }
        drop(paths);
        if extras.def_items.iter().any(|(k, _)| *k >= d.defs.len()) {
            return bad("a definition's item out of range");
        }
        Ok((d, extras, pre.includes, pre.questions))
    }

    /// Whether the record `bytes` passes every check
    /// [`Self::replay_def_record`] makes before it admits anything.
    fn def_record_holds(&self, pending: &DefPending, bytes: &[u8], salt: [u8; 16]) -> bool {
        self.read_def_record(pending, bytes, salt).is_ok()
    }

    /// Replays the record `bytes` for `pending`'s component: its
    /// diagnostics. On any problem, nothing has changed.
    fn replay_def_record(
        &mut self,
        pending: &DefPending,
        bytes: &[u8],
        salt: [u8; 16],
    ) -> Read<Vec<(usize, Diagnostic)>> {
        let (d, extras, includes, questions) = self.read_def_record(pending, bytes, salt)?;
        let hit = Hit {
            exact: true,
            recheck: false,
            interface: false,
        };
        let base = pending.before.defs;
        self.admit_replayed(&d.defs, &d.datas, &d.bound, &d.rest.tables, false, hit)?;
        self.replay_tables(d.rest, &[]);
        self.note_times_asked(&d.times);
        for (k, m) in extras.def_items {
            self.unit.module.note_def(DefId(base + k), pending.items[m]);
        }
        self.replay_import_marks(&extras.imports);
        // Read as elaborating it would have, so that the namespace's entry
        // written after this lists them.
        self.unit.include_trace.borrow_mut().extend(includes);
        for (question, _) in &questions {
            self.session.project.note_asked(question);
        }
        Ok(extras.warnings)
    }
}
