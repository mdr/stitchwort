//! Exact read lists, in shadow (docs/proposals/cache-end-state.md §5.4
//! "Shadow before use", stage 3): every component of a project namespace
//! checked with a check cache, theorems and definitions alike, is
//! elaborated with the read recorder on (`crate::reads`), and the list of
//! questions it asked, with their answers, is written beside the blunt key
//! together with a fingerprint of what checking it gave. For theorems the
//! list decides (stage 4, SW-6401): a proof record is filed under the hash
//! of the list its check wrote, and found only when every answer on that
//! list holds (`proof_record.rs`, `filed_under`); for every other
//! component, so does its definition record (stage 5, SW-6402:
//! `def_record.rs`).
//!
//! **What is counted.** Before a component is checked, the list written
//! for its source last time (filed under its own text: the build, the
//! namespace, its file and its parsed source with positions measured from
//! its start) is looked up and each question asked of the session as it
//! stands. If every answer is the recorded one, the list *would have hit*.
//! When it would have, and the component is then elaborated anyway (its
//! record missed or couldn't be written, or verify mode), the fresh result is
//! compared with the recorded fingerprint: equal is `agree`, different is
//! `differ`, a recorder bug (a read the recorder missed, or an answer that
//! covers too little), counted at no cost because the elaboration happened
//! regardless. `replayed` counts the components that were reused from
//! their proof or definition record.
//!
//! **The net** (§4.3): before a list is written, every declaration the
//! component's terms mention from before it must be on it (read through
//! the kernel's read mark, or a row read). If one isn't, the recorder has a
//! hole: no list is written, and it is counted (`shadow_holes`).
//!
//! **The fingerprint**: everything the component made, by range (each
//! definition and data type whole, with its rows, the names declared, the
//! instance rows written), its items' statuses and its diagnostics,
//! positions left out ([`Elaborator::shadow_fingerprint`]).
//!
//! **The same in every session.** An answer and a fingerprint describe
//! what a reader sees, never how the session came by it, so that the same
//! source gives the same lists whichever other namespaces a session holds,
//! whether a dependency was elaborated or loaded from its entry, and in a
//! `--jobs` worker or not: rows name declarations by path, not by load
//! order, with no positions (`dump::by_path`), and a theorem's `stated` and
//! `unproved` marks are left out (SW-6358: with them, day 7's
//! `--verify-cache` counted 2 `differ` and 487 misses on unchanged source).
//!
//! **Tables asked whole rather than scanned** (SW-6358). Two tables not
//! keyed by a declaration are each one question, answered from the rows
//! there were when the component started (both only grow, and nothing
//! rewrites a row, so those rows are the same at the end; the rows the
//! component pushed itself are its own output):
//!
//! - [`Ask::Abilities`], every read of the abilities table
//!   (`state::tables::Abilities`' `Deref`; `effects.rs`' `decode`, which
//!   finds an ability by its operation type, and `ability_label`, by
//!   index, were day 7's scans). The answer is every row the module can
//!   see (SW-6399: its library reach, the namespaces it depends on, and
//!   itself), sorted, each field whole with declarations by path: a
//!   reader only reaches a row through a name or a term the module sees,
//!   and none depends on the rows' order or indices, which depend on what
//!   else the session loaded first. The declarations a row names are read
//!   through the kernel's mark when the reader uses them. Adding an
//!   ability the module can see changes the answer; nothing else does.
//! - [`Ask::Skips`] of a definition's path, every read of
//!   `equation_skips` (`Elaborator::equation_skips_of`, the only
//!   accessor: generating equations at `equations.rs`, which asks whether
//!   a suffix was already said skipped, the induction principle's reason in
//!   `equations/induct.rs`, and `E-NO-EQUATION`'s reasons in
//!   `equations.rs` and `equation_notes.rs`). Each reader filters the
//!   table by that one definition, so the answer, its rows' suffixes and
//!   reasons in order, covers everything it reads. A definition's
//!   equations are made once, by its own component or on demand
//!   (`Made`), so for a component's own definition the rows before it
//!   are none, and they change only when an earlier component made a
//!   library definition's equations first.
//!
//! **Searches asked as their result** (SW-6360). Four more readers, each
//! a scan before, ask one question whose answer is what they find among
//! the rows there were when the component started:
//!
//! - [`Ask::Reading`], the `@[reading]` theorems filed under a test's
//!   head (`Elaborator::reading_for`), by path.
//! - [`Ask::Deciders`], the decision procedures `auto` tries from the item
//!   being checked (`auto::decision_procedures`), by path in order; each
//!   is read when it is tried.
//! - [`Ask::Test`], whether the namespace has a test of a name
//!   (`E-DUPLICATE`).
//! - [`Ask::AliasMembers`], the keys of a name whose owner is a definition
//!   the module sees (`dot::alias_fits`): a key whose owner it doesn't see
//!   is never a fit, so what is read of it is left off the list.
//!
//! And [`Ask::Opaque`]: a walk that looks for opaque definitions skips
//! itself when the session has none (`opaque::none_opaque`), and asks
//! whether the module sees one.
//!
//! **What an `unfolding` list brings** (SW-9114). The kernel checks a
//! declaration under the closure of its list, and a definition's hash
//! leaves out what the definition itself can't reach of the closure of its
//! own (SW-6177). So the answer about an opaque definition, the only kind a
//! list may name, says what it brings to one that does
//! ([`Elaborator::brought_answer`]): with `opaque def width: Nat unfolding
//! secret := 0`, a theorem that unfolds `width` is checked with `secret`
//! unfolded too, and is checked again when `width`'s list changes.
//!
//! SW-9047 narrowed the scan that every declaration in an abstract type's
//! home made: [`Ask::Sealed`], the home's sealed definitions before it, which
//! it unfolds (`Elaborator::sealed_before`), in order, with what those bring,
//! each by path and content. So a declaration there is checked again when one
//! of those is edited, added, removed or moved, unfolds something else, or is
//! sealed no longer, whether or not it uses that one; not when a theorem is
//! edited, or a definition after it.
//!
//! SW-6372 narrowed the rest of day 7's scans the same way:
//!
//! - [`Ask::FieldNames`], the field-name rule's record types with a
//!   literal's field names that the module sees (`records.rs`), by path.
//! - Two searches of the interfaces for the one declaring a method or a
//!   relation (`time.rs`' `interface_member`, `interfaces.rs`'
//!   `relation_decider`), and one of the lifted helpers for a helper's
//!   `match` (`Tables::lifted_from`), are reads of that definition, as
//!   `Tables::interfaces_declaring` is: its interface or `match` is fixed
//!   once it is.
//! - Two memos, the congruence lemmas (`congruence::candidates`) and the
//!   default dictionaries (`goals.rs`), keep which recording worked each
//!   result out (`reads::recording`): a use in that same recording is on
//!   its list already, and only a use in another is a scan
//!   (`reads::note_memo_hit`).
//! - A failed instance search whose error is only tested
//!   (`interfaces::findable`, as deriving does) doesn't look for named
//!   alternatives, the scan that only its notes needed.
//!
//! SW-6380 narrowed day 7's last scan, and made errors only tested skip
//! their notes:
//!
//! - [`Ask::BranchEquations`], the branch equations of a lifted `match`
//!   that an error's note lists (`equation_notes::branch_note`): those the
//!   module sees, by name, rather than every one in the session.
//! - An error made only to be tested (`check::only_tested`, set by
//!   `findable` and `rewrite repeatedly`'s closers) leaves out its notes,
//!   so none of the searches they make is on the list.
//!
//! **Library products** (SW-6365). A library definition's time function
//! (`Std.List.reverse.time`) is made on demand by whichever component
//! names it first, and read by the ones after. Whether it exists yet says
//! only which came first, so it is read the same either way: making it is
//! unrecorded (`time.rs`' `time_of`), it is on the list by path, as a name
//! ([`Ask::Key`]) and a declaration ([`Ask::Def`]), and every such question
//! gets one answer whether it is made or not, the key of its owner's
//! library file ([`Elaborator::library_product`]); and it is left out of
//! its maker's fingerprint, with the names inside the library that making
//! it wrote.
//!
//! **Library files load before the components** (SW-6375). A project
//! namespace's library files, its reach and nothing else, whatever other
//! namespaces the session has checked (`library.rs`' `load_reach`,
//! SW-6397), load before its first component's recorder starts, so every
//! library declaration a component reads, but for the products above, is
//! from before it and on its list with its content. A file loaded inside a
//! component would be a scan
//! (`library.rs`' `load_library_file`).
//!
//! **The unit's own switches** (SW-7318). A plain field of the unit that
//! the whole namespace's syntax sets and a component reads is a question:
//! [`Ask::ArithmeticForAuto`], whether `auto` may use `arithmetic`
//! (`auto::from_facts`), set from the module's needs before its first
//! component, so the same when the list is written and when it is asked
//! again. `Unit::asked` (`state/unit.rs`) names every field of the unit
//! with how a list covers it, so that the next one can't be left out.
//!
//! **The coarse question** ([`Elaborator::shadow_coarse_answer`]), which a
//! list with a scan asks, covers the library files in reach by their keys,
//! their text with that of the files they need, as the blunt key does: the
//! library's interface digest covers only its names (SW-6375).
//!
//! **A scan reads nothing else.** A loop over the whole session (every
//! definition, data type or key) reads more than the module sees; noting
//! each of those as read would put the session's other namespaces on the
//! list, so another session asking it would miss (day 7's lists of
//! `Aoc.Common.Proofs` read `Aoc.Year2026.Day07.Description` when written
//! after day 7 was loaded). Such a loop notes the scan, whose answer covers
//! what the module sees, and pauses the recorders while it reads
//! (`interfaces.rs`' hints, `reading.rs`' decision warnings).
//!
//! And one scan made a row read: `L-UNUSED-ABILITY`'s test of whether a
//! definition is an interface's method (`lint_unused_ability.rs`) looks
//! through the interfaces declaring it (`Tables::interfaces_declaring`),
//! a read of the definition: a method is declared with its interface, so
//! which interface lists it is fixed once the definition is.

use std::collections::BTreeMap;

use super::*;
use crate::reads::{self, Ask, Reads};
use stitchwort_syntax::ast::Decl;

/// Part of every list's key: a change to what a list holds, or to what
/// the recorder records, bumps it.
const SHADOW_FORMAT: u32 = 19;

/// The prefix of a list's unit.
pub const UNIT_PREFIX: &str = "sh.";

/// A component whose read list is being recorded: made before it is
/// checked, settled after ([`Elaborator::shadow_finish`]).
pub(crate) struct ShadowPending {
    unit: String,
    key: Key,
    /// The list found, asked again: the fingerprint it recorded, if every
    /// answer held.
    would_hit: Option<Key>,
    /// The lists kept for the component's text, newest first, each
    /// encoded: so that the same list isn't written again, and the others
    /// are kept beside a new one ([`LISTS_KEPT`]).
    found: Vec<Vec<u8>>,
    base: (usize, usize),
    includes_from: usize,
    /// Where the scope's name tables and the instances were at the start,
    /// so that a question about something the component itself wrote is
    /// answered as it was before (`Scope::answer_before`).
    names_at: crate::scope::NamesAt,
    instances_at: usize,
    /// How many abilities and skipped equations there were at the start:
    /// [`Ask::Abilities`] and [`Ask::Skips`] are answered from the rows
    /// before these, which no component changes (the tables only grow).
    abilities_at: usize,
    skips_at: usize,
    /// How many tests there were: [`Ask::Test`] is answered from those.
    tests_at: usize,
    /// Where the helper keys' log was: a key added since is the
    /// component's own ([`Ask::HelperKey`] is answered as before it).
    helper_keys_at: usize,
}

impl ShadowPending {
    /// The key the component's lists are kept under: its text, with the
    /// build and the namespace. A definition record's key holds it
    /// (`def_record.rs`).
    pub(crate) fn text_key(&self) -> Key {
        self.key
    }
}

/// A list as written: its questions with answers, and the fingerprint.
struct List {
    asked: Vec<(Ask, Key)>,
    fingerprint: Key,
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

/// Writes `ask`; a question about a file names it by its name in `files`
/// (the module's files, by index), never by its index, which a file added
/// to the namespace shifts.
fn put_ask(out: &mut Vec<u8>, ask: &Ask, files: &[&str]) {
    let by_file = |out: &mut Vec<u8>, tag: u8, file: usize, s: &str| {
        out.push(tag);
        put_str(out, files.get(file).copied().unwrap_or_default());
        put_str(out, s);
    };
    let (tag, text, n): (u8, &str, usize) = match ask {
        Ask::Key(s) => (0, s, 0),
        Ask::Followers(s) => (1, s, 0),
        Ask::StdRoot(s) => (2, s, 0),
        Ask::Namespace(s) => (3, s, 0),
        Ask::Member(s) => (4, s, 0),
        Ask::Extensions(target, ns) => {
            out.push(5);
            put_str(out, target);
            put_str(out, ns);
            return;
        }
        Ask::Extended(s) => (6, s, 0),
        Ask::HelperKey(s) => (7, s, 0),
        Ask::Import(f, s) => return by_file(out, 8, *f, s),
        Ask::Wildcard(f, s) => return by_file(out, 9, *f, s),
        Ask::Renamed(f, s) => return by_file(out, 10, *f, s),
        Ask::ImportTable(f) => return by_file(out, 11, *f, ""),
        Ask::Extenders(f) => return by_file(out, 12, *f, ""),
        Ask::Instance(i, h) => {
            out.push(13);
            put_str(out, i);
            put_str(out, h);
            return;
        }
        Ask::Def(s) => (14, s, 0),
        Ask::Data(s) => (15, s, 0),
        Ask::File(s) => (16, s, 0),
        Ask::Project(q) => {
            let (t, text) = q.parts();
            out.push(17);
            out.push(t);
            put_str(out, text);
            return;
        }
        Ask::Scan => (18, "", 0),
        Ask::AbstractHomes => (19, "", 0),
        Ask::Aliases(f) => return by_file(out, 20, *f, ""),
        Ask::Made(k) => (21, k.as_str(), 0),
        Ask::Abilities => (22, "", 0),
        Ask::Skips(s) => (23, s, 0),
        Ask::Reading(polarity, head) => (24, head, usize::from(*polarity)),
        Ask::Deciders(item) => (25, item, 0),
        Ask::Test(name) => (26, name, 0),
        Ask::AliasMembers(x) => (27, x, 0),
        Ask::Opaque => (28, "", 0),
        Ask::FieldNames(names) => (29, names, 0),
        Ask::BranchEquations(helpers) => (30, helpers, 0),
        Ask::OwnInstance(interface, item) => {
            out.push(31);
            put_str(out, interface);
            put_str(out, item);
            return;
        }
        Ask::Declares(name) => (32, name, 0),
        Ask::Referenced(key) => (33, key, 0),
        Ask::ArithmeticForAuto => (34, "", 0),
        Ask::Sealed(path) => (35, path, 0),
    };
    out.push(tag);
    out.extend_from_slice(&(n as u32).to_le_bytes());
    put_str(out, text);
}

struct Cursor<'b>(&'b [u8]);

impl Cursor<'_> {
    fn bytes(&mut self, n: usize) -> Option<&[u8]> {
        if self.0.len() < n {
            return None;
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Some(a)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.bytes(1)?[0])
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(4)?.try_into().ok()?))
    }
    fn str(&mut self) -> Option<String> {
        let n = self.u32()? as usize;
        String::from_utf8(self.bytes(n)?.to_vec()).ok()
    }
    fn key(&mut self) -> Option<Key> {
        self.bytes(32)?.try_into().ok()
    }
    /// The next question; a file named that isn't in `files` now makes
    /// the list unreadable, a miss.
    fn ask(&mut self, files: &[&str]) -> Option<Ask> {
        let tag = self.u8()?;
        match tag {
            5 => return Some(Ask::Extensions(self.str()?, self.str()?)),
            13 => return Some(Ask::Instance(self.str()?, self.str()?)),
            31 => return Some(Ask::OwnInstance(self.str()?, self.str()?)),
            8..=12 | 20 => {
                let name = self.str()?;
                let f = files.iter().position(|n| *n == name)?;
                let s = self.str()?;
                return Some(match tag {
                    8 => Ask::Import(f, s),
                    9 => Ask::Wildcard(f, s),
                    10 => Ask::Renamed(f, s),
                    11 => Ask::ImportTable(f),
                    12 => Ask::Extenders(f),
                    _ => Ask::Aliases(f),
                });
            }
            17 => {
                let t = self.u8()?;
                return Some(Ask::Project(Question::from_parts(t, self.str()?)?));
            }
            _ => {}
        }
        let n = self.u32()? as usize;
        let s = self.str()?;
        Some(match tag {
            0 => Ask::Key(s),
            1 => Ask::Followers(s),
            2 => Ask::StdRoot(s),
            3 => Ask::Namespace(s),
            4 => Ask::Member(s),
            6 => Ask::Extended(s),
            7 => Ask::HelperKey(s),
            14 => Ask::Def(s),
            15 => Ask::Data(s),
            16 => Ask::File(s),
            18 => Ask::Scan,
            19 => Ask::AbstractHomes,
            21 => Ask::Made(s),
            22 => Ask::Abilities,
            23 => Ask::Skips(s),
            24 => Ask::Reading(n != 0, s),
            25 => Ask::Deciders(s),
            26 => Ask::Test(s),
            27 => Ask::AliasMembers(s),
            28 => Ask::Opaque,
            29 => Ask::FieldNames(s),
            30 => Ask::BranchEquations(s),
            32 => Ask::Declares(s),
            33 => Ask::Referenced(s),
            34 => Ask::ArithmeticForAuto,
            35 => Ask::Sealed(s),
            _ => return None,
        })
    }
}

const MAGIC: &[u8; 8] = b"SWSHADW\0";

/// What a list is known by: the hash of its bytes, questions, answers and
/// fingerprint.
fn list_hash(bytes: &[u8]) -> Key {
    *blake3::hash(bytes).as_bytes()
}

/// How many lists are kept for one text of a component, newest first. Its
/// answers flip back and forth more often than its text does (an edit
/// below and its undo, a failed declaration and its fix), and its proof
/// record is filed under the list that held when it was written, so each
/// flip needs the earlier list still there to be a hit; as many as the
/// records a unit keeps (`check_cache.rs`, `PROOF_RECORDS_PER_UNIT`).
const LISTS_KEPT: usize = 3;

/// The lists kept for one text, each encoded, as one entry.
fn encode_kept(lists: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(lists.len() as u32).to_le_bytes());
    for list in lists {
        out.extend_from_slice(&(list.len() as u32).to_le_bytes());
        out.extend_from_slice(list);
    }
    out
}

/// The lists in an entry, or none if it can't be read: each list carries
/// its own checksum, which [`decode`] checks.
fn decode_kept(bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut c = Cursor(bytes);
    let Some(n) = c.u32() else {
        return Vec::new();
    };
    let mut lists = Vec::new();
    for _ in 0..n.min(LISTS_KEPT as u32) {
        let Some(len) = c.u32() else {
            return Vec::new();
        };
        let Some(list) = c.bytes(len as usize) else {
            return Vec::new();
        };
        lists.push(list.to_vec());
    }
    if c.0.is_empty() { lists } else { Vec::new() }
}

fn encode(list: &List, files: &[&str]) -> Vec<u8> {
    let mut out = MAGIC.to_vec();
    out.extend_from_slice(&list.fingerprint);
    out.extend_from_slice(&(list.asked.len() as u32).to_le_bytes());
    for (ask, answer) in &list.asked {
        put_ask(&mut out, ask, files);
        out.extend_from_slice(answer);
    }
    let sum = *blake3::hash(&out).as_bytes();
    out.extend_from_slice(&sum);
    out
}

fn decode(bytes: &[u8], files: &[&str]) -> Option<List> {
    let (body, sum) = bytes.split_at(bytes.len().checked_sub(32)?);
    if blake3::hash(body).as_bytes() != sum {
        return None;
    }
    let mut c = Cursor(body);
    if c.bytes(8)? != MAGIC {
        return None;
    }
    let fingerprint = c.key()?;
    let n = c.u32()? as usize;
    let mut asked = Vec::with_capacity(n.min(1 << 16));
    for _ in 0..n {
        let ask = c.ask(files)?;
        asked.push((ask, c.key()?));
    }
    c.0.is_empty().then_some(List { asked, fingerprint })
}

impl Elaborator {
    /// For tests: from now on, every component whose reads are recorded
    /// notes a scan as it starts, so that its list asks the coarse
    /// question, which few components reach otherwise.
    #[doc(hidden)]
    pub fn scan_in_every_component(&mut self) {
        self.options.scan_in_every_component = true;
    }

    /// Whether components of the namespace being checked record their
    /// reads in shadow.
    fn shadow_possible(&self) -> bool {
        let Some(ns) = self.unit.module.namespace.as_deref() else {
            return false;
        };
        self.unit.module.closure.is_some()
            && self.cache_usable()
            && !self.unit.loading_prelude
            && self.library_stack_is_empty()
            && !self.interface_pass_of(ns)
            && self.present.nav.is_none()
            && !self.carried_anything()
    }

    /// Before the component `members` (its items, declarations and
    /// equations) is checked: asks the list written for it last time, and
    /// starts the recorder. `None` if its reads aren't recorded.
    pub(crate) fn shadow_start(
        &mut self,
        members: &[(usize, &Decl, &[Decl])],
    ) -> Option<ShadowPending> {
        // A list says what the component wrote as the logs hold it.
        if !self.shadow_possible() || !self.session.journal.is_open() {
            return None;
        }
        let ns = self.unit.module.namespace.clone()?;
        let module = &self.unit.module;
        let file = module.items[members[0].0].file;
        let file_id = module.files.get(file)?.id?;
        let start = (members.iter())
            .flat_map(|(_, s, eqs)| std::iter::once(s.span()).chain(eqs.iter().map(Decl::span)))
            .map(|s| s.start)
            .min()?;
        let store = self.options.check_cache.clone()?;
        let mut k = blake3::Hasher::new();
        let mut part = |bytes: &[u8]| {
            k.update(&(bytes.len() as u64).to_le_bytes());
            k.update(bytes);
        };
        part(b"stitchwort check cache: shadow read list");
        part(&FORMAT.to_le_bytes());
        part(&SHADOW_FORMAT.to_le_bytes());
        part(self.namespace_modes().as_bytes());
        part(store.compiler().as_bytes());
        part(ns.as_bytes());
        part(module.files[file].name.as_bytes());
        for (item, signature, equations) in members {
            part(module.items[*item].name.as_bytes());
            for layout in [
                stitchwort_syntax::equivalence::value_layout(*signature, file_id, start),
                stitchwort_syntax::equivalence::value_layout(*equations, file_id, start),
            ] {
                part(layout.as_bytes());
            }
        }
        let key = *k.finalize().as_bytes();
        let unit = format!(
            "{UNIT_PREFIX}{ns}.{}{}",
            module.items[members[0].0].name,
            self.nav_tag()
        );
        let kept: Vec<Vec<u8>> = (store.read(&unit, &key).as_deref())
            .map(decode_kept)
            .unwrap_or_default();
        let files: Vec<&str> = module.files.iter().map(|f| f.name.as_str()).collect();
        let found: Vec<(List, &Vec<u8>)> = (kept.iter())
            .filter_map(|bytes| Some((decode(bytes, &files)?, bytes)))
            .collect();
        drop(files);
        // Only a list that scanned needs it: it costs a pass over every
        // component checked so far.
        let coarse =
            if (found.iter()).any(|(list, _)| list.asked.iter().any(|(a, _)| *a == Ask::Scan)) {
                self.shadow_coarse_answer()
            } else {
                [0; 32]
            };
        let mut pending = ShadowPending {
            unit,
            key,
            would_hit: None,
            found: Vec::new(),
            base: (self.kernel.env.def_count(), self.kernel.env.data_count()),
            includes_from: self.unit.include_trace.borrow().len(),
            names_at: self.scope.names_at(),
            instances_at: self.tables.instances.rows().position(),
            abilities_at: self.tables.abilities.count(),
            skips_at: self.tables.equation_skips.count(),
            tests_at: self.tables.tests.count(),
            helper_keys_at: self.tables.helper_keys.position(),
        };
        if found.is_empty() {
            self.session.cache_stats.shadow_no_list += 1;
        } else {
            // The first list whose every answer holds; else what the newest
            // list asked that has another answer now.
            let mut first_differing = None;
            let held = found.iter().find(|(list, _)| {
                let differs = (list.asked.iter())
                    .find(|(ask, answer)| self.shadow_answer(ask, &coarse) != *answer);
                if let Some((ask, _)) = differs {
                    first_differing.get_or_insert_with(|| ask.clone());
                }
                differs.is_none()
            });
            match held {
                Some((list, bytes)) => {
                    self.session.cache_stats.shadow_would_hit += 1;
                    pending.would_hit = Some(list.fingerprint);
                    self.unit.module.shadow_hit = Some(list_hash(bytes));
                }
                None => {
                    self.session.cache_stats.shadow_would_miss += 1;
                    debug(&format!(
                        "{}: the read list would miss: {:?} has another answer",
                        pending.unit,
                        first_differing.expect("a list differs")
                    ));
                }
            }
        }
        drop(found);
        pending.found = kept;
        self.kernel.env.start_reads();
        reads::start();
        if self.options.scan_in_every_component {
            reads::note_scan();
        }
        Some(pending)
    }

    /// Stops the recorder, if [`Self::shadow_start`] started it: what it
    /// gathered. Called as soon as the component's elaboration returns.
    pub(crate) fn shadow_stop(
        &self,
        pending: &Option<ShadowPending>,
    ) -> Option<(stitchwort_core::env::Reads, Reads)> {
        pending.as_ref()?;
        let kernel = self.kernel.env.take_reads();
        Some((kernel, reads::take().unwrap_or_default()))
    }

    /// Once the component's status is known (whether it `checked`, and
    /// whether its proofs were `replayed` from their record): compares a
    /// would-hit list's fingerprint with what checking gave, and writes the
    /// new list if the component checked. The hash of the list the cache
    /// now holds for the component, if it was elaborated and checked
    /// (outside verify mode, which writes nothing): its proof record is
    /// filed under it (`proof_record.rs`, `filed_under`).
    pub(crate) fn shadow_finish(
        &mut self,
        pending: Option<ShadowPending>,
        gathered: Option<(stitchwort_core::env::Reads, Reads)>,
        items: &[usize],
        diagnostics: &[(usize, Diagnostic)],
        (checked, replayed): (bool, bool),
    ) -> Option<Key> {
        let (Some(pending), Some((kernel, recorded))) = (pending, gathered) else {
            return None;
        };
        // A proof replayed from its record read nothing of its own.
        if replayed {
            if pending.would_hit.is_some() {
                self.session.cache_stats.shadow_replayed += 1;
            }
            return None;
        }
        let fingerprint = self.shadow_fingerprint(&pending, items, diagnostics);
        if let Some(recorded) = pending.would_hit {
            if recorded == fingerprint {
                self.session.cache_stats.shadow_agree += 1;
            } else {
                self.session.cache_stats.shadow_differ += 1;
                debug(&format!(
                    "{}: the read list would have hit, but checking gave another result \
                     (a read the recorder missed)",
                    pending.unit
                ));
            }
        }
        if !checked || self.options.verify_cache || self.kernel.machine.budget.cancelled() {
            return None;
        }
        let list = match self.shadow_list(&pending, kernel, recorded, !diagnostics.is_empty()) {
            Ok(list) => list,
            Err(why) => {
                self.session.cache_stats.shadow_holes += 1;
                debug(&format!("{}: no read list: {why}", pending.unit));
                return None;
            }
        };
        let list = List {
            asked: list,
            fingerprint,
        };
        if list.asked.iter().any(|(a, _)| *a == Ask::Scan) {
            self.session.cache_stats.shadow_coarse += 1;
        }
        let files: Vec<&str> = (self.unit.module.files.iter())
            .map(|f| f.name.as_str())
            .collect();
        let bytes = encode(&list, &files);
        drop(files);
        let hash = list_hash(&bytes);
        // The same list is there already: a write costs more than the rest.
        if pending.found.contains(&bytes) {
            return Some(hash);
        }
        let kept: Vec<&[u8]> = std::iter::once(&bytes[..])
            .chain(pending.found.iter().map(Vec::as_slice))
            .take(LISTS_KEPT)
            .collect();
        let store = self.options.check_cache.clone().expect("a cache is set");
        store.write(&pending.unit, &pending.key, &encode_kept(&kept));
        self.session.cache_stats.shadow_written += 1;
        Some(hash)
    }

    /// The list of what was read, answered, or the hole the net found.
    fn shadow_list(
        &self,
        pending: &ShadowPending,
        kernel: stitchwort_core::env::Reads,
        mut recorded: Reads,
        reported: bool,
    ) -> Result<Vec<(Ask, Key)>, String> {
        let (base, base_datas) = pending.base;
        // A scan made to word a diagnostic matters when one was reported
        // (its wording is part of the result), not when it was thrown away.
        if reported {
            recorded.scanned = recorded.scanned.or(recorded.diagnostic_scanned);
        }
        let mut asked: BTreeMap<Ask, Key> = recorded.asked.into_iter().collect();
        // Noted unanswered, and answered from the rows there were before
        // the component: the ones it pushed are its own.
        for (ask, answer) in asked.iter_mut() {
            match ask {
                Ask::AbstractHomes => *answer = self.homes_answer(base_datas),
                Ask::Abilities => *answer = self.abilities_answer(pending.abilities_at),
                Ask::Skips(path) => *answer = self.skips_answer(path, pending.skips_at),
                Ask::Reading(polarity, head) => {
                    *answer = self.readings_answer(*polarity, head, base);
                }
                Ask::Deciders(item) => *answer = self.deciders_answer(item, base),
                Ask::Test(name) => *answer = self.test_answer(name, pending.tests_at),
                Ask::Opaque => *answer = self.opaque_answer(base),
                Ask::Sealed(path) => match self.sealed_answer(path, base) {
                    Some(found) => *answer = found,
                    None => {
                        return Err(format!("a definition `{path}` unfolds has no hash"));
                    }
                },
                Ask::FieldNames(key) => {
                    *answer = crate::records::field_names_answer(self, key, base_datas);
                }
                Ask::BranchEquations(key) => {
                    *answer = crate::equation_notes::branch_equations_answer(self, key, base);
                }
                Ask::AliasMembers(x) => {
                    *answer = self.alias_members_answer(x, Some(&pending.names_at));
                }
                Ask::HelperKey(key) => {
                    let own = (self
                        .tables
                        .helper_keys
                        .changed_since(pending.helper_keys_at))
                    .iter()
                    .any(|(k, before)| k.as_str() == key && before.is_none());
                    let there = self.tables.helper_keys.contains_key(key) && !own;
                    *answer = reads::answer_of([&[u8::from(there)][..]]);
                }
                _ => {}
            }
        }
        for (ask, answer) in asked.iter_mut() {
            if let Some(before) = self.scope.answer_before(ask, &pending.names_at) {
                *answer = before;
            }
            if let Ask::Key(k) | Ask::HelperKey(k) = ask
                && let Some(product) = self.library_product(k)
            {
                *answer = product;
            }
        }
        let mut keys: Vec<HashKey> = (kernel.defs.iter().map(|&d| HashKey::Def(d)))
            .chain(kernel.datas.iter().map(|&d| HashKey::Data(d)))
            .chain(recorded.rows)
            .collect();
        let g = &self.ev();
        // A library product the component made is read, as it is where
        // another component made it first.
        let products = self.library_products_since(base);
        keys.retain(|k| match k {
            HashKey::Def(d) => d.0 < base || products.contains(d),
            HashKey::Data(d) => d.0 < base_datas,
        });
        let read: HashSet<HashKey> = keys.iter().copied().collect();
        // The net: what the component's terms mention from before it.
        // Defaults and other terms kept in rows are definitions of their
        // own (`%default` helpers), so in this range. A library product's
        // own terms are the library's, read while making it unrecorded.
        let mut terms: Vec<&Term> = Vec::new();
        for id in (base..g.env.def_count()).map(DefId) {
            if products.contains(&id) {
                continue;
            }
            let def = g.def(id);
            terms.push(def.ty());
            terms.extend(def.body().map(|b| &**b));
            terms.extend(def.own_run_body().map(|b| &**b));
        }
        for d in (base_datas..g.env.data_count()).map(DataId) {
            let data = g.data(d);
            terms.extend(data.params().iter().chain(data.indices()).map(|(_, t)| t));
            for ctor in data.ctors() {
                terms.extend(ctor.fields.iter().map(|(_, t)| t));
                terms.extend(&ctor.result);
            }
        }
        let hole = std::cell::Cell::new(None);
        for t in terms {
            codec::references(
                t,
                &mut |d| {
                    if (d.0 < base || products.contains(&d)) && !read.contains(&HashKey::Def(d)) {
                        hole.set(hole.get().or(Some(HashKey::Def(d))));
                    }
                },
                &mut |d| {
                    if d.0 < base_datas && !read.contains(&HashKey::Data(d)) {
                        hole.set(hole.get().or(Some(HashKey::Data(d))));
                    }
                },
            );
        }
        if let Some(k) = hole.get() {
            let path = match k {
                HashKey::Def(d) => g.def(d).path(),
                HashKey::Data(d) => g.data(d).path(),
            };
            return Err(format!("`{path}` is mentioned but wasn't read"));
        }
        drop(read);
        self.session.paths.borrow_mut().sync(g.env);
        for k in keys {
            let ask = match k {
                HashKey::Def(d) => Ask::Def(g.def(d).path().to_string()),
                HashKey::Data(d) => Ask::Data(g.data(d).path().to_string()),
            };
            let product = match &ask {
                Ask::Def(path) => self.library_product(path),
                _ => None,
            };
            asked
                .entry(ask)
                .or_insert_with(|| product.unwrap_or_else(|| self.decl_answer(k)));
        }
        let instances = self.tables.instances.rows();
        let written = instances.changed_since(pending.instances_at);
        for (i, h) in recorded.instances {
            if i.0 >= base_datas || h.0 >= base_datas {
                continue;
            }
            let ask = Ask::Instance(g.data(i).path().to_string(), g.data(h).path().to_string());
            asked.entry(ask).or_insert_with(|| {
                // A row the component wrote is asked about as it was.
                let row = match written.iter().find(|(k, _)| **k == (i, h)) {
                    Some((_, before)) => *before,
                    None => instances.get(&(i, h)),
                };
                self.instance_answer(row)
            });
        }
        let trace = self.unit.include_trace.borrow();
        for (path, hash) in trace.get(pending.includes_from..).unwrap_or_default() {
            asked.insert(Ask::File(path.clone()), *hash);
        }
        drop(trace);
        if recorded.scanned.is_some() || kernel.scanned.is_some() {
            if cache_debug() {
                let at = recorded.scanned.or(kernel.scanned).expect("one is");
                debug(&format!("{}: a scan at {at}", pending.unit));
            }
            // As at the start: the component is added to the prefix only
            // after this (`note_checked_component`).
            asked.insert(Ask::Scan, self.shadow_coarse_answer());
        }
        Ok(asked.into_iter().collect())
    }

    /// The answer `ask` gets now. `coarse` is [`Self::shadow_coarse_answer`].
    fn shadow_answer(&self, ask: &Ask, coarse: &Key) -> Key {
        if let Ask::Def(k) | Ask::Key(k) | Ask::HelperKey(k) = ask
            && let Some(product) = self.library_product(k)
        {
            return product;
        }
        let g = &self.ev();
        match ask {
            Ask::Scan => *coarse,
            Ask::Def(path) => {
                self.session.paths.borrow_mut().sync(g.env);
                let id = self.session.paths.borrow().unique_def(path);
                id.map_or([0; 32], |id| self.decl_answer(HashKey::Def(DefId(id))))
            }
            Ask::Data(path) => {
                self.session.paths.borrow_mut().sync(g.env);
                let id = self.session.paths.borrow().unique_data(path);
                id.map_or([0; 32], |id| self.decl_answer(HashKey::Data(DataId(id))))
            }
            Ask::Instance(i, h) => {
                self.session.paths.borrow_mut().sync(g.env);
                let paths = self.session.paths.borrow();
                match (paths.unique_data(i), paths.unique_data(h)) {
                    (Some(i), Some(h)) => {
                        drop(paths);
                        let rows = self.tables.instances.rows();
                        self.instance_answer(rows.get(&(DataId(i), DataId(h))))
                    }
                    _ => [0; 32],
                }
            }
            Ask::File(path) => (self.session.include_files.as_ref())
                .and_then(|files| files.read(path).ok())
                .map_or([0; 32], |text| *blake3::hash(text.as_bytes()).as_bytes()),
            Ask::Project(q) => self.session.project.answer(q),
            Ask::Made(key) => {
                let done = self.tables.equations_done.iter().any(|k| k == key);
                reads::answer_of([&[u8::from(done)][..]])
            }
            Ask::AbstractHomes => self.homes_answer(g.env.data_count()),
            Ask::Abilities => self.abilities_answer(self.tables.abilities.count()),
            Ask::Skips(path) => self.skips_answer(path, self.tables.equation_skips.count()),
            Ask::Reading(polarity, head) => {
                self.readings_answer(*polarity, head, g.env.def_count())
            }
            Ask::Deciders(item) => self.deciders_answer(item, g.env.def_count()),
            Ask::Test(name) => self.test_answer(name, self.tables.tests.count()),
            Ask::AliasMembers(x) => self.alias_members_answer(x, None),
            Ask::Opaque => self.opaque_answer(g.env.def_count()),
            // No list has the answer of one that can't be worked out.
            Ask::Sealed(path) => (self.sealed_answer(path, g.env.def_count())).unwrap_or_default(),
            Ask::FieldNames(key) => {
                crate::records::field_names_answer(self, key, g.env.data_count())
            }
            Ask::BranchEquations(key) => {
                crate::equation_notes::branch_equations_answer(self, key, g.env.def_count())
            }
            Ask::HelperKey(k) => {
                reads::answer_of([
                    &[u8::from(self.tables.helper_keys.contains_key(k.as_str()))][..],
                ])
            }
            Ask::OwnInstance(interface, item) => self.own_instance_answer(interface, item),
            Ask::Declares(name) => self.declares_answer(name),
            Ask::Referenced(key) => {
                reads::answer_of([&[u8::from(self.unit.module.referenced.contains(key))][..]])
            }
            Ask::ArithmeticForAuto => self.unit.asked().arithmetic_for_auto_answer(),
            _ => self.scope.answer(ask),
        }
    }

    /// If `path` names a library product, the time function (or
    /// `failTime`) of a library or core definition, made on demand by
    /// whichever component names it first: the answer every question about
    /// it gets, read as a declaration ([`Ask::Def`]) or as a name
    /// ([`Ask::Key`], [`Ask::HelperKey`]), whether it is made yet or not.
    /// Its content is a function of the library's source and this build
    /// (part of every list's key), so the answer is the key of the owner's
    /// library file, which covers the text of every file it needs, and of
    /// the core.
    pub(crate) fn library_product(&self, path: &str) -> Option<Key> {
        let (owner, _) = crate::time::owner_path(path)?;
        let index = self.library_index()?;
        let file = index.owner_of_path(owner)?;
        let core = self.session.core_digest;
        Some(reads::answer_of([
            &b"library product"[..],
            path.as_bytes(),
            &self.library_key(file)[..],
            core.as_ref().map_or(&[][..], |d| &d[..]),
        ]))
    }

    /// The library products ([`Self::library_product`]) among the
    /// definitions from `base` on.
    fn library_products_since(&self, base: usize) -> HashSet<DefId> {
        let g = &self.ev();
        (base..g.env.def_count())
            .map(DefId)
            .filter(|&id| self.library_product(g.def(id).path()).is_some())
            .collect()
    }

    /// The answer to a read of declaration `key` (rows D and R): its
    /// interface hash (which covers everything its content reaches), its
    /// state, whether it stands for a failure or an open goal, its rows
    /// in the tables keyed by a declaration, and for an opaque definition
    /// what it brings to one that unfolds it ([`Self::brought_answer`]).
    fn decl_answer(&self, key: HashKey) -> Key {
        let g = &self.ev();
        let (state, stand_in, hash) = match key {
            HashKey::Def(id) => {
                let def = g.def(id);
                (
                    def.state() as u8,
                    def.assumption().is_some(),
                    interface_hash(g, id).ok().flatten(),
                )
            }
            HashKey::Data(d) => (
                g.data(d).state() as u8,
                false,
                data_hash(g, d).ok().flatten(),
            ),
        };
        let rows = self.row_dump_by_path(key);
        let known = self.caches.unhashed.borrow().get(&key).copied();
        let unhashed = known.unwrap_or_else(|| {
            let found = unhashed(g, key, false);
            if state == State::Final as u8 {
                self.caches.unhashed.borrow_mut().insert(key, found);
            }
            found
        });
        let brought = match key {
            HashKey::Def(id) if g.def(id).opaque() && !g.def(id).theorem() => {
                self.brought_answer(id)
            }
            // No list may name it.
            _ => Vec::new(),
        };
        reads::answer_of([
            &[
                state,
                u8::from(stand_in),
                u8::from(self.tables.is_unfinished(key)),
            ][..],
            hash.as_ref().map_or(&[][..], |h| &h.0[..]),
            rows.as_bytes(),
            &unhashed[..],
            &brought,
        ])
    }

    /// What opaque definition `id` brings to a declaration that unfolds it
    /// ([`Self::brought_by`]), each by path and interface hash: `id`'s own
    /// hash has only what `id` can reach of it, and a change to the rest can
    /// change what the kernel accepts of its reader (SW-9114). Not the
    /// sealed definitions of `id`'s own home, every one before it, which are
    /// a question of their own ([`Self::sealed_together`]): an edit to one
    /// would check again whatever reads any after it.
    fn brought_answer(&self, id: DefId) -> Vec<u8> {
        let g = &self.ev();
        let mut w = Writer::default();
        for other in self.brought_by(&[id]) {
            if self.sealed_together(id, other) {
                continue;
            }
            w.str(g.def(other).path());
            match interface_hash(g, other) {
                Ok(Some(hash)) => w.raw(&hash.0),
                _ => w.str("no hash"),
            }
        }
        w.bytes
    }

    /// The answer to a search for an instance (row I): the instance found,
    /// by path and declaration answer, and whether it is valid; or none.
    fn instance_answer(&self, row: Option<&crate::interfaces::InstanceInfo>) -> Key {
        match row {
            None => [0; 32],
            Some(info) => {
                let path = self.ev().def(info.def).path().to_string();
                reads::answer_of([
                    path.as_bytes(),
                    &self.decl_answer(HashKey::Def(info.def))[..],
                    &[u8::from(info.valid)][..],
                ])
            }
        }
    }

    /// Declaration `key`'s rows in the tables keyed by a declaration, the
    /// same in every session that holds the same declarations: what they
    /// mention by path, not by load-order number, and no positions
    /// ([`dump::by_path`]).
    fn row_dump_by_path(&self, key: HashKey) -> String {
        dump::by_path(&self.session.paths, &self.kernel.env, || {
            self.tables.row_dump(key)
        })
    }

    /// Whether definition `id` is one the module can see, by `auto`'s rule
    /// ([`crate::auto::visible`]): the module's own, those of the
    /// namespaces it depends on, the library files it reaches, and the
    /// prelude.
    ///
    /// The read mark stays off while the test runs: it reads declarations
    /// by id ([`Elaborator::ev`]), and whether each is on a list is a fact
    /// about what the session happened to load, not about the component
    /// reading it, so those reads must not land on the component's list.
    fn sees_def(&self, id: DefId) -> bool {
        let paused = self.kernel.env.pause_reads();
        let seen = crate::auto::visible(self, id);
        self.kernel.env.resume_reads(paused);
        seen
    }

    /// [`Ask::AbstractHomes`]' answer: the homes of the first `upto` data
    /// types that are abstract, each with its type and whether it counts
    /// for the namespace being checked, which seals more once it uses one.
    ///
    /// A list has those from before the component, as when it is asked again
    /// (SW-9124). An abstract type that the component declares itself is its
    /// output: its home is the namespace, so the row follows from the source,
    /// which is in the list's key.
    fn homes_answer(&self, upto: usize) -> Key {
        let g = &self.ev();
        let mut homes: Vec<String> = (self.tables.abstract_homes.rows_unrecorded())
            .iter()
            .filter(|(d, _)| d.0 < upto)
            .map(|(d, home)| {
                let counts = self.home_counts(home);
                format!("{} {home} {counts}", g.data(*d).path())
            })
            .collect();
        homes.sort();
        reads::answer_strs(homes.iter().map(String::as_str))
    }

    /// [`Ask::Abilities`]' answer: those of the first `upto` abilities the
    /// module can see (`auto::visible` of the ability's `%res`), each with
    /// every field, its declarations by path, sorted.
    ///
    /// Every reader reaches a row it can use only through something the
    /// module sees: an index from a name it resolved, or a search by the
    /// operation type of a term it read (`effects.rs`' `decode`, `time.rs`'
    /// `failing_ops`), and an ability is declared with its operation type.
    /// A search that finds nothing finds nothing among these too. No
    /// reader depends on the order of the rows (each search matches one
    /// unique operation type, and `effects.rs` sorts rows by `order`) or
    /// lets an index reach a result, so neither is in the answer: both
    /// depend on what else the session loaded first.
    fn abilities_answer(&self, upto: usize) -> Key {
        let g = &self.ev();
        let rows = self.tables.abilities.rows_unrecorded();
        let seen: Vec<_> = (rows[..upto.min(rows.len())].iter())
            .filter(|a| self.sees_def(a.res))
            .collect();
        let mut answers: Vec<Vec<String>> = Vec::new();
        for a in seen {
            let mut parts = Vec::new();
            parts.extend([
                a.name.clone(),
                g.data(a.op_data).path().to_string(),
                g.def(a.res).path().to_string(),
                g.def(a.elim).path().to_string(),
                a.ops.len().to_string(),
            ]);
            parts.extend(a.ops.iter().cloned());
            parts.extend([
                a.order.resumes.to_string(),
                a.order.outside_library.to_string(),
                a.order.path.clone(),
            ]);
            answers.push(parts);
        }
        answers.sort();
        reads::answer_strs(answers.iter().flatten().map(String::as_str))
    }

    /// [`Ask::Skips`]' answer: the rows among the first `upto` skipped
    /// equations whose definition has `path`, in order, each with its
    /// suffix and reason.
    fn skips_answer(&self, path: &str, upto: usize) -> Key {
        let g = &self.ev();
        let rows = self.tables.equation_skips.rows_unrecorded();
        let found = (rows[..upto.min(rows.len())].iter())
            .filter(|(f, ..)| &**g.def(*f).path() == path)
            .flat_map(|(_, suffix, why)| [suffix.as_str(), why.as_str()]);
        reads::answer_strs(found)
    }

    /// [`Ask::Reading`]'s answer: the readings filed under the key among
    /// the theorems before `below`, by path.
    fn readings_answer(&self, polarity: bool, head: &str, below: usize) -> Key {
        let found = self.readings_before(polarity, head, below);
        reads::answer_strs(found.iter().map(String::as_str))
    }

    /// [`Ask::Deciders`]' answer: the procedures `auto` tries from item
    /// `item`, of the definitions before `below`, by path in order.
    fn deciders_answer(&self, item: &str, below: usize) -> Key {
        let found = crate::auto::deciders_before(self, item, below);
        reads::answer_strs(found.iter().map(String::as_str))
    }

    /// [`Ask::Test`]'s answer: whether the namespace's first `upto` tests
    /// have one called `name`.
    fn test_answer(&self, name: &str, upto: usize) -> Key {
        let tests = self.tables.tests.rows_unrecorded();
        let from = self.unit.module.first_test.min(upto).min(tests.len());
        let there = tests[from..upto.min(tests.len())]
            .iter()
            .any(|t| t.name == name);
        reads::answer_of([&[u8::from(there)][..]])
    }

    /// [`Ask::AliasMembers`]' answer: the keys called `x` whose owner is a
    /// definition the module can see, sorted, leaving out the keys
    /// declared since `at` (the component's own).
    fn alias_members_answer(&self, x: &str, at: Option<&crate::scope::NamesAt>) -> Key {
        let mut keys: Vec<&String> = (self.scope.keys_unrecorded())
            .filter(|k| {
                k.rsplit_once('.').is_some_and(|(owner, member)| {
                    member == x && self.alias_owner_visible(owner) && self.alias_owner_visible(k)
                })
            })
            .filter(|k| at.is_none_or(|at| !self.scope.new_since(k, at)))
            .collect();
        keys.sort();
        reads::answer_strs(keys.into_iter().map(String::as_str))
    }

    /// [`Ask::Opaque`]'s answer: whether a definition before `below` that
    /// the module can see is opaque.
    fn opaque_answer(&self, below: usize) -> Key {
        let defs = self.kernel.env.defs();
        let any = (0..below.min(defs.len())).any(|i| defs[i].opaque() && self.sees_def(DefId(i)));
        reads::answer_of([&[u8::from(any)][..]])
    }

    /// Whether `owner` names a definition the module can see
    /// ([`Self::sees_def`]): an alias, or one of its functions.
    pub(crate) fn alias_owner_visible(&self, owner: &str) -> bool {
        let Some((Global::Def(alias), _)) = self.scope.stored_unrecorded(owner) else {
            return false;
        };
        self.sees_def(*alias)
    }

    /// The coarse question's answer (§4.4): everything the namespace
    /// admitted so far, which of it is written above, the namespaces it
    /// imports by their digests and names, and the library files it
    /// reaches with their keys.
    fn shadow_coarse_answer(&self) -> Key {
        let mut h = blake3::Hasher::new();
        h.update(&self.library_interface());
        h.update(self.unit.module.proof_prefix.clone().finalize().as_bytes());
        let module = &self.unit.module;
        if let Some(&item) = module.current.first() {
            let (file, position) = (module.items[item].file, module.items[item].position);
            for &(other_file, other) in &module.checked_at {
                h.update(&[u8::from(other_file == file && other < position)]);
            }
        }
        for dependency in module.closure.as_deref().unwrap_or_default() {
            h.update(dependency.as_bytes());
            match self.session.namespace_keys.get(dependency) {
                Some(known) => match known.digest {
                    Some(digest) => h.update(&digest),
                    None => h.update(&known.key),
                },
                None => h.update(b"none"),
            };
        }
        // The library files the namespace can reach, not those the session
        // happens to have loaded (which a `--jobs` worker and one session
        // checking everything differ in, SW-6359): elaboration sees a
        // library declaration only through the reach (`auto::visible`), and
        // the reach is a function of the namespace's needs and its
        // closure's (`set_library_reach`). Each with its key, the text of
        // the file and of those it needs, as the blunt key has them: the
        // library's interface covers only its names, and a scan may read
        // any declaration in reach (SW-6375).
        if let (Some(index), Some(reach)) = (self.library_index(), &module.library_reach) {
            let keys = self.library_keys(reach);
            h.update(&(reach.len() as u64).to_le_bytes());
            for &f in reach.iter() {
                h.update(index.files[f].path.as_bytes());
                h.update(&[0]);
                h.update(&keys[&f]);
            }
        }
        *h.finalize().as_bytes()
    }

    /// What checking the component of `items` gave, for comparing runs:
    /// everything it made, by range rather than by item, so that what an
    /// item makes besides its own declarations (a parameter's default, an
    /// equation, a time function) counts too. Each definition and data type
    /// from `pending.base` on, whole (names and marks included, which the
    /// content hashes leave out), with its rows in the tables keyed by a
    /// declaration; the names the component declared; the instance rows it
    /// wrote; each item's status and the diagnostics, positions left out.
    /// Equal fingerprints mean a replay would give the same result, up to
    /// positions and what finding 6 of docs/reviews/SW-6353-cache-stage-3.md
    /// lists (imports marked used, library files loaded, rows written on
    /// earlier declarations).
    fn shadow_fingerprint(
        &self,
        pending: &ShadowPending,
        items: &[usize],
        diagnostics: &[(usize, Diagnostic)],
    ) -> Key {
        let g = &self.ev();
        let (base, base_datas) = pending.base;
        let mut h = blake3::Hasher::new();
        let mut part = |bytes: &[u8]| {
            h.update(&bytes.len().to_le_bytes());
            h.update(bytes);
        };
        for item in items {
            part(&[self.unit.module.items[*item].status as u8]);
        }
        // A library product it made is the library's, not its own: where
        // another component made it first, this one only read it.
        let products = self.library_products_since(base);
        for id in (base..g.env.def_count()).map(DefId) {
            if products.contains(&id) {
                continue;
            }
            part(g.def(id).path().as_bytes());
            match def_hash(g, id) {
                Ok(Some(c)) => part(&c.0),
                _ => part(b"no hash"),
            }
            part(&unhashed(g, HashKey::Def(id), true));
            part(self.row_dump_by_path(HashKey::Def(id)).as_bytes());
        }
        for d in (base_datas..g.env.data_count()).map(DataId) {
            part(g.data(d).path().as_bytes());
            match data_hash(g, d) {
                Ok(Some(c)) => part(&c.0),
                _ => part(b"no hash"),
            }
            part(&unhashed(g, HashKey::Data(d), true));
            part(self.row_dump_by_path(HashKey::Data(d)).as_bytes());
        }
        // Names inside the library (a library product's key, and its owner
        // made a namespace by it) are the library's too.
        let index = self.library_index();
        for ask in self.scope.asks_written_since(&pending.names_at) {
            if let Ask::Key(k) | Ask::Namespace(k) = &ask
                && index.as_ref().is_some_and(|i| i.owner_of_path(k).is_some())
            {
                continue;
            }
            part(format!("{ask:?}").as_bytes());
            part(&self.scope.answer(&ask));
            if let Ask::Key(key) = &ask {
                part(self.scope.stored_path(key, g).as_bytes());
            }
        }
        let instances = self.tables.instances.rows();
        for (&(interface, ty), _) in instances.changed_since(pending.instances_at) {
            part(g.data(interface).path().as_bytes());
            part(g.data(ty).path().as_bytes());
            part(&self.instance_answer(instances.get(&(interface, ty))));
        }
        for (_, d) in diagnostics {
            part(&[d.severity as u8]);
            part(d.code.as_bytes());
            part(d.message.as_bytes());
            for label in &d.labels {
                part(label.message.as_bytes());
            }
            for note in &d.notes {
                part(note.as_bytes());
            }
        }
        *h.finalize().as_bytes()
    }
}

/// Mentions by path: the content of what a term mentions is a question of
/// its own.
struct ByPath<'g> {
    g: &'g Ev<'g>,
}

impl codec::Refs for ByPath<'_> {
    fn def(&mut self, w: &mut Writer, id: DefId) {
        w.str(self.g.def(id).path());
    }

    fn data(&mut self, w: &mut Writer, id: DataId) {
        w.str(self.g.data(id).path());
    }

    fn span(&mut self, _: &mut Writer, _: Span) {}

    fn span_after(&mut self, _: &mut Writer, _: Span, _: &mut u32) {}
}

/// What the elaborator can read of declaration `key` that its content hash
/// leaves out (row D, docs/proposals/cache-end-state.md §4.3): the binder
/// names in its type, which named arguments read, its marks, and for a
/// data type the names of its parameters, indices, constructors and
/// fields, and their marks. `whole` adds what only the component that
/// made it needs compared, for the fingerprint: a definition's bodies and
/// its `unfolding` list. Positions are left out, and so are a theorem's
/// `stated` and `unproved` marks, which say how the session came by its
/// proof (checked here, or loaded from a cache entry or left for another
/// job) and not what a reader sees: to every reader it is the proved
/// theorem. With them, the same theorem had two answers in two sessions.
fn unhashed(g: &Ev, key: HashKey, whole: bool) -> Key {
    let mut w = Writer::default();
    let term = |w: &mut Writer, t: &Term| binder_names(g, w, t);
    match key {
        HashKey::Def(id) => {
            let def = g.def(id);
            w.str(def.name());
            term(&mut w, def.ty());
            for flag in [
                def.theorem(),
                def.instance(),
                def.fold(),
                def.opaque(),
                def.tailrec(),
                def.export(),
                def.param_default(),
                def.proof_hidden(),
                def.assumption().is_some(),
            ] {
                w.bool(flag);
            }
            w.usize(def.validators().len());
            if whole {
                for body in [def.body(), def.own_run_body()] {
                    match body {
                        Some(body) => term(&mut w, body),
                        None => w.str("none"),
                    }
                }
                w.usize(def.unfolding().len());
                for &u in def.unfolding().iter() {
                    w.str(g.def(u).path());
                }
            }
        }
        HashKey::Data(d) => {
            let data = g.data(d);
            w.str(data.name());
            for (name, ty) in data.params().iter().chain(data.indices()) {
                w.str(name);
                term(&mut w, ty);
            }
            for flag in (data.auto_params().iter())
                .chain(data.proof_params())
                .copied()
                .chain([data.record(), data.new_type(), data.eta(), data.no_eta()])
            {
                w.bool(flag);
            }
            w.usize(data.validators().len());
            for ctor in data.ctors() {
                w.str(&ctor.name);
                for (name, ty) in &ctor.fields {
                    w.str(name);
                    term(&mut w, ty);
                }
                for t in &ctor.result {
                    term(&mut w, t);
                }
                for &flag in ctor.implicit.iter().chain([&ctor.braced]) {
                    w.bool(flag);
                }
            }
        }
    }
    *blake3::hash(&w.bytes).as_bytes()
}

/// The binder names in `t`, and the paths of what it mentions, which its
/// content hash leaves out (the hash covers the rest), walked as a tree so that how its sub-terms share
/// memory doesn't matter. A term too large to walk so (a proof whose
/// sub-terms are shared many times over) is written whole, by content.
fn binder_names(g: &Ev, w: &mut Writer, root: &Term) {
    const NODES: usize = 1 << 14;
    let mut names = Writer::default();
    let mut stack = vec![root];
    let mut visited = 0;
    while let Some(t) = stack.pop() {
        visited += 1;
        if visited > NODES {
            let mut terms = TermWriter::by_content();
            match terms.term(&mut ByPath { g }, root) {
                Ok(i) => w.usize(i as usize),
                Err(_) => w.str("unwritable"),
            }
            w.blob(&terms.nodes.bytes);
            for s in &terms.strings {
                w.str(s);
            }
            return;
        }
        match t {
            Term::Pi(x, ..) | Term::Lam(x, ..) | Term::Let(x, ..) => names.str(x),
            // By path: the hashes name what a term mentions by content.
            Term::Def(id) => names.str(g.def(*id).path()),
            Term::Data(d, _) | Term::Ctor(d, ..) => names.str(g.data(*d).path()),
            Term::Case(_, _, branches) => {
                for branch in branches.iter() {
                    for x in &branch.names {
                        names.str(x);
                    }
                }
            }
            _ => {}
        }
        t.for_each_child(|child, _| stack.push(child));
    }
    w.blob(&names.bytes);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lists_round_trip() {
        let list = List {
            asked: vec![
                (Ask::Key("P.A.helper".into()), [1; 32]),
                (Ask::Import(2, "x".into()), [2; 32]),
                (Ask::Instance("Std.Eq".into(), "Std.Nat".into()), [3; 32]),
                (Ask::Project(Question::Namespace("P.B".into())), [4; 32]),
                (Ask::Scan, [5; 32]),
                (Ask::Made("Std.List.map".into()), [6; 32]),
                (
                    Ask::OwnInstance("Std.DecEq".into(), "Colour".into()),
                    [7; 32],
                ),
                (Ask::Declares("Colour.ext".into()), [8; 32]),
                (Ask::Aliases(0), [10; 32]),
                (Ask::ArithmeticForAuto, [11; 32]),
            ],
            fingerprint: [9; 32],
        };
        let files = ["a.sw", "m.sw", "z.sw"];
        let bytes = encode(&list, &files);
        let back = decode(&bytes, &files).expect("decodes");
        assert_eq!(back.asked, list.asked);
        assert_eq!(back.fingerprint, list.fingerprint);
        let mut corrupt = bytes.clone();
        corrupt[10] ^= 1;
        assert!(
            decode(&corrupt, &files).is_none(),
            "a checksum catches a flipped bit"
        );
    }

    /// A question about a file follows the file's name (SW-6413): a file
    /// added that sorts before it shifts its index, not what is asked.
    #[test]
    fn a_question_about_a_file_follows_its_name() {
        let list = List {
            asked: vec![(Ask::Import(2, "x".into()), [2; 32])],
            fingerprint: [9; 32],
        };
        let bytes = encode(&list, &["m.sw", "n.sw", "z.sw"]);
        let back = decode(&bytes, &["a.sw", "m.sw", "n.sw", "z.sw"]).expect("decodes");
        assert_eq!(back.asked, vec![(Ask::Import(3, "x".into()), [2; 32])]);
        assert!(
            decode(&bytes, &["m.sw", "n.sw"]).is_none(),
            "a file no longer in the namespace: no list"
        );
    }
}
