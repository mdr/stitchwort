//! The check cache (docs/proposals/check-cache.md): the elaborated result
//! of a standard library file (stage 1) or of a project namespace (stage
//! 2), kept between runs, so a later run loads it instead of elaborating it
//! again.
//!
//! - **What an entry holds** (§5.1): everything loading the unit adds that
//!   later code reads. That is the kernel's new definitions and data types,
//!   with every flag, and the elaborator's side tables: the names it
//!   declares, records, interfaces, instances, abilities, the data types'
//!   owners, why `==`/`show`/`compare` aren't derived, lifted helpers,
//!   local definitions' keys, tests, warnings, and what code navigation
//!   recorded. Declarations are referred to by full path and the interface
//!   hash they are expected to have, never by load-order ids, and spans as
//!   (file, byte range). A navigation target in another unit's file is kept
//!   by the name of its declaration (§4.3); any other position in a project
//!   file outside the unit's own is recorded with the project's sources,
//!   and the entry misses when they change.
//! - **Loading is replay** (§5.2): the declarations go to the kernel in the
//!   order elaborating made them, through its trusted admission
//!   (`check::admit_trusted_*`), which installs what it checked when the
//!   entry was written without checking it again (stage 3, D1660, which
//!   reverses D277). So both elaboration and the kernel's checks are
//!   skipped, and an entry that is loaded is trusted: `--no-cache` is the
//!   full check. `Elaborator::admit_replayed` is the one place that submits
//!   them.
//! - **The key** (§4.2) is computed before anything is elaborated, from
//!   what is read: the format, the modes and limits that change results,
//!   and the unit's text. For a library file: its path and text, and the keys
//!   of the library files it needs. For a project namespace: the hash of
//!   its sources the host gives ([`Elaborator::set_namespace_sources`]: its
//!   files' names and text, and `stitchwort.yaml`)
//!   and, for each namespace it depends on, its interface digest if this
//!   session wrote or replayed its entry, or else its key, with what
//!   `import` brings from it (docs/proposals/interface-digest-cache.md).
//!   The list of the project's namespaces isn't in it: the entry holds the
//!   questions its elaboration asked of the list, with their answers
//!   (`state::project_names`), and replay (and a plain `check` deciding to
//!   leave the namespace out) asks them again first
//!   (docs/proposals/cache-namespace-list.md). The
//!   digest is the hash of the entry without sealed theorems' proofs,
//!   positions, warnings and navigation (`Elaborator::encode_pass`), so a
//!   proof edit or a comment replays the namespaces above. Which
//!   library files a namespace loads is only known once it is elaborated,
//!   so its entry lists them with the key each had, and replay (and a plain
//!   `check` deciding to leave the namespace out) first compares them
//!   with the keys now. The files it `include`s are listed in its entry
//!   with a hash of their text, and read again to check them.
//! - **The stamp** says who wrote the entry: the compiler build, its kernel
//!   side ([`Store::kernel`]), the core the session elaborated and the
//!   library's index of names ([`Elaborator::library_interface`], which
//!   every unit's elaboration reads), and whether it is exact. An entry is
//!   an exact hit only for the build that wrote it, against this core and
//!   index, in a session that
//!   carried nothing over. Where carrying over is on
//!   ([`Elaborator::set_carry_over`]), an entry with the same key whose
//!   kernel side is this build's is a carried-over hit: some build with
//!   this kernel accepted these terms from this source, but this build's
//!   elaborator hasn't confirmed they are what it would make
//!   (docs/proposals/check-cache-across-updates.md). Carried-over hits are
//!   counted apart ([`Stats::carried_over`]) for the host to report.
//! - **An entry that doesn't fit is a miss**: a corrupt one (checksum), one
//!   for another key or cache directory (salt), one whose dependencies don't
//!   have the expected hashes. The unit is then elaborated, and the entry
//!   rewritten. Only units without errors are written (D284). An entry the
//!   kernel refuses partway through its replay is undone to where it began
//!   (`Kernel::forget_since`) and is a miss too, but it is never expected:
//!   it means a key that misses an input or an encoder that is wrong, so
//!   it is counted (`Stats::refused`) and the differential tests check
//!   there are none (docs/proposals/check-cache-trust.md).
//! - **Time functions** (`f.time`, `crate::time`) are made by the first
//!   unit that names them, which need not be `f`'s. A library file's entry
//!   holds only those of its own definitions, and so does a project
//!   namespace's: one of another unit's is in no entry
//!   (`Owners::enter_apart`), and the entry names it, so that it is made
//!   first where it isn't yet (`make_time_dependencies`). So the entry is
//!   the same whatever else the writing session had loaded (SW-9003,
//!   SW-9015), and loads in every session. The records of a namespace's
//!   components (`def_record`, `proof_record`) hold none either, and say
//!   which ones the component asked for, for the namespace's entry.
//!
//! This module only encodes and replays. Where entries are kept is the
//! [`Store`] a host gives the elaborator (the CLI's is a directory).

pub(crate) mod codec;
mod core_entry;
pub(crate) mod def_record;
mod deferral;
mod dump;
mod equations_entry;
mod proof_record;
mod rows;
pub(crate) mod shadow;
pub mod switches;
mod type_index_entry;

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::kernel;
use stitchwort_core::Kernel;
use stitchwort_core::budget::ResourceError;
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::globals::HashKey;
use stitchwort_core::globals::{Ctor, State};
use stitchwort_core::hash::{ContentHash, data_hash, def_hash, has_interface, interface_hash};
use stitchwort_core::native::Native;
use stitchwort_core::registry::{Builtin, Home, Kind};
use stitchwort_core::{DataId, DefId, Ev, Name, Sort, Term};
use stitchwort_syntax::{FileId, Span};

use crate::library::{Needs, PendingKind};
use crate::nav::{LocalType, LocalUse, NamedUse, Noted, ParamBinder};
use crate::project::SourceUnit;
use crate::scope::ScopeOp;
use crate::state::project_names::Question;
use crate::state::{self, Transaction, UnitId};
use crate::{Elaborator, Global};
pub(crate) use codec::Read;
use codec::{Bad, ReadRefs, Reader, Refs, TermWriter, Terms, Writer, bad};
pub(crate) use proof_record::ProofPending;
use stitchwort_syntax::{Diagnostic, Label, Severity};

/// The version of the entry format, part of every key: a change to what an
/// entry holds or how it is written bumps it, and old entries are misses.
pub const FORMAT: u32 = 72;

const MAGIC: &[u8; 8] = b"SWCHECK\0";

/// A dependency in an entry's header: kind (0 a definition, 1 a data
/// type), full path, and the content hash it must have.
type Dep = (u8, String, ContentHash);

/// A key: a BLAKE3 hash.
pub type Key = [u8; 32];

/// What the namespaces after a project namespace know of it: its key, and
/// its interface digest if this session wrote its entry or replayed it from
/// one (or, for a plain `check` planning what to leave out, found one that
/// fits). A namespace's key covers each dependency's digest where it has
/// one, and its key otherwise (docs/proposals/interface-digest-cache.md
/// §1.2): so a namespace checked with an error or a goal, or not written,
/// is covered by its text as before.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct NamespaceKey {
    pub(crate) key: Key,
    pub(crate) digest: Option<Key>,
}

/// A project namespace's entry name and digest, for `stitchwort dev keys`.
#[derive(Clone, Debug)]
pub struct NamespaceKeyReport {
    pub unit: String,
    pub key: Key,
    pub digest: Option<Key>,
}

/// A project namespace's entry name and key, with the parts the key is
/// built from, for `STITCHWORT_CACHE_DEBUG`.
pub(crate) struct NamespaceCacheKey {
    pub(crate) unit: String,
    pub(crate) key: Key,
    /// One readable line per part of the key, printed indented under the
    /// namespace's line when it has to be elaborated.
    pub(crate) inputs: Vec<String>,
}

/// Where entries are kept, by unit (a library file) and key.
pub trait Store {
    /// The compiler build, part of every entry's stamp: its version and a
    /// fingerprint of its source. An entry is an exact hit only for the
    /// build that wrote it.
    fn compiler(&self) -> &str;
    /// The kernel side of the compiler build, part of every entry's stamp:
    /// a fingerprint of the Rust that decides whether core terms are
    /// accepted (`crates/core` and what it is built with). An entry another
    /// build wrote is a carried-over hit only when this matches
    /// (docs/proposals/check-cache-across-updates.md §4.1). A store that
    /// doesn't say has the whole build as its kernel side, so it never
    /// carries anything over.
    fn kernel(&self) -> &str {
        self.compiler()
    }
    /// The random salt (§3.1) of the cache directory where `unit`'s entries
    /// are kept (the library's may be in another than a project's): an entry
    /// written with another is a miss.
    fn salt(&self, unit: &str) -> [u8; 16];
    /// The entry for `unit` and `key`. For a library file, whoever is told
    /// that there is none elaborates it, and a store may act on that (say
    /// that the library is being checked, or have others wait for the entry).
    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>>;
    /// [`Self::read`] by one who has somewhere else to look if there is none.
    /// A store that acts on a missing entry, or is around another store,
    /// has its own.
    fn peek(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.read(unit, key)
    }
    /// The entries other builds wrote for `unit` and `key`, newest first:
    /// the candidates for a carried-over hit. None by default.
    fn read_others(&self, _unit: &str, _key: &Key) -> Vec<Vec<u8>> {
        Vec::new()
    }
    /// Best effort: a cache that can't be written just means elaborating
    /// again next time.
    fn write(&self, unit: &str, key: &Key, entry: &[u8]);
    /// Library file `unit` at `key` was elaborated after a read found no
    /// entry, and no entry will be written for it (it failed, can't be
    /// cached, or was cancelled). A store that tells concurrent readers
    /// that one is making an entry lets them go. Nothing by default.
    fn abandon(&self, _unit: &str, _key: &Key) {}
    /// Whether an entry written for `unit` now would be kept, so that one
    /// read later may find it: a store that drops some units' writes says
    /// so, and what only an entry would be made for isn't (the equations
    /// segments, `equations_entry`). Yes by default.
    fn keeps(&self, _unit: &str) -> bool {
        true
    }
    /// The interface entry made in this run for project namespace `unit`
    /// at `key` ([`InterfaceEntry`]), if this store holds one: only the
    /// store `check --jobs` gives its workers does, in memory, for the run
    /// (docs/proposals/parallel-checking-stage-3.md §3, D3735). Read only
    /// by a session that loads without proofs, after its own entry for
    /// `key` is missing. None by default, which every store on disk keeps:
    /// an interface entry is never written to one.
    fn read_interface(&self, _unit: &str, _key: &Key) -> Option<Vec<u8>> {
        None
    }
}

/// What an interface pass of a project namespace gives
/// ([`Elaborator::set_interface_pass`],
/// docs/proposals/parallel-checking-stage-3.md §3): an entry in the format
/// of a whole entry, under the namespace's own key, holding its
/// definitions and the statements of its theorems, with the theorems whose
/// proofs were left out ([`Self::deferred`]) as stated theorems whose
/// proofs haven't been checked, each with no full hash, and an empty part
/// B. A session that loads it ([`Store::read_interface`]) holds those as
/// unproved theorems too, so it may report nothing and write nothing to
/// disk that depends on it. It is for the run's memory only: nothing
/// writes it to a store.
#[derive(Clone, Debug)]
pub struct InterfaceEntry {
    /// The namespace's unit and key, as its whole entry has them.
    pub unit: String,
    pub key: Key,
    /// Its interface digest, which a whole entry from its proof job must
    /// have too, or the entries checked against this one are never found
    /// (the key chain, §5).
    pub digest: Key,
    pub bytes: Vec<u8>,
    /// How many theorems' proofs were left out.
    pub deferred: usize,
}

/// What the cache did in a session.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Library files loaded from an entry.
    pub hits: usize,
    /// Library files elaborated: no entry, or one that didn't fit.
    pub misses: usize,
    /// Library files' entries written.
    pub written: usize,
    /// Library files elaborated that can't be cached (see
    /// `Elaborator::encode`).
    pub uncacheable: usize,
    /// The same four for project namespaces.
    pub namespace_hits: usize,
    pub namespace_misses: usize,
    pub namespace_written: usize,
    pub namespace_uncacheable: usize,
    /// Namespaces checked without an error but not written because one they
    /// use failed (SW-2951). Their entry would be valid; writing it under
    /// the broken dependency's key would evict the one a fixed source finds
    /// again. Unlike `namespace_uncacheable`, this clears when that error
    /// is fixed.
    pub namespace_waiting_on_error: usize,
    /// Namespace entries found not to fit after their replay had begun
    /// (loading the library files they need): the namespace is then
    /// elaborated in what the replay left. Never expected of an exact entry;
    /// the differential test checks there are none. (A carried-over entry
    /// whose library files changed finds it out here.)
    pub late_misses: usize,
    /// Entries, of library files or namespaces, whose declarations the
    /// kernel refused partway through their replay, or that bound other
    /// built-ins than they say: what they added is undone, and the unit
    /// elaborated. With a complete key and a correct encoder this never
    /// happens (docs/proposals/check-cache-trust.md, D2800), so the
    /// differential tests check there are none. Not counted when the
    /// operation was cancelled meanwhile (the editor's next keystroke),
    /// which also ends the kernel's calls.
    pub refused: usize,
    /// Namespaces a plain `check` reported from their entries without
    /// loading them, because nothing it checked needed them (SW-1193).
    /// Not counted in `namespace_hits`.
    pub namespace_skipped: usize,
    /// Library files and namespaces loaded from a carried-over entry: one
    /// another build wrote from the same source with the same kernel side,
    /// or one this build wrote in a session that had carried something
    /// over (docs/proposals/check-cache-across-updates.md). Their terms
    /// were accepted by this kernel, but this build's elaborator has not
    /// confirmed they are what it would make. Also counted in `hits` and
    /// `namespace_hits`.
    pub carried: usize,
    pub namespace_carried: usize,
    /// Namespaces whose carried-over entry was found not to fit after its
    /// replay had begun (a late miss): they were elaborated in what that
    /// replay left, another build's state, so the session counts as having
    /// carried something over. Not counted in `namespace_carried`.
    pub namespace_carried_late: usize,
    /// Library files and namespaces whose entry's terms this kernel checked
    /// again instead of trusting them: carried over from a build with
    /// another kernel side (check-cache-across-updates.md §4.4, stage 2),
    /// or any entry with `check --recheck`. Also counted in `hits` and
    /// `namespace_hits`, and in `carried` and `namespace_carried` when
    /// carried over.
    pub rechecked: usize,
    pub namespace_rechecked: usize,
    /// Entries this kernel refused when it checked them again: what they
    /// added was undone and the unit elaborated. Expected after a kernel
    /// change that refuses a term it used to accept; for an entry this
    /// build wrote (`check --recheck`), it means the trusted replay would
    /// have admitted what this kernel refuses. Not counted in `refused`.
    pub refused_on_recheck: usize,
    /// Namespace entries whose interface digest, computed again with `check
    /// --recheck`, isn't the one they hold (docs/proposals/interface-digest-cache.md
    /// §2.4): never expected. Each is also an `E-CACHE-DIGEST` error.
    pub digest_mismatches: usize,
    /// Theorems loaded without their proofs, as stated theorems
    /// ([`Elaborator::set_load_without_proofs`]).
    pub stated: usize,
    /// Interface passes run ([`Elaborator::set_interface_pass`]), and of
    /// those, how many made an interface entry (the rest had an error, a
    /// goal, a dependency with an error, or couldn't be encoded).
    pub interface_passes: usize,
    pub interface_made: usize,
    /// Theorems whose proofs an interface pass left out.
    pub deferred: usize,
    /// Namespaces loaded from an interface entry, and the theorems they
    /// held whose proofs hadn't been checked. Not counted in
    /// `namespace_hits`.
    pub interface_hits: usize,
    pub unproved: usize,
    /// The core (`core_entry`, SW-4814): loaded from its entry (exact
    /// hits only), elaborated because none fitted, its entry written, and
    /// loaded from its entry through this kernel's checking calls (`check
    /// --recheck`; also counted in `core_hits`). Counted only in a session
    /// started with a core cache (the CLI's and the editor's).
    pub core_hits: usize,
    pub core_misses: usize,
    pub core_written: usize,
    pub core_rechecked: usize,
    /// Definitions whose deferred equations came from a file's equations
    /// entry (`equations_entry`, for `search` and `doc`), of those how many
    /// through this kernel's checking calls (`--recheck`), definitions whose
    /// equations were made fresh with the cache on, of those how many were
    /// encoded as segments to keep (none where the store doesn't keep
    /// equations entries, [`Store::keeps`]), and equations entries written.
    pub equation_hits: usize,
    pub equation_rechecked: usize,
    pub equation_misses: usize,
    pub equation_segments_encoded: usize,
    pub equation_entries_written: usize,
    /// Candidates whose folded type index came from a file's type index
    /// entry (`type_index_entry`, for `search`), those that were worked out
    /// and, of those, the entries written.
    pub type_index_hits: usize,
    pub type_index_misses: usize,
    pub type_index_entries_written: usize,
    /// Library files and namespaces held instead of elaborated, each time
    /// one was ([`Elaborator::set_replay_only`]). Not counted in `misses`
    /// or `namespace_misses`.
    pub held: usize,
    /// Proof records (`proof_record`): theorems whose proofs were replayed
    /// from one, theorems that may have one and were elaborated, records
    /// written, theorems that checked but whose record couldn't be written,
    /// and (`check --verify-cache`) records that differ from a fresh check.
    pub proof_hits: usize,
    pub proof_misses: usize,
    pub proof_written: usize,
    pub proof_uncacheable: usize,
    pub proof_stale: usize,
    /// Definition records (`def_record`, cache-end-state.md stage 5): the
    /// same five for every other component: replayed from one, elaborated
    /// where one may be kept, written, checked but not recordable, and
    /// (`check --verify-cache`) found to differ from a fresh check.
    pub def_hits: usize,
    pub def_misses: usize,
    pub def_written: usize,
    pub def_uncacheable: usize,
    pub def_stale: usize,
    /// `check --verify-cache`: definition records compared with a fresh
    /// check and found the same.
    pub def_verified: usize,
    /// Exact read lists, in shadow (`shadow`, cache-end-state.md stage 3):
    /// components with no list for their source; lists whose every answer
    /// held (would have hit) or didn't; would-hit components whose proof
    /// record was replayed anyway; would-hit components elaborated anyway
    /// whose result agreed with the list's, or differed (a recorder bug);
    /// lists not written because the net found a hole; lists written (new
    /// or changed: one the same as the list found isn't written again), and
    /// of those, how many hold the coarse question.
    pub shadow_no_list: usize,
    pub shadow_would_hit: usize,
    pub shadow_would_miss: usize,
    pub shadow_replayed: usize,
    pub shadow_agree: usize,
    pub shadow_differ: usize,
    pub shadow_holes: usize,
    pub shadow_written: usize,
    pub shadow_coarse: usize,
    /// `check --verify-cache`: entries and proof records found under their
    /// key that a plain check wouldn't have used (their files or
    /// dependencies changed), so weren't compared with the fresh result.
    pub verify_not_held: usize,
    /// Microseconds spent asking stored lists and making new ones (not the
    /// recorder's notes during elaboration).
    pub shadow_micros: u64,
}

impl Stats {
    /// The read recorder's shadow counts in one line, which scripts read
    /// (`check cache shadow: ` and `name=count` pairs): `would_hit` lists
    /// whose every answer held, of which `agree` and `differ` were
    /// elaborated anyway and compared (a `differ` is a recorder bug) and
    /// `replayed` came from their proof or definition record; `would_miss`,
    /// `no_list`; `written` lists, `coarse` of them holding the coarse
    /// question, and `holes` the net refused; `def_replayed`,
    /// `def_written`, `def_verified` and `def_stale`, definition records
    /// replayed, written, and found the same or stale by `--verify-cache`; `ms`, the time asking and making lists
    /// took. A `check --jobs` adds its workers' counts to the session's
    /// ([`Self::add_shadow`]) before printing it.
    pub fn shadow_line(&self) -> String {
        format!(
            "check cache shadow: would_hit={} agree={} differ={} replayed={} would_miss={} \
             no_list={} written={} coarse={} holes={} verify_not_held={} def_replayed={} \
             def_written={} def_verified={} def_stale={} ms={}",
            self.shadow_would_hit,
            self.shadow_agree,
            self.shadow_differ,
            self.shadow_replayed,
            self.shadow_would_miss,
            self.shadow_no_list,
            self.shadow_written,
            self.shadow_coarse,
            self.shadow_holes,
            self.verify_not_held,
            self.def_hits,
            self.def_written,
            self.def_verified,
            self.def_stale,
            self.shadow_micros / 1000,
        )
    }

    /// Adds `s`'s shadow counts to these.
    pub fn add_shadow(&mut self, s: &Stats) {
        self.shadow_no_list += s.shadow_no_list;
        self.shadow_would_hit += s.shadow_would_hit;
        self.shadow_would_miss += s.shadow_would_miss;
        self.shadow_replayed += s.shadow_replayed;
        self.shadow_agree += s.shadow_agree;
        self.shadow_differ += s.shadow_differ;
        self.shadow_holes += s.shadow_holes;
        self.verify_not_held += s.verify_not_held;
        self.shadow_written += s.shadow_written;
        self.shadow_coarse += s.shadow_coarse;
        self.def_hits += s.def_hits;
        self.def_misses += s.def_misses;
        self.def_written += s.def_written;
        self.def_uncacheable += s.def_uncacheable;
        self.def_stale += s.def_stale;
        self.def_verified += s.def_verified;
        self.shadow_micros += s.shadow_micros;
    }

    /// How many units, library files and namespaces, came from carried-over
    /// entries.
    pub fn carried_over(&self) -> usize {
        self.carried + self.namespace_carried + self.namespace_carried_late
    }

    /// What was carried over, for the label a host shows (`check
    /// --carry-over`'s last line, the editor's message), or `None` if
    /// nothing was: `2 namespaces and 40 standard library files`, with any
    /// namespaces elaborated over a carried entry that didn't fit.
    pub fn carried_over_units(&self) -> Option<String> {
        if self.carried_over() == 0 {
            return None;
        }
        let count =
            |n: usize, one: &str, many: &str| format!("{n} {}", if n == 1 { one } else { many });
        let mut parts = Vec::new();
        if self.namespace_carried > 0 {
            parts.push(count(self.namespace_carried, "namespace", "namespaces"));
        }
        if self.carried > 0 {
            parts.push(count(
                self.carried,
                "standard library file",
                "standard library files",
            ));
        }
        let mut units = parts.join(" and ");
        if self.namespace_carried_late > 0 {
            let late = count(self.namespace_carried_late, "namespace", "namespaces");
            let late = format!("{late} elaborated over a carried entry that didn't fit");
            units = if units.is_empty() {
                late
            } else {
                format!("{units}; {late}")
            };
        }
        Some(units)
    }

    /// What this kernel checked again, for the line a host shows beside
    /// [`Self::carried_over_units`]: `2 namespaces and 40 standard library
    /// files`, with how many it refused, or `None` if it checked none.
    pub fn rechecked_units(&self) -> Option<String> {
        if self.rechecked + self.namespace_rechecked + self.refused_on_recheck + self.core_rechecked
            == 0
        {
            return None;
        }
        let count =
            |n: usize, one: &str, many: &str| format!("{n} {}", if n == 1 { one } else { many });
        let mut parts = Vec::new();
        if self.core_rechecked > 0 {
            parts.push("the core".to_string());
        }
        if self.namespace_rechecked > 0 {
            parts.push(count(self.namespace_rechecked, "namespace", "namespaces"));
        }
        if self.rechecked > 0 {
            parts.push(count(
                self.rechecked,
                "standard library file",
                "standard library files",
            ));
        }
        let mut units = if parts.is_empty() {
            "nothing".to_string()
        } else {
            parts.join(" and ")
        };
        if self.refused_on_recheck > 0 {
            units = format!(
                "{units}; {} refused by it and elaborated",
                count(self.refused_on_recheck, "entry", "entries")
            );
        }
        if self.digest_mismatches > 0 {
            units = format!(
                "{units}; {} whose interface digest doesn't match",
                count(self.digest_mismatches, "entry", "entries")
            );
        }
        Some(units)
    }
}

/// What an entry says about the build that wrote it, beside its key (which
/// covers only what was read: the source).
struct Stamp {
    kernel: String,
    compiler: String,
    /// The library's index of names it was elaborated against
    /// ([`Elaborator::library_interface`]).
    interface: Key,
    /// Whether the build elaborated it without anything carried over in
    /// its session: only then can it be an exact hit.
    exact: bool,
    /// The unit's interface digest ([`Elaborator::interface_digest`]): what
    /// the keys of the namespaces that use it cover of it.
    digest: Key,
}

/// How an entry that opens can be used.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Hit {
    /// Written by this build from this source, against this library; or
    /// else carried over: from this source, but not elaborated by this
    /// build (or elaborated over carried units).
    exact: bool,
    /// Whether its terms go through the kernel's checks again
    /// ([`Elaborator::submit`]'s checking calls) rather than its trusted
    /// admission: always when a build with another kernel side wrote it
    /// (check-cache-across-updates.md §4.4, stage 2), and for every entry
    /// with `check --recheck`.
    recheck: bool,
    /// An interface entry ([`InterfaceEntry`]): its theorems without
    /// proofs are admitted as unproved, and it has no part B.
    interface: bool,
}

/// Why a namespace's entry wasn't used: found before anything changed, or
/// after the replay had begun.
enum Miss {
    Early(String),
    Late(String),
}

/// While a project namespace that may be cached is elaborated: what its
/// entry is worked out against (`elaborate_namespace_cached`).
pub(crate) struct Capture {
    /// Begun before anything, with the namespace's unit: its entry is the
    /// write-set of the unit's own segments since (§4.8.3), which leaves
    /// out the library files loaded inside it.
    transaction: Transaction,
    unit: UnitId,
    /// The names the namespace declared before its library files loaded
    /// (`collect`), and what it needs from the library.
    early: Option<Vec<String>>,
    needs: Option<Needs>,
    /// Once its library files have loaded: what it is compared against,
    /// how many library files had loaded, and how many segments the
    /// journal had.
    before: Option<Before>,
    library_loaded: usize,
    segments: usize,
}

/// A [`Capture`] once complete, or what a namespace's replay saw (for
/// `check --recheck` to compute its digest again).
struct CaptureView<'a> {
    transaction: &'a Transaction,
    unit: UnitId,
    early: &'a [String],
    needs: &'a Needs,
    before: &'a Before,
    library_loaded: usize,
    segments: usize,
}

/// While a library file that may be cached loads: its transaction, begun
/// before it, and what it is compared against. Its entry is the write-set
/// of the units begun since (`after`): the file's, and any nested in it.
pub(crate) struct LibraryCapture {
    transaction: Transaction,
    after: UnitId,
    before: Before,
}

/// What a unit's load is compared against, to see what it added: where the
/// tables that only grow were. (What it did to the logged tables is its
/// write-set, [`WriteSet`].)
pub(crate) struct Before {
    defs: usize,
    datas: usize,
    tables: state::TablesMark,
    /// How many locals, binders, outline items, parameters and named
    /// arguments navigation held.
    nav: Option<(usize, usize, usize, usize, usize)>,
    /// [`Elaborator::navigation_facts`].
    nav_facts: usize,
}

/// A unit's write-set (docs/proposals/elaborator-state.md §4.8.3): the keys
/// the journal's segments of the unit logged since its transaction began,
/// each with its row before, in the logged tables an entry holds rows of.
struct WriteSet<'a> {
    scope: crate::scope::Writes<'a>,
    tables: state::TablesWrites<'a>,
}

impl Elaborator {
    /// Keeps library files' results in `store` between runs, and loads them
    /// from it (see [`crate::cache`]).
    pub fn set_check_cache(&mut self, store: Rc<dyn Store>) {
        self.options.check_cache = Some(store);
    }

    /// The check cache in use, if any.
    pub fn check_cache(&self) -> Option<Rc<dyn Store>> {
        self.options.check_cache.clone()
    }

    /// Stops using a check cache: files are checked, not replayed, until
    /// [`Elaborator::set_check_cache`] is called again. (A rewind keeps the
    /// cache, which is not part of what it restores.)
    pub fn clear_check_cache(&mut self) {
        self.options.check_cache = None;
    }

    /// Whether the check cache may give carried-over hits (off by
    /// default): entries written by another build from the same source,
    /// whose kernel side is this build's
    /// (docs/proposals/check-cache-across-updates.md). Each is counted in
    /// [`Stats::carried_over`], which the host must report.
    pub fn set_carry_over(&mut self, on: bool) {
        self.options.carry_over = on;
    }

    /// Makes loading the library end, between files, once `flag` is set:
    /// for a host that is shutting down, so that it isn't kept waiting for
    /// a cold library. Unlike the budget's cancel flag, which an edit sets
    /// to restart a check, this one is only set for good.
    pub fn set_stop_flag(&mut self, flag: std::sync::Arc<std::sync::atomic::AtomicBool>) {
        self.options.stop = Some(flag);
    }

    /// Forgets the flag [`Elaborator::set_stop_flag`] set, for a flag that
    /// belongs to one request: a session kept for later ones mustn't stop
    /// their loads because of an earlier request's cancellation.
    pub fn clear_stop_flag(&mut self) {
        self.options.stop = None;
    }

    /// Whether every entry the check cache loads goes through the kernel's
    /// checks again instead of its trusted admission (`check --recheck`;
    /// off by default): Lean's `lake check`, for a cache. Plain `check`
    /// then leaves no namespace out (SW-1193), since each must be loaded to
    /// be checked. Each is counted in [`Stats::rechecked`]. Entries carried
    /// over from a build with another kernel side are checked again
    /// whatever this says.
    pub fn set_recheck(&mut self, on: bool) {
        self.options.recheck = on;
    }

    /// Whether entries are loaded without their proofs (off by default):
    /// the theorems whose proofs are in an entry's part B are admitted as
    /// stated theorems (docs/proposals/parallel-checking.md §10.4). Only
    /// for a session whose results don't depend on proofs: `check --jobs`'s
    /// workers. Entries this build didn't write exactly, and every entry
    /// with `check --recheck`, are still loaded whole: a stated theorem is
    /// made only from an entry whose proofs this build's kernel checked.
    pub fn set_load_without_proofs(&mut self, on: bool) {
        self.options.without_proofs = on;
    }

    /// With `on`, nothing is elaborated: a library file or project
    /// namespace that the check cache has no entry for (or none that fits)
    /// is held instead, counted in [`Stats::held`]. A library file held
    /// fails to load, with an internal error, and a namespace held reports
    /// one; what the check did is not a result, and the host rewinds it.
    ///
    /// For a session whose library arrives in parts (a
    /// `LibraryBundle` made from its index): until every entry is there, a
    /// miss may only mean that the file's entry hasn't arrived, and
    /// elaborating it, or a namespace against what is loaded so far, would
    /// check the library in the reader's tab
    /// (docs/reviews/SW-5693-std-cache-split-sizing.md §6, rule 2).
    pub fn set_replay_only(&mut self, on: bool) {
        self.options.replay_only = on;
    }

    /// Whether [`Elaborator::set_replay_only`] is on.
    pub fn replay_only(&self) -> bool {
        self.options.replay_only
    }

    /// Counts a library file or namespace held by
    /// [`Elaborator::set_replay_only`], and the error that stops the check
    /// that needed it.
    pub(crate) fn hold(&mut self, what: &str) -> Diagnostic {
        self.session.cache_stats.held += 1;
        debug(&format!("{what}: held, not elaborated (replay only)"));
        Diagnostic::error(
            "E-INTERNAL",
            format!("internal error: `{what}` has no entry, and this session only replays"),
        )
        .with_note("the host rewinds this check and runs it again once it may elaborate")
    }

    /// Whether the kernel holds a stated theorem: a session loaded without
    /// proofs may (C1 of docs/reviews/SW-4734-fable-review.md: one loaded
    /// for a command that reads proofs must not).
    pub fn holds_stated_theorems(&self) -> bool {
        self.kernel.env.defs().iter().any(|d| d.stated())
    }

    /// Whether an entry used as `hit` is loaded with its proofs.
    fn loads_proofs(&self, hit: Hit) -> bool {
        !hit.interface && !(self.options.without_proofs && hit.exact && !hit.recheck)
    }

    /// Makes the check of project namespace `ns` from now on an
    /// **interface pass** (docs/proposals/parallel-checking-stage-3.md §3,
    /// D3735), or with `None` stops: `ns` is elaborated, never read from
    /// the cache, with the proofs of the theorems that may be deferred left
    /// out ([`Elaborator::defers_proofs`]), each settled as a stated theorem
    /// whose proof hasn't been checked (`check::leave_stated`). If it has
    /// no error and no goal, and nothing it uses has an error, it makes an
    /// [`InterfaceEntry`] for the host to take
    /// ([`Self::take_interface_entry`]) and gives `ns` that entry's digest
    /// for the namespaces checked after it; it writes nothing to the store.
    /// Only for `check --jobs`'s workers, whose sessions load without
    /// proofs and report nothing: the session then holds unproved
    /// theorems ([`Self::holds_unproved_theorems`]).
    pub fn set_interface_pass(&mut self, ns: Option<&str>) {
        self.options.interface_pass = ns.map(str::to_string);
    }

    /// The interface entry the last interface pass made, taken.
    pub fn take_interface_entry(&mut self) -> Option<InterfaceEntry> {
        self.session.interface_entry.take()
    }

    /// Whether the kernel holds a theorem whose proof hasn't been checked:
    /// one an interface pass left stated, or one loaded from an interface
    /// entry (`Kernel::holds_unproved_theorems`). Such a session may report
    /// nothing, and write no entry to disk for a namespace that holds one
    /// of its own (docs/core.md "Stated theorems").
    pub fn holds_unproved_theorems(&self) -> bool {
        self.kernel.holds_unproved_theorems()
    }

    /// The interface digest this session has for project namespace `ns`:
    /// from the entry it wrote or loaded (whole or interface), or from its
    /// interface pass; `None` if it has none (not checked, or checked with
    /// an error or a goal). A fill compares an interface pass's with the
    /// proof job's, which must be equal (§5, "When the two digests differ").
    pub fn namespace_digest(&self, ns: &str) -> Option<Key> {
        self.session.namespace_keys.get(ns).and_then(|k| k.digest)
    }

    /// Whether `ns` is being checked as an interface pass.
    pub fn interface_pass_of(&self, ns: &str) -> bool {
        self.options.interface_pass.as_deref() == Some(ns)
    }

    /// An interface entry for `unit` and `key` from `store`, for a session
    /// that loads without proofs and doesn't check entries again, if it was
    /// written by this build in a session that carried nothing over.
    fn interface_read(&self, store: &dyn Store, unit: &str, key: &Key) -> Option<(Vec<u8>, Hit)> {
        if !self.options.without_proofs || self.options.recheck {
            return None;
        }
        let bytes = store.read_interface(unit, key)?;
        match open(&bytes, key, store.salt(unit)).and_then(|(stamp, ..)| self.usable(&stamp, store))
        {
            Ok(hit) if hit.exact && !hit.recheck => Some((
                bytes,
                Hit {
                    interface: true,
                    ..hit
                },
            )),
            Ok(_) => {
                debug(&format!("{unit}: an interface entry that isn't exact"));
                None
            }
            Err(Bad(why)) => {
                debug(&format!(
                    "{unit}: an interface entry that doesn't fit: {why}"
                ));
                None
            }
        }
    }

    /// Whether this session has loaded anything carried over: entries it
    /// writes are then carried-over ones too, never exact.
    fn carried_anything(&self) -> bool {
        self.session.cache_stats.carried_over() > 0
    }

    /// How an entry stamped `stamp` may be used in this session, or why it
    /// can't.
    fn usable(&self, stamp: &Stamp, store: &dyn Store) -> Read<Hit> {
        let recheck = self.options.recheck;
        if stamp.exact
            && stamp.compiler == store.compiler()
            && stamp.interface == self.library_interface()
        {
            return Ok(Hit {
                exact: true,
                recheck,
                interface: false,
            });
        }
        if !self.options.carry_over {
            return bad("written by another build, or against another library");
        }
        // Accepted by another kernel: this one checks it again (stage 2).
        Ok(Hit {
            exact: false,
            recheck: recheck || stamp.kernel != store.kernel(),
            interface: false,
        })
    }

    /// The entry to use for `unit` and `key`, and how: this build's own if
    /// it is usable, else the first one another build wrote that may be
    /// carried over, preferring one this kernel side accepted (which needs
    /// no re-check) to one another kernel side did.
    fn cache_read(&self, store: &dyn Store, unit: &str, key: &Key) -> Option<(Vec<u8>, Hit)> {
        self.cache_choose(store, unit, key, store.read(unit, key))
    }

    /// [`Self::cache_read`], where `own` is what `store` has under `key`.
    fn cache_choose(
        &self,
        store: &dyn Store,
        unit: &str,
        key: &Key,
        own: Option<Vec<u8>>,
    ) -> Option<(Vec<u8>, Hit)> {
        let salt = store.salt(unit);
        let mut why = None;
        if let Some(bytes) = own {
            match open(&bytes, key, salt).and_then(|(stamp, ..)| self.usable(&stamp, store)) {
                Ok(hit) => return Some((bytes, hit)),
                Err(Bad(w)) => why = Some(w),
            }
        }
        if self.options.carry_over {
            let mut to_recheck = None;
            for bytes in store.read_others(unit, key) {
                if let Ok((stamp, ..)) = open(&bytes, key, salt)
                    && let Ok(hit) = self.usable(&stamp, store)
                    && !hit.exact
                {
                    if !hit.recheck || self.options.recheck {
                        return Some((bytes, hit));
                    }
                    to_recheck.get_or_insert((bytes, hit));
                }
            }
            if to_recheck.is_some() {
                return to_recheck;
            }
        }
        if let Some(why) = why {
            debug(&format!("{unit}: a miss: {why}"));
        }
        None
    }

    /// What the cache has done so far.
    pub fn check_cache_stats(&self) -> Stats {
        let [hits, misses, written] = self.session.type_index_tally.get();
        Stats {
            type_index_hits: hits,
            type_index_misses: misses,
            type_index_entries_written: written,
            ..self.session.cache_stats
        }
    }

    /// Each project namespace's check cache key and digest as of now, by
    /// name, with its entry's unit (`ns.NAME`, plus the navigation tag): what
    /// Adds the read lists' shadow counts of other sessions (a
    /// `check --jobs` fill's workers) to this one's, for its summary line.
    pub fn add_shadow_counts(&mut self, workers: &Stats) {
        self.session.cache_stats.add_shadow(workers);
    }

    /// `stitchwort dev keys` prints. No digest means its entry wasn't
    /// written or replayed (the namespace has an error or an open goal).
    pub fn namespace_key_report(&self) -> std::collections::BTreeMap<String, NamespaceKeyReport> {
        let nav = self.nav_tag();
        (self.session.namespace_keys.iter())
            .map(|(ns, known)| {
                let report = NamespaceKeyReport {
                    unit: format!("ns.{ns}{nav}"),
                    key: known.key,
                    digest: known.digest,
                };
                (ns.clone(), report)
            })
            .collect()
    }

    /// For tests: every namespace replay from now on fails where a
    /// dependency that isn't what the entry was made with would make it
    /// fail (a late miss), so the namespace is elaborated after all.
    #[doc(hidden)]
    pub fn fail_namespace_replays_late(&mut self) {
        self.options.fail_replays_late = true;
    }

    /// For tests: from now on, the replay of an entry (a library file's or
    /// a namespace's) that declares `path` (a full path, `Std.Float.add`)
    /// is refused, as the kernel would refuse it, right after the group
    /// with that declaration is admitted and its built-ins bound. So the
    /// undo is reached with something to take back.
    #[doc(hidden)]
    pub fn refuse_replays_after(&mut self, path: &str) {
        self.options.refuse_replays_after = Some(path.to_string());
    }

    /// For tests: from now on, the cancellation flag is set (and watched)
    /// part way through encoding each entry, after its body and before its
    /// interface digest, and before a re-checked namespace's digest is
    /// computed again, as when another thread sets it at that moment
    /// (SW-4744, SW-4750). It is seen at once, as by a poll of the budget
    /// landing there: a short digest may otherwise take too few steps to
    /// poll at all.
    #[doc(hidden)]
    pub fn cancel_while_encoding_entries(&mut self) {
        self.options.cancel_while_encoding = true;
    }

    /// [`Self::cancel_while_encoding_entries`]'s cancellation, if set.
    fn cancel_while_encoding(&self) {
        if !self.options.cancel_while_encoding {
            return;
        }
        let budget = &self.kernel.machine.budget;
        if budget.cancel_flag().is_none() {
            budget.set_cancel_flag(Default::default());
        }
        budget.watch_cancel(true);
        budget
            .cancel_flag()
            .expect("a flag was installed")
            .store(true, std::sync::atomic::Ordering::Relaxed);
        // Starting an operation reads the flag.
        drop(budget.operation(self.options.limits));
    }

    /// Whether library files may be loaded from, and written to, the cache
    /// now. Not for the library test target, whose tests are part of the
    /// result. (A session whose core isn't the index's has its own
    /// [`Self::library_interface`], so it misses on other sessions'
    /// entries.) Nor while a library file loads that is kept out of the
    /// cache (`LibraryState::uncached`): what its declarations would keep
    /// (their proofs, their equations) is left alone too.
    fn cache_usable(&self) -> bool {
        self.options.check_cache.is_some()
            && !self.options.library_tests
            && !(self.scope.loading).is_some_and(|f| self.library_file_uncached(f))
    }

    /// The name of the unit an entry is for: the library file, and whether
    /// navigation is recorded (an entry made without it can't give it).
    fn cache_unit(&self, f: usize) -> String {
        self.cache_unit_tagged(f, self.nav_tag())
    }

    fn cache_unit_tagged(&self, f: usize, tag: &str) -> String {
        let index = self.library_index().expect("a library is installed");
        let path = index.files[f]
            .path
            .trim_end_matches(".sw")
            .replace('/', ".");
        format!("std.{path}{tag}")
    }

    /// The key of library file `f` (§4.2), and of the files it needs.
    pub(crate) fn library_key(&self, f: usize) -> Key {
        self.library_keys(&BTreeSet::from([f]))[&f]
    }

    /// The keys of the library files `roots` and every file they need: each
    /// covers the file's own text and the keys of the files it needs, so a
    /// change to a file's text changes the key of every file that reaches it.
    fn library_keys(&self, roots: &BTreeSet<usize>) -> HashMap<usize, Key> {
        self.library_keys_tagged(roots, self.nav_tag())
    }

    /// [`Self::library_keys`], of a session that records what `tag` says.
    fn library_keys_tagged(&self, roots: &BTreeSet<usize>, tag: &str) -> HashMap<usize, Key> {
        let index = self.library_index().expect("a library is installed");
        let modes = self.modes_tagged(tag);
        let memo = self
            .session
            .library
            .as_ref()
            .expect("a library is installed")
            .keys
            .clone();
        let mut memo = memo.lock().unwrap();
        let keys = memo.keys.entry(modes.clone()).or_default();
        // Dependencies first: the edges never form a cycle (the index is
        // checked), so a work list in post-order ends.
        let mut stack: Vec<(usize, bool)> = roots.iter().map(|&f| (f, false)).collect();
        while let Some((file, ready)) = stack.pop() {
            if keys.contains_key(&file) {
                continue;
            }
            if !ready {
                stack.push((file, true));
                stack.extend(index.files[file].edges.iter().map(|&e| (e, false)));
                continue;
            }
            let mut h = blake3::Hasher::new();
            let mut part = |bytes: &[u8]| {
                h.update(&(bytes.len() as u64).to_le_bytes());
                h.update(bytes);
            };
            part(b"stitchwort check cache");
            part(&FORMAT.to_le_bytes());
            part(modes.as_bytes());
            part(index.files[file].path.as_bytes());
            part(index.files[file].text.as_bytes());
            for e in &index.files[file].edges {
                part(&keys[e]);
            }
            keys.insert(file, *h.finalize().as_bytes());
        }
        roots.iter().map(|f| (*f, keys[f])).collect()
    }

    /// Everything else that changes what elaborating a library file gives.
    fn modes(&self) -> String {
        self.modes_tagged(self.nav_tag())
    }

    fn modes_tagged(&self, tag: &str) -> String {
        let g = &self.ev();
        let mut modes = format!(
            "natives {} compact {} {} nav {:?} lints {}",
            !g.env.builtins().disable_natives,
            g.env.builtins().compact_literals().is_some(),
            self.options.cache_key(),
            tag,
            crate::lint::lints_switch(),
        );
        // A program's abilities are in no library file.
        for (name, sorts_as) in &self.options.row_names {
            if name.starts_with("Std.") {
                modes.push_str(&format!(" {name} sorts as {sorts_as}"));
            }
        }
        modes
    }

    /// [`Self::modes`], and what else changes what checking a namespace of a
    /// project gives (`switches::KEYED`, `switches::IN_A_NAMESPACE_S_KEY`).
    fn namespace_modes(&self) -> String {
        let mut modes = self.modes() + switches::keyed();
        if self.options.no_equations {
            modes.push_str(" no equations");
        }
        for (name, sorts_as) in &self.options.row_names {
            modes.push_str(&format!(" {name} sorts as {sorts_as}"));
        }
        // The variable, or `--full-goals`.
        if stitchwort_core::pretty::full_terms() {
            modes.push_str(" full terms");
        }
        modes
    }

    /// What every entry's key holds of how this elaborator checks: for a
    /// host's own record of what a check read (`parallel::Inputs`).
    pub fn check_cache_modes(&self) -> String {
        self.namespace_modes()
    }

    /// What navigation records, as part of a cache key: entries made with
    /// less aren't used.
    fn nav_tag(&self) -> &'static str {
        match &self.present.nav {
            None => "",
            Some(nav) if nav.borrow().exprs => "+nav+ty",
            Some(_) => "+nav",
        }
    }

    /// The tags of the entries of the library that hold all that this
    /// session's do and more (the editor's, which record positions and types
    /// too), the fullest first: it reads them where there is none of its own,
    /// and leaves out what it doesn't record. A project's namespaces have
    /// digests that other keys hold, so they are read under their own tag
    /// only.
    fn fuller_nav_tags(&self) -> &'static [&'static str] {
        match self.nav_tag() {
            "" => &["+nav+ty", "+nav"],
            "+nav" => &["+nav+ty"],
            _ => &[],
        }
    }

    /// The entry of library file `f`, or with `prefix` one of the units
    /// beside it, that holds more than this session's own would
    /// ([`Self::fuller_nav_tags`]), with its unit and key. Exact hits only.
    fn fuller_library_entry(
        &self,
        store: &dyn Store,
        prefix: &str,
        f: usize,
    ) -> Option<(String, Key, Vec<u8>, Hit)> {
        self.fuller_nav_tags().iter().find_map(|tag| {
            let unit = format!("{prefix}{}", self.cache_unit_tagged(f, tag));
            let key = self.library_keys_tagged(&BTreeSet::from([f]), tag)[&f];
            let bytes = store.peek(&unit, &key)?;
            let (stamp, ..) = open(&bytes, &key, store.salt(&unit)).ok()?;
            let hit = self.exact_hit(&stamp, store).ok()?;
            Some((unit, key, bytes, hit))
        })
    }

    /// Before library file `f` loads: whether to try the cache, and if
    /// so, its unit and key.
    pub(crate) fn cache_lookup(&self, f: usize) -> Option<(String, Key)> {
        if !self.cache_usable() || self.library_file_uncached(f) {
            return None;
        }
        Some((self.cache_unit(f), self.library_key(f)))
    }

    /// The unit and key of each library file's entry, as this session would
    /// look it up with `stack` bytes of stack in its limits, for the tests'
    /// caches (`driver::fill_test_std_cache`). None without a check cache.
    #[doc(hidden)]
    pub fn library_entries_at_stack(&mut self, stack: usize) -> Vec<(String, Key)> {
        let own = std::mem::replace(&mut self.options.limits.stack, stack);
        let entries = (1..=self.library_file_count())
            .filter_map(|f| self.cache_lookup(f))
            .collect();
        self.options.limits.stack = own;
        entries
    }

    /// Whether the check cache has an entry for library file `f` as it is.
    pub(crate) fn library_file_kept(&self, f: usize) -> bool {
        let (Some((unit, key)), Some(store)) = (self.cache_lookup(f), &self.options.check_cache)
        else {
            return false;
        };
        (store.peek(&unit, &key)).is_some_and(|bytes| open(&bytes, &key, store.salt(&unit)).is_ok())
            || self.fuller_library_entry(&**store, "", f).is_some()
    }

    /// Loads library file `f` from the entry for `key`, if there is one and
    /// it fits; `false` if it has to be elaborated instead (and then
    /// nothing has changed).
    pub(crate) fn load_from_cache(&mut self, f: usize, unit: &str, key: &Key) -> bool {
        let store = self.options.check_cache.clone().expect("a cache is set");
        let elsewhere = !self.fuller_nav_tags().is_empty();
        let own = elsewhere.then(|| store.peek(unit, key)).flatten();
        if own.is_none()
            && let Some((unit, key, bytes, hit)) = self.fuller_library_entry(&*store, "", f)
        {
            match self.replay(&bytes, &key, store.salt(&unit), hit) {
                Ok(()) => {
                    self.session.cache_stats.hits += 1;
                    self.session.cache_stats.rechecked += usize::from(hit.recheck);
                    return true;
                }
                Err(Bad(why)) => debug(&format!("{unit}: a miss: {why}")),
            }
        }
        let own = own.or_else(|| store.read(unit, key));
        let Some((bytes, hit)) = self.cache_choose(&*store, unit, key, own) else {
            if !self.options.replay_only {
                self.session.cache_stats.misses += 1;
            }
            return false;
        };
        match self.replay(&bytes, key, store.salt(unit), hit) {
            Ok(()) => {
                self.session.cache_stats.hits += 1;
                if !hit.exact {
                    debug(&format!("std file {f}: carried over"));
                    self.session.cache_stats.carried += 1;
                }
                if hit.recheck {
                    self.session.cache_stats.rechecked += 1;
                    keep_rechecked(&*store, unit, key, &bytes, hit);
                }
                true
            }
            Err(Bad(why)) => {
                debug(&format!("std file {f}: a miss: {why}"));
                if !self.options.replay_only {
                    self.session.cache_stats.misses += 1;
                }
                false
            }
        }
    }

    /// Before library file `f` loads, to see what it added once it has:
    /// begins its transaction, and starts noting the names it declares.
    pub(crate) fn cache_before(&mut self) -> LibraryCapture {
        self.scope.log = Some(Vec::new());
        LibraryCapture {
            transaction: self.with_journal(|journal, logs| journal.begin(logs)),
            after: self.session.owners.last(),
            before: self.snapshot(),
        }
    }

    /// The write-set of the units `own` picks since `t` began.
    fn write_set(&self, t: &Transaction, own: impl Fn(UnitId) -> bool) -> WriteSet<'_> {
        let segments = self.session.journal.segments_since(t, own);
        WriteSet {
            scope: self.scope.writes(|pick| {
                (segments.iter())
                    .map(|(at, end)| (pick(at.scope()), end.map(|end| pick(end.scope()))))
                    .collect()
            }),
            tables: self.tables.writes(|pick| {
                (segments.iter())
                    .map(|(at, end)| (pick(at.tables()), end.map(|end| pick(end.tables()))))
                    .collect()
            }),
        }
    }

    /// Ends a unit's transaction: what it did stays.
    fn commit(&mut self, t: Transaction) {
        self.with_journal(|journal, logs| journal.commit(t, logs));
    }

    /// How many facts navigation keeps by position; 0 without it.
    fn navigation_facts(&self) -> usize {
        (self.present.nav.as_ref()).map_or(0, |nav| nav.borrow().facts_by_position())
    }

    /// What a unit's load is compared against.
    fn snapshot(&self) -> Before {
        Before {
            nav_facts: self.navigation_facts(),
            defs: self.kernel.env.def_count(),
            datas: self.kernel.env.data_count(),
            tables: self.tables.mark(self.ids()),
            nav: self.present.nav.as_ref().map(|nav| {
                let nav = nav.borrow();
                (
                    nav.locals.len(),
                    nav.binders.len(),
                    nav.outline.len(),
                    nav.params.len(),
                    nav.named.len(),
                )
            }),
        }
    }

    /// After library file `f` loaded: writes its entry, if it checked and
    /// can be cached.
    pub(crate) fn cache_after(
        &mut self,
        f: usize,
        capture: LibraryCapture,
        ok: bool,
        unit: &str,
        key: &Key,
    ) {
        let log = self.scope.log.take().unwrap_or_default();
        // A cancelled check isn't a result, even where it reported nothing.
        let store = self.options.check_cache.clone().expect("a cache is set");
        if ok && !self.kernel.machine.budget.cancelled() && switches::keeps_the_library() {
            let entry = self.encode_library_file(f, &capture, &log, key, store.salt(unit), true);
            match entry {
                // Seen while encoding (another thread set the flag):
                // whatever the encoder computed after it stopped.
                _ if self.kernel.machine.budget.cancelled() => {
                    debug(&format!("std file {f}: cancelled while encoding"));
                    store.abandon(unit, key);
                }
                Ok(entry) => {
                    store.write(unit, key, &entry);
                    self.session.cache_stats.written += 1;
                }
                Err(why) => {
                    debug(&format!("std file {f} can't be cached: {why}"));
                    self.session.cache_stats.uncacheable += 1;
                    store.abandon(unit, key);
                }
            }
        } else {
            store.abandon(unit, key);
        }
        self.commit(capture.transaction);
    }
}

// ---- Project namespaces (stage 2) ------------------------------------------

impl Elaborator {
    /// Says what each project namespace's sources are, for the keys of
    /// their entries: for each namespace, a hash the host makes of its
    /// name, its files' names and text, the project's namespaces and its
    /// configuration (§4.2 items 3 and 5). A namespace without one isn't
    /// cached.
    pub fn set_namespace_sources(&mut self, sources: HashMap<String, Key>) {
        self.session.namespace_sources = std::sync::Arc::new(sources);
    }

    /// For a plain `check` that may leave out namespaces nothing it checks
    /// needs (SW-1193): whether project namespace `ns`, with the namespaces
    /// `closure` before it, has an entry that its replay would accept as far
    /// as can be told without loading anything, and if so the warnings
    /// replaying it would report (doc links aside: they are never cached).
    /// Records `ns`'s key either way, for the namespaces after it. Runs the
    /// checks the replay runs before it changes anything: the entry's seal
    /// and key, its files and library files exist, and the files it
    /// included are as they were.
    pub fn plan_namespace(&mut self, ns: &str, closure: &[String]) -> Option<Vec<Diagnostic>> {
        let NamespaceCacheKey { unit, key, .. } =
            self.namespace_cache_key(Some(ns), Some(closure), true)?;
        self.session
            .namespace_keys
            .insert(ns.to_string(), NamespaceKey { key, digest: None });
        if self.options.fail_replays_late
            || stitchwort_core::registry::check_complete_core(&self.ev()).is_err()
        {
            return None;
        }
        let store = self.options.check_cache.clone()?;
        // Only an exact entry: a carried-over one is loaded, so that its
        // references are compared with the declarations now.
        // Nor with `--recheck`, which loads every entry to check it again.
        if self.options.recheck || self.options.verify_cache {
            return None;
        }
        let (bytes, Hit { exact: true, .. }) = self.cache_read(&*store, &unit, &key)? else {
            return None;
        };
        let why = match self.plan_entry(&bytes, &key, store.salt(&unit)) {
            Ok((warnings, digest)) => {
                // What it will hold, whether it is left out or replayed.
                let digest = Some(digest);
                (self.session.namespace_keys).insert(ns.to_string(), NamespaceKey { key, digest });
                crate::timings::cached_namespace(ns);
                return Some(warnings);
            }
            Err(Bad(why)) => why,
        };
        debug(&format!("{ns}: not skipped: {why}"));
        None
    }

    /// Whether a plain check would use the namespace entry `bytes`: every
    /// question, included file and library file it lists is as it was.
    /// `check --verify-cache` calls only such an entry stale.
    fn entry_holds(&self, bytes: &[u8], key: &Key, salt: [u8; 16]) -> bool {
        self.plan_entry(bytes, key, salt).is_ok()
    }

    /// The warnings and digest of a namespace's entry a plan may leave the
    /// namespace out with.
    fn plan_entry(&self, bytes: &[u8], key: &Key, salt: [u8; 16]) -> Read<(Vec<Diagnostic>, Key)> {
        let (stamp, _, body) = open(bytes, key, salt)?;
        let file_ids: HashMap<String, FileId> = self
            .namespace_file_names()
            .into_iter()
            .map(|(id, name)| (name, id))
            .collect();
        let head = self.read_head(body, &file_ids)?;
        self.questions_unchanged(&head.pre)?;
        self.includes_unchanged(&head.pre)?;
        self.library_unchanged(&head.pre)?;
        self.foreign_files_unchanged(&head)?;
        let mut warnings = head.pre.warnings;
        warnings.retain(|d| d.code != crate::doc_links::CODE);
        Ok((warnings, stamp.digest))
    }

    /// Forgets project namespace `ns`'s digest: it is being checked again,
    /// and has none until its entry is written or replayed.
    pub(crate) fn forget_namespace_digest(&mut self, ns: &str) {
        if let Some(&known) = self.session.namespace_keys.get(ns)
            && known.digest.is_some()
        {
            let known = NamespaceKey {
                digest: None,
                ..known
            };
            self.session.namespace_keys.insert(ns.to_string(), known);
        }
    }

    /// What an entry that holds a position in file `id`, which isn't one of
    /// its unit's own, records of it (rule 4 of
    /// docs/proposals/interface-digest-cache.md, §1.4): the hash of the
    /// file's text, so the entry misses when that file changes, which may
    /// move the position, and not when another does (SW-6310). `None` for a
    /// file an entry can't name.
    fn foreign_file_hash(&self, id: FileId) -> Option<Key> {
        if let Some(location) = self.session.include_locations.get(&id) {
            return Some(location.text);
        }
        let index = self.library_index()?;
        let file = index.files.iter().find(|f| f.id == id)?;
        Some(*blake3::hash(file.text.as_bytes()).as_bytes())
    }

    /// Whether the files an entry or record holds positions in are as they
    /// were (§1.4).
    fn foreign_hashes_unchanged(&self, foreign: &[(FileId, Key)]) -> Read<()> {
        for &(id, hash) in foreign {
            if self.foreign_file_hash(id) != Some(hash) {
                return bad("a file it holds a position in changed");
            }
        }
        Ok(())
    }

    /// Whether the files outside its unit's own that an entry holds
    /// positions in are as they were (§1.4).
    fn foreign_files_unchanged(&self, head: &Head) -> Read<()> {
        self.foreign_hashes_unchanged(&head.foreign)
    }

    /// Whether the library files a namespace's entry says it loaded have
    /// the keys they had: the text of each, and of every file it needs.
    fn library_unchanged(&self, pre: &Pre) -> Read<()> {
        let roots: BTreeSet<usize> = pre.library.iter().map(|&(f, _)| f).collect();
        let keys = self.library_keys(&roots);
        let index = self.library_index().expect("a library is installed");
        for &(f, key) in &pre.library {
            if keys[&f] != key {
                return bad(format!(
                    "the library file `{}` changed",
                    index.files[f].path
                ));
            }
        }
        Ok(())
    }

    /// Whether the files a namespace's entry says it included are as they
    /// were.
    fn includes_unchanged(&self, pre: &Pre) -> Read<()> {
        self.files_unchanged(&pre.includes)
    }

    /// Whether each included file, by path, has text with the hash kept
    /// with it.
    fn files_unchanged(&self, includes: &[(String, Key)]) -> Read<()> {
        for (path, hash) in includes {
            let same = self
                .session
                .include_files
                .as_ref()
                .and_then(|files| files.read(path).ok())
                .is_some_and(|text| blake3::hash(text.as_bytes()).as_bytes() == hash);
            if !same {
                return bad(format!("the included `{path}` changed"));
            }
        }
        Ok(())
    }

    /// Counts namespace `ns` as one a plain `check` reported from its entry
    /// without loading it ([`Self::plan_namespace`]).
    pub fn count_skipped_namespace(&mut self, ns: &str) {
        debug(&format!("{ns}: reported from its entry, not loaded"));
        self.session.cache_stats.namespace_skipped += 1;
    }

    /// Whether this elaborator keeps results in a check cache.
    pub fn uses_check_cache(&self) -> bool {
        self.cache_usable()
    }

    /// What every unit's elaboration reads of the library whether or not it
    /// loads any file: the core's text as this session elaborated it
    /// (always loaded; `Session::core_digest`) and the index of
    /// names (path, key, kind and flags of each), which resolution, imports,
    /// ambiguity and dot notation read. A new or removed name can make a
    /// short name ambiguous, or an unqualified one resolve elsewhere, in a
    /// unit that never mentions it; so it is part of every key. A change
    /// to a file's text that leaves its names alone is not: that reaches
    /// only the units that load the file (their keys cover the text of the
    /// files they need, [`Self::library_keys`]). Computed once.
    ///
    /// A name's `accessor` flag and `span` are left out: both are read only
    /// in building errors (`accessor` decides whether `E-UNKNOWN-NAME`
    /// suggests the name; a span labels an error such as an ambiguity), and
    /// a unit with an error is never written, so no entry depends on them
    /// (SW-4824).
    fn library_interface(&self) -> Key {
        *self.session.library_interface_digest.get_or_init(|| {
            library_interface_of(
                self.session.core_digest.as_ref(),
                self.library_index().as_deref(),
            )
        })
    }

    /// The library files that `needs` names, as the roots of the files a
    /// unit loads: every file it names, every target of each of its dot
    /// calls (whether or not the dot call's type will have loaded it), and
    /// the file of each definition whose equations it names. The core is
    /// part of every key already.
    fn needed_roots(&self, needs: &Needs) -> BTreeSet<usize> {
        let index = self.library_index().expect("a library is installed");
        let mut roots = needs.files.clone();
        for field in &needs.dots {
            roots.extend(index.dot_targets_of(field).iter().map(|t| t.file));
        }
        roots.extend(needs.equations.iter().filter_map(|k| index.owner(k)));
        roots.remove(&0);
        roots
    }

    /// The unit and key of project namespace `namespace`, about to be
    /// elaborated with the namespaces `closure` before it, if it may come
    /// from the cache: every namespace it depends on has a key. When
    /// `planning` (a plain `check` deciding what to leave out), every one
    /// must also have a digest.
    pub(crate) fn namespace_cache_key(
        &self,
        namespace: Option<&str>,
        closure: Option<&[String]>,
        planning: bool,
    ) -> Option<NamespaceCacheKey> {
        if !self.cache_usable() || self.unit.loading_prelude || !self.library_stack_is_empty() {
            return None;
        }
        let (Some(ns), Some(closure)) = (namespace, closure) else {
            return None;
        };
        // An entry says every theorem was checked.
        if self.options.skip_theorems.contains_key(ns) {
            return None;
        }
        let source = self.session.namespace_sources.get(ns)?;
        let debugging = cache_debug();
        let mut h = blake3::Hasher::new();
        let mut inputs = if debugging {
            vec![format!("source {}", hex(source))]
        } else {
            Vec::new()
        };
        let mut part = |bytes: &[u8]| {
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        };
        part(b"stitchwort check cache: namespace");
        part(&FORMAT.to_le_bytes());
        part(self.namespace_modes().as_bytes());
        part(ns.as_bytes());
        part(source);
        for dependency in closure {
            part(dependency.as_bytes());
            let known = self.session.namespace_keys.get(dependency)?;
            let digest = match known.digest {
                Some(digest) => {
                    part(b"digest");
                    part(&digest);
                    debugging.then(|| format!("digest {}", hex(&digest)))
                }
                // A plan only leaves out a namespace whose dependencies
                // will be as their entries say.
                None if planning => return None,
                None => {
                    part(b"text");
                    part(&known.key);
                    debugging.then(|| format!("text {}", hex(&known.key)))
                }
            };
            // What `import D (..)` brings, from a pre-pass over `D`'s
            // syntax: no entry holds it, so no digest covers it.
            let names = match self.session.project.names_of(dependency) {
                Some(names) => {
                    part(b"names");
                    part(&(names.len() as u64).to_le_bytes());
                    for name in names {
                        part(name.as_bytes());
                    }
                    debugging.then(|| format!("imported names {}", names.len()))
                }
                None => {
                    part(b"no names");
                    debugging.then(|| "no imported names".to_string())
                }
            };
            if let (Some(digest), Some(names)) = (digest, names) {
                inputs.push(format!("{dependency}: {digest}, {names}"));
            }
        }
        let nav = self.nav_tag();
        Some(NamespaceCacheKey {
            unit: format!("ns.{ns}{nav}"),
            key: *h.finalize().as_bytes(),
            inputs,
        })
    }

    /// Elaborates project namespace `ns`, or loads it from its entry for
    /// `key`, and writes the entry if it was elaborated without errors. Its
    /// diagnostics, and whether it came from the cache.
    pub(crate) fn elaborate_namespace_cached(
        &mut self,
        ns: &str,
        files: &[SourceUnit],
        closure: &[String],
        cache_key: &NamespaceCacheKey,
    ) -> (Vec<Diagnostic>, bool) {
        let NamespaceCacheKey { unit, key, inputs } = cache_key;
        if self.interface_pass_of(ns) {
            return (self.interface_pass(ns, files, closure, unit, key), false);
        }
        // No digest until its entry is replayed or written.
        let known = |digest| NamespaceKey { key: *key, digest };
        self.session
            .namespace_keys
            .insert(ns.to_string(), known(None));
        let store = self.options.check_cache.clone().expect("a cache is set");
        // Before the replay, so that if it fails part way, the namespace's
        // write-set holds what it did as well as what elaborating does.
        let transaction = self.with_journal(|journal, logs| journal.begin(logs));
        if let Some(warnings) =
            self.replay_namespace_if_held(ns, files, closure, cache_key, &*store, &transaction)
        {
            self.commit(transaction);
            return (warnings, true);
        }
        // Also when no entry has its key, which says nothing above: a key
        // seen for the first time (a dependency with an error has no digest,
        // so it is keyed by its source instead) is still a fresh check.
        if self.options.replay_only {
            let held = self.hold(ns);
            self.commit(transaction);
            return (vec![held], false);
        }
        debug(&format!("{ns}: elaborated"));
        for input in inputs {
            debug(&format!("  {input}"));
        }
        self.session.cache_stats.namespace_misses += 1;
        self.unit.include_trace.borrow_mut().clear();
        self.unit.namespace_capture = Some(Capture {
            transaction,
            unit: self.session.owners.current(),
            early: None,
            needs: None,
            before: None,
            library_loaded: 0,
            segments: 0,
        });
        let unfinished = self.tables.unfinished_count();
        self.session.project.start_recording();
        let diagnostics = self.elaborate_namespace_untimed(Some(ns), files, Some(closure));
        let diagnostics = self.finish_namespace_check(
            ns,
            files,
            closure,
            cache_key,
            &*store,
            unfinished,
            diagnostics,
        );
        (diagnostics, false)
    }

    /// Replays project namespace `ns` from its entry, if there is one that
    /// fits: its diagnostics. `None` if it is to be elaborated, whether
    /// because there is no entry or because the replay missed. Out of line
    /// from [`Self::elaborate_namespace_cached`], so that the frame the
    /// namespace's check runs on top of doesn't hold what a replay needs
    /// (SW-6781).
    #[inline(never)]
    fn replay_namespace_if_held(
        &mut self,
        ns: &str,
        files: &[SourceUnit],
        closure: &[String],
        cache_key: &NamespaceCacheKey,
        store: &dyn Store,
        transaction: &Transaction,
    ) -> Option<Vec<Diagnostic>> {
        let NamespaceCacheKey { unit, key, .. } = cache_key;
        let known = |digest| NamespaceKey { key: *key, digest };
        // A namespace with the probed position in it is checked, not
        // replayed: only checking notes the context.
        if !self.probes_one_of(files)
            && !self.options.verify_cache
            && stitchwort_core::registry::check_complete_core(&self.ev()).is_ok()
            && let Some((bytes, hit)) = (self.cache_read(store, unit, key))
                .or_else(|| self.interface_read(store, unit, key))
        {
            let replayed = self.replay_namespace(
                ns,
                files,
                closure,
                &bytes,
                key,
                store.salt(unit),
                hit,
                transaction,
            );
            match replayed {
                Ok((mut warnings, digest)) => {
                    // Only `E-CACHE-DIGEST` makes a replay report an error.
                    let mismatch = warnings.iter().any(|d| d.severity == Severity::Error);
                    if !mismatch {
                        (self.session.namespace_keys).insert(ns.to_string(), known(Some(digest)));
                    }
                    self.session.replayed_names.clear();
                    if hit.interface {
                        debug(&format!("{ns}: loaded from its interface entry"));
                        self.session.cache_stats.interface_hits += 1;
                    } else if hit.exact {
                        debug(&format!("{ns}: replayed from its entry"));
                        self.session.cache_stats.namespace_hits += 1;
                    } else {
                        debug(&format!("{ns}: carried over"));
                        self.session.cache_stats.namespace_hits += 1;
                        self.session.cache_stats.namespace_carried += 1;
                    }
                    if hit.recheck {
                        self.session.cache_stats.namespace_rechecked += 1;
                        if mismatch {
                            // Not kept as confirmed, and this build's own
                            // entry replaced by one that doesn't open, so
                            // the next check elaborates the namespace and
                            // writes it afresh. (An entry another build
                            // wrote stays in its own file, used only with
                            // `--carry-over`, which labels it.)
                            store.write(unit, key, &[]);
                        } else {
                            keep_rechecked(store, unit, key, &bytes, hit);
                        }
                    }
                    // Doc links aren't cached: they may point into other
                    // namespaces, which can change without this one's key
                    // changing (SW-1045). Entries written before that held
                    // them, so they are dropped here too.
                    warnings.retain(|d| d.code != crate::doc_links::CODE);
                    // A replay applies no imports, but a link means what
                    // the file's imports make it mean (two imports of a
                    // name make it ambiguous), as when the namespace is
                    // elaborated: so they are applied, for the links and,
                    // as after elaborating, until the namespace is left,
                    // whose hover texts write names as the file's imports
                    // allow (`record_symbol_texts`). Their errors were
                    // reported with the entry's.
                    self.add_file_imports(files, &vec![0; files.len()], false, &mut Vec::new());
                    self.add_file_imports(files, &vec![0; files.len()], true, &mut Vec::new());
                    warnings.extend(self.doc_link_warnings(files));
                    return Some(warnings);
                }
                Err(Miss::Early(why)) => debug(&format!("{ns}: a miss: {why}")),
                Err(Miss::Late(why)) => {
                    debug(&format!("{ns}: a miss after the replay began: {why}"));
                    self.session.cache_stats.late_misses += 1;
                    // What the replay left (names, library reach, the
                    // library files it loaded) is another build's: what is
                    // elaborated over it, and written, is not exact.
                    if !hit.exact {
                        self.session.cache_stats.namespace_carried_late += 1;
                    }
                    // Its files were walked already.
                    self.unit.skip_navigation_walk = true;
                }
            }
        }
        None
    }

    /// What follows the check of project namespace `ns` that wasn't
    /// replayed: its recording ended and its entry written, if it is one
    /// to keep. Its diagnostics, with `--verify-cache`'s added. Out of line
    /// for the reason [`Self::replay_namespace_if_held`] is (SW-6781).
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn finish_namespace_check(
        &mut self,
        ns: &str,
        files: &[SourceUnit],
        closure: &[String],
        cache_key: &NamespaceCacheKey,
        store: &dyn Store,
        unfinished: usize,
        mut diagnostics: Vec<Diagnostic>,
    ) -> Vec<Diagnostic> {
        let NamespaceCacheKey { unit, key, .. } = cache_key;
        let known = |digest| NamespaceKey { key: *key, digest };
        let questions = self.finish_recording();
        let capture = self
            .unit
            .namespace_capture
            .take()
            .expect("the namespace's capture is there until it ends");
        self.unit.skip_navigation_walk = false;
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            self.session.failed_namespaces.insert(ns.to_string(), ());
        }
        // A namespace with open goals is unfinished, like one with errors:
        // checked again each time, so its goals are always fresh. So is one
        // with a declaration that uses an unfinished one (which reports
        // nothing), even with no goal of its own.
        let ok = !diagnostics
            .iter()
            .any(|d| matches!(d.severity, Severity::Error | Severity::Goal))
            && self.tables.unfinished_count() == unfinished
            && !self.kernel.machine.budget.cancelled();
        let broken_dependency = self.broken_dependency(closure);
        // `check --verify-cache`: whether the fresh check made an entry to
        // compare with the one kept. One kept where checking makes none (it
        // fails now, or can't be encoded) is stale too.
        let mut compared = false;
        if ok && let Some(dependency) = broken_dependency {
            debug(&format!(
                "{ns} can't be cached: it uses {dependency}, which has an error"
            ));
            self.session.cache_stats.namespace_waiting_on_error += 1;
        } else if ok {
            let cached: Vec<Diagnostic> = (diagnostics.iter())
                .filter(|d| d.code != crate::doc_links::CODE)
                .cloned()
                .collect();
            match self.encode_namespace(
                ns,
                files,
                &capture,
                &questions,
                &cached,
                key,
                store.salt(unit),
            ) {
                // As for a library file (`cache_after`).
                _ if self.kernel.machine.budget.cancelled() => {
                    debug(&format!("{ns}: cancelled while encoding"));
                }
                Ok((entry, digest, shape)) => {
                    debug(&format!(
                        "{ns}: written, digest {}, {shape}, {}",
                        hex(&digest),
                        questions_shape(&questions)
                    ));
                    (self.session.namespace_keys).insert(ns.to_string(), known(Some(digest)));
                    compared = true;
                    if !self.options.verify_cache {
                        store.write(unit, key, &entry);
                        self.session.cache_stats.namespace_written += 1;
                    } else if (store.read(unit, key)).is_some_and(|kept| {
                        let holds = self.entry_holds(&kept, key, store.salt(unit));
                        self.session.cache_stats.verify_not_held += usize::from(!holds);
                        kept != entry && holds
                    }) {
                        // `check --verify-cache`: the entry a plain check
                        // would have replayed isn't what checking gives.
                        diagnostics.push(Diagnostic::error(
                            "E-CACHE-STALE",
                            format!("the check cache's entry for `{ns}` isn't what checking it gives"),
                        ).with_note(format!(
                            "the entry (unit `{unit}`) would have been used in its place; \
                             `check --no-cache` is the full check"
                        )));
                    }
                }
                Err(why) => {
                    debug(&format!("{ns} can't be cached: {why}"));
                    self.session.cache_stats.namespace_uncacheable += 1;
                }
            }
        }
        if self.options.verify_cache
            && !compared
            && !self.kernel.machine.budget.cancelled()
            && (store.read(unit, key)).is_some_and(|kept| {
                let holds = self.entry_holds(&kept, key, store.salt(unit));
                self.session.cache_stats.verify_not_held += usize::from(!holds);
                holds
            })
        {
            diagnostics.push(
                Diagnostic::error(
                    "E-CACHE-STALE",
                    format!(
                        "the check cache has an entry for `{ns}`, but checking it gives none"
                    ),
                )
                .with_note(format!(
                    "the entry (unit `{unit}`) would have been used in its place, though \
                     checking it now fails or can't be recorded; `check --no-cache` is the full check"
                )),
            );
        }
        self.commit(capture.transaction);
        diagnostics
    }

    /// What the module just checked, which uses the namespaces `closure`,
    /// uses that has an error: a namespace, or a library file. It is checked
    /// all the same, but its entry would be keyed to the broken source:
    /// storing it would delete the healthy entry, which is the one the fixed
    /// source finds again. And one that uses a broken library file would be
    /// taken for checked, with the file's errors told to nobody.
    fn broken_dependency(&self, closure: &[String]) -> Option<String> {
        let failed = &self.session.failed_namespaces;
        (closure.iter())
            .find(|dependency| failed.contains_key(dependency.as_str()))
            .cloned()
            .or_else(|| {
                let reach = self.unit.module.library_reach.as_ref()?;
                let path = self.broken_library_file(reach.iter().copied())?;
                Some(format!("std/{path}"))
            })
    }

    /// Checks project namespace `ns` as an interface pass
    /// ([`Self::set_interface_pass`]): its diagnostics. Its interface entry,
    /// if it makes one, is the host's to take.
    fn interface_pass(
        &mut self,
        ns: &str,
        files: &[SourceUnit],
        closure: &[String],
        unit: &str,
        key: &Key,
    ) -> Vec<Diagnostic> {
        let known = |digest| NamespaceKey { key: *key, digest };
        self.session
            .namespace_keys
            .insert(ns.to_string(), known(None));
        self.session.interface_entry = None;
        self.session.cache_stats.interface_passes += 1;
        let store = self.options.check_cache.clone().expect("a cache is set");
        let transaction = self.with_journal(|journal, logs| journal.begin(logs));
        debug(&format!("{ns}: an interface pass"));
        self.unit.include_trace.borrow_mut().clear();
        self.unit.namespace_capture = Some(Capture {
            transaction,
            unit: self.session.owners.current(),
            early: None,
            needs: None,
            before: None,
            library_loaded: 0,
            segments: 0,
        });
        let unfinished = self.tables.unfinished_count();
        self.session.project.start_recording();
        let diagnostics = self.elaborate_namespace_untimed(Some(ns), files, Some(closure));
        let questions = self.finish_recording();
        let capture = self
            .unit
            .namespace_capture
            .take()
            .expect("the namespace's capture is there until it ends");
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            self.session.failed_namespaces.insert(ns.to_string(), ());
        }
        // As for the full check (`elaborate_namespace_cached`): nothing
        // unfinished, and nothing it uses failed.
        let ok = !diagnostics
            .iter()
            .any(|d| matches!(d.severity, Severity::Error | Severity::Goal))
            && self.tables.unfinished_count() == unfinished
            && !self.kernel.machine.budget.cancelled();
        if ok && self.broken_dependency(closure).is_none() {
            // Its own warnings aren't kept: workers report nothing.
            match self.encode_namespace(ns, files, &capture, &questions, &[], key, store.salt(unit))
            {
                _ if self.kernel.machine.budget.cancelled() => {
                    debug(&format!("{ns}: cancelled while encoding its interface"));
                }
                Ok((bytes, digest, shape)) => {
                    let g = &self.ev();
                    let own = capture.before.as_ref().map_or(0, |b| b.defs);
                    let deferred = (g.env.defs()[own..].iter())
                        .filter(|d| d.unproved())
                        .count();
                    debug(&format!(
                        "{ns}: interface entry made, digest {}, {deferred} proofs left out, {shape}",
                        hex(&digest)
                    ));
                    (self.session.namespace_keys).insert(ns.to_string(), known(Some(digest)));
                    self.session.cache_stats.interface_made += 1;
                    self.session.interface_entry = Some(InterfaceEntry {
                        unit: unit.to_string(),
                        key: *key,
                        digest,
                        bytes,
                        deferred,
                    });
                }
                Err(why) => debug(&format!("{ns}: no interface entry: {why}")),
            }
        }
        self.commit(capture.transaction);
        diagnostics
    }

    /// While a namespace that may be cached is elaborated: the names it has
    /// collected, before its library files load, and what it needs.
    pub(crate) fn capture_before_needs(&mut self, needs: &Needs) {
        if self.unit.loading_prelude {
            return;
        }
        let Some(c) = &self.unit.namespace_capture else {
            return;
        };
        if c.early.is_some() {
            return;
        }
        // The names new in its write-set so far.
        let early: Vec<String> = (self.write_set(&c.transaction, |u| u == c.unit))
            .scope
            .entries
            .into_iter()
            .filter(|(k, old)| old.is_none() && self.scope.has(k))
            .map(|(k, _)| k.clone())
            .collect();
        let c = self.unit.namespace_capture.as_mut().expect("checked above");
        c.early = Some(early);
        c.needs = Some(needs.clone());
    }

    /// Then, once its library files have loaded: what its entry is worked
    /// out against.
    pub(crate) fn capture_after_needs(&mut self) {
        if self.unit.loading_prelude
            || self
                .unit
                .namespace_capture
                .as_ref()
                .is_none_or(|c| c.before.is_some())
        {
            return;
        }
        let before = self.snapshot();
        let loaded = self.loaded_library_files().len();
        let segments = self.session.journal.segments();
        let c = self.unit.namespace_capture.as_mut().expect("checked above");
        c.before = Some(before);
        c.library_loaded = loaded;
        c.segments = segments;
    }

    /// The names entries give the files a namespace's entry may refer to:
    /// the library's and the project's.
    fn namespace_file_names(&self) -> HashMap<FileId, String> {
        let mut names = self.std_file_names();
        for (id, location) in self.session.include_locations.iter() {
            names.insert(*id, project_file_name(&location.path));
        }
        names
    }

    /// The entry for the namespace just elaborated without errors from
    /// `files`, or why it can't be cached (see [`Self::encode`]).
    #[allow(clippy::too_many_arguments)]
    fn encode_namespace(
        &self,
        ns: &str,
        files: &[SourceUnit],
        capture: &Capture,
        questions: &[(Question, Key)],
        warnings: &[Diagnostic],
        key: &Key,
        salt: [u8; 16],
    ) -> Result<(Vec<u8>, Key, DigestShape), String> {
        let (Some(before), Some(early), Some(needs)) =
            (&capture.before, &capture.early, &capture.needs)
        else {
            return Err("checking stopped early".to_string());
        };
        let view = CaptureView {
            transaction: &capture.transaction,
            unit: capture.unit,
            early,
            needs,
            before,
            library_loaded: capture.library_loaded,
            segments: capture.segments,
        };
        self.namespace_parts(ns, files, &view, |unit, before, writes, names, pre| {
            let pre = PreOut {
                questions: questions.to_vec(),
                ..pre.clone()
            };
            self.encode(unit, before, writes, names, &pre, warnings, key, salt)
        })
    }

    /// Stops recording the questions asked of the project's namespace list
    /// (`state::project_names`): those the namespace just elaborated asked,
    /// with their answers. Writing the entry asks nothing more: which
    /// extensions in scope are its own is kept with each one
    /// (`own_extensions`), not asked of the list, since asking it of every
    /// extension the session held made the questions depend on what else
    /// was loaded (SW-6359).
    fn finish_recording(&self) -> Vec<(Question, Key)> {
        self.session.project.take_recording().unwrap_or_default()
    }

    /// Whether the questions an entry asked of the project's namespace list
    /// have the answers they had when it was written. The first that
    /// doesn't is the miss's reason.
    fn questions_unchanged(&self, pre: &Pre) -> Read<()> {
        self.answers_unchanged(&pre.questions)
    }

    /// Whether each question has the answer kept with it; the first that
    /// doesn't is the miss's reason.
    fn answers_unchanged(&self, questions: &[(Question, Key)]) -> Read<()> {
        for (question, answer) in questions {
            if self.session.project.answer(question) != *answer {
                return bad(format!("another answer to: {question}"));
            }
        }
        Ok(())
    }

    /// What a namespace's entry is written from, once it has been
    /// elaborated or replayed as `capture` saw, handed to `then`.
    fn namespace_parts<R>(
        &self,
        ns: &str,
        files: &[SourceUnit],
        capture: &CaptureView<'_>,
        then: impl FnOnce(&UnitOut, &Before, &WriteSet<'_>, &NamesOut, &PreOut) -> Result<R, String>,
    ) -> Result<R, String> {
        let (before, early, needs) = (capture.before, capture.early, capture.needs);
        if self.loaded_library_files().len() != capture.library_loaded {
            return Err("a library file loaded part way through".to_string());
        }
        // Nor anything else nested (equations made on demand), but for time
        // functions made apart, which the entry leaves out: its declarations
        // would be the entry's, and its names not.
        let owners = &self.session.owners;
        if (self.session.journal.segments_from(capture.segments))
            .any(|(u, _)| u != capture.unit && !owners.is_apart(u))
        {
            return Err("a nested unit ran part way through".to_string());
        }
        let writes = self.write_set(capture.transaction, |u| u == capture.unit);
        // The names: each new one is added after those of its short name
        // that were added before it (the followers' order).
        let early_keys: HashSet<&str> = early.iter().map(String::as_str).collect();
        let mut changed = Vec::new();
        let mut late = Vec::new();
        for &(k, old) in &writes.scope.entries {
            if early_keys.contains(k.as_str()) {
                continue;
            }
            match (old, self.scope.stored(k)) {
                (None, Some(_)) => late.push(k.clone()),
                // Declared and withdrawn.
                (None, None) => {}
                (Some(old), Some(now)) if now == old => {}
                (Some(_), Some(_)) => changed.push(k.clone()),
                (Some(_), None) => return Err(format!("`{k}` was removed")),
            }
        }
        changed.sort();
        // A follower is ranked among the unit's own new names of its short
        // name, not among all of them: the others are whatever the session
        // happened to load before (another namespace's constructor of the
        // same name), and the entry must not depend on that (SW-4731).
        let own: HashSet<String> = (early.iter().chain(&late)).cloned().collect();
        let order = |k: &String| {
            let rank = self.scope.followers_before(k).map_or(0, |before| {
                before.iter().filter(|b| own.contains(*b)).count()
            });
            (rank, k.clone())
        };
        let with_follower = |keys: Vec<String>| -> Vec<(String, bool)> {
            keys.into_iter()
                .map(|k| {
                    let follower = self.scope.follower_position(&k).is_some();
                    (k, follower)
                })
                .collect()
        };
        let mut early = early.to_vec();
        early.sort_by_key(order);
        late.sort_by_key(order);
        // The members it marked: not those of the library files loaded
        // inside it, which are theirs.
        let mut members: Vec<String> = (writes.scope.members.iter())
            .filter(|(k, old)| old.is_none() && self.scope.is_member(k))
            .map(|(k, _)| (*k).clone())
            .collect();
        members.sort();
        let names = NamesOut {
            changed,
            early: with_follower(early),
            late: with_follower(late),
            members,
        };
        let index = self.library_index().expect("a library is installed");
        let pre = PreOut {
            needs_files: needs
                .files
                .iter()
                .map(|&f| index.files[f].path.clone())
                .collect(),
            dots: needs.dots.iter().cloned().collect(),
            equations: needs.equations.iter().cloned().collect(),
            library: {
                // And the files of the namespaces it depends on: `auto`'s
                // candidates come from the module's reach, theirs included
                // (their entries' keys don't change when such a file does).
                let mut roots = self.needed_roots(needs);
                if let Some(reach) = self.session.library_reach.get(ns) {
                    roots.extend(reach.iter().copied().filter(|&f| f != 0));
                }
                let keys = self.library_keys(&roots);
                roots
                    .iter()
                    .map(|&f| (index.files[f].path.clone(), keys[&f]))
                    .collect()
            },
            // Sorted, each once: a replayed proof's includes are added
            // in its record's order, not when they were read
            // (`proof_record`), and the entry mustn't depend on which.
            includes: (self.unit.include_trace.borrow().iter().cloned())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            // Set by `encode_namespace`: the digest leaves them out.
            questions: Vec::new(),
        };
        let unit = UnitOut {
            file_names: self.namespace_file_names(),
            own_files: files.iter().filter_map(|f| f.file).collect(),
            library: false,
            interface: self.interface_pass_of(ns),
            core: false,
            apart: self.made_apart(before.defs),
            times: self.times_asked(0),
            digest: true,
            record: None,
        };
        if unit.own_files.len() != files.len() {
            return Err("a file without an id".to_string());
        }
        then(&unit, before, &writes, &names, &pre)
    }

    /// Loads project namespace `ns`, whose files are `files`, from its
    /// entry: its warnings. Replay does what elaborating it does, in the
    /// same order: the syntax is walked for navigation, the names are
    /// declared, the library files it needs load, then its declarations go
    /// to the kernel and its tables are filled in. A problem found before
    /// that begins is an early miss, after which nothing has changed; one
    /// found after it a late one.
    #[allow(clippy::too_many_arguments)]
    fn replay_namespace(
        &mut self,
        ns: &str,
        files: &[SourceUnit],
        closure: &[String],
        bytes: &[u8],
        key: &Key,
        salt: [u8; 16],
        hit: Hit,
        transaction: &Transaction,
    ) -> Result<(Vec<Diagnostic>, Key), Miss> {
        let early = |Bad(why)| Miss::Early(why);
        let late = |Bad(why)| Miss::Late(why);
        let (stamp, deps, body) = open(bytes, key, salt).map_err(early)?;
        let file_ids: HashMap<String, FileId> = self
            .namespace_file_names()
            .into_iter()
            .map(|(id, name)| (name, id))
            .collect();
        let mut head = self.read_head(body, &file_ids).map_err(early)?;
        self.questions_unchanged(&head.pre).map_err(early)?;
        self.includes_unchanged(&head.pre).map_err(early)?;
        self.foreign_files_unchanged(&head).map_err(early)?;
        // A carried-over entry relies on the content hashes of what it
        // refers to alone (`decode`): a library commit that adds lemmas
        // elsewhere in a file it loads changes none of them (§4.2).
        if hit.exact {
            self.library_unchanged(&head.pre).map_err(early)?;
        }

        // From here on, as `elaborate_namespace_untimed` does.
        self.unit.namespace_root = format!("{ns}.");
        self.unit.module_path = "".into();
        self.unit.module = crate::module::ModuleState {
            files: files
                .iter()
                .map(|f| crate::module::FileInfo {
                    id: f.file,
                    name: f.name.to_string(),
                    unparsed_imports: f.module.failed_imports.clone(),
                })
                .collect(),
            namespace: Some(ns.to_string()),
            closure: Some(closure.to_vec()),
            first_def: self.kernel.env.def_count(),
            first_test: self.tables.tests.len(),
            ..crate::module::ModuleState::default()
        };
        self.scope.clear_imports();
        // The references are the entry's.
        let modules: Vec<_> = files.iter().map(|f| f.module).collect();
        self.walk_for_navigation(&modules, false);
        let mut pre = std::mem::take(&mut head.pre);
        // For the namespaces that depend on it.
        self.set_library_reach(&pre.needs);
        for (k, span, follower) in &pre.early {
            self.scope.insert(k, Global::Failed, *span, *follower);
        }
        // If replay fails from here on, elaborating the namespace declares
        // these again where they are (`taken`).
        self.session.replayed_names = pre.early.iter().map(|(k, _, _)| k.clone()).collect();
        if !pre.needs.files.is_empty()
            || !pre.needs.dots.is_empty()
            || !pre.needs.equations.is_empty()
        {
            self.load_reach(&pre.needs).map_err(|ds| {
                Miss::Late(format!(
                    "its library files don't load: {}",
                    ds.first().map_or("", |d| d.message.as_str())
                ))
            })?;
        }
        if self.options.fail_replays_late {
            return Err(Miss::Late("a test made it fail".to_string()));
        }
        self.make_time_dependencies(&deps);
        // What `--recheck` computes the digest again against, as
        // `capture_after_needs` notes it when elaborating.
        let before = hit.recheck.then(|| {
            let loaded = self.loaded_library_files().len();
            (self.snapshot(), loaded, self.session.journal.segments())
        });
        let d = (self.decode(&deps, head, &pre.early, self.loads_proofs(hit))).map_err(late)?;
        let mut warnings = std::mem::take(&mut pre.warnings);
        let base_defs = self.kernel.env.def_count();
        self.admit_replayed(&d.defs, &d.datas, &d.bound, &d.rest.tables, false, hit)
            .map_err(late)?;
        self.replay_tables(d.rest, &pre.early);
        self.tables
            .namespace_defs
            .insert(ns.to_string(), base_defs..self.kernel.env.def_count());
        if let Some((before, library_loaded, segments)) = before {
            let early: Vec<String> = pre.early.iter().map(|(k, _, _)| k.clone()).collect();
            let view = CaptureView {
                transaction,
                unit: self.session.owners.current(),
                early: &early,
                needs: &pre.needs,
                before: &before,
                library_loaded,
                segments,
            };
            let again =
                self.namespace_parts(ns, files, &view, |unit, before, writes, names, pre| {
                    self.cancel_while_encoding();
                    self.interface_digest(unit, before, writes, names, pre)
                        .map(|(digest, _)| digest)
                });
            // Stopped part way, the digest isn't one: neither a mismatch,
            // which would blank this build's entry (SW-4750), nor a match,
            // which would keep the entry as checked by this kernel.
            if self.kernel.machine.budget.cancelled() {
                return Err(Miss::Late(
                    "cancelled while its digest was computed again".into(),
                ));
            }
            if again.as_ref().ok() != Some(&stamp.digest) {
                // Its terms passed the kernel, but the namespaces after it
                // were keyed to a digest that doesn't describe it: a digest
                // that misses something, so never expected. Not undone (its
                // tables are replayed): an error, so the check fails.
                let why = again.err().unwrap_or_else(|| "another digest".to_string());
                debug(&format!("{ns}: the digest doesn't match the entry: {why}"));
                self.session.cache_stats.digest_mismatches += 1;
                self.session.failed_namespaces.insert(ns.to_string(), ());
                warnings.push(Diagnostic::error(
                    "E-CACHE-DIGEST",
                    format!(
                        "`{ns}`'s check-cache entry holds something other than its interface \
                         digest says, so the namespaces that use it may have been loaded from \
                         entries they don't fit; check again with `--no-cache`, and report this"
                    ),
                ));
                return Ok((warnings, stamp.digest));
            }
        }
        Ok((warnings, stamp.digest))
    }
}

// ---- Writing --------------------------------------------------------------

/// Which definitions are a unit's own: those made since `base`, but for the
/// ones `apart` from it (`state::owners`: time functions of what was there
/// before a library file, sorted), which its entry refers to as to any other
/// unit's.
#[derive(Clone, Default)]
struct OwnDefs {
    base: usize,
    apart: Rc<[DefId]>,
}

impl OwnDefs {
    /// All of them from `base` on.
    fn since(base: usize) -> OwnDefs {
        OwnDefs {
            base,
            apart: Rc::default(),
        }
    }

    fn holds(&self, id: DefId) -> bool {
        id.0 >= self.base && self.apart.binary_search(&id).is_err()
    }

    /// Them, in the order they were made.
    fn ids(&self, g: &Ev) -> impl Iterator<Item = DefId> + Clone + use<> {
        let own = self.clone();
        (self.base..g.env.def_count())
            .map(DefId)
            .filter(move |&id| own.holds(id))
    }

    /// How many of them were made before `id`: an own one's place in the
    /// entry.
    fn before(&self, id: DefId) -> usize {
        id.0 - self.base - self.apart.partition_point(|&a| a < id)
    }
}

/// How an entry refers to declarations and files while it is written.
struct Out<'g> {
    g: &'g Ev<'g>,
    own: OwnDefs,
    base_datas: usize,
    /// Declarations outside the entry, by their place in `deps`.
    ext_defs: HashMap<DefId, usize>,
    ext_datas: HashMap<DataId, usize>,
    /// What the entry depends on: kind (0 a definition, 1 a data type),
    /// full path, and content hash.
    deps: Vec<Dep>,
    /// How many final definitions and data types have each path: only a
    /// path that names one declaration can be a reference.
    paths: std::cell::Ref<'g, crate::state::paths::DeclPaths>,
    /// The files a span may be in, by id, with their names in an entry
    /// (`file_names`); the ones used so far, in the entry's file table.
    names: HashMap<FileId, String>,
    files: Vec<String>,
    file_ids: HashMap<FileId, usize>,
    /// Why this can't be cached, once something can't be written.
    problem: Option<String>,
    /// Writing the interface digest's stream, which leaves out positions.
    digest: bool,
    /// Bytes written for source positions so far (for the debug line's
    /// split of an entry, [`Sizes`]).
    span_bytes: usize,
    /// In digest mode: how own declarations are named, and the recording
    /// or the plan of stage C (docs/proposals/interface-digest-cache.md
    /// C.1, C.2).
    stage: Option<Stage>,
    /// For a proof or definition record (`proof_record`, `def_record`):
    /// the component's file and the extent of its text. A position inside
    /// it is written from its start, so the record holds wherever the
    /// component moves to.
    origin: Option<(FileId, u32, u32)>,
    /// Whether a position in another file may be written as a reference to
    /// it: for a definition record, whose entry keeps the hash of every
    /// file it holds a position in (`foreign`), and a proof record, which
    /// keeps the same table, so a change to one is a miss.
    foreign_spans: bool,
    /// For a proof record: its tables were marked after its statements
    /// (`proof_record_start`), so a row its proofs write for a statement
    /// (a `@[reading]` theorem's, filed once proved) is below the mark's
    /// cut. The record can't hold it and is refused, the proofs checked
    /// again next time. A unit's entry is marked before any declaration of
    /// its own, so it never has such a row.
    marked_after_statements: bool,
}

/// How [`Out::span`] and [`Out::span_after`] write a position: from the
/// record's origin, or as a reference to the file it is in.
enum Place {
    /// Its offset from the record's text.
    Offset(u32),
    /// The file and the position itself.
    Foreign,
}

impl Out<'_> {
    /// Where a position is written: from the record's origin, as a
    /// reference to another file, or a failure if neither holds.
    fn place(&mut self, span: Span) -> Option<Place> {
        let Some((file, start, end)) = self.origin else {
            return Some(Place::Foreign);
        };
        if span.file == file && span.start >= start && span.end <= end && span.end >= span.start {
            return Some(Place::Offset(span.start - start));
        }
        // A file the record names, so `encode_stamped` keeps its text's
        // hash (`foreign`) and a replay misses when it changes: a library
        // file, or a project file it included.
        if self.foreign_spans && span.end >= span.start && self.names.contains_key(&span.file) {
            return Some(Place::Foreign);
        }
        let named = |file: FileId| match self.names.get(&file) {
            Some(name) => name.clone(),
            None => "an unnamed file".to_string(),
        };
        self.fail(format!(
            "a position outside the record's text: the span is in {} [{} {}), \
             the record's text is in {} [{} {})",
            named(span.file),
            span.start,
            span.end,
            named(file),
            start,
            end
        ));
        None
    }

    fn fail(&mut self, why: String) {
        if self.problem.is_none() {
            self.problem = Some(why);
        }
    }
}

/// Where a reference to one of the unit's own definitions is written, in
/// the digest's recording pass (interface-digest-cache.md C.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Context {
    /// Anywhere but the two below: a root.
    Root,
    /// The key of a table row keyed by declaration: a root, and a theorem
    /// written here isn't plain (C.2 rule 4).
    Key,
    /// A candidate's own record, or its row of a table it owns (`lifted`,
    /// `match_columns`, `update_shown`): an edge from it.
    Own(DefId),
}

/// What the recording pass found: the own definitions written from a
/// root, those written as a row's key, and the edges out of candidates.
#[derive(Default)]
struct Recording {
    roots: HashSet<DefId>,
    keys: HashSet<DefId>,
    edges: HashMap<DefId, Vec<DefId>>,
}

/// What both digest passes know of the unit's own declarations before
/// they start.
struct DigestPrep {
    /// The helpers that may be left out: lifted `match`es' (C.1), and what
    /// a theorem's proof defines, which nothing outside it can name (D3736).
    candidates: HashSet<DefId>,
    /// The unit's new names and helper keys that are private to a proof
    /// (D3736): the digest writes neither, since no other unit can name
    /// them, so they reach nothing.
    private_keys: HashSet<String>,
    /// Each own definition's and data type's ordinal among the own ones of
    /// its path, in checking order: with the path, its name in the digest.
    def_ordinals: Vec<usize>,
    data_ordinals: Vec<usize>,
}

/// What the final digest pass writes (C.1, C.2).
struct DigestPlan {
    /// Proof-private helpers: candidates no root reaches.
    private: HashSet<DefId>,
    /// The definitions the digest writes, in its order: the ordered ones in
    /// checking order, then the plain theorems by path.
    order: Vec<DefId>,
    /// For each own index `k`, how many ordered definitions come before it
    /// (what a data type's `defs_before` becomes).
    ordered_before: Vec<usize>,
    plain: usize,
}

/// A digest pass's state in [`Out`].
struct Stage {
    prep: Rc<DigestPrep>,
    context: Context,
    /// The recording pass's findings; `None` in the final pass.
    recording: Option<Recording>,
    /// The term nodes the recording pass has visited since the context
    /// last crossed a candidate's (`Encoding::enter`).
    seen: HashSet<*const Term>,
    /// The final pass's plan; `None` in the recording pass.
    plan: Option<Rc<DigestPlan>>,
}

/// Which digest pass [`Elaborator::encode_pass`] runs, if any.
enum DigestPass {
    Record(Rc<DigestPrep>),
    Final(Rc<DigestPrep>, Rc<DigestPlan>),
}

/// How many helpers a digest left out and how many theorems it listed by
/// path, for the cache's debug line.
#[derive(Clone, Copy, Default)]
pub(crate) struct DigestShape {
    private: usize,
    plain: usize,
    /// The digest pass's streams, in bytes and nodes.
    digest_bytes: usize,
    digest_nodes: usize,
    /// The entry's streams, in bytes and nodes, and what of them the digest
    /// leaves out besides proofs.
    entry_bytes: usize,
    entry_nodes: usize,
    sizes: Sizes,
    /// The theorems part B holds the proofs of, and its bytes.
    stated: usize,
    stated_bytes: usize,
}

impl DigestShape {
    /// The bytes of the entry's streams spent on the proofs of sealed
    /// theorems and their private helpers: what is left once the digest's
    /// streams and the positions, navigation and warnings are taken away.
    /// The digest's terms are written by content, the entry's by address,
    /// so this is a close estimate, not exact.
    pub(crate) fn proof_bytes(&self) -> usize {
        let other = self.digest_bytes + self.sizes.positions + self.sizes.nav + self.sizes.warnings;
        self.entry_bytes.saturating_sub(other)
    }
}

impl std::fmt::Display for DigestShape {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} proof-private helpers left out, {} plain theorems",
            self.private, self.plain
        )?;
        // Only the debug line prints this, so the shares are for a reader
        // measuring how much of an entry a load without proofs would skip.
        let pct = |part: usize| 100.0 * part as f64 / self.entry_bytes.max(1) as f64;
        write!(
            f,
            "; entry {} bytes, {} nodes: proofs {} bytes ({:.1}%), \
             positions {} ({:.1}%), navigation {} ({:.1}%), warnings {} ({:.1}%), \
             interface {} bytes, {} nodes; part B {} bytes ({:.1}%) for {} theorems",
            self.entry_bytes,
            self.entry_nodes,
            self.proof_bytes(),
            pct(self.proof_bytes()),
            self.sizes.positions,
            pct(self.sizes.positions),
            self.sizes.nav,
            pct(self.sizes.nav),
            self.sizes.warnings,
            pct(self.sizes.warnings),
            self.digest_bytes,
            self.digest_nodes,
            self.stated_bytes,
            pct(self.stated_bytes),
            self.stated,
        )
    }
}

impl Refs for Out<'_> {
    fn def(&mut self, w: &mut Writer, id: DefId) {
        if self.own.holds(id) {
            let Some(stage) = &mut self.stage else {
                w.uint((self.own.before(id) as u64) << 1);
                return;
            };
            let k = id.0 - self.own.base;
            // In the digest, by path (C.2 rule 1): where it sits among the
            // unit's declarations is no part of what it is.
            if let Some(rec) = &mut stage.recording {
                match stage.context {
                    Context::Root => {
                        rec.roots.insert(id);
                    }
                    Context::Key => {
                        rec.roots.insert(id);
                        rec.keys.insert(id);
                    }
                    Context::Own(c) => rec.edges.entry(c).or_default().push(id),
                }
            }
            let private = (stage.plan.as_ref()).is_some_and(|p| p.private.contains(&id));
            let ordinal = stage.prep.def_ordinals[k];
            let path = self.g.def(id).path();
            if private {
                // The marking said nothing kept reaches it: a bug there,
                // never something to write.
                self.fail(format!(
                    "the digest reaches `{path}`, left out as proof-private"
                ));
            }
            w.uint(0);
            w.str(path);
            w.usize(ordinal);
            return;
        }
        if let Some(&i) = self.ext_defs.get(&id) {
            w.uint(((i as u64) << 1) | 1);
            return;
        }
        // By interface hash: a theorem is what the entry was made with as
        // long as its statement is (§1.2).
        let def = self.g.def(id);
        let hash = hashed(def.path(), interface_hash(self.g, id)).unwrap_or_else(|why| {
            self.fail(why);
            ContentHash([0; 32])
        });
        if self.paths.unique_def(def.path()).is_none() {
            self.fail(format!("`{}` names more than one definition", def.path()));
        }
        let i = self.deps.len();
        self.deps.push((0, def.path().to_string(), hash));
        self.ext_defs.insert(id, i);
        w.uint(((i as u64) << 1) | 1);
    }

    fn data(&mut self, w: &mut Writer, id: DataId) {
        if id.0 >= self.base_datas {
            let k = id.0 - self.base_datas;
            match &self.stage {
                Some(stage) => {
                    w.uint(0);
                    w.str(self.g.data(id).path());
                    w.usize(stage.prep.data_ordinals[k]);
                }
                None => w.uint((k as u64) << 1),
            }
            return;
        }
        if let Some(&i) = self.ext_datas.get(&id) {
            w.uint(((i as u64) << 1) | 1);
            return;
        }
        let data = self.g.data(id);
        let hash = hashed(data.path(), data_hash(self.g, id)).unwrap_or_else(|why| {
            self.fail(why);
            ContentHash([0; 32])
        });
        if self.paths.unique_data(data.path()).is_none() {
            self.fail(format!("`{}` names more than one data type", data.path()));
        }
        let i = self.deps.len();
        self.deps.push((1, data.path().to_string(), hash));
        self.ext_datas.insert(id, i);
        w.uint(((i as u64) << 1) | 1);
    }

    fn span(&mut self, w: &mut Writer, span: Span) {
        if self.digest {
            return;
        }
        let Some(place) = self.place(span) else {
            return;
        };
        let len = u64::from(span.end.saturating_sub(span.start));
        if self.origin.is_some() {
            // A record: a position from its start (tag 0) or a reference to
            // another file (tag 1), so the record can be replayed anywhere.
            let at = w.bytes.len();
            match place {
                Place::Offset(start) => {
                    w.uint(u64::from(start) << 1);
                    w.uint(len);
                }
                Place::Foreign => {
                    let file = self.file_index(span);
                    w.uint((file as u64) << 1 | 1);
                    w.uint(u64::from(span.start));
                    w.uint(len);
                }
            }
            self.span_bytes += w.bytes.len() - at;
            return;
        }
        let at = w.bytes.len();
        let file = self.file_index(span);
        w.usize(file);
        w.uint(u64::from(span.start));
        w.uint(len);
        self.span_bytes += w.bytes.len() - at;
    }

    fn span_after(&mut self, w: &mut Writer, span: Span, prev: &mut u32) {
        if self.digest {
            return;
        }
        let Some(place) = self.place(span) else {
            return;
        };
        let len = u64::from(span.end.saturating_sub(span.start));
        if self.origin.is_some() {
            // As `span`, the first step a tagged record position; a
            // reference leaves `prev` at the last position in the origin.
            let at = w.bytes.len();
            match place {
                Place::Offset(start) => {
                    w.uint(codec::zigzag(i64::from(start) - i64::from(*prev)) << 1);
                    w.uint(len);
                    *prev = start;
                }
                Place::Foreign => {
                    let file = self.file_index(span);
                    w.uint((file as u64) << 1 | 1);
                    w.uint(u64::from(span.start));
                    w.uint(len);
                }
            }
            self.span_bytes += w.bytes.len() - at;
            return;
        }
        let at = w.bytes.len();
        let file = self.file_index(span);
        w.usize(file);
        w.uint(codec::zigzag(i64::from(span.start) - i64::from(*prev)));
        w.uint(len);
        *prev = span.start;
        self.span_bytes += w.bytes.len() - at;
    }
}

impl Out<'_> {
    /// The number `span`'s file has in the entry's list of files.
    fn file_index(&mut self, span: Span) -> usize {
        let file = match self.file_ids.get(&span.file) {
            Some(&i) => i,
            None => match self.names.get(&span.file) {
                Some(name) => {
                    self.files.push(name.clone());
                    self.file_ids.insert(span.file, self.files.len() - 1);
                    self.files.len() - 1
                }
                None => {
                    self.fail("a span outside the files an entry can name".to_string());
                    0
                }
            },
        };
        if span.end < span.start {
            self.fail("a span that ends before it starts".to_string());
        }
        file
    }
}

/// What one pass of [`Elaborator::encode_pass`] wrote: the string table,
/// the file table (with each file's id), what replay reads first, the node
/// table, the rest, and the dependencies.
struct Parts {
    strings: Vec<String>,
    files: Vec<String>,
    file_ids: HashMap<FileId, usize>,
    pre: Vec<u8>,
    node_count: usize,
    nodes: Vec<u8>,
    rest: Vec<u8>,
    /// An entry's part B (`ProofPart`); `None` in a digest pass.
    proofs: Option<ProofPart>,
    deps: Vec<Dep>,
    /// The digest's recording pass's findings.
    recording: Option<Recording>,
    sizes: Sizes,
}

/// The second part of an entry (docs/proposals/check-cache.md, "An entry's
/// layout"): the proofs of the theorems a load without proofs makes stated
/// theorems ([`stated_on_load`]), with their groups, and the term nodes
/// only those proofs reach, numbered after the first part's.
struct ProofPart {
    /// How many theorems it holds the proofs of.
    theorems: usize,
    node_count: usize,
    nodes: Vec<u8>,
    rest: Vec<u8>,
}

/// What an entry's bytes are spent on that the interface digest leaves out
/// besides proofs, for the debug line (SW-4729): positions outside the
/// navigation, the navigation, and the warnings.
#[derive(Clone, Copy, Default)]
struct Sizes {
    positions: usize,
    nav: usize,
    warnings: usize,
}

impl Parts {
    /// The bytes of the entry's streams (not the file table or the
    /// dependency records).
    fn stream_bytes(&self) -> usize {
        let strings: usize = self.strings.iter().map(|s| s.len() + 1).sum();
        let proofs = (self.proofs.as_ref()).map_or(0, |p| p.nodes.len() + p.rest.len());
        strings + self.pre.len() + self.nodes.len() + self.rest.len() + proofs
    }
}

/// An entry's parts while it is written: the terms and strings, and the
/// rest.
pub(crate) struct Encoding<'g> {
    out: Out<'g>,
    terms: TermWriter,
    w: Writer,
}

impl Encoding<'_> {
    /// How many rows follow.
    pub(crate) fn count(&mut self, n: usize) {
        self.w.usize(n);
    }

    /// The content hash of the declaration `path`, if it has one.
    fn hash(&mut self, path: &str, hash: MaybeHash) {
        match hash {
            Ok(Some(h)) => {
                self.w.bool(true);
                self.w.raw(&h.0);
            }
            Ok(None) => self.w.bool(false),
            // Stopped (cancelled, mostly): written as no hash, the entry
            // would say the declaration isn't final, and its digest would
            // differ from the one an uninterrupted check writes (SW-4744).
            Err(why) => {
                self.w.bool(false);
                self.out.fail(hashing_stopped(path, why));
            }
        }
    }

    pub(crate) fn str(&mut self, s: &str) {
        let i = self.terms.string(s);
        self.w.uint(u64::from(i));
    }

    pub(crate) fn term(&mut self, t: &Term) {
        if let Some(stage) = &mut self.out.stage
            && stage.recording.is_some()
        {
            // The recording pass needs only which own definitions a term
            // mentions, and only to find what reaches a candidate: with no
            // candidate, nothing (a row's key is never inside a term).
            if !stage.prep.candidates.is_empty() {
                let mut seen = std::mem::take(&mut stage.seen);
                let (out, mut sink) = (&mut self.out, Writer::default());
                codec::defs_in(t, &mut seen, &mut |id| out.def(&mut sink, id));
                (self.out.stage.as_mut().expect("recording")).seen = seen;
            }
            self.w.uint(0);
            return;
        }
        match self.terms.term(&mut self.out, t) {
            Ok(id) => self.w.uint(u64::from(id)),
            Err(_) => self.out.fail("a term with a metavariable".to_string()),
        }
    }

    /// A test's probe (D601).
    pub(crate) fn probe(&mut self, p: &crate::Probe) {
        self.span(p.span);
        match &p.truth {
            None => self.w.bool(false),
            Some(t) => {
                self.w.bool(true);
                self.term(t);
            }
        }
        self.w.bool(p.whole);
        match &p.kind {
            crate::ProbeKind::Other => self.w.u8(0),
            crate::ProbeKind::Compare { op, left, right } => {
                self.w.u8(1);
                self.str(op);
                self.term(left);
                self.term(right);
            }
            crate::ProbeKind::And(a, b) => {
                self.w.u8(2);
                self.probe(a);
                self.probe(b);
            }
            crate::ProbeKind::Arms { term, marker, arms } => {
                self.w.u8(3);
                self.term(term);
                self.data(*marker);
                self.w.usize(arms.len());
                for (op, span) in arms {
                    self.str(op);
                    self.span(*span);
                }
            }
        }
    }

    pub(crate) fn def(&mut self, id: DefId) {
        self.out.def(&mut self.w, id);
    }

    pub(crate) fn data(&mut self, id: DataId) {
        self.out.data(&mut self.w, id);
    }

    /// Whether `id` is a candidate the digest may leave out (C.1).
    fn candidate(&self, id: DefId) -> bool {
        (self.out.stage.as_ref()).is_some_and(|s| s.prep.candidates.contains(&id))
    }

    /// Sets where the references written next are (recording pass only).
    /// The recording walk skips a term node it has visited, so a reference
    /// first seen in one candidate's context would go unrecorded in the
    /// next: crossing into or out of a candidate's context forgets them.
    fn enter(&mut self, context: Context) {
        let Some(stage) = &mut self.out.stage else {
            return;
        };
        if stage.recording.is_none() || stage.context == context {
            return;
        }
        let own = |c: Context| matches!(c, Context::Own(_));
        if own(stage.context) || own(context) {
            stage.seen.clear();
        }
        stage.context = context;
    }

    /// Whether the row owned by `owner` of a table a candidate owns is
    /// written: not in the final digest pass, for a proof-private helper.
    pub(crate) fn keeps_owned_row(&self, owner: DefId) -> bool {
        !(self.out.stage.as_ref())
            .and_then(|s| s.plan.as_ref())
            .is_some_and(|p| p.private.contains(&owner))
    }

    /// Whether this is a proof record's, whose tables were marked after its
    /// statements ([`Out::marked_after_statements`]).
    pub(crate) fn marked_after_statements(&self) -> bool {
        self.out.marked_after_statements
    }

    /// Whether this is one component's record (a definition or proof
    /// record), whose tables were marked at the component's start: after
    /// the declarations of its namespace's earlier components.
    pub(crate) fn is_component_record(&self) -> bool {
        self.out.origin.is_some()
    }

    /// Whether the name or helper key `key` is written: not in the digest,
    /// for one private to a proof ([`DigestPrep::private_keys`]).
    pub(crate) fn keeps_key(&self, key: &str) -> bool {
        !(self.out.stage.as_ref()).is_some_and(|s| s.prep.private_keys.contains(key))
    }

    /// Starts a table row keyed by `key` (a definition, if it is one);
    /// `owned` says the table's row for a candidate is the candidate's own.
    pub(crate) fn row_key(&mut self, key: Option<DefId>, owned: bool) {
        match key {
            Some(id) if owned && self.candidate(id) => self.enter(Context::Own(id)),
            _ => self.enter(Context::Key),
        }
    }

    /// Starts a row of a table keyed by definition `owner` that isn't a
    /// key the digest orders by: a candidate's own, else written as any
    /// other reference.
    pub(crate) fn candidate_row(&mut self, owner: DefId) {
        if self.candidate(owner) {
            self.enter(Context::Own(owner));
        }
    }

    /// The row's value, after its key.
    pub(crate) fn row_value(&mut self) {
        if (self.out.stage.as_ref()).is_some_and(|s| s.context == Context::Key) {
            self.enter(Context::Root);
        }
    }

    /// The row is written.
    pub(crate) fn row_end(&mut self) {
        self.enter(Context::Root);
    }

    pub(crate) fn span(&mut self, span: Span) {
        self.out.span(&mut self.w, span);
    }

    fn span_after(&mut self, span: Span, prev: &mut u32) {
        self.out.span_after(&mut self.w, span, prev);
    }

    fn global(&mut self, e: &Elaborator, global: Global) {
        match global {
            Global::Def(id) => {
                self.w.u8(0);
                self.def(id);
            }
            Global::Data(d) => {
                self.w.u8(1);
                self.data(d);
            }
            Global::Ctor(d, c) => {
                self.w.u8(2);
                self.data(d);
                self.w.usize(c);
            }
            Global::Ability(i) => {
                self.w.u8(3);
                self.data(e.tables.abilities[i].op_data);
            }
            Global::Op(i, j) => {
                self.w.u8(4);
                self.data(e.tables.abilities[i].op_data);
                self.w.usize(j);
            }
            Global::Pending(at, kind) => {
                self.w.u8(5);
                self.w.usize(at.file);
                self.w.usize(at.name as usize);
                self.w.u8(pending_tag(kind));
            }
            Global::Unchecked(_) | Global::Failed => {
                self.out.fail("a name that failed".to_string());
                self.w.u8(6);
            }
        }
    }
}

/// The built-ins bound to definitions from `defs` on and data types from
/// `datas` on: kind (0 a definition, 1 a data type), the declaration's
/// place after those, and the built-in. A data type's constructors are
/// bound with it.
fn bound_builtins(g: &Ev, defs: usize, datas: usize) -> Vec<(u8, usize, Builtin)> {
    let missing = g.env.registry().missing();
    let mut out: Vec<(u8, usize, Builtin)> = Builtin::ALL
        .iter()
        .copied()
        .filter(|b| !missing.contains(b))
        .filter_map(|b| match b.kind() {
            Kind::Def => g
                .env
                .registry()
                .def(b)
                .filter(|id| id.0 >= defs)
                .map(|id| (0, id.0 - defs, b)),
            Kind::Data => g
                .env
                .registry()
                .data(b)
                .filter(|d| d.0 >= datas)
                .map(|d| (1, d.0 - datas, b)),
            Kind::Ctor(_) => None,
        })
        .collect();
    out.sort();
    out
}

/// The built-in definition (kind 0) or data type (kind 1) named `name`.
fn builtin_named(kind: u8, name: &str) -> Option<Builtin> {
    Builtin::ALL.iter().copied().find(|b| {
        b.name() == name
            && match kind {
                0 => b.kind() == Kind::Def,
                1 => b.kind() == Kind::Data,
                _ => false,
            }
    })
}

fn pending_tag(kind: PendingKind) -> u8 {
    match kind {
        PendingKind::Def => 0,
        PendingKind::Data => 1,
        PendingKind::Ctor => 2,
        PendingKind::Op => 3,
        PendingKind::Other => 4,
    }
}

fn pending_kind(tag: u8) -> Read<PendingKind> {
    Ok(match tag {
        0 => PendingKind::Def,
        1 => PendingKind::Data,
        2 => PendingKind::Ctor,
        3 => PendingKind::Op,
        4 => PendingKind::Other,
        _ => return bad("an unknown kind of pending name"),
    })
}

/// The unit an entry is written for.
struct UnitOut {
    /// The files a span may be in, by their names in entries.
    file_names: HashMap<FileId, String>,
    /// The unit's own files: what navigation recorded in them is the
    /// unit's. None for an equations segment that added nothing to that: its
    /// file's entry has it.
    own_files: HashSet<FileId>,
    /// A library file (whose navigation entry holds what the walk over its
    /// syntax found) rather than a project namespace (whose syntax is
    /// walked again when it is replayed).
    library: bool,
    /// An interface pass's namespace ([`InterfaceEntry`]): its own unproved
    /// theorems are written without proofs or full hashes. Any other
    /// unit holding one can't be encoded.
    interface: bool,
    /// The core (`core_entry`): the one unit whose entry may hold the
    /// core's primitives and bind core built-ins. A library file's may hold
    /// float primitives.
    core: bool,
    /// The definitions made while it was elaborated that are no part of it
    /// ([`OwnDefs`], [`Elaborator::made_apart`]).
    apart: Rc<[DefId]>,
    /// The time functions its entry depends on whether or not it mentions
    /// them (`Elaborator::times_asked`).
    times: Vec<DefId>,
    /// Whether its entry's stamp holds its interface digest: not for an
    /// equations segment (`equations_entry`), whose digest no key reads.
    digest: bool,
    /// A definition record's (`def_record`): what it is cut from.
    record: Option<RecordOut>,
}

/// What a definition record (`def_record`) is cut from: a component of a
/// namespace, not the whole of it.
struct RecordOut {
    /// The component's file and the extent of its text: every position is
    /// written from its start, as a proof record's are ([`Out::origin`]).
    origin: (FileId, u32, u32),
    /// The namespace's extensions declared before the component: not its.
    extensions_before: HashSet<String>,
}

/// The names a unit declared: those that existed and changed; those new
/// before its library files loaded (a namespace's, with whether each is a
/// follower) and after, each in the order they were added; and the
/// members marked.
#[derive(Default)]
struct NamesOut {
    changed: Vec<String>,
    early: Vec<(String, bool)>,
    late: Vec<(String, bool)>,
    members: Vec<String>,
}

/// What a namespace's replay needs before it reads the rest: the library
/// files it needs (by path) and the fields of its dot calls, the files it
/// `include`d with a hash of their text, and the names it declares before
/// its library files load.
#[derive(Default, Clone)]
struct PreOut {
    needs_files: Vec<String>,
    dots: Vec<String>,
    equations: Vec<String>,
    /// The library files the namespace loads (roots, by path) with the key
    /// each had: replay checks them before it changes anything.
    library: Vec<(String, Key)>,
    includes: Vec<(String, Key)>,
    /// The questions its elaboration asked of the project's namespace
    /// list, each with its answer: replay asks them again before it
    /// changes anything.
    questions: Vec<(Question, Key)>,
}

/// For `STITCHWORT_CACHE_DEBUG`: how many questions about the project's
/// namespace list an entry holds, and whether one is the whole list (any
/// new or removed namespace then misses it).
fn questions_shape(questions: &[(Question, Key)]) -> String {
    let whole = questions.iter().any(|(q, _)| *q == Question::Whole);
    format!(
        "{} questions about the namespace list{}",
        questions.len(),
        if whole {
            ", the whole list among them"
        } else {
            ""
        }
    )
}

/// [`Elaborator::library_interface`] of a session with the library that this
/// process reads, for a store that keeps the entries of several libraries
/// apart. `None` until that has been read ([`crate::LibraryIndex::standard`]),
/// or if it can't be.
pub fn standard_interface() -> Option<Key> {
    static INTERFACE: std::sync::OnceLock<Key> = std::sync::OnceLock::new();
    if let Some(interface) = INTERFACE.get() {
        return Some(*interface);
    }
    let index = crate::LibraryIndex::already_read()?;
    let core = blake3::hash(crate::prelude().as_bytes());
    Some(*INTERFACE.get_or_init(|| library_interface_of(Some(core.as_bytes()), Some(&index))))
}

/// [`Elaborator::library_interface`] of a session whose core's text hashes
/// to `core` (`None`: no core was finished) and whose library is `index`.
/// The core's entry is stamped with it before either is in the session
/// (`core_entry`), so it equals what the session works out afterwards.
fn library_interface_of(core: Option<&Key>, index: Option<&crate::library::LibraryIndex>) -> Key {
    let mut h = blake3::Hasher::new();
    let mut part = |bytes: &[u8]| {
        h.update(&(bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    };
    // The core this session elaborated, which a test's own prelude makes
    // other than the index's (`files[0]`); an empty part if no core was
    // finished, so never a real core's key.
    part(core.map_or(&[][..], |d| &d[..]));
    if let Some(index) = index {
        for file in &index.files {
            part(file.path.as_bytes());
            for n in &file.names {
                part(n.key.as_bytes());
                part(&[
                    n.kind as u8,
                    u8::from(n.follower),
                    u8::from(n.function),
                    u8::from(n.candidate),
                ]);
            }
        }
    }
    *h.finalize().as_bytes()
}

/// The name an entry gives the file at index `i` of the library index.
fn std_file_name(path: &str) -> String {
    format!("std:{path}")
}

/// The name an entry gives a project's file at `path` in it.
fn project_file_name(path: &str) -> String {
    format!("project:{path}")
}

/// The operators a test's comparison can have (`ProbeKind::Compare::op`).
const TEST_OPS: [&str; 7] = ["==", "!=", "=", "<", "<=", ">", ">="];

/// A diagnostic's code, as the `'static` text `Diagnostic` holds: the
/// codes read from entries are kept once each.
fn static_code(code: &str) -> &'static str {
    use std::sync::{Mutex, OnceLock};
    static CODES: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let mut codes = CODES
        .get_or_init(|| Mutex::new(HashSet::default()))
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(&c) = codes.get(code) {
        return c;
    }
    let c: &'static str = Box::leak(code.to_string().into_boxed_str());
    codes.insert(c);
    c
}

/// The first line where `a` and `b` differ, both ways, for a message.
fn first_line_differing(a: &str, b: &str) -> String {
    let (mut la, mut lb) = (a.lines(), b.lines());
    loop {
        match (la.next(), lb.next()) {
            (Some(x), Some(y)) if x == y => continue,
            (None, None) => return "no line differs".to_string(),
            (x, y) => {
                return format!(
                    "at the mark `{}`, after the undo `{}`",
                    x.unwrap_or("(end)"),
                    y.unwrap_or("(end)")
                );
            }
        }
    }
}

/// After an entry another build wrote has passed this kernel's checks:
/// keeps it as this build's own, stamped with this build and its kernel
/// side and not exact, so that the next session carries it over without
/// checking it again (this kernel has accepted it). Nothing for an entry
/// this build wrote.
fn keep_rechecked(store: &dyn Store, unit: &str, key: &Key, bytes: &[u8], hit: Hit) {
    if hit.exact {
        return;
    }
    let Ok((stamp, deps, body)) = open(bytes, key, store.salt(unit)) else {
        return;
    };
    if stamp.compiler == store.compiler() {
        return;
    }
    let stamp = Stamp {
        kernel: store.kernel().to_string(),
        compiler: store.compiler().to_string(),
        interface: stamp.interface,
        exact: false,
        digest: stamp.digest,
    };
    store.write(unit, key, &seal(key, store.salt(unit), &stamp, &deps, body));
}

/// What the digest's final pass writes, from the recording pass
/// (interface-digest-cache.md C.1, C.2). Proof-private: the candidates no
/// root reaches through candidates' own records and rows. Plain: a sealed
/// theorem that isn't an instance and keys no table row, whose place in
/// checking order no other unit can see (P6).
fn digest_plan(g: &Ev, own: &OwnDefs, prep: &DigestPrep, rec: Option<Recording>) -> DigestPlan {
    let rec = rec.unwrap_or_default();
    let mut reached: HashSet<DefId> = HashSet::default();
    let mut stack: Vec<DefId> = (rec.roots.iter())
        .copied()
        .filter(|id| prep.candidates.contains(id))
        .collect();
    while let Some(c) = stack.pop() {
        if !reached.insert(c) {
            continue;
        }
        for &t in rec.edges.get(&c).into_iter().flatten() {
            if prep.candidates.contains(&t) && !reached.contains(&t) {
                stack.push(t);
            }
        }
    }
    let private: HashSet<DefId> = (prep.candidates.iter())
        .copied()
        .filter(|id| !reached.contains(id))
        .collect();
    let n = prep.def_ordinals.len();
    let (mut order, mut plain) = (Vec::new(), Vec::new());
    let mut ordered_before = Vec::with_capacity(n + 1);
    for k in 0..n {
        ordered_before.push(order.len());
        let id = DefId(own.base + k);
        if private.contains(&id) || !own.holds(id) {
            continue;
        }
        let def = g.def(id);
        if has_interface(g, id) && !def.instance() && !rec.keys.contains(&id) {
            plain.push((def.path(), prep.def_ordinals[k], id));
        } else {
            order.push(id);
        }
    }
    ordered_before.push(order.len());
    plain.sort();
    let plain_count = plain.len();
    order.extend(plain.into_iter().map(|(_, _, id)| id));
    DigestPlan {
        private,
        order,
        ordered_before,
        plain: plain_count,
    }
}

/// A key or digest in hexadecimal, for a debug line.
/// The unit's own theorems that a load without proofs makes stated theorems
/// (docs/proposals/parallel-checking.md §10.2, §10.4): their proofs go in
/// the entry's part B. A sealed theorem (`has_interface`) that carries
/// nothing a stated theorem can't (`check::admit_trusted_stated` gives it
/// only a name, a path, a type and a span; the marks act on pending
/// definitions only), and whose group's other members are all such
/// theorems too: a group's hash covers every member's whole declaration,
/// so a computing member, or a `match` helper, keeps the group whole.
fn stated_on_load(g: &Ev, base: usize) -> HashSet<DefId> {
    let plain = |id: DefId| {
        let def = g.def(id);
        has_interface(g, id)
            && !def.instance()
            && !def.fold()
            && !def.opaque()
            && !def.tailrec()
            && !def.param_default()
            && def.unfolding().is_empty()
            && def.own_run_body().is_none()
            && def.validators().is_empty()
    };
    (base..g.env.def_count())
        .map(DefId)
        .filter(|&id| {
            plain(id)
                && (g.def(id).group().as_ref())
                    .is_some_and(|group| group.iter().all(|&m| m.0 >= base && plain(m)))
        })
        .collect()
}

fn hex(key: &Key) -> String {
    key.iter().map(|b| format!("{b:02x}")).collect()
}

/// Read once: the cache asks it for every unit, and the read lists for
/// every component.
fn cache_debug() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| stitchwort_core::env_flag::env_flag("STITCHWORT_CACHE_DEBUG"))
}

/// What asking for a declaration's content hash gives.
type MaybeHash = stitchwort_core::budget::Result<Option<ContentHash>>;

/// The hash of the declaration `path`, or why there is none, for a debug
/// line: it isn't final, or hashing it was stopped, which says nothing of
/// the declaration.
fn hashed(path: &str, hash: MaybeHash) -> Result<ContentHash, String> {
    match hash {
        Ok(Some(hash)) => Ok(hash),
        Ok(None) => Err(format!("`{path}` has no content hash")),
        Err(why) => Err(hashing_stopped(path, why)),
    }
}

fn hashing_stopped(path: &str, why: ResourceError) -> String {
    let why = match why {
        ResourceError::Depth | ResourceError::Nesting(_) => "it ran out of stack".to_string(),
        ResourceError::Work => "it ran out of steps".to_string(),
        ResourceError::Cancelled => "the check was cancelled".to_string(),
        other => format!("{other:?}"),
    };
    format!("hashing `{path}` stopped: {why}")
}

/// With `STITCHWORT_CACHE_DEBUG` set, says why an entry wasn't used or
/// written, on stderr.
fn debug(what: &str) {
    if cache_debug() {
        eprintln!("check cache: {what}");
    }
}

impl Elaborator {
    /// The definitions from `base` on that were made apart from the unit they
    /// were made in (`Owners::enter_apart`), in order.
    fn made_apart(&self, base: usize) -> Rc<[DefId]> {
        let owners = &self.session.owners;
        (base..self.kernel.env.def_count())
            .filter(|&id| owners.is_apart(owners.of_def(id)))
            .map(DefId)
            .collect()
    }

    /// The names entries give the files a library entry may refer to.
    fn std_file_names(&self) -> HashMap<FileId, String> {
        let index = self.library_index().expect("a library is installed");
        index
            .files
            .iter()
            .map(|f| (f.id, std_file_name(&f.path)))
            .collect()
    }

    /// The entry for library file `f`, which has just loaded without
    /// errors, or why it can't be cached (see [`Self::encode`]); with its
    /// interface digest if `digest`.
    fn encode_library_file(
        &self,
        f: usize,
        capture: &LibraryCapture,
        log: &[ScopeOp],
        key: &Key,
        salt: [u8; 16],
        digest: bool,
    ) -> Result<Vec<u8>, String> {
        let index = self.library_index().expect("a library is installed");
        let owners = &self.session.owners;
        let writes = self.write_set(&capture.transaction, |u| {
            u > capture.after && !owners.is_apart(u)
        });
        let apart = self.made_apart(capture.before.defs);
        // The names: those that changed, then the new ones in the order
        // they were declared, then the members marked. (The journal's log
        // doesn't keep that order: `ScopeOp`.)
        let mut changed = Vec::new();
        for &(k, old) in &writes.scope.entries {
            match (old, self.scope.stored(k)) {
                (Some(old), Some(now)) if now != old => changed.push(k.clone()),
                (Some(_), None) => return Err(format!("`{k}` was removed")),
                _ => {}
            }
        }
        changed.sort();
        let names = NamesOut {
            changed,
            early: Vec::new(),
            late: log
                .iter()
                .filter_map(|op| match op {
                    ScopeOp::New(k, follower) => Some((k.clone(), *follower)),
                    ScopeOp::Member(_) => None,
                })
                .collect(),
            members: log
                .iter()
                .filter_map(|op| match op {
                    ScopeOp::Member(k) => Some(k.clone()),
                    ScopeOp::New(..) => None,
                })
                .collect(),
        };
        let mut own_files = HashSet::from_iter([index.files[f].id]);
        if !digest && self.navigation_facts() == capture.before.nav_facts {
            own_files.clear();
        }
        let unit = UnitOut {
            file_names: self.std_file_names(),
            own_files,
            library: true,
            interface: false,
            core: false,
            apart,
            times: self.times_asked(0),
            digest,
            record: None,
        };
        let before = &capture.before;
        self.encode(
            &unit,
            before,
            &writes,
            &names,
            &PreOut::default(),
            &[],
            key,
            salt,
        )
        .map(|(entry, _, _)| entry)
    }

    /// The entry for a unit that has just loaded without errors, or why it
    /// can't be cached: a declaration the kernel didn't admit, a primitive
    /// outside the unit that may declare it or a core built-in bound, an export made, a library test kept, a name
    /// that failed, or a reference that can't be written by path. Library
    /// built-ins are encoded.
    #[allow(clippy::too_many_arguments)]
    fn encode(
        &self,
        unit: &UnitOut,
        before: &Before,
        writes: &WriteSet<'_>,
        names: &NamesOut,
        pre: &PreOut,
        warnings: &[Diagnostic],
        key: &Key,
        salt: [u8; 16],
    ) -> Result<(Vec<u8>, Key, DigestShape), String> {
        self.encode_stamped(unit, before, writes, names, pre, warnings, key, salt, None)
    }

    /// [`Self::encode`], stamped by `stamp`'s store and with its library
    /// interface, exact, if given: the core's entry, written before the
    /// session has a check cache or a library (`core_entry`). Otherwise by
    /// the session's store and [`Self::library_interface`].
    #[allow(clippy::too_many_arguments)]
    fn encode_stamped(
        &self,
        unit: &UnitOut,
        before: &Before,
        writes: &WriteSet<'_>,
        names: &NamesOut,
        pre: &PreOut,
        warnings: &[Diagnostic],
        key: &Key,
        salt: [u8; 16],
        stamp: Option<(&dyn Store, Key)>,
    ) -> Result<(Vec<u8>, Key, DigestShape), String> {
        let parts = self.encode_pass(unit, before, writes, names, pre, warnings, None)?;
        self.cancel_while_encoding();
        let (digest, mut shape) = if unit.digest {
            self.interface_digest(unit, before, writes, names, pre)?
        } else {
            ([0; 32], DigestShape::default())
        };
        shape.entry_bytes = parts.stream_bytes();
        shape.entry_nodes = parts.node_count;
        shape.sizes = parts.sizes;
        // The files outside the unit's own it holds positions in, with what
        // they were (rule 4, §1.4): a namespace's digest leaves positions
        // out, so one that holds a position in another's file misses when
        // that file changes. A library file's key covers the files it needs.
        // A definition record's key covers only its component's text, so a
        // position it holds elsewhere in its own namespace's files is
        // hashed too.
        let mut foreign = Vec::new();
        if !unit.library {
            let mut ids: Vec<(usize, FileId)> =
                parts.file_ids.iter().map(|(&id, &i)| (i, id)).collect();
            ids.sort_by_key(|&(i, _)| i);
            for (i, id) in ids {
                if unit.record.is_none() && unit.own_files.contains(&id) {
                    continue;
                }
                let Some(hash) = self.foreign_file_hash(id) else {
                    return Err("a position in a file that can't be named".to_string());
                };
                if let Some(location) = self.session.include_locations.get(&id) {
                    debug(&format!("  holds a position in {}", location.path));
                }
                foreign.push((i, hash));
            }
        }
        // The body: strings, files, what replay reads first, terms, then
        // the rest.
        let mut body = Writer::default();
        body.usize(parts.strings.len());
        for s in &parts.strings {
            body.str(s);
        }
        body.usize(parts.files.len());
        for file in &parts.files {
            body.str(file);
        }
        body.usize(foreign.len());
        for (i, hash) in &foreign {
            body.usize(*i);
            body.raw(hash);
        }
        body.blob(&parts.pre);
        body.usize(parts.node_count);
        body.raw(&parts.nodes);
        body.raw(&parts.rest);
        // Part B, whole, so a load without proofs can step over it.
        let proofs = parts.proofs.as_ref().expect("an entry has part B");
        let mut b = Writer::default();
        b.usize(proofs.node_count);
        b.raw(&proofs.nodes);
        b.raw(&proofs.rest);
        body.blob(&b.bytes);
        shape.stated = proofs.theorems;
        shape.stated_bytes = b.bytes.len();
        let stamp = match stamp {
            Some((store, interface)) => Stamp {
                kernel: store.kernel().to_string(),
                compiler: store.compiler().to_string(),
                interface,
                exact: true,
                digest,
            },
            None => {
                let store = self.options.check_cache.as_ref().expect("a cache is set");
                Stamp {
                    kernel: store.kernel().to_string(),
                    compiler: store.compiler().to_string(),
                    interface: self.library_interface(),
                    exact: !self.carried_anything(),
                    digest,
                }
            }
        };
        Ok((
            seal(key, salt, &stamp, &parts.deps, &body.bytes),
            digest,
            shape,
        ))
    }

    /// A unit's interface digest (docs/proposals/interface-digest-cache.md
    /// §1.3, C.1, C.2): the hash of what [`Self::encode_pass`] writes of it
    /// in digest mode, which is everything its entry holds except the
    /// proofs of its sealed theorems, source positions, its warnings and
    /// its navigation, and the helpers only those proofs reach; with its own
    /// declarations named by path and its plain theorems listed by path.
    fn interface_digest(
        &self,
        unit: &UnitOut,
        before: &Before,
        writes: &WriteSet<'_>,
        names: &NamesOut,
        pre: &PreOut,
    ) -> Result<(Key, DigestShape), String> {
        let g = &self.ev();
        let prep = Rc::new(self.digest_prep(before, writes));
        // The recording pass finds what reaches each candidate and which
        // theorems key a row; with neither a candidate nor a sealed theorem
        // there is nothing to find.
        let mut own = (before.defs..g.env.def_count()).map(DefId);
        let recording = if prep.candidates.is_empty() && !own.any(|id| has_interface(g, id)) {
            None
        } else {
            let pass = Some(DigestPass::Record(prep.clone()));
            let parts = self.encode_pass(unit, before, writes, names, pre, &[], pass)?;
            parts.recording
        };
        let own = OwnDefs {
            base: before.defs,
            apart: unit.apart.clone(),
        };
        let plan = Rc::new(digest_plan(g, &own, &prep, recording));
        let shape = DigestShape {
            private: plan.private.len(),
            plain: plan.plain,
            ..DigestShape::default()
        };
        let pass = Some(DigestPass::Final(prep, plan));
        let parts = self.encode_pass(unit, before, writes, names, pre, &[], pass)?;
        let shape = DigestShape {
            digest_bytes: parts.stream_bytes(),
            digest_nodes: parts.node_count,
            ..shape
        };
        let mut h = blake3::Hasher::new();
        let mut part = |bytes: &[u8]| {
            h.update(&(bytes.len() as u64).to_le_bytes());
            h.update(bytes);
        };
        part(b"stitchwort interface digest");
        part(&FORMAT.to_le_bytes());
        part(&(parts.deps.len() as u64).to_le_bytes());
        for (kind, path, hash) in &parts.deps {
            part(&[*kind]);
            part(path.as_bytes());
            part(&hash.0);
        }
        part(&(parts.strings.len() as u64).to_le_bytes());
        for s in &parts.strings {
            part(s.as_bytes());
        }
        part(&parts.pre);
        part(&(parts.node_count as u64).to_le_bytes());
        part(&parts.nodes);
        part(&parts.rest);
        Ok((*h.finalize().as_bytes(), shape))
    }

    /// The candidates and own declarations' ordinals for a unit's digest
    /// passes. A candidate is a lifted `match`'s helper (a row of `lifted`
    /// since `before`, named `….%matchN`) that isn't a theorem or an
    /// instance: no name in scope names one and no code builds one's name to
    /// look it up (C.1). Other rows of `lifted` (`decreasing`'s `….%plain`
    /// twins) never are: that argument was made for `%match` names only.
    /// The other kind is the `f.%step` and `f.%go` a `decreasing` theorem
    /// declares (parallel-checking.md 11.4): sealed theorems whose names no
    /// source can write and no code builds for a theorem (the by-name
    /// lookups of `%step` are in equations, `@[tailrec]` and doc output,
    /// all for definitions, which have computing bodies).
    ///
    /// A third kind: what a theorem's proof defines (`t.go`, its equations),
    /// private to that proof (D3736): no other declaration can name it, so
    /// its names and helper keys are left out of the digest too
    /// ([`DigestPrep::private_keys`]).
    fn digest_prep(&self, before: &Before, writes: &WriteSet<'_>) -> DigestPrep {
        let g = &self.ev();
        let private_keys = (writes.tables.new_helper_keys())
            .filter(|k| self.proof_private_owner(k).is_some())
            .cloned()
            .collect();
        let lifted = (self.tables.lifted.since(before.tables.lifted()).iter()).map(|&(id, _)| id);
        let steps = (before.defs..g.env.def_count()).map(DefId);
        let candidates = lifted
            .chain(steps)
            .filter(|&id| {
                let def = g.def(id);
                let last = def.path().rsplit('.').next().unwrap_or_default();
                id.0 >= before.defs
                    && !def.instance()
                    && (self.proof_private_owner(def.path()).is_some()
                        || if def.theorem() {
                            matches!(last, "%step" | "%go")
                        } else {
                            last.starts_with("%match")
                        })
            })
            .collect();
        fn ordinals<'a>(paths: impl Iterator<Item = &'a str>) -> Vec<usize> {
            let mut seen: HashMap<&str, usize> = HashMap::default();
            paths
                .map(|path| {
                    let n = seen.entry(path).or_default();
                    *n += 1;
                    *n - 1
                })
                .collect()
        }
        DigestPrep {
            candidates,
            private_keys,
            def_ordinals: ordinals(g.env.defs()[before.defs..].iter().map(|d| &**d.path())),
            data_ordinals: ordinals(g.env.datas()[before.datas..].iter().map(|d| &**d.path())),
        }
    }

    /// Writes a unit's entry, or (with `digest`) the stream its interface
    /// digest is the hash of: the same writes, so a part added to entries
    /// is in the digest unless it is one of the named exclusions, each an
    /// `if !digest` here or in [`Out`]'s positions.
    #[allow(clippy::too_many_arguments)]
    fn encode_pass(
        &self,
        unit: &UnitOut,
        before: &Before,
        writes: &WriteSet<'_>,
        names: &NamesOut,
        pre: &PreOut,
        warnings: &[Diagnostic],
        pass: Option<DigestPass>,
    ) -> Result<Parts, String> {
        let digest = pass.is_some();
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);
        let own_defs = OwnDefs {
            base: before.defs,
            apart: unit.apart.clone(),
        };
        let defs = own_defs.ids(g);
        let datas = before.datas..g.env.data_count();
        for id in defs.clone() {
            let def = g.def(id);
            // Never a whole entry for a namespace with a theorem of its own
            // whose proof hasn't been checked: only an interface entry,
            // which no store keeps.
            if def.unproved() && !unit.interface {
                return Err(format!(
                    "`{}` is a theorem whose proof hasn't been checked",
                    def.path()
                ));
            }
            let core_primitive = g.env.builtins().primitive(id).is_some();
            let float_primitive = g.env.builtins().float_primitive(id).is_some();
            // The body itself is written, so a stated theorem, whose proof
            // isn't here, is refused too: not `Def::defined`.
            if def.state() != State::Final
                || (def.body().is_none() && !def.unproved() && !core_primitive && !float_primitive)
            {
                return Err(format!("`{}` isn't admitted with a body", def.path()));
            }
            if def.export() || !def.validators().is_empty() {
                return Err(format!("`{}` is exported", def.path()));
            }
            // Each kind of primitive only where elaborating admits it, so
            // replay can admit it by the same rule (`submit`).
            if (core_primitive && !unit.core) || (float_primitive && (unit.core || !unit.library)) {
                return Err(format!("`{}` is a primitive", def.path()));
            }
            // Replay declares it again under its module.
            module_of(def.name(), def.path()).map_err(|Bad(why)| why)?;
        }
        for d in datas.clone().map(DataId) {
            let data = g.data(d);
            if data.state() != State::Final || !data.validators().is_empty() {
                return Err(format!("`{}` isn't admitted plainly", data.path()));
            }
            module_of(data.name(), data.path()).map_err(|Bad(why)| why)?;
        }
        // The built-ins the file binds: only library ones, which are just
        // registry entries (a core built-in may also tell the evaluator
        // about a native, which replay couldn't take back). The core binds
        // its own: a refused replay of it starts the session again
        // (`core_entry`).
        let mut bound = bound_builtins(g, before.defs, before.datas);
        for (kind, at, _) in &mut bound {
            if *kind == 0 {
                *at = own_defs.before(DefId(before.defs + *at));
            }
        }
        for &(_, _, b) in &bound {
            if !unit.core
                && (b.home() != Home::Library || Native::ALL.iter().any(|n| n.builtin() == b))
            {
                return Err(format!("`{}` is a core built-in", b.name()));
            }
        }
        let tests = self.tables.tests.since(before.tables.tests());
        if tests.iter().any(|t| t.library) || (unit.library && !tests.is_empty()) {
            return Err("a library test was kept".to_string());
        }

        self.session.paths.borrow_mut().sync(g.env);
        let paths = self.session.paths.borrow();
        // Each `unfolding` entry is written as a reference term. The term
        // writer knows a term by its address, so these live as long as the
        // encoding: a temporary would share its address with the next.
        let unfolding_refs: Vec<Box<[Term]>> = g.env.defs()[before.defs..]
            .iter()
            .map(|def| def.unfolding().iter().map(|&id| Term::Def(id)).collect())
            .collect();
        let mut e = Encoding {
            out: Out {
                g,
                own: own_defs.clone(),
                base_datas: before.datas,
                ext_defs: HashMap::default(),
                ext_datas: HashMap::default(),
                deps: Vec::new(),
                paths,
                names: unit.file_names.clone(),
                files: Vec::new(),
                file_ids: HashMap::default(),
                problem: None,
                digest,
                span_bytes: 0,
                stage: pass.map(|pass| match pass {
                    DigestPass::Record(prep) => Stage {
                        prep,
                        context: Context::Root,
                        recording: Some(Recording::default()),
                        seen: HashSet::default(),
                        plan: None,
                    },
                    DigestPass::Final(prep, plan) => Stage {
                        prep,
                        context: Context::Root,
                        recording: None,
                        seen: HashSet::default(),
                        plan: Some(plan),
                    },
                }),
                origin: unit.record.as_ref().map(|r| r.origin),
                foreign_spans: unit.record.is_some(),
                marked_after_statements: false,
            },
            // By content: the digest mustn't depend on which terms happen
            // to share memory.
            terms: if digest {
                TermWriter::by_content()
            } else {
                TermWriter::default()
            },
            w: Writer::default(),
        };

        // What a namespace's replay reads before the rest (empty for a
        // library file): the library it needs, the files it included, and
        // the names it declared before the library files loaded.
        e.w.usize(pre.needs_files.len());
        for path in &pre.needs_files {
            e.str(path);
        }
        e.w.usize(pre.dots.len());
        for field in &pre.dots {
            e.str(field);
        }
        e.w.usize(pre.equations.len());
        for key in &pre.equations {
            e.str(key);
        }
        // Not in the digest: each dependant compares the library files in
        // its reach itself, and what an `include` read is in the terms.
        if !digest {
            e.w.usize(pre.library.len());
            for (path, key) in &pre.library {
                e.str(path);
                e.w.raw(key);
            }
            e.w.usize(pre.includes.len());
            for (path, hash) in &pre.includes {
                e.str(path);
                e.w.raw(hash);
            }
            e.w.usize(pre.questions.len());
            for (question, answer) in &pre.questions {
                let (tag, text) = question.parts();
                e.w.u8(tag);
                e.str(text);
                e.w.raw(answer);
            }
        }
        let early: Vec<&(String, bool)> = (names.early.iter())
            .filter(|(k, _)| e.keeps_key(k))
            .collect();
        e.w.usize(early.len());
        for (k, follower) in early.iter().copied() {
            let Some((_, span)) = self.scope.stored(k) else {
                return Err(format!("`{k}` was declared and is gone"));
            };
            e.str(k);
            e.span(*span);
            e.w.bool(*follower);
        }
        // The warnings, in the order they are reported: here, so that a
        // plain `check` can report a namespace it doesn't load from its
        // head alone (SW-1193). The unit's own messages: not in the digest
        // (`warnings` is empty then).
        let warnings_at = e.w.bytes.len();
        e.w.usize(warnings.len());
        for d in warnings {
            if !matches!(d.severity, Severity::Warning | Severity::Hint) {
                return Err("an error".to_string());
            }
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
            // None is written as an empty one.
            e.str(d.replacement_data().unwrap_or_default());
        }
        let warnings_bytes = e.w.bytes.len() - warnings_at;
        let pre_bytes = std::mem::take(&mut e.w.bytes);

        // The kernel's declarations. In the digest's final pass, without
        // the proof-private helpers, and the plain theorems last, by path
        // (interface-digest-cache.md C.2 rule 4).
        let plan = (e.out.stage.as_ref()).and_then(|s| s.plan.clone());
        let order: Vec<DefId> = match &plan {
            Some(plan) => plan.order.clone(),
            None => defs.clone().collect(),
        };
        // The theorems whose proofs go in part B, after everything else;
        // in an interface entry, those whose proofs weren't checked, and
        // part B is empty (a proof checked in an interface pass stays in
        // part A, so that no load makes it a stated theorem as proved).
        let left_out = if digest {
            HashSet::default()
        } else if unit.interface {
            (defs.clone()).filter(|&id| g.def(id).unproved()).collect()
        } else {
            stated_on_load(g, before.defs)
        };
        e.w.usize(order.len());
        for id in order {
            let def = g.def(id);
            e.enter(if e.candidate(id) {
                Context::Own(id)
            } else {
                Context::Root
            });
            e.str(def.name());
            e.str(def.path());
            e.w.bool(def.theorem());
            e.w.bool(def.instance());
            e.w.bool(def.fold());
            // Opacity, and the `unfolding` list as written, each name as a
            // reference (docs/proposals/opaque-definitions.md §6.4).
            e.w.bool(def.opaque());
            e.w.bool(def.tailrec());
            // A primitive (the core's, or a float one in a library file):
            // no body and no group; replay admits it as elaborating does
            // (`partial::define_primitive`, `float::define_primitive`).
            let primitive = g.env.builtins().primitive(id).is_some()
                || g.env.builtins().float_primitive(id).is_some();
            e.w.bool(primitive);
            let refs = &unfolding_refs[id.0 - before.defs];
            e.w.usize(refs.len());
            for reference in refs.iter() {
                e.term(reference);
            }
            e.span(def.span());
            e.term(def.ty());
            // A sealed theorem's proof is never read by another unit
            // (docs/core.md, opaque definitions, rule 6): not in the digest,
            // exactly when references to it hash as its statement alone.
            let sealed = digest && has_interface(g, id);
            if digest {
                e.w.bool(sealed);
            } else {
                e.w.bool(left_out.contains(&id));
            }
            if !sealed && !left_out.contains(&id) && !primitive {
                e.term(def.body().expect("checked above"));
            }
            // An unproved theorem has none, and is both sealed and left out;
            // nor has a primitive.
            let group: &[DefId] = match def.group() {
                Some(group) => group,
                None if def.unproved() || primitive => &[],
                None => unreachable!("a final definition has a group"),
            };
            if group.iter().any(|&m| !own_defs.holds(m)) {
                return Err(format!("`{}`'s group is older", def.path()));
            }
            if !digest {
                if !left_out.contains(&id) {
                    e.w.usize(group.len());
                    for &m in group.iter() {
                        e.w.usize(own_defs.before(m));
                    }
                }
            } else if !sealed {
                // By path, sorted (C.2 rule 2). A sealed theorem's group
                // only says what its proof was checked with; each member
                // the digest keeps lists it.
                let ordinal = |m: &DefId| {
                    let prep = &e.out.stage.as_ref().expect("digest mode").prep;
                    prep.def_ordinals[m.0 - before.defs]
                };
                let mut members: Vec<(&str, usize, DefId)> = group
                    .iter()
                    .map(|m| (&**g.def(*m).path(), ordinal(m), *m))
                    .collect();
                members.sort();
                e.w.usize(members.len());
                for (_, _, m) in members {
                    e.def(m);
                }
            }
            // What the runtimes run instead, for a definition with `decreasing`.
            e.w.bool(def.own_run_body().is_some());
            if let Some(run) = def.own_run_body() {
                e.term(run);
            }
            if digest {
                e.hash(def.path(), interface_hash(g, id));
            } else if def.unproved() {
                // No full hash: its proof isn't known (asking for one is
                // an internal error). Its admission records none.
                e.w.bool(false);
            } else {
                e.hash(def.path(), def_hash(g, id));
            }
            e.enter(Context::Root);
        }
        e.w.usize(datas.len());
        for d in datas.clone().map(DataId) {
            let data = g.data(d);
            e.str(data.name());
            e.str(data.path());
            e.w.usize(data.params().len());
            for (x, ty) in data.params() {
                e.str(x);
                e.term(ty);
            }
            e.w.usize(data.auto_params().len());
            for a in data.auto_params() {
                e.w.bool(*a);
            }
            e.w.usize(data.indices().len());
            for (x, ty) in data.indices() {
                e.str(x);
                e.term(ty);
            }
            codec::sort(&mut e.w, data.sort());
            e.w.usize(data.ctors().len());
            for ctor in data.ctors() {
                e.str(&ctor.name);
                e.w.usize(ctor.fields.len());
                for (x, ty) in &ctor.fields {
                    e.str(x);
                    e.term(ty);
                }
                e.w.usize(ctor.implicit.len());
                for i in &ctor.implicit {
                    e.w.bool(*i);
                }
                // What checking the fields found, which a trusted replay
                // installs as it is (stage 3, D1660).
                e.w.usize(ctor.field_sorts.len());
                for s in &ctor.field_sorts {
                    codec::sort(&mut e.w, *s);
                }
                e.w.usize(ctor.field_erased.len());
                for x in &ctor.field_erased {
                    e.w.bool(*x);
                }
                e.w.usize(ctor.result.len());
                for r in &ctor.result {
                    e.term(r);
                }
                e.w.bool(ctor.braced);
            }
            e.w.bool(data.record());
            // The elaborator's mark, which the kernel can't recompute
            // (interface dictionaries, D2502); `eta` itself is recomputed.
            e.w.bool(data.no_eta());
            e.w.usize(data.group().len());
            for m in data.group().iter() {
                if m.0 < before.datas {
                    return Err(format!("`{}`'s group is older", data.path()));
                }
                e.w.usize(m.0 - before.datas);
            }
            if data.defs_before() < before.defs || data.datas_before() < before.datas {
                return Err(format!("`{}` is declared before the file", data.path()));
            }
            // In the digest, counting only the definitions it keeps in
            // checking order (C.2 rule 3).
            e.w.usize(match &plan {
                Some(plan) => plan.ordered_before[data.defs_before() - before.defs],
                None => own_defs.before(DefId(data.defs_before())),
            });
            e.w.usize(data.datas_before() - before.datas);
            e.span(data.span());
            e.hash(data.path(), data_hash(g, d));
        }
        // The built-ins bound: replay binds them again the same way, and
        // checks it got these.
        e.w.usize(bound.len());
        for (kind, offset, b) in bound {
            e.w.u8(kind);
            e.w.usize(offset);
            e.str(b.name());
        }
        // The time functions asked for: replay needs them only in the
        // header's dependencies, where these references put them. Not in a
        // namespace's digest: its proofs ask for some, which an interface
        // pass doesn't check and no namespace above can see.
        let times = match digest && !unit.library {
            true => &[][..],
            false => &unit.times[..],
        };
        e.w.usize(times.len());
        for &time in times {
            e.def(time);
        }

        // The names: those that changed, then the new ones in the order
        // they were declared (what the early ones finally name), then the
        // members marked.
        let entry = |k: &str| {
            self.scope
                .stored(k)
                .copied()
                .ok_or_else(|| format!("`{k}` was declared and is gone"))
        };
        let changed: Vec<&String> = (names.changed.iter()).filter(|k| e.keeps_key(k)).collect();
        e.w.usize(changed.len());
        for k in changed {
            let (global, span) = entry(k)?;
            e.str(k);
            e.global(self, global);
            e.span(span);
        }
        let late: Vec<&(String, bool)> = (names.late.iter())
            .filter(|(k, _)| e.keeps_key(k))
            .collect();
        e.w.usize(late.len());
        for (k, follower) in late {
            let (global, span) = entry(k)?;
            e.str(k);
            e.global(self, global);
            e.span(span);
            e.w.bool(*follower);
        }
        for (k, _) in early {
            let (global, _) = entry(k)?;
            e.global(self, global);
        }
        e.w.usize(names.members.len());
        for k in &names.members {
            e.str(k);
        }

        // The elaborator's tables, and the part the format puts between
        // them.
        self.tables
            .encode_since(&before.tables, &writes.tables, &mut e, |e| {
                self.encode_extensions(e, unit)
            })?;

        // What code navigation recorded in the unit's files: positions in
        // them, read from the unit's own entry; not in the digest.
        let own = |file: &FileId| unit.own_files.contains(file);
        let (nav_at, positions) = (e.w.bytes.len(), e.out.span_bytes);
        match (&self.present.nav, before.nav) {
            _ if digest => {}
            (Some(nav), Some((locals, binders, outline, params, named))) => {
                let nav = nav.borrow();
                if !nav.pending.is_empty() || nav.outline.len() != outline {
                    return Err("navigation left something unfinished".to_string());
                }
                e.w.bool(true);
                // The references, then the operations' functions: both
                // are kept as the references are.
                for logged in [&nav.refs, &nav.operators] {
                    let mut refs: Vec<(&Span, &Noted)> =
                        logged.iter().filter(|(at, _)| own(&at.file)).collect();
                    refs.sort_by_key(|(at, _)| (at.file.index(), at.start, at.end));
                    e.w.usize(refs.len());
                    let mut prev = 0;
                    for (at, noted) in refs {
                        e.span_after(*at, &mut prev);
                        e.str(&noted.key);
                        // A target in another unit's file is kept by the name
                        // of its declaration, where it is found when the entry
                        // is replayed (§4.3).
                        let by_name = !own(&noted.target.file)
                            && self.scope.get(&noted.key).map(|(_, s)| s) == Some(noted.target);
                        e.w.bool(by_name);
                        if !by_name {
                            e.span_after(noted.target, &mut at.start.clone());
                        }
                        e.global(self, noted.global);
                        e.w.bool(noted.dot.is_some());
                        if let Some(dot) = &noted.dot {
                            e.str(dot);
                        }
                    }
                }
                let mut exprs: Vec<(&Span, &String)> = nav
                    .expr_types
                    .iter()
                    .filter(|(at, _)| own(&at.file))
                    .collect();
                exprs.sort_by_key(|(at, _)| (at.file.index(), at.start, at.end));
                e.w.usize(exprs.len());
                let mut prev = 0;
                for (at, ty) in exprs {
                    e.span_after(*at, &mut prev);
                    e.str(ty);
                }
                let mut exprs: Vec<(&Span, &String)> = nav
                    .expr_unfolded
                    .iter()
                    .filter(|(at, _)| own(&at.file))
                    .collect();
                exprs.sort_by_key(|(at, _)| (at.file.index(), at.start, at.end));
                e.w.usize(exprs.len());
                let mut prev = 0;
                for (at, ty) in exprs {
                    e.span_after(*at, &mut prev);
                    e.str(ty);
                }
                let mut used: Vec<(&Span, &String)> = nav
                    .call_defaults
                    .iter()
                    .filter(|(at, _)| own(&at.file))
                    .collect();
                used.sort_by_key(|(at, _)| (at.file.index(), at.start, at.end));
                e.w.usize(used.len());
                let mut prev = 0;
                for (at, text) in used {
                    e.span_after(*at, &mut prev);
                    e.str(text);
                }
                let mut sources: Vec<Span> = (nav.read_as_lists.iter())
                    .map(|(at, ())| *at)
                    .filter(|at| own(&at.file))
                    .collect();
                sources.sort_by_key(|at| (at.file.index(), at.start, at.end));
                e.w.usize(sources.len());
                let mut prev = 0;
                for at in sources {
                    e.span_after(at, &mut prev);
                }
                let mut types: Vec<(&(FileId, u32, u32), &LocalType)> = nav
                    .local_types
                    .iter()
                    .filter(|((file, _, _), _)| own(file))
                    .collect();
                types.sort_by_key(|((file, at, end), _)| (file.index(), *at, *end));
                e.w.usize(types.len());
                let mut prev = 0;
                for ((file, at, end), ty) in types {
                    e.span_after(Span::new(*file, *at, *end), &mut prev);
                    e.str(&ty.text);
                    // One more than the number, 0 for none.
                    e.w.uint(ty.cases.map_or(0, |n| u64::from(n) + 1));
                }
                let mut types: Vec<(&(FileId, u32, u32), &String)> = nav
                    .local_unfolded
                    .iter()
                    .filter(|((file, _, _), _)| own(file))
                    .collect();
                types.sort_by_key(|((file, at, end), _)| (file.index(), *at, *end));
                e.w.usize(types.len());
                let mut prev = 0;
                for ((file, at, end), ty) in types {
                    e.span_after(Span::new(*file, *at, *end), &mut prev);
                    e.str(ty);
                }
                for uses in [&nav.locals[locals..], &nav.binders[binders..]] {
                    e.w.usize(uses.len());
                    let mut prev = 0;
                    for u in uses {
                        e.span_after(u.span, &mut prev);
                        e.str(&u.name);
                        e.span_after(u.binder, &mut u.span.start.clone());
                    }
                }
                // A library file's parameters and named arguments, which
                // link the second to the first in the index, are not found
                // again when it loads from the entry (it isn't walked).
                let (params, named): (Vec<&ParamBinder>, Vec<&NamedUse>) = if unit.library {
                    (
                        (nav.params[params..].iter())
                            .filter(|p| own(&p.owner.file))
                            .collect(),
                        (nav.named[named..].iter())
                            .filter(|u| own(&u.span.file))
                            .collect(),
                    )
                } else {
                    (Vec::new(), Vec::new())
                };
                e.w.usize(params.len());
                let mut prev = 0;
                for p in &params {
                    e.span_after(p.owner, &mut prev);
                    e.str(&p.name);
                    e.span_after(p.binder, &mut p.owner.start.clone());
                }
                e.w.usize(named.len());
                let mut prev = 0;
                for u in &named {
                    e.span_after(u.span, &mut prev);
                    e.str(&u.name);
                    for at in u.head {
                        e.span_after(at, &mut u.span.start.clone());
                    }
                }
                // A namespace's are found again by walking its syntax.
                let mut fields: Vec<(&(Span, String), &Span)> = nav
                    .field_spans
                    .iter()
                    .filter(|((at, _), _)| unit.library && own(&at.file))
                    .collect();
                fields.sort_by_key(|((at, name), _)| {
                    (at.file.index(), at.start, at.end, name.as_str())
                });
                e.w.usize(fields.len());
                let mut prev = 0;
                for ((at, name), span) in fields {
                    e.span_after(*at, &mut prev);
                    e.str(name);
                    e.span_after(*span, &mut at.start.clone());
                }
            }
            (None, None) => e.w.bool(false),
            _ => return Err("navigation was turned on while loading".to_string()),
        }
        let sizes = Sizes {
            positions,
            nav: e.w.bytes.len() - nav_at,
            warnings: warnings_bytes,
        };
        let node_count = e.terms.node_count();
        // Part B: the proofs left out above, in checking order, and the
        // nodes only they reach, which come after part A's because they
        // are written last.
        let proofs = (!digest).then(|| {
            let (node_bytes, rest) = (e.terms.nodes.bytes.len(), std::mem::take(&mut e.w.bytes));
            e.terms.start_part();
            let proved = |id: &DefId| left_out.contains(id) && !g.def(*id).unproved();
            for id in defs.clone().filter(proved) {
                let def = g.def(id);
                e.term(def.body().expect("checked above"));
                let group = def
                    .group()
                    .as_ref()
                    .expect("a final definition has a group");
                e.w.usize(group.len());
                for &m in group.iter() {
                    e.w.usize(own_defs.before(m));
                }
            }
            ProofPart {
                theorems: defs.clone().filter(proved).count(),
                node_count: e.terms.node_count() - node_count,
                nodes: e.terms.nodes.bytes.split_off(node_bytes),
                rest: std::mem::replace(&mut e.w.bytes, rest),
            }
        });
        if let Some(problem) = e.out.problem {
            return Err(problem);
        }
        Ok(Parts {
            strings: e.terms.strings,
            files: e.out.files,
            file_ids: e.out.file_ids,
            pre: pre_bytes,
            node_count,
            nodes: e.terms.nodes.bytes,
            rest: e.w.bytes,
            proofs,
            deps: e.out.deps,
            recording: e.out.stage.and_then(|s| s.recording),
            sizes,
        })
    }

    /// The extensions the namespace being written declares (a library file
    /// has none), sorted.
    fn own_extensions(&self, library: bool) -> Vec<(&String, &String)> {
        let own = self.current_namespace().filter(|_| !library);
        let mut extensions: Vec<(&String, &String)> = (self.scope.all_extended())
            .filter(|(_, _, ns)| own == Some(ns.as_str()))
            .map(|(k, target, _)| (k, target))
            .collect();
        extensions.sort();
        extensions
    }

    fn encode_extensions(&self, e: &mut Encoding, unit: &UnitOut) {
        let mut extensions = self.own_extensions(unit.library);
        if let Some(record) = &unit.record {
            extensions.retain(|(k, _)| !record.extensions_before.contains(*k));
        }
        e.w.usize(extensions.len());
        for (k, target) in extensions {
            e.str(k);
            e.str(target);
        }
    }
}

/// The whole entry: the header, the body and a checksum (§5.3).
fn seal(key: &Key, salt: [u8; 16], stamp: &Stamp, deps: &[Dep], body: &[u8]) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(MAGIC);
    w.raw(&FORMAT.to_le_bytes());
    w.raw(key);
    w.raw(&salt);
    w.str(&stamp.kernel);
    w.str(&stamp.compiler);
    w.raw(&stamp.interface);
    w.u8(u8::from(stamp.exact));
    w.raw(&stamp.digest);
    w.usize(deps.len());
    for (kind, path, hash) in deps {
        w.u8(*kind);
        w.str(path);
        w.raw(&hash.0);
    }
    w.blob(body);
    let sum = blake3::hash(&w.bytes);
    w.raw(sum.as_bytes());
    w.bytes
}

/// The header's stamp and dependencies and the body, if `bytes` is a whole
/// entry for `key` written with `salt`. Whether the stamp lets it be used is
/// [`Elaborator::usable`]'s question.
fn open<'a>(bytes: &'a [u8], key: &Key, salt: [u8; 16]) -> Read<(Stamp, Vec<Dep>, &'a [u8])> {
    if bytes.len() < 32 {
        return bad("too short");
    }
    let (content, sum) = bytes.split_at(bytes.len() - 32);
    if blake3::hash(content).as_bytes() != sum {
        return bad("the checksum doesn't match");
    }
    let mut r = Reader::new(content);
    if r.raw(MAGIC.len())? != MAGIC {
        return bad("not an entry");
    }
    if r.array::<4>()? != FORMAT.to_le_bytes() {
        return bad("another format");
    }
    if &r.array::<32>()? != key {
        return bad("another key");
    }
    if r.array::<16>()? != salt {
        return bad("another cache's entry");
    }
    let stamp = Stamp {
        kernel: r.string()?,
        compiler: r.string()?,
        interface: r.array::<32>()?,
        exact: match r.u8()? {
            0 => false,
            1 => true,
            _ => return bad("a stamp that is neither exact nor carried over"),
        },
        digest: r.array::<32>()?,
    };
    let n = r.count(34)?;
    let mut deps = Vec::with_capacity(n);
    for _ in 0..n {
        let kind = r.u8()?;
        let path = r.string()?;
        deps.push((kind, path, ContentHash(r.array::<32>()?)));
    }
    let body = r.blob()?;
    if !r.done() {
        return bad("bytes after the body");
    }
    Ok((stamp, deps, body))
}

/// The library file a library entry's unit is for, as a path under `std/`:
/// `List/Sort.sw` for `std.List.Sort+nav+ty` (whatever modes it names).
/// `None` for a unit that isn't a library file's.
pub fn library_unit_path(unit: &str) -> Option<String> {
    let name = unit.strip_prefix("std.")?;
    let name = name.split('+').next().filter(|n| !n.is_empty())?;
    Some(format!("{}.sw", name.replace('.', "/")))
}

/// The entry `bytes` (a whole entry for `key`, sealed with `from`), sealed
/// again with the salt `to`, its stamp, dependencies and body unchanged.
/// `None` unless `bytes` is a whole entry for `key` written with `from`
/// (checksum included). It lets a store hand out entries it trusts as a
/// whole (the installed library cache, SW-2163) to a reader whose
/// directory has its own salt: the reader opens, stamps and replays the
/// result exactly as one it wrote itself.
///
/// The caller must already trust the source of `bytes` as it trusts the
/// binary itself: this makes any well-formed entry admissible.
#[doc(hidden)]
pub fn reseal(bytes: &[u8], key: &Key, from: [u8; 16], to: [u8; 16]) -> Option<Vec<u8>> {
    rekey(bytes, (key, from), (key, to))
}

/// [`reseal`] under another key as well: the entry `bytes`, whole and written
/// with the key and salt `from`, as the one for `to`. For the tests' caches
/// only, whose keys differ in the session's stack and nothing else. The
/// caller answers for the two sessions giving the same entry.
#[doc(hidden)]
pub fn rekey(bytes: &[u8], from: (&Key, [u8; 16]), to: (&Key, [u8; 16])) -> Option<Vec<u8>> {
    let (stamp, deps, body) = open(bytes, from.0, from.1).ok()?;
    Some(seal(to.0, to.1, &stamp, &deps, body))
}

// ---- Reading --------------------------------------------------------------

/// How an entry's references are read back in this session.
struct In {
    base_defs: usize,
    base_datas: usize,
    n_defs: usize,
    n_datas: usize,
    ext_defs: Vec<DefId>,
    ext_datas: Vec<DataId>,
    files: Vec<FileId>,
    /// For a proof or definition record: the component's file and where
    /// its text starts now; positions are read from there ([`Out::origin`]).
    origin: Option<(FileId, u32)>,
}

impl In {
    /// A proof record's position, `start` from the origin.
    fn at_origin(file: FileId, origin: u32, start: u64, len: u32) -> Read<Span> {
        let start = u32::try_from(start)
            .ok()
            .and_then(|s| s.checked_add(origin));
        match start.and_then(|s| Some((s, s.checked_add(len)?))) {
            Some((start, end)) => Ok(Span::new(file, start, end)),
            None => bad("a span out of range"),
        }
    }

    /// A record's position in another file (tag 1), whose start is written
    /// whole; `None` for a position from the record's start (tag 0).
    fn foreign_span(&self, r: &mut Reader, tag: u64) -> Read<Option<Span>> {
        if tag & 1 == 0 {
            return Ok(None);
        }
        let Some(&file) = self.files.get((tag >> 1) as usize) else {
            return bad("a file out of range");
        };
        let start = r.u32()?;
        let len = r.u32()?;
        let Some(end) = start.checked_add(len) else {
            return bad("a span out of range");
        };
        Ok(Some(Span::new(file, start, end)))
    }
}

impl ReadRefs for In {
    fn def(&self, r: &mut Reader) -> Read<DefId> {
        let v = r.usize()?;
        let i = v >> 1;
        if v & 1 == 0 {
            if i >= self.n_defs {
                return bad("a definition out of range");
            }
            return Ok(DefId(self.base_defs + i));
        }
        self.ext_defs
            .get(i)
            .copied()
            .ok_or_else(|| Bad("a dependency out of range".to_string()))
    }

    fn data(&self, r: &mut Reader) -> Read<DataId> {
        let v = r.usize()?;
        let i = v >> 1;
        if v & 1 == 0 {
            if i >= self.n_datas {
                return bad("a data type out of range");
            }
            return Ok(DataId(self.base_datas + i));
        }
        self.ext_datas
            .get(i)
            .copied()
            .ok_or_else(|| Bad("a dependency out of range".to_string()))
    }

    fn span(&self, r: &mut Reader) -> Read<Span> {
        if let Some((file, origin)) = self.origin {
            let tag = r.uint()?;
            if let Some(span) = self.foreign_span(r, tag)? {
                return Ok(span);
            }
            return In::at_origin(file, origin, tag >> 1, r.u32()?);
        }
        let Some(&file) = self.files.get(r.usize()?) else {
            return bad("a file out of range");
        };
        let start = r.u32()?;
        let len = r.u32()?;
        let Some(end) = start.checked_add(len) else {
            return bad("a span out of range");
        };
        Ok(Span::new(file, start, end))
    }

    fn span_after(&self, r: &mut Reader, prev: &mut u32) -> Read<Span> {
        if let Some((file, origin)) = self.origin {
            let tag = r.uint()?;
            if let Some(span) = self.foreign_span(r, tag)? {
                // `prev` stays the last position in the record's text.
                return Ok(span);
            }
            let start = i64::from(*prev) + codec::unzigzag(tag >> 1);
            let Ok(start) = u32::try_from(start) else {
                return bad("a span out of range");
            };
            *prev = start;
            return In::at_origin(file, origin, u64::from(start), r.u32()?);
        }
        let Some(&file) = self.files.get(r.usize()?) else {
            return bad("a file out of range");
        };
        let start = i64::from(*prev) + codec::unzigzag(r.uint()?);
        let len = r.u32()?;
        let Some(start) = u32::try_from(start).ok() else {
            return bad("a span out of range");
        };
        let Some(end) = start.checked_add(len) else {
            return bad("a span out of range");
        };
        *prev = start;
        Ok(Span::new(file, start, end))
    }
}

/// A definition, read.
struct DefEntry {
    name: Name,
    path: Name,
    theorem: bool,
    instance: bool,
    fold: bool,
    opaque: bool,
    tailrec: bool,
    /// A primitive, named by `name`: one of the core's
    /// (`partial::Primitive`) in the core's entry, a float one
    /// (`float::FloatOp`) in a library file's. No body and no group.
    primitive: bool,
    /// Its `unfolding` list as written.
    unfolding: Vec<DefId>,
    span: Span,
    ty: Term,
    /// `None` for a theorem whose proof is in part B, read without it: a
    /// stated theorem, in no group.
    body: Option<Term>,
    group: Vec<usize>,
    run_body: Option<Term>,
    /// Its content hash when the entry was written.
    hash: Option<ContentHash>,
}

/// A constructor, read.
struct CtorEntry {
    name: Name,
    fields: Vec<(Name, Term)>,
    field_sorts: Vec<Sort>,
    field_erased: Vec<bool>,
    implicit: Vec<bool>,
    result: Vec<Term>,
    braced: bool,
}

/// A data type, read.
struct DataEntry {
    name: Name,
    path: Name,
    params: Vec<(Name, Term)>,
    auto_params: Vec<bool>,
    indices: Vec<(Name, Term)>,
    sort: Sort,
    ctors: Vec<CtorEntry>,
    record: bool,
    no_eta: bool,
    group: Vec<usize>,
    defs_before: usize,
    datas_before: usize,
    span: Span,
    /// Its content hash when the entry was written.
    hash: Option<ContentHash>,
}

/// A global, read: an ability by its operations' data type, which is
/// found once the abilities are replayed.
#[derive(Clone, Copy)]
enum GlobalEntry {
    Plain(Global),
    Ability(DataId),
    Op(DataId, usize),
}

/// Everything an entry holds besides the kernel's declarations.
#[derive(Default)]
struct Rest {
    changed: Vec<(String, GlobalEntry, Span)>,
    new: Vec<(String, GlobalEntry, Span, bool)>,
    /// What each name declared before the library files loaded names
    /// ([`Pre::early`]), in the same order.
    early: Vec<GlobalEntry>,
    members: Vec<String>,
    /// What `state::Tables` holds.
    tables: state::TablesDelta,
    /// Extensions, and the keys they stand for.
    extensions: Vec<(String, String)>,
    nav: Option<NavEntry>,
}

/// Where a reference leads: a span, or the declaration with that key.
enum Target {
    Span(Span),
    Key,
}

struct NavEntry {
    refs: Vec<(Span, String, Target, GlobalEntry, Option<String>)>,
    /// The functions operations were elaborated to, kept as `refs` are.
    operators: Vec<(Span, String, Target, GlobalEntry, Option<String>)>,
    exprs: Vec<(Span, String)>,
    expr_unfolded: Vec<(Span, String)>,
    call_defaults: Vec<(Span, String)>,
    read_as_lists: Vec<Span>,
    local_types: Vec<(Span, LocalType)>,
    local_unfolded: Vec<(Span, String)>,
    locals: Vec<(Span, String, Span)>,
    binders: Vec<(Span, String, Span)>,
    params: Vec<ParamBinder>,
    named: Vec<NamedUse>,
    fields: Vec<(Span, String, Span)>,
}

/// An entry's body being read.
pub(crate) struct Body<'a> {
    r: Reader<'a>,
    terms: Terms,
    refs: In,
}

impl Body<'_> {
    /// A declaration's content hash, if it was written with one.
    fn hash(&mut self) -> Read<Option<ContentHash>> {
        Ok(if self.r.bool()? {
            Some(ContentHash(self.r.array::<32>()?))
        } else {
            None
        })
    }

    pub(crate) fn str(&mut self) -> Read<Name> {
        self.terms.name(&mut self.r)
    }

    pub(crate) fn string(&mut self) -> Read<String> {
        Ok(self.str()?.to_string())
    }

    pub(crate) fn term(&mut self) -> Read<Term> {
        self.terms.term(&mut self.r)
    }

    /// A test's probe, `depth` `&&`s down.
    pub(crate) fn probe(&mut self, depth: usize) -> Read<crate::Probe> {
        if depth > 64 {
            return bad("a probe nested too deep".to_string());
        }
        let span = self.span()?;
        let truth = if self.r.bool()? {
            Some(self.term()?)
        } else {
            None
        };
        let whole = self.r.bool()?;
        let kind = match self.r.u8()? {
            0 => crate::ProbeKind::Other,
            1 => {
                let op = self.string()?;
                let Some(op) = TEST_OPS.iter().find(|o| **o == op) else {
                    return bad(format!("no operator `{op}`"));
                };
                crate::ProbeKind::Compare {
                    op,
                    left: self.term()?,
                    right: self.term()?,
                }
            }
            2 => crate::ProbeKind::And(
                Box::new(self.probe(depth + 1)?),
                Box::new(self.probe(depth + 1)?),
            ),
            3 => {
                let term = self.term()?;
                let marker = self.data()?;
                let count = self.r.usize()?;
                let mut arms = Vec::new();
                for _ in 0..count.min(1 << 16) {
                    let op = self.string()?;
                    let Some(op) = TEST_OPS.iter().find(|o| **o == op) else {
                        return bad(format!("no operator `{op}`"));
                    };
                    arms.push((*op, self.span()?));
                }
                crate::ProbeKind::Arms { term, marker, arms }
            }
            _ => return bad("an unknown kind of probe".to_string()),
        };
        Ok(crate::Probe {
            span,
            truth,
            whole,
            kind,
        })
    }

    pub(crate) fn def(&mut self) -> Read<DefId> {
        self.refs.def(&mut self.r)
    }

    pub(crate) fn data(&mut self) -> Read<DataId> {
        self.refs.data(&mut self.r)
    }

    pub(crate) fn span(&mut self) -> Read<Span> {
        self.refs.span(&mut self.r)
    }

    fn span_after(&mut self, prev: &mut u32) -> Read<Span> {
        self.refs.span_after(&mut self.r, prev)
    }

    pub(crate) fn count(&mut self) -> Read<usize> {
        self.r.count(1)
    }

    fn global(&mut self, files: usize) -> Read<GlobalEntry> {
        Ok(match self.r.u8()? {
            0 => GlobalEntry::Plain(Global::Def(self.def()?)),
            1 => GlobalEntry::Plain(Global::Data(self.data()?)),
            2 => GlobalEntry::Plain(Global::Ctor(self.data()?, self.r.usize()?)),
            3 => GlobalEntry::Ability(self.data()?),
            4 => GlobalEntry::Op(self.data()?, self.r.usize()?),
            5 => {
                let f = self.r.usize()?;
                if f >= files {
                    return bad("a library file out of range");
                }
                let Ok(name) = u32::try_from(self.r.usize()?) else {
                    return bad("a library name out of range");
                };
                let at = crate::library::PendingAt { file: f, name };
                GlobalEntry::Plain(Global::Pending(at, pending_kind(self.r.u8()?)?))
            }
            _ => return bad("an unknown kind of name"),
        })
    }

    fn named_terms(&mut self) -> Read<Vec<(Name, Term)>> {
        let n = self.count()?;
        (0..n).map(|_| Ok((self.str()?, self.term()?))).collect()
    }

    fn bools(&mut self) -> Read<Vec<bool>> {
        let n = self.count()?;
        (0..n).map(|_| self.r.bool()).collect()
    }

    fn offsets(&mut self, below: usize) -> Read<Vec<usize>> {
        let n = self.count()?;
        (0..n)
            .map(|_| {
                let i = self.r.usize()?;
                if i < below {
                    Ok(i)
                } else {
                    bad("a group member out of range")
                }
            })
            .collect()
    }
}

/// What a namespace's replay reads before the rest of its entry (empty for
/// a library file): see [`PreOut`].
#[derive(Default)]
struct Pre {
    needs: Needs,
    library: Vec<(usize, Key)>,
    includes: Vec<(String, Key)>,
    questions: Vec<(Question, Key)>,
    early: Vec<(String, Span, bool)>,
    warnings: Vec<Diagnostic>,
}

impl Pre {
    fn is_empty(&self) -> bool {
        self.needs.files.is_empty()
            && self.needs.dots.is_empty()
            && self.needs.equations.is_empty()
            && self.library.is_empty()
            && self.includes.is_empty()
            && self.questions.is_empty()
            && self.early.is_empty()
            && self.warnings.is_empty()
    }
}

/// An entry's body up to its terms: its strings, its files, and what a
/// namespace's replay reads first; the reader is at the terms.
struct Head<'a> {
    r: Reader<'a>,
    strings: Vec<Name>,
    files: Vec<FileId>,
    /// The files outside the unit's own it holds positions in, with what
    /// each was ([`Elaborator::foreign_file_hash`]).
    foreign: Vec<(FileId, Key)>,
    pre: Pre,
    /// A definition record's (`def_record`): its file and where its text
    /// starts now, from which its positions are read ([`In::origin`]).
    origin: Option<(FileId, u32)>,
}

/// Everything an entry holds, read and checked.
struct Decoded {
    defs: Vec<DefEntry>,
    datas: Vec<DataEntry>,
    bound: Vec<(u8, usize, Builtin)>,
    /// The time functions the unit asked for (`Elaborator::times_asked`).
    times: Vec<DefId>,
    rest: Rest,
}

/// An import item a record's component reached, named by what it is and
/// not by where it is written: a line added above the imports must not
/// move it.
pub(crate) struct ImportMark {
    file: String,
    qualifier: bool,
    local: String,
    key: String,
}

impl Elaborator {
    /// Writes the import items among `spans` that the module's files
    /// register, as [`ImportMark`]s.
    pub(crate) fn write_import_marks(&self, w: &mut Writer, spans: &HashSet<Span>) {
        let files = &self.unit.module.files;
        let mut marks: Vec<(&str, bool, String, String)> = Vec::new();
        for span in spans {
            let Some(f) = files.iter().position(|f| f.id == Some(span.file)) else {
                continue;
            };
            if let Some((qualifier, local, key)) = self.scope.import_mark(f, *span) {
                marks.push((&files[f].name, qualifier, local, key));
            }
        }
        marks.sort();
        marks.dedup();
        w.usize(marks.len());
        for (file, qualifier, local, key) in marks {
            w.str(file);
            w.bool(qualifier);
            w.str(&local);
            w.str(&key);
        }
    }

    /// Reads what [`Self::write_import_marks`] wrote.
    pub(crate) fn read_import_marks(r: &mut Reader) -> Read<Vec<ImportMark>> {
        let mut marks = Vec::new();
        for _ in 0..r.count(4)? {
            marks.push(ImportMark {
                file: r.string()?,
                qualifier: r.bool()?,
                local: r.string()?,
                key: r.string()?,
            });
        }
        Ok(marks)
    }

    /// Notes each of `marks` that the module's files still have as reached.
    pub(crate) fn replay_import_marks(&self, marks: &[ImportMark]) {
        let files = &self.unit.module.files;
        for m in marks {
            let Some(f) = files.iter().position(|f| f.name == m.file) else {
                continue;
            };
            if let Some(span) = self.scope.import_at(f, m.qualifier, &m.local, &m.key) {
                self.scope.note_import_used(span);
            }
        }
    }
}

impl Elaborator {
    /// The files a library file's entry may refer to, by their names in
    /// entries.
    fn std_file_ids(&self) -> HashMap<String, FileId> {
        self.std_file_names()
            .into_iter()
            .map(|(id, name)| (name, id))
            .collect()
    }

    /// Reads an entry's body up to its terms. Changes nothing.
    fn read_head<'a>(&self, body: &'a [u8], file_ids: &HashMap<String, FileId>) -> Read<Head<'a>> {
        // None while the core replays: its entry names no library file.
        let index = self.library_index();
        let position =
            |path: &str| (index.as_ref()).and_then(|i| i.files.iter().position(|f| f.path == path));
        let mut r = Reader::new(body);
        let strings = Terms::read_strings(&mut r)?;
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
        let pre_bytes = r.blob()?;
        let mut body = Body {
            r: Reader::new(pre_bytes),
            terms: Terms {
                nodes: Vec::new(),
                strings,
            },
            refs: In {
                base_defs: 0,
                base_datas: 0,
                n_defs: 0,
                n_datas: 0,
                ext_defs: Vec::new(),
                ext_datas: Vec::new(),
                files,
                origin: None,
            },
        };
        let mut pre = Pre::default();
        let n = body.count()?;
        for _ in 0..n {
            let path = body.string()?;
            match position(&path) {
                Some(f) => {
                    pre.needs.files.insert(f);
                }
                None => return bad(format!("no library file `{path}`")),
            }
        }
        let n = body.count()?;
        for _ in 0..n {
            pre.needs.dots.insert(body.string()?);
        }
        let n = body.count()?;
        for _ in 0..n {
            pre.needs.equations.insert(body.string()?);
        }
        let n = body.count()?;
        for _ in 0..n {
            let path = body.string()?;
            match position(&path) {
                Some(f) => pre.library.push((f, body.r.array::<32>()?)),
                None => return bad(format!("no library file `{path}`")),
            }
        }
        let n = body.count()?;
        for _ in 0..n {
            pre.includes.push((body.string()?, body.r.array::<32>()?));
        }
        let n = body.count()?;
        for _ in 0..n {
            let tag = body.r.u8()?;
            let Some(question) = Question::from_parts(tag, body.string()?) else {
                return bad("an unknown question about the project's namespaces");
            };
            pre.questions.push((question, body.r.array::<32>()?));
        }
        let n = body.count()?;
        for _ in 0..n {
            pre.early
                .push((body.string()?, body.span()?, body.r.bool()?));
        }
        let n = body.count()?;
        for _ in 0..n {
            pre.warnings.push(read_warning(&mut body)?);
        }
        if !body.r.done() {
            return bad("bytes after what replay reads first");
        }
        Ok(Head {
            r,
            strings: body.terms.strings,
            files: body.refs.files,
            foreign,
            pre,
            origin: None,
        })
    }

    /// Makes the time functions (`f.time`, `crate::time`) among `deps` that
    /// aren't made yet and whose definitions are here, before an entry that
    /// depends on them is decoded. They are made on demand by the first unit
    /// that names them, so the unit that made one when the entry was written
    /// may not be loaded in this session; made here it has the hash the entry
    /// expects, or the entry misses as for any other dependency. Apart from
    /// any unit: the names they add are no namespace's, should the replay
    /// miss after this and the namespace be elaborated and written.
    fn make_time_dependencies(&mut self, deps: &[Dep]) {
        self.session.paths.borrow_mut().sync(&self.kernel.env);
        let missing: Vec<(DefId, bool)> = {
            let paths = self.session.paths.borrow();
            (deps.iter())
                .filter(|(kind, path, _)| *kind == 0 && !paths.has_def(path))
                .filter_map(|(_, path, _)| {
                    let (owner, failing) = crate::time::owner_path(path)?;
                    Some((DefId(paths.unique_def(owner)?), failing))
                })
                .collect()
        };
        if missing.is_empty() {
            return;
        }
        let outer = self.session.owners.enter_apart(self.ids());
        self.unit_changed();
        // An operation of its own, as `decode`: its steps aren't those of
        // the declaration an entry loads for. Outside any operation they
        // would be left in the budget, and `--timings` would add them to
        // each declaration after (SW-8951).
        let limits = self.options.limits.at_least_default_resources();
        let saved = self.kernel.machine.budget.start(limits);
        for (owner, failing) in missing {
            self.make_time_of(owner, failing);
        }
        self.kernel.machine.budget.restore(saved);
        self.session.owners.leave(self.ids(), outer);
        self.unit_changed();
    }

    /// Reads the rest of an entry, in this session: its dependencies must
    /// be here, with the hashes it was made with. Without `proofs`, part B
    /// is stepped over, and the theorems whose proofs it holds are read
    /// without them. Changes nothing.
    fn decode(
        &self,
        deps: &[Dep],
        head: Head,
        early: &[(String, Span, bool)],
        proofs: bool,
    ) -> Read<Decoded> {
        // No library while the core replays: then no name may be pending.
        let library_files = self.library_index().map_or(0, |i| i.files.len());
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);

        // The dependencies: each path names one final declaration, with the
        // interface hash it had when the entry was written.
        self.session.paths.borrow_mut().sync(g.env);
        let paths = self.session.paths.borrow();
        let mut ext_defs = vec![DefId(usize::MAX); deps.len()];
        let mut ext_datas = vec![DataId(usize::MAX); deps.len()];
        for (i, (kind, path, hash)) in deps.iter().enumerate() {
            let found = match kind {
                0 => paths.unique_def(path).map(DefId).map(|id| {
                    ext_defs[i] = id;
                    interface_hash(g, id)
                }),
                1 => paths.unique_data(path).map(DataId).map(|id| {
                    ext_datas[i] = id;
                    data_hash(g, id)
                }),
                _ => return bad("an unknown kind of dependency"),
            };
            if let Some(Err(why)) = found {
                return bad(hashing_stopped(path, why));
            }
            if found != Some(Ok(Some(*hash))) {
                return bad(format!("`{path}` isn't what the entry was made with"));
            }
        }

        // The counts of the entry's own declarations come after the terms,
        // which may refer to them: read the terms with room for any, and
        // check the references once the counts are known.
        let Head {
            mut r,
            strings,
            files,
            origin,
            ..
        } = head;
        let node_count = r.count(1)?;
        let mut body = Body {
            r,
            terms: Terms {
                nodes: Vec::new(),
                strings,
            },
            refs: In {
                base_defs: g.env.def_count(),
                base_datas: g.env.data_count(),
                n_defs: usize::MAX >> 2,
                n_datas: usize::MAX >> 2,
                ext_defs,
                ext_datas,
                files,
                origin,
            },
        };
        let Body { r, terms, refs } = &mut body;
        terms.read_nodes(r, refs, node_count)?;

        let n = body.count()?;
        let mut defs = Vec::with_capacity(n);
        for _ in 0..n {
            defs.push(DefEntry {
                name: body.str()?,
                path: body.str()?,
                theorem: body.r.bool()?,
                instance: body.r.bool()?,
                fold: body.r.bool()?,
                opaque: body.r.bool()?,
                tailrec: body.r.bool()?,
                primitive: body.r.bool()?,
                unfolding: {
                    let k = body.count()?;
                    let mut unfolding = Vec::with_capacity(k);
                    for _ in 0..k {
                        match body.term()? {
                            Term::Def(id) => unfolding.push(id),
                            _ => return bad("an `unfolding` entry that isn't a definition"),
                        }
                    }
                    unfolding
                },
                span: body.span()?,
                ty: body.term()?,
                body: None,
                group: Vec::new(),
                run_body: None,
                hash: None,
            });
            let def = defs.last_mut().expect("just pushed");
            // Left out to part B, or here with its group (a primitive has
            // neither body nor members).
            let left_out = body.r.bool()?;
            if left_out && def.primitive {
                return bad("a primitive left out to part B");
            }
            if !left_out {
                if !def.primitive {
                    def.body = Some(body.term()?);
                }
                def.group = body.offsets(n)?;
                if def.primitive && !def.group.is_empty() {
                    return bad("a primitive in a group");
                }
            }
            if body.r.bool()? {
                def.run_body = Some(body.term()?);
            }
            def.hash = body.hash()?;
        }
        // A time function is made once for its definition, by whichever
        // unit names it first, so a namespace's entry written where this one
        // wasn't made yet holds it. Admitting it beside the one made since would
        // give `f.time` two identities, and facts about one wouldn't apply
        // to the other: the unit is elaborated instead, and finds the one
        // that is here.
        if let Some(def) = defs
            .iter()
            .find(|def| crate::time::owner_path(&def.path).is_some() && paths.has_def(&def.path))
        {
            return bad(format!("`{}` is made already", def.path));
        }
        let n_defs = defs.len();
        let n = body.count()?;
        let mut datas = Vec::with_capacity(n);
        for _ in 0..n {
            let name = body.str()?;
            let path = body.str()?;
            let params = body.named_terms()?;
            let auto_params = body.bools()?;
            let indices = body.named_terms()?;
            let sort = codec::read_sort(&mut body.r)?;
            let k = body.count()?;
            let mut ctors = Vec::with_capacity(k);
            for _ in 0..k {
                let name = body.str()?;
                let fields = body.named_terms()?;
                let implicit = body.bools()?;
                let m = body.count()?;
                let field_sorts = (0..m)
                    .map(|_| codec::read_sort(&mut body.r))
                    .collect::<Read<_>>()?;
                let field_erased = body.bools()?;
                let m = body.count()?;
                let result = (0..m).map(|_| body.term()).collect::<Read<_>>()?;
                let braced = body.r.bool()?;
                ctors.push(CtorEntry {
                    name,
                    fields,
                    field_sorts,
                    field_erased,
                    implicit,
                    result,
                    braced,
                });
            }
            datas.push(DataEntry {
                name,
                path,
                params,
                auto_params,
                indices,
                sort,
                ctors,
                record: body.r.bool()?,
                no_eta: body.r.bool()?,
                group: body.offsets(n)?,
                defs_before: body.r.usize()?,
                datas_before: body.r.usize()?,
                span: body.span()?,
                hash: body.hash()?,
            });
        }
        let n_datas = datas.len();
        let n = body.count()?;
        let mut bound = Vec::with_capacity(n);
        for _ in 0..n {
            let kind = body.r.u8()?;
            let offset = body.r.usize()?;
            let name = body.str()?;
            let Some(b) = builtin_named(kind, &name) else {
                return bad(format!("no built-in `{name}`"));
            };
            if offset >= if kind == 0 { n_defs } else { n_datas } {
                return bad("a built-in bound to a declaration the entry doesn't have");
            }
            bound.push((kind, offset, b));
        }
        bound.sort();
        body.refs.n_defs = n_defs;
        body.refs.n_datas = n_datas;
        // The time functions it asked for, dependencies as checked above.
        let mut times = Vec::new();
        for _ in 0..body.count()? {
            times.push(body.def()?);
        }
        let mut rest = read_tables(&mut body, library_files, early.len())?;
        // Part B: the proofs of the theorems read without one above, in
        // their order, each with its group; their nodes come after part A's.
        let part_b = body.r.blob()?;
        if !body.r.done() {
            return bad("bytes after the tables");
        }
        if proofs {
            let mut r = Reader::new(part_b);
            let count = r.count(1)?;
            body.terms.read_nodes(&mut r, &body.refs, count)?;
            body.r = r;
            for def in defs.iter_mut().filter(|d| d.body.is_none() && !d.primitive) {
                def.body = Some(body.term()?);
                def.group = body.offsets(n_defs)?;
            }
            if !body.r.done() {
                return bad("bytes after the proofs");
            }
        }
        // Every reference the terms make to the entry's own declarations is
        // to one it has.
        let (base_defs, base_datas) = (body.refs.base_defs, body.refs.base_datas);
        for t in &body.terms.nodes {
            let mut ok = true;
            match t.as_ref() {
                Term::Def(id) => ok = id.0 < base_defs + n_defs,
                Term::Data(d, _) | Term::Ctor(d, _, _) | Term::Case(_, d, _) => {
                    ok = d.0 < base_datas + n_datas;
                }
                _ => {}
            }
            if !ok {
                return bad("a term refers to a declaration the entry doesn't have");
            }
        }
        // An entry read may hold more than this session records
        // (`fuller_nav_tags`), never less.
        match (&self.present.nav, &mut rest.nav) {
            (None, recorded) => *recorded = None,
            (Some(_), None) => return bad("navigation not recorded"),
            (Some(nav), Some(recorded)) if !nav.borrow().exprs => {
                recorded.exprs = Vec::new();
                recorded.expr_unfolded = Vec::new();
            }
            (Some(_), Some(_)) => {}
        }
        // Every ability a name refers to is one there will be.
        let abilities: HashSet<DataId> = self
            .tables
            .abilities
            .iter()
            .chain(&rest.tables.abilities)
            .map(|a| a.op_data)
            .collect();
        let globals = rest.changed.iter().map(|(_, g, _)| g);
        let globals = globals.chain(rest.new.iter().map(|(_, g, _, _)| g));
        let globals = globals.chain(&rest.early);
        let globals = globals.chain(
            rest.nav
                .iter()
                .flat_map(|n| n.refs.iter().chain(&n.operators).map(|r| &r.3)),
        );
        for g in globals {
            if let GlobalEntry::Ability(d) | GlobalEntry::Op(d, _) = g
                && !abilities.contains(d)
            {
                return bad("a name refers to an ability there isn't");
            }
        }
        // Every target kept by name is one there will be.
        if let Some(nav) = &rest.nav {
            let own: HashSet<&str> = rest
                .changed
                .iter()
                .map(|(k, _, _)| k.as_str())
                .chain(rest.new.iter().map(|(k, _, _, _)| k.as_str()))
                .chain(early.iter().map(|(k, _, _)| k.as_str()))
                .collect();
            for (_, key, target, _, _) in nav.refs.iter().chain(&nav.operators) {
                if matches!(target, Target::Key)
                    && !own.contains(key.as_str())
                    && self.scope.get(key).is_none()
                {
                    return bad(format!("no `{key}` to lead to"));
                }
            }
        }
        Ok(Decoded {
            defs,
            datas,
            bound,
            times,
            rest,
        })
    }

    /// Loads library file `f` from an entry. On any problem, nothing has
    /// changed, and the reason is returned.
    fn replay(&mut self, bytes: &[u8], key: &Key, salt: [u8; 16], hit: Hit) -> Read<()> {
        let (_, deps, body) = open(bytes, key, salt)?;
        let head = self.read_head(body, &self.std_file_ids())?;
        if !head.pre.is_empty() {
            return bad("a library file's entry with a namespace's parts");
        }
        self.make_time_dependencies(&deps);
        let d = self.decode(&deps, head, &[], self.loads_proofs(hit))?;
        if !d.rest.tables.tests.is_empty() {
            return bad("a library file's entry with tests");
        }
        self.admit_replayed(&d.defs, &d.datas, &d.bound, &d.rest.tables, true, hit)?;
        self.replay_tables(d.rest, &[]);
        Ok(())
    }

    /// Submits an entry's declarations to the kernel's trusted admission
    /// (`check::admit_trusted_*`), which installs them as they were checked
    /// when the entry was written, without checking them again (stage 3,
    /// D1660). This is the one place a replay reaches the kernel, and so the
    /// cache's side of its trust boundary.
    ///
    /// The declarations are made in their original order (a data group
    /// goes where its `defs_before` and `datas_before` say), and each group
    /// is defined as soon as everything it refers to is final, which is no
    /// later than the elaborator defined it. Each final declaration is
    /// bound as a built-in, if it is one, as elaborating binds it, and the
    /// built-ins bound must be the entry's `bound`: only a `library` file's
    /// declarations are bound, as only elaborating the library binds them,
    /// so a namespace's entry that says it binds any is refused before
    /// anything is admitted. If the kernel refuses anything (its structural
    /// checks: dependencies final, shapes right), or other built-ins are
    /// bound, what was added is removed and the file is elaborated instead.
    /// That is never expected (`Stats::refused`), unless the operation was
    /// cancelled meanwhile, which is not counted.
    ///
    /// A carried-over entry was encoded by another build, whose encoder may
    /// differ from this build's decoder in a way a forgotten `FORMAT` bump
    /// would hide. So its declarations are hashed as admitted and compared
    /// with the hashes the entry records, rather than the recorded hashes
    /// being taken as they are: a term decoded wrongly is refused
    /// (check-cache-across-updates.md §4.2, "the decode self-check").
    ///
    /// An entry to be checked again (`hit.recheck`: written by a build with
    /// another kernel side, or any entry with `check --recheck`) goes
    /// through the kernel's checking calls instead of the trusted
    /// admission, as elaborating submits declarations: types, bodies,
    /// termination, constructors, universes and positivity are all checked
    /// by this kernel, so this path trusts nothing in the entry for the
    /// kernel's verdict (its side tables, names and marks are taken as
    /// written, as on the trusted path). Its hashes are compared too, since
    /// the entries that refer to its declarations name them by the hashes
    /// it records, and so are its constructors' field sorts and erasure,
    /// which the kernel works out again but doesn't hash: a re-checked
    /// entry may be kept as this build's (`keep_rechecked`) and installed
    /// as written by the next session.
    fn admit_replayed(
        &mut self,
        defs: &[DefEntry],
        datas: &[DataEntry],
        bound: &[(u8, usize, Builtin)],
        tables: &state::TablesDelta,
        library: bool,
        hit: Hit,
    ) -> Read<()> {
        if !library && !bound.is_empty() {
            self.session.cache_stats.refused += 1;
            return bad("a namespace's entry that binds built-ins");
        }
        let param_defaults: HashSet<DefId> = tables.param_default_helpers().collect();
        let mark = self.kernel.mark();
        let (base_defs, base_datas) = (mark.defs(), mark.datas());
        // Taken here, compared once the undo is done (below). Every binding,
        // always; the declarations too when a test forces the refusal,
        // since dumping them for every entry would cost too much.
        let forced = self.options.refuse_replays_after.is_some();
        let witness = stitchwort_core::globals::CHECK_UNDOS.then(|| self.undo_witness(forced));
        let result = self
            .submit(
                defs,
                datas,
                &param_defaults,
                (base_defs, base_datas),
                library,
                hit,
            )
            .and_then(|()| {
                if bound_builtins(&self.ev(), base_defs, base_datas) != bound {
                    return bad("other built-ins were bound");
                }
                Ok(())
            })
            .and_then(|()| {
                if hit.exact && !hit.recheck {
                    return Ok(());
                }
                self.hashes_as_recorded(defs, datas, base_defs, base_datas)
            });
        if let Err(why) = result {
            // A cancelled operation (an editor keystroke) ends the kernel's
            // calls with an error that isn't the entry's fault: not counted.
            if !self.kernel.machine.budget.cancelled() {
                if hit.recheck {
                    self.session.cache_stats.refused_on_recheck += 1;
                } else {
                    self.session.cache_stats.refused += 1;
                }
            }
            // Nothing else refers to what was added yet. Not
            // `Kernel::rewind`: an operation may be running (a namespace
            // that needs this file), whose budget must stay as it is.
            self.forget_globals_since(&mark);
            if let Some(witness) = witness {
                if let Some(left) = self.kernel.derived_state_since(&mark) {
                    panic!("a refused replay's undo left derived state behind: {left}");
                }
                let now = self.undo_witness(forced);
                assert!(
                    now == witness,
                    "a refused replay's undo left something behind: {}",
                    first_line_differing(&witness, &now)
                );
            }
            let ids = crate::state::Ids {
                defs: base_defs,
                datas: base_datas,
            };
            self.session.owners.truncate(ids);
            self.session.paths.get_mut().truncate(ids);
            return Err(why);
        }
        // What the entry says the declarations hash to: the next entries
        // that name them are checked against these rather than hashing the
        // terms again. An entry is sealed (`open`), and one that lies about
        // a hash makes the entries written against the true one miss. (A
        // carried-over entry's were just computed, and are the same.)
        let mut hashes = self.kernel.caches.hashes.borrow_mut();
        for (i, def) in defs.iter().enumerate() {
            if let Some(h) = def.hash {
                hashes.insert(HashKey::Def(DefId(base_defs + i)), h);
            }
        }
        for (i, data) in datas.iter().enumerate() {
            if let Some(h) = data.hash {
                hashes.insert(HashKey::Data(DataId(base_datas + i)), h);
            }
        }
        Ok(())
    }

    /// For a carried-over entry: whether its declarations, as admitted,
    /// hash to what the entry says. A declaration the entry records no hash
    /// for (one that isn't final) must have none now either.
    fn hashes_as_recorded(
        &self,
        defs: &[DefEntry],
        datas: &[DataEntry],
        base_defs: usize,
        base_datas: usize,
    ) -> Read<()> {
        let g = &self.ev();
        let _op = g.machine.budget.operation(self.options.limits);
        for (i, def) in defs.iter().enumerate() {
            match def_hash(g, DefId(base_defs + i)) {
                Ok(h) if h == def.hash => {}
                Ok(_) => return bad("a carried-over definition hashes differently as decoded"),
                Err(_) => return bad("hashing a carried-over definition ran out"),
            }
        }
        for (i, data) in datas.iter().enumerate() {
            match data_hash(g, DataId(base_datas + i)) {
                Ok(h) if h == data.hash => {}
                Ok(_) => return bad("a carried-over data type hashes differently as decoded"),
                Err(_) => return bad("hashing a carried-over data type ran out"),
            }
        }
        Ok(())
    }

    /// Submits the declarations, through the kernel's checking calls if
    /// `check` and its trusted admission otherwise
    /// ([`Self::admit_replayed`]). `carried` entries' field sorts and
    /// erasure are worked out again even on the trusted path, and their run
    /// bodies type-checked.
    fn submit(
        &mut self,
        defs: &[DefEntry],
        datas: &[DataEntry],
        param_defaults: &HashSet<DefId>,
        (base_defs, base_datas): (usize, usize),
        library: bool,
        hit: Hit,
    ) -> Read<()> {
        let (check, carried) = (hit.recheck, !hit.exact);
        let refused = |d: stitchwort_syntax::Diagnostic| {
            let label = d.labels.first().map_or("", |l| l.message.as_str());
            Bad(format!("refused: {} ({label})", d.message))
        };
        // The core's entry is the one that binds built-ins with no library
        // installed (a library file's replay always has one): the only
        // entry that may hold the core's primitives (`core_entry`). A
        // library file's may hold float primitives, which `std/Float` declares.
        let core = library && self.session.library.is_none();
        if !library && defs.iter().any(|d| d.primitive) {
            return bad("a primitive outside the library");
        }
        // The groups, each with the entry's own declarations its terms
        // refer to (besides its members).
        struct Group {
            data: bool,
            members: Vec<usize>,
            needs_defs: BTreeSet<usize>,
            needs_datas: BTreeSet<usize>,
            done: bool,
        }
        let mut groups: Vec<Group> = Vec::new();
        let mut seen = HashSet::default();
        for (i, def) in defs.iter().enumerate() {
            // A stated theorem is in no group: it is final once declared;
            // nor is a primitive, defined as soon as it is declared.
            if def.body.is_none() {
                continue;
            }
            if !def.group.contains(&i) {
                return bad("a definition outside its own group");
            }
            if !seen.insert(def.group[0]) {
                continue;
            }
            let mut needs_defs = BTreeSet::new();
            let mut needs_datas = BTreeSet::new();
            for &m in &def.group {
                if defs[m].group != def.group {
                    return bad("members disagree about their group");
                }
                // What it unfolds must be final first, as what its body
                // names must.
                for id in &defs[m].unfolding {
                    if id.0 >= base_defs {
                        needs_defs.insert(id.0 - base_defs);
                    }
                }
                let Some(body) = &defs[m].body else {
                    return bad("a stated theorem in a group");
                };
                // The run body is checked as soon as the group is, so what
                // it names must be final first: a local function's
                // `f.go%run` is declared after `f`.
                for term in std::iter::once(body).chain(&defs[m].run_body) {
                    codec::references(
                        term,
                        &mut |id| {
                            if id.0 >= base_defs {
                                needs_defs.insert(id.0 - base_defs);
                            }
                        },
                        &mut |d| {
                            if d.0 >= base_datas {
                                needs_datas.insert(d.0 - base_datas);
                            }
                        },
                    );
                }
            }
            for m in &def.group {
                needs_defs.remove(m);
            }
            groups.push(Group {
                data: false,
                members: def.group.clone(),
                needs_defs,
                needs_datas,
                done: false,
            });
        }
        let mut data_groups: Vec<usize> = Vec::new();
        let mut seen = HashSet::default();
        for (j, data) in datas.iter().enumerate() {
            let Some(&first) = data.group.first() else {
                return bad("an empty data group");
            };
            if first != j {
                if !seen.contains(&first) || datas[first].group != data.group {
                    return bad("a data group out of order");
                }
                continue;
            }
            seen.insert(j);
            if data.group.iter().enumerate().any(|(k, m)| *m != j + k) || data.datas_before != j {
                return bad("a data group out of order");
            }
            let mut needs_defs = BTreeSet::new();
            let mut needs_datas = BTreeSet::new();
            for &m in &data.group {
                for ctor in &datas[m].ctors {
                    for t in ctor.fields.iter().map(|(_, t)| t).chain(&ctor.result) {
                        codec::references(
                            t,
                            &mut |id| {
                                if id.0 >= base_defs {
                                    needs_defs.insert(id.0 - base_defs);
                                }
                            },
                            &mut |d| {
                                if d.0 >= base_datas {
                                    needs_datas.insert(d.0 - base_datas);
                                }
                            },
                        );
                    }
                }
            }
            for m in &data.group {
                needs_datas.remove(m);
            }
            data_groups.push(groups.len());
            groups.push(Group {
                data: true,
                members: data.group.clone(),
                needs_defs,
                needs_datas,
                done: false,
            });
        }

        let mut def_final = vec![false; defs.len()];
        let mut data_final = vec![false; datas.len()];
        let (mut next_def, mut next_data_group) = (0, 0);
        loop {
            // Define every group that can be.
            let mut progress = true;
            while progress {
                progress = false;
                for group in groups.iter_mut().filter(|g| !g.done) {
                    let declared = if group.data {
                        group
                            .members
                            .iter()
                            .all(|m| *m < self.kernel.env.data_count() - base_datas)
                    } else {
                        group.members.iter().all(|m| *m < next_def)
                    };
                    if !declared
                        || !group.needs_defs.iter().all(|d| def_final[*d])
                        || !group.needs_datas.iter().all(|d| data_final[*d])
                    {
                        continue;
                    }
                    if group.data {
                        if check {
                            // The kernel works out each field's sort and
                            // erasure again, rather than taking the entry's.
                            let members = group
                                .members
                                .iter()
                                .map(|&m| {
                                    let data = &datas[m];
                                    let ctors = data
                                        .ctors
                                        .iter()
                                        .map(|c| kernel::CtorDecl {
                                            name: c.name.clone(),
                                            fields: (c.fields.iter())
                                                .map(|(n, t)| (n.clone(), t.clone(), data.span))
                                                .collect(),
                                            result: c.result.clone(),
                                            implicit: c.implicit.clone(),
                                            braced: c.braced,
                                        })
                                        .collect();
                                    (DataId(base_datas + m), ctors)
                                })
                                .collect();
                            self.kernel_op(|g| kernel::define_data_group(g, members))
                                .map_err(refused)?;
                            // Not hashed, but read by the checker (a `Prop`
                            // field is skipped by conversion) and installed
                            // as written by a later trusted replay of this
                            // entry, once it is kept as this build's
                            // (`keep_rechecked`): they must be this kernel's.
                            for &m in &group.members {
                                let installed = self.kernel.data(DataId(base_datas + m)).ctors();
                                let recorded = &datas[m].ctors;
                                if installed.len() != recorded.len()
                                    || installed.iter().zip(recorded).any(|(k, e)| {
                                        k.field_sorts != e.field_sorts
                                            || k.field_erased != e.field_erased
                                    })
                                {
                                    return bad(
                                        "a data type's field sorts or erasure came out differently",
                                    );
                                }
                            }
                        } else {
                            let members = group
                                .members
                                .iter()
                                .map(|&m| {
                                    let data = &datas[m];
                                    let ctors = data
                                        .ctors
                                        .iter()
                                        .map(|c| Ctor {
                                            name: c.name.clone(),
                                            fields: c.fields.clone(),
                                            field_sorts: c.field_sorts.clone(),
                                            field_erased: c.field_erased.clone(),
                                            result: c.result.clone(),
                                            implicit: c.implicit.clone(),
                                            braced: c.braced,
                                        })
                                        .collect();
                                    (DataId(base_datas + m), ctors)
                                })
                                .collect();
                            self.kernel_op(|g| {
                                kernel::admit_trusted_data_group(g, members, carried)
                            })
                            .map_err(refused)?;
                        }
                        for m in &group.members {
                            data_final[*m] = true;
                            if library {
                                self.bind_builtin_data(DataId(base_datas + m))
                                    .map_err(refused)?;
                            }
                        }
                    } else {
                        let members: Vec<(DefId, Term)> = group
                            .members
                            .iter()
                            .map(|&m| {
                                let body = defs[m].body.clone().expect("checked above");
                                (DefId(base_defs + m), body)
                            })
                            .collect();
                        self.kernel_op(|g| {
                            if check {
                                kernel::recheck_group(g, &members)
                            } else {
                                kernel::admit_trusted_group(g, &members)
                            }
                        })
                        .map_err(refused)?;
                        for m in &group.members {
                            if let Some(run) = &defs[*m].run_body {
                                let id = DefId(base_defs + m);
                                // Type-checked for a carried entry too: no
                                // hash covers a run body, so the decode
                                // self-check can't catch one this decoder
                                // misread.
                                self.kernel_op(|g| {
                                    if check || carried {
                                        kernel::recheck_run_body(g, id, run)
                                    } else {
                                        kernel::admit_trusted_run_body(g, id, run)
                                    }
                                })
                                .map_err(refused)?;
                                // A kept entry's run body is what this
                                // kernel installed, as its terms are.
                                // (`Term` has no equality; its debug text
                                // shows every field, the erasure flags the
                                // hash ignores included.)
                                if check
                                    && self.kernel.def(id).own_run_body().map(|t| format!("{t:?}"))
                                        != Some(format!("{run:?}"))
                                {
                                    return bad("a run body came out differently");
                                }
                            }
                        }
                        // Bound after the run bodies: binding `List.length`
                        // or `List.foldRight` gives it the run body its entry
                        // records, unless it has one (`run_loop_body`).
                        for m in &group.members {
                            def_final[*m] = true;
                            if library {
                                let id = DefId(base_defs + m);
                                self.bind_builtin_def(id).map_err(refused)?;
                                // The run bodies of the built-ins with a
                                // loop form (`RUN_LOOPS`) were admitted
                                // trusted, and no hash covers them: each
                                // must be the one the elaborator gives it.
                                // A library built-in's earlier files replay
                                // before its file has bound it, which the
                                // lookup allows for.
                                if let Some((b, ours)) =
                                    self.run_loop_body_is_ours(id).map_err(refused)?
                                    && !ours
                                {
                                    return bad(format!(
                                        "{}'s run body isn't the elaborator's",
                                        b.name()
                                    ));
                                }
                            }
                        }
                    }
                    group.done = true;
                    progress = true;
                    if let Some(path) = &self.options.refuse_replays_after
                        && group.members.iter().any(|&m| {
                            let declared = if group.data {
                                &datas[m].path
                            } else {
                                &defs[m].path
                            };
                            **declared == **path
                        })
                    {
                        return bad("a test made the kernel refuse it");
                    }
                }
            }
            // Then the next declaration.
            let next_data = data_groups
                .get(next_data_group)
                .map(|&gi| groups[gi].members[0]);
            if let Some(j) = next_data
                && datas[j].defs_before == next_def
            {
                let gi = data_groups[next_data_group];
                let first = &datas[j];
                for &m in &groups[gi].members {
                    module_of(&datas[m].name, &datas[m].path)?;
                }
                let members = groups[gi]
                    .members
                    .iter()
                    .map(|&m| kernel::DataDecl {
                        name: datas[m].name.clone(),
                        path: datas[m].path.clone(),
                        span: datas[m].span,
                        record: datas[m].record,
                        indices: datas[m].indices.clone(),
                    })
                    .collect();
                let (params, sort) = (first.params.clone(), first.sort);
                let ids = self
                    .kernel_op(|g| {
                        if check {
                            kernel::declare_indexed_data_group(g, params, sort, members)
                        } else {
                            kernel::admit_trusted_data_decls(g, params, sort, members)
                        }
                    })
                    .map_err(refused)?;
                for (&m, id) in groups[gi].members.iter().zip(&ids) {
                    let data = &datas[m];
                    if id.0 != base_datas + m || *self.kernel.data(*id).path() != data.path {
                        return bad("a data type came out differently");
                    }
                    if data.params.len() != first.params.len() || data.sort != first.sort {
                        return bad("a data group's members disagree");
                    }
                    if !data.auto_params.is_empty() {
                        kernel::mark_auto_params(&mut self.kernel, *id, data.auto_params.clone());
                    }
                    if data.no_eta {
                        kernel::mark_no_eta(&mut self.kernel, *id);
                    }
                }
                next_data_group += 1;
                continue;
            }
            if next_def < defs.len() && defs[next_def].primitive {
                let def = &defs[next_def];
                let id = DefId(base_defs + next_def);
                self.admit_primitive(def, id, check, core)
                    .map_err(refused)?;
                def_final[next_def] = true;
                next_def += 1;
                continue;
            }
            if next_def < defs.len() && defs[next_def].body.is_none() {
                let id = DefId(base_defs + next_def);
                self.admit_stated(
                    &defs[next_def],
                    id,
                    param_defaults.contains(&id),
                    hit,
                    library,
                )?;
                def_final[next_def] = true;
                next_def += 1;
                continue;
            }
            if next_def < defs.len() {
                let def = &defs[next_def];
                module_of(&def.name, &def.path)?;
                let id = self
                    .kernel_op(|g| {
                        let admit = if check {
                            kernel::recheck_def
                        } else {
                            kernel::admit_trusted_def
                        };
                        admit(g, &def.name, &def.path, &def.ty, def.theorem, def.span)
                    })
                    .map_err(refused)?;
                if id.0 != base_defs + next_def || *self.kernel.def(id).path() != def.path {
                    return bad("a definition came out differently");
                }
                if def.fold {
                    kernel::mark_folded(&mut self.kernel, id);
                }
                if def.instance {
                    kernel::mark_instance(&mut self.kernel, id);
                }
                if def.opaque {
                    kernel::mark_opaque(&mut self.kernel, id);
                }
                if def.tailrec {
                    kernel::mark_tailrec(&mut self.kernel, id);
                }
                if param_defaults.contains(&id) {
                    kernel::mark_param_default(&mut self.kernel, id);
                }
                if !def.unfolding.is_empty() {
                    kernel::set_unfolding(&mut self.kernel, id, &def.unfolding);
                }
                next_def += 1;
                continue;
            }
            break;
        }
        if groups.iter().any(|g| !g.done) || next_data_group < data_groups.len() {
            return bad("some declarations could never be defined");
        }
        Ok(())
    }

    /// Declares a theorem read without its proof as a stated theorem
    /// (`check::admit_trusted_stated`), with the full hash the entry
    /// records for it in the same step: a stated theorem has no body to
    /// work one out from (C2 of docs/reviews/SW-4734-fable-review.md).
    /// This is the one caller of `admit_trusted_stated` outside tests, and
    /// the entry is one this build wrote exactly, after its kernel checked
    /// the proof ([`Elaborator::loads_proofs`]); it carries none of what a
    /// stated theorem can't (`stated_on_load`), or it is refused.
    ///
    /// From an interface entry ([`InterfaceEntry`]) it is a theorem whose
    /// proof hasn't been checked: admitted marked as one
    /// (`check::admit_trusted_unproved`), so the session holds an unproved
    /// theorem as the one that made the entry does, and with no full hash,
    /// which the entry mustn't record and nothing seeds, so asking for one
    /// stays an internal error (F6 of docs/reviews/SW-4763-review.md).
    fn admit_stated(
        &mut self,
        def: &DefEntry,
        expected: DefId,
        param_default: bool,
        hit: Hit,
        library: bool,
    ) -> Read<()> {
        if !hit.exact || hit.recheck {
            return bad("a theorem without its proof in an entry to check again");
        }
        if !def.theorem
            || def.instance
            || def.fold
            || def.opaque
            || def.tailrec
            || param_default
            || !def.unfolding.is_empty()
            || def.run_body.is_some()
        {
            return bad("a theorem without its proof that carries more than its statement");
        }
        let refused = |d: stitchwort_syntax::Diagnostic| {
            let label = d.labels.first().map_or("", |l| l.message.as_str());
            Bad(format!("refused: {} ({label})", d.message))
        };
        if hit.interface {
            if def.hash.is_some() || library {
                return bad("an unproved theorem with a full hash, or in a library file");
            }
            module_of(&def.name, &def.path)?;
            let id = self
                .kernel_op(|g| {
                    kernel::admit_trusted_unproved(g, &def.name, &def.path, &def.ty, def.span)
                })
                .map_err(refused)?;
            if id != expected || *self.kernel.def(id).path() != def.path {
                return bad("a definition came out differently");
            }
            self.session.cache_stats.unproved += 1;
            return Ok(());
        }
        let Some(hash) = def.hash else {
            return bad("a theorem without its proof or a hash");
        };
        module_of(&def.name, &def.path)?;
        let id = self
            .kernel_op(|g| kernel::admit_trusted_stated(g, &def.name, &def.path, &def.ty, def.span))
            .map_err(refused)?;
        if id != expected || *self.kernel.def(id).path() != def.path {
            return bad("a definition came out differently");
        }
        (self.kernel.caches.hashes.borrow_mut()).insert(HashKey::Def(id), hash);
        self.session.cache_stats.stated += 1;
        if library {
            self.bind_builtin_def(id).map_err(refused)?;
        }
        Ok(())
    }

    /// What [`Self::admit_replayed`] compares before and after an undo: the
    /// kernel's bindings, and with `declarations` its definitions and data
    /// types as the canonical dump prints them.
    fn undo_witness(&self, declarations: bool) -> String {
        let mut out = self.kernel.bindings_dump();
        if declarations {
            dump::declarations(&self.ev(), &mut out, true);
        }
        out
    }

    /// Runs one kernel call as its own operation, with its own resource
    /// limits, as elaborating each component does.
    fn kernel_op<T>(&mut self, f: impl FnOnce(&mut Kernel) -> T) -> T {
        let saved = self.kernel.machine.budget.start(self.options.limits);
        let result = f(&mut self.kernel);
        self.kernel.machine.budget.restore(saved);
        result
    }

    /// Puts an entry's side tables in place, through the same insertion
    /// functions elaboration uses, once its declarations are admitted.
    /// `early` are the names a namespace declared before its library files
    /// loaded, already there (`replay_namespace`), which now get what they
    /// name.
    fn replay_tables(&mut self, t: Rest, early: &[(String, Span, bool)]) {
        // The abilities first: a name may be one.
        self.tables.replay(t.tables, &self.session.owners);
        let ability = |e: &Elaborator, op_data: DataId| {
            e.tables
                .abilities
                .iter()
                .position(|a| a.op_data == op_data)
                .expect("checked when read (`replay`)")
        };
        let global = |e: &Elaborator, g: GlobalEntry| match g {
            GlobalEntry::Plain(g) => g,
            GlobalEntry::Ability(d) => Global::Ability(ability(e, d)),
            GlobalEntry::Op(d, j) => Global::Op(ability(e, d), j),
        };
        for (key, g, span) in t.changed {
            let g = global(self, g);
            self.scope.insert(&key, g, span, false);
        }
        for (key, g, span, follower) in t.new {
            let g = global(self, g);
            self.scope.insert(&key, g, span, follower);
        }
        for ((key, span, follower), g) in early.iter().zip(t.early) {
            let g = global(self, g);
            self.scope.insert(key, g, *span, *follower);
        }
        for key in t.members {
            self.scope.mark_member(&key);
        }
        // An entry holds only its own namespace's extensions
        // (`own_extensions`).
        let ns = self.current_namespace().unwrap_or_default().to_string();
        for (key, target) in t.extensions {
            self.scope.add_extension(&key, &target, &ns);
        }
        if let (Some(nav), Some(entry)) = (&self.present.nav, t.nav) {
            for (at, key, target, g, dot) in entry.refs {
                let global = global(self, g);
                let target = match target {
                    Target::Span(span) => span,
                    Target::Key => {
                        self.scope
                            .get(&key)
                            .expect("checked when read (`decode`)")
                            .1
                    }
                };
                self.note(
                    at,
                    Noted {
                        key,
                        target,
                        global,
                        dot,
                    },
                );
            }
            for (at, key, target, g, dot) in entry.operators {
                let global = global(self, g);
                let target = match target {
                    Target::Span(span) => span,
                    Target::Key => {
                        self.scope
                            .get(&key)
                            .expect("checked when read (`decode`)")
                            .1
                    }
                };
                nav.borrow_mut().operators.insert(
                    at,
                    Noted {
                        key,
                        target,
                        global,
                        dot,
                    },
                );
            }
            let mut nav = nav.borrow_mut();
            for (at, ty) in entry.exprs {
                nav.expr_types.insert(at, ty);
            }
            for (at, ty) in entry.expr_unfolded {
                nav.expr_unfolded.insert(at, ty);
            }
            for (at, used) in entry.call_defaults {
                nav.call_defaults.insert(at, used);
            }
            for at in entry.read_as_lists {
                nav.read_as_lists.add(at);
            }
            for (at, ty) in entry.local_types {
                nav.local_types.insert((at.file, at.start, at.end), ty);
            }
            for (at, ty) in entry.local_unfolded {
                nav.local_unfolded.insert((at.file, at.start, at.end), ty);
            }
            for (span, name, binder) in entry.locals {
                nav.locals.push(LocalUse { span, name, binder });
            }
            for (span, name, binder) in entry.binders {
                nav.binders.push(LocalUse { span, name, binder });
            }
            nav.params.extend(entry.params);
            nav.named.extend(entry.named);
            for (at, name, span) in entry.fields {
                nav.field_spans.insert((at, name), span);
            }
        }
    }
}

/// The module a declaration was declared in, from its name and its path
/// (`Std` for `List.length` at `Std.List.length`): a path that isn't its
/// name in a module is refused.
fn module_of(name: &str, path: &str) -> Read<Name> {
    if path == name {
        return Ok("".into());
    }
    match path.strip_suffix(name).and_then(|m| m.strip_suffix('.')) {
        Some(module) if !module.is_empty() => Ok(module.into()),
        _ => bad(format!("`{path}` isn't `{name}` in a module")),
    }
}

/// `d` with the `replacement` that an entry has for it, empty if none.
fn with_replacement(d: Diagnostic, replacement: String) -> Diagnostic {
    match replacement.is_empty() {
        true => d,
        false => d.with_replacement(replacement),
    }
}

/// A warning, as `encode` writes it.
fn read_warning(b: &mut Body) -> Read<Diagnostic> {
    let hint = b.r.bool()?;
    let mut d = Diagnostic::warning(static_code(&b.string()?), b.string()?);
    if hint {
        d.severity = Severity::Hint;
    }
    let k = b.count()?;
    for _ in 0..k {
        d.labels.push(Label {
            span: b.span()?,
            message: b.string()?,
        });
    }
    let k = b.count()?;
    for _ in 0..k {
        d.notes.push(b.string()?);
    }
    Ok(with_replacement(d, b.string()?))
}

/// The side tables of an entry, read; any ability a name refers to must
/// be one known after replay.
fn read_tables(b: &mut Body, files: usize, early: usize) -> Read<Rest> {
    let mut t = Rest {
        changed: Vec::new(),
        new: Vec::new(),
        early: Vec::new(),
        members: Vec::new(),
        tables: state::TablesDelta::default(),
        extensions: Vec::new(),
        nav: None,
    };
    let n = b.count()?;
    for _ in 0..n {
        t.changed.push((b.string()?, b.global(files)?, b.span()?));
    }
    let n = b.count()?;
    for _ in 0..n {
        t.new
            .push((b.string()?, b.global(files)?, b.span()?, b.r.bool()?));
    }
    for _ in 0..early {
        t.early.push(b.global(files)?);
    }
    let n = b.count()?;
    for _ in 0..n {
        t.members.push(b.string()?);
    }
    t.tables = state::Tables::decode(b, |b| {
        let n = b.count()?;
        for _ in 0..n {
            t.extensions.push((b.string()?, b.string()?));
        }
        Ok(())
    })?;
    if b.r.bool()? {
        let mut nav = NavEntry {
            refs: Vec::new(),
            operators: Vec::new(),
            exprs: Vec::new(),
            expr_unfolded: Vec::new(),
            call_defaults: Vec::new(),
            read_as_lists: Vec::new(),
            local_types: Vec::new(),
            local_unfolded: Vec::new(),
            locals: Vec::new(),
            binders: Vec::new(),
            params: Vec::new(),
            named: Vec::new(),
            fields: Vec::new(),
        };
        for operations in [false, true] {
            let n = b.count()?;
            let mut prev = 0;
            for _ in 0..n {
                let at = b.span_after(&mut prev)?;
                let key = b.string()?;
                let target = if b.r.bool()? {
                    Target::Key
                } else {
                    Target::Span(b.span_after(&mut at.start.clone())?)
                };
                let global = b.global(files)?;
                let dot = if b.r.bool()? { Some(b.string()?) } else { None };
                let found = (at, key, target, global, dot);
                if operations {
                    nav.operators.push(found);
                } else {
                    nav.refs.push(found);
                }
            }
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            nav.exprs.push((b.span_after(&mut prev)?, b.string()?));
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            nav.expr_unfolded
                .push((b.span_after(&mut prev)?, b.string()?));
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            nav.call_defaults
                .push((b.span_after(&mut prev)?, b.string()?));
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            nav.read_as_lists.push(b.span_after(&mut prev)?);
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            let at = b.span_after(&mut prev)?;
            let text = b.string()?;
            let cases = match b.r.uint()? {
                0 => None,
                n => match u32::try_from(n - 1) {
                    Ok(n) => Some(n),
                    Err(_) => return bad("too many cases"),
                },
            };
            nav.local_types.push((at, LocalType { text, cases }));
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            nav.local_unfolded
                .push((b.span_after(&mut prev)?, b.string()?));
        }
        for uses in [&mut nav.locals, &mut nav.binders] {
            let n = b.count()?;
            let mut prev = 0;
            for _ in 0..n {
                let span = b.span_after(&mut prev)?;
                let name = b.string()?;
                let binder = b.span_after(&mut span.start.clone())?;
                uses.push((span, name, binder));
            }
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            let owner = b.span_after(&mut prev)?;
            let name = b.string()?;
            let binder = b.span_after(&mut owner.start.clone())?;
            nav.params.push(ParamBinder {
                owner,
                name,
                binder,
            });
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            let span = b.span_after(&mut prev)?;
            let name = b.string()?;
            let head = [
                b.span_after(&mut span.start.clone())?,
                b.span_after(&mut span.start.clone())?,
            ];
            nav.named.push(NamedUse { head, name, span });
        }
        let n = b.count()?;
        let mut prev = 0;
        for _ in 0..n {
            let at = b.span_after(&mut prev)?;
            let name = b.string()?;
            let span = b.span_after(&mut at.start.clone())?;
            nav.fields.push((at, name, span));
        }
        t.nav = Some(nav);
    }
    Ok(t)
}

pub use core_entry::{CoreCapture, CoreKey, CoreReplay};
pub use def_record::UNIT_PREFIX as DEF_RECORD_UNIT_PREFIX;
pub use deferral::may_defer;
#[doc(hidden)]
pub use dump::{canonical_dump, canonical_dump_by_name, canonical_dump_without_proofs};
pub use proof_record::UNIT_PREFIX as PROOF_RECORD_UNIT_PREFIX;
pub use shadow::UNIT_PREFIX as READ_LIST_UNIT_PREFIX;

#[cfg(test)]
mod tests {
    use stitchwort_core::ProofMark;
    use stitchwort_core::collections::HashMap;
    use stitchwort_core::registry::Builtin;

    use super::state;
    use crate::Elaborator;

    /// The keys of library files are memoised per installed library
    /// (SW-4825): they match a fresh elaborator's, also after another
    /// library is installed in the same session.
    #[test]
    fn memoised_library_keys_equal_fresh_ones_after_the_library_changes() {
        use std::sync::Arc;
        let index = |b: &str| {
            let files = [("A", "namespace A\n"), ("B", b)];
            let index = crate::library::LibraryIndex::build(crate::prelude(), &files, 1 << 20);
            Arc::new(index.expect("an index"))
        };
        let fresh = |i: &Arc<crate::library::LibraryIndex>| {
            let mut e = Elaborator::new();
            e.install_library(i.clone());
            let all = (0..i.files.len()).collect();
            e.library_keys(&all)
        };
        let (one, two) = (index("namespace B\n"), index("namespace B\n-- changed\n"));
        let mut e = Elaborator::new();
        e.install_library(one.clone());
        let all: std::collections::BTreeSet<usize> = (0..one.files.len()).collect();
        let first = e.library_keys(&all);
        assert_eq!(first, fresh(&one));
        assert_eq!(e.library_keys(&all), first);
        e.install_library(two.clone());
        let second = e.library_keys(&all);
        assert_eq!(second, fresh(&two));
        assert_ne!(second, first);
    }

    /// `stitchwort dev rename-library` checks the library with an ability where
    /// its old name sorts: a library file's entry of that is none of one where it
    /// sorts by its own. A program's ability is in no library file (SW-9363).
    #[test]
    fn a_library_key_holds_what_the_librarys_abilities_sort_by() {
        let files = [("A", "namespace A\n")];
        let index = crate::library::LibraryIndex::build(crate::prelude(), &files, 1 << 20);
        let mut e = Elaborator::new();
        e.install_library(std::sync::Arc::new(index.expect("an index")));
        let own = e.library_key(0);
        let sorts = |e: &mut Elaborator, name: &str| {
            (e.options.row_names).insert(name.to_string(), "Std.Emit".to_string());
            e.library_key(0)
        };
        assert_eq!(sorts(&mut e, "Shop.Zmit"), own);
        assert_ne!(sorts(&mut e, "Std.Zmit"), own);
        e.options.row_names.clear();
        assert_eq!(e.library_key(0), own);
    }

    /// Rule 4 (docs/proposals/interface-digest-cache.md §1.4): a position an
    /// entry holds in a project file outside its unit's own is recorded with
    /// that file's text, so the entry stops fitting when the file changes,
    /// though the digests leave positions out, and not when another
    /// namespace's sources do (SW-6310).
    #[test]
    fn a_position_in_another_namespaces_file_stops_fitting_only_when_that_file_changes() {
        let mut e = Elaborator::new();
        let mut sources = stitchwort_syntax::SourceMap::new();
        let file = sources.add("src/A.sw", "namespace A\n");
        e.set_include_location(file, "src/A.sw".to_string(), "namespace A\n");
        let set = |e: &mut Elaborator, b: u8| {
            let sources = [("A".to_string(), [1; 32]), ("B".to_string(), [b; 32])];
            e.set_namespace_sources(HashMap::from_iter(sources));
        };
        set(&mut e, 1);
        let head = super::Head {
            r: super::Reader::new(&[]),
            strings: Vec::new(),
            files: vec![file],
            foreign: vec![(file, e.foreign_file_hash(file).expect("a project file"))],
            pre: super::Pre::default(),
            origin: None,
        };
        assert!(e.foreign_files_unchanged(&head).is_ok());
        set(&mut e, 2);
        assert!(e.foreign_files_unchanged(&head).is_ok());
        e.set_include_location(file, "src/A.sw".to_string(), "namespace A\n\n");
        assert!(e.foreign_files_unchanged(&head).is_err());
        assert_eq!(
            e.foreign_file_hash(stitchwort_syntax::FileId::SCRATCH),
            None
        );
    }

    /// An entry that isn't written because hashing a declaration stopped says
    /// which and why, unlike one that uses a declaration with no hash.
    #[test]
    fn hashing_that_stops_is_told_apart_from_a_declaration_with_no_hash() {
        let text = "type T = | A\n\ndef f (x: T): T := x\n";
        let mut sources = stitchwort_syntax::SourceMap::new();
        let file = sources.add("t.sw", text);
        let module = stitchwort_syntax::parse_module(file, text).expect("parses");
        let mut e = Elaborator::new();
        e.unit.loading_prelude = true;
        let errors = e.elaborate_module(&module);
        assert!(errors.is_empty(), "{errors:?}");
        let g = &e.ev();
        let id = stitchwort_core::DefId(g.env.def_count() - 1);
        let why = |limits| {
            g.caches.forget_from(0, 0);
            let _op = g.machine.budget.operation(limits);
            super::hashed("f", super::def_hash(g, id)).err()
        };
        let limits = stitchwort_core::Limits::default();
        assert_eq!(why(limits), None);
        let stack = stitchwort_core::Limits { stack: 0, ..limits };
        let said = "hashing `f` stopped: it ran out of stack";
        assert_eq!(why(stack).as_deref(), Some(said));
        let said = "`f` has no content hash";
        assert_eq!(super::hashed("f", Ok(None)).err().as_deref(), Some(said));
    }

    /// A namespace's entry that says it binds built-ins is refused before
    /// anything reaches the kernel (only a library file's declarations are
    /// bound), and is counted.
    #[test]
    fn a_namespace_entry_that_binds_builtins_is_refused_before_anything_is_admitted() {
        let mut e = Elaborator::new();
        let before = e.kernel.bindings_dump();
        let result = e.admit_replayed(
            &[],
            &[],
            &[(0, 0, Builtin::Nat)],
            &state::TablesDelta::default(),
            false,
            super::Hit {
                exact: true,
                recheck: false,
                interface: false,
            },
        );
        assert!(result.is_err(), "the entry was admitted");
        assert_eq!(e.session.cache_stats.refused, 1);
        assert_eq!(e.kernel.bindings_dump(), before, "something was admitted");
    }

    /// An entry claiming a proof of `(P: Prop) -> P` whose body is
    /// `fun P => P`. The trusted admission installs it as written; checking
    /// it again refuses it, undoes it, and counts it as refused on a
    /// re-check, not as `refused` (which is never expected).
    #[test]
    fn checking_an_entry_again_refuses_a_false_theorem_the_trusted_replay_would_admit() {
        use std::rc::Rc;
        use stitchwort_core::{Icit, Sort, Term};
        let entry = || super::DefEntry {
            name: "everything".into(),
            path: "Forged.everything".into(),
            theorem: true,
            instance: false,
            fold: false,
            opaque: false,
            tailrec: false,
            primitive: false,
            unfolding: Vec::new(),
            span: {
                let mut sources = stitchwort_syntax::SourceMap::new();
                stitchwort_syntax::Span::new(sources.add("forged", "x"), 0, 1)
            },
            ty: Term::Pi(
                "P".into(),
                Icit::Explicit,
                Rc::new(Term::Sort(Sort::Prop)),
                Rc::new(Term::Var(0)),
                ProofMark::NotProof,
            ),
            body: Some(Term::Lam(
                "P".into(),
                Icit::Explicit,
                Rc::new(Term::Var(0)),
                ProofMark::NotProof,
            )),
            group: vec![0],
            run_body: None,
            hash: None,
        };
        let admit = |recheck: bool| {
            let mut e = Elaborator::new();
            let defs = e.kernel.env.def_count();
            let result = e.admit_replayed(
                &[entry()],
                &[],
                &[],
                &state::TablesDelta::default(),
                false,
                super::Hit {
                    exact: true,
                    recheck,
                    interface: false,
                },
            );
            let added = e.kernel.env.def_count() - defs;
            (result, added, e.session.cache_stats)
        };
        let (trusted, added, _) = admit(false);
        assert!(
            trusted.is_ok() && added == 1,
            "the trusted replay is expected to install it unchecked"
        );
        let (checked, added, stats) = admit(true);
        let Err(super::Bad(why)) = checked else {
            panic!("checking it again admitted a false theorem");
        };
        assert!(
            why.starts_with("refused:"),
            "not the kernel's refusal: {why}"
        );
        assert_eq!(added, 0, "the refused entry wasn't undone");
        assert_eq!((stats.refused_on_recheck, stats.refused), (1, 0));
    }

    fn forged_span() -> stitchwort_syntax::Span {
        let mut sources = stitchwort_syntax::SourceMap::new();
        stitchwort_syntax::Span::new(sources.add("forged", "x"), 0, 1)
    }

    /// A data entry's declaration only: its constructors are `ctors`.
    fn data_entry(
        name: &str,
        defs_before: usize,
        ctors: Vec<super::CtorEntry>,
        hash: Option<stitchwort_core::hash::ContentHash>,
    ) -> super::DataEntry {
        super::DataEntry {
            name: name.into(),
            path: format!("Forged.{name}").as_str().into(),
            params: Vec::new(),
            auto_params: Vec::new(),
            indices: Vec::new(),
            sort: stitchwort_core::Sort::Type(0),
            ctors,
            record: false,
            no_eta: false,
            group: vec![0],
            defs_before,
            datas_before: 0,
            span: forged_span(),
            hash,
        }
    }

    /// An entry's data type admitted trusted, to learn the hash it would
    /// record, then (in a fresh elaborator) admitted again with that hash
    /// as the trusted replay of a carried entry (`carried`) or an exact one,
    /// or checked again (`recheck`). The result, how many data types it
    /// left, and the counters.
    fn admit_data(
        entry: impl Fn(Option<stitchwort_core::hash::ContentHash>) -> super::DataEntry,
        recheck: bool,
        carried: bool,
    ) -> (Result<(), super::Bad>, usize, super::Stats) {
        let hit = |exact, recheck| super::Hit {
            exact,
            recheck,
            interface: false,
        };
        let tables = state::TablesDelta::default();
        // The hash it would record, so that only the derived fields can
        // tell the paths apart.
        let mut e = Elaborator::new();
        let base = e.kernel.env.data_count();
        e.admit_replayed(&[], &[entry(None)], &[], &tables, false, hit(true, false))
            .expect("the trusted path admits it");
        let hash = {
            let g = &e.ev();
            let _op = g.machine.budget.operation(e.options.limits);
            super::data_hash(g, stitchwort_core::DataId(base)).unwrap()
        };
        let mut e = Elaborator::new();
        let result = e.admit_replayed(
            &[],
            &[entry(hash)],
            &[],
            &tables,
            false,
            hit(!carried, recheck),
        );
        let added = e.kernel.env.data_count() - base;
        (result, added, e.session.cache_stats)
    }

    /// `type Box = MkBox (p: Prop)`, its field's sort and erasure recorded
    /// as `sorts` and `erased`, which the content hash doesn't cover.
    fn admit_box(
        sorts: Vec<stitchwort_core::Sort>,
        erased: Vec<bool>,
        recheck: bool,
        carried: bool,
    ) -> (Result<(), super::Bad>, usize, super::Stats) {
        use stitchwort_core::{Sort, Term};
        let entry = |hash| {
            let ctor = super::CtorEntry {
                name: "MkBox".into(),
                fields: vec![("p".into(), Term::Sort(Sort::Prop))],
                field_sorts: sorts.clone(),
                field_erased: erased.clone(),
                implicit: vec![false],
                result: Vec::new(),
                braced: false,
            };
            data_entry("Box", 0, vec![ctor], hash)
        };
        admit_data(entry, recheck, carried)
    }

    /// A data type whose recorded field sorts or erasure aren't what this
    /// kernel works out: the trusted replay installs them as written (and
    /// a `Prop` sort would make conversion skip a data field); checking it
    /// again refuses it and undoes it, so a re-checked entry kept as this
    /// build's never carries another kernel's.
    #[test]
    fn checking_a_data_entry_again_refuses_field_sorts_or_erasure_this_kernel_wouldnt_give() {
        use stitchwort_core::Sort;
        let right = (vec![Sort::Type(0)], vec![true]);
        let (ok, added, _) = admit_box(right.0.clone(), right.1.clone(), true, false);
        assert!(
            ok.is_ok() && added == 1,
            "the field's sort and erasure aren't {right:?}: {:?}",
            ok.err().map(|b| b.0)
        );
        for (sorts, erased) in [
            (vec![Sort::Prop], right.1.clone()),
            (right.0.clone(), vec![false]),
        ] {
            let (trusted, added, _) = admit_box(sorts.clone(), erased.clone(), false, false);
            assert!(trusted.is_ok() && added == 1, "the trusted path refused it");
            let (checked, added, stats) = admit_box(sorts, erased, true, false);
            let Err(super::Bad(why)) = checked else {
                panic!("checking it again kept another kernel's field sorts or erasure");
            };
            assert!(
                why.contains("field sorts"),
                "refused for another reason: {why}"
            );
            assert_eq!(added, 0, "the refused entry wasn't undone");
            assert_eq!((stats.refused_on_recheck, stats.refused), (1, 0));
        }
    }
    /// The trusted replay of a carried-over entry (another build wrote it)
    /// works the field sorts and erasure out again too: the content hash
    /// doesn't cover them, so a build whose kernel computed them
    /// differently would otherwise keep the old ones. An exact entry (this
    /// build wrote it) takes them as written.
    #[test]
    fn a_carried_entry_on_the_trusted_path_is_refused_field_sorts_this_kernel_wouldnt_give() {
        use stitchwort_core::Sort;
        let (ok, added, _) = admit_box(vec![Sort::Type(0)], vec![true], false, true);
        assert!(ok.is_ok() && added == 1, "{:?}", ok.err().map(|b| b.0));
        let (exact, added, _) = admit_box(vec![Sort::Prop], vec![true], false, false);
        assert!(exact.is_ok() && added == 1, "an exact entry is taken as is");
        let (carried, added, stats) = admit_box(vec![Sort::Prop], vec![true], false, true);
        let Err(super::Bad(why)) = carried else {
            panic!("a carried entry's field sorts were taken as written");
        };
        assert!(why.contains("another sort or erasure"), "{why}");
        assert_eq!(added, 0, "the refused entry wasn't undone");
        assert_eq!((stats.refused, stats.refused_on_recheck), (1, 0));
    }

    /// `(P: Prop) -> P -> P`, a theorem proved by `fun P p => p`. Forged
    /// entries carry the proof marks checking gives (`P` a type, `p` a
    /// proof), as a real entry does: the trusted replay takes marks as
    /// given, and under the reference feature checks them.
    fn identity_def(
        name: &str,
        group: usize,
        run_body: Option<stitchwort_core::Term>,
    ) -> super::DefEntry {
        use std::rc::Rc;
        use stitchwort_core::{Icit, Sort, Term};
        super::DefEntry {
            name: name.into(),
            path: format!("Forged.{name}").as_str().into(),
            theorem: true,
            instance: false,
            fold: false,
            opaque: false,
            tailrec: false,
            primitive: false,
            unfolding: Vec::new(),
            span: forged_span(),
            ty: Term::Pi(
                "P".into(),
                Icit::Explicit,
                Rc::new(Term::Sort(Sort::Prop)),
                Rc::new(Term::Pi(
                    "p".into(),
                    Icit::Explicit,
                    Rc::new(Term::Var(0)),
                    Rc::new(Term::Var(1)),
                    ProofMark::Proof,
                )),
                ProofMark::NotProof,
            ),
            body: Some(Term::Lam(
                "P".into(),
                Icit::Explicit,
                Rc::new(Term::Lam(
                    "p".into(),
                    Icit::Explicit,
                    Rc::new(Term::Var(0)),
                    ProofMark::Proof,
                )),
                ProofMark::NotProof,
            )),
            group: vec![group],
            run_body,
            hash: None,
        }
    }

    /// `fun P p => let x: P := p; x`, with the `let`'s erasure flag as given.
    fn let_run_body(erased: bool) -> stitchwort_core::Term {
        use std::rc::Rc;
        use stitchwort_core::{Icit, Term};
        Term::Lam(
            "P".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "p".into(),
                Icit::Explicit,
                Rc::new(Term::Let(
                    "x".into(),
                    Rc::new(Term::Var(1)),
                    Rc::new(Term::Var(0)),
                    Rc::new(Term::Var(0)),
                    erased,
                    ProofMark::Proof,
                )),
                ProofMark::Proof,
            )),
            ProofMark::NotProof,
        )
    }

    fn admit_defs(
        defs: &[super::DefEntry],
        datas: &[super::DataEntry],
        recheck: bool,
        refuse_after: Option<&str>,
    ) -> (Result<(), super::Bad>, (usize, usize), super::Stats) {
        let mut e = Elaborator::new();
        if let Some(path) = refuse_after {
            e.refuse_replays_after(path);
        }
        let before = (e.kernel.env.def_count(), e.kernel.env.data_count());
        let result = e.admit_replayed(
            defs,
            datas,
            &[],
            &state::TablesDelta::default(),
            false,
            super::Hit {
                exact: true,
                recheck,
                interface: false,
            },
        );
        let added = (
            e.kernel.env.def_count() - before.0,
            e.kernel.env.data_count() - before.1,
        );
        (result, added, e.session.cache_stats)
    }

    /// A theorem read without its proof is refused when its entry marks it a
    /// parameter default's helper, as the writer never leaves one stated
    /// (`stated_on_load`): the statement alone would drop the mark.
    #[test]
    fn a_stated_theorem_that_is_a_parameter_default_is_refused() {
        let hit = super::Hit {
            exact: true,
            recheck: false,
            interface: false,
        };
        let admit = |param_default: bool| {
            let mut e = Elaborator::new();
            let mut def = identity_def("f", 0, None);
            def.body = None;
            def.group = Vec::new();
            def.hash = Some(stitchwort_core::hash::ContentHash([7; 32]));
            let result = e.admit_stated(&def, stitchwort_core::DefId(0), param_default, hit, false);
            (result, e.kernel.env.def_count())
        };
        let (result, defs) = admit(false);
        result.expect("a plain stated theorem is admitted");
        assert_eq!(defs, 1);
        let (result, defs) = admit(true);
        let super::Bad(why) = result.expect_err("a parameter default's mark is refused");
        assert!(why.contains("more than its statement"), "{why}");
        assert_eq!(defs, 0);
    }

    /// A run body the kernel gives back differently from the one recorded
    /// (here a `let`'s erasure flag, which the kernel works out itself):
    /// the trusted replay installs it as written, checking it again refuses
    /// it, so a kept entry is in every part what this kernel installed.
    #[test]
    fn checking_an_entry_again_refuses_a_run_body_the_kernel_gives_back_differently() {
        // The flag this kernel records for the `let`: it is the one that
        // survives a re-check, with the hash the entry then records.
        let hash = {
            let mut e = Elaborator::new();
            let base = e.kernel.env.def_count();
            let exact = super::Hit {
                exact: true,
                recheck: false,
                interface: false,
            };
            let defs = [identity_def("f", 0, Some(let_run_body(true)))];
            e.admit_replayed(
                &defs,
                &[],
                &[],
                &state::TablesDelta::default(),
                false,
                exact,
            )
            .expect("the trusted path admits it");
            let g = &e.ev();
            let _op = g.machine.budget.operation(e.options.limits);
            super::def_hash(g, stitchwort_core::DefId(base)).unwrap()
        };
        let right = true;
        let kept = || {
            let mut def = identity_def("f", 0, Some(let_run_body(right)));
            def.hash = hash;
            [def]
        };
        let (r, added, _) = admit_defs(&kept(), &[], true, None);
        assert!(r.is_ok() && added == (1, 0), "{:?}", r.err().map(|b| b.0));
        let defs = |flag| {
            let mut def = identity_def("f", 0, Some(let_run_body(flag)));
            def.hash = hash;
            [def]
        };
        let (trusted, added, _) = admit_defs(&defs(!right), &[], false, None);
        assert!(trusted.is_ok() && added == (1, 0));
        let (checked, added, stats) = admit_defs(&defs(!right), &[], true, None);
        let Err(super::Bad(why)) = checked else {
            panic!("a run body the kernel gives back differently was kept");
        };
        assert!(why.contains("run body came out differently"), "{why}");
        assert_eq!(added, (0, 0), "the refused entry wasn't undone");
        assert_eq!(stats.refused_on_recheck, 1);
    }

    /// A carried entry's run body is type-checked on the trusted path: no
    /// hash covers it, so one another build's encoder wrote and this
    /// decoder misread would otherwise be installed and run. An exact entry
    /// (this build wrote it) takes it as written.
    #[test]
    fn a_carried_entry_on_the_trusted_path_is_refused_a_run_body_of_the_wrong_type() {
        use stitchwort_core::{Icit, Term};
        // `fun P p => P`: the right shape, but `P` isn't a proof of `P`.
        let wrong = Term::Lam(
            "P".into(),
            Icit::Explicit,
            std::rc::Rc::new(Term::Lam(
                "p".into(),
                Icit::Explicit,
                std::rc::Rc::new(Term::Var(1)),
                ProofMark::Proof,
            )),
            ProofMark::NotProof,
        );
        let admit = |run: &Term, exact| {
            let mut e = Elaborator::new();
            let base = e.kernel.env.def_count();
            let hit = super::Hit {
                exact,
                recheck: false,
                interface: false,
            };
            let hash = {
                let mut e = Elaborator::new();
                let defs = [identity_def("f", 0, None)];
                let exact = super::Hit {
                    exact: true,
                    recheck: false,
                    interface: false,
                };
                e.admit_replayed(
                    &defs,
                    &[],
                    &[],
                    &state::TablesDelta::default(),
                    false,
                    exact,
                )
                .expect("the trusted path admits it");
                let g = &e.ev();
                let _op = g.machine.budget.operation(e.options.limits);
                super::def_hash(g, stitchwort_core::DefId(base)).unwrap()
            };
            let mut def = identity_def("f", 0, Some(run.clone()));
            def.hash = hash;
            let result =
                e.admit_replayed(&[def], &[], &[], &state::TablesDelta::default(), false, hit);
            let added = e.kernel.env.def_count() - base;
            (result, added, e.session.cache_stats)
        };
        let (ok, added, _) = admit(&let_run_body(true), false);
        assert!(ok.is_ok() && added == 1, "{:?}", ok.err().map(|b| b.0));
        let (exact, added, _) = admit(&wrong, true);
        assert!(exact.is_ok() && added == 1, "an exact entry is taken as is");
        let (carried, added, stats) = admit(&wrong, false);
        let Err(super::Bad(why)) = carried else {
            panic!("a carried entry's run body was installed unchecked");
        };
        assert!(why.starts_with("refused:"), "{why}");
        assert_eq!(added, 0, "the refused entry wasn't undone");
        assert_eq!((stats.refused, stats.refused_on_recheck), (1, 0));
    }

    /// An entry of two definitions, a data type and a last definition the
    /// kernel refuses (a false theorem): nothing of it stays, the earlier
    /// definitions and the type included, on the checked path and when a
    /// test forces the refusal on the trusted one.
    #[test]
    fn a_refusal_part_way_through_an_entry_leaves_nothing_installed() {
        use std::rc::Rc;
        use stitchwort_core::{Icit, Sort, Term};
        let mut forged = identity_def("c", 2, None);
        forged.ty = Term::Pi(
            "P".into(),
            Icit::Explicit,
            Rc::new(Term::Sort(Sort::Prop)),
            Rc::new(Term::Var(0)),
            ProofMark::NotProof,
        );
        forged.body = Some(Term::Lam(
            "P".into(),
            Icit::Explicit,
            Rc::new(Term::Var(0)),
            ProofMark::NotProof,
        ));
        let defs = [
            identity_def("a", 0, None),
            identity_def("b", 1, None),
            forged,
        ];
        let ctor = super::CtorEntry {
            name: "MkBox".into(),
            fields: vec![("p".into(), Term::Sort(Sort::Prop))],
            field_sorts: vec![Sort::Type(0)],
            field_erased: vec![true],
            implicit: vec![false],
            result: Vec::new(),
            braced: false,
        };
        let datas = [data_entry("Box", 2, vec![ctor], None)];
        let (ok, added, _) = admit_defs(&defs, &datas, false, None);
        assert!(
            ok.is_ok() && added == (3, 1),
            "the trusted path installs all"
        );
        let (checked, added, stats) = admit_defs(&defs, &datas, true, None);
        let Err(super::Bad(why)) = checked else {
            panic!("a false theorem was kept");
        };
        assert!(why.starts_with("refused:"), "{why}");
        assert_eq!(added, (0, 0), "part of the refused entry stayed");
        assert_eq!(stats.refused_on_recheck, 1);
        // Forced after the data type, before the last definition.
        let (forced, added, _) = admit_defs(&defs, &datas, false, Some("Forged.Box"));
        assert!(forced.is_err());
        assert_eq!(added, (0, 0), "part of the forced refusal stayed");
    }

    /// `type Bad = MkBad (f: Bad -> Prop)`: a negative occurrence the
    /// trusted replay doesn't look for and checking it again refuses.
    #[test]
    fn checking_a_data_entry_again_refuses_a_type_that_isnt_positive() {
        use std::rc::Rc;
        use stitchwort_core::{DataId, Icit, Sort, Term};
        let entry = |hash| {
            let ctor = super::CtorEntry {
                name: "MkBad".into(),
                fields: vec![(
                    "f".into(),
                    Term::Pi(
                        "_".into(),
                        Icit::Explicit,
                        Rc::new(Term::Data(DataId(0), Vec::new())),
                        Rc::new(Term::Sort(Sort::Prop)),
                        ProofMark::Unknown,
                    ),
                )],
                field_sorts: vec![Sort::Type(0)],
                field_erased: vec![true],
                implicit: vec![false],
                result: Vec::new(),
                braced: false,
            };
            data_entry("Bad", 0, vec![ctor], hash)
        };
        let (trusted, added, _) = admit_data(entry, false, false);
        assert!(trusted.is_ok() && added == 1, "the trusted path refused it");
        let (checked, added, stats) = admit_data(entry, true, false);
        let Err(super::Bad(why)) = checked else {
            panic!("a type with a negative occurrence was kept");
        };
        assert!(why.starts_with("refused:"), "{why}");
        assert_eq!(added, 0, "the refused type wasn't undone");
        assert_eq!((stats.refused_on_recheck, stats.refused), (1, 0));
    }

    /// `loop: (P: Prop) -> P := fun P => loop P`: a proof of anything by
    /// looping. The trusted replay installs it; checking it again refuses it
    /// for not terminating.
    #[test]
    fn checking_a_group_again_refuses_one_that_doesnt_terminate() {
        use std::rc::Rc;
        use stitchwort_core::{DefId, Icit, Sort, Term};
        let looping = || {
            let mut looping = identity_def("loop", 0, None);
            looping.ty = Term::Pi(
                "P".into(),
                Icit::Explicit,
                Rc::new(Term::Sort(Sort::Prop)),
                Rc::new(Term::Var(0)),
                ProofMark::NotProof,
            );
            looping.body = Some(Term::Lam(
                "P".into(),
                Icit::Explicit,
                Rc::new(Term::App(
                    Rc::new(Term::Def(DefId(0))),
                    Rc::new(Term::Var(0)),
                    Icit::Explicit,
                )),
                ProofMark::NotProof,
            ));
            looping
        };
        let (trusted, added, _) = admit_defs(&[looping()], &[], false, None);
        assert!(
            trusted.is_ok() && added == (1, 0),
            "the trusted path refused it"
        );
        let (checked, added, stats) = admit_defs(&[looping()], &[], true, None);
        let Err(super::Bad(why)) = checked else {
            panic!("a looping proof was kept");
        };
        assert!(why.starts_with("refused:"), "{why}");
        assert_eq!(added, (0, 0), "the refused group wasn't undone");
        assert_eq!((stats.refused_on_recheck, stats.refused), (1, 0));
    }

    /// A primitive's entry, its type `ty`, for the tests below.
    fn primitive_entry(name: &str, path: &str, ty: stitchwort_core::Term) -> super::DefEntry {
        super::DefEntry {
            name: name.into(),
            path: path.into(),
            theorem: false,
            instance: false,
            fold: false,
            opaque: false,
            tailrec: false,
            primitive: true,
            unfolding: Vec::new(),
            span: forged_span(),
            ty,
            body: None,
            group: Vec::new(),
            run_body: None,
            hash: None,
        }
    }

    /// The trusted replay of `defs`, binding `bound`, in `e`, from a
    /// library file's entry (`library`) or a namespace's: its result, and
    /// whether the kernel's bindings and definitions are as they were
    /// before it.
    fn replay_primitives(
        e: &mut Elaborator,
        defs: &[super::DefEntry],
        bound: &[(u8, usize, Builtin)],
        library: bool,
    ) -> (Result<(), super::Bad>, bool) {
        let before = (e.kernel.bindings_dump(), e.kernel.env.def_count());
        let result = e.admit_replayed(
            defs,
            &[],
            bound,
            &state::TablesDelta::default(),
            library,
            super::Hit {
                exact: true,
                recheck: false,
                interface: false,
            },
        );
        let after = (e.kernel.bindings_dump(), e.kernel.env.def_count());
        (result, before == after)
    }

    /// An elaborator with the core, std but its Float file installed (so
    /// an entry replayed with `library` is a library file's, not the
    /// core's), and std's `Float`: its `isValid` and the record, copied
    /// from `std/Float/Float.sw`, so `Float` binds and its pin holds, but
    /// nothing after them, `Float.toText` included.
    fn with_float_but_no_to_text() -> Elaborator {
        use stitchwort_syntax::{SourceMap, parse_module};
        let mut sources = SourceMap::new();
        let core = sources.add("<prelude>", crate::prelude());
        let core = parse_module(core, crate::prelude()).expect("the core parses");
        let mut e = Elaborator::new();
        e.unit.loading_prelude = true;
        e.elaborate_module(&core);
        e.finish_core(crate::prelude()).expect("a complete core");
        // The rest of std, for the names the copy uses (`Nat.leq`).
        let files: Vec<(&str, &str)> = crate::library_files()
            .iter()
            .filter(|(path, _)| *path != "Float/Float.sw")
            .copied()
            .collect();
        let index = crate::library::LibraryIndex::build(crate::prelude(), &files, 8 << 20);
        e.install_library(std::sync::Arc::new(index.expect("an index")));
        let float = include_str!("../std/Float/Float.sw");
        let record = float
            .find("\ntype Float = ")
            .expect("Float.sw declares `Float`");
        let end = record + 1 + float[record + 1..].find('\n').expect("a line end");
        let text = &float[..end + 1];
        let file = sources.add("Float/Float.sw", text);
        let module = parse_module(file, text).expect("parses");
        e.unit.loading_prelude = true;
        let errors = e.elaborate_module(&module);
        assert!(errors.is_empty(), "{errors:?}");
        assert!(
            e.kernel.env.registry().data(Builtin::Float).is_some(),
            "`Float` isn't bound"
        );
        e
    }

    /// An equations segment for `Forged.f`, decoded, holding `defs` and
    /// `datas` and marking `done` made.
    fn segment(
        defs: Vec<super::DefEntry>,
        datas: Vec<super::DataEntry>,
        done: &[&str],
    ) -> super::Decoded {
        super::Decoded {
            defs,
            datas,
            bound: Vec::new(),
            times: Vec::new(),
            rest: super::Rest {
                tables: state::TablesDelta::marking_done(done),
                ..super::Rest::default()
            },
        }
    }

    /// What an equations segment may hold (`equations_entry`): its
    /// definition's equations, which it marks made. A data type, an
    /// instance or a segment that marks another definition made is
    /// refused, each for its own reason.
    #[test]
    fn an_equations_segment_holding_more_than_equations_is_refused() {
        let e = Elaborator::new();
        let why = |d: &super::Decoded| match e.segment_holds_only_equations("Forged.f", d) {
            Ok(()) => "admitted".to_string(),
            Err(super::Bad(why)) => why,
        };
        let eq = || identity_def("f.eq1", 0, None);
        assert_eq!(
            why(&segment(vec![eq()], Vec::new(), &["Forged.f"])),
            "admitted"
        );
        let data = data_entry("Box", 1, Vec::new(), None);
        assert!(
            why(&segment(vec![eq()], vec![data], &["Forged.f"])).contains("data types"),
            "a data type"
        );
        let instance = super::DefEntry {
            instance: true,
            ..eq()
        };
        assert!(
            why(&segment(vec![instance], Vec::new(), &["Forged.f"])).contains("instances"),
            "an instance"
        );
        assert!(
            why(&segment(vec![eq()], Vec::new(), &["Forged.g"])).contains("doesn't make"),
            "another definition's"
        );
    }

    /// `Float -> cod`, as `float::primitive_type` writes `toText`'s type.
    fn from_float(e: &Elaborator, cod: Builtin) -> stitchwort_core::Term {
        use std::rc::Rc;
        use stitchwort_core::{Icit, Term};
        let data = |b| Term::Data(e.kernel.env.registry().data(b).expect("bound"), Vec::new());
        Term::Pi(
            "x".into(),
            Icit::Explicit,
            Rc::new(data(Builtin::Float)),
            Rc::new(data(cod)),
            ProofMark::Unknown,
        )
    }

    /// A namespace's entry may hold no primitive: refused before anything
    /// reaches the kernel, whatever the primitive.
    #[test]
    fn a_namespace_entry_holding_a_primitive_is_refused() {
        let mut e = with_float_but_no_to_text();
        let ty = from_float(&e, Builtin::Text);
        let defs = [primitive_entry("Float.toText", "Std.Float.toText", ty)];
        let (result, undone) = replay_primitives(&mut e, &defs, &[], false);
        let super::Bad(why) = result.expect_err("a namespace's primitive was admitted");
        assert!(why.contains("a primitive outside the library"), "{why}");
        assert!(undone, "the refused entry left something behind");
    }

    /// A library file's entry may hold a float primitive only: one named
    /// as the core's (`Effect.Delay`) is refused by name, before any rule for it
    /// runs (the core's own rule would refuse it too, but the
    /// name is checked first).
    #[test]
    fn a_library_entry_holding_a_core_primitive_is_refused() {
        let mut e = with_float_but_no_to_text();
        let ty = stitchwort_core::Term::Sort(stitchwort_core::Sort::Type(0));
        let defs = [primitive_entry(
            "Effect.Delay",
            "Std.Float.Effect.Delay",
            ty,
        )];
        let (result, undone) = replay_primitives(&mut e, &defs, &[], true);
        let super::Bad(why) = result.expect_err("a core primitive was admitted");
        assert!(why.contains("isn't a primitive"), "{why}");
        assert!(undone, "the refused entry left something behind");
    }

    /// `Float.toText`'s type in an entry is compared with the one the
    /// compiler expects, not trusted: `Float -> Float` is refused and
    /// undone, and `Float -> Text`, in the same setting, is admitted and
    /// bound as the primitive.
    #[test]
    fn a_float_primitive_of_the_wrong_type_is_refused() {
        let mut e = with_float_but_no_to_text();
        let wrong = from_float(&e, Builtin::Float);
        let defs = [primitive_entry("Float.toText", "Std.Float.toText", wrong)];
        let bound = [(0, 0, Builtin::FloatToText)];
        let (result, undone) = replay_primitives(&mut e, &defs, &bound, true);
        let super::Bad(why) = result.expect_err("a mistyped `Float.toText` was admitted");
        assert!(
            why.contains("doesn't have the type the compiler expects"),
            "{why}"
        );
        assert!(undone, "the refused entry left something behind");
        let right = from_float(&e, Builtin::Text);
        let defs = [primitive_entry("Float.toText", "Std.Float.toText", right)];
        let id = stitchwort_core::DefId(e.kernel.env.def_count());
        let (result, _) = replay_primitives(&mut e, &defs, &bound, true);
        result.expect("the right type is admitted");
        assert!(e.kernel.env.builtins().float_primitive(id).is_some());
    }
}
