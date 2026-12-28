//! [`Tables`]: what the elaborator records about checked declarations that
//! later units read (docs/proposals/elaborator-state.md §4.2). A new table
//! that a later unit reads belongs here, and each mechanism over it is a
//! method that destructures `Tables`: [`Tables::mark`], [`Tables::rewind`],
//! [`Tables::encode_since`], [`Tables::decode`] (whose [`Delta`] is built
//! whole), [`Tables::replay`] and [`Tables::dump`]. So a field doesn't
//! compile until each says what it does with it, and a table of a kind
//! ([`super::table`]) has all of that supplied by its kind.
//!
//! `instances` and `helper_keys` are [`Logged`] (§4.8.2): a rewind's
//! checkpoint puts them back from their logs ([`Tables::logged`]). An
//! instance's row belongs to the unit of its definition, which alone may
//! write it ([`Instances`], §4.8.4); any unit may add a helper's key. A
//! check cache entry holds the new rows of the unit's write-set
//! ([`Writes`], §4.8.3).
//! `namespace_defs` and `prelude_defs` aren't in an entry: the replay of a
//! namespace sets its range from the definitions it admits, and the
//! prelude is never cached. A mark copies them (one row per project
//! namespace).

use std::collections::BTreeMap;
use std::ops::Range;
use std::rc::Rc;

use stitchwort_core::backend::DataFacts;
use stitchwort_core::globals::{FieldDefaults, HashKey, ParamDefaults, UpdateShown};
use stitchwort_core::js_repr::JsRepr;
use stitchwort_core::{DataId, DefId};
use stitchwort_syntax::Span;

use super::journal::{Logged, LoggedSet, Logs};
use super::owners::Owners;
use super::table::{Codec, Dump, GrowVec, Ids, OwnedBy, OwnedMark, Table, owned};
use crate::TestDecl;
use crate::cache::{Body, Encoding, Read};
use crate::effects::AbilityInfo;
use crate::interfaces::{InstanceInfo, InterfaceInfo};
use crate::lift::MatchColumns;
use crate::reading::ReadingInfo;
use crate::records::RecordInfo;
use crate::rewrite::RuleSet;

#[derive(Default)]
pub(crate) struct Tables {
    /// The tests declared, in the order they run.
    pub(crate) tests: GrowVec<TestDecl>,
    /// The abilities declared; `Global::Ability(i)` is the `i`th.
    pub(crate) abilities: Abilities,
    /// Every lifted helper so far, with its `match`, for naming the `match`
    /// in diagnostics instead of the helper (`Elaborator::explain_lifted`).
    /// A row whose helper is named `….%matchN` and isn't a theorem or an
    /// instance makes that helper a candidate for leaving out of its
    /// namespace's interface digest, and it is left out when only sealed
    /// proofs reach it (docs/proposals/interface-digest-cache.md C.1;
    /// `cache::Elaborator::digest_prep`). So nothing that scans this table
    /// or the definitions may let such a helper change a result another
    /// namespace's cache entry keeps, and no code may build a `%match` name
    /// to look one up. A new kind of helper pushed here with a `%match` name
    /// needs that question asked of it first.
    pub(crate) lifted: GrowVec<(DefId, Span)>,
    /// The equations the source implies that weren't generated, by key,
    /// with the reason: naming one is `E-NO-EQUATION` (D2176).
    pub(crate) equation_skips: GrowVec<(DefId, String, String)>,
    /// The library's and the core's definitions whose equations were made
    /// on demand (`Elaborator::ensure_equations`), by key.
    pub(crate) equations_done: GrowVec<String>,
    /// The record types declared so far (docs/proposals/records.md).
    pub(crate) records: OwnedBy<DataId, RecordInfo>,
    /// The interfaces declared so far (docs/proposals/interfaces.md §5.1).
    pub(crate) interfaces: OwnedBy<DataId, InterfaceInfo>,
    /// The module that declared each data type (§5.6 rule 1).
    pub(crate) data_owners: OwnedBy<DataId, String>,
    /// Why `DecEq` isn't derived for a data type or record, for the note
    /// when `==` is used on it (`derive.rs`).
    pub(crate) no_eq: OwnedBy<DataId, String>,
    /// The same for `Show` (`derive_show.rs`).
    pub(crate) no_show: OwnedBy<DataId, String>,
    /// The same for `Ord` (`derive_ord.rs`).
    pub(crate) no_ord: OwnedBy<DataId, String>,
    /// The same for `Finite` (`derive_finite.rs`).
    pub(crate) no_finite: OwnedBy<DataId, String>,
    /// Why a `Prop` record has no derived decision (`derive_decide.rs`), for
    /// the note when one is wanted.
    pub(crate) no_decide: OwnedBy<DataId, String>,
    /// Each `abstract type`'s home, as a key prefix without its dot: the
    /// namespace it was declared in (`Aoc.Year2025.Day08`), or in the
    /// library the type's own key (`Bag`). Declarations whose keys are
    /// under it may use the type's representation (`abstract.rs`). Not in
    /// any content hash; in the declaring unit's interface digest, as
    /// everything here is.
    pub(crate) abstract_homes: OwnedBy<DataId, String>,
    /// The `D.All` generated for each container of the program a nested
    /// type is in, by container (`derive_induct.rs`).
    pub(crate) generated_alls: OwnedBy<DataId, DefId>,
    /// Each lifted `match`'s helper's parameters it matches (SW-1074).
    pub(crate) match_columns: OwnedBy<DefId, Rc<MatchColumns>>,
    /// The `@[reading]` theorems, by theorem (`reading.rs`): what each
    /// test reads as.
    pub(crate) readings: OwnedBy<DefId, Rc<ReadingInfo>>,
    /// The definitions checked again with their bare row variables total
    /// (D1215), for their body or their signature, with where the first check
    /// failed.
    pub(crate) total_rows: OwnedBy<DefId, Span>,
    /// The `rules` declarations, by the definition each declares: its
    /// rules, other sets already put in their place (`rewrite/repeatedly.rs`).
    pub(crate) rule_sets: OwnedBy<DefId, Rc<RuleSet>>,
    /// The theorems marked `@[walk]`, `@[walk.bind]`, `@[walk.done]` or
    /// `@[walk.weaken]`, by theorem: which, and where it was written
    /// (`walk.rs`).
    pub(crate) walk_tags: OwnedBy<DefId, (String, Span)>,
    /// The definitions marked `@[shared.read "…"]`, `@[shared.write "…"]` or
    /// `@[shared.whole "…"]`: which, and what they share (`lint_split.rs`).
    pub(crate) shared_marks: OwnedBy<DefId, (String, String)>,
    /// What the definitions marked `@[auto.help "…"]` say where an automatic
    /// argument of a call of theirs can't be settled ([`Elaborator::auto_help`]).
    pub(crate) auto_helps: OwnedBy<DefId, String>,
    /// The definitions that make a split write (`L-SPLIT-TRANSACTION`), or run
    /// one, and that their own namespace runs with nothing making it one step
    /// but may be right in another's: what is shared, and the name of the
    /// definition that reads and then writes (`lint_split.rs`).
    pub(crate) split_handed: OwnedBy<DefId, (String, String)>,
    /// Each definition's declared time function (`@[time]`, `crate::time`).
    pub(crate) declared_times: OwnedBy<DefId, DefId>,
    /// A data type's fields' default values (docs/proposals/named-arguments.md
    /// §5.1, §5.2): for each constructor and field, the generated helper that
    /// computes the default, if it has one. Set once the type is admitted (or
    /// replayed); a type without defaults has no row. Never hashed (D1099) and
    /// never seen by the kernel: the elaborator reads it for literals that leave
    /// fields out, and the JS backend ([`stitchwort_core::backend`]) for decoders
    /// that fill absent properties (§5.3).
    pub(crate) field_defaults: OwnedBy<DataId, Rc<FieldDefaults>>,
    /// The default values of a definition's header's parameters,
    /// `(step: Nat := 1)` (docs/proposals/signature-defaults.md §7.1): the
    /// header's length and each parameter's helper. Never hashed; the kernel
    /// never reads it. The printer reads it through the elaborator's `Shown`.
    pub(crate) param_defaults: OwnedBy<DefId, Rc<ParamDefaults>>,
    /// For the helper a record update `{ x | f = s }` of a type with several
    /// constructors is lifted to: how the printer shows a call of it, as the
    /// update. Only messages read it (through the elaborator's `Shown`), so
    /// it isn't hashed.
    pub(crate) update_shown: OwnedBy<DefId, Rc<UpdateShown>>,
    /// How a data type crosses the JS boundary, when `js.*` attributes on it
    /// say (docs/proposals/attributes.md §4.6): resolved and checked once the
    /// type is final. A type without them has no row; the backend resolves
    /// its default when an export reaches it. Not hashed (D598); the kernel
    /// never sees it.
    pub(crate) js_repr: OwnedBy<DataId, Rc<JsRepr>>,
    /// The failed definitions the elaborator gave up on because they, or
    /// something they use, have an open goal (`?`,
    /// docs/proposals/lsp-goal-holes.md) rather than an error. To the kernel
    /// they're failed like any other: only how they're reported differs
    /// (*unfinished*, not "has errors"). Never in an entry: a unit with one
    /// isn't cached.
    pub(crate) unfinished_defs: OwnedBy<DefId, ()>,
    /// The same for data types.
    pub(crate) unfinished_datas: OwnedBy<DataId, ()>,
    /// The global instances, by interface and head (interfaces.md §5.6).
    pub(crate) instances: Instances,
    /// Every local definition's key, so dot notation never finds one
    /// (docs/proposals/syntax-conveniences.md §3.6).
    pub(crate) helper_keys: HelperKeys,
    /// In a project: the definitions each namespace checked so far made.
    pub(crate) namespace_defs: BTreeMap<String, Range<usize>>,
    /// How many definitions the prelude made.
    pub(crate) prelude_defs: usize,
}

/// The abilities table: a [`GrowVec`] whose every read is one question to
/// the read recorder, [`crate::reads::Ask::Abilities`], answered with the
/// whole table (`cache/shadow.rs`), rather than a scan. Abilities are few
/// and rarely added, and every reader looks an ability up by index or by
/// its operation type, so the table changing is what can change a read.
#[derive(Default)]
pub(crate) struct Abilities(GrowVec<AbilityInfo>);

impl std::ops::Deref for Abilities {
    type Target = [AbilityInfo];
    fn deref(&self) -> &[AbilityInfo] {
        crate::reads::note(|| crate::reads::Ask::Abilities, || [0; 32]);
        self.0.rows_unrecorded()
    }
}

impl Abilities {
    pub(crate) fn push(&mut self, row: AbilityInfo) {
        self.0.push(row);
    }

    /// How many abilities there are: not a read of any.
    pub(crate) fn count(&self) -> usize {
        self.0.count()
    }

    /// Every row, not noted: for the shadow's answer.
    pub(crate) fn rows_unrecorded(&self) -> &[AbilityInfo] {
        self.0.rows_unrecorded()
    }
}

impl Table for Abilities {
    type Mark = usize;
    type Rows = Vec<AbilityInfo>;

    fn mark(&self, ids: Ids) -> usize {
        self.0.mark(ids)
    }

    fn rewind(&mut self, m: &usize) {
        self.0.rewind(m);
    }

    fn encode_since(&self, m: &usize, e: &mut Encoding<'_>) -> Result<(), String> {
        self.0.encode_since(m, e)
    }

    fn decode(b: &mut Body<'_>) -> Read<Vec<AbilityInfo>> {
        GrowVec::<AbilityInfo>::decode(b)
    }

    fn replay(&mut self, rows: Vec<AbilityInfo>, owners: &Owners) {
        self.0.replay(rows, owners);
    }

    fn dump(&self, name: &str, out: &mut String) {
        self.0.dump(name, out);
    }
}

/// Where [`Tables`] are: for a rewind, or for the rows a unit's check
/// cache entry holds.
pub(crate) struct Mark {
    tests: usize,
    abilities: usize,
    lifted: usize,
    equation_skips: usize,
    equations_done: usize,
    records: OwnedMark,
    interfaces: OwnedMark,
    data_owners: OwnedMark,
    no_eq: OwnedMark,
    no_show: OwnedMark,
    no_ord: OwnedMark,
    no_finite: OwnedMark,
    no_decide: OwnedMark,
    abstract_homes: OwnedMark,
    generated_alls: OwnedMark,
    match_columns: OwnedMark,
    readings: OwnedMark,
    total_rows: OwnedMark,
    rule_sets: OwnedMark,
    walk_tags: OwnedMark,
    shared_marks: OwnedMark,
    auto_helps: OwnedMark,
    split_handed: OwnedMark,
    declared_times: OwnedMark,
    field_defaults: OwnedMark,
    param_defaults: OwnedMark,
    update_shown: OwnedMark,
    js_repr: OwnedMark,
    unfinished_defs: OwnedMark,
    unfinished_datas: OwnedMark,
    namespace_defs: BTreeMap<String, Range<usize>>,
    prelude_defs: usize,
}

/// What a check cache entry holds of [`Tables`], read back.
#[derive(Default)]
pub(crate) struct Delta {
    pub(crate) tests: Vec<TestDecl>,
    pub(crate) abilities: Vec<AbilityInfo>,
    lifted: Vec<(DefId, Span)>,
    equation_skips: Vec<(DefId, String, String)>,
    equations_done: Vec<String>,
    records: Vec<(DataId, RecordInfo)>,
    interfaces: Vec<(DataId, InterfaceInfo)>,
    data_owners: Vec<(DataId, String)>,
    no_eq: Vec<(DataId, String)>,
    no_show: Vec<(DataId, String)>,
    no_ord: Vec<(DataId, String)>,
    no_finite: Vec<(DataId, String)>,
    no_decide: Vec<(DataId, String)>,
    abstract_homes: Vec<(DataId, String)>,
    generated_alls: Vec<(DataId, DefId)>,
    match_columns: Vec<(DefId, Rc<MatchColumns>)>,
    readings: Vec<(DefId, Rc<ReadingInfo>)>,
    total_rows: Vec<(DefId, Span)>,
    rule_sets: Vec<(DefId, Rc<RuleSet>)>,
    walk_tags: Vec<(DefId, (String, Span))>,
    shared_marks: Vec<(DefId, (String, String))>,
    auto_helps: Vec<(DefId, String)>,
    split_handed: Vec<(DefId, (String, String))>,
    declared_times: Vec<(DefId, DefId)>,
    field_defaults: Vec<(DataId, Rc<FieldDefaults>)>,
    param_defaults: Vec<(DefId, Rc<ParamDefaults>)>,
    update_shown: Vec<(DefId, Rc<UpdateShown>)>,
    js_repr: Vec<(DataId, Rc<JsRepr>)>,
    instances: Vec<((DataId, DataId), InstanceInfo)>,
    helper_keys: Vec<String>,
}

impl Delta {
    /// The keys whose deferred equations the entry says it made.
    pub(crate) fn equations_done(&self) -> &[String] {
        &self.equations_done
    }

    /// For tests: rows saying `keys`' equations were made, and nothing else.
    #[cfg(test)]
    pub(crate) fn marking_done(keys: &[&str]) -> Self {
        Delta {
            equations_done: keys.iter().map(|k| k.to_string()).collect(),
            ..Delta::default()
        }
    }

    /// Whether the entry adds instances.
    pub(crate) fn has_instances(&self) -> bool {
        !self.instances.is_empty()
    }

    /// The helpers of the parameter defaults the entry holds: the kernel
    /// marks them ([`stitchwort_core::check::mark_param_default`]) as it
    /// admits them.
    pub(crate) fn param_default_helpers(&self) -> impl Iterator<Item = DefId> + '_ {
        self.param_defaults
            .iter()
            .flat_map(|(_, table)| table.params.iter().flatten().map(|p| p.helper))
    }
}

impl Mark {
    /// How many tests there were.
    pub(crate) fn tests(&self) -> usize {
        self.tests
    }

    /// How many lifted helpers there were.
    pub(crate) fn lifted(&self) -> usize {
        self.lifted
    }
}

impl Tables {
    /// Whether definition `id` or data type `d` (as `key`) is one the
    /// elaborator gave up on for an open goal.
    pub(crate) fn is_unfinished(&self, key: HashKey) -> bool {
        match key {
            HashKey::Def(id) => self.unfinished_defs.contains_key(&id),
            HashKey::Data(d) => self.unfinished_datas.contains_key(&d),
        }
    }

    /// The rows of the declaration `key` in every table keyed by a
    /// declaration, as dumped: what a read of its rows (row R of
    /// docs/proposals/cache-end-state.md §4.3) could learn. A new table of
    /// that kind must be added here, which the pattern makes sure of.
    pub(crate) fn row_dump(&self, key: HashKey) -> String {
        let Tables {
            records,
            interfaces,
            data_owners,
            no_eq,
            no_show,
            no_ord,
            no_finite,
            no_decide,
            abstract_homes,
            generated_alls,
            match_columns,
            readings,
            total_rows,
            rule_sets,
            walk_tags,
            shared_marks,
            auto_helps,
            split_handed,
            declared_times,
            field_defaults,
            param_defaults,
            update_shown,
            js_repr,
            unfinished_defs,
            unfinished_datas,
            // Not keyed by a declaration: their reads are scans, or (the
            // instances) their own questions.
            tests: _,
            abilities: _,
            lifted: _,
            equation_skips: _,
            equations_done: _,
            instances: _,
            helper_keys: _,
            namespace_defs: _,
            prelude_defs: _,
        } = self;
        let mut out = String::new();
        match key {
            HashKey::Def(id) => {
                match_columns.dump_row(id, "match_columns", &mut out);
                readings.dump_row(id, "readings", &mut out);
                total_rows.dump_row(id, "total_rows", &mut out);
                rule_sets.dump_row(id, "rule_sets", &mut out);
                walk_tags.dump_row(id, "walk_tags", &mut out);
                shared_marks.dump_row(id, "shared_marks", &mut out);
                auto_helps.dump_row(id, "auto_helps", &mut out);
                split_handed.dump_row(id, "split_handed", &mut out);
                declared_times.dump_row(id, "declared_times", &mut out);
                param_defaults.dump_row(id, "param_defaults", &mut out);
                update_shown.dump_row(id, "update_shown", &mut out);
                unfinished_defs.dump_row(id, "unfinished_defs", &mut out);
            }
            HashKey::Data(d) => {
                records.dump_row(d, "records", &mut out);
                interfaces.dump_row(d, "interfaces", &mut out);
                data_owners.dump_row(d, "data_owners", &mut out);
                no_eq.dump_row(d, "no_eq", &mut out);
                no_show.dump_row(d, "no_show", &mut out);
                no_ord.dump_row(d, "no_ord", &mut out);
                no_finite.dump_row(d, "no_finite", &mut out);
                no_decide.dump_row(d, "no_decide", &mut out);
                abstract_homes.dump_row(d, "abstract_homes", &mut out);
                generated_alls.dump_row(d, "generated_alls", &mut out);
                field_defaults.dump_row(d, "field_defaults", &mut out);
                js_repr.dump_row(d, "js_repr", &mut out);
                unfinished_datas.dump_row(d, "unfinished_datas", &mut out);
            }
        }
        out
    }

    /// Every interface, to find the one that declared method or projection
    /// `def`. An interface's methods and projections are declared with it,
    /// so the answer is fixed once `def` is: a read of `def` to the read
    /// recorder, not a scan.
    pub(crate) fn interfaces_declaring(
        &self,
        def: DefId,
    ) -> impl Iterator<Item = (&DataId, &InterfaceInfo)> {
        crate::reads::note_row(HashKey::Def(def));
        self.interfaces.rows_unrecorded().iter()
    }

    /// Where the `match` that helper `def` was lifted from is, if `def` is
    /// a lifted helper. A helper's row is pushed by the component that
    /// declares it, so the answer is fixed once `def` is: a read of `def`
    /// to the read recorder, not a scan.
    pub(crate) fn lifted_from(&self, def: DefId) -> Option<Span> {
        crate::reads::note_row(HashKey::Def(def));
        (self.lifted.rows_unrecorded().iter())
            .find(|(id, _)| *id == def)
            .map(|(_, span)| *span)
    }

    /// Every abstract type's home: one question to the read recorder
    /// ([`crate::reads::Ask::AbstractHomes`]), whatever is looked up in it.
    pub(crate) fn abstract_homes_all(
        &self,
    ) -> &stitchwort_core::collections::HashMap<DataId, String> {
        crate::reads::note(|| crate::reads::Ask::AbstractHomes, || [0; 32]);
        self.abstract_homes.rows_unrecorded()
    }

    /// How many declarations are unfinished.
    pub(crate) fn unfinished_count(&self) -> usize {
        self.unfinished_defs.len() + self.unfinished_datas.len()
    }

    /// Where the tables are, with `ids` declarations made so far.
    pub(crate) fn mark(&self, ids: Ids) -> Mark {
        let Tables {
            tests,
            abilities,
            lifted,
            equation_skips,
            equations_done,
            records,
            interfaces,
            data_owners,
            no_eq,
            no_show,
            no_ord,
            no_finite,
            no_decide,
            abstract_homes,
            generated_alls,
            match_columns,
            readings,
            total_rows,
            rule_sets,
            walk_tags,
            shared_marks,
            auto_helps,
            split_handed,
            declared_times,
            field_defaults,
            param_defaults,
            update_shown,
            js_repr,
            unfinished_defs,
            unfinished_datas,
            // Logged ([`Tables::logged`]).
            instances: _,
            helper_keys: _,
            namespace_defs,
            prelude_defs,
        } = self;
        Mark {
            tests: tests.mark(ids),
            abilities: abilities.mark(ids),
            lifted: lifted.mark(ids),
            equation_skips: equation_skips.mark(ids),
            equations_done: equations_done.mark(ids),
            records: records.mark(ids),
            interfaces: interfaces.mark(ids),
            data_owners: data_owners.mark(ids),
            no_eq: no_eq.mark(ids),
            no_show: no_show.mark(ids),
            no_ord: no_ord.mark(ids),
            no_finite: no_finite.mark(ids),
            no_decide: no_decide.mark(ids),
            abstract_homes: abstract_homes.mark(ids),
            generated_alls: generated_alls.mark(ids),
            match_columns: match_columns.mark(ids),
            readings: readings.mark(ids),
            total_rows: total_rows.mark(ids),
            rule_sets: rule_sets.mark(ids),
            walk_tags: walk_tags.mark(ids),
            shared_marks: shared_marks.mark(ids),
            auto_helps: auto_helps.mark(ids),
            split_handed: split_handed.mark(ids),
            declared_times: declared_times.mark(ids),
            field_defaults: field_defaults.mark(ids),
            param_defaults: param_defaults.mark(ids),
            update_shown: update_shown.mark(ids),
            js_repr: js_repr.mark(ids),
            unfinished_defs: unfinished_defs.mark(ids),
            unfinished_datas: unfinished_datas.mark(ids),
            namespace_defs: namespace_defs.clone(),
            prelude_defs: *prelude_defs,
        }
    }

    /// Forgets the rows a lifted helper has of its own (`lift.rs`), for the
    /// definitions numbered `defs` and up: a failed attempt's helpers, whose
    /// numbers the next attempt's reuse.
    pub(crate) fn forget_helpers_from(&mut self, defs: usize) {
        self.lifted.retain(|(id, _)| id.0 < defs);
        self.match_columns.forget_from(defs);
        self.update_shown.forget_from(defs);
        self.unfinished_defs.forget_from(defs);
    }

    /// Back to `m`.
    pub(crate) fn rewind(&mut self, m: &Mark) {
        let Tables {
            tests,
            abilities,
            lifted,
            equation_skips,
            equations_done,
            records,
            interfaces,
            data_owners,
            no_eq,
            no_show,
            no_ord,
            no_finite,
            no_decide,
            abstract_homes,
            generated_alls,
            match_columns,
            readings,
            total_rows,
            rule_sets,
            walk_tags,
            shared_marks,
            auto_helps,
            split_handed,
            declared_times,
            field_defaults,
            param_defaults,
            update_shown,
            js_repr,
            unfinished_defs,
            unfinished_datas,
            // Put back by the journal.
            instances: _,
            helper_keys: _,
            namespace_defs,
            prelude_defs,
        } = self;
        tests.rewind(&m.tests);
        abilities.rewind(&m.abilities);
        lifted.rewind(&m.lifted);
        equation_skips.rewind(&m.equation_skips);
        equations_done.rewind(&m.equations_done);
        records.rewind(&m.records);
        interfaces.rewind(&m.interfaces);
        data_owners.rewind(&m.data_owners);
        no_eq.rewind(&m.no_eq);
        no_show.rewind(&m.no_show);
        no_ord.rewind(&m.no_ord);
        no_finite.rewind(&m.no_finite);
        no_decide.rewind(&m.no_decide);
        abstract_homes.rewind(&m.abstract_homes);
        generated_alls.rewind(&m.generated_alls);
        match_columns.rewind(&m.match_columns);
        readings.rewind(&m.readings);
        total_rows.rewind(&m.total_rows);
        rule_sets.rewind(&m.rule_sets);
        walk_tags.rewind(&m.walk_tags);
        shared_marks.rewind(&m.shared_marks);
        auto_helps.rewind(&m.auto_helps);
        split_handed.rewind(&m.split_handed);
        declared_times.rewind(&m.declared_times);
        field_defaults.rewind(&m.field_defaults);
        param_defaults.rewind(&m.param_defaults);
        update_shown.rewind(&m.update_shown);
        js_repr.rewind(&m.js_repr);
        unfinished_defs.rewind(&m.unfinished_defs);
        unfinished_datas.rewind(&m.unfinished_datas);
        *namespace_defs = m.namespace_defs.clone();
        *prelude_defs = m.prelude_defs;
    }

    /// Writes what the unit being encoded added since `m`, and the new rows
    /// of its write-set `writes` of the logged tables, in the entry
    /// format's order (`cache::FORMAT`), which puts a part that isn't a
    /// table between them: `extensions`, the extensions the namespace
    /// declares (before the tests).
    pub(crate) fn encode_since(
        &self,
        m: &Mark,
        writes: &Writes<'_>,
        e: &mut Encoding<'_>,
        extensions: impl FnOnce(&mut Encoding<'_>),
    ) -> Result<(), String> {
        let Tables {
            tests,
            abilities,
            lifted,
            equation_skips,
            equations_done,
            records,
            interfaces,
            data_owners,
            no_eq,
            no_show,
            no_ord,
            no_finite,
            no_decide,
            abstract_homes,
            generated_alls,
            match_columns,
            readings,
            total_rows,
            rule_sets,
            walk_tags,
            shared_marks,
            auto_helps,
            split_handed,
            declared_times,
            field_defaults,
            param_defaults,
            update_shown,
            js_repr,
            // Not in an entry (see the field's comment).
            unfinished_defs: _,
            unfinished_datas: _,
            instances,
            helper_keys,
            // Not in an entry (see the module's comment).
            namespace_defs: _,
            prelude_defs: _,
        } = self;
        // A unit adds instances; one that changed or removed an older one
        // (which [`Instances`] stops) can't be cached.
        let mut new: Vec<(&(DataId, DataId), &InstanceInfo)> = Vec::new();
        for &(k, old) in &writes.instances {
            match (old, instances.get(k)) {
                (None, Some(now)) => new.push((k, now)),
                (None, None) => {}
                (Some(old), Some(now)) if (old.def, old.valid) == (now.def, now.valid) => {}
                (Some(_), _) => return Err("an instance from before changed".to_string()),
            }
        }
        let mut helpers: Vec<&String> = Vec::new();
        for &(k, old) in &writes.helper_keys {
            match (old, helper_keys.contains_key(k)) {
                (None, true) => helpers.push(k),
                (None, false) | (Some(()), true) => {}
                (Some(()), false) => {
                    return Err("a helper's key from before was removed".to_string());
                }
            }
        }
        records.encode_since(&m.records, e)?;
        field_defaults.encode_since(&m.field_defaults, e)?;
        param_defaults.encode_since(&m.param_defaults, e)?;
        update_shown.encode_owned_since(&m.update_shown, e)?;
        js_repr.encode_since(&m.js_repr, e)?;
        interfaces.encode_since(&m.interfaces, e)?;
        // As they were made, by the definition, which is the unit's own. Not
        // by interface and head: those may be other units', and their
        // numbers say what the session loaded first (SW-9003).
        new.sort_by_key(|(_, info)| info.def.0);
        e.count(new.len());
        for (k, info) in new {
            k.encode(e);
            info.encode(e);
        }
        data_owners.encode_since(&m.data_owners, e)?;
        no_eq.encode_since(&m.no_eq, e)?;
        no_show.encode_since(&m.no_show, e)?;
        no_ord.encode_since(&m.no_ord, e)?;
        no_finite.encode_since(&m.no_finite, e)?;
        no_decide.encode_since(&m.no_decide, e)?;
        abstract_homes.encode_since(&m.abstract_homes, e)?;
        generated_alls.encode_generated_since(&m.generated_alls, e)?;
        abilities.encode_since(&m.abilities, e)?;
        // A lifted helper's rows here are its own (`lifted`,
        // `match_columns`, `update_shown`): the interface digest leaves them
        // out with a helper only sealed proofs reach (cache::DigestPlan).
        lifted.encode_owned_since(m.lifted, e, |&(id, _)| id)?;
        match_columns.encode_owned_since(&m.match_columns, e)?;
        readings.encode_since(&m.readings, e)?;
        helpers.retain(|k| e.keeps_key(k));
        helpers.sort();
        e.count(helpers.len());
        for k in helpers {
            k.encode(e);
        }
        // A skipped equation's row is its definition's own: one private to a
        // proof (D3736), which nothing outside can name, takes it along.
        let skips: Vec<&(DefId, String, String)> = (equation_skips.since(m.equation_skips).iter())
            .filter(|(id, ..)| e.keeps_owned_row(*id))
            .collect();
        e.count(skips.len());
        for row in skips {
            e.candidate_row(row.0);
            row.encode(e);
            e.row_end();
        }
        equations_done.encode_since(&m.equations_done, e)?;
        total_rows.encode_since(&m.total_rows, e)?;
        rule_sets.encode_since(&m.rule_sets, e)?;
        walk_tags.encode_since(&m.walk_tags, e)?;
        shared_marks.encode_since(&m.shared_marks, e)?;
        auto_helps.encode_since(&m.auto_helps, e)?;
        split_handed.encode_since(&m.split_handed, e)?;
        declared_times.encode_since(&m.declared_times, e)?;
        extensions(e);
        tests.encode_since(&m.tests, e)?;
        Ok(())
    }

    /// Reads what [`Tables::encode_since`] wrote, with the part between
    /// the tables read by `extensions`.
    pub(crate) fn decode(
        b: &mut Body<'_>,
        extensions: impl FnOnce(&mut Body<'_>) -> Read<()>,
    ) -> Read<Delta> {
        let records = OwnedBy::decode(b)?;
        let field_defaults = OwnedBy::decode(b)?;
        let param_defaults = OwnedBy::decode(b)?;
        let update_shown = OwnedBy::decode(b)?;
        let js_repr = OwnedBy::decode(b)?;
        let interfaces = OwnedBy::decode(b)?;
        let n = b.count()?;
        let instances = (0..n)
            .map(|_| Ok((Codec::decode(b)?, Codec::decode(b)?)))
            .collect::<Read<_>>()?;
        let data_owners = OwnedBy::decode(b)?;
        let no_eq = OwnedBy::decode(b)?;
        let no_show = OwnedBy::decode(b)?;
        let no_ord = OwnedBy::decode(b)?;
        let no_finite = OwnedBy::decode(b)?;
        let no_decide = OwnedBy::decode(b)?;
        let abstract_homes = OwnedBy::decode(b)?;
        let generated_alls = OwnedBy::decode(b)?;
        let abilities = GrowVec::decode(b)?;
        let lifted = GrowVec::decode(b)?;
        let match_columns = OwnedBy::decode(b)?;
        let readings = OwnedBy::decode(b)?;
        let n = b.count()?;
        let helper_keys = (0..n).map(|_| String::decode(b)).collect::<Read<_>>()?;
        let equation_skips = GrowVec::decode(b)?;
        let equations_done = GrowVec::decode(b)?;
        let total_rows = OwnedBy::decode(b)?;
        let rule_sets = OwnedBy::decode(b)?;
        let walk_tags = OwnedBy::decode(b)?;
        let shared_marks = OwnedBy::decode(b)?;
        let auto_helps = OwnedBy::decode(b)?;
        let split_handed = OwnedBy::decode(b)?;
        let declared_times = OwnedBy::decode(b)?;
        extensions(b)?;
        let tests = GrowVec::decode(b)?;
        Ok(Delta {
            tests,
            abilities,
            lifted,
            equation_skips,
            equations_done,
            records,
            interfaces,
            data_owners,
            no_eq,
            no_show,
            no_ord,
            no_finite,
            no_decide,
            abstract_homes,
            generated_alls,
            match_columns,
            readings,
            total_rows,
            rule_sets,
            walk_tags,
            shared_marks,
            auto_helps,
            split_handed,
            declared_times,
            field_defaults,
            param_defaults,
            update_shown,
            js_repr,
            instances,
            helper_keys,
        })
    }

    /// Adds what an entry holds, read back.
    pub(crate) fn replay(&mut self, d: Delta, owners: &Owners) {
        let Tables {
            tests,
            abilities,
            lifted,
            equation_skips,
            equations_done,
            records,
            interfaces,
            data_owners,
            no_eq,
            no_show,
            no_ord,
            no_finite,
            no_decide,
            abstract_homes,
            generated_alls,
            match_columns,
            readings,
            total_rows,
            rule_sets,
            walk_tags,
            shared_marks,
            auto_helps,
            split_handed,
            declared_times,
            field_defaults,
            param_defaults,
            update_shown,
            js_repr,
            // Not in an entry.
            unfinished_defs: _,
            unfinished_datas: _,
            instances,
            helper_keys,
            // Set by the replay of a namespace (`replay_namespace`).
            namespace_defs: _,
            prelude_defs: _,
        } = self;
        let Delta {
            tests: d_tests,
            abilities: d_abilities,
            lifted: d_lifted,
            equation_skips: d_equation_skips,
            equations_done: d_equations_done,
            records: d_records,
            interfaces: d_interfaces,
            data_owners: d_data_owners,
            no_eq: d_no_eq,
            no_show: d_no_show,
            no_ord: d_no_ord,
            no_finite: d_no_finite,
            no_decide: d_no_decide,
            abstract_homes: d_abstract_homes,
            generated_alls: d_generated_alls,
            match_columns: d_match_columns,
            readings: d_readings,
            total_rows: d_total_rows,
            rule_sets: d_rule_sets,
            walk_tags: d_walk_tags,
            shared_marks: d_shared_marks,
            auto_helps: d_auto_helps,
            split_handed: d_split_handed,
            declared_times: d_declared_times,
            field_defaults: d_field_defaults,
            param_defaults: d_param_defaults,
            update_shown: d_update_shown,
            js_repr: d_js_repr,
            instances: d_instances,
            helper_keys: d_helper_keys,
        } = d;
        tests.replay(d_tests, owners);
        abilities.replay(d_abilities, owners);
        lifted.replay(d_lifted, owners);
        equation_skips.replay(d_equation_skips, owners);
        equations_done.replay(d_equations_done, owners);
        records.replay(d_records, owners);
        interfaces.replay(d_interfaces, owners);
        data_owners.replay(d_data_owners, owners);
        no_eq.replay(d_no_eq, owners);
        no_show.replay(d_no_show, owners);
        no_ord.replay(d_no_ord, owners);
        no_finite.replay(d_no_finite, owners);
        no_decide.replay(d_no_decide, owners);
        abstract_homes.replay(d_abstract_homes, owners);
        generated_alls.replay(d_generated_alls, owners);
        match_columns.replay(d_match_columns, owners);
        readings.replay(d_readings, owners);
        total_rows.replay(d_total_rows, owners);
        rule_sets.replay(d_rule_sets, owners);
        walk_tags.replay(d_walk_tags, owners);
        shared_marks.replay(d_shared_marks, owners);
        auto_helps.replay(d_auto_helps, owners);
        split_handed.replay(d_split_handed, owners);
        declared_times.replay(d_declared_times, owners);
        field_defaults.replay(d_field_defaults, owners);
        param_defaults.replay(d_param_defaults, owners);
        update_shown.replay(d_update_shown, owners);
        js_repr.replay(d_js_repr, owners);
        for (k, info) in d_instances {
            instances.insert(owners, k, info);
        }
        for k in d_helper_keys {
            helper_keys.add(k);
        }
    }

    /// The whole of every table, for the canonical dump.
    pub(crate) fn dump(&self, out: &mut String) {
        let Tables {
            tests,
            abilities,
            lifted,
            equation_skips,
            equations_done,
            records,
            interfaces,
            data_owners,
            no_eq,
            no_show,
            no_ord,
            no_finite,
            no_decide,
            abstract_homes,
            generated_alls,
            match_columns,
            readings,
            total_rows,
            rule_sets,
            walk_tags,
            shared_marks,
            auto_helps,
            split_handed,
            declared_times,
            field_defaults,
            param_defaults,
            update_shown,
            js_repr,
            unfinished_defs,
            unfinished_datas,
            instances,
            helper_keys,
            namespace_defs,
            prelude_defs,
        } = self;
        records.dump("record", out);
        interfaces.dump("interface", out);
        data_owners.dump("owner", out);
        no_eq.dump("no_eq", out);
        no_show.dump("no_show", out);
        no_ord.dump("no_ord", out);
        no_finite.dump("no_finite", out);
        no_decide.dump("no_decide", out);
        abstract_homes.dump("abstract_homes", out);
        generated_alls.dump("generated_all", out);
        match_columns.dump("match columns", out);
        readings.dump("reading", out);
        total_rows.dump("total_row", out);
        rule_sets.dump("rule_set", out);
        walk_tags.dump("walk_tag", out);
        shared_marks.dump("shared_mark", out);
        auto_helps.dump("auto_help", out);
        split_handed.dump("split_handed", out);
        declared_times.dump("declared_time", out);
        field_defaults.dump("field defaults", out);
        param_defaults.dump("param defaults", out);
        update_shown.dump("update shown", out);
        js_repr.dump("js repr", out);
        unfinished_defs.dump("unfinished def", out);
        unfinished_datas.dump("unfinished data", out);
        let mut lines: Vec<String> = instances
            .iter()
            .map(|((i, h), info)| {
                let mut s = "instance ".to_string();
                i.dump(&mut s);
                s.push(' ');
                h.dump(&mut s);
                s.push(' ');
                info.dump(&mut s);
                s
            })
            .collect();
        lines.extend(helper_keys.keys().map(|k| format!("helper {k}")));
        lines.extend(
            namespace_defs
                .iter()
                .map(|(n, r)| format!("namespace {n} {r:?}")),
        );
        lines.sort();
        for line in lines {
            out.push_str(&line);
            out.push('\n');
        }
        // A cached run may make these in another order; no reader depends
        // on it.
        equation_skips.dump_sorted("equation_skip", out);
        equations_done.dump_sorted("equations_done", out);
        abilities.dump("ability", out);
        lifted.dump("lifted", out);
        tests.dump("test", out);
        out.push_str(&format!("prelude_defs {prelude_defs}\n"));
    }
}

/// A unit's write-set of [`Tables`]' logged tables (§4.8.3): each key its
/// segments logged, with its value before ([`Logged::changed_in`]).
pub(crate) struct Writes<'a> {
    instances: Vec<(&'a (DataId, DataId), Option<&'a InstanceInfo>)>,
    helper_keys: Vec<(&'a String, Option<&'a ()>)>,
}

impl Writes<'_> {
    /// The helper keys the unit added.
    pub(crate) fn new_helper_keys(&self) -> impl Iterator<Item = &String> {
        (self.helper_keys.iter()).filter_map(|&(k, old)| old.is_none().then_some(k))
    }
}

/// Parts of a table's log, `(start, end)` (`None`: to its end), as
/// [`Logged::changed_in`] takes them.
pub(crate) type Parts = Vec<(usize, Option<usize>)>;

/// Where [`Tables`]' logged tables' logs are.
pub(crate) struct Positions {
    instances: usize,
    helper_keys: usize,
}

impl Tables {
    /// The write-set of the logged tables in these parts of their logs,
    /// as each table's positions pick from them.
    pub(crate) fn writes(&self, parts: impl Fn(fn(&Positions) -> usize) -> Parts) -> Writes<'_> {
        Writes {
            instances: self.instances.rows.changed_in(&parts(|p| p.instances)),
            helper_keys: self.helper_keys.changed_in(&parts(|p| p.helper_keys)),
        }
    }

    /// The logged tables, with what each does in [`Logs`]'s methods.
    fn logged(&mut self) -> [&mut dyn Logs<Positions = usize>; 2] {
        let Tables {
            instances,
            helper_keys,
            // Of a kind with its own mark, or copied by one.
            tests: _,
            abilities: _,
            lifted: _,
            equation_skips: _,
            equations_done: _,
            records: _,
            interfaces: _,
            data_owners: _,
            no_eq: _,
            no_show: _,
            no_ord: _,
            no_finite: _,
            no_decide: _,
            abstract_homes: _,
            generated_alls: _,
            match_columns: _,
            readings: _,
            total_rows: _,
            rule_sets: _,
            walk_tags: _,
            shared_marks: _,
            auto_helps: _,
            split_handed: _,
            declared_times: _,
            field_defaults: _,
            param_defaults: _,
            update_shown: _,
            js_repr: _,
            unfinished_defs: _,
            unfinished_datas: _,
            namespace_defs: _,
            prelude_defs: _,
        } = self;
        [&mut instances.rows, &mut helper_keys.set]
    }

    fn logged_ref(&self) -> [&dyn Logs<Positions = usize>; 2] {
        [&self.instances.rows, &self.helper_keys.set]
    }
}

impl Logs for Tables {
    type Positions = Positions;

    fn positions(&self) -> Positions {
        Positions {
            instances: self.instances.rows.position(),
            helper_keys: self.helper_keys.position(),
        }
    }

    fn undo_to(&mut self, at: &Positions) -> usize {
        let Positions {
            instances,
            helper_keys,
        } = at;
        let [a, b] = self.logged();
        a.undo_to(instances) + b.undo_to(helper_keys)
    }

    fn set_generation(&mut self, g: Option<u32>) {
        self.logged().into_iter().for_each(|t| t.set_generation(g));
    }

    fn entries(&self) -> usize {
        self.logged_ref().iter().map(|t| t.entries()).sum()
    }

    fn bytes(&self) -> usize {
        self.logged_ref().iter().map(|t| t.bytes()).sum()
    }

    fn distinct_keys(&self) -> usize {
        self.logged_ref().iter().map(|t| t.distinct_keys()).sum()
    }
}

/// The keys dot notation never finds ([`Tables::helper_keys`]). Whether
/// one key is among them is one question to the read recorder
/// ([`crate::reads::Ask::HelperKey`], answered at the end of the component
/// from the set as it stands); reading the set any other way is a scan.
#[derive(Default)]
pub(crate) struct HelperKeys {
    set: LoggedSet<String>,
}

impl std::ops::Deref for HelperKeys {
    type Target = LoggedSet<String>;
    #[track_caller]
    fn deref(&self) -> &Self::Target {
        crate::reads::note_scan();
        &self.set
    }
}

impl HelperKeys {
    /// Whether `key` is one, a read of that question.
    pub(crate) fn contains_key(&self, key: &str) -> bool {
        // The answer is taken at the end, as `Ask::Abilities`' is.
        crate::reads::note(|| crate::reads::Ask::HelperKey(key.to_string()), || [0; 32]);
        self.set.contains_key(key)
    }

    pub(crate) fn add(&mut self, key: String) -> bool {
        self.set.add(key)
    }
}

/// The global instances, by interface and head: [`Logged`], and a row is
/// owned by the unit of its definition (`info.def`), which alone writes it
/// (§4.8.4), as [`OwnedBy`]'s rows are by their key's. Its key can't say:
/// an orphan instance's interface and head may both be older units'.
#[derive(Default)]
pub(crate) struct Instances {
    rows: Logged<(DataId, DataId), InstanceInfo>,
}

/// A read through here is a scan to the read recorder (`crate::reads`,
/// `Scan(instances)`); a search for one key goes through
/// [`Instances::get`], which records that question (row I).
impl std::ops::Deref for Instances {
    type Target = Logged<(DataId, DataId), InstanceInfo>;
    #[track_caller]
    fn deref(&self) -> &Self::Target {
        crate::reads::note_scan();
        &self.rows
    }
}

impl Instances {
    /// The instance of interface `key.0` for head `key.1`, a read of that
    /// question to the read recorder.
    pub(crate) fn get(&self, key: &(DataId, DataId)) -> Option<&InstanceInfo> {
        crate::reads::note_instance(*key);
        self.rows.get(key)
    }

    /// How many instances there are: not a read of any, for a memo's
    /// key.
    pub(crate) fn count(&self) -> usize {
        self.rows.len()
    }

    /// The rows, for writers and the cache: not a read.
    pub(crate) fn rows(&self) -> &Logged<(DataId, DataId), InstanceInfo> {
        &self.rows
    }

    /// Sets the instance for `key`; `owners` say which unit is being
    /// elaborated, which must be the one that made `info.def`, and the
    /// one that made any instance it replaces.
    pub(crate) fn insert(&mut self, owners: &Owners, key: (DataId, DataId), info: InstanceInfo) {
        owned(owners, info.def);
        if let Some(old) = self.rows.get(&key) {
            owned(owners, old.def);
        }
        self.rows.insert(key, info);
    }

    /// Removes `key`'s instance, which `owners`' unit must own; whether
    /// there was one.
    pub(crate) fn remove(&mut self, owners: &Owners, key: &(DataId, DataId)) -> bool {
        if let Some(old) = self.rows.get(key) {
            owned(owners, old.def);
        }
        self.rows.remove(key)
    }

    /// Changes `key`'s instance by `f`, as [`Instances::insert`]; whether
    /// there is one. `f` keeps its definition.
    pub(crate) fn update(
        &mut self,
        owners: &Owners,
        key: (DataId, DataId),
        f: impl FnOnce(&mut InstanceInfo),
    ) -> bool {
        let Some(def) = self.rows.get(&key).map(|i| i.def) else {
            return false;
        };
        owned(owners, def);
        self.rows.update(&key, |info| {
            f(info);
            assert_eq!(info.def, def, "an instance's definition changed");
        })
    }
}

impl DataFacts for Tables {
    fn js(&self, d: DataId) -> Option<&Rc<JsRepr>> {
        self.js_repr.get(&d)
    }

    fn defaults(&self, d: DataId) -> Option<&Rc<FieldDefaults>> {
        self.field_defaults.get(&d)
    }
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use super::*;

    fn instance(def: usize) -> InstanceInfo {
        InstanceInfo {
            def: DefId(def),
            name: format!("inst{def}"),
            span: Span::point(stitchwort_syntax::SourceMap::new().add("test", ""), 0),
            params: Vec::new(),
            valid: false,
            supplier: None,
        }
    }

    /// An instance's row is its definition's unit's (§4.8.4): an outer unit
    /// can't change one a unit nested in it made, even under a key whose
    /// types are its own; the unit that made it can.
    #[test]
    fn an_instance_is_written_by_its_definitions_unit_only() {
        let ids = |defs| Ids { defs, datas: 0 };
        let mut owners = Owners::default();
        let mut t = Instances::default();
        let key = (DataId(1), DataId(2));
        owners.begin(ids(10));
        let a = owners.enter(ids(10));
        t.insert(&owners, key, instance(10));
        assert!(t.update(&owners, key, |i| i.valid = true));
        owners.leave(ids(11), a);
        let update = catch_unwind(AssertUnwindSafe(|| {
            t.update(&owners, key, |i| i.valid = false)
        }));
        assert!(update.is_err());
        let replace = catch_unwind(AssertUnwindSafe(|| t.insert(&owners, key, instance(11))));
        assert!(replace.is_err());
        assert!(t.get(&key).is_some_and(|i| i.valid && i.def == DefId(10)));
    }

    /// The accessors that read a table without telling the read recorder
    /// (docs/proposals/cache-end-state.md §4.3), and the files allowed to
    /// call each: a new caller is a new unrecorded read until it is looked
    /// at and listed here. Calls through `Deref` and `get` note themselves.
    #[test]
    fn unrecorded_accessors_are_called_only_from_listed_files() {
        const DOORS: &[(&str, &[&str])] = &[
            (
                ".rows_unrecorded(",
                &[
                    "cache/shadow.rs",
                    "equations.rs",
                    "lib.rs",
                    "reading.rs",
                    "state/tables.rs",
                    "state/table.rs",
                ],
            ),
            (
                ".instances.rows()",
                &["cache/shadow.rs", "interfaces.rs", "state/tables.rs"],
            ),
        ];
        fn files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    files(&path, out);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    out.push(path);
                }
            }
        }
        let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut all = Vec::new();
        files(&src, &mut all);
        for (door, allowed) in DOORS {
            for path in &all {
                let relative = path.strip_prefix(&src).unwrap().to_string_lossy();
                if std::fs::read_to_string(path).unwrap().contains(door) {
                    assert!(
                        allowed.contains(&&*relative),
                        "{relative} calls `{door}`, a read the recorder doesn't see: note it \
                         (`crate::reads`) and list the file in DOORS, or use the recorded accessor"
                    );
                }
            }
        }
    }
}
