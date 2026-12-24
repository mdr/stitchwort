//! Abstract types (docs/proposals/abstract-types.md, D3867, D3868):
//! `abstract type T … = …` hides T's representation outside its **home**,
//! the namespace it is declared in and those beneath it (in the library,
//! T's own namespace, `Std.Bag`, since the library declares every type
//! directly under `Std`). Outside the home, building a T by hand, reading
//! a field, taking one apart (a pattern, `cases`) and updating a field are
//! `E-ABSTRACT`, which lists T's functions.
//!
//! Only the elaborator enforces this: the kernel sees the same terms as
//! for an ordinary type, and refusing more programs can't make anything
//! false (§5.3). The mark is in no content hash; the home is a table row,
//! so it is in the declaring unit's interface digest.

use std::rc::Rc;

use stitchwort_core::budget::ResourceError;
use stitchwort_core::collections::HashSet;
use stitchwort_core::globals::{HashKey, State};
use stitchwort_core::value::{conv, eval, force, quote_as_written, quote_at_most};
use stitchwort_core::{DataId, DefId, Ev, QuotForm, Sort, Term, Value};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, Result};
use crate::scope::display;
use crate::{Elaborator, Global};

/// Key `key`, in `home`, as written from outside it: `Tally.vote` for
/// `Counts.Tally.vote` in `Counts`. Keys of the library's homes, which are
/// their types' namespaces, keep that name: `Bag.count`.
fn in_home<'k>(key: &'k str, home: &str) -> &'k str {
    let key = display(key);
    if home.starts_with("Std.") {
        return key;
    }
    key.strip_prefix(home)
        .and_then(|rest| rest.strip_prefix('.'))
        .unwrap_or(key)
}

/// The note that a lemma the proof needs belongs in `home`, after the
/// `lemmas` found, if any, about `types`' functions.
fn missing_lemma(lemmas: &[String], home: &str, types: &[String]) -> String {
    let start = if lemmas.is_empty() {
        "there's no lemma about this yet"
    } else {
        "if none says what you need, a lemma is missing"
    };
    let list = crate::opaque::join_and(types, "and");
    let functions = match types.len() {
        1 => format!("{list}'s functions"),
        _ => format!("the functions of {list}"),
    };
    format!("{start}: add it in `{home}`, stated with {functions} only")
}

/// "type" or "types", for the quoted names `types`.
fn type_word(types: &[String]) -> &'static str {
    if types.len() == 1 { "type" } else { "types" }
}

/// Whether key `key` names an equation generated for a definition
/// (`f.unfold`, `f.eq1`, `f.induct`), which states its body: not one of
/// the home's lemmas.
fn generated_equation(key: &str) -> bool {
    key.split('.')
        .skip(1)
        .any(|part| part == "unfold" || crate::equations::reserved_local(part))
}

/// Whether key `key` is `home` or in it. The library's keys are compared
/// without their `Std.`, which definitions' paths leave out and data
/// types' keep; a program can't use a library namespace's name for its own.
fn under(key: &str, home: &str) -> bool {
    let (key, home) = (display(key), display(home));
    home.is_empty()
        || key
            .strip_prefix(home)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// What a use outside the home would do with an abstract type's insides.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Use<'a> {
    /// A record literal or a constructor.
    Build,
    /// A field, by dot notation or by its projection's name.
    Read(&'a str),
    /// A pattern of the type, or `cases` on a value of it.
    Match,
    /// `{ x | f = … }`.
    Update,
    /// `T.ext`, whose statement names T's fields: the one generated for a
    /// record, or one the home wrote that way.
    Ext,
    /// Naming a declaration whose statement shows the representation
    /// ([`Elaborator::shown_outside`]), with the name as written.
    Shown(&'a str, Stated),
}

/// The kind of declaration whose statement shows a representation.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Stated {
    /// A definition whose type is a proposition.
    Lemma,
    /// Any other definition: its type is indexed by the representation.
    Value,
    /// A synonym that stands for a type indexed by it.
    Synonym,
    /// A constructor of another type, from its fields or its result.
    Constructor,
}

/// What a statement shows of abstract types' insides
/// (`Elaborator::shown_by`).
#[derive(Debug, Default)]
pub(crate) struct Shown {
    /// The abstract types one of whose constructors, field reads or matches
    /// is written in it.
    types: Vec<DataId>,
    /// The homes' synonyms in it, which were looked through.
    through: Vec<DefId>,
}

impl Elaborator {
    /// Records `d`, just declared `abstract`, with its home.
    pub(crate) fn mark_abstract(&mut self, d: DataId) {
        let home = if self.unit.loading_prelude {
            self.data_key(d)
        } else {
            self.root().trim_end_matches('.').to_string()
        };
        self.tables
            .abstract_homes
            .insert(&self.session.owners, d, home);
    }

    /// Whether `d` was declared `abstract`.
    pub(crate) fn is_abstract(&self, d: DataId) -> bool {
        self.tables.abstract_homes_all().contains_key(&d)
    }

    /// `d`'s home, if `d` is abstract and the declaration being elaborated
    /// is outside it.
    pub(crate) fn abstract_outside(&self, d: DataId) -> Option<&str> {
        let home = self.tables.abstract_homes_all().get(&d)?;
        (!self.inside_home(home)).then_some(home.as_str())
    }

    /// Whether the declaration being elaborated is in `home`: its key, or
    /// for one without a key (a test, an expression typed in) its module's
    /// namespace, is `home` or under it. A program without a namespace line
    /// is one home.
    fn inside_home(&self, home: &str) -> bool {
        let owner = self.decl.owner.borrow();
        let here = match owner.first() {
            Some(key) => key.as_str(),
            None => self.root().trim_end_matches('.'),
        };
        under(here, home)
    }

    /// The home that seals declaration key `key`: the home of an abstract
    /// type that `key` is in. A program without a namespace line, one home
    /// with nothing outside it, seals nothing.
    fn sealing_home(&self, key: &str) -> Option<&str> {
        (self.tables.abstract_homes_all().values())
            .map(String::as_str)
            .find(|home| !home.is_empty() && under(key, home))
    }

    /// Whether definition `id`, just declared, is sealed: checked as
    /// opaque, since it is in an abstract type's home (D3868, §6a rule 1).
    /// Its caller leaves out theorems, instances and synonyms.
    ///
    /// Not what the declaration of another type of the home, or of an
    /// ability, generates ([`Self::generating_unsealed`]): the derived `==`
    /// of `type Plain = { m: Nat }`, an ability's result types. Those must
    /// compute for the type's own instances and for every user of it, as
    /// they do in any namespace, and they say nothing of the abstract
    /// type: what they do with a value of it goes through its functions,
    /// which stay sealed.
    pub(crate) fn seals(&self, id: DefId) -> bool {
        !self.decl.generating_unsealed.get()
            && self.sealing_home(self.kernel.def(id).path()).is_some()
    }

    /// Runs `f`, which generates the definitions of a type that isn't
    /// abstract or of an ability, so that no home seals them
    /// ([`Self::seals`]).
    pub(crate) fn generating_unsealed<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let before = self.decl.generating_unsealed.replace(true);
        let result = f(self);
        self.decl.generating_unsealed.set(before);
        result
    }

    /// Whether `id` is a sealed definition: an opaque definition in an
    /// abstract type's home (the helpers lifted from one's body too).
    pub(crate) fn is_sealed(&self, id: DefId) -> bool {
        let def = self.kernel.def(id);
        def.opaque() && !def.theorem() && !def.instance() && self.sealing_home(def.path()).is_some()
    }

    /// The home of sealed definition `id`, if the declaration being
    /// elaborated is outside it.
    pub(crate) fn sealed_outside(&self, id: DefId) -> Option<String> {
        if !self.is_sealed(id) {
            return None;
        }
        let home = self.sealing_home(self.kernel.def(id).path())?;
        (!self.inside_home(home)).then(|| home.to_string())
    }

    /// [`Self::sealed_outside`], for a use in the declaration keyed `here`
    /// (its `unfolding` clause, read before its body).
    pub(crate) fn sealed_outside_from(&self, id: DefId, here: &str) -> Option<String> {
        if !self.is_sealed(id) {
            return None;
        }
        let home = self.sealing_home(self.kernel.def(id).path())?;
        (!under(here, home)).then(|| home.to_string())
    }

    /// For declaration `id` of group `ids`, in an abstract type's home: the
    /// home's sealed definitions admitted before it, which it unfolds
    /// (§6a rule 1), so that inside the home everything computes as if
    /// nothing were sealed. Empty outside a home.
    pub(crate) fn sealed_before(&self, id: DefId, ids: &[DefId]) -> Vec<DefId> {
        let g = self.ev();
        let Some(home) = self.sealing_home(g.def(id).path()) else {
            return Vec::new();
        };
        (g.env.def_ids())
            .filter(|&other| {
                other != id
                    && !ids.contains(&other)
                    && g.def(other).state() == stitchwort_core::globals::State::Final
                    && self.is_sealed(other)
                    && under(g.def(other).path(), home)
            })
            .collect()
    }

    /// `E-ABSTRACT` at `span`, where sealed definition `id` of `home` is
    /// unfolded from outside it: by `unfolding`, or by its generated
    /// equations.
    pub(crate) fn unfold_sealed_error(&self, id: DefId, home: &str, span: Span) -> Diagnostic {
        let shown = in_home(self.kernel.def(id).path(), home).to_string();
        let types = self.own_types(home, &[id]);
        let lemmas = self.lemmas_about(&[id], home);
        let mut d = Diagnostic::error(
            "E-ABSTRACT",
            format!("`{shown}` is sealed: it can't be unfolded outside `{home}`"),
        )
        .with_label(span, "unfolds it")
        .with_note(format!(
            "`{home}` declares the abstract {} {}, so outside it its functions compute only \
             on values with no variables in them",
            type_word(&types),
            crate::opaque::join_and(&types, "and")
        ));
        if !lemmas.is_empty() {
            d = d.with_note(format!("lemmas about `{shown}`: {}", lemmas.join(", ")));
        }
        d.with_note(missing_lemma(&lemmas, home, &types))
    }

    /// The theorems of `home` whose statements mention any of `ids`, as
    /// written from outside it: those mentioning every one first (the
    /// likeliest to be the missing step), then those mentioning some, each
    /// group in source order; at most eight per id.
    fn lemmas_about(&self, ids: &[DefId], home: &str) -> Vec<String> {
        let g = self.ev();
        let mut found: Vec<(usize, String)> = (g.env.def_ids())
            .map(|id| (id, g.def(id)))
            .filter(|(id, def)| {
                def.theorem()
                    && under(def.path(), home)
                    && !def.path().contains('%')
                    && !generated_equation(def.path())
                    && !self.states_hidden(*id)
            })
            .filter_map(|(_, def)| {
                let ty = def.ty();
                let mentioned = (ids.iter())
                    .filter(|id| {
                        ty.subterms()
                            .any(|(t, _)| matches!(t, Term::Def(f) if f == *id))
                    })
                    .count();
                (mentioned > 0).then(|| (mentioned, format!("`{}`", in_home(def.path(), home))))
            })
            .collect();
        found.sort_by_key(|(mentioned, _)| std::cmp::Reverse(*mentioned));
        (found.into_iter())
            .take(8 * ids.len())
            .map(|(_, lemma)| lemma)
            .collect()
    }

    /// The notes of an `E-REFL` stuck on the sealed definitions `ids`,
    /// outside their homes (§6a, "Goals and errors"): what they are, the
    /// lemmas about them, and that a missing one goes in the home.
    pub(crate) fn sealed_notes(&self, ids: &[DefId]) -> Vec<String> {
        let mut homes: Vec<String> = Vec::new();
        for &id in ids {
            if let Some(home) = self.sealed_outside(id)
                && !homes.contains(&home)
            {
                homes.push(home);
            }
        }
        let mut notes = Vec::new();
        for home in homes {
            let mine: Vec<DefId> = (ids.iter().copied())
                .filter(|&id| self.sealed_outside(id).as_deref() == Some(home.as_str()))
                .collect();
            let names: Vec<String> = (mine.iter())
                .map(|&id| format!("`{}`", in_home(self.kernel.def(id).path(), &home)))
                .collect();
            let types = self.own_types(&home, &mine);
            let (are, compute) = match names.len() {
                1 => ("is a function", "it computes"),
                _ => ("are functions", "they compute"),
            };
            notes.push(format!(
                "{} {are} of the abstract {} {}. Outside `{home}` {compute} only on values \
                 with no variables in them",
                crate::opaque::join_and(&names, "and"),
                type_word(&types),
                crate::opaque::join_and(&types, "and"),
            ));
            let lemmas = self.lemmas_about(&mine, &home);
            if !lemmas.is_empty() {
                notes.push(format!(
                    "lemmas about {}: {}",
                    crate::opaque::join_and(&names, "and"),
                    lemmas.join(", ")
                ));
            }
            notes.push(missing_lemma(&lemmas, &home, &types));
        }
        notes
    }

    /// The abstract types of `home` that the sealed definitions `ids` are
    /// functions of (`Tally` for `Tally.vote`), quoted, by their short
    /// names; every abstract type of `home` for one under none of them.
    fn own_types(&self, home: &str, ids: &[DefId]) -> Vec<String> {
        let keys: Vec<String> = (self.tables.abstract_homes_all().iter())
            .filter(|(_, h)| h.as_str() == home)
            .map(|(d, _)| display(&self.data_key(*d)).to_string())
            .collect();
        let mut types: Vec<&String> = Vec::new();
        for &id in ids {
            let path = display(self.kernel.def(id).path());
            let own = keys.iter().find(|k| {
                path.strip_prefix(k.as_str())
                    .is_some_and(|rest| rest.starts_with('.'))
            });
            match own {
                Some(k) => types.push(k),
                None => types.extend(&keys),
            }
        }
        let mut types: Vec<String> = (types.into_iter())
            .map(|k| format!("`{}`", crate::scope::short(k)))
            .collect();
        types.sort();
        types.dedup();
        types
    }

    /// The sealed definition whose generated equation `id` is (`f.unfold`,
    /// `f.eq2`, `f.eq2.ifTrue`, `f.induct`), if the declaration being
    /// elaborated is outside its home, with the home: those state `f`'s
    /// body, which is no part of the API (§6a rule 2).
    pub(crate) fn sealed_equation(&self, id: DefId) -> Option<(DefId, String)> {
        if self.tables.abstract_homes_all().is_empty() {
            return None;
        }
        let path = self.kernel.def(id).path().to_string();
        let mut end = path.len();
        while let Some(dot) = path[..end].rfind('.') {
            let (owner, last) = (&path[..dot], &path[dot + 1..end]);
            if (last == "unfold" || crate::equations::reserved_local(last))
                && let Some((crate::Global::Def(f), _)) = self.scope.get(owner)
                && let Some(home) = self.sealed_outside(f)
            {
                return Some((f, home));
            }
            end = dot;
        }
        None
    }

    /// The abstract type and field that declaration `id` is about, if `id`
    /// is one of an abstract record's projections or a shared field of an
    /// abstract data type (`T.f`, where `f` is a field of one of `T`'s
    /// constructors), or a lemma generated under it (`T.f.update.g`). The
    /// home can't declare anything else named `T.f`: it would clash with the
    /// field.
    pub(crate) fn abstract_field(&self, id: DefId) -> Option<(DataId, String)> {
        if self.tables.abstract_homes_all().is_empty() {
            return None;
        }
        let def = self.kernel.def(id);
        if def.instance() {
            return None;
        }
        let path = display(def.path());
        self.tables
            .abstract_homes_all()
            .keys()
            .copied()
            .find_map(|d| {
                let key = self.data_key(d);
                let rest = path.strip_prefix(display(&key))?.strip_prefix('.')?;
                let field = rest.split('.').next().unwrap_or(rest);
                let data = self.kernel.data(d);
                data.ctors()
                    .iter()
                    .any(|c| c.fields.iter().any(|(n, _)| **n == *field))
                    .then(|| (d, field.to_string()))
            })
    }

    /// `E-ABSTRACT` if `id`, named or found by dot notation at `span`, is
    /// a field of an abstract type (as [`Self::abstract_field`]) and the
    /// declaration being elaborated is outside its home.
    pub(crate) fn check_abstract_def(&self, id: DefId, span: Span) -> crate::Result<()> {
        match self.abstract_field(id) {
            Some((d, field)) if self.abstract_outside(d).is_some() => {
                Err(self.abstract_error(d, span, Use::Read(&field)))
            }
            _ => match self.abstract_ext(id) {
                Some(d) if self.abstract_outside(d).is_some() => {
                    Err(self.abstract_error(d, span, Use::Ext))
                }
                _ => match self.shown_outside(Global::Def(id)) {
                    Some((d, stated)) => {
                        let name = display(self.kernel.def(id).path()).to_string();
                        Err(self.abstract_error(d, span, Use::Shown(&name, stated)))
                    }
                    None => Ok(()),
                },
            },
        }
    }

    /// The abstract type `T` if `id` is `T.ext` and its statement names one
    /// of `T`'s fields, as the extensionality lemma generated for a record
    /// does (`x.f = y.f` for each field): outside the home no caller can
    /// state those hypotheses, so it is as hidden as the fields. A `T.ext`
    /// the home states with its functions (`Bag.ext`, in counts) is API.
    pub(crate) fn abstract_ext(&self, id: DefId) -> Option<DataId> {
        if self.tables.abstract_homes_all().is_empty() {
            return None;
        }
        let def = self.kernel.def(id);
        if !def.theorem() {
            return None;
        }
        let path = display(def.path());
        let owner = path.strip_suffix(".ext")?;
        let d = (self.tables.abstract_homes_all().keys().copied())
            .find(|&d| display(&self.data_key(d)) == owner)?;
        def.ty()
            .subterms()
            .any(|(t, _)| match t {
                Term::Proj(e, ..) => *e == d,
                Term::Def(f) => self.abstract_field(*f).is_some_and(|(e, _)| e == d),
                _ => false,
            })
            .then_some(d)
    }

    /// What `types` show ([`Shown`]). A term the checker works out is copied
    /// from a type, so a type that shows a representation is how a hidden
    /// value reaches a namespace that can't write one
    /// (docs/proposals/abstract-values-worked-out.md §2).
    ///
    /// Reads are the caller's to note: the recorder is off here.
    fn shown_by<'e>(&'e self, types: impl IntoIterator<Item = &'e Term>) -> Shown {
        let homes = self.tables.abstract_homes_all();
        let accessor_of = |f: DefId| {
            homes.keys().copied().find(|d| {
                (self.tables.records.get(d))
                    .is_some_and(|record| record.projections.contains(&Some(f)))
            })
        };
        let paused = self.kernel.env.pause_reads();
        let saved = crate::reads::take();
        let mut shown = Shown::default();
        let mut left: Vec<&Term> = types.into_iter().collect();
        while let Some(ty) = left.pop() {
            for (term, _) in ty.subterms() {
                let d = match term {
                    Term::Ctor(d, ..) | Term::Proj(d, ..) | Term::Case(_, d, _) => {
                        homes.contains_key(d).then_some(*d)
                    }
                    Term::Def(f) => {
                        if let Some(meaning) = self.home_synonym(*f)
                            && !shown.through.contains(f)
                        {
                            shown.through.push(*f);
                            left.push(meaning);
                        }
                        accessor_of(*f)
                    }
                    _ => None,
                };
                if let Some(d) = d
                    && !shown.types.contains(&d)
                {
                    shown.types.push(d);
                }
            }
        }
        if let Some(saved) = saved {
            crate::reads::resume(saved);
        }
        self.kernel.env.resume_reads(paused);
        shown
    }

    /// What `f` stands for, if it is a synonym (`type Mine = Tagged Token`)
    /// declared in an abstract type's home. The home's other definitions
    /// are sealed, so a type that calls one says nothing of what it
    /// computes to; a synonym is its meaning everywhere.
    fn home_synonym(&self, f: DefId) -> Option<&Term> {
        let def = self.kernel.def(f);
        if def.opaque() || def.proof() || def.instance() {
            return None;
        }
        let mut result = def.ty().strip_loc();
        while let Term::Pi(_, _, _, cod, _) = result {
            result = cod.strip_loc();
        }
        if !matches!(result, Term::Sort(_)) {
            return None;
        }
        self.sealing_home(def.path())?;
        def.body().map(|body| &**body)
    }

    /// The abstract types whose representation the statement of definition
    /// `id` shows: its type, and for a synonym what it stands for.
    /// Remembered once `id` is final (`Caches::abstract_shown`).
    fn abstract_shown(&self, id: DefId) -> Rc<Shown> {
        if self.tables.abstract_homes_all().is_empty() {
            return Rc::default();
        }
        // A memo keyed by a declaration: a hit is a read of it, as a miss
        // is, so a read list doesn't depend on what this session had
        // worked out before (as `auto::result_head`).
        crate::reads::note_row(HashKey::Def(id));
        let known = (self.caches.abstract_shown.borrow().get(id.0)).and_then(Option::clone);
        let shown = known.unwrap_or_else(|| {
            let paused = self.kernel.env.pause_reads();
            let def = self.kernel.def(id);
            let fixed = def.state() == State::Final;
            let types = std::iter::once(def.ty()).chain(self.home_synonym(id));
            self.kernel.env.resume_reads(paused);
            let shown = Rc::new(self.shown_by(types));
            if fixed {
                let mut memo = self.caches.abstract_shown.borrow_mut();
                if memo.len() <= id.0 {
                    memo.resize(id.0 + 1, None);
                }
                memo[id.0] = Some(shown.clone());
            }
            shown
        });
        for &f in &shown.through {
            crate::reads::note_row(HashKey::Def(f));
        }
        shown
    }

    /// The first abstract type `shown` whose home the declaration being
    /// elaborated is outside.
    fn first_outside(&self, shown: &Shown) -> Option<DataId> {
        (shown.types.iter().copied()).find(|d| self.abstract_outside(*d).is_some())
    }

    /// The abstract type whose representation the statement of `global`
    /// shows, if the declaration being elaborated is outside its home, and
    /// what kind of declaration `global` is: a definition by its type, a
    /// constructor by its fields and its result. Outside the home such a
    /// declaration is as hidden as the representation, since using it
    /// hands the checker a hidden value to copy. In a proof too: nothing
    /// outside the home depends on the representation.
    pub(crate) fn shown_outside(&self, global: Global) -> Option<(DataId, Stated)> {
        match global {
            Global::Def(id) => {
                let d = self.first_outside(&self.abstract_shown(id))?;
                let def = self.kernel.def(id);
                let stated = if def.proof() {
                    Stated::Lemma
                } else if self.home_synonym(id).is_some() {
                    Stated::Synonym
                } else {
                    Stated::Value
                };
                Some((d, stated))
            }
            Global::Ctor(data, c) => {
                if self.tables.abstract_homes_all().is_empty() {
                    return None;
                }
                let ctor = &self.kernel.data(data).ctors()[c];
                let types = (ctor.fields.iter().map(|(_, ty)| ty)).chain(&ctor.result);
                let d = self.first_outside(&self.shown_by_ctor(data, types))?;
                Some((d, Stated::Constructor))
            }
            _ => None,
        }
    }

    /// [`Self::shown_by`] types of a constructor of `data`, noted as a read
    /// of it.
    fn shown_by_ctor<'e>(&'e self, data: DataId, types: impl Iterator<Item = &'e Term>) -> Shown {
        crate::reads::note_row(HashKey::Data(data));
        let shown = self.shown_by(types);
        for &f in &shown.through {
            crate::reads::note_row(HashKey::Def(f));
        }
        shown
    }

    /// Whether definition `id` can't be named here because its statement
    /// shows an abstract type's representation ([`Self::shown_outside`]).
    /// What the checker finds by itself (`auto`'s instances, readings,
    /// congruence and walk lemmas, a rule set's members) skips these, and
    /// no message offers one.
    pub(crate) fn states_hidden(&self, id: DefId) -> bool {
        self.shown_outside(Global::Def(id)).is_some()
    }

    /// The abstract type whose representation the type of field `field` of
    /// `data`'s constructor `ctor` shows, if the declaration being
    /// elaborated is outside its home.
    pub(crate) fn field_shown_outside(
        &self,
        data: DataId,
        ctor: usize,
        field: usize,
    ) -> Option<DataId> {
        if self.tables.abstract_homes_all().is_empty() {
            return None;
        }
        let (_, ty) = &self.kernel.data(data).ctors()[ctor].fields[field];
        self.first_outside(&self.shown_by_ctor(data, std::iter::once(ty)))
    }

    /// `E-ABSTRACT` if the type of one of `fields` of `data`'s constructor
    /// `ctor` shows a representation hidden here. For a record's literals,
    /// updates and patterns, which use its constructor without naming it;
    /// `x.f` and a constructor's name are found where they are resolved.
    pub(crate) fn check_shown_fields(
        &self,
        data: DataId,
        ctor: usize,
        fields: impl IntoIterator<Item = usize>,
        span: Span,
    ) -> crate::Result<()> {
        if self.tables.abstract_homes_all().is_empty() {
            return Ok(());
        }
        for field in fields {
            let Some(d) = self.field_shown_outside(data, ctor, field) else {
                continue;
            };
            let declared = &self.kernel.data(data).ctors()[ctor];
            let stated = match declared.field_sorts.get(field) {
                Some(Sort::Prop) => Stated::Lemma,
                _ => Stated::Value,
            };
            let name = format!(
                "{}.{}",
                display(&self.data_key(data)),
                declared.fields[field].0
            );
            return Err(self.abstract_error(d, span, Use::Shown(&name, stated)));
        }
        Ok(())
    }

    /// Whether declaration `id`'s statement shows the representation of one
    /// of the standard library's abstract types: no program can name it.
    pub fn shows_library_representation(&self, id: DefId) -> bool {
        (self.abstract_shown(id).types.iter()).any(|d| {
            (self.tables.abstract_homes_all().get(d)).is_some_and(|home| home.starts_with("Std."))
        })
    }

    /// `E-ABSTRACT` if `d` is abstract and the declaration being elaborated
    /// is outside its home: `what` would use its representation.
    pub(crate) fn check_abstract(&self, d: DataId, span: Span, what: Use<'_>) -> crate::Result<()> {
        match self.abstract_outside(d) {
            Some(_) => Err(self.abstract_error(d, span, what)),
            None => Ok(()),
        }
    }

    /// `E-ABSTRACT` at `span`, for `what` done to abstract type `d` outside
    /// its home.
    pub(crate) fn abstract_error(&self, d: DataId, span: Span, what: Use<'_>) -> Diagnostic {
        let ty = display(&self.data_key(d)).to_string();
        let short = crate::scope::short(&ty).to_string();
        let home = self
            .tables
            .abstract_homes_all()
            .get(&d)
            .cloned()
            .unwrap_or_default();
        let (message, label) = match what {
            Use::Build => (
                format!("`{short}` is abstract: it can't be built by hand outside `{home}`"),
                format!("builds a `{short}` from its representation"),
            ),
            Use::Read(field) => (
                format!(
                    "`{short}` is abstract: its field `{field}` can't be read outside `{home}`"
                ),
                format!("reads `{short}`'s representation"),
            ),
            Use::Match => (
                format!("`{short}` is abstract: it can't be matched on outside `{home}`"),
                format!("looks inside a `{short}`"),
            ),
            Use::Update => (
                format!("`{short}` is abstract: its fields can't be updated outside `{home}`"),
                format!("changes a `{short}`'s representation"),
            ),
            Use::Ext => (
                format!(
                    "`{short}` is abstract: `{short}.ext` states its fields, so it can't be used \
                     outside `{home}`"
                ),
                format!("compares `{short}`s field by field"),
            ),
            Use::Shown(name, stated) => (
                format!(
                    "`{short}` is abstract: `{name}` states its representation, so it can't be \
                     used outside `{home}`"
                ),
                match stated {
                    Stated::Lemma => format!("a lemma stated with what a `{short}` is made of"),
                    Stated::Value => format!("its type is stated with what a `{short}` is made of"),
                    Stated::Synonym => {
                        format!("stands for a type stated with what a `{short}` is made of")
                    }
                    Stated::Constructor => {
                        format!("a constructor stated with what a `{short}` is made of")
                    }
                },
            ),
        };
        let functions = self.abstract_functions(d);
        // Named as the type is, from the namespace it is declared in:
        // `Tally.vote`, `Bag.count`.
        let key = self.data_key(d);
        let around = crate::scope::parent(&key).map(|p| format!("{p}."));
        let named = |f: &str| match &around {
            Some(p) => f.strip_prefix(p.as_str()).unwrap_or(f).to_string(),
            None => f.to_string(),
        };
        let listed = if functions.is_empty() {
            format!("`{short}` has no functions yet")
        } else {
            let mut shown: Vec<String> = functions
                .iter()
                .take(12)
                .map(|f| format!("`{}`", named(f)))
                .collect();
            if functions.len() > 12 {
                shown.push(format!("and {} more", functions.len() - 12));
            }
            format!(
                "outside `{home}`, a `{short}` is made, read and changed with its functions: {}",
                shown.join(", ")
            )
        };
        let mut error = Diagnostic::error("E-ABSTRACT", message).with_label(span, label);
        if matches!(what, Use::Match) {
            error = error.with_note(format!(
                "outside `{home}` a pattern can name a whole `{short}`, with a variable or `_`, \
                 but not what is inside it"
            ));
        }
        if let Use::Shown(name, stated) = what {
            error = error.with_note(format!(
                "the checker copies values from the types it meets, so using `{name}` outside \
                 `{home}` could hand a program a `{short}` that `{home}` never made, or a field \
                 it never gave out. {}",
                match stated {
                    Stated::Lemma => format!(
                        "A lemma for use outside is stated with `{short}`'s functions in place of \
                         its fields and constructors"
                    ),
                    Stated::Value | Stated::Synonym | Stated::Constructor => format!(
                        "In `{home}`, state the type with one of `{short}`'s functions in place \
                         of the constructor or field"
                    ),
                }
            ));
        }
        // The standard library's own type, used from a program: its home
        // isn't the program's to add to.
        let library = |namespace: &str| namespace == "Std" || namespace.starts_with("Std.");
        let theirs = library(&home) && !library(self.root().trim_end_matches('.'));
        error.with_note(listed).with_note(if theirs {
            format!(
                "`{short}` is the standard library's, and what a program may do with one is \
                 what its functions do: its documentation says what it is for"
            )
        } else {
            format!(
                "if none of them does what you need, a function is missing from `{short}`'s \
                 library: add it in `{home}`, stated with `{short}`'s functions only"
            )
        })
    }

    /// For abstract type `d`, just declared: no instance is derived (`==`,
    /// `Show`, `Ord`, `Finite`, a decision), since a derived one would
    /// compare or print the representation; each gets the reason, for the
    /// note when one is wanted. The home declares the ones it wants, with
    /// the type's functions.
    pub(crate) fn no_derived_instances(&mut self, d: DataId) {
        let home = self
            .tables
            .abstract_homes_all()
            .get(&d)
            .cloned()
            .unwrap_or_default();
        let why = format!("it is abstract, so its home `{home}` declares the instances it has");
        let owners = &self.session.owners;
        for table in [
            &mut self.tables.no_eq,
            &mut self.tables.no_show,
            &mut self.tables.no_ord,
            &mut self.tables.no_finite,
            &mut self.tables.no_decide,
        ] {
            table.insert(owners, d, why.clone());
        }
    }

    /// The public functions of abstract type `d`: the definitions in its
    /// namespace that aren't its fields, theorems, instances or names the
    /// compiler made.
    fn abstract_functions(&self, d: DataId) -> Vec<String> {
        let key = self.data_key(d);
        let prefix = format!("{}.", display(&key));
        let data = self.kernel.data(d);
        let is_field = |name: &str| {
            data.ctors()
                .iter()
                .any(|c| c.fields.iter().any(|(n, _)| **n == *name))
        };
        let g = self.ev();
        let mut out: Vec<String> = (g.env.def_ids())
            .map(|id| (id, g.def(id)))
            .filter(|(_, def)| !def.theorem() && !def.instance())
            .filter_map(|(id, def)| {
                let rest = display(def.path()).strip_prefix(&prefix)?;
                let first = rest.split('.').next().unwrap_or(rest);
                (!rest.contains('%')
                    && !rest.contains('.')
                    && !is_field(first)
                    && !self.states_hidden(id))
                .then(|| def.path().to_string())
            })
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// Whether `f`'s `unfolding` list is empty, or only the sealed
    /// definitions its home gives it (§6a rule 1): then it has an `unfold`
    /// equation and its arms' equations, as an `opaque def` with no clause
    /// does. Those name only functions, never a type the equation's sides
    /// would need unfolded to agree.
    pub(crate) fn unfolds_only_sealed(&self, f: DefId) -> bool {
        let list = self.kernel.def(f).unfolding();
        list.is_empty() || (self.is_sealed(f) && list.iter().all(|&g| self.is_sealed(g)))
    }

    /// The sealed definitions that computing `roots` can reach, through the
    /// bodies of the definitions they call (a theorem's proof is never
    /// looked at), sorted; `None` if they reach a definition with no body
    /// yet (one being checked).
    fn sealed_reach(&self, roots: &[&Term]) -> Option<Vec<DefId>> {
        let g = self.ev();
        let mut seen: HashSet<DefId> = HashSet::default();
        let mut stack: Vec<DefId> = roots.iter().flat_map(|t| crate::lift::defs(t)).collect();
        let mut sealed = Vec::new();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let def = g.def(id);
            if def.theorem() {
                continue;
            }
            if def.state() != State::Final {
                return None;
            }
            if self.is_sealed(id) {
                sealed.push(id);
            }
            if let Some(body) = def.computing_body() {
                stack.extend(crate::lift::defs(body));
            }
        }
        sealed.sort();
        Some(sealed)
    }
}

/// Whether `ty` is data all the way down (§6a): a data type in `Type`,
/// whose type arguments are too, and none of whose constructors has a
/// function among its data fields. Comparing two values of such a type
/// never goes under a binder, so a closed computation of one says nothing
/// about a variable.
fn plain_data(g: &Ev, ty: &Value, depth: usize) -> std::result::Result<bool, ResourceError> {
    // Depth: one frame per nested type argument, and `depth` stops it at 17.
    if depth > 16 {
        return Ok(false);
    }
    let Value::Data(d, args) = force(g, ty.clone())? else {
        return Ok(false);
    };
    let data = g.data(d);
    if data.sort() == Sort::Prop {
        return Ok(false);
    }
    let functions = data.ctors().iter().any(|c| {
        c.fields
            .iter()
            .zip(&c.field_erased)
            .any(|((_, t), erased)| !erased && matches!(t.strip_loc(), Term::Pi(..)))
    });
    if functions {
        return Ok(false);
    }
    for arg in args.iter() {
        match force(g, arg.clone())? {
            Value::Pi(..) | Value::Sort(_) => return Ok(false),
            arg @ Value::Data(..) if !plain_data(g, &arg, depth + 1)? => return Ok(false),
            _ => {}
        }
    }
    Ok(true)
}

/// The most nodes a side's normal form may have for rule 3 to look at it.
const NORMAL_FORM_CAP: u64 = 1 << 20;

/// Whether normal form `term` is first-order data (§6a rule 3): constructors
/// and literals all the way down. A lambda, a type or a stuck call (a
/// sealed function's argument, an opaque function's call) is refused,
/// whatever the equation's type: comparing two lambdas goes under their
/// binders, where a sealed function would compute on a variable.
///
/// Two parts are not looked at, since nothing about a variable can be
/// learnt from them (docs/reviews/SW-5554-bag-pilot.md, "Rule 3 on bags"):
/// a constructor's proof fields (fields whose type is a proposition), which
/// conversion compares irrelevantly (docs/core.md, rule I), so they never
/// decide whether two values are equal; and `Quot.mk`'s type and relation.
/// Those can differ from the type's until the home's functions unfold
/// (`examples/projects/accept/abstract-type-quot-relation`), so comparing
/// them may compute under their binders, but nothing reads them back out
/// of a value (`Quot.lift` and `Quot.ind` see only the representative)
/// and both sides of the equation have one type, so whatever that
/// comparison computes stays inside this equation, which holds whenever
/// the home type-checks. The representative must be first-order data like
/// the rest.
fn first_order(g: &Ev, term: &Term) -> bool {
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        match t {
            Term::Loc(_, inner) => stack.push(inner),
            Term::Nat(_) | Term::Chars(_) => {}
            Term::Ctor(d, c, fields) => {
                let ctor = &g.data(*d).ctors()[*c];
                for (k, field) in fields.iter().enumerate() {
                    if ctor.field_sorts.get(k) != Some(&Sort::Prop) {
                        stack.push(field);
                    }
                }
            }
            Term::Quot(QuotForm::Mk, args, ..) if args.len() == QuotForm::Mk.arity() => {
                stack.push(&args[2]);
            }
            _ => return false,
        }
    }
    true
}

/// What computing a closed goal with the sealed definitions unfolded
/// found ([`closed_sealed`]).
pub(crate) enum ClosedSealed {
    /// The two sides are the same data: the sealed definitions they reach,
    /// which a helper proving the goal unfolds.
    Same(Rc<[DefId]>),
    /// They are different data: what each side computed to.
    Differ(Term, Term),
}

/// §6a rule 3: outside an abstract type's home, a closed equation `a = b`
/// (no variable or unknown in either side) whose sides, computed with the
/// sealed definitions unfolded, are equal first-order data
/// ([`first_order`]), is proved by a generated helper that unfolds every
/// sealed definition the two sides reach. `None` if it isn't such an equation, or they differ even so.
/// Elsewhere sealed definitions stay stuck, so a proof about a variable
/// uses the home's lemmas.
pub(crate) fn closed_sealed_refl(
    cx: &mut Ctx,
    a: &Value,
    b: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    if cx.e.tables.abstract_homes_all().is_empty() {
        return Ok(None);
    }
    let Value::Eq(ty, _, _) = force(&cx.g(), expected.clone())? else {
        return Ok(None);
    };
    if !plain_data(&cx.g(), &ty, 0)? {
        return Ok(None);
    }
    match closed_sealed(cx, &[a, b], None)? {
        Some(ClosedSealed::Same(set)) => crate::lift::draft_unfolding(cx, expected, set).map(Some),
        _ => Ok(None),
    }
}

/// [`closed_sealed_refl`]'s computation, for `[auto]` too (SW-7697), which
/// proves what `byComputing` does and reports a goal that computes to
/// different data as false. `goal` is the closed proposition to decide: an
/// equation as written, or a call of a sealed definition that computes to
/// one, as `fine "2026-12-23"` does for `def fine (text: Text): Prop :=
/// problem text = None`. `None` if it has a variable or an unknown in it,
/// reaches no definition sealed here, or doesn't compute to an equation
/// of first-order data.
pub(crate) fn closed_sealed_goal(cx: &mut Ctx, goal: &Value) -> Result<Option<ClosedSealed>> {
    if cx.e.tables.abstract_homes_all().is_empty() {
        return Ok(None);
    }
    closed_sealed(cx, &[goal], Some(goal))
}

/// Computes the closed `roots` with the sealed definitions they reach
/// unfolded: the two sides of an equation, or with `goal` the one
/// proposition, which must then compute to an equation at a type that is
/// data all the way down.
fn closed_sealed(
    cx: &mut Ctx,
    roots: &[&Value],
    goal: Option<&Value>,
) -> Result<Option<ClosedSealed>> {
    let g = cx.g();
    let closed = |cx: &Ctx, v: &Value| -> Result<Option<Term>> {
        let term = quote_as_written(&cx.g(), cx.level(), v)?;
        let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
        let open = term.subterms().any(|(t, binders)| match t {
            Term::Meta(_) => true,
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) => *i >= binders,
            _ => false,
        });
        Ok((!open).then_some(term))
    };
    let mut terms = Vec::new();
    for root in roots {
        let Some(term) = closed(cx, root)? else {
            return Ok(None);
        };
        terms.push(term);
    }
    let Some(reach) = cx.e.sealed_reach(&terms.iter().collect::<Vec<_>>()) else {
        return Ok(None);
    };
    if reach.is_empty() || reach.iter().all(|&f| cx.e.sealed_outside(f).is_none()) {
        return Ok(None);
    }
    let set: Rc<[DefId]> = reach.into();
    let budget = &g.machine.budget;
    let guard = g.machine.transparent.set(set.clone());
    cx.e.attempt.store.metas_taken_back();
    let was = g.machine.glue.replace(false);
    // The two sides' normal forms and whether they are the same, if both
    // are first-order data.
    type Found = Option<(bool, Term, Term)>;
    let found: std::result::Result<Found, ResourceError> = budget.aside(budget.limits(), || {
        let (a, b) = match goal {
            None => (eval(&g, &cx.env, &terms[0])?, eval(&g, &cx.env, &terms[1])?),
            Some(_) => match force(&g, eval(&g, &cx.env, &terms[0])?)? {
                Value::Eq(ty, a, b) if plain_data(&g, &ty, 0)? => ((*a).clone(), (*b).clone()),
                _ => return Ok(None),
            },
        };
        let mut normal = Vec::new();
        for side in [&a, &b] {
            match quote_at_most(&g, cx.level(), side, NORMAL_FORM_CAP)? {
                Some(term) if first_order(&g, &term) => normal.push(term),
                _ => return Ok(None),
            }
        }
        let same = conv(&g, cx.level(), &a, &b)?;
        let b = normal.pop().expect("two sides");
        let a = normal.pop().expect("two sides");
        Ok(Some((same, a, b)))
    });
    g.machine.glue.set(was);
    drop(guard);
    cx.e.attempt.store.metas_taken_back();
    let found = match found {
        Err(e) if e != ResourceError::Deadline && budget.exhausted().is_none() => None,
        found => found?,
    };
    Ok(found.map(|(same, a, b)| match same {
        true => ClosedSealed::Same(set),
        false => ClosedSealed::Differ(a, b),
    }))
}
