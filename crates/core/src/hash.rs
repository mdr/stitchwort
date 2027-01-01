//! Content hashes of checked declarations (DESIGN.md §11).
//!
//! A definition's hash covers its kind, type and body. A reference to another
//! declaration is hashed as that declaration's hash, so a hash covers
//! everything a definition depends on, transitively. A recursive reference is
//! hashed as a fixed marker, which keeps recursion from looping.
//!
//! A theorem has two hashes (docs/proposals/sealed-theorems.md §3.8). Its
//! *full* hash ([`def_hash`]) covers its statement and its proof, and
//! identifies the checked proof. Its *interface* hash ([`interface_hash`])
//! covers its statement alone, and is what a reference to it is hashed as.
//! A proof never computes and nothing compares two proofs (rules F and I,
//! docs/core.md "Proof irrelevance"), so nothing that uses a theorem can
//! depend on which proof it has, and editing a proof changes no other
//! declaration's hash. What a proof relies on (open goals, axioms) is not in
//! the interface: it is found by walking bodies (`assumption.rs`).
//!
//! A group of definitions that call each other (two or more, submitted to
//! `define_group` together) is hashed as a unit, after Unison
//! (docs/proposals/mutual-recursion.md §8.4): the members are put in a
//! canonical order, the group's hash covers every member's full declaration
//! in that order, with references to members hashed as their index in it,
//! and each member's hash is the group's hash and its index. So changing any
//! member changes every member's hash. The order is by each member's *shape*
//! (its hash with every reference to a member replaced by one marker), so
//! moving members around in the source doesn't change their hashes; members
//! with the same shape are ordered by full name. Only final groups
//! are hashed, and the shapes are never stored.
//!
//! A group of data types declared together (two or more, by
//! `declare_data_group`) is hashed as a unit in the same way, ordered by name
//! (data types are nominal, so no shapes are needed), ties broken by
//! declaration order. The group's hash covers the shared parameters and
//! universe, the number of members, and each member's name and constructors;
//! a reference to a member, whether as a type, a constructor or a `case`, is
//! its index in that order (and a constructor's index after it). So changing
//! any constructor of any member changes every member's hash.
//!
//! Left out, so they don't affect identity: the definition's own name, binder
//! names, local variable names (variables are de Bruijn indices) and source
//! locations. Data types are nominal, so their names *are* included, along
//! with their constructors' names, their fields' names, and whether they're
//! records.
//!
//! A data type's index telescope and its constructors' result indices, and
//! which branches of a `case` are impossible, are hashed only when present
//! (docs/proposals/indexed-families.md §6.9), so a type without indices and
//! a case without impossible branches hash as they did before indices.
//!
//! A term is walked with a work list, since it can nest more deeply than
//! recursion could follow. So are the declarations it refers to, since a
//! chain of them can be as long as a program: a walk that meets references
//! to declarations with no hash yet asks for them ([`Refs`]) and comes to
//! nothing, they are hashed from a list ([`settle`]), and the walk is made
//! again. A declaration whose references have their hashes, as when a file
//! is hashed in order, is walked once, any other again (a group's shapes
//! first).
//!
//! A declaration that isn't final has no hash, and nothing that depends on
//! it has one. A final declaration can depend on one that isn't:
//! `check::fail_admitted` fails one whose companions (`f.unfold`) were
//! admitted before the refusal, and they still mention it. It forgets the
//! hashes made of them before.

use std::borrow::Cow;
use std::cell::{Cell, RefCell};

use crate::budget::Result;
use crate::collections::{HashMap, HashSet};
use crate::ev::Ev;
use crate::globals::{Assumption, Data, HashKey, State};
use crate::term::{DataId, DefId, Icit, ProofMark, QuotForm, Sort, Term};

/// A 256-bit content hash.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ContentHash(pub [u8; 32]);

impl ContentHash {
    pub fn hex(&self) -> String {
        self.0.iter().map(|b| format!("{b:02x}")).collect()
    }
}

impl std::fmt::Debug for ContentHash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "#{}", &self.hex()[..12])
    }
}

/// What a declaration refers to itself as, inside its own hash.
#[derive(Clone, Copy)]
enum Itself<'a> {
    Def(DefId),
    Data(DataId),
    /// The members of a group: each is the marker `member` alone (for a
    /// member's shape), or with its index in `order` (`order[i]` is the
    /// position in `members` of the member with index `i`).
    Group {
        members: &'a [DefId],
        order: Option<&'a [usize]>,
    },
    /// The members of a data group: each is the marker `member` with its
    /// index in `order`, as for a group of definitions.
    DataGroup {
        members: &'a [DataId],
        order: &'a [usize],
    },
}

/// The name the hasher's guard reports.
const PASS: &str = "hasher";

/// A hash that another is made from.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Need {
    /// Of a definition, its proof included if it is a theorem.
    Def(DefId),
    /// Of a theorem's statement.
    Interface(DefId),
    Data(DataId),
}

/// The hashes of other declarations that one walk reads, in one mode. Those
/// that aren't known are noted, and what the walk makes is then no hash of
/// anything: it is dropped, and [`Refs::keep`] keeps nothing. The same goes
/// for a walk that reads of a declaration with no hash.
struct Refs<'r> {
    mode: Mode<'r>,
    /// The needs met with no known answer, each once, in the order met.
    asked: RefCell<Asked>,
    /// The needs found to have no hash: a declaration that isn't final, and
    /// what depends on one.
    none: RefCell<HashSet<Need>>,
    /// Whether the walk being made read one of [`Refs::none`].
    read_none: Cell<bool>,
}

/// What a walk asks for: a list, and the same as a set, since a long body may
/// mention one declaration many times.
#[derive(Default)]
struct Asked {
    order: Vec<Need>,
    seen: HashSet<Need>,
}

impl<'r> Refs<'r> {
    fn new(mode: Mode<'r>) -> Self {
        Refs {
            mode,
            asked: RefCell::default(),
            none: RefCell::default(),
            read_none: Cell::default(),
        }
    }

    /// Whether every hash read so far was known.
    fn whole(&self) -> bool {
        self.asked.borrow().order.is_empty()
    }

    fn known(&self, g: &Ev, need: Need) -> Option<Option<ContentHash>> {
        match cached(g, need, self.mode) {
            Some(hash) => Some(Some(hash)),
            None => self.none.borrow().contains(&need).then_some(None),
        }
    }

    /// The hash of `need`, `None` for one that has none, and for one asked
    /// for.
    fn read(&self, g: &Ev, need: Need) -> Option<ContentHash> {
        match self.known(g, need) {
            Some(hash) => {
                self.read_none.set(self.read_none.get() || hash.is_none());
                hash
            }
            None => {
                let mut asked = self.asked.borrow_mut();
                if asked.seen.insert(need) {
                    asked.order.push(need);
                }
                None
            }
        }
    }

    /// Remembers the hash of `need`, if the walk that made it read a hash at
    /// every reference.
    fn keep(&self, g: &Ev, need: Need, hash: ContentHash) {
        if !self.whole() || self.read_none.get() {
            return;
        }
        let (key, cache) = match need {
            Need::Interface(id) => {
                self.mode.interfaces(g).borrow_mut().insert(id, hash);
                return;
            }
            Need::Def(id) => (HashKey::Def(id), self.mode.cache(g)),
            Need::Data(id) => (HashKey::Data(id), self.mode.cache(g)),
        };
        cache.borrow_mut().insert(key, hash);
    }
}

fn cached(g: &Ev, need: Need, mode: Mode<'_>) -> Option<ContentHash> {
    let key = match need {
        Need::Interface(id) => return mode.interfaces(g).borrow().get(&id).copied(),
        Need::Def(id) => HashKey::Def(id),
        Need::Data(id) => HashKey::Data(id),
    };
    mode.cache(g).borrow().get(&key).copied()
}

/// The hash of `need`, `None` if it or something it depends on isn't final.
fn hash_of(g: &Ev, need: Need, mode: Mode<'_>) -> Result<Option<ContentHash>> {
    match cached(g, need, mode) {
        Some(hash) => Ok(Some(hash)),
        None => settled(g, mode, |refs| walk(g, need, refs)),
    }
}

/// What `make` makes once the hashes it reads are all known.
fn settled<T>(g: &Ev, mode: Mode<'_>, make: impl Fn(&Refs) -> Result<T>) -> Result<T> {
    g.machine.budget.nesting(PASS)?;
    let refs = Refs::new(mode);
    loop {
        let made = make(&refs)?;
        if refs.whole() {
            return Ok(made);
        }
        settle(g, &refs)?;
    }
}

/// Finds the hashes `refs` was asked for, and before each those it is made
/// from.
fn settle(g: &Ev, refs: &Refs<'_>) -> Result<()> {
    let mut pending = refs.asked.take().order;
    pending.reverse();
    let mut begun: HashSet<Need> = HashSet::default();
    while let Some(&need) = pending.last() {
        if refs.known(g, need).is_some() {
            pending.pop();
            continue;
        }
        let first = begun.insert(need);
        if first {
            g.machine.budget.nesting(PASS)?;
        }
        let hash = walk(g, need, refs)?;
        let asked = refs.asked.take().order;
        if asked.is_empty() {
            if hash.is_none() {
                refs.none.borrow_mut().insert(need);
            }
            pending.pop();
        } else if first {
            pending.extend(asked.into_iter().rev());
        } else {
            // Its own hash is among those it is made from. The kernel admits
            // no such declarations but in a group, which is hashed as one.
            return Err(g.machine.budget.too_deep(PASS));
        }
    }
    Ok(())
}

/// Hashes `need`, whose hash isn't known, reading the hashes of what it
/// refers to from `refs`: no hash of anything unless they were all known
/// ([`Refs::whole`]). A hash made is kept.
fn walk(g: &Ev, need: Need, refs: &Refs<'_>) -> Result<Option<ContentHash>> {
    refs.read_none.set(false);
    let hash = match need {
        Need::Def(id) => walk_def(g, id, refs)?,
        Need::Interface(id) => Some(walk_interface(g, id, refs)?),
        Need::Data(id) => walk_data(g, id, refs)?,
    };
    Ok(hash.filter(|_| !refs.read_none.get()))
}

/// Which hash is being computed: the content hash, the one without proofs
/// ([`proofless_hash`]), or the content hash with names put back
/// ([`renamed_def_hash`]).
#[derive(Clone, Copy)]
enum Mode<'r> {
    Content,
    Proofless,
    Renamed(&'r Renaming),
}

impl<'r> Mode<'r> {
    fn cache<'a>(self, g: &'a Ev) -> &'a RefCell<HashMap<HashKey, ContentHash>>
    where
        'r: 'a,
    {
        match self {
            Mode::Content => &g.caches.hashes,
            Mode::Proofless => &g.caches.proofless,
            Mode::Renamed(r) => &r.hashes,
        }
    }

    /// Where theorems' interface hashes are kept (without proofs, a theorem
    /// is hashed as a definition).
    fn interfaces<'a>(self, g: &'a Ev) -> &'a RefCell<HashMap<DefId, ContentHash>>
    where
        'r: 'a,
    {
        match self {
            Mode::Renamed(r) => &r.interfaces,
            Mode::Content | Mode::Proofless => &g.caches.interfaces,
        }
    }

    fn proofless(self) -> bool {
        matches!(self, Mode::Proofless)
    }

    /// A data type's full name as hashed.
    fn data_path<'a>(self, path: &'a str) -> Cow<'a, str>
    where
        'r: 'a,
    {
        match self {
            Mode::Renamed(r) => r.data_path(path),
            _ => Cow::Borrowed(path),
        }
    }

    /// A definition's full name, where the order of a group goes by it.
    fn def_path<'a>(self, path: &'a str) -> Cow<'a, str> {
        match self {
            Mode::Renamed(r) => r.under(path).map_or(Cow::Borrowed(path), Cow::Owned),
            _ => Cow::Borrowed(path),
        }
    }
}

/// Names to put back while hashing, so that a rename of data types,
/// constructors, fields or ability operations (whose names are hashed,
/// since data types are nominal) can be checked to change nothing else:
/// the project after the rename, hashed with its new names mapped to the
/// old, has the hashes it had before (docs/proposals/refactoring.md §3.2,
/// R7). A definition's name isn't hashed, but the request type of a partial
/// one is named after it, and definitions of one shape that call each other
/// are ordered by theirs. Hashes computed this way are kept here, apart from
/// the content hashes.
#[derive(Default)]
pub struct Renaming {
    /// Data types' full names, new to old.
    types: crate::collections::HashMap<String, String>,
    /// Declarations' and namespaces' full names, new to old, for what is
    /// named under them.
    owners: Vec<(String, String)>,
    /// Parameters: the full name of the definition they are in, and their
    /// names, new and old.
    params: Vec<(String, String, String)>,
    /// Constructors (and ability operations), by their data type's new full
    /// name and their new name, to their old name.
    ctors: crate::collections::HashMap<(String, String), String>,
    /// Fields, by their data type's new full name and their new name, to
    /// their old name, in every constructor that has one.
    fields: crate::collections::HashMap<(String, String), String>,
    /// Text literals of generated definitions that spell a renamed name
    /// (a derived `Show`'s `"Circle"` and `", radius = "`), by the
    /// definition's new full name: each new text to the old.
    literals: crate::collections::HashMap<String, Vec<Literal>>,
    /// Those of the derived `Show`s made for a type inside another's,
    /// `Rose.%m1%show` for the `W (Rose a)` in a `Rose`, whose names don't
    /// say of which type they are.
    nested: Vec<Literal>,
    hashes: std::cell::RefCell<crate::collections::HashMap<HashKey, ContentHash>>,
    interfaces: std::cell::RefCell<crate::collections::HashMap<DefId, ContentHash>>,
}

impl Renaming {
    /// Hashes data type `new` (its full name) as `old`.
    pub fn data_type(&mut self, new: &str, old: &str) {
        self.types.insert(new.to_string(), old.to_string());
    }

    /// Hashes what is named under `new`, a declaration's or a namespace's
    /// full name, as named under `old`.
    pub fn owner(&mut self, new: &str, old: &str) {
        self.owners.push((new.to_string(), old.to_string()));
    }

    /// Hashes the fields called `new` in the requests of definition `owner`,
    /// and of those in it, as `old`: they are named as its parameters.
    pub fn param(&mut self, owner: &str, new: &str, old: &str) {
        (self.params).push((owner.to_string(), new.to_string(), old.to_string()));
    }

    /// The full name of constructor `name` of `data`, if it is named after a
    /// definition, as a request is: `down.request`.
    fn request(data: &Data, name: &str) -> Option<String> {
        let root = data.path.strip_suffix(&*data.name)?;
        name.contains('.').then(|| format!("{root}{name}"))
    }

    /// Field `name` of constructor `ctor` of `data`, as hashed, if its name
    /// is another then.
    fn field_name(&self, data: &Data, ctor: &str, name: &str) -> Option<String> {
        if let Some(old) = Self::member(&self.fields, &data.path, name) {
            return Some(old);
        }
        if self.params.is_empty() {
            return None;
        }
        let request = Self::request(data, ctor)?;
        (self.params.iter())
            .find(|(owner, new, _)| {
                new == name
                    && (request.strip_prefix(owner.as_str()))
                        .is_some_and(|rest| rest.starts_with('.'))
            })
            .map(|(.., old)| old.clone())
    }

    /// Whether anything of `env` may be hashed with another name. That of a
    /// parameter is in few programs, and hashing all of one again costs.
    pub fn is_of(&self, env: &crate::env::Env) -> bool {
        let named = |data: &Data| {
            (data.ctors.iter()).any(|ctor| {
                ctor.name.contains('.')
                    && (ctor.fields.iter())
                        .any(|(field, _)| self.field_name(data, &ctor.name, field).is_some())
            })
        };
        !self.types.is_empty()
            || !self.owners.is_empty()
            || !self.ctors.is_empty()
            || !self.fields.is_empty()
            || env.datas().iter().any(named)
    }

    fn data_path<'a>(&'a self, path: &'a str) -> Cow<'a, str> {
        match self.types.get(path) {
            Some(old) => Cow::Borrowed(old),
            // A type that is renamed itself is in `types`.
            None if self.owners.iter().any(|(new, _)| new == path) => Cow::Borrowed(path),
            None => self.under(path).map_or(Cow::Borrowed(path), Cow::Owned),
        }
    }

    /// The old name of `path`, if it is one of the [`Renaming::owners`]' or
    /// is under one: the longest.
    fn under(&self, path: &str) -> Option<String> {
        (self.owners.iter())
            .filter_map(|(new, old)| {
                let rest = path.strip_prefix(new.as_str())?;
                (rest.is_empty() || rest.starts_with(['.', '%'])).then_some((new.len(), old, rest))
            })
            .max_by_key(|(length, ..)| *length)
            .map(|(_, old, rest)| format!("{old}{rest}"))
    }

    /// Constructor `name` of `data`, as hashed, if its name is another then.
    /// A request type's constructor is named after the definition it is a
    /// call of, `down.request`, from the same root as the type is.
    fn ctor_name(&self, data: &Data, name: &str) -> Option<String> {
        if let Some(old) = Self::member(&self.ctors, &data.path, name) {
            return Some(old);
        }
        let root = data.path.strip_suffix(&*data.name)?;
        let old = self.under(&Self::request(data, name)?)?;
        Some(old.strip_prefix(root).unwrap_or(&old).to_string())
    }

    /// Hashes constructor `new` of data type `data` (its new full name) as
    /// `old`: the last component of the name, as declared.
    pub fn ctor(&mut self, data: &str, new: &str, old: &str) {
        (self.ctors).insert((data.to_string(), new.to_string()), old.to_string());
    }

    /// Hashes field `new` of data type `data` (its new full name) as `old`.
    pub fn field(&mut self, data: &str, new: &str, old: &str) {
        (self.fields).insert((data.to_string(), new.to_string()), old.to_string());
    }

    /// Hashes the text literal `new` as `old` in the derived `Show` of data
    /// type `data` (its new full name), which writes constructors' and
    /// fields' names out, and in those made for it inside another type.
    pub fn shown(&mut self, data: &str, new: &str, old: &str) {
        let literal: Literal = (new.chars().collect(), old.chars().collect());
        (self.literals.entry(format!("{data}.%show")).or_default()).push(literal.clone());
        self.nested.push(literal);
    }

    fn literals_of(&self, def: &str) -> &[Literal] {
        let last = def.rsplit('.').next().unwrap_or(def);
        if last.starts_with("%m") && last.ends_with("%show") {
            return &self.nested;
        }
        self.literals.get(def).map_or(&[], Vec::as_slice)
    }

    pub fn is_empty(&self) -> bool {
        self.types.is_empty()
            && self.owners.is_empty()
            && self.params.is_empty()
            && self.ctors.is_empty()
            && self.fields.is_empty()
    }

    /// `name`, a member of data type `data` (its new full name), as hashed:
    /// `name` may be the member's own name or end with it after a dot.
    fn member(
        map: &crate::collections::HashMap<(String, String), String>,
        data: &str,
        name: &str,
    ) -> Option<String> {
        let (prefix, last) = match name.rfind('.') {
            Some(dot) => name.split_at(dot + 1),
            None => ("", name),
        };
        let old = map.get(&(data.to_string(), last.to_string()))?;
        Some(format!("{prefix}{old}"))
    }
}

/// A text literal to hash as another: the new text, then the old.
type Literal = (Vec<char>, Vec<char>);

/// [`def_hash`] with the names of `renaming` put back. For a stated
/// theorem (whose proof isn't here), its content hash, if known: one
/// replayed from the check cache was checked against what it mentions
/// unchanged.
pub fn renamed_def_hash(g: &Ev, id: DefId, renaming: &Renaming) -> Result<Option<ContentHash>> {
    hash_of(g, Need::Def(id), Mode::Renamed(renaming))
}

/// [`data_hash`] with the names of `renaming` put back.
pub fn renamed_data_hash(g: &Ev, id: DataId, renaming: &Renaming) -> Result<Option<ContentHash>> {
    hash_of(g, Need::Data(id), Mode::Renamed(renaming))
}

/// `None` for a definition that isn't final (pending, or failed), or that
/// depends on a declaration that isn't. For a
/// theorem this is its full hash, proof included; a reference to it hashes
/// as its [`interface_hash`].
pub fn def_hash(g: &Ev, id: DefId) -> Result<Option<ContentHash>> {
    hash_of(g, Need::Def(id), Mode::Content)
}

/// The content hash of definition `id` with its proofs left out: what a run
/// computes, which never looks at a proof (`erase.rs`). It is [`def_hash`]
/// with every subterm at a proof position hashed as one marker, and every
/// declaration referred to hashed by this hash in turn. A proof position is
/// a subterm the run never computes: an argument at a parameter whose type
/// is a proposition, a call of a definition whose result is a proof (a
/// theorem, applied or not), a constructor's field whose type is a
/// proposition, a data type's proof parameter, `J`'s proof (a cast into
/// data keeps its ends, the equation annotating it, which rule K computes
/// by), `Quot.lift`'s proof that its function respects the relation, and
/// `Quot.ind` and `Quot.sound`. A definition whose result is a proof is its type alone.
/// It is the same as [`def_hash`] for a definition with no proofs in it or
/// in what it mentions. Statements (types) are kept, so two definitions
/// with the same hash here have statements that say the same, up to the
/// proofs inside the definitions they mention. An open goal (`?`) or a
/// failed proof's stand-in at a proof position hashes like any proof, so
/// anything keyed on this hash must carry the goals relied on beside it.
///
/// The refactoring tools compare it to accept a change to a definition's
/// embedded proofs (`Promise::ProofsOnly`); it decides nothing the kernel
/// accepts, and nothing is cached by it. `None` while a declaration it
/// depends on isn't final.
pub fn proofless_hash(g: &Ev, id: DefId) -> Result<Option<ContentHash>> {
    hash_of(g, Need::Def(id), Mode::Proofless)
}

/// [`data_hash`] without proofs: see [`proofless_hash`].
pub fn proofless_data_hash(g: &Ev, id: DataId) -> Result<Option<ContentHash>> {
    hash_of(g, Need::Data(id), Mode::Proofless)
}

fn walk_def(g: &Ev, id: DefId, refs: &Refs<'_>) -> Result<Option<ContentHash>> {
    let mode = refs.mode;
    let def = g.def(id);
    if def.state == State::Final
        && let Some(prim) = g.env.builtins().primitive(id)
    {
        // `Delay` and its constants have no body: they're their name and
        // type (docs/proposals/partial.md §7.2).
        let mut h = Hasher::new(g, Itself::Def(id), refs);
        h.tag("primitive");
        h.str(prim.name());
        h.term(&def.ty)?;
        let hash = h.finish();
        refs.keep(g, Need::Def(id), hash);
        return Ok(Some(hash));
    }
    if def.state == State::Final && g.env.builtins().float_primitive(id).is_some() {
        let hash = walk_float_primitive(g, id, crate::float::FLOAT_CONTRACT, refs)?
            .expect("a float primitive");
        refs.keep(g, Need::Def(id), hash);
        return Ok(Some(hash));
    }
    if def.state == State::Final
        && let Some(label) = def.assumption()
    {
        // An assumption has no body: it's its label and type, the same
        // with or without proofs. The label is the one place a name is
        // hashed, so two `?`s with the same goal stay distinct, a stand-in
        // never hashes as a goal, and filling the gap changes every user's
        // hash (docs/core.md "Assumptions (open goals)").
        let mut h = Hasher::new(g, Itself::Def(id), refs);
        match label.kind {
            crate::globals::AssumptionKind::Goal(hole) => {
                h.tag("assume");
                h.str(&label.owner);
                h.usize(hole as usize);
            }
            crate::globals::AssumptionKind::Error => {
                h.tag("assume-error");
                h.str(&label.owner);
            }
        }
        h.term(&def.ty)?;
        let hash = h.finish();
        refs.keep(g, Need::Def(id), hash);
        return Ok(Some(hash));
    }
    // A theorem left stated before its proof was checked has no full hash:
    // nobody knows its proof. A reader that asks has mistaken it for a
    // proved one, and "no hash" would read as "not final" (SW-4744).
    assert!(
        !(def.unproved && !mode.proofless()),
        "internal error: the full hash of `{}`, a theorem whose proof hasn't been checked",
        def.path
    );
    // A stated theorem's proof isn't here. Its full hash is the one
    // recorded when it was proved, which whoever made it puts in the cache
    // (the check cache's replay); without proofs it's its statement, as a
    // proved theorem's is, and it is in no group. Written here from its
    // proof mark, which both makers checked: `Hasher::declaration` asks
    // `proof_positions`, which says "not a proof" when it runs out of
    // resources, and would then hash a body there isn't.
    if def.stated && mode.proofless() {
        debug_assert!(def.proof);
        let mut h = Hasher::new(g, Itself::Def(id), refs);
        h.tag("proof-def");
        h.bool(def.theorem);
        h.term(&def.ty)?;
        let hash = h.finish();
        refs.keep(g, Need::Def(id), hash);
        return Ok(Some(hash));
    }
    if let (Mode::Renamed(_), true, None) = (mode, def.stated, def.body.as_ref()) {
        let hash = g.caches.hashes.borrow().get(&HashKey::Def(id)).copied();
        if let Some(hash) = hash {
            refs.keep(g, Need::Def(id), hash);
        }
        return Ok(hash);
    }
    let (State::Final, Some(_)) = (def.state, def.body.as_ref()) else {
        return Ok(None);
    };
    // A group is hashed as a whole, so without a member that was failed
    // (`check::fail_admitted`) it has no hash.
    let failed = |m: &DefId| g.def(*m).state == State::Failed;
    if def.group.iter().flat_map(|m| m.iter()).any(failed) {
        return Ok(None);
    }
    // Without proofs, a group is its members that compute: one whose result
    // is a proof is its statement alone, and the others never mention it
    // (a call of it is a proof, the marker), so it stands apart. A lifted
    // `match` of a recursive theorem is then part of the theorem's proof.
    let members: Option<Vec<DefId>> = match (&def.group, mode) {
        (None, _) => None,
        (Some(m), Mode::Content | Mode::Renamed(_)) => Some(m.to_vec()),
        (Some(m), Mode::Proofless) => {
            let mut computing = Vec::new();
            for &member in m.iter() {
                let proof = crate::erase::try_proof_positions(g, member)?;
                if !proof.is_some_and(|p| p.result) {
                    computing.push(member);
                }
            }
            Some(computing)
        }
    };
    if let Some(members) = members.filter(|m| m.len() > 1 && m.contains(&id)) {
        walk_group(g, &members, refs)?;
        return Ok(cached(g, Need::Def(id), mode));
    }
    let mut h = Hasher::new(g, Itself::Def(id), refs);
    h.declaration(id)?;
    let hash = h.finish();
    refs.keep(g, Need::Def(id), hash);
    Ok(Some(hash))
}

/// The definitions definition `id` may unfold that checking it can meet,
/// sorted: its transparency set (the closure of its `unfolding` list, each
/// opaque definition in it bringing its own list and its opaque
/// group-mates, as `check::transparency` builds it) less those its type and
/// body can't reach. What can be reached is followed through references:
/// a definition's type, a body that isn't a proof (a theorem's is sealed,
/// so editing a proof still moves no other hash), and a data type's
/// parameters, indices and constructors. Every term checking meets is
/// built from these, so the rest of the set changes nothing about the
/// check, and the hash leaves it out: an abstract type's home gives each
/// declaration every sealed definition admitted before it
/// (docs/proposals/abstract-types.md §6a rule 1), which would otherwise
/// tie a declaration's hash to its place in the file (SW-6177).
fn reachable_unfolding(g: &Ev, id: DefId) -> Vec<DefId> {
    use crate::assumption::{Decl, term_mentions};
    let def = g.def(id);
    if def.unfolding.is_empty() {
        return Vec::new();
    }
    let mut set = std::collections::BTreeSet::new();
    let mut pending: Vec<DefId> = def.unfolding.to_vec();
    while let Some(other) = pending.pop() {
        if set.insert(other) {
            let unfolded = g.def(other);
            pending.extend(unfolded.unfolding.iter().copied());
            if let Some(group) = &unfolded.group {
                pending.extend(
                    (group.iter().copied()).filter(|m| g.def(*m).opaque && !g.def(*m).theorem),
                );
            }
        }
    }
    let builtins = g.env.builtins();
    let mut reached = std::collections::BTreeSet::new();
    let mut seen: crate::collections::HashSet<Decl> = Default::default();
    let mut nodes: Vec<Decl> = Vec::new();
    let push = |term: &Term, nodes: &mut Vec<Decl>| {
        term_mentions(builtins, term, &mut |d| nodes.push(d));
    };
    push(&def.ty, &mut nodes);
    if let Some(body) = &def.body {
        push(body, &mut nodes);
    }
    while let Some(node) = nodes.pop() {
        if reached.len() == set.len() {
            break;
        }
        if !seen.insert(node) {
            continue;
        }
        match node {
            Decl::Def(other) => {
                if set.contains(&other) {
                    reached.insert(other);
                }
                let other = g.def(other);
                push(&other.ty, &mut nodes);
                if !other.theorem
                    && let Some(body) = &other.body
                {
                    push(body, &mut nodes);
                }
            }
            Decl::Data(data) => {
                let data = g.data(data);
                for (_, ty) in data.params().iter().chain(data.indices()) {
                    push(ty, &mut nodes);
                }
                for ctor in data.ctors() {
                    for (_, ty) in &ctor.fields {
                        push(ty, &mut nodes);
                    }
                    for r in &ctor.result {
                        push(r, &mut nodes);
                    }
                }
            }
        }
    }
    reached.into_iter().collect()
}

/// Whether definition `id` is referred to by its [`interface_hash`]: a final
/// theorem with a proof, or a stated theorem, whose proof was checked where
/// it was made or, for one left stated, is checked elsewhere in the run
/// (docs/core.md, "Stated theorems"); so a user's hash is the
/// same whichever of the two a session holds. An assumption (a `?` goal, or the stand-in for a
/// theorem whose proof failed) is referred to by its own hash, whose tag
/// says what it is, so a failed proof still changes every user's hash.
pub fn has_interface(g: &Ev, id: DefId) -> bool {
    g.def(id).proof_hidden()
}

/// The interface hash of definition `id`: for a theorem, the tag `theorem`
/// and its statement (with what that mentions by these hashes in turn), so
/// two theorems with one statement have one interface hash, as they would
/// for the checker (rule I). For any other definition, its [`def_hash`]
/// (`None` for one that isn't final, or that depends on one).
pub fn interface_hash(g: &Ev, id: DefId) -> Result<Option<ContentHash>> {
    hash_of(g, referred(g, id, Mode::Content), Mode::Content)
}

/// The hash that a reference to definition `id` is hashed as.
fn referred(g: &Ev, id: DefId, mode: Mode<'_>) -> Need {
    if !mode.proofless() && has_interface(g, id) {
        Need::Interface(id)
    } else {
        Need::Def(id)
    }
}

fn walk_interface(g: &Ev, id: DefId, refs: &Refs<'_>) -> Result<ContentHash> {
    let mut h = Hasher::new(g, Itself::Def(id), refs);
    h.tag("theorem");
    h.term(&g.def(id).ty)?;
    let hash = h.finish();
    refs.keep(g, Need::Interface(id), hash);
    Ok(hash)
}

/// The hash of the type of definition `id` alone, with the hashes of what it
/// mentions: what a statement says, whatever its proof. `None` while a
/// definition it mentions isn't final.
pub fn type_hash(g: &Ev, id: DefId) -> Result<Option<ContentHash>> {
    settled(g, Mode::Content, |refs| {
        let mut h = Hasher::new(g, Itself::Def(id), refs);
        h.tag("type");
        h.term(&g.def(id).ty)?;
        Ok((!h.unfinished).then(|| h.finish()))
    })
}

/// The hash of float primitive `id` (today only `Float.toText`) under
/// version `contract` of the float contract: `None` if `id` isn't one. A
/// primitive has no body: it's its name, as the operation tag, the
/// contract's version and its type (docs/proposals/float.md §3.3). So two
/// primitives of the same type would hash differently, and a change of meaning (a new `FLOAT_CONTRACT`)
/// changes every hash that depends on one. [`def_hash`] uses the current
/// contract; another is for the test that a bump changes the hashes.
pub fn float_primitive_hash(g: &Ev, id: DefId, contract: u32) -> Result<Option<ContentHash>> {
    settled(g, Mode::Content, |refs| {
        refs.read_none.set(false);
        let hash = walk_float_primitive(g, id, contract, refs)?;
        Ok(hash.filter(|_| !refs.read_none.get()))
    })
}

fn walk_float_primitive(
    g: &Ev,
    id: DefId,
    contract: u32,
    refs: &Refs<'_>,
) -> Result<Option<ContentHash>> {
    let Some(op) = g.env.builtins().float_primitive(id) else {
        return Ok(None);
    };
    let def = g.def(id);
    let mut h = Hasher::new(g, Itself::Def(id), refs);
    h.tag("primitive");
    h.str(op.name());
    h.tag("float-contract");
    h.usize(contract as usize);
    h.term(&def.ty)?;
    Ok(Some(h.finish()))
}

/// `None` for a data type that isn't final: without its constructors, it
/// isn't yet the type it will be. Nor for one that depends on such a type.
pub fn data_hash(g: &Ev, id: DataId) -> Result<Option<ContentHash>> {
    hash_of(g, Need::Data(id), Mode::Content)
}

fn walk_data(g: &Ev, id: DataId, refs: &Refs<'_>) -> Result<Option<ContentHash>> {
    let mode = refs.mode;
    let data = g.data(id);
    if data.state != State::Final {
        return Ok(None);
    }
    if data.group.len() > 1 {
        walk_data_group(g, &data.group, refs)?;
        return Ok(cached(g, Need::Data(id), mode));
    }
    let mut h = Hasher::new(g, Itself::Data(id), refs);
    h.tag("data");
    h.str(&mode.data_path(&data.path));
    h.sort(data.sort);
    h.usize(data.params.len());
    for (_, ty) in &data.params {
        h.term(ty)?;
    }
    h.auto_params(data);
    h.no_eta(data);
    h.indices(data)?;
    h.ctors(data)?;
    let hash = h.finish();
    refs.keep(g, Need::Data(id), hash);
    Ok(Some(hash))
}

/// Hashes every member of a final group of two or more definitions, and
/// keeps their hashes.
fn walk_group(g: &Ev, members: &[DefId], refs: &Refs<'_>) -> Result<()> {
    let declaration = |h: &mut Hasher, id: DefId| h.declaration(id);
    // Every member's shape, then the canonical order: by shape, and by full
    // name where shapes are the same.
    let mut shapes = Vec::new();
    for &id in members {
        let mut h = Hasher::new(
            g,
            Itself::Group {
                members,
                order: None,
            },
            refs,
        );
        h.tag("shape");
        declaration(&mut h, id)?;
        shapes.push(h.finish().0);
    }
    // The shapes say nothing yet, and read all that the group does.
    if !refs.whole() {
        return Ok(());
    }
    let mut order: Vec<usize> = (0..members.len()).collect();
    order.sort_by(|&a, &b| {
        shapes[a]
            .cmp(&shapes[b])
            .then_with(|| {
                let name = |m: usize| refs.mode.def_path(&g.def(members[m]).path);
                name(a).cmp(&name(b))
            })
            .then(a.cmp(&b))
    });
    let mut h = Hasher::new(
        g,
        Itself::Group {
            members,
            order: Some(&order),
        },
        refs,
    );
    h.tag("group");
    h.usize(members.len());
    for &m in &order {
        declaration(&mut h, members[m])?;
    }
    let group = h.finish();
    for (index, &m) in order.iter().enumerate() {
        let mut h = Hasher::new(g, Itself::Def(members[m]), refs);
        h.tag("member");
        h.bytes(&group.0);
        h.usize(index);
        refs.keep(g, Need::Def(members[m]), h.finish());
    }
    Ok(())
}

/// Hashes every member of a final group of two or more data types, and
/// keeps their hashes.
fn walk_data_group(g: &Ev, members: &[DataId], refs: &Refs<'_>) -> Result<()> {
    let mode = refs.mode;
    // The canonical order: by name, and as declared where names are the same.
    let mut order: Vec<usize> = (0..members.len()).collect();
    order.sort_by(|&a, &b| {
        let name = |m: usize| mode.data_path(&g.data(members[m]).path);
        name(a).cmp(&name(b)).then(a.cmp(&b))
    });
    let first = g.data(members[0]);
    let mut h = Hasher::new(
        g,
        Itself::DataGroup {
            members,
            order: &order,
        },
        refs,
    );
    h.tag("data-group");
    h.usize(members.len());
    // The parameters and universe are the group's, shared by every member.
    h.sort(first.sort);
    h.usize(first.params.len());
    for (_, ty) in &first.params {
        h.term(ty)?;
    }
    h.auto_params(first);
    for &m in &order {
        let data = g.data(members[m]);
        h.tag("data");
        h.str(&mode.data_path(&data.path));
        h.no_eta(data);
        h.indices(data)?;
        h.ctors(data)?;
    }
    let group = h.finish();
    for (index, &m) in order.iter().enumerate() {
        let mut h = Hasher::new(g, Itself::Data(members[m]), refs);
        h.tag("data-member");
        h.bytes(&group.0);
        h.usize(index);
        refs.keep(g, Need::Data(members[m]), h.finish());
    }
    Ok(())
}

struct Hasher<'g> {
    g: &'g Ev<'g>,
    itself: Itself<'g>,
    refs: &'g Refs<'g>,
    mode: Mode<'g>,
    inner: blake3::Hasher,
    /// Whether a reference met a declaration that isn't final, hashed as
    /// zeros: the hash then doesn't say what that declaration is.
    unfinished: bool,
    /// The text literals to hash as others in the definition being hashed
    /// ([`Renaming::literal`]).
    literals: &'g [Literal],
}

impl<'g> Hasher<'g> {
    fn new(g: &'g Ev<'g>, itself: Itself<'g>, refs: &'g Refs<'g>) -> Self {
        Hasher {
            g,
            itself,
            refs,
            mode: refs.mode,
            inner: blake3::Hasher::new(),
            unfinished: false,
            literals: &[],
        }
    }

    /// Definition `id` (final, with a body) as a whole: its kind, type and
    /// body. Without proofs, one whose result is a proof is its type alone.
    fn declaration(&mut self, id: DefId) -> Result<()> {
        let def = self.g.def(id);
        self.literals = match self.mode {
            Mode::Renamed(r) => r.literals_of(&def.path),
            _ => &[],
        };
        if self.mode.proofless() && self.proof_result(id)? {
            self.tag("proof-def");
            self.bool(def.theorem);
            return self.term(&def.ty);
        }
        let body = def
            .body
            .as_ref()
            .expect("internal error: hashing a definition that isn't final");
        self.tag("def");
        self.bool(def.theorem);
        if def.instance {
            self.tag("instance");
        }
        self.opacity(id)?;
        self.term(&def.ty)?;
        self.term(body)
    }

    /// Whether definition `id`'s result is a proof; not, if it isn't final.
    /// Running out is passed on: a guess would be remembered in the hash.
    fn proof_result(&self, id: DefId) -> Result<bool> {
        Ok(crate::erase::try_proof_positions(self.g, id)?.is_some_and(|p| p.result))
    }

    /// Without proofs: whether `term` as a whole is a proof the hash leaves
    /// out (a call of a definition whose result is a proof, `Quot.ind`,
    /// `Quot.sound`).
    fn is_proof(&self, term: &Term) -> Result<bool> {
        if !self.mode.proofless() {
            return Ok(false);
        }
        Ok(match spine_head(term).0 {
            Term::Def(id) => self.proof_result(*id)?,
            Term::Quot(QuotForm::Ind | QuotForm::Sound, _, _, _) => true,
            _ => false,
        })
    }

    /// Without proofs: whether the argument of application `app` is at a
    /// proof position of the definition at the head of its spine.
    fn proof_argument(&self, app: &Term) -> Result<bool> {
        if !self.mode.proofless() {
            return Ok(false);
        }
        let (head, args) = spine_head(app);
        let Term::Def(id) = head else {
            return Ok(false);
        };
        Ok(crate::erase::try_proof_positions(self.g, *id)?
            .is_some_and(|p| args > 0 && p.params.get(args - 1).copied().unwrap_or(false)))
    }

    fn finish(&self) -> ContentHash {
        ContentHash(*self.inner.finalize().as_bytes())
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.inner.update(bytes);
    }

    fn nat(&mut self, n: &num_bigint::BigUint) {
        let bytes = n.to_bytes_le();
        self.usize(bytes.len());
        self.bytes(&bytes);
    }

    fn usize(&mut self, n: usize) {
        self.bytes(&(n as u64).to_le_bytes());
    }

    fn bool(&mut self, b: bool) {
        self.bytes(&[u8::from(b)]);
    }

    /// A length-prefixed string, so adjacent strings can't run together.
    fn str(&mut self, s: &str) {
        self.usize(s.len());
        self.bytes(s.as_bytes());
    }

    /// Whether a data type is a record, and its constructors: their names,
    /// and their fields' names and types. Field names are hashed because they
    /// change the JS (each field's default key) and, for records, which field
    /// `p.name` means (docs/proposals/records.md §12); the record flag
    /// because it changes the JS representation. The `js.*` attributes
    /// (the elaborator's `js` table) aren't hashed (D598, docs/proposals/attributes.md §6).
    fn ctors(&mut self, data: &Data) -> Result<()> {
        self.bool(data.record);
        self.usize(data.ctors.len());
        let renaming = match self.mode {
            Mode::Renamed(r) => Some(r),
            _ => None,
        };
        for ctor in &data.ctors {
            match renaming.and_then(|r| r.ctor_name(data, &ctor.name)) {
                Some(old) => self.str(&old),
                None => self.str(&ctor.name),
            }
            self.usize(ctor.fields.len());
            for (name, ty) in &ctor.fields {
                match renaming.and_then(|r| r.field_name(data, &ctor.name, name)) {
                    Some(old) => self.str(&old),
                    None => self.str(name),
                }
                self.term(ty)?;
            }
            // One per index, so none for a type without indices (whose hash
            // is unchanged).
            // Which fields are implicit, only when some are (a tag no term
            // starts with), so other constructors hash as before.
            if ctor.implicit.contains(&true) {
                self.tag("implicit");
                for i in &ctor.implicit {
                    self.bool(*i);
                }
            }
            // Declared with its fields in braces, only when so: such a
            // constructor reads braces after it differently.
            if ctor.braced {
                self.tag("braced");
            }
            for r in &ctor.result {
                self.term(r)?;
            }
        }
        Ok(())
    }

    /// Which of a data type's parameters are `auto`
    /// (docs/proposals/interfaces.md §7.5): nothing at all when none is, so
    /// other types hash as before.
    fn auto_params(&mut self, data: &Data) {
        if !data.auto_params.contains(&true) {
            return;
        }
        self.tag("auto");
        for a in &data.auto_params {
            self.bool(*a);
        }
    }

    /// Whether a data type is marked as having no eta (`check::mark_no_eta`):
    /// nothing at all when it isn't, so other types hash as before.
    fn no_eta(&mut self, data: &Data) {
        if data.no_eta {
            self.tag("no-eta");
        }
    }

    /// A data type's index telescope (docs/proposals/indexed-families.md
    /// §6.9): nothing at all for a type without indices, so its hash is
    /// what it was before indices existed.
    fn indices(&mut self, data: &Data) -> Result<()> {
        if data.indices.is_empty() {
            return Ok(());
        }
        self.tag("indices");
        self.usize(data.indices.len());
        for (_, ty) in &data.indices {
            self.term(ty)?;
        }
        Ok(())
    }

    /// Whether definition `id` is opaque, and if so what it may unfold
    /// (docs/proposals/opaque-definitions.md §6.6): the definitions of its
    /// transparency set that its type and body can reach
    /// ([`reachable_unfolding`]), each as its declaration's hash (a
    /// group-mate is never in it), in the order of those hashes, once each.
    /// Nothing for a transparent definition, which has no list, so the
    /// hashes of those don't change. Nothing either for a theorem that can
    /// reach nothing it may unfold, whose proof rule F seals (it isn't
    /// opaque), so the `theorem` tag already says it. A theorem that can is
    /// recorded as opaque with them.
    fn opacity(&mut self, id: DefId) -> Result<()> {
        let def = self.g.def(id);
        let reached = reachable_unfolding(self.g, id);
        if !def.opaque && reached.is_empty() {
            return Ok(());
        }
        self.tag("opaque");
        let mut unfolded = Vec::new();
        for id in reached {
            let hash = self.refs.read(self.g, Need::Def(id));
            unfolded.push(hash.map_or([0; 32], |h| h.0));
        }
        unfolded.sort_unstable();
        unfolded.dedup();
        self.usize(unfolded.len());
        for hash in &unfolded {
            self.bytes(hash);
        }
        Ok(())
    }

    fn tag(&mut self, tag: &str) {
        self.str(tag);
    }

    fn sort(&mut self, sort: Sort) {
        match sort {
            Sort::Prop => self.tag("prop"),
            Sort::Type(i) => {
                self.tag("type");
                self.usize(i as usize);
            }
        }
    }

    fn icit(&mut self, icit: Icit) {
        self.tag(match icit {
            Icit::Explicit => "explicit",
            Icit::Implicit => "implicit",
            Icit::Auto => "auto",
        });
    }

    fn def_ref(&mut self, id: DefId) -> Result<()> {
        match self.itself {
            Itself::Def(me) if me == id => self.tag("self"),
            Itself::Group { members, order } if members.contains(&id) => {
                self.tag("member");
                if let Some(order) = order {
                    let m = members.iter().position(|m| *m == id).expect("a member");
                    let index = order.iter().position(|o| *o == m).expect("ordered");
                    self.usize(index);
                }
            }
            _ => {
                let hash = (self.refs).read(self.g, referred(self.g, id, self.mode));
                self.unfinished |= hash.is_none();
                // A stand-in for a declaration with an error is identified
                // by its statement alone, so editing the broken body
                // wouldn't change a key built from it: not final, like the
                // declaration it stands for.
                self.unfinished |= self
                    .g
                    .def(id)
                    .assumption()
                    .is_some_and(Assumption::is_error);
                let hash = hash.map_or([0; 32], |h| h.0);
                self.tag("ref");
                self.bytes(&hash);
            }
        }
        Ok(())
    }

    fn data_ref(&mut self, id: DataId) -> Result<()> {
        match self.itself {
            Itself::Data(me) if me == id => self.tag("self"),
            Itself::DataGroup { members, order } if members.contains(&id) => {
                let m = members.iter().position(|m| *m == id).expect("a member");
                let index = order.iter().position(|o| *o == m).expect("ordered");
                self.tag("member");
                self.usize(index);
            }
            _ => {
                let hash = self.refs.read(self.g, Need::Data(id));
                self.unfinished |= hash.is_none();
                let hash = hash.map_or([0; 32], |h| h.0);
                self.tag("ref");
                self.bytes(&hash);
            }
        }
        Ok(())
    }

    /// Hashes `term` in the order a recursive walk would: each node, then its
    /// parts left to right. The work list holds the parts still to hash, and
    /// the counts and tags that go between them, last first.
    fn term(&mut self, term: &Term) -> Result<()> {
        enum Item<'t> {
            Term(&'t Term),
            Usize(usize),
            Nat(&'t num_bigint::BigUint),
            Tag(&'static str),
        }
        let mut pending = vec![Item::Term(term)];
        while let Some(item) = pending.pop() {
            let term = match item {
                Item::Term(term) => term,
                Item::Usize(n) => {
                    self.usize(n);
                    continue;
                }
                Item::Nat(n) => {
                    self.nat(n);
                    continue;
                }
                Item::Tag(tag) => {
                    self.tag(tag);
                    continue;
                }
            };
            if self.is_proof(term)? {
                self.tag("proof");
                continue;
            }
            // The parts of `term`, in order; reversed onto `pending` below.
            let first = pending.len();
            let proofless = self.mode.proofless();
            // A part at a proof position, without proofs, is the marker.
            let part = |t, proof: bool| {
                if proof {
                    Item::Tag("proof")
                } else {
                    Item::Term(t)
                }
            };
            match term {
                Term::Loc(_, t) => pending.push(Item::Term(t)),
                Term::Var(ix) => {
                    self.tag("var");
                    self.usize(*ix);
                }
                Term::Def(id) => self.def_ref(*id)?,
                Term::Data(d, args) => {
                    self.tag("data");
                    self.data_ref(*d)?;
                    pending.push(Item::Usize(args.len()));
                    pending.extend(args.iter().enumerate().map(|(k, t)| {
                        part(t, proofless && crate::value::proof_param(self.g, *d, k))
                    }));
                }
                Term::Ctor(d, c, args) => {
                    self.tag("ctor");
                    self.data_ref(*d)?;
                    self.usize(*c);
                    pending.push(Item::Usize(args.len()));
                    pending.extend(args.iter().enumerate().map(|(k, t)| {
                        part(t, proofless && crate::value::proof_field(self.g, *d, *c, k))
                    }));
                }
                // The value, and `Nat` itself, which the number stands for
                // (as `Chars` does for `List` and `Char`).
                Term::Nat(n) => {
                    let nat = self
                        .g
                        .env
                        .builtins()
                        .nat
                        .expect("internal error: a number without `Nat`");
                    self.tag("nat");
                    self.data_ref(nat)?;
                    self.nat(n);
                }
                // The logical contents (never the buffer or the offsets), and
                // `List` and `Char`, which the expansion refers to: through
                // `Char`'s fields, they cover `isScalar` too.
                Term::Chars(chars) => {
                    let text = self
                        .g
                        .env
                        .builtins()
                        .text
                        .as_ref()
                        .expect("internal error: a compact list without `List` and `Char`");
                    self.tag("chars");
                    self.data_ref(text.list)?;
                    self.data_ref(text.char)?;
                    let chars = (self.literals.iter())
                        .find(|(new, _)| new.as_slice() == chars.as_slice())
                        .map_or(chars.as_slice(), |(_, old)| old.as_slice());
                    self.usize(chars.len());
                    for c in chars {
                        self.bytes(&u32::from(*c).to_le_bytes());
                    }
                }
                Term::Sort(s) => self.sort(*s),
                Term::Pi(_, icit, a, b, _) => {
                    self.tag("pi");
                    self.icit(*icit);
                    pending.extend([Item::Term(a), Item::Term(b)]);
                }
                Term::Lam(_, icit, b, _) => {
                    self.tag("lam");
                    self.icit(*icit);
                    pending.push(Item::Term(b));
                }
                Term::App(f, a, icit) => {
                    self.tag("app");
                    self.icit(*icit);
                    pending.extend([Item::Term(f), part(a, self.proof_argument(term)?)]);
                }
                Term::Ann(e, t) => {
                    self.tag("ann");
                    pending.extend([Item::Term(e), Item::Term(t)]);
                }
                // The name isn't hashed, as for other binders.
                Term::Let(_, a, v, b, _, _) => {
                    self.tag("let");
                    pending.extend([Item::Term(a), Item::Term(v), Item::Term(b)]);
                }
                Term::Case(ix, d, branches) => {
                    self.tag("case");
                    self.usize(*ix);
                    self.data_ref(*d)?;
                    self.usize(branches.len());
                    // An impossible branch has no body, and is a tag no term
                    // starts with.
                    for b in branches.iter() {
                        pending.push(Item::Usize(b.names.len()));
                        pending.push(match &b.body {
                            Some(body) => Item::Term(body),
                            None => Item::Tag("impossible"),
                        });
                    }
                }
                // Every number, every arm and the default, and `Nat` itself
                // (as a `case` hashes its data type).
                Term::NumCase(ix, arms, default) => {
                    self.tag("numcase");
                    self.usize(*ix);
                    let nat = self
                        .g
                        .env
                        .builtins()
                        .nat
                        .expect("internal error: a number case without `Nat`");
                    self.data_ref(nat)?;
                    self.usize(arms.len());
                    for a in arms.iter() {
                        pending.extend([Item::Nat(&a.value), Item::Term(&a.body)]);
                    }
                    pending.push(Item::Term(default));
                }
                Term::Eq(ty, a, b) => {
                    self.tag("eq");
                    pending.push(match ty {
                        Some(t) => Item::Term(t),
                        None => Item::Tag("none"),
                    });
                    pending.extend([Item::Term(a), Item::Term(b)]);
                }
                Term::Refl => self.tag("refl"),
                // Without proofs, a cast into data keeps its ends, the
                // equation annotating its proof: rule K computes by them, so
                // two casts that differ there can differ to the checker
                // (SW-4786). Only the proof under the annotation is the
                // marker. The guard is rule K's own (`value::eval`).
                Term::J(m, b, p, mark) => {
                    self.tag("j");
                    pending.extend([Item::Term(m), Item::Term(b)]);
                    match (proofless, mark, Term::j_ends(p), p.strip_loc()) {
                        (
                            true,
                            ProofMark::NotProof | ProofMark::Unknown,
                            Some(_),
                            Term::Ann(_, eq),
                        ) => {
                            pending.extend([Item::Tag("ann"), Item::Tag("proof"), Item::Term(eq)]);
                        }
                        _ => pending.push(part(p, proofless)),
                    }
                }
                Term::Proj(d, i, t) => {
                    self.tag("proj");
                    self.data_ref(*d)?;
                    self.usize(*i);
                    pending.push(Item::Term(t));
                }
                // Each form its own tag (so `Quot.ind` and `Quot.sound` with
                // the same arguments differ), then every argument, implicit
                // ones included. The erasure flag is determined by the rest
                // (the kernel recomputes it), so it isn't hashed, as for
                // `let`.
                // Without proofs, `Quot.lift`'s fifth argument (its proof
                // that the function respects the relation) is the marker.
                Term::Quot(form, args, _, _) => {
                    self.tag(quot_tag(*form));
                    pending.push(Item::Usize(args.len()));
                    pending.extend(
                        args.iter()
                            .enumerate()
                            .map(|(k, t)| part(t, proofless && *form == QuotForm::Lift && k == 4)),
                    );
                }
                Term::Meta(_) => panic!("internal error: hashing an unsolved metavariable"),
            }
            pending[first..].reverse();
        }
        Ok(())
    }
}

/// The head of `term`'s spine of applications, and how many arguments it's
/// applied to.
fn spine_head(term: &Term) -> (&Term, usize) {
    let mut term = term.strip_loc();
    let mut args = 0;
    while let Term::App(f, _, _) = term {
        args += 1;
        term = f.strip_loc();
    }
    (term, args)
}

/// The tag a quotient form is hashed with.
fn quot_tag(form: QuotForm) -> &'static str {
    match form {
        QuotForm::Type => "quot",
        QuotForm::Mk => "quot-mk",
        QuotForm::Lift => "quot-lift",
        QuotForm::Ind => "quot-ind",
        QuotForm::Sound => "quot-sound",
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::term::ProofMark;

    /// The hash of a closed term on its own.
    fn hash_term(term: &Term) -> ContentHash {
        let g = crate::globals::Kernel::default();
        let ev = g.ev();
        let refs = Refs::new(Mode::Content);
        let mut h = Hasher::new(&ev, Itself::Def(DefId(usize::MAX)), &refs);
        h.term(term).unwrap();
        h.finish()
    }

    fn args(n: usize) -> Vec<Rc<Term>> {
        (0..n)
            .map(|i| Rc::new(Term::Sort(Sort::Type(i as u32))))
            .collect()
    }

    /// A4: each form has its own tag, so two forms with the same arguments
    /// never hash alike (`Quot.ind` and `Quot.sound` take as many).
    #[test]
    fn quotient_forms_with_the_same_arguments_hash_differently() {
        let ind = hash_term(&Term::Quot(
            QuotForm::Ind,
            args(5),
            false,
            ProofMark::Unknown,
        ));
        let sound = hash_term(&Term::Quot(
            QuotForm::Sound,
            args(5),
            false,
            ProofMark::Unknown,
        ));
        assert_ne!(ind, sound);
        let hashes: Vec<ContentHash> = QuotForm::ALL
            .into_iter()
            .map(|f| hash_term(&Term::Quot(f, args(3), false, ProofMark::Unknown)))
            .collect();
        for (i, a) in hashes.iter().enumerate() {
            for b in &hashes[i + 1..] {
                assert_ne!(a, b);
            }
        }
        // Every argument counts.
        let mut other = args(5);
        other[4] = Rc::new(Term::Sort(Sort::Prop));
        assert_ne!(
            ind,
            hash_term(&Term::Quot(QuotForm::Ind, other, false, ProofMark::Unknown))
        );
    }

    /// A4: D921's erasure flag isn't hashed.
    #[test]
    fn the_erasure_flag_isnt_hashed() {
        for form in [QuotForm::Mk, QuotForm::Lift] {
            let n = form.arity();
            assert_eq!(
                hash_term(&Term::Quot(form, args(n), false, ProofMark::Unknown)),
                hash_term(&Term::Quot(form, args(n), true, ProofMark::Unknown))
            );
        }
    }
}
