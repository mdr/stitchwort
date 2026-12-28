//! Meanings given to SQL text (SW-8064, SW-8382): what `stitchwort audit`
//! lists as trusted beside axioms and natives.
//!
//! A statement written as SQL text has no meaning on the model unless its
//! author gives one, a plain function beside the text
//! (`Sql.Checked.meaning`, making a `Sql.Meant`). Nothing checks that
//! function against the text, so a theorem about a program that fetches the
//! statement holds on a database only as far as the two agree. The
//! library's other records that hold SQL text and a function (`Sql.Order`,
//! `Sql.Reading`) are the same when a program builds one itself.
//!
//! Two more things are the author's word (SW-8411, SW-8412). An instance
//! that a program writes of an interface such as `Sql.Ranked` says how the
//! database orders or adds up a type. And a program that performs `Sql.ask`
//! itself can tell the model from a database, and so do on one what no
//! theorem about the other has looked at.
//!
//! The library says which types, interfaces and functions these are, with
//! `@[audit.byWord]` on their declarations, and an operation is one when it
//! answers with a value of such a type. A definition "gives a meaning"
//! when it calls such a function or builds a value of such a type, by the
//! constructor or by an update of another value. A function of the library
//! that answers with an instance is marked when the instance is right only
//! for some columns (`Sql.Worded.ranked`). It is the checked terms
//! that are read, so it makes no difference where in the definition that
//! is, or how it was written.
//!
//! An interface marked `@[audit.given]` (`Sql.Stored`) is trusted for the
//! instance that the compiler finds, by which a table's column is written
//! and read. A definition that passes a call another one by name says that
//! the column holds what that one writes, and is listed too (SW-8847). So is
//! one that passes a function marked so another `Ord` than is found
//! (`Sql.Expr.least`, SW-8862).
//!
//! A theorem's proof is not looked at, only what it states. The kernel has
//! checked the statement however it was proved, so a record that stands
//! only in the proof is nothing the reader of the theorem relies on; and
//! tactics write out records there that the library's functions made.
//!
//! The library's own definitions never give one: what its functions make
//! (`.ordered`, `.passes`) is the library's word, not the program's.
//! Everything else is the program's, a package that wraps these included.

use std::rc::Rc;

use serde::Serialize;
use stitchwort_core::collections::HashMap;
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, Ev, Term};
use stitchwort_elab::ByWord;

use crate::driver::Session;

/// In what way a definition gives a meaning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Kind {
    /// It pairs SQL text with a function.
    Text,
    /// It makes an instance that says how the database treats a type.
    Instance,
    /// It asks the database itself.
    Operation,
}

/// A definition that gives a meaning to a SQL text, or says something else
/// of the database.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Meaning {
    pub kind: Kind,
    /// The definition that gives the meaning.
    pub name: String,
    /// Where it is, as `file:line`.
    pub at: String,
    /// The definition that holds the text (the `Sql.Checked`), or the
    /// giver's own name when the text is written inside it. Only of
    /// [`Kind::Text`].
    #[serde(skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
    /// The library's types and interfaces it builds, functions it calls and
    /// operations it performs to give it, by name: `Sql.Order`,
    /// `Sql.Ranked`, `Sql.Checked.meaning`, `Sql.ask`.
    pub by: Vec<String>,
}

impl Meaning {
    /// The line under a theorem that rests on it.
    pub fn line(&self) -> String {
        let (name, at, by) = (&self.name, &self.at, self.by.join("` and `"));
        match self.kind {
            Kind::Text => {
                let text = match &self.text {
                    Some(text) if text != name => format!("the text `{text}`"),
                    _ => "its SQL text".to_string(),
                };
                format!(
                    "rests on the meaning `{name}` ({at}) gives to {text}, which nothing checks against the text"
                )
            }
            Kind::Instance => format!(
                "rests on what `{name}` ({at}) says of the database as the program's own `{by}`, which nothing checks"
            ),
            Kind::Operation => format!(
                "rests on `{name}` ({at}), which performs `{by}` itself: what it does with a real database's answer, nothing checks"
            ),
        }
    }
}

/// The library's declarations that mark a meaning. Empty before the SQL
/// library is loaded.
#[derive(Clone, Default)]
pub struct Marks {
    /// What is marked `@[audit.byWord]`.
    marked: Rc<ByWord>,
    /// `Sql.Checked`, whose values hold a text.
    checked: Option<DataId>,
    /// How many of the session's first files are the library's.
    library_files: usize,
    /// The definitions of the program that the elaborator made out of parts
    /// of others: a `match`, a local definition.
    helpers: Rc<HashMap<DefId, Helper>>,
    /// What the compiler made for a definition of the program (`f.%body`,
    /// `f.unfold`), with that definition.
    made_for: Rc<HashMap<DefId, DefId>>,
    /// The interfaces that each definition of the program passes an instance
    /// of by hand, other than the one found: those marked `@[audit.given]`, and
    /// what a call of a definition marked so takes.
    given: Rc<HashMap<DefId, Vec<DataId>>>,
}

/// Where a helper's code is written.
#[derive(Clone, Copy)]
struct Helper {
    /// The nearest definition around it that has a name of its own: the
    /// helper itself, for a local definition.
    named: DefId,
    /// The theorem it is part of, in its statement or its proof.
    theorem: Option<DefId>,
}

impl Marks {
    pub fn of(session: &Session) -> Self {
        let g = &session.elab.ev();
        let mut marks = Marks {
            marked: Rc::new(session.elab.by_word()),
            checked: g.env.registry().loaded_data(Builtin::SqlChecked),
            library_files: session.elab.std_file_count(),
            helpers: Rc::default(),
            made_for: Rc::default(),
            given: Rc::default(),
        };
        if !marks.none() {
            marks.helpers = Rc::new(helpers(session, g, marks.library_files));
            marks.made_for = Rc::new(made_for(g, marks.library_files));
            let program = programs(g, marks.library_files);
            marks.given = Rc::new(session.elab.given_instances(
                program,
                &marks.marked.given,
                &marks.marked.given_to,
            ));
        }
        marks
    }

    /// Whether nothing that marks a meaning is loaded.
    fn none(&self) -> bool {
        self.marked.types.is_empty() && self.marked.functions.is_empty()
    }

    /// Whether the definition `id` gives a meaning.
    pub fn gives(&self, g: &Ev, id: DefId) -> bool {
        !self.none() && !self.given_by(g, id).is_empty() && !self.only_proves(g, id)
    }

    /// Whether `id` is a helper that only a proof uses. One that a theorem's
    /// statement uses is part of what the theorem says.
    fn only_proves(&self, g: &Ev, id: DefId) -> bool {
        let Some(helper) = self.helpers.get(&id) else {
            return false;
        };
        let Some(theorem) = helper.theorem else {
            return g.def(id).proof();
        };
        let mut pending = vec![g.def(theorem).ty()];
        let mut seen = vec![theorem];
        while let Some(term) = pending.pop() {
            for (sub, _) in term.subterms() {
                if let Term::Def(used) = sub
                    && !seen.contains(used)
                    && (self.helpers.get(used)).is_some_and(|h| h.theorem == Some(theorem))
                {
                    if *used == id {
                        return false;
                    }
                    seen.push(*used);
                    pending.extend(g.def(*used).body().map(|body| &**body));
                }
            }
        }
        true
    }

    /// The marked types that `id` builds, the interfaces it makes an instance
    /// of, the marked functions it calls and operations it performs, by
    /// name. A proof is read by its statement alone: the kernel checks what
    /// is stated however it is proved, and tactics write out records that
    /// the library's functions made.
    fn given_by(&self, g: &Ev, id: DefId) -> Vec<(Kind, String)> {
        let def = g.def(id);
        if def.span().file.index() < self.library_files {
            return Vec::new();
        }
        let body = def.body().filter(|_| !def.proof());
        let marked = &self.marked;
        let mut by: Vec<(Kind, String)> = std::iter::once(def.ty())
            .chain(body.map(|b| &**b))
            .flat_map(|term| term.subterms())
            .filter_map(|(sub, _)| match sub {
                Term::Ctor(data, ctor, _) if marked.operations.contains(&(*data, *ctor)) => {
                    let op = &g.data(*data).ctors()[*ctor].name;
                    let name = format!("{}.{}", g.data(*data).name(), op.trim_start_matches('%'));
                    Some((Kind::Operation, name))
                }
                Term::Ctor(data, _, fields) if !copies(*data, fields) => {
                    let kind = if marked.types.contains(data) {
                        Kind::Text
                    } else if marked.interfaces.contains(data) {
                        Kind::Instance
                    } else {
                        return None;
                    };
                    Some((kind, g.data(*data).name().to_string()))
                }
                Term::Def(called) if marked.functions.contains(called) => {
                    Some(match self.instance_of(g, *called) {
                        Some(interface) => (Kind::Instance, g.data(interface).name().to_string()),
                        None => (Kind::Text, g.def(*called).name().to_string()),
                    })
                }
                _ => None,
            })
            .collect();
        let given = self.given.get(&id).into_iter().flatten();
        by.extend(given.map(|i| (Kind::Instance, g.data(*i).name().to_string())));
        by.sort();
        by.dedup();
        by
    }

    /// The marked interface that `function` answers an instance of:
    /// `Sql.Ranked` for `Sql.Worded.ranked`. Its caller says of the database
    /// what an instance of its own would.
    fn instance_of(&self, g: &Ev, function: DefId) -> Option<DataId> {
        let mut answer = g.def(function).ty().strip_loc();
        while let Term::Pi(_, _, _, rest, _) = answer {
            answer = rest.strip_loc();
        }
        match answer {
            Term::Data(data, _) if self.marked.interfaces.contains(data) => Some(*data),
            _ => None,
        }
    }

    /// The givers as the report shows them, those of a kind together: one
    /// that is a `match` lifted out of a definition is shown as the
    /// definition its code was written in, and one that gives meanings of
    /// two kinds is shown under each.
    pub fn describe(&self, session: &Session, g: &Ev, givers: Vec<DefId>) -> Vec<Meaning> {
        let mut shown: Vec<Meaning> = Vec::new();
        for meaning in (givers.into_iter()).flat_map(|id| self.describe_one(session, g, id)) {
            let same = |m: &Meaning| {
                (m.kind, &m.name, &m.at) == (meaning.kind, &meaning.name, &meaning.at)
            };
            match shown.iter_mut().find(|m| same(m)) {
                Some(before) => {
                    if before.text.as_ref() == Some(&before.name) {
                        before.text = meaning.text;
                    }
                    before.by.extend(meaning.by);
                    before.by.sort();
                    before.by.dedup();
                }
                None => shown.push(meaning),
            }
        }
        shown.sort_by_key(|m| m.kind);
        shown
    }

    fn describe_one(&self, session: &Session, g: &Ev, id: DefId) -> Vec<Meaning> {
        let named = self.helpers.get(&id).map_or(id, |h| h.named);
        let named = self.made_for.get(&named).copied().unwrap_or(named);
        let def = g.def(named);
        let name = as_written(def.name()).to_string();
        let (file, line) = crate::render::location(&session.sources, def.span());
        let holds_text = |other: &DefId| matches!(g.def(*other).ty().strip_loc(), Term::Data(data, _) if Some(*data) == self.checked);
        let text = (g.def(id).body().into_iter())
            .flat_map(|body| body.subterms())
            .find_map(|(sub, _)| match sub {
                Term::Def(other) if holds_text(other) => {
                    let other = self.made_for.get(other).unwrap_or(other);
                    Some(as_written(g.def(*other).name()).to_string())
                }
                _ => None,
            })
            .unwrap_or_else(|| name.clone());
        let given = self.given_by(g, id);
        ([Kind::Text, Kind::Instance, Kind::Operation].into_iter())
            .map(|kind| Meaning {
                kind,
                name: name.clone(),
                at: format!("{file}:{line}"),
                text: (kind == Kind::Text).then(|| text.clone()),
                by: (given.iter())
                    .filter(|(k, _)| *k == kind)
                    .map(|(_, by)| by.clone())
                    .collect(),
            })
            .filter(|meaning| !meaning.by.is_empty())
            .collect()
    }

    /// The givers a program reaches from `entry`, following the bodies it
    /// runs. It errs on the side of listing: a giver in a branch never
    /// taken is listed.
    pub fn reached(&self, g: &Ev, entry: &Term) -> Vec<DefId> {
        if self.none() {
            return Vec::new();
        }
        let mut seen = vec![false; g.env.def_count()];
        let mut found = Vec::new();
        let mut pending: Vec<DefId> = Vec::new();
        let mut push = |term: &Term, pending: &mut Vec<DefId>| {
            for (sub, _) in term.subterms() {
                if let Term::Def(id) = sub
                    && !std::mem::replace(&mut seen[id.0], true)
                {
                    pending.push(*id);
                }
            }
        };
        push(entry, &mut pending);
        while let Some(id) = pending.pop() {
            let Some(body) = g.def(id).run_body() else {
                continue;
            };
            if self.gives(g, id) {
                found.push(id);
            }
            push(body, &mut pending);
        }
        found.sort();
        found
    }
}

/// The program's own definitions.
fn programs(g: &Ev, library_files: usize) -> impl Iterator<Item = DefId> {
    (0..g.env.def_count())
        .map(DefId)
        .filter(move |id| g.def(*id).span().file.index() >= library_files)
}

/// Those of the program's definitions that the compiler made for another one,
/// each with that one. Such a definition's name extends the other's, and it has
/// the other's own span ([`crate::audit::Generated`]).
fn made_for(g: &Ev, library_files: usize) -> HashMap<DefId, DefId> {
    let program = || programs(g, library_files);
    let at: HashMap<&str, DefId> = program().map(|id| (&**g.def(id).path(), id)).collect();
    program()
        .filter_map(|id| {
            let def = g.def(id);
            let owner = std::iter::successors(outer(def.path()), |p| outer(p))
                .filter_map(|p| at.get(p).copied())
                .filter(|owner| g.def(*owner).span() == def.span())
                .last()?;
            Some((id, owner))
        })
        .collect()
}

/// The name that `path` extends by one part.
fn outer(path: &str) -> Option<&str> {
    path.rsplit_once('.').map(|(outer, _)| outer)
}

/// The part of a definition's name that a person wrote: `inDefault.order` for
/// `inDefault.order%default`, the default of `inDefault`'s parameter `order`.
/// `%` can't be written in a name.
fn as_written(name: &str) -> &str {
    match name.split_once('%') {
        Some((written, _)) if !written.is_empty() => written.trim_end_matches('.'),
        _ => name,
    }
}

/// The program's helpers. One is named under what it was made out of
/// (`T.%match1`), so it belongs to the nearest definition around it that
/// isn't a helper itself. Where that is not to be found the helper is taken
/// for a definition of its own, which is listed rather than left out.
fn helpers(session: &Session, g: &Ev, library_files: usize) -> HashMap<DefId, Helper> {
    let program = || programs(g, library_files);
    let at: HashMap<&str, DefId> = program().map(|id| (&**g.def(id).path(), id)).collect();
    let lifted = session.elab.lifted_helpers();
    let is_helper = |id: DefId| lifted.contains(&id.0) || session.elab.is_local_helper(id);
    program()
        .filter(|id| is_helper(*id))
        .map(|id| {
            let path = &**g.def(id).path();
            let around = || {
                std::iter::successors(Some(path), |p| p.rsplit_once('.').map(|(outer, _)| outer))
                    .filter_map(|p| at.get(p).copied())
            };
            let named = around().find(|d| !g.def(*d).path().contains(".%"));
            let theorem = (around().find(|d| !is_helper(*d))).filter(|d| g.def(*d).theorem());
            let named = named.unwrap_or(id);
            (id, Helper { named, theorem })
        })
        .collect()
}

/// Whether a record's fields are all those of one other record of its type,
/// so that building it changed nothing. An update that changes any field,
/// even one that is only a name, isn't this.
fn copies(data: DataId, fields: &[Rc<Term>]) -> bool {
    let copied_from = |i: usize| match fields[i].strip_loc() {
        Term::Proj(of, at, record) if *of == data && *at == i => match record.strip_loc() {
            Term::Var(x) => Some(*x),
            _ => None,
        },
        _ => None,
    };
    !fields.is_empty()
        && copied_from(0).is_some()
        && (1..fields.len()).all(|i| copied_from(i) == copied_from(0))
}
