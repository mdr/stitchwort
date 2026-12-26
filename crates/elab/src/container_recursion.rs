//! The note on a refused recursion through a list in the value's own field:
//! `node.content.map (.plain)`, for `type Node = { …, content: List Node }`.
//! The structural check sees nothing of what a function given to `map` is
//! called on, so the call has no smaller argument however it is written; the
//! type's size, with each element's proof that it is in the list, does it
//! (docs/guide/07-recursion.md, "Recursion through a container").

use stitchwort_core::pretty;
use stitchwort_core::{DataId, DefId, Icit, Term};
use stitchwort_syntax::{Diagnostic, Kind};

use crate::Elaborator;

impl Elaborator {
    /// `d`, the kernel's refusal of the recursion of `bodies`, with how to
    /// write it when it goes through a list inside the value: only for a type
    /// whose list has the lemma that `auto` proves such a `decreasing` with.
    pub(crate) fn explain_container_recursion(
        &self,
        mut d: Diagnostic,
        bodies: &[(DefId, Term)],
    ) -> Diagnostic {
        if !matches!(d.kind, Kind::PartialRecursion | Kind::NoDescent) {
            return d;
        }
        let through_a_function =
            |id: DefId| (bodies.iter()).any(|(_, body)| passed_in_a_function(body, id));
        let Some(note) = (bodies.iter())
            .filter(|(id, _)| through_a_function(*id))
            .find_map(|(id, _)| self.container_recursion(*id))
        else {
            return d;
        };
        // Writing the call out in full, the note on a call without all its
        // arguments, would only lead to the refusal of the full one.
        if d.kind == Kind::PartialRecursion {
            d.notes.clear();
        }
        d.notes.insert(0, note);
        d
    }

    /// How to write a recursion of `id` on the elements of a list in its
    /// first parameter whose type has one.
    fn container_recursion(&self, id: DefId) -> Option<String> {
        let def = self.kernel.def(id);
        let g = &self.kernel.ev();
        let mut params: Vec<&str> = Vec::new();
        let mut found: Option<(usize, DataId, usize, usize)> = None;
        let mut ty = def.ty();
        while let Term::Pi(name, icit, dom, cod, _) = ty.strip_loc() {
            if *icit == Icit::Explicit {
                if found.is_none()
                    && let Term::Data(t, _) = dom.strip_loc()
                    && let Some((ctor, field, _)) = crate::auto::size_lemmas(self, *t).first()
                {
                    found = Some((params.len(), *t, *ctor, *field));
                }
                params.push(name);
            }
            ty = cod;
        }
        let (at, t, ctor, field) = found?;
        let data = g.data(t);
        let (pattern, list) = pattern(data, ctor, field, self.tables.records.contains_key(&t))?;
        let call: Vec<&str> = (0..params.len())
            .map(|i| if i == at { "part.value" } else { "…" })
            .collect();
        let shown = pretty::term(g, &[], &Term::Data(t, Vec::new()));
        let name = def.name();
        // `def total: Tree → Nat` names no parameter.
        let (value, naming) = if is_plain(params[at]) {
            (params[at].to_string(), String::new())
        } else {
            let own = shown.rsplit('.').next().unwrap_or(&shown).to_lowercase();
            if !is_plain(&own) {
                return None;
            }
            let of = if data.params().is_empty() { "" } else { " …" };
            let naming = format!("name the parameter, `({own}: {shown}{of})`, and ");
            (own, naming)
        };
        Some(format!(
            "`{name}` calls itself on the elements of a list inside a `{shown}`, and nothing \
             there says that they are smaller. To write it, {naming}give the size as the measure, `decreasing \
             {shown}.size {value}` after the result type; then name the list in a pattern and \
             take its elements with `attach`, which gives each with the proof that it is in the \
             list: `match {value} with | {pattern} => … {list}.attach.map (part => {name} \
             {call})`",
            call = call.join(" "),
        ))
    }
}

/// The pattern of constructor `ctor` that names field `field`, and that name.
fn pattern(
    data: &stitchwort_core::globals::Data,
    ctor: usize,
    field: usize,
    record: bool,
) -> Option<(String, String)> {
    let ctor = &data.ctors()[ctor];
    let explicit = |i: usize| !ctor.implicit.get(i).copied().unwrap_or(false);
    let count = (0..ctor.fields.len()).filter(|i| explicit(*i)).count();
    let own = &*ctor.fields[field].0;
    if record {
        let rest = if count > 1 { ", .." } else { "" };
        return Some((format!("{{ {own}{rest} }}"), own.to_string()));
    }
    if ctor.braced {
        return None;
    }
    let list = if is_plain(own) { own } else { "items" };
    let fields: Vec<&str> = (0..ctor.fields.len())
        .filter(|i| explicit(*i))
        .map(|i| if i == field { list } else { "_" })
        .collect();
    Some((
        format!("{} {}", ctor.name, fields.join(" ")),
        list.to_string(),
    ))
}

/// Whether `name` is one a program can write: not `_`, nor one made up.
fn is_plain(name: &str) -> bool {
    name.starts_with(char::is_alphabetic) && name.chars().all(|c| c.is_alphanumeric())
}

/// Whether `body` passes `id` to a function, as it is or called inside a
/// lambda: `map (.plain)`, `map (part => plain part)`.
fn passed_in_a_function(body: &Term, id: DefId) -> bool {
    body.subterms().any(|(t, _)| {
        let Term::App(_, arg, _) = t else {
            return false;
        };
        let arg = arg.strip_loc();
        match arg {
            Term::Lam(..) => (arg.subterms()).any(|(t, _)| matches!(t, Term::Def(d) if *d == id)),
            _ => matches!(arg.spine(), (Term::Def(d), args) if *d == id && args.is_empty()),
        }
    })
}
