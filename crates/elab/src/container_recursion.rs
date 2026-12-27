//! The note on a refused recursion through a list or an option in the
//! value's own field: `node.content.map (.plain)`, for `type Node = { …,
//! content: List Node }`. The structural check sees nothing of what a
//! function given to `map` is called on, so the call has no smaller argument
//! however it is written. For a list, the type's size does it, with each
//! element's proof that it is in the list; what an option holds is a part of
//! the value that a pattern names, so a `match` in place of the `map` does
//! (docs/guide/07-recursion.md, "Recursion through a container").

use stitchwort_core::pretty;
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, Icit, Term};
use stitchwort_syntax::{Diagnostic, Kind};

use crate::Elaborator;

/// What holds the values that a recursion is on.
#[derive(Clone, Copy, PartialEq)]
enum Container {
    List,
    Option,
}

/// A field that is a container of its own type.
struct Field {
    container: Container,
    ctor: usize,
    field: usize,
}

impl Elaborator {
    /// `d`, the kernel's refusal of the recursion of `bodies`, with how to
    /// write it when it goes through a list or an option inside the value: a
    /// list only if its type has the lemma that `auto` proves such a
    /// `decreasing` with.
    pub(crate) fn explain_container_recursion(
        &self,
        mut d: Diagnostic,
        bodies: &[(DefId, Term)],
    ) -> Diagnostic {
        if !matches!(d.kind, Kind::PartialRecursion | Kind::NoDescent) {
            return d;
        }
        let Some(note) = (bodies.iter()).find_map(|(id, _)| {
            let to = (bodies.iter()).find_map(|(_, body)| passed_in_a_function(body, *id))?;
            self.container_recursion(*id, self.takes_an_option(to))
        }) else {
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

    /// Whether `function` is a definition with a parameter that is an option,
    /// as `Option.map` is.
    fn takes_an_option(&self, function: &Term) -> bool {
        let Term::Def(id) = function else {
            return false;
        };
        let mut ty = self.kernel.def(*id).ty();
        while let Term::Pi(_, _, dom, cod, _) = ty.strip_loc() {
            if self.is_option(dom).is_some() {
                return true;
            }
            ty = cod;
        }
        false
    }

    /// What `ty` is an option of, if it is one.
    fn is_option<'t>(&self, ty: &'t Term) -> Option<&'t Term> {
        match ty.strip_loc() {
            Term::Data(d, args) if Some(*d) == self.kernel.env.registry().data(Builtin::Option) => {
                args.first().map(|held| held.strip_loc())
            }
            _ => None,
        }
    }

    /// The field of `t` that holds more of `t` in a container, if one does:
    /// an option before a list if `option`, else a list first.
    fn container_field(&self, t: DataId, option: bool) -> Option<Field> {
        let list = (crate::auto::size_lemmas(self, t).first()).map(|(ctor, field, _)| Field {
            container: Container::List,
            ctor: *ctor,
            field: *field,
        });
        let own = |ty: &Term| {
            (self.is_option(ty)).is_some_and(|held| matches!(held, Term::Data(d, _) if *d == t))
        };
        let ctors = self.kernel.data(t).ctors();
        let optional = (ctors.iter().enumerate()).find_map(|(ctor, c)| {
            let field = c.fields.iter().position(|field| own(&field.1))?;
            Some(Field {
                container: Container::Option,
                ctor,
                field,
            })
        });
        match option {
            true => optional.or(list),
            false => list.or(optional),
        }
    }

    /// How to write a recursion of `id` on what a list or an option (looked
    /// for first if `option`) holds, in its first parameter whose type has
    /// one.
    fn container_recursion(&self, id: DefId, option: bool) -> Option<String> {
        let def = self.kernel.def(id);
        let g = &self.kernel.ev();
        let mut params: Vec<&str> = Vec::new();
        let mut found: Option<(usize, DataId, Field)> = None;
        let mut ty = def.ty();
        while let Term::Pi(name, icit, dom, cod, _) = ty.strip_loc() {
            if *icit == Icit::Explicit {
                if found.is_none()
                    && let Term::Data(t, _) = dom.strip_loc()
                    && let Some(field) = self.container_field(*t, option)
                {
                    found = Some((params.len(), *t, field));
                }
                params.push(name);
            }
            ty = cod;
        }
        let (at, t, found) = found?;
        let data = g.data(t);
        let (pattern, held) = pattern(data, &found, self.tables.records.contains_key(&t))?;
        let part = match found.container {
            Container::List => "part.value",
            Container::Option => "rest",
        };
        let call: Vec<&str> = (0..params.len())
            .map(|i| if i == at { part } else { "…" })
            .collect();
        let call = call.join(" ");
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
        Some(match found.container {
            Container::List => format!(
                "`{name}` calls itself on the elements of a list inside a `{shown}`, and nothing \
                 there says that they are smaller. To write it, {naming}give the size as the \
                 measure, `decreasing {shown}.size {value}` after the result type; then name the \
                 list in a pattern and take its elements with `attach`, which gives each with the \
                 proof that it is in the list: `match {value} with | {pattern} => … \
                 {held}.attach.map (part => {name} {call})`",
            ),
            Container::Option => format!(
                "`{name}` calls itself on what an `Option` inside a `{shown}` holds, and nothing \
                 there says that it is smaller. What a pattern names is seen to be: {naming}name \
                 the option in a pattern and `match` on it, `match {value} with | {pattern} => … (match {held} with | Some \
                 rest => {name} {call} | None => …)`",
            ),
        })
    }
}

/// The pattern of the constructor with field `at` that names it, and that
/// name.
fn pattern(
    data: &stitchwort_core::globals::Data,
    at: &Field,
    record: bool,
) -> Option<(String, String)> {
    let (ctor, field) = (&data.ctors()[at.ctor], at.field);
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
    let made_up = match at.container {
        Container::List => "items",
        Container::Option => "next",
    };
    let named = if is_plain(own) { own } else { made_up };
    let fields: Vec<&str> = (0..ctor.fields.len())
        .filter(|i| explicit(*i))
        .map(|i| if i == field { named } else { "_" })
        .collect();
    Some((
        format!("{} {}", ctor.name, fields.join(" ")),
        named.to_string(),
    ))
}

/// Whether `name` is one a program can write: not `_`, nor one made up.
fn is_plain(name: &str) -> bool {
    name.starts_with(char::is_alphabetic) && name.chars().all(|c| c.is_alphanumeric())
}

/// The function that `body` passes `id` to first, as it is or called inside
/// a lambda: `map (.plain)`, `map (part => plain part)`.
fn passed_in_a_function(body: &Term, id: DefId) -> Option<&Term> {
    body.subterms().find_map(|(t, _)| {
        let Term::App(function, arg, _) = t else {
            return None;
        };
        let arg = arg.strip_loc();
        let passed = match arg {
            Term::Lam(..) => (arg.subterms()).any(|(t, _)| matches!(t, Term::Def(d) if *d == id)),
            _ => matches!(arg.spine(), (Term::Def(d), args) if *d == id && args.is_empty()),
        };
        passed.then(|| function.spine().0.strip_loc())
    })
}
