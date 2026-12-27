//! The note on a refused recursion through a container in the value's own
//! field: `node.content.map (.plain)`, for `type Node = { …, content: List
//! Node }`. The structural check sees nothing of what a function given to
//! `map` is called on, so the call has no smaller argument however it is
//! written. What does check depends on the container
//! (docs/guide/07-recursion.md, "Recursion through a container"):
//!
//! - What an option holds is a part of the value that a pattern names, so a
//!   `match` in place of the `map` does.
//! - For a list, one in an option, or an array, the type's size is the
//!   measure, with each element's proof that it is in the list.
//! - For a list of pairs there is no such proof made, and a type with a member
//!   `size` of its own has no such measure: a function for the list beside the
//!   one for the value takes the list apart by patterns.

use stitchwort_core::pretty;
use stitchwort_core::registry::Builtin;
use stitchwort_core::{DataId, DefId, Icit, Name, Term};
use stitchwort_syntax::{Diagnostic, Kind};

use crate::{Elaborator, Global};

/// What holds the values that a recursion is on.
#[derive(Clone, PartialEq)]
enum Container {
    List,
    Array,
    /// An option of a list.
    OptionalList,
    Option,
    /// A list of pairs, with the pattern that names the value in one.
    Pairs(String),
}

/// A field that is a container of its own type.
struct Field {
    container: Container,
    ctor: usize,
    field: usize,
}

/// A parameter of the function: its name, how it is passed, and its type as
/// written.
struct Param {
    name: Name,
    icit: Icit,
    ty: String,
}

impl Elaborator {
    /// `d`, the kernel's refusal of the recursion of `bodies`, with how to
    /// write it when it goes through a container inside the value.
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
            self.container_recursion(*id, to)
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

    /// Whether `function` is a definition with a parameter of a type that
    /// `wanted` holds of, as `Option.map` has an option.
    fn takes(&self, function: &Term, wanted: impl Fn(&Term) -> bool) -> bool {
        let Term::Def(id) = function else {
            return false;
        };
        let mut ty = self.kernel.def(*id).ty();
        while let Term::Pi(_, _, dom, cod, _) = ty.strip_loc() {
            if wanted(dom) {
                return true;
            }
            ty = cod;
        }
        false
    }

    /// What `ty` is an option of, if it is one.
    fn is_option<'t>(&self, ty: &'t Term) -> Option<&'t Term> {
        held_by(ty, self.kernel.env.registry().data(Builtin::Option))
    }

    /// What `ty` is a list of, if it is one.
    fn is_list<'t>(&self, ty: &'t Term) -> Option<&'t Term> {
        held_by(ty, self.kernel.env.registry().data(Builtin::List))
    }

    /// What `ty` is an array of, if it is one.
    fn is_array<'t>(&self, ty: &'t Term) -> Option<&'t Term> {
        let array = match self.named("Std.Array") {
            Some((Global::Data(d), _)) => Some(*d),
            _ => None,
        };
        held_by(ty, array)
    }

    /// The container that `ty` is of values of `t`, if it is one.
    fn container(&self, t: DataId, ty: &Term) -> Option<Container> {
        let own = |held: &Term| matches!(held, Term::Data(d, _) if *d == t);
        if let Some(held) = self.is_option(ty) {
            if own(held) {
                return Some(Container::Option);
            }
            return (self.is_list(held).is_some_and(own)).then_some(Container::OptionalList);
        }
        if self.is_array(ty).is_some_and(own) {
            return Some(Container::Array);
        }
        let mut held = self.is_list(ty)?;
        if own(held) {
            return Some(Container::List);
        }
        // `(a, b, c)` is `(a, (b, c))`.
        let pair = self.kernel.env.registry().data(Builtin::Pair);
        let mut parts = Vec::new();
        while let Term::Data(d, args) = held
            && Some(*d) == pair
            && let [first, rest] = &args[..]
        {
            parts.push(first.strip_loc());
            held = rest.strip_loc();
        }
        parts.push(held);
        let at = parts.iter().position(|part| own(part))?;
        let names: Vec<&str> = (0..parts.len())
            .map(|i| if i == at { "part" } else { "_" })
            .collect();
        Some(Container::Pairs(format!("({})", names.join(", "))))
    }

    /// The field of `t` that holds more of `t` in a container, if one does:
    /// the first of the kind that `to`, the function called on it, takes, or
    /// else the first list or array, or else an option.
    fn container_field(&self, t: DataId, to: &Term) -> Option<Field> {
        let option = self.takes(to, |ty| self.is_option(ty).is_some());
        let array = self.takes(to, |ty| self.is_array(ty).is_some());
        let mut found = Vec::new();
        for (ctor, c) in self.kernel.data(t).ctors().iter().enumerate() {
            for (field, declared) in c.fields.iter().enumerate() {
                if let Some(container) = self.container(t, &declared.1) {
                    found.push(Field {
                        container,
                        ctor,
                        field,
                    });
                }
            }
        }
        let rank = |field: &Field| match field.container {
            Container::Option => u8::from(!option) * 2,
            Container::Array => u8::from(option || !array),
            _ => u8::from(option || array),
        };
        found.into_iter().min_by_key(rank)
    }

    /// How to write a recursion of `id` on what a container holds, one that
    /// `to` is called on, in its first parameter whose type has one.
    fn container_recursion(&self, id: DefId, to: &Term) -> Option<String> {
        let def = self.kernel.def(id);
        let g = &self.kernel.ev();
        let mut params: Vec<Param> = Vec::new();
        let mut names: Vec<Name> = Vec::new();
        let mut found: Option<(usize, DataId, Field)> = None;
        let mut ty = def.ty();
        while let Term::Pi(name, icit, dom, cod, _) = ty.strip_loc() {
            if *icit == Icit::Explicit
                && found.is_none()
                && let Term::Data(t, _) = dom.strip_loc()
                && let Some(field) = self.container_field(*t, to)
            {
                found = Some((params.len(), *t, field));
            }
            params.push(Param {
                name: name.clone(),
                icit: *icit,
                ty: pretty::term(g, &names, dom),
            });
            names.push(name.clone());
            ty = cod;
        }
        let result = pretty::term(g, &names, ty);
        let (at, t, found) = found?;
        let data = g.data(t);
        let sized = !crate::size_measure::member_lemmas(self, t).is_empty();
        let own_function = match found.container {
            Container::Option => false,
            Container::Pairs(_) => true,
            _ => !sized,
        };
        let (pattern, held) = pattern(
            data,
            &found,
            self.tables.records.contains_key(&t),
            own_function,
        )?;
        let called = |name: &str, on: &str| {
            let args = (params.iter().enumerate()).filter(|(_, p)| p.icit == Icit::Explicit);
            let args = args.map(|(i, _)| if i == at { on } else { "…" });
            format!("{name} {}", args.collect::<Vec<_>>().join(" "))
        };
        let shown = pretty::term(g, &[], &Term::Data(t, Vec::new()));
        let name = def.name();
        // `def total: Tree → Nat` names no parameter.
        let (value, naming) = if is_plain(&params[at].name) {
            (params[at].name.to_string(), String::new())
        } else {
            let own = shown.rsplit('.').next().unwrap_or(&shown).to_lowercase();
            if !is_plain(&own) {
                return None;
            }
            let of = if data.params().is_empty() { "" } else { " …" };
            let naming = format!("name the parameter, `({own}: {shown}{of})`, and ");
            (own, naming)
        };
        if found.container == Container::Option {
            let call = called(name, "rest");
            return Some(format!(
                "`{name}` calls itself on what an `Option` inside a `{shown}` holds, and nothing \
                 there says that it is smaller. What a pattern names is seen to be: {naming}name \
                 the option in a pattern and `match` on it, `match {value} with | {pattern} => … (match {held} with | Some \
                 rest => {call} | None => …)`",
            ));
        }
        let holder = match found.container {
            Container::Array => "an array",
            _ => "a list",
        };
        if own_function {
            let elements = match &found.container {
                Container::Pairs(_) => "what is in the pairs of",
                _ => "the elements of",
            };
            let element = match &found.container {
                Container::Pairs(pattern) => pattern,
                _ => "part",
            };
            let field = &data.ctors()[found.ctor].fields[found.field].1;
            let list = self.list_type(t, &found, field);
            let of = format!("{name}Of");
            let header: Option<Vec<String>> = (params.iter().enumerate())
                .map(|(i, p)| {
                    if i == at {
                        return Some(format!("(parts: {list})"));
                    }
                    (p.icit == Icit::Explicit && is_plain(&p.name))
                        .then(|| format!("({}: {})", p.name, p.ty))
                })
                .collect();
            // In that function the other parameters can be passed on as they
            // are; what the call on the whole list passes is the program's.
            let passed_on = |name: &str, on: &str| {
                let args = params.iter().enumerate().map(|(i, p)| match i == at {
                    true => on,
                    false => &p.name,
                });
                format!("{name} {}", args.collect::<Vec<_>>().join(" "))
            };
            let (part, rest) = match header.is_some() {
                true => (passed_on(name, "part"), passed_on(&of, "rest")),
                false => (called(name, "part"), called(&of, "rest")),
            };
            let on_list = called(&of, "parts");
            let there = match found.container {
                Container::OptionalList => {
                    format!("(match {held} with | Some parts => {on_list} | None => …)")
                }
                _ => called(&of, &held),
            };
            let header = match header {
                Some(header) => header.join(" "),
                None => format!("(parts: {list}) …"),
            };
            let no_measure = match found.container {
                Container::Pairs(_) => String::new(),
                _ if self.has_member(t, "size") => format!(
                    ". (The program has a `{shown}.size` of its own, so there is no size of a \
                     `{shown}` to give as a measure.)"
                ),
                _ => String::new(),
            };
            return Some(format!(
                "`{name}` calls itself on {elements} {holder} inside a `{shown}`, and nothing \
                 there says that they are smaller. What a pattern names is seen to be: give the \
                 list a function of its own beside `{name}`, `def {of} {header}: {result} := \
                 match parts with | [] => … | [{element}, ..rest] => … {part} … {rest}`; then \
                 {naming}call that one in place of the `map`, `match {value} with | {pattern} \
                 => … {there}`{no_measure}",
            ));
        }
        let call = called(name, "part.value");
        let each = |list: &str| format!("{list}.attach.map (part => {call})");
        let there = match found.container {
            Container::Array => each(&format!("{held}.toList")),
            Container::OptionalList => {
                let each = each("parts");
                format!("(match {held} with | Some parts => … {each} | None => …)")
            }
            _ => each(&held),
        };
        let (named, attached) = match found.container {
            Container::Array => ("array", "its list"),
            Container::OptionalList => ("option", "the list"),
            _ => ("list", "it"),
        };
        let elements = match found.container {
            Container::List => "take its elements with `attach`".to_string(),
            _ => format!("take the elements of {attached} with `attach`"),
        };
        // A record's field is a part of it as it is read, `node.kids`.
        if self.tables.records.contains_key(&t) && found.container != Container::OptionalList {
            let field = &data.ctors()[found.ctor].fields[found.field].0;
            let (list, elements) = match found.container {
                Container::Array => (
                    format!("{value}.{field}.toList"),
                    "the elements of the array's list",
                ),
                _ => (format!("{value}.{field}"), "the list's elements"),
            };
            return Some(format!(
                "`{name}` calls itself on the elements of {holder} inside a `{shown}`, and nothing \
                 there says that they are smaller. To write it, {naming}give the size as the \
                 measure, `decreasing {shown}.size {value}` after the result type; then \
                 take {elements} with `attach`, which gives each with the proof that it is in the \
                 list: `{}`",
                each(&list)
            ));
        }
        Some(format!(
            "`{name}` calls itself on the elements of {holder} inside a `{shown}`, and nothing \
             there says that they are smaller. To write it, {naming}give the size as the \
             measure, `decreasing {shown}.size {value}` after the result type; then name the \
             {named} in a pattern and {elements}, which gives each with the \
             proof that it is in the list: `match {value} with | {pattern} => … {there}`",
        ))
    }

    /// The type of the list in `found`, a field of `t` declared as `field`.
    fn list_type(&self, t: DataId, found: &Field, field: &Term) -> String {
        let g = &self.kernel.ev();
        let data = g.data(t);
        let before = &data.ctors()[found.ctor].fields[..found.field];
        let names: Vec<Name> = (data.params().iter().map(|p| p.0.clone()))
            .chain(before.iter().map(|f| f.0.clone()))
            .collect();
        let shown = |term: &Term| pretty::term(g, &names, term);
        match &found.container {
            Container::Array => self.is_array(field).map(shown),
            Container::OptionalList => return self.is_option(field).map(shown).unwrap_or_default(),
            _ => return shown(field),
        }
        .map(|held| match held.contains(' ') {
            true => format!("List ({held})"),
            false => format!("List {held}"),
        })
        .unwrap_or_default()
    }
}

/// What `ty` holds, if it is the type `container` of something.
fn held_by(ty: &Term, container: Option<DataId>) -> Option<&Term> {
    match ty.strip_loc() {
        Term::Data(d, args) if Some(*d) == container => args.first().map(|held| held.strip_loc()),
        _ => None,
    }
}

/// The pattern of the constructor with field `at` that names it, and that
/// name. If `apart`, the pattern names the list in an array, which only a
/// pattern shows to be a part of the value.
fn pattern(
    data: &stitchwort_core::globals::Data,
    at: &Field,
    record: bool,
    apart: bool,
) -> Option<(String, String)> {
    let (ctor, field) = (&data.ctors()[at.ctor], at.field);
    let explicit = |i: usize| !ctor.implicit.get(i).copied().unwrap_or(false);
    let count = (0..ctor.fields.len()).filter(|i| explicit(*i)).count();
    let own = &*ctor.fields[field].0;
    let inside = (apart && at.container == Container::Array).then_some("{ toList = parts }");
    if record {
        let rest = if count > 1 { ", .." } else { "" };
        return Some(match inside {
            Some(inside) => (format!("{{ {own} = {inside}{rest} }}"), "parts".to_string()),
            None => (format!("{{ {own}{rest} }}"), own.to_string()),
        });
    }
    if ctor.braced {
        return None;
    }
    let made_up = match at.container {
        Container::Option => "next",
        _ => "items",
    };
    let named = if is_plain(own) { own } else { made_up };
    let fields: Vec<&str> = (0..ctor.fields.len())
        .filter(|i| explicit(*i))
        .map(|i| {
            if i == field {
                inside.unwrap_or(named)
            } else {
                "_"
            }
        })
        .collect();
    let held = if inside.is_some() { "parts" } else { named };
    Some((
        format!("{} {}", ctor.name, fields.join(" ")),
        held.to_string(),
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
