//! What to say of an ability performed in a program's `main` that `main`
//! can't have: it has to be handled there, so the advice names the
//! library's function that does it, and what goes outside that (SW-8651).
//!
//! The function is found by its type, not from a list: one that takes the
//! program last, `prog: () → {A, R | e} a`, and gives `{R | e} a`, performs
//! `A` by means of the abilities `R`. Where those come down to what `main`
//! itself may perform, the program really runs that way; a handler for tests
//! (`Clock.fixed`) needs no `R`, so it isn't taken for one.
//!
//! In any other function the ability may be handled too, and the functions
//! that need no `R` are then the ones to name (SW-9018), where the ability is
//! one that a program can perform by itself.

use std::collections::BTreeSet;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::force;
use stitchwort_core::{DefId, Value};
use stitchwort_syntax::ast::{Decl, Expr, Row};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Elaborator;
use crate::check::{Ctx, Result};
use crate::effects;
use crate::library::LibraryIndex;
use crate::module::{Ref, decl_refs};
use crate::proof_chain::sub_expressions;
use crate::scope::Resolved;

/// The library's abilities that a program's `main` may leave to the
/// runtime: those of `stitchwort_rt::ir::MainRow`, which a test compares.
pub const MAIN_ABILITIES: [&str; 2] = ["Std.Fail", "Std.IO"];

/// A library function that performs an ability by means of others.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostHandler {
    /// Its full name, `Std.Http.Client.overNet`.
    pub key: String,
    /// The ability it handles, `Std.Http.Client`.
    pub ability: String,
    /// The abilities it performs itself, in its type's order.
    pub uses: Vec<String>,
    /// The arguments it must be given before the program, as a call writes
    /// them: `settings`, or `(tables := tables)` after one with a default.
    pub arguments: Vec<String>,
}

/// What [`Elaborator::refused_in_type`] finds.
#[derive(Default)]
struct RefusedInType {
    /// Each ability by its full name and as it is shown.
    abilities: Vec<(String, String)>,
    /// Whether `Fail` is in the type too.
    has_fail: bool,
}

impl LibraryIndex {
    /// The library's functions that perform an ability by means of others
    /// (the module's doc), by file and place. Only a file that writes a row
    /// with a tail is parsed for it.
    pub fn host_handlers(&self) -> Vec<HostHandler> {
        let abilities = self.abilities();
        (self.files.iter())
            .filter(|file| file.text.contains("| e}"))
            .flat_map(|file| &file.module().decls)
            .filter_map(|decl| handler(decl, &abilities))
            .filter(|(handler, whole)| *whole && !handler.uses.is_empty())
            .map(|(handler, _)| handler)
            .collect()
    }

    /// For each ability that the program alone can perform, such as `State`,
    /// the function of its namespace that does, by means of no other: the one
    /// that needs the fewest arguments, and of those the first declared. Not
    /// for one that also has a [`HostHandler`] (`Clock`): whether the real one
    /// or one for tests is meant, its type can't say.
    pub fn own_handlers(&self) -> Vec<HostHandler> {
        let abilities = self.abilities();
        let (own, host): (Vec<_>, Vec<_>) = (self.files.iter())
            .filter(|file| file.text.contains("| e}"))
            .flat_map(|file| &file.module().decls)
            .filter_map(|decl| handler(decl, &abilities))
            .map(|(handler, _)| handler)
            .partition(|h| h.uses.is_empty());
        let host: BTreeSet<&str> = host.iter().map(|h| h.ability.as_str()).collect();
        (abilities.iter())
            .filter(|ability| !host.contains(ability.as_str()))
            .filter_map(|ability| {
                (own.iter())
                    .filter(|h| {
                        h.ability == *ability
                            && (h.key.strip_prefix(ability.as_str()))
                                .is_some_and(|rest| rest.starts_with('.'))
                    })
                    .min_by_key(|h| h.arguments.len())
                    .cloned()
            })
            .collect()
    }
}

/// `decl` as a handler, if its type is one's: one that takes the program last
/// and performs one of its abilities. With whether what it gives is the
/// program's own result.
fn handler(decl: &Decl, abilities: &BTreeSet<String>) -> Option<(HostHandler, bool)> {
    let Decl::Signature {
        name,
        ty,
        theorem: false,
        instance: false,
        synonym: false,
        defaults,
        ..
    } = decl
    else {
        return None;
    };
    let mut arguments = Vec::new();
    let mut after_default = false;
    let mut at = 0;
    let mut ty = ty;
    let (program, result) = loop {
        let Expr::Pi {
            name,
            implicit,
            dom,
            cod,
            ..
        } = ty
        else {
            return None;
        };
        if let Expr::Effect(..) = &**cod {
            break (&**dom, &**cod);
        }
        let has_default = defaults.get(at).is_some_and(Option::is_some);
        if has_default {
            after_default = true;
        } else if !implicit {
            arguments.push(match after_default {
                true => format!("({0} := {0})", name.text),
                false => name.text.clone(),
            });
        }
        at += 1;
        ty = cod;
    };
    let (Expr::Arrow(unit, performed), Expr::Effect(left, given)) = (program, result) else {
        return None;
    };
    let (Expr::Unit(_), Expr::Effect(row, made)) = (&**unit, &**performed) else {
        return None;
    };
    // The program's own result, whatever it is, and its other abilities,
    // whatever they are.
    let Expr::Var(made) = &**made else {
        return None;
    };
    let whole = matches!(&**given, Expr::Var(given) if given.text == made.text);
    if row.tail.as_ref()?.text != left.tail.as_ref()?.text {
        return None;
    }
    let performed = labels(row, abilities)?;
    let uses = labels(left, abilities)?;
    let mut handled = performed.iter().filter(|a| !uses.contains(a));
    let ability = handled.next()?.clone();
    if handled.next().is_some() || performed.len() != uses.len() + 1 {
        return None;
    }
    let handler = HostHandler {
        key: format!("Std.{}", name.text),
        ability,
        uses,
        arguments,
    };
    Some((handler, whole))
}

/// The full names of the abilities `row` writes, or `None` if one isn't
/// written by its name from the library's root. `Partial` is no ability.
fn labels(row: &Row, abilities: &BTreeSet<String>) -> Option<Vec<String>> {
    let mut found = Vec::new();
    for ability in &row.abilities {
        let mut head = ability;
        while let Expr::App(f, _) = head {
            head = f;
        }
        let Expr::Var(name) = head else {
            return None;
        };
        if name.text == "Partial" {
            continue;
        }
        let key = format!("Std.{}", name.text);
        if !abilities.contains(&key) {
            return None;
        }
        found.push(key);
    }
    Some(found)
}

/// The handlers to write round a program so that `last` performs its
/// ability in `main`, outermost first, `last` at the end: each ability that
/// one of them uses is handled outside it. `None` if some ability has no
/// handler of this kind. Where the library has several for one ability, the
/// one that needs the fewest arguments, and of those the first declared.
pub fn nesting<'a>(
    handlers: &'a [HostHandler],
    last: &'a HostHandler,
) -> Option<Vec<&'a HostHandler>> {
    nesting_all(handlers, vec![last])
}

/// [`nesting`] for several abilities at once, each with its handler in
/// `wanted`.
fn nesting_all<'a>(
    handlers: &'a [HostHandler],
    wanted: Vec<&'a HostHandler>,
) -> Option<Vec<&'a HostHandler>> {
    let count = wanted.len();
    // Each round adds the handlers of what those found use, so it ends once
    // every ability has one; an order is then read off by what each needs.
    let mut chosen = wanted;
    let mut next = 0;
    while let Some(handler) = chosen.get(next).copied() {
        next += 1;
        for used in &handler.uses {
            if MAIN_ABILITIES.contains(&used.as_str()) || chosen.iter().any(|h| h.ability == *used)
            {
                continue;
            }
            chosen.push(handler_of(handlers, used)?);
        }
    }
    let mut placed: Vec<&HostHandler> = Vec::new();
    while placed.len() < chosen.len() {
        let ready = |h: &&&HostHandler| {
            !placed.iter().any(|p| p.key == h.key)
                && (h.uses.iter()).all(|used| {
                    MAIN_ABILITIES.contains(&used.as_str())
                        || placed.iter().any(|p| p.ability == *used)
                })
        };
        // In the order the types name them, where nothing decides it.
        let found = (chosen[count..].iter().chain(&chosen[..count])).find(ready)?;
        placed.push(*found);
    }
    Some(placed)
}

/// The handler to advise for `ability` ([`nesting`]).
pub fn handler_of<'a>(handlers: &'a [HostHandler], ability: &str) -> Option<&'a HostHandler> {
    (handlers.iter())
        .filter(|h| h.ability == ability)
        .min_by_key(|h| h.arguments.len())
}

/// `a, b and c`.
fn and_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

/// The note that the function `subject` can't have the abilities `names` in
/// its type.
fn only(subject: &str, names: &str) -> String {
    format!("{subject} can have only `IO`, `Fail` and `Partial` in its type: handle {names} in it")
}

/// The right-hand sides of `body`.
fn sides(body: &[Decl]) -> Vec<&Expr> {
    (body.iter())
        .filter_map(|d| match d {
            Decl::Equation { rhs, .. } => rhs.as_ref(),
            _ => None,
        })
        .collect()
}

/// The span of the whole call in `body` of the function written at `head`.
fn call_of(body: &[Decl], head: Span) -> Option<Span> {
    let mut stack = sides(body);
    while let Some(e) = stack.pop() {
        let mut function = e;
        while let Expr::App(f, _) = function {
            function = f;
        }
        if matches!(e, Expr::App(..)) && matches!(function, Expr::Var(n) if n.span == head) {
            return Some(e.span());
        }
        sub_expressions(e, &mut stack);
    }
    None
}

/// Whether the place `at` is in a function of `body`'s own whose type is
/// written with a row: an ability can be added to that type, so `main`'s is
/// not what stands in the way.
fn in_local_function(body: &[Decl], at: Span) -> bool {
    let holds = |s: Span| s.file == at.file && s.start <= at.start && at.end <= s.end;
    let writes_row = |ty: &Expr| {
        let mut stack = vec![ty];
        while let Some(e) = stack.pop() {
            if matches!(e, Expr::Effect(..)) {
                return true;
            }
            sub_expressions(e, &mut stack);
        }
        false
    };
    let mut stack = sides(body);
    while let Some(e) = stack.pop() {
        match e {
            Expr::Let {
                ty: Some(ty),
                value,
                ..
            } if holds(value.span()) && writes_row(ty) => return true,
            Expr::LocalDefs { defs, .. } => {
                for def in defs {
                    if let Decl::Signature { ty, .. } = &def.signature
                        && def.equations.iter().any(|d| holds(d.span()))
                        && writes_row(ty)
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
        sub_expressions(e, &mut stack);
    }
    false
}

impl Elaborator {
    /// `error`, found in `decl`: if it is that `decl` performs an ability its
    /// row hasn't, and the library has a function to handle that one with
    /// ([`LibraryIndex::own_handlers`]), with how it is called. Not in `main`,
    /// which is run, so that adding the ability or [`explain_main_ability`]'s
    /// handler is what is meant.
    ///
    /// [`explain_main_ability`]: Self::explain_main_ability
    pub(crate) fn name_handler(&self, decl: &Decl, mut error: Diagnostic) -> Diagnostic {
        let Some(refused) = error.refused_ability().cloned() else {
            return error;
        };
        if !refused.to_handle
            || refused.by_parameter
            || matches!(decl, Decl::Signature { name, .. } if name.text == "main")
        {
            return error;
        }
        let handlers = (self.library_index()).map_or_else(Vec::new, |index| index.own_handlers());
        let Some(handler) = handlers.iter().find(|h| h.ability == refused.ability) else {
            return error;
        };
        let mut call = self.shortest_written(&handler.key);
        for argument in &handler.arguments {
            call.push_str(&format!(" {argument}"));
        }
        let at = refused.advice.min(error.notes.len());
        error.add_note_at(
            at,
            format!(
                "to handle `{}`, give what performs it to a handler: `{call} (() => …)`",
                refused.name
            ),
        );
        error
    }

    /// `error`, found in `decl` with the equations `body`: if `decl` is a
    /// program's `main` and the error is that it performs an ability its
    /// row hasn't, with the advice that fits `main`. Its type can't have
    /// any but [`MAIN_ABILITIES`], so the advice to add one goes, and the
    /// handler to use is named, with those that go outside it.
    pub(crate) fn explain_main_ability(
        &self,
        decl: &Decl,
        body: &[Decl],
        mut error: Diagnostic,
    ) -> Diagnostic {
        let Decl::Signature {
            name,
            ty: Expr::Pi { dom, cod, .. } | Expr::Arrow(dom, cod),
            theorem: false,
            ..
        } = decl
        else {
            return error;
        };
        if name.text != "main" || !matches!(**dom, Expr::Unit(_)) {
            return error;
        }
        let Some(refused) = error.refused_ability().cloned() else {
            return error;
        };
        let Some(at) = error.primary_span() else {
            return error;
        };
        if refused.by_parameter
            || MAIN_ABILITIES.contains(&refused.ability.as_str())
            || in_local_function(body, at)
        {
            return error;
        }
        let handlers = (self.library_index()).map_or_else(Vec::new, |index| index.host_handlers());
        // A handler written there that performs the ability itself: its
        // own handler is missing round that one, not round the program.
        let written: Vec<(String, Span)> = decl_refs(decl, body)
            .into_iter()
            .filter_map(|(r, in_header)| match r {
                Ref::Name(n) if !in_header => Some(n),
                _ => None,
            })
            .filter(|n| n.span.file == at.file && at.start <= n.span.start && n.span.end <= at.end)
            .filter_map(|n| match self.resolve_any(&n.text) {
                Resolved::Found { key, rest, .. } if rest.is_empty() => {
                    Some((key.to_string(), n.span))
                }
                _ => None,
            })
            .collect();
        let user = (written.iter()).find_map(|(key, at)| {
            let h = (handlers.iter()).find(|h| h.key == *key)?;
            h.uses.contains(&refused.ability).then_some((h, *at))
        });
        let own = handler_of(&handlers, &refused.ability);
        let round = (user.map(|(h, _)| h).or(own)).and_then(|last| nesting(&handlers, last));

        let advice = refused.advice.min(error.notes.len());
        error.notes.drain(..advice);
        let only = only("`main`", &format!("`{}`", refused.name));
        let Some(round) = round else {
            return error.with_note(only);
        };
        let shown = |h: &HostHandler| format!("`{}`", self.shortest_written(&h.key));
        let has_fail = matches!(&**cod, Expr::Effect(row, _) if row.abilities.iter().any(|a|
            matches!(a, Expr::Var(n) if matches!(self.resolve_any(&n.text),
                Resolved::Found { key, .. } if key == MAIN_ABILITIES[0]))));
        let example = self.nested_example(&round, (!has_fail).then_some("`main`'s"));
        let last = round[round.len() - 1];
        let outside: Vec<&HostHandler> = round[..round.len() - 1].to_vec();
        if outside.is_empty() {
            return error.with_note(format!("{only}, as in {example}"));
        }
        let uses: Vec<String> = (last.uses.iter())
            .filter(|used| !MAIN_ABILITIES.contains(&used.as_str()))
            .map(|used| format!("`{}`", used.strip_prefix("Std.").unwrap_or(used)))
            .collect();
        // Those of them that are written in the call of the one that needs
        // them, the wrong way round.
        let misplaced: Vec<String> = (user.and_then(|(_, at)| call_of(body, at)))
            .map(|call| {
                let within = |s: Span| call.start <= s.start && s.end <= call.end;
                (outside.iter())
                    .filter(|h| written.iter().any(|(key, s)| *key == h.key && within(*s)))
                    .map(|h| shown(h))
                    .collect()
            })
            .unwrap_or_default();
        let here = match misplaced.len() {
            0 => String::new(),
            1 => format!(" (here {} is inside)", misplaced[0]),
            _ => format!(" (here {} are inside)", and_list(&misplaced)),
        };
        let around: Vec<String> = outside.iter().map(|h| shown(h)).collect();
        let (only, verb) = match (user.is_some(), &own) {
            (true, Some(own)) => (format!("{only}, with {}", shown(own)), "itself uses"),
            (true, None) => (only, "itself uses"),
            (false, _) => (format!("{only}, with {}", shown(last)), "uses"),
        };
        error.with_note(only).with_note(format!(
            "{} {verb} {}, so {} {} outside it{here}: {example}",
            shown(last),
            and_list(&uses),
            and_list(&around),
            if around.len() == 1 { "goes" } else { "go" },
        ))
    }

    /// The program with `round` round it, as it is written, and where the
    /// function's type hasn't `Fail`, whether it then needs it. `whose`
    /// names the function there, or is `None` if its type has it.
    fn nested_example(&self, round: &[&HostHandler], whose: Option<&str>) -> String {
        let mut example = "…".to_string();
        for h in round.iter().rev() {
            let mut call = self.shortest_written(&h.key);
            for argument in &h.arguments {
                call.push_str(&format!(" {argument}"));
            }
            example = format!("{call} (() => {example})");
        }
        let fails = (round.iter()).any(|h| h.uses.iter().any(|used| used == MAIN_ABILITIES[0]));
        match whose.filter(|_| fails) {
            Some(whose) => format!("`{example}`; {whose} type then needs `Fail`"),
            None => format!("`{example}`"),
        }
    }

    /// The note for a definition that can't be run as a program is, if that
    /// is only because of the abilities in its type: what handles each, as
    /// for a call in `main` that performs it. `subject` is how the note
    /// names the function.
    pub fn main_type_note(&mut self, id: DefId, subject: &str) -> Option<String> {
        let RefusedInType {
            abilities,
            has_fail,
        } = self.refused_in_type(id).ok()??;
        let names: Vec<String> = (abilities.iter())
            .map(|(_, name)| format!("`{name}`"))
            .collect();
        let only = only(subject, &and_list(&names));
        let handlers = (self.library_index()).map_or_else(Vec::new, |index| index.host_handlers());
        let wanted: Option<Vec<&HostHandler>> = (abilities.iter())
            .map(|(ability, _)| handler_of(&handlers, ability))
            .collect();
        Some(
            match wanted.and_then(|wanted| nesting_all(&handlers, wanted)) {
                Some(round) => {
                    format!(
                        "{only}, as in {}",
                        self.nested_example(&round, (!has_fail).then_some("its"))
                    )
                }
                None => only,
            },
        )
    }

    /// The abilities in the type of `id` that a program can't be run with.
    /// `None` if there are none, or if the type is wrong otherwise: it takes
    /// something, or gives neither `()` nor an `ExitStatus`.
    fn refused_in_type(&mut self, id: DefId) -> Result<Option<RefusedInType>> {
        let def = self.kernel.def(id);
        let (span, ty) = (def.span(), def.ty_value().clone());
        let mut cx = Ctx::new(self, span);
        let Value::Pi(x, _, dom, cod, _) = force(&cx.g(), ty)? else {
            return Ok(None);
        };
        let is_unit = |cx: &Ctx, ty: &Value| {
            matches!(ty, Value::Data(d, _)
                if cx.g().env.registry().data(Builtin::UnitType) == Some(*d))
        };
        let dom = force(&cx.g(), (*dom).clone())?;
        if !is_unit(&cx, &dom) {
            return Ok(None);
        }
        cx.bind(&x, dom);
        let given = cx.env[cx.level() - 1].clone();
        let result = cod.apply(&cx.g(), given)?;
        let Some((row, result)) = effects::comp_parts(&cx, &result)? else {
            return Ok(None);
        };
        let result = force(&cx.g(), result)?;
        let status = matches!(&result, Value::Data(d, _)
            if cx.e.data_key(*d) == "Std.ExitStatus");
        if row.tail.is_some() || !(status || is_unit(&cx, &result)) {
            return Ok(None);
        }
        let mut refused = RefusedInType::default();
        for label in &row.labels {
            let path = cx.e.tables.abilities[label.ability].order.path.clone();
            if !MAIN_ABILITIES.contains(&path.as_str()) {
                refused
                    .abilities
                    .push((path, effects::ability_name(&cx, label)));
            } else if path == MAIN_ABILITIES[0] {
                refused.has_fail = true;
            }
        }
        Ok((!refused.abilities.is_empty()).then_some(refused))
    }
}
