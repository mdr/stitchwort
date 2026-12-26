//! What to say of an ability performed in a program's `main` that `main`
//! can't have: it has to be handled there, so the advice names the
//! library's function that does it, and what goes outside that (SW-8651).
//!
//! The function is found by its type, not from a list: one that takes the
//! program last, `prog: () → {A, R | e} a`, and gives `{R | e} a`, performs
//! `A` by means of the abilities `R`. Where those come down to what `main`
//! itself may perform, the program really runs that way; a handler for tests
//! (`Clock.fixed`) needs no `R`, so it isn't taken for one.

use std::collections::BTreeSet;

use stitchwort_syntax::ast::{Decl, Expr, Row};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Elaborator;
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

impl LibraryIndex {
    /// The library's functions that perform an ability by means of others
    /// (the module's doc), by file and place. Only a file that writes a row
    /// with a tail is parsed for it.
    pub fn host_handlers(&self) -> Vec<HostHandler> {
        let abilities = self.abilities();
        (self.files.iter())
            .filter(|file| file.text.contains("| e}"))
            .flat_map(|file| &file.module().decls)
            .filter_map(|decl| host_handler(decl, &abilities))
            .collect()
    }
}

/// `decl` as a [`HostHandler`], if its type is one's.
fn host_handler(decl: &Decl, abilities: &BTreeSet<String>) -> Option<HostHandler> {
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
    let (Expr::Var(made), Expr::Var(given)) = (&**made, &**given) else {
        return None;
    };
    if made.text != given.text || row.tail.as_ref()?.text != left.tail.as_ref()?.text {
        return None;
    }
    let performed = labels(row, abilities)?;
    let uses = labels(left, abilities)?;
    let mut handled = performed.iter().filter(|a| !uses.contains(a));
    let ability = handled.next()?.clone();
    if handled.next().is_some() || uses.is_empty() || performed.len() != uses.len() + 1 {
        return None;
    }
    Some(HostHandler {
        key: format!("Std.{}", name.text),
        ability,
        uses,
        arguments,
    })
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
    // Each round adds the handlers of what those found use, so it ends once
    // every ability has one; an order is then read off by what each needs.
    let mut chosen = vec![last];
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
        // In the order `last`'s type names them, where nothing decides it.
        let found = chosen[1..].iter().chain(&chosen[..1]).find(ready)?;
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
        if MAIN_ABILITIES.contains(&refused.ability.as_str()) || in_local_function(body, at) {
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
        let only = format!(
            "`main` can have only `IO`, `Fail` and `Partial` in its type: handle `{}` in it",
            refused.name
        );
        let Some(round) = round else {
            return error.with_note(only);
        };
        let shown = |h: &HostHandler| format!("`{}`", self.shortest_written(&h.key));
        let mut example = "…".to_string();
        for h in round.iter().rev() {
            let mut call = self.shortest_written(&h.key);
            for argument in &h.arguments {
                call.push_str(&format!(" {argument}"));
            }
            example = format!("{call} (() => {example})");
        }
        let has_fail = matches!(&**cod, Expr::Effect(row, _) if row.abilities.iter().any(|a|
            matches!(a, Expr::Var(n) if matches!(self.resolve_any(&n.text),
                Resolved::Found { key, .. } if key == MAIN_ABILITIES[0]))));
        let fails = !has_fail
            && (round.iter()).any(|h| h.uses.iter().any(|used| used == MAIN_ABILITIES[0]));
        let fails = match fails {
            true => "; `main`'s type then needs `Fail`",
            false => "",
        };
        let last = round[round.len() - 1];
        let outside: Vec<&HostHandler> = round[..round.len() - 1].to_vec();
        if outside.is_empty() {
            return error.with_note(format!("{only}, as in `{example}`{fails}"));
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
            "{} {verb} {}, so {} {} outside it{here}: `{example}`{fails}",
            shown(last),
            and_list(&uses),
            and_list(&around),
            if around.len() == 1 { "goes" } else { "go" },
        ))
    }
}
