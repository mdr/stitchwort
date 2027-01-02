//! Facts in scope that are too large to compute, which a proof goes without
//! (SW-9465).
//!
//! `arithmetic`, `byFacts`, `auto` and the closers of `cases` read every fact in
//! scope, and the goal may have nothing to do with one that takes all the steps
//! there are (`h: spin 3000000000 k = 3`). So each fact is read by
//! [`read_fact`]: one whose reading takes more than [`share`] is taken to
//! say nothing, and remembered, so that the next reading of it costs nothing.
//! A fact a tactic is told to use by name isn't read this way: there the error
//! stays.
//!
//! **Nothing accepted without this is refused.** A fact of more than a share
//! may still be one that can be read, and that the proof needs. So a definition
//! that fails without one is checked again ([`crate::further`]), and there a
//! fact is left out only once it has taken all the steps the definition has,
//! which would have ended it. One that recursed too deeply, or was too large to
//! write out, would have ended it in the first check.
//!
//! **Whose fault it is.** To compare a fact with a goal can take too long for
//! the goal's sake. Then the fact isn't blamed: it is read as it always was, and
//! the error is the definition's.
//!
//! Within a try that has fewer steps than a share (one of `cases`, a hint's),
//! that try's own limit ends the reading, as ever. `cases` has its own way to go
//! without such a fact ([`crate::spared_facts`]).

use std::cell::RefCell;
use std::ops::Deref;

use stitchwort_core::value::{conv, same_value};
use stitchwort_core::{Limits, Value};
use stitchwort_syntax::{Diagnostic, Kind, Limit};

use crate::check::{Ctx, Result};

/// The steps one reading of a fact may take in a definition's first check: a
/// small part of what the definition may take, about five seconds' worth.
fn share() -> u64 {
    (Limits::default().work / 64).max(1)
}

/// What a fact is called in the note on a failure.
#[derive(Clone, Copy)]
pub(crate) enum Named<'a> {
    /// The variable at this level.
    Level(usize),
    Text(&'a str),
    /// A part of a fact, with no name.
    Part,
}

/// What a fact is read beside: nothing, or a goal it is compared with.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Against {
    Nothing,
    Goal,
}

/// The facts one check of a body goes without: `Checks::unread`.
#[derive(Default)]
pub(crate) struct Unread {
    facts: RefCell<Vec<Value>>,
    /// What those left out since [`telling`] began are called.
    names: RefCell<Vec<String>>,
}

impl Unread {
    pub(crate) fn clear(&self) {
        self.facts.take();
        self.names.take();
    }
}

/// Whether `fact` is known to be too large. Nothing is computed for it: even to
/// write a fact down may take as long as to read it.
fn known(cx: &Ctx, fact: &Value) -> bool {
    let facts = cx.e.decl.further.unread.facts.borrow();
    facts.iter().any(|known| same_value(known, fact))
}

/// Notes that `fact`, called `name`, is left out.
fn note(cx: &Ctx, (fact, name): (&Value, Named)) {
    let name = match name {
        Named::Level(level) => match cx.name_of_level(level) {
            Some(name) if !name.starts_with('%') => format!("`{name}`"),
            _ => return,
        },
        Named::Part => format!("`{}`", cx.show(fact)),
        Named::Text(text) if text.contains(['`', ' ']) => text.to_string(),
        Named::Text(text) => format!("`{text}`"),
    };
    let mut names = cx.e.decl.further.unread.names.borrow_mut();
    if !names.contains(&name) {
        names.push(name);
    }
}

/// Whether `e` says that something took too much, other than what ends the
/// declaration whatever is done without.
fn too_much(e: &Diagnostic) -> bool {
    matches!(
        e.kind,
        Kind::Resource(Limit::Work | Limit::Depth | Limit::Size)
    )
}

/// What `read` makes of `fact`, or `None` if `fact` is too large to compute
/// ([the module](self)). `read` is called again where the fact isn't what took
/// too much.
pub(crate) fn read_fact<'e, C: Deref<Target = Ctx<'e>>, T>(
    mut cx: C,
    (fact, name): (&Value, Named),
    against: Against,
    mut read: impl FnMut(&mut C) -> Result<T>,
) -> Result<Option<T>> {
    if known(&cx, fact) {
        note(&cx, (fact, name));
        return Ok(None);
    }
    let g = cx.g();
    let budget = &g.machine.budget;
    // A try with few steps of its own ends as it always did.
    if budget.work_left() <= share() {
        return read(&mut cx).map(Some);
    }
    let before = budget.steps_so_far();
    let guess = budget.begin_guess();
    let e = match cx.e.decl.further.is_first() {
        true => match budget.limited(&mut share(), || read(&mut cx)) {
            Ok(Some(read)) => return Ok(Some(read)),
            Ok(None) => None,
            Err(e) => Some(e),
        },
        false => match read(&mut cx) {
            Ok(read) => return Ok(Some(read)),
            Err(e) => Some(e),
        },
    };
    if let Some(e) = &e
        && !too_much(e)
    {
        return Err(e.clone());
    }
    // A reading that recurses too deeply, or makes something too large, does so
    // in the second check too.
    let cut = e.is_none();
    let blamed = against == Against::Nothing || crate::spared_facts::too_costly(&cx, fact);
    match e {
        Some(e) if !blamed => return Err(e),
        Some(e) => {
            budget.end_guess(guess);
            // The stack, the time, or a caller's limit: not the fact's.
            if budget.exhausted().is_some() {
                return Err(e);
            }
            crate::undo::recovered(&cx);
        }
        // What settled nothing isn't counted: it is done over again, or never
        // again.
        None => budget.set_apart(budget.steps_so_far() - before),
    }
    if !blamed {
        return read(&mut cx).map(Some);
    }
    (cx.e.decl.further.unread.facts.borrow_mut()).push(fact.clone());
    if cut {
        cx.e.decl.further.leave_alone();
    }
    note(&cx, (fact, name));
    Ok(None)
}

/// Whether the fact at `level` is `goal`, as far as can be told.
pub(crate) fn says(cx: &Ctx, level: usize, goal: &Value) -> Result<bool> {
    same_fact(cx, (&cx.types[level], Named::Level(level)), goal)
}

/// Whether `fact` is `goal`, as far as can be told.
pub(crate) fn same_fact(cx: &Ctx, fact: (&Value, Named), goal: &Value) -> Result<bool> {
    let same = read_fact(cx, fact, Against::Goal, |cx| {
        Ok(conv(&cx.g(), cx.level(), fact.0, goal)?)
    })?;
    Ok(same == Some(true))
}

/// `tactic`, whose failure names the facts it left out.
pub(crate) fn telling<'e, T>(
    cx: &mut Ctx<'e>,
    tactic: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
) -> Result<T> {
    let unread = &cx.e.decl.further.unread;
    let around = unread.names.take();
    let result = tactic(cx);
    let names = unread.names.replace(around);
    match result {
        Err(e) if !names.is_empty() && !crate::undo::fatal(&e) => Err(e.with_note(format!(
            "not used, since it is too large to compute: {}",
            names.join(", ")
        ))),
        result => result,
    }
}
