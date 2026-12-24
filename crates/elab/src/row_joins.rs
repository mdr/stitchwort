//! The items of a list, or the arms of an `if` or a `match`, that are
//! functions differing only in the abilities they perform, where no type is
//! written: the type of the whole has the abilities of all of them, and
//! each is converted to it, as a named function is where a wider type is
//! written (`effects::coerce`; SW-8109, docs/syntax.md, "Lists").
//!
//! The items are checked in order, against a type the first one gives, so
//! `[wide, narrow]` checks as it is and `[narrow, wide]` fails at `wide`.
//! That failure is noted here with the type both fit ([`note`]). A body
//! that fails, after every other way it is tried, and that noted one is
//! checked once more (`Elaborator::rows_joined`), with [`Joins::on`]: a
//! list, `if` or `match` whose item fails so is then checked again against
//! the type both fit, until no item widens it ([`check_joining`]). So a
//! body that checked without this has the terms it had.
//!
//! In the second check such a failure goes straight to its literal, past
//! every retry in between ([`Kind::ItemsJoin`]), so that literals inside
//! `match`es inside literals cost one more pass each. What was found for a
//! literal is kept by its place, so checking it again inside another that is
//! checked again starts from there: each literal is widened at most once per
//! ability in the body, however they nest.
//!
//! Two functions are joined where their parameters' types and their
//! results are equal and no unknown is left in either. A row inside a
//! parameter's or the result's type isn't: `coerce` can't convert there.
//! Nor is one inside a record or a pair. The same ability at two types
//! (`State Nat`, `State Text`), two row variables, or a row whose
//! divergence isn't settled have no row both fit.

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, conv, force};
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::check::{Ctx, Result, quote_folded};
use crate::effects::{self, Row};

/// What a body's check keeps for this module.
#[derive(Default)]
pub(crate) struct Joins {
    /// Whether the body is being checked again for a clash it noted.
    pub(crate) on: bool,
    /// Whether a literal met a clash whose types a wider one joins.
    pub(crate) wanted: bool,
    clash: Option<Clash>,
    /// The type found for the literal at a place, with the number of
    /// variables in scope there.
    found: Vec<(Span, usize, Term)>,
    /// In the second check, the types of the literals being checked, the
    /// innermost last, each with the variables in scope at the literal.
    open: Vec<(usize, Value)>,
}

impl Joins {
    /// For the second check of a body.
    pub(crate) fn again() -> Joins {
        Joins {
            on: true,
            ..Default::default()
        }
    }

    pub(crate) fn is_unused(&self) -> bool {
        !self.on
            && !self.wanted
            && self.clash.is_none()
            && self.found.is_empty()
            && self.open.is_empty()
    }
}

/// Two function types, met where one of them was expected, with the type
/// that joins them if they differ in their rows only; terms with `level`
/// variables in scope.
struct Clash {
    level: usize,
    expected: Term,
    joined: Option<Term>,
}

/// What gets its type from its first item, for the message.
#[derive(Clone, Copy)]
pub(crate) enum Whole {
    List,
    If,
    /// The error says it another way, or it isn't one literal.
    Other,
}

/// Notes that a term of type `found` was refused where `expected` was, if
/// both are functions. An error, in the second check, if a literal around
/// it is to be checked again for it.
pub(crate) fn note(cx: &Ctx, expected: &Value, found: &Value) -> Result<()> {
    // A spread's list, `[f, ..fs]`: the items' types are what differs, but
    // the list isn't converted, so only its own type will do.
    let g = cx.g();
    if let (Value::Data(d, a), Value::Data(d_b, b)) =
        (force(&g, expected.clone())?, force(&g, found.clone())?)
        && d == d_b
        && g.env.registry().data(Builtin::List) == Some(d)
    {
        return note_items(cx, &a[0], &b[0], true);
    }
    note_items(cx, expected, found, false)
}

/// [`note`] for an item's type; `as_found` if only `found` itself will do.
fn note_items(cx: &Ctx, expected: &Value, found: &Value, as_found: bool) -> Result<()> {
    // With counters of its own: running out here leaves the declaration's
    // budget, and so its errors, as they were.
    let joined =
        (cx.g().machine.budget).aside(crate::assume::side_limits(), || join(cx, expected, found));
    let Ok(Some(joined)) = joined else {
        return Ok(());
    };
    let joined = match joined.filter(|joined| !mentions_unknown(joined)) {
        Some(joined) if as_found && !cx.conv_now(&cx.eval(&joined)?, found)? => None,
        joined => joined,
    };
    let wanted = match &joined {
        Some(joined) => wanted_around(cx, expected, joined)?,
        None => false,
    };
    let expected = quote_folded(&cx.g(), cx.level(), expected)?;
    cx.e.decl.row_joins.borrow_mut().clash = Some(Clash {
        level: cx.level(),
        expected,
        joined,
    });
    if wanted {
        return Err(cx
            .error(
                "E-INTERNAL",
                "an item needs a wider type than the items before it",
                "here",
            )
            .with_kind(Kind::ItemsJoin));
    }
    Ok(())
}

/// Whether a literal being checked, in the second check, has items of the
/// type `expected`, and `joined` can be written where it stands.
fn wanted_around(cx: &Ctx, expected: &Value, joined: &Term) -> Result<bool> {
    let open = cx.e.decl.row_joins.borrow().open.clone();
    let g = cx.g();
    for (level, ty) in open.iter().rev() {
        if matches!(force(&g, ty.clone())?, Value::Pi(..))
            && cx.level() >= *level
            && cx.conv_now(ty, expected)?
            && joined.drop_vars(&g, 0, cx.level() - level)?.is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn mentions_unknown(term: &Term) -> bool {
    term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// `None` unless `a` and `b` are functions; then, if they have the same
/// parameters and the same result, the type with the abilities of both.
/// `Some(None)` if there is none, or none wider than `a`.
fn join(cx: &Ctx, a: &Value, b: &Value) -> Result<Option<Option<Term>>> {
    let g = cx.g();
    let mut level = cx.level();
    let (mut a, mut b) = (force(&g, a.clone())?, force(&g, b.clone())?);
    let mut binders = Vec::new();
    while let (
        Value::Pi(name, Icit::Explicit, dom, cod, mark),
        Value::Pi(_, Icit::Explicit, dom_b, cod_b, mark_b),
    ) = (&a, &b)
    {
        if !conv(&g, level, dom, dom_b)? {
            return Ok(Some(None));
        }
        binders.push((name.clone(), quote_folded(&g, level, dom)?, *mark));
        let next = (
            force(&g, cod.open(&g, level, mark)?)?,
            force(&g, cod_b.open(&g, level, mark_b)?)?,
        );
        (a, b) = next;
        level += 1;
    }
    let (row_a, row_b) = (
        effects::comp_parts_at(cx, level, &a)?,
        effects::comp_parts_at(cx, level, &b)?,
    );
    if binders.is_empty() {
        return Ok(None);
    }
    if row_a.is_none() && row_b.is_none() {
        return Ok(Some(None));
    }
    let (row_a, result) = row_a.unwrap_or_else(|| (Row::empty(), a));
    let (row_b, result_b) = row_b.unwrap_or_else(|| (Row::empty(), b));
    if !conv(&g, level, &result, &result_b)? {
        return Ok(Some(None));
    }
    let Some(row) = effects::row_of_both(cx, level, &row_a, &row_b)? else {
        return Ok(Some(None));
    };
    let mut ty = quote_folded(&g, level, &effects::comp_type(cx, &row, result)?)?;
    for (name, dom, mark) in binders.into_iter().rev() {
        ty = Term::Pi(name, Icit::Explicit, dom.into(), ty.into(), mark);
    }
    Ok(Some(Some(ty)))
}

/// Whether nothing has said what the type `ty` is yet.
pub(crate) fn is_open(cx: &Ctx, ty: &Value) -> Result<bool> {
    let ty = force(&cx.g(), ty.clone())?;
    Ok(matches!(ty, Value::Neutral(Head::Meta(_), _)))
}

/// Gives the unknown type `open` of a literal's items the type `ty`: others
/// may wait for it (the `A` of `List.length` in `List.length [f, g]`).
fn settle(cx: &mut Ctx, open: &Value, ty: &Value) -> Result<()> {
    if cx.unify(open, ty)? {
        Ok(())
    } else {
        Err(cx.mismatch(open, ty))
    }
}

/// Checks the literal at `span`, a list, an `if` or a `match` of which no
/// type is expected, by `check` against `open`, an unknown its first item
/// settles. The type of its items is the answer's second part.
pub(crate) fn check_joining<T>(
    cx: &mut Ctx,
    span: Span,
    whole: Whole,
    open: Value,
    mut check: impl FnMut(&mut Ctx, &Value) -> Result<T>,
) -> Result<(T, Value)> {
    let level = cx.level();
    let on = cx.e.decl.row_joins.borrow().on;
    let mut ty = open.clone();
    let mut widened = false;
    if on {
        let known = (cx.e.decl.row_joins.borrow().found.iter())
            .find(|(at, l, _)| (*at, *l) == (span, level))
            .map(|(_, _, known)| known.clone());
        if let Some(known) = known {
            ty = cx.eval(&known)?;
            widened = true;
        }
    }
    loop {
        let snapshot = on.then(|| crate::undo::Snapshot::take(cx));
        if widened {
            settle(cx, &open, &ty)?;
        }
        {
            let mut joins = cx.e.decl.row_joins.borrow_mut();
            joins.clash = None;
            if on {
                joins.open.push((level, ty.clone()));
            }
        }
        let result = check(cx, &ty);
        if on {
            cx.e.decl.row_joins.borrow_mut().open.pop();
        }
        let error = match result {
            Ok(term) => return Ok((term, ty)),
            Err(error) => error,
        };
        if error.kind != Kind::ItemsJoin && crate::undo::fatal(&error) {
            return Err(error);
        }
        // The clash stays for a literal around this one, if it isn't its.
        let Some(joined) = clash_here(cx, &ty)? else {
            return Err(error);
        };
        let Some(joined) = joined else {
            return Err(first_item_note(cx, whole, error, &ty));
        };
        let Some(snapshot) = snapshot else {
            cx.e.decl.row_joins.borrow_mut().wanted = true;
            return Err(error);
        };
        snapshot.restore(cx);
        ty = cx.eval(&joined)?;
        widened = true;
        if crate::retries::tracing() {
            eprintln!(
                "  row_joins: at {} the items are given the type `{}`",
                crate::retries::place(Some(span)),
                cx.show(&ty),
            );
        }
        let mut joins = cx.e.decl.row_joins.borrow_mut();
        joins.found.retain(|(at, l, _)| (*at, *l) != (span, level));
        joins.found.push((span, level, joined));
    }
}

/// If the clash noted last was met by an item of the literal whose items
/// have the type `ty`: the type that joins the two, in the literal's scope.
fn clash_here(cx: &Ctx, ty: &Value) -> Result<Option<Option<Term>>> {
    let joins = cx.e.decl.row_joins.borrow();
    let Some(clash) = &joins.clash else {
        return Ok(None);
    };
    let g = cx.g();
    let Some(inner) = clash.level.checked_sub(cx.level()) else {
        return Ok(None);
    };
    // An item's own variables (an arm's) aren't in the literal's scope.
    let Some(expected) = clash.expected.drop_vars(&g, 0, inner)? else {
        return Ok(None);
    };
    if !matches!(force(&g, ty.clone())?, Value::Pi(..)) || !cx.conv_now(ty, &cx.eval(&expected)?)? {
        return Ok(None);
    }
    Ok(Some(match &clash.joined {
        Some(joined) => joined.drop_vars(&g, 0, inner)?,
        None => None,
    }))
}

fn first_item_note(cx: &Ctx, whole: Whole, error: Diagnostic, ty: &Value) -> Diagnostic {
    let (what, first, example) = match whole {
        Whole::List => (
            "list",
            "its first item gives the type of them all",
            "`let fs: List (…) := […]`",
        ),
        Whole::If => (
            "`if`",
            "its first branch gives the type of both",
            "`let f: … := if …`",
        ),
        Whole::Other => return error,
    };
    error.with_note(format!(
        "no type is written for this {what}, so {first}: `{}`. To give it another, write the \
         type, as in {example}",
        cx.show(ty)
    ))
}
