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
//! A record literal or a constructor given its arguments, of a type with a
//! row parameter (`type Host (r: Effect.Effects) = { now: () → {r} Nat, … }`)
//! that nothing has said, is the same case ([`check_fields`], SW-7737): the
//! first field that is a function says what `r` is, and a later one with
//! another ability clashes. It differs in what is joined, which is the
//! parameter and not a field's whole type, since the fields' types differ;
//! so a clash also notes the two rows, and the parameter gets the abilities
//! the second has and the first lacks. The clash may be deeper than a
//! field's own value (a list of functions there, or a record inside the
//! record): the parameter is the one whose abilities are all in the row
//! that was too narrow.
//!
//! The rows are noted too where a lambda's body performs what the row
//! expected of it lacks ([`note_row`]), so a lambda after a function with
//! fewer abilities is joined as another function is (SW-8194).
//!
//! A call's row has the same trouble with a named function (SW-8721): in
//! `Emit.forEach IO.printError (() => work ())` the name says that the `e` of
//! `forEach` is `{IO}`, and a `work` that also fails is refused, though
//! `line => IO.printError line` leaves `e` open for it. So where a row is
//! refused after such a name ([`named_first`]), the second check takes each
//! such name as that lambda ([`as_lambda`]). If that doesn't check either, the
//! first error is the answer.
//!
//! An item may be a call that is refused for a row inside it: in `[f, after
//! f g]` the first `f` gives the list the row of `after`, and `g` clashes
//! with it. Or the item's own row may still be open, as a call's is whose
//! arguments are lambdas. Either could be a clash that has nothing to do with
//! the literal, so it is only acted on ([`Joins::loose`], SW-9208) in a check
//! of its own, after the others have failed. If that fails too, the error is
//! what it was.
//!
//! Two functions are joined where their parameters' types and their
//! results are equal and no unknown is left in either. A row inside a
//! parameter's or the result's type isn't: `coerce` can't convert there.
//! Nor are the types of two records or pairs in a list. The same ability at
//! two types (`State Nat`, `State Text`), two row variables, or a row whose
//! divergence isn't settled have no row both fit.

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, conv, eval, force};
use stitchwort_core::{DataId, Icit, Name, ProofMark, Term, Value};
use stitchwort_syntax::ast::{self, Expr};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::check::{Ctx, Result, quote_folded};
use crate::effects::{self, Row};

/// What a body's check keeps for this module.
#[derive(Clone, Default)]
pub(crate) struct Joins {
    /// Whether the body is being checked again for a clash it noted.
    pub(crate) on: bool,
    /// Whether a literal met a clash whose types a wider one joins.
    pub(crate) wanted: bool,
    /// Whether the body is being checked again for a clash that a literal
    /// may only have to do with ([`Clash::loosened`]).
    loose: bool,
    /// Whether a literal met one.
    loosely_wanted: bool,
    clash: Option<Clash>,
    /// What was found for the unknowns of the literal at a place (`None`
    /// for one with nothing found), with the number of variables in scope
    /// there.
    found: Vec<(Span, usize, Vec<Option<Found>>)>,
    /// The literals being checked, the innermost last, each with the
    /// variables in scope at the literal.
    open: Vec<(usize, Open)>,
    /// Whether what fails now is a conversion being tried, not a clash.
    converting: bool,
    names: Names,
}

/// How a body's check takes a named function that says what a call's row is
/// before the arguments after it.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Names {
    /// As it is; the body has none so far.
    #[default]
    None,
    /// As it is; the body has one.
    Some,
    /// As it is, and a row was refused after one.
    Refused,
    /// As a lambda.
    Lambdas,
}

impl Joins {
    /// Whether the body, which failed, is to be checked again.
    pub(crate) fn again_wanted(&self) -> bool {
        self.wanted || self.names == Names::Refused
    }

    /// For the second check of a body whose first noted `self`.
    pub(crate) fn again(&self) -> Joins {
        Joins {
            on: self.wanted,
            names: if self.names == Names::Refused {
                Names::Lambdas
            } else {
                Names::None
            },
            ..Default::default()
        }
    }

    /// For the check of a body that `self`, noted in its first check, didn't
    /// help, if there is one more to make; `tried` is what the last one noted.
    pub(crate) fn again_loosely(&self, tried: &Joins) -> Option<Joins> {
        (self.loosely_wanted || tried.loosely_wanted).then(|| Joins {
            on: true,
            loose: true,
            ..self.again()
        })
    }

    /// Notes that a row was refused, which a named function before it may have
    /// made too narrow.
    fn row_refused(&mut self) {
        if self.names == Names::Some && !self.converting {
            self.names = Names::Refused;
        }
    }

    pub(crate) fn is_unused(&self) -> bool {
        !self.on
            && !self.wanted
            && !self.loose
            && !self.loosely_wanted
            && !self.converting
            && self.names == Names::None
            && self.clash.is_none()
            && self.found.is_empty()
            && self.open.is_empty()
    }
}

/// A term refused for its type or its abilities; terms with `level`
/// variables in scope.
#[derive(Clone)]
struct Clash {
    level: usize,
    /// Where the error is.
    span: Span,
    types: Option<Types>,
    rows: Option<Rows>,
    /// The joined type and the rows with what is still open in the row found
    /// taken as nothing, if that leaves something to join.
    closed: Option<(Term, Option<Rows>)>,
    /// Whether a literal's note already says why it couldn't take this.
    told: bool,
}

impl Clash {
    /// Other readings of the clash, tried where the literal can't take it as
    /// it is: with the row found closed, and as a row refused somewhere in an
    /// item, whatever the types there.
    fn loosened(&self) -> impl Iterator<Item = Clash> {
        let closed = self.closed.as_ref().map(|(joined, rows)| Clash {
            types: self.types.as_ref().map(|types| Types {
                expected: types.expected.clone(),
                joined: Some(joined.clone()),
            }),
            rows: rows.clone(),
            ..self.clone()
        });
        let inside = Clash {
            types: None,
            ..closed.as_ref().unwrap_or(self).clone()
        };
        closed.into_iter().chain([inside])
    }
}

/// Two function types, met where one of them was expected, with the type
/// that joins them if they differ in their rows only.
#[derive(Clone)]
struct Types {
    expected: Term,
    joined: Option<Term>,
}

/// The row that was expected, and the abilities that what was found has
/// besides, if one row can hold both.
#[derive(Clone)]
struct Rows {
    held: Term,
    more: Option<Found>,
}

/// A row, or a function type with a row, that can be read after the check
/// that found it is undone.
#[derive(Clone)]
struct Found {
    /// Without `unsaid`.
    term: Term,
    /// The abilities it has besides whose arguments nothing had said (the
    /// `t` of `Emit t`): they are unknowns, new each time it is read.
    unsaid: Vec<usize>,
}

/// What a literal's items or fields are checked against.
#[derive(Clone)]
enum Open {
    /// The type of the items of a list, an `if` or a `match`.
    Items(Value),
    /// The row parameters of a record or another data type.
    Fields(Fields),
}

#[derive(Clone)]
struct Fields {
    data: DataId,
    ctor: usize,
    /// The field being checked.
    field: usize,
    params: Vec<RowParam>,
}

/// A parameter of a data type that is a row.
#[derive(Clone)]
struct RowParam {
    /// Which parameter of the type it is.
    index: usize,
    row: Value,
    /// Whether nothing had said what it is before the fields.
    open: bool,
}

/// What a literal makes of a clash that is its own.
enum Taken {
    /// Its unknown of this number becomes this, in the literal's scope.
    Wider(usize, Found),
    Refused,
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
    let joined = (cx.g().machine.budget).aside(crate::assume::side_limits(), || {
        let joined = join(cx, expected, found, Tail::Kept)?;
        let closed = match &joined {
            Some((Some(joined), _)) if !as_found && mentions_unknown(joined) => {
                join(cx, expected, found, Tail::Closed)?
            }
            _ => None,
        };
        Result::Ok((joined, closed))
    });
    let Ok((Some((joined, rows)), closed)) = joined else {
        return Ok(());
    };
    let closed = closed.and_then(|(joined, rows)| {
        Some((joined.filter(|joined| !mentions_unknown(joined))?, rows))
    });
    if rows.is_some() {
        cx.e.decl.row_joins.borrow_mut().row_refused();
    }
    let joined = match joined.filter(|joined| !mentions_unknown(joined)) {
        Some(joined) if as_found && !cx.conv_now(&cx.eval(&joined)?, found)? => None,
        joined => joined,
    };
    let expected = quote_folded(&cx.g(), cx.level(), expected)?;
    set_clash(
        cx,
        Some(Types { expected, joined }),
        rows.filter(|_| !as_found),
        closed,
    )
}

/// Notes that a computation in the row `from` was refused in the row `to`,
/// inside a literal's item or field. An error, as [`note`]'s is.
pub(crate) fn note_row(cx: &Ctx, from: &Row, to: &Row) -> Result<()> {
    {
        let mut joins = cx.e.decl.row_joins.borrow_mut();
        if joins.converting {
            return Ok(());
        }
        if !to.labels.is_empty() {
            joins.row_refused();
        }
        if joins.open.is_empty() {
            return Ok(());
        }
    }
    let rows = (cx.g().machine.budget).aside(crate::assume::side_limits(), || {
        rows(cx, cx.level(), to, from)
    });
    match rows {
        Ok(Some(rows)) => set_clash(cx, None, Some(rows), None),
        _ => Ok(()),
    }
}

/// Notes that `value`, a named function, is given where a call's row isn't
/// known yet and a later argument's type has it. In the second check of a
/// body refused for that, the lambda to check in its place.
pub(crate) fn named_first(cx: &Ctx, value: &Expr, dom: &Value) -> Result<Option<Expr>> {
    {
        let mut joins = cx.e.decl.row_joins.borrow_mut();
        if joins.names == Names::None {
            joins.names = Names::Some;
        }
        if joins.names != Names::Lambdas {
            return Ok(None);
        }
    }
    let g = cx.g();
    let mut ty = force(&g, dom.clone())?;
    let mut level = cx.level();
    let mut params = 0;
    while let Value::Pi(_, Icit::Explicit, _, cod, mark) = &ty {
        let next = force(&g, cod.open(&g, level, mark)?)?;
        ty = next;
        level += 1;
        params += 1;
    }
    Ok(Some(as_lambda(value, params)))
}

/// `x y => value x y`, with names that no program has.
fn as_lambda(value: &Expr, params: usize) -> Expr {
    let span = value.span();
    let names: Vec<ast::Name> = (0..params)
        .map(|i| ast::Name {
            text: format!("%{i}"),
            span,
        })
        .collect();
    let body = names.iter().fold(value.clone(), |f, x| {
        Expr::App(Box::new(f), Box::new(Expr::Var(x.clone())))
    });
    Expr::Lam(names, Box::new(body), span)
}

/// Runs `convert`, which tries to make a term fit and may fail with nothing
/// wrong: what it refuses is no clash.
pub(crate) fn converting<T>(cx: &mut Ctx, convert: impl FnOnce(&mut Ctx) -> T) -> T {
    let around = std::mem::replace(&mut cx.e.decl.row_joins.borrow_mut().converting, true);
    let result = convert(cx);
    cx.e.decl.row_joins.borrow_mut().converting = around;
    result
}

fn set_clash(
    cx: &Ctx,
    types: Option<Types>,
    rows: Option<Rows>,
    closed: Option<(Term, Option<Rows>)>,
) -> Result<()> {
    let clash = Clash {
        level: cx.level(),
        span: cx.span,
        types,
        rows,
        closed,
        told: false,
    };
    let wanted = wanted_around(cx, &clash)?;
    cx.e.decl.row_joins.borrow_mut().clash = Some(clash);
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

/// Whether a literal being checked, in the second check, is to be checked
/// again for `clash`.
fn wanted_around(cx: &Ctx, clash: &Clash) -> Result<bool> {
    if !cx.e.decl.row_joins.borrow().on {
        return Ok(false);
    }
    let (open, loose) = {
        let joins = cx.e.decl.row_joins.borrow();
        (joins.open.clone(), joins.loose)
    };
    for (level, open) in open.iter().rev() {
        let taken = if loose {
            take_loosely(cx, *level, open, clash)?
        } else {
            take(cx, *level, open, clash)?
        };
        if matches!(taken, Some(Taken::Wider(..))) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What the literal `open`, with `level` variables in scope, makes of
/// `clash`; `None` if it isn't the literal's.
fn take(cx: &Ctx, level: usize, open: &Open, clash: &Clash) -> Result<Option<Taken>> {
    let Some(inner) = clash.level.checked_sub(level) else {
        return Ok(None);
    };
    match open {
        Open::Items(ty) => take_item(cx, level, ty, clash, inner),
        Open::Fields(fields) => take_field(cx, level, fields, clash, inner),
    }
}

/// [`take`], or what the literal makes of the clash [loosened](Clash::loosened)
/// where that is a wider type and `take`'s answer isn't.
fn take_loosely(cx: &Ctx, level: usize, open: &Open, clash: &Clash) -> Result<Option<Taken>> {
    let taken = take(cx, level, open, clash)?;
    if matches!(taken, Some(Taken::Wider(..))) {
        return Ok(taken);
    }
    for loosened in clash.loosened() {
        let wider = take(cx, level, open, &loosened)?;
        if matches!(wider, Some(Taken::Wider(..))) {
            return Ok(wider);
        }
    }
    Ok(taken)
}

/// `term`, from under `inner` variables more than the literal has, in the
/// literal's scope, if it mentions none of them (an arm's variables, say).
fn outward(cx: &Ctx, level: usize, term: &Term, inner: usize) -> Result<Option<Value>> {
    let g = cx.g();
    let Some(term) = term.drop_vars(&g, 0, inner)? else {
        return Ok(None);
    };
    Ok(Some(eval(&g, &cx.env[..level], &term)?))
}

fn take_item(
    cx: &Ctx,
    level: usize,
    ty: &Value,
    clash: &Clash,
    inner: usize,
) -> Result<Option<Taken>> {
    let g = cx.g();
    if !matches!(force(&g, ty.clone())?, Value::Pi(..)) {
        return Ok(None);
    }
    if let Some(types) = &clash.types {
        let Some(expected) = outward(cx, level, &types.expected, inner)? else {
            return Ok(None);
        };
        if !cx.conv_now(ty, &expected)? {
            return Ok(None);
        }
        let joined = match &types.joined {
            Some(joined) => joined.drop_vars(&g, 0, inner)?,
            None => None,
        };
        return Ok(Some(match joined {
            Some(term) => Taken::Wider(
                0,
                Found {
                    term,
                    unsaid: Vec::new(),
                },
            ),
            None => Taken::Refused,
        }));
    }
    // A lambda's body: the row refused must be the item's own.
    let Some((held, Some(more))) = rows_outward(cx, level, clash, inner)? else {
        return Ok(None);
    };
    let (binders, row, result) = parts(cx, level, ty)?;
    let deep = level + binders.len();
    let row = row.unwrap_or_else(Row::empty);
    if !effects::row_within(cx, deep, &row, &held)? || !effects::row_within(cx, deep, &held, &row)?
    {
        return Ok(None);
    }
    let (row, unsaid) = more.onto(cx, deep, &row)?;
    let term = function(cx, deep, binders, &row, result)?;
    if mentions_unknown(&term) {
        return Ok(None);
    }
    Ok(Some(Taken::Wider(0, Found { term, unsaid })))
}

fn take_field(
    cx: &Ctx,
    level: usize,
    fields: &Fields,
    clash: &Clash,
    inner: usize,
) -> Result<Option<Taken>> {
    let Some((held, more)) = rows_outward(cx, level, clash, inner)? else {
        return Ok(None);
    };
    let Some((at, row)) = fields.param_within(cx, level, &held)? else {
        return Ok(None);
    };
    if !fields.params[at].open {
        return Ok(Some(Taken::Refused));
    }
    Ok(Some(match more {
        Some(more) => {
            let (row, unsaid) = more.onto(cx, level, &row)?;
            let row = effects::row_value(cx, &row)?;
            let term = quote_folded(&cx.g(), level, &row)?;
            Taken::Wider(at, Found { term, unsaid })
        }
        None => Taken::Refused,
    }))
}

/// The rows of `clash` in the literal's scope: the one expected, and what
/// it lacks if one row holds both.
fn rows_outward(
    cx: &Ctx,
    level: usize,
    clash: &Clash,
    inner: usize,
) -> Result<Option<(Row, Option<More>)>> {
    let Some(rows) = &clash.rows else {
        return Ok(None);
    };
    let row = |term: &Term| -> Result<Option<Row>> {
        match outward(cx, level, term, inner)? {
            Some(row) => effects::decode_row_value(cx, &row),
            None => Ok(None),
        }
    };
    let Some(held) = row(&rows.held)? else {
        return Ok(None);
    };
    let more = match &rows.more {
        Some(more) => row(&more.term)?.map(|row| More {
            row,
            unsaid: more.unsaid.clone(),
        }),
        None => None,
    };
    Ok(Some((held, more)))
}

/// What a row lacks: a row with no ability of it, and the abilities whose
/// arguments nothing has said.
struct More {
    row: Row,
    unsaid: Vec<usize>,
}

impl More {
    /// `row`, all of which is in the row that lacked this, with this too: as
    /// far as it is said, and the abilities that aren't.
    fn onto(&self, cx: &Ctx, level: usize, row: &Row) -> Result<(Row, Vec<usize>)> {
        let (row, mut unsaid) = said(cx, level, row.clone())?;
        unsaid.extend(&self.unsaid);
        Ok((effects::with_row(cx, &row, &self.row), unsaid))
    }

    /// The abilities as a message writes them.
    fn shown(&self, cx: &Ctx) -> Result<String> {
        let row = effects::with_abilities(cx, &self.row, &self.unsaid)?;
        Ok(effects::show_row(cx, &row))
    }
}

impl Fields {
    /// The row parameter that `held`, the row a function in the field being
    /// checked may perform, has its abilities from, with that row.
    fn param_within(&self, cx: &Ctx, level: usize, held: &Row) -> Result<Option<(usize, Row)>> {
        let g = cx.g();
        let data = g.data(self.data);
        let last = self.field + data.params().len() - 1;
        let mut ty = &data.ctors()[self.ctor].fields[self.field].1;
        let mut binders = 0;
        // Of a function field the result's row is the one its value
        // performs; the parameter may also be only in its parameters' types.
        let whole = ty;
        while let Term::Pi(_, _, _, cod, _) = ty.strip_loc() {
            ty = cod;
            binders += 1;
        }
        for (ty, binders) in [(ty, binders), (whole, 0)] {
            for (at, param) in self.params.iter().enumerate() {
                if !ty.mentions(last - param.index + binders) {
                    continue;
                }
                let Some(row) = effects::decode_row_value(cx, &param.row)? else {
                    continue;
                };
                let unknown = match &row.tail {
                    Some(tail) => is_open(cx, tail)?,
                    None => false,
                };
                if !unknown && effects::row_within(cx, level, &row, held)? {
                    return Ok(Some((at, row)));
                }
            }
        }
        Ok(None)
    }
}

fn mentions_unknown(term: &Term) -> bool {
    term.subterms().any(|(t, _)| matches!(t, Term::Meta(_)))
}

/// The row `held` and what `found` has besides, in `cx`'s scope, both rows
/// read with `level` variables in scope. `None` if they can't be written
/// there, or if what `found` has is `Partial`, which no row value says.
fn rows(cx: &Ctx, level: usize, held: &Row, found: &Row) -> Result<Option<Rows>> {
    if (found.partial && !held.partial) || held.div.is_some() || found.div.is_some() {
        return Ok(None);
    }
    let abilities = |row: &Row| Row {
        partial: false,
        ..row.clone()
    };
    let (held, found) = (abilities(held), abilities(found));
    if held.has_recursion() || found.has_recursion() {
        return Ok(None);
    }
    let term = |row: &Row| -> Result<Option<Term>> {
        let term = quote_folded(&cx.g(), level, &effects::row_value(cx, row)?)?;
        Ok(term.drop_vars(&cx.g(), 0, level - cx.level())?)
    };
    let Some(held_term) = term(&held)? else {
        return Ok(None);
    };
    let more = match effects::row_of_both(cx, level, &held, &found)? {
        Some(_) => {
            let (row, unsaid) = said(cx, level, found.besides(&held))?;
            term(&row)?
                .filter(|term| !mentions_unknown(term))
                .map(|term| Found { term, unsaid })
        }
        None => None,
    };
    Ok(Some(Rows {
        held: held_term,
        more,
    }))
}

/// `row`, read with `level` variables in scope, without the abilities whose
/// arguments mention an unknown, and those.
fn said(cx: &Ctx, level: usize, mut row: Row) -> Result<(Row, Vec<usize>)> {
    let mut unsaid = Vec::new();
    for label in std::mem::take(&mut row.labels) {
        let mut known = true;
        for arg in &label.args {
            known &= !mentions_unknown(&quote_folded(&cx.g(), level, arg)?);
        }
        if known {
            row.labels.push(label);
        } else {
            unsaid.push(label.ability);
        }
    }
    Ok((row, unsaid))
}

/// What `found` says for an unknown of `open`, in the literal's scope.
fn read(cx: &Ctx, open: &Open, found: &Found) -> Result<Value> {
    let value = cx.eval(&found.term)?;
    if found.unsaid.is_empty() {
        return Ok(value);
    }
    let level = cx.level();
    match open {
        Open::Items(_) => {
            let (binders, row, result) = parts(cx, level, &value)?;
            let row = row.unwrap_or_else(Row::empty);
            let row = effects::with_abilities(cx, &row, &found.unsaid)?;
            let deep = level + binders.len();
            cx.eval(&function(cx, deep, binders, &row, result)?)
        }
        Open::Fields(_) => {
            let row = effects::decode_row_value(cx, &value)?.unwrap_or_else(Row::empty);
            effects::row_value(cx, &effects::with_abilities(cx, &row, &found.unsaid)?)
        }
    }
}

type Binders = Vec<(Name, Term, ProofMark)>;

/// The parameters of the function type `ty`, read with `level` variables in
/// scope, then its result's row, if it is a computation, and the result.
fn parts(cx: &Ctx, mut level: usize, ty: &Value) -> Result<(Binders, Option<Row>, Value)> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    let mut binders = Vec::new();
    while let Value::Pi(name, Icit::Explicit, dom, cod, mark) = &ty {
        binders.push((name.clone(), quote_folded(&g, level, dom)?, *mark));
        let next = force(&g, cod.open(&g, level, mark)?)?;
        ty = next;
        level += 1;
    }
    Ok(match effects::comp_parts_at(cx, level, &ty)? {
        Some((row, result)) => (binders, Some(row), result),
        None => (binders, None, ty),
    })
}

/// The function type with these parameters and a computation of `result` in
/// `row`, read with `level` variables in scope, the parameters included.
fn function(cx: &Ctx, level: usize, binders: Binders, row: &Row, result: Value) -> Result<Term> {
    let mut ty = quote_folded(&cx.g(), level, &effects::comp_type(cx, row, result)?)?;
    for (name, dom, mark) in binders.into_iter().rev() {
        ty = Term::Pi(name, Icit::Explicit, dom.into(), ty.into(), mark);
    }
    Ok(ty)
}

/// What [`join`] makes of an unknown that ends the second row.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Tail {
    Kept,
    /// It stands for nothing.
    Closed,
}

/// `None` unless `a` and `b` are functions; then, if they have the same
/// parameters and the same result, the type with the abilities of both, if
/// there is one and it is wider than `a`, and their rows.
fn join(
    cx: &Ctx,
    a: &Value,
    b: &Value,
    tail: Tail,
) -> Result<Option<(Option<Term>, Option<Rows>)>> {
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
            return Ok(Some((None, None)));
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
        return Ok(Some((None, None)));
    }
    let (row_a, result) = row_a.unwrap_or_else(|| (Row::empty(), a));
    let (mut row_b, result_b) = row_b.unwrap_or_else(|| (Row::empty(), b));
    if tail == Tail::Closed
        && let Some(open) = &row_b.tail
        && is_open(cx, open)?
    {
        row_b.tail = None;
    }
    if !conv(&g, level, &result, &result_b)? {
        return Ok(Some((None, None)));
    }
    let rows = rows(cx, level, &row_a, &row_b)?;
    let Some(row) = effects::row_of_both(cx, level, &row_a, &row_b)? else {
        return Ok(Some((None, rows)));
    };
    Ok(Some((
        Some(function(cx, level, binders, &row, result)?),
        rows,
    )))
}

/// Whether nothing has said what the type or row `ty` is yet.
pub(crate) fn is_open(cx: &Ctx, ty: &Value) -> Result<bool> {
    let ty = force(&cx.g(), ty.clone())?;
    Ok(matches!(ty, Value::Neutral(Head::Meta(_), _)))
}

/// Gives the unknown `open` of a literal (its items' type, or a row) the
/// value `value`: others may wait for it (the `A` of `List.length` in
/// `List.length [f, g]`).
fn settle(cx: &mut Ctx, open: &Value, value: &Value) -> Result<()> {
    if cx.unify(open, value)? {
        Ok(())
    } else {
        Err(cx.mismatch(open, value))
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
    let mut items = Open::Items(open);
    let checked = check_open(
        cx,
        span,
        &mut items,
        |cx, open| match open {
            Open::Items(ty) => check(cx, ty),
            Open::Fields(_) => unreachable!("a list's items"),
        },
        |cx, error, open| match open {
            Open::Items(ty) => first_item_note(cx, whole, error, ty),
            Open::Fields(_) => error,
        },
    )?;
    let Open::Items(ty) = items else {
        unreachable!("a list's items");
    };
    Ok((checked, ty))
}

/// Says which field of a constructor is being checked ([`check_fields`]).
#[derive(Clone, Copy)]
pub(crate) struct FieldAt(Option<usize>);

impl FieldAt {
    pub(crate) fn field(self, cx: &Ctx, field: usize) {
        if let Some(at) = self.0
            && let Some((_, Open::Fields(fields))) =
                cx.e.decl.row_joins.borrow_mut().open.get_mut(at)
        {
            fields.field = field;
        }
    }
}

/// Checks the fields of constructor `ctor` of `data`, whose parameters are
/// `params`, by `check`, which says when it comes to each field. A row
/// among the parameters that nothing has said yet gets the abilities of all
/// the fields.
pub(crate) fn check_fields<T>(
    cx: &mut Ctx,
    (data, ctor): (DataId, usize),
    params: &[Value],
    mut check: impl FnMut(&mut Ctx, FieldAt) -> Result<T>,
) -> Result<T> {
    let rows = row_params(cx, data, params)?;
    if rows.is_empty() {
        return check(cx, FieldAt(None));
    }
    let mut fields = Open::Fields(Fields {
        data,
        ctor,
        field: 0,
        params: rows,
    });
    let span = cx.span;
    check_open(
        cx,
        span,
        &mut fields,
        |cx, _| {
            let at = cx.e.decl.row_joins.borrow().open.len() - 1;
            check(cx, FieldAt(Some(at)))
        },
        |cx, error, open| match open {
            Open::Fields(fields) => fields_note(cx, error, fields),
            Open::Items(_) => error,
        },
    )
}

/// The parameters of `data` that are rows, among `params`.
fn row_params(cx: &Ctx, data: DataId, params: &[Value]) -> Result<Vec<RowParam>> {
    let g = cx.g();
    let Some(effects) = g.env.registry().data(Builtin::Row) else {
        return Ok(Vec::new());
    };
    let mut rows = Vec::new();
    for (index, (_, ty)) in g.data(data).params().iter().enumerate() {
        if matches!(ty.strip_loc(), Term::Data(d, _) if *d == effects) {
            rows.push(RowParam {
                index,
                row: params[index].clone(),
                open: is_open(cx, &params[index])?,
            });
        }
    }
    Ok(rows)
}

impl Open {
    /// Its unknowns, in order.
    fn values(&self) -> Vec<Value> {
        match self {
            Open::Items(ty) => vec![ty.clone()],
            Open::Fields(fields) => fields.params.iter().map(|p| p.row.clone()).collect(),
        }
    }

    fn set(&mut self, at: usize, value: Value) {
        match self {
            Open::Items(ty) => *ty = value,
            Open::Fields(fields) => fields.params[at].row = value,
        }
    }
}

/// Checks the literal at `span` by `check` against `open`; in the second
/// check of the body, again with a wider `open` for each clash of its items
/// or fields that one joins. `refused` words the error at one that none does.
/// Out of line, as every record and constructor inside another has its
/// callers' frames on the stack.
#[inline(never)]
fn check_open<T>(
    cx: &mut Ctx,
    span: Span,
    open: &mut Open,
    mut check: impl FnMut(&mut Ctx, &Open) -> Result<T>,
    refused: impl Fn(&Ctx, Diagnostic, &Open) -> Diagnostic,
) -> Result<T> {
    let level = cx.level();
    let mark = cx.mark();
    let on = cx.e.decl.row_joins.borrow().on;
    let unknowns = open.values();
    let mut known: Vec<Option<Found>> = vec![None; unknowns.len()];
    if on
        && let Some((_, _, found)) = (cx.e.decl.row_joins.borrow().found.iter())
            .find(|(at, l, _)| (*at, *l) == (span, level))
    {
        known.clone_from(found);
    }
    // What a literal around this one has said since stands.
    for (at, value) in unknowns.iter().enumerate() {
        if known[at].is_some() && !is_open(cx, value)? {
            known[at] = None;
        }
    }
    loop {
        let snapshot = on.then(|| crate::undo::Snapshot::take(cx));
        for (at, found) in known.iter().enumerate() {
            if let Some(found) = found {
                let value = read(cx, open, found)?;
                settle(cx, &unknowns[at], &value)?;
                open.set(at, value);
            }
        }
        {
            let mut joins = cx.e.decl.row_joins.borrow_mut();
            joins.clash = None;
            joins.open.push((level, open.clone()));
        }
        let result = check(cx, open);
        if let Some((_, checked)) = cx.e.decl.row_joins.borrow_mut().open.pop() {
            *open = checked;
        }
        let error = match result {
            Ok(term) => return Ok(term),
            Err(error) => error,
        };
        if error.kind != Kind::ItemsJoin && crate::undo::fatal(&error) {
            return Err(error);
        }
        cx.reset(mark);
        // The clash stays for a literal around this one, if it isn't its.
        let clash = cx.e.decl.row_joins.borrow().clash.clone();
        let loose = cx.e.decl.row_joins.borrow().loose;
        let taken = match &clash {
            Some(clash) if loose => take_loosely(cx, level, open, clash)?,
            Some(clash) => take(cx, level, open, clash)?,
            None => None,
        };
        if !loose
            && !matches!(taken, Some(Taken::Wider(..)))
            && let Some(clash) = &clash
            && matches!(
                take_loosely(cx, level, open, clash)?,
                Some(Taken::Wider(..))
            )
        {
            cx.e.decl.row_joins.borrow_mut().loosely_wanted = true;
        }
        let (at, wider) = match taken {
            None => return Err(error),
            Some(Taken::Refused) => return Err(tell(cx, error, open, refused)),
            Some(Taken::Wider(at, wider)) => (at, wider),
        };
        let Some(snapshot) = snapshot else {
            cx.e.decl.row_joins.borrow_mut().wanted = true;
            return Err(error);
        };
        if crate::retries::tracing() {
            eprintln!(
                "  row_joins: at {} the {} `{}`",
                crate::retries::place(Some(span)),
                match open {
                    Open::Items(_) => "items are given the type",
                    Open::Fields(_) => "fields are given the row",
                },
                cx.show(&read(cx, open, &wider)?),
            );
        }
        snapshot.restore(cx);
        known[at] = Some(wider);
        let mut joins = cx.e.decl.row_joins.borrow_mut();
        joins.found.retain(|(at, l, _)| (*at, *l) != (span, level));
        joins.found.push((span, level, known.clone()));
    }
}

/// `error` with the note of `refused`, unless a literal inside this one has
/// given its own for the same clash. An [`Kind::ItemsJoin`] error is for a
/// literal around this one, which takes it.
fn tell(
    cx: &Ctx,
    error: Diagnostic,
    open: &Open,
    refused: impl Fn(&Ctx, Diagnostic, &Open) -> Diagnostic,
) -> Diagnostic {
    if error.kind == Kind::ItemsJoin {
        return error;
    }
    let first = match &mut cx.e.decl.row_joins.borrow_mut().clash {
        Some(clash) => {
            // A clash that was got past isn't what failed.
            let here = error.labels.iter().any(|label| label.span == clash.span);
            let first = !clash.told && (here || matches!(open, Open::Items(_)));
            clash.told |= first;
            first
        }
        None => false,
    };
    if first {
        refused(cx, error, open)
    } else {
        error
    }
}

/// Says which field has the abilities that its record's row parameter lacks.
fn fields_note(cx: &Ctx, error: Diagnostic, fields: &Fields) -> Diagnostic {
    fields_note_text(cx, fields)
        .ok()
        .flatten()
        .into_iter()
        .fold(error, Diagnostic::with_note)
}

fn fields_note_text(cx: &Ctx, fields: &Fields) -> Result<Option<String>> {
    let Some(clash) = cx.e.decl.row_joins.borrow().clash.clone() else {
        return Ok(None);
    };
    let level = cx.level();
    let Some((held, more)) = rows_outward(cx, level, &clash, clash.level - level)? else {
        return Ok(None);
    };
    let Some((at, row)) = fields.param_within(cx, level, &held)? else {
        return Ok(None);
    };
    let g = cx.g();
    let data = g.data(fields.data);
    let ctor = &data.ctors()[fields.ctor];
    let param = &fields.params[at];
    let (name, field) = (&data.params()[param.index].0, &ctor.fields[fields.field].0);
    let row_shown = effects::show_row(cx, &row);
    let ty = data.name();
    Ok(Some(match more {
        // A record bound by a `let` with no type has its row settled before
        // it is checked, as the empty one.
        Some(_) if row.is_empty() => {
            let blanks = vec!["_"; data.params().len()].join(" ");
            format!(
                "the abilities `{name}` of this `{ty}` are none (`{{}}`) here, and `{field}` \
                 performs some: if no type is written for it, write one that leaves `{name}` \
                 open, as in `let x: {ty} {blanks} := …`"
            )
        }
        Some(more) => {
            let more_shown = more.shown(cx)?;
            format!(
                "the abilities `{name}` of this `{ty}` are `{row_shown}`, from the type it must \
                 have here, and `{field}` also performs `{more_shown}`: handle that in \
                 `{field}`, or pass this `{ty}` straight to a function that takes one with any \
                 `{name}`, before the arguments that say what `{name}` is"
            )
        }
        None if param.open => format!(
            "nothing else says what the abilities `{name}` of this `{ty}` are, so its fields \
             do: those before `{field}` perform `{row_shown}`, and no row holds both those \
             and what `{field}` performs"
        ),
        None => return Ok(None),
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
