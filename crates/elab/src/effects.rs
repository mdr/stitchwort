//! Abilities, translated into the prelude's `Comp` trees
//! (docs/proposals/abilities.md).
//!
//! - An `ability` declaration becomes a data type of its operations, a
//!   function giving each operation's result type, and an eliminator that
//!   handlers use (see `Elaborator::ability`).
//! - A row `{A, B | e}` becomes a chain of `Plus`es of the abilities'
//!   operation types, in declaration order, ending in `NoOp` (closed) or in
//!   `rowOp e` for a row variable `e : Effects`. A function type `a -> {E} b` is
//!   `a -> Comp (ops of E) (results of E) b`, except for a bare row
//!   variable: `a -> {e} b` is `a -> CompIn e b`, which computes to `b` at the
//!   empty row and to a `Comp` at any other (design C of
//!   docs/proposals/effect-polymorphism.md). Code in a bare row is sequenced
//!   with `doneIn e` and `bindIn e`; `liftIn e` turns such a computation into
//!   a tree to move into a row with abilities, and `lowerIn e` turns a tree in
//!   the row `{e}` back.
//! - A row variable a signature uses only as a row's tail gets a divergence
//!   index `d` beside it, and `{e} b` is then `CompD d e b`: `CompIn e b` at
//!   `Total`, a `Delay` at `MayDiverge` (docs/proposals/partial-stage-3.md,
//!   D1213, D1214). So is `{A | e} b`, as `CompD d (Ops …) b`, which is the
//!   row's `Comp` at `Total` (docs/proposals/partial-handlers.md §4, D1255).
//!   Such a row is sequenced with `doneD`/`bindDv`; `liftD` moves a total
//!   computation into it, `delayD` moves it into a partial row and
//!   `translateD` into another row with the same index ([`lift`]); a handler
//!   whose output row has one is `foldCompD`. A body that needs `e` total is
//!   checked again with it (D1215, `Elaborator::retype_total`). A lambda in
//!   such a definition whose type isn't written works out an index of its own
//!   beside its row (`check::infer::inferred_row`).
//! - Code checked against `Comp` over a row is elaborated in *computation
//!   mode*: effectful arguments are run first, left to right, with `bind`; an
//!   operation call becomes a `Call` of the operation injected into the row;
//!   and a call to an effectful function whose row differs is moved into the
//!   current row with `translate` along a generated `SigMap`.
//! - `handle` becomes `foldComp`, with the clauses dispatched by the
//!   ability's eliminator and every other operation forwarded.
//!
//! Everything generated here is re-checked by the kernel.

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use stitchwort_core::partial::Primitive;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, Spine, apply, apply_icit, eval, force};
use stitchwort_core::{DataId, DefId, Icit, Name, ProofMark, Sort, Term, Value};
use stitchwort_syntax::ast;
use stitchwort_syntax::ast::{
    BinOp, Bracket, Clause, Expr, Mode, Name as AstName, NodeId, Pattern,
};

use stitchwort_syntax::{Diagnostic, Kind, PerformedAt, RefusedAbility, RowClash, Span};

use crate::Global;
use crate::bound_names::{self, Known, ReadType, Stands};
use crate::check::{
    Arg, Ctx, Result, builtin_data, builtin_def, check, check_if, check_type, infer, infer_head,
    insert,
};
use crate::let_facts::Twin;
use crate::rows::End;
use crate::rows::RowMeta;

pub(crate) mod refused_lambda;

/// An ability declared with `ability`.
pub struct AbilityInfo {
    pub name: String,
    /// One constructor per operation, holding its argument. It has the
    /// ability's parameters.
    pub op_data: DataId,
    /// `(params) -> Op params -> Type`: what each operation returns.
    pub res: DefId,
    /// `[params] -> [r : Type] -> clause₁ -> … -> (o : Op params) ->
    /// (res o -> r) -> r`, where clause i is `(x : Aᵢ) -> (Bᵢ -> r) -> r`.
    pub elim: DefId,
    /// Operation names, in constructor order.
    pub ops: Vec<String>,
    /// Where it sorts in a row. Rows list abilities in this order.
    pub order: RowOrder,
}

/// Where an ability sorts in a row, compared field by field in the order
/// written here: the abilities that only stop first, then the library's,
/// then by name. It is worked out once, where the ability is declared, and
/// kept with it in the check cache, so every reader of the declaration
/// gets the same order (docs/proposals/row-order-control-first.md).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RowOrder {
    /// Whether a handler can resume one of its operations. It can't when
    /// every operation's result is a type with no constructors (`Fail`,
    /// `Throw`, `Abort`): the library's rows name those before their tail
    /// (`{Throw ApiError, Fail | e}`), and with them first a row written out
    /// has them where such a row does.
    pub resumes: bool,
    /// Declared outside the library.
    pub outside_library: bool,
    /// The full logical name (`Std.IO`, `Main.Counter`, `Day05.Log`).
    pub path: String,
}

impl crate::Elaborator {
    /// The abilities that sort elsewhere among the others once `renamed` gives
    /// each its new full name: every renamed one's new name, with its old
    /// ([`crate::state::Options::row_names`]), or none if the order is kept. A
    /// row is a list for the kernel, so a name that moves an ability moves it in
    /// the terms and their hashes, though a row means the same in any order.
    pub fn reordered_by(&self, renamed: impl Fn(&str) -> String) -> BTreeMap<String, String> {
        let mut now: Vec<&RowOrder> = self.tables.abilities.iter().map(|a| &a.order).collect();
        now.sort();
        let then: Vec<RowOrder> = (now.iter())
            .map(|order| RowOrder {
                path: renamed(&order.path),
                ..(*order).clone()
            })
            .collect();
        if then.is_sorted() {
            return BTreeMap::new();
        }
        (then.into_iter().zip(now))
            .filter(|(new, old)| new.path != old.path)
            .map(|(new, old)| (new.path, old.path.clone()))
            .collect()
    }
}

/// A row: abilities (each at most once), then a tail, and whether it's
/// `Partial`, which isn't an ability but a mode: a computation in a partial
/// row is a `Delay` rather than a `Comp` (docs/proposals/partial.md §7.3.1).
#[derive(Clone)]
pub struct Row {
    pub labels: Vec<Label>,
    /// A row variable (a value of type `Effects`), or `None` for a closed row.
    pub tail: Option<Value>,
    pub partial: bool,
    /// For a row whose partiality is a divergence index `d` (a value of type
    /// `Divergence`: a variable, or an unknown): a computation in it is a
    /// `CompD d E a`, with `E` the row above as an `Effects`, which is
    /// `CompIn E a` once `d` is `Total` and a `Delay` once it's `MayDiverge`
    /// (docs/proposals/partial-stage-3.md §2.3). `partial` is then `false`.
    /// It comes from a bare `{e}` in a signature (D1214), and from the calls
    /// of a function with one.
    pub div: Option<Value>,
}

/// The `ability` of a label that's the private recursion signature of the
/// partial group being described (`Rec A`, answered with `RecRes B`; see
/// [`Recursion`]). It's always first in a description's row, and never
/// written in a type.
pub const REC: usize = usize::MAX;

/// While a partial recursive group's members are described: what their
/// requests are (docs/proposals/partial.md §7.3).
#[derive(Clone)]
pub struct Recursion {
    /// What each request is answered with, `B : A -> Type`, in terms of the
    /// group's fixed parameters (the first variables in scope).
    pub ans: Value,
    /// The group's request data type, to recognise it in types.
    pub req_data: DataId,
    /// How many fixed parameters the group has, `req_data`'s arguments.
    pub fixed: usize,
    /// The members' names, for messages.
    pub names: Vec<String>,
    /// The members' request functions, in the same order.
    pub requests: Vec<DefId>,
    /// Whether, since this was last cleared, a recursive call was given an
    /// argument's default, or was found where nothing can run it: what one
    /// that leaves an argument out comes to, with the defaults and without.
    pub may_leave_out: std::cell::Cell<bool>,
}

impl Recursion {
    /// The name of the member `id` is the request function of.
    pub fn member(&self, id: DefId) -> Option<&str> {
        let at = self.requests.iter().position(|r| *r == id)?;
        Some(&self.names[at])
    }

    /// The group's own requests, first in the row of a member's description.
    fn label(&self) -> Label {
        let fixed: Vec<Value> = (0..self.fixed).map(Value::var_unmarked).collect();
        Label {
            ability: REC,
            args: vec![Value::Data(self.req_data, fixed.into())],
        }
    }
}

#[derive(Clone)]
pub struct Label {
    pub ability: usize,
    pub args: Vec<Value>,
}

/// What the outermost computation around may perform, with what the handlers
/// inside it handle: that of the function's own row, or of the lambda's that
/// this is in ([`Ctx::row_around`]).
///
/// Code that may turn out to perform nothing is tried in the empty row first,
/// where each operation in it is refused. Such an error waits for the run
/// ([`Diagnostic::with_told_if_run`]) if the row around allows the operation,
/// and is one of the program's if it doesn't.
pub(crate) struct RowAround {
    abilities: Vec<usize>,
    tail: Option<Value>,
}

impl RowAround {
    pub(crate) fn of(row: &Row) -> Self {
        RowAround {
            abilities: row.labels.iter().map(|l| l.ability).collect(),
            tail: row.tail.clone(),
        }
    }

    pub(crate) fn with(&self, ability: usize) -> Self {
        let mut abilities = self.abilities.clone();
        abilities.push(ability);
        RowAround {
            abilities,
            tail: self.tail.clone(),
        }
    }

    /// All that [`Self::allows`] reads of the row around in `cx`: two that give
    /// the same mark the same errors.
    pub(crate) fn read(cx: &Ctx) -> Option<(Vec<usize>, bool)> {
        cx.row_around.as_ref().map(|row| {
            let RowAround { abilities, tail } = &**row;
            let mut abilities = abilities.clone();
            abilities.sort_unstable();
            let open = |tail: &Value| is_unknown(cx, tail).unwrap_or(true);
            (abilities, tail.as_ref().is_some_and(open))
        })
    }

    /// Whether `ability` is one of them, or may be: the row isn't worked out.
    fn allows(&self, cx: &Ctx, ability: usize) -> bool {
        self.abilities.contains(&ability)
            || (self.tail.as_ref()).is_some_and(|tail| is_unknown(cx, tail).unwrap_or(true))
    }

    /// Whether the ability that `e` refuses is allowed here ([`Self::allows`]).
    pub(crate) fn allows_refused(&self, cx: &Ctx, e: &Diagnostic) -> bool {
        let abilities = &cx.e.tables.abilities;
        e.refused_ability().is_some_and(|refused| {
            abilities.iter().enumerate().any(|(ability, info)| {
                info.order.path == refused.ability && self.allows(cx, ability)
            })
        })
    }
}

impl Row {
    pub fn empty() -> Row {
        Row {
            labels: Vec::new(),
            tail: None,
            partial: false,
            div: None,
        }
    }

    /// The bare row `{tail}`.
    fn bare(tail: Value) -> Row {
        Row {
            labels: Vec::new(),
            tail: Some(tail),
            partial: false,
            div: None,
        }
    }

    /// Whether it has abilities, and all it has are known.
    pub(crate) fn performs_known(&self) -> bool {
        !self.labels.is_empty() && self.tail.is_none() && self.div.is_none()
    }

    fn suffix(&self, from: usize) -> Row {
        Row {
            labels: self.labels[from..].to_vec(),
            tail: self.tail.clone(),
            partial: self.partial,
            div: None,
        }
    }

    /// Whether this is the empty row: no abilities, no row variable, and
    /// total. A computation in it can perform nothing, so it's run where it
    /// stands rather than sequenced (see [`in_place`]).
    pub fn is_empty(&self) -> bool {
        self.labels.is_empty() && self.tail.is_none() && !self.partial && self.div.is_none()
    }

    /// Whether this is a bare row variable `{e}`: no abilities, a tail, and
    /// not partial. A computation in it is a `CompIn e a` (or, with a
    /// divergence index, a `CompD d e a`), not a `Comp`.
    pub fn is_bare(&self) -> bool {
        self.labels.is_empty() && self.tail.is_some() && !self.partial
    }

    /// The same row without its divergence index: what it is once the index
    /// is `Total`.
    fn without_div(&self) -> Row {
        Row {
            div: None,
            ..self.clone()
        }
    }

    /// The same abilities, in total mode.
    fn total(&self) -> Row {
        Row {
            partial: false,
            div: None,
            ..self.clone()
        }
    }

    /// Whether it holds a partial group's own requests ([`REC`]).
    pub(crate) fn has_recursion(&self) -> bool {
        self.position(REC).is_some()
    }

    /// The abilities it has and `other` doesn't, and its tail if `other`
    /// has none.
    pub(crate) fn besides(&self, other: &Row) -> Row {
        Row {
            labels: (self.labels.iter())
                .filter(|label| other.position(label.ability).is_none())
                .cloned()
                .collect(),
            tail: self.tail.clone().filter(|_| other.tail.is_none()),
            partial: false,
            div: None,
        }
    }

    pub(crate) fn position(&self, ability: usize) -> Option<usize> {
        self.labels.iter().position(|l| l.ability == ability)
    }
}

/// `row` with `abilities` too, their arguments unknown.
pub(crate) fn with_abilities(cx: &Ctx, row: &Row, abilities: &[usize]) -> Result<Row> {
    let mut row = row.clone();
    for &ability in abilities {
        let data = cx.e.tables.abilities[ability].op_data;
        row.labels.push(Label {
            ability,
            args: crate::check::fresh_telescope(cx, cx.g().data(data).params())?,
        });
    }
    sort_labels(cx, &mut row);
    Ok(row)
}

/// `row` with the abilities and the tail of `more`, which has none of its.
pub(crate) fn with_row(cx: &Ctx, row: &Row, more: &Row) -> Row {
    let mut row = row.clone();
    row.labels.extend(more.labels.iter().cloned());
    row.tail = row.tail.or_else(|| more.tail.clone());
    sort_labels(cx, &mut row);
    row
}

/// Puts the abilities of `row` in a written row's order.
fn sort_labels(cx: &Ctx, row: &mut Row) {
    row.labels.sort_by(|x, y| {
        cx.e.tables.abilities[x.ability]
            .order
            .cmp(&cx.e.tables.abilities[y.ability].order)
    });
}

/// Whether every ability of `a`, at the same arguments, and its tail are in
/// `b`, two rows of types with `level` variables in scope.
pub(crate) fn row_within(cx: &Ctx, level: usize, a: &Row, b: &Row) -> Result<bool> {
    let g = cx.g();
    let same = |a: &Value, b: &Value| stitchwort_core::value::conv(&g, level, a, b);
    for label in &a.labels {
        let Some(at) = b.position(label.ability) else {
            return Ok(false);
        };
        for (x, y) in label.args.iter().zip(&b.labels[at].args) {
            if !same(x, y)? {
                return Ok(false);
            }
        }
    }
    Ok(match (&a.tail, &b.tail) {
        (None, _) => true,
        (Some(x), Some(y)) => same(x, y)?,
        (Some(_), None) => false,
    })
}

/// The row with the abilities of `a` and `b`, in a written row's order, in
/// a type with `level` variables in scope. `None` if no row holds both (an
/// ability at two types, two row variables, two divergence indices), or if it
/// holds no more than `a`.
pub(crate) fn row_of_both(cx: &Ctx, level: usize, a: &Row, b: &Row) -> Result<Option<Row>> {
    let g = cx.g();
    let same = |a: &Value, b: &Value| stitchwort_core::value::conv(&g, level, a, b);
    match (&a.div, &b.div) {
        (None, None) => {}
        (Some(x), Some(y)) if same(x, y)? => {}
        _ => return Ok(None),
    }
    let mut row = a.clone();
    for label in &b.labels {
        match a.position(label.ability) {
            Some(at) => {
                for (x, y) in a.labels[at].args.iter().zip(&label.args) {
                    if !same(x, y)? {
                        return Ok(None);
                    }
                }
            }
            None => row.labels.push(label.clone()),
        }
    }
    match (&a.tail, &b.tail) {
        (Some(x), Some(y)) if !same(x, y)? => return Ok(None),
        (None, Some(y)) => row.tail = Some(y.clone()),
        _ => {}
    }
    row.partial |= b.partial;
    if row.labels.iter().any(|l| l.ability == REC)
        || (row.labels.len(), row.tail.is_some(), row.partial)
            == (a.labels.len(), a.tail.is_some(), a.partial)
    {
        return Ok(None);
    }
    sort_labels(cx, &mut row);
    Ok(Some(row))
}

// The prelude's machinery, by identity (the built-in registry)

pub(crate) fn data(cx: &Ctx, b: Builtin) -> Result<DataId> {
    builtin_data(cx, b)
}

fn def(cx: &Ctx, b: Builtin) -> Result<DefId> {
    builtin_def(cx, b)
}

/// `b [implicits…] explicits…`, quoting the implicit arguments.
fn call(cx: &Ctx, b: Builtin, implicits: &[Value], explicits: Vec<Term>) -> Result<Term> {
    let mut term = Term::Def(def(cx, b)?);
    for v in implicits {
        term = Term::app_icit(term, cx.quote_folded(v)?, Icit::Implicit);
    }
    for t in explicits {
        term = Term::app(term, t);
    }
    Ok(term)
}

// Rows as types

fn label_ops(cx: &Ctx, label: &Label) -> Value {
    if label.ability == REC {
        // `Rec A`, recognised by `decode` only while describing.
        let rec = data(cx, Builtin::Rec).expect("the prelude declares `Rec`");
        return Value::Data(rec, label.args.clone().into());
    }
    Value::Data(
        cx.e.tables.abilities[label.ability].op_data,
        label.args.clone().into(),
    )
}

fn label_res(cx: &Ctx, label: &Label) -> Result<Value> {
    if label.ability == REC {
        // `RecRes [A] B`.
        let rec = cx.e.decl.recursion.as_ref().expect("only while describing");
        let f = Value::Neutral(Head::Def(def(cx, Builtin::RecRes)?), Spine::new());
        let f =
            stitchwort_core::value::apply_icit(&cx.g(), f, label.args[0].clone(), Icit::Implicit)?;
        return Ok(apply(&cx.g(), f, rec.ans.clone())?);
    }
    let info = &cx.e.tables.abilities[label.ability];
    let mut f = Value::Neutral(Head::Def(info.res), Spine::new());
    for a in &label.args {
        f = apply(&cx.g(), f, a.clone())?;
    }
    Ok(f)
}

/// The operation type of a row: `Plus A (Plus B … end)`.
pub fn ops(cx: &Ctx, row: &Row) -> Result<Value> {
    let g = cx.g();
    let mut value = match &row.tail {
        Some(e) => match crate::rows::flat_tail(&g, e)? {
            Some((op, _)) => op,
            None => apply(
                &g,
                Value::Neutral(Head::Def(def(cx, Builtin::RowOp)?), Spine::new()),
                e.clone(),
            )?,
        },
        None => Value::Data(data(cx, Builtin::NoOp)?, Vec::new().into()),
    };
    let plus = data(cx, Builtin::Plus)?;
    for label in row.labels.iter().rev() {
        value = Value::Data(plus, vec![label_ops(cx, label), value].into());
    }
    Ok(value)
}

/// The result-type function of a row: `PlusRes resA (PlusRes resB … end)`.
pub fn res(cx: &Ctx, row: &Row) -> Result<Value> {
    let g = cx.g();
    let mut value = match &row.tail {
        Some(e) => match crate::rows::flat_tail(&g, e)? {
            Some((_, res)) => res,
            None => apply(
                &g,
                Value::Neutral(Head::Def(def(cx, Builtin::RowRes)?), Spine::new()),
                e.clone(),
            )?,
        },
        None => Value::Neutral(Head::Def(def(cx, Builtin::NoRes)?), Spine::new()),
    };
    let plus_res = def(cx, Builtin::PlusRes)?;
    for (i, label) in row.labels.iter().enumerate().rev() {
        let rest_ops = ops(cx, &row.suffix(i + 1))?;
        let mut f = Value::Neutral(Head::Def(plus_res), Spine::new());
        f = stitchwort_core::value::apply_icit(&g, f, label_ops(cx, label), Icit::Implicit)?;
        f = stitchwort_core::value::apply_icit(&g, f, rest_ops, Icit::Implicit)?;
        f = apply(&g, f, label_res(cx, label)?)?;
        value = apply(&g, f, value)?;
    }
    Ok(value)
}

/// `Comp (ops row) (res row) t`, or `Delay (ops row) (res row) t` for a
/// partial row, or `CompIn e t` for a bare row variable `{e}`.
pub fn comp_type(cx: &Ctx, row: &Row, t: Value) -> Result<Value> {
    let row = &settle_div(cx, row.clone())?;
    if let Some(d) = &row.div {
        // `CompD d E t` (docs/proposals/partial-stage-3.md §2.1).
        let rv = row_value(cx, &row.without_div())?;
        let mut ty = Value::Neutral(Head::Def(def(cx, Builtin::CompD)?), Spine::new());
        for arg in [d.clone(), rv, t] {
            ty = apply(&cx.g(), ty, arg)?;
        }
        return Ok(ty);
    }
    if row.is_bare() {
        let tail = row.tail.clone().expect("a bare row has a tail");
        let comp_in = Value::Neutral(Head::Def(def(cx, Builtin::CompIn)?), Spine::new());
        let applied = apply(&cx.g(), comp_in, tail)?;
        return Ok(apply(&cx.g(), applied, t)?);
    }
    if row.partial {
        let delay = primitive(cx, Primitive::Delay)?;
        let mut ty = Value::Neutral(Head::Def(delay), Spine::new());
        for arg in [ops(cx, row)?, res(cx, row)?, t] {
            ty = apply(&cx.g(), ty, arg)?;
        }
        return Ok(ty);
    }
    Ok(Value::Data(
        data(cx, Builtin::Comp)?,
        vec![ops(cx, row)?, res(cx, row)?, t].into(),
    ))
}

// Divergence indices (docs/proposals/partial-stage-3.md)

/// The name of the divergence index a signature binds beside its row
/// variable `e` (D1214, D1255): one no program can write.
pub(crate) fn divergence_name(row_variable: &str) -> String {
    format!("%div.{row_variable}")
}

/// What a divergence index is, once forced.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DivState {
    Total,
    MayDiverge,
    /// Still unknown: a metavariable.
    Unknown,
    /// A variable (a signature's `d`): it stays what it is.
    Rigid,
}

fn div_state(cx: &Ctx, d: &Value) -> Result<DivState> {
    let g = cx.g();
    Ok(match force(&g, d.clone())? {
        Value::Ctor(dd, c, _) if g.env.registry().ctor(Builtin::DivTotal) == Some((dd, c)) => {
            DivState::Total
        }
        Value::Ctor(dd, c, _) if g.env.registry().ctor(Builtin::DivMay) == Some((dd, c)) => {
            DivState::MayDiverge
        }
        Value::Neutral(Head::Meta(_), _) => DivState::Unknown,
        _ => DivState::Rigid,
    })
}

/// The constructor `Total` or `MayDiverge`, as a value.
pub(crate) fn div_ctor(cx: &Ctx, b: Builtin) -> Result<Value> {
    let (d, c) = crate::check::builtin_ctor(cx, b)?;
    Ok(Value::Ctor(d, c, Vec::new().into()))
}

/// `row`, with a divergence index that is known now taken out of it: a
/// `Total` row is the row itself, a `MayDiverge` one is partial.
fn settle_div(cx: &Ctx, row: Row) -> Result<Row> {
    let Some(d) = &row.div else {
        return Ok(row);
    };
    Ok(match div_state(cx, d)? {
        DivState::Total => row.without_div(),
        DivState::MayDiverge => Row {
            partial: true,
            div: None,
            ..row
        },
        DivState::Unknown | DivState::Rigid => row,
    })
}

/// Whether `row` has a divergence index that is still unknown.
fn unknown_div(cx: &Ctx, row: &Row) -> Result<bool> {
    match &row.div {
        Some(d) => Ok(div_state(cx, d)? == DivState::Unknown),
        None => Ok(false),
    }
}

/// The row an `Effects` value stands for: the empty row, a row of
/// abilities, or a row variable.
pub(crate) fn decode_row_value(cx: &Ctx, rv: &Value) -> Result<Option<Row>> {
    let g = cx.g();
    let (Some(empty), Some(ops_ctor)) = (
        g.env.registry().ctor(Builtin::RowEmpty),
        g.env.registry().ctor(Builtin::RowOps),
    ) else {
        return Ok(None);
    };
    Ok(match force(&g, rv.clone())? {
        Value::Ctor(d, c, _) if (d, c) == empty => Some(Row::empty()),
        Value::Ctor(d, c, fields) if (d, c) == ops_ctor => match decode(cx, &fields[0])? {
            Some(row) => Some(row),
            None => refined_row(cx, &fields[0], &fields[1])?.map(Row::bare),
        },
        Value::Ctor(..) => None,
        other => Some(Row {
            labels: Vec::new(),
            tail: Some(other),
            partial: false,
            div: None,
        }),
    })
}

/// Inside the `Ops op res` arm of a `match` on a row variable `e`, the
/// variable is that constructor, so `{e} t` has computed to `Comp op res t`
/// and `op` decodes to no row of abilities. If `op` and `res` are the
/// variables of such an arm, this is the row `e` now is, `Ops op res`, to
/// be taken as a bare row: code checked against it, and calls of functions
/// over it, are then sequenced as in the `{e}` body around the `match`.
/// `None` for any other `Comp op res t`, which stays a plain data type
/// (handlers and the effect laws build such trees by hand), and for a row
/// passed explicitly.
fn refined_row(cx: &Ctx, op: &Value, res: &Value) -> Result<Option<Value>> {
    let g = cx.g();
    let Some(ops_ctor) = g.env.registry().ctor(Builtin::RowOps) else {
        return Ok(None);
    };
    let var = |v: &Value| -> Result<Option<usize>> {
        Ok(match force(&g, v.clone())? {
            Value::Neutral(Head::Var(l, ..), spine) if spine.is_empty() => Some(l),
            _ => None,
        })
    };
    let (Some(op), Some(res)) = (var(op)?, var(res)?) else {
        return Ok(None);
    };
    for (level, value) in cx.env.iter().enumerate() {
        // An implicit parameter: a row the signature wrote as `{e}`. A row
        // passed explicitly, `(row: Effects)`, is matched by code that
        // builds the `Comp` trees itself (`std/core/Effect.sw`'s `doneIn`).
        if cx.kinds.get(level) == Some(&Icit::Implicit)
            && let Value::Ctor(d, c, fields) = force(&g, value.clone())?
            && (d, c) == ops_ctor
            && fields.len() == 2
            && var(&fields[0])? == Some(op)
            && var(&fields[1])? == Some(res)
        {
            return Ok(Some(Value::Ctor(d, c, fields)));
        }
    }
    Ok(None)
}

/// A row as a value of type `Effects`, in canonical form: `Empty` for the empty
/// row, the row variable itself for a bare `{e}`, and `Ops (ops row) (res
/// row)` only for a row with at least one ability. So the elaborator never
/// makes `Ops NoOp NoRes` (docs/proposals/effect-polymorphism.md §5.C.2).
pub(crate) fn row_value(cx: &Ctx, row: &Row) -> Result<Value> {
    if row.partial {
        return Err(cx
            .error(
                "E-INTERNAL",
                "internal error: a row with abilities and a tail was made partial",
                "here",
            )
            .with_note("such a row is total; partiality would be dropped: a bug in the compiler"));
    }
    if row.labels.is_empty() {
        return Ok(match &row.tail {
            Some(tail) => crate::rows::flat_row(&cx.g(), tail)?.unwrap_or_else(|| tail.clone()),
            None => crate::rows::empty_row_in(cx)?,
        });
    }
    crate::rows::ops_row_in(cx, ops(cx, row)?, res(cx, row)?)
}

/// The definition admitted as primitive `prim`.
fn primitive(cx: &Ctx, prim: Primitive) -> Result<DefId> {
    cx.g().env.builtins().primitive_id(prim).ok_or_else(|| {
        Diagnostic::unknown_name(format!("`Partial` needs the prelude's `{}`", prim.name()))
            .with_label(cx.span, "here")
    })
}

/// The row an operation type stands for, if it's built from abilities.
pub fn decode(cx: &Ctx, op_type: &Value) -> Result<Option<Row>> {
    let g = cx.g();
    let ability_of =
        |d: DataId| -> Option<usize> { cx.e.tables.abilities.iter().position(|a| a.op_data == d) };
    let (Ok(plus), Ok(no_op), Ok(row_op), Ok((row_data, empty)), Ok((_, ops_ctor))) = (
        data(cx, Builtin::Plus),
        data(cx, Builtin::NoOp),
        def(cx, Builtin::RowOp),
        cx.g().env.registry().ctor(Builtin::RowEmpty).ok_or(()),
        cx.g().env.registry().ctor(Builtin::RowOps).ok_or(()),
    ) else {
        return Ok(None);
    };
    // A description's private recursion signature, `Rec A`.
    let rec = match cx.e.decl.recursion {
        Some(_) => data(cx, Builtin::Rec).ok(),
        None => None,
    };
    let mut labels = Vec::new();
    let mut value = force(&g, op_type.clone())?;
    loop {
        match value {
            Value::Data(d, args) if d == plus => {
                match force(&g, args[0].clone())? {
                    Value::Data(od, oargs) if Some(od) == rec => labels.push(Label {
                        ability: REC,
                        args: oargs.into_vec(),
                    }),
                    Value::Data(od, oargs) => match ability_of(od) {
                        Some(ability) => labels.push(Label {
                            ability,
                            args: oargs.into_vec(),
                        }),
                        None => return Ok(None),
                    },
                    _ => return Ok(None),
                }
                value = force(&g, args[1].clone())?;
            }
            Value::Data(d, _) if d == no_op => {
                no_duplicates(cx, &labels)?;
                return Ok(Some(Row {
                    labels,
                    tail: None,
                    partial: false,
                    div: None,
                }));
            }
            Value::Neutral(Head::Def(id), spine) if id == row_op && spine.len() == 1 => {
                let stitchwort_core::value::Elim::App(x, _) = &spine[0] else {
                    return Ok(None);
                };
                match force(&g, x.clone())? {
                    Value::Ctor(d, c, fields) if d == row_data && c == ops_ctor => {
                        value = force(&g, fields[0].clone())?
                    }
                    Value::Ctor(d, c, _) if d == row_data && c == empty => {
                        value = Value::Data(no_op, Vec::new().into())
                    }
                    x => {
                        no_duplicates(cx, &labels)?;
                        note_beside(cx, &x, &labels);
                        return Ok(Some(Row {
                            labels,
                            tail: Some(x),
                            partial: false,
                            div: None,
                        }));
                    }
                }
            }
            _ => return Ok(None),
        }
    }
}

/// Notes that a row was read with `labels` before the unknown `tail`, if
/// `tail` is the row argument of a call ([`RowBirth::beside`]).
fn note_beside(cx: &Ctx, tail: &Value, labels: &[Label]) {
    let Value::Neutral(Head::Meta(unknown), _) = tail else {
        return;
    };
    if labels.is_empty() {
        return;
    }
    let mut births = cx.e.attempt.row_births.borrow_mut();
    let Some(birth) = (births.iter_mut().rev()).find(|b| b.unknown == *unknown && !b.own) else {
        return;
    };
    for label in labels {
        if !birth.beside.contains(&label.ability) {
            birth.beside.push(label.ability);
        }
    }
}

/// Whether the type of a call at one of the places `here` names `ability`
/// before an unknown row, as a handler's of it does ([`RowBirth::beside`]).
pub(crate) fn handled_where(cx: &Ctx, ability: usize, here: impl Fn(Span) -> bool) -> bool {
    let births = cx.e.attempt.row_births.borrow();
    (births.iter()).any(|b| b.beside.contains(&ability) && here(b.span))
}

/// A row has each ability at most once. Rows written in source and rows the
/// elaborator builds always do, but a row variable `e : Effects` instantiated by
/// hand with an `Effects` that repeats an ability (`{Log | e}` with `e` holding
/// `Log`) reads as a row that doesn't. Source operations always use the
/// first copy, and moving a computation between rows maps every copy to the
/// one of the same ability, so the copies would silently merge. This is the
/// "lacks" check, made where a row is read (docs/proposals/abilities.md).
fn no_duplicates(cx: &Ctx, labels: &[Label]) -> Result<()> {
    for (i, label) in labels.iter().enumerate() {
        if label.ability != REC && labels[..i].iter().any(|l| l.ability == label.ability) {
            let ability = ability_name(cx, label);
            let mut error = cx
                .error(
                    "E-DUPLICATE",
                    format!("`{ability}` appears twice in this row"),
                    "here",
                )
                .with_note("a row has each ability at most once")
                .with_note(format!(
                    "a row variable (`e` in `{{{ability} | e}}`) can't stand for a row that \
                     has `{ability}` already: a function that performs `{ability}` itself \
                     and adds what its argument performs to the same row was given an \
                     argument that performs `{ability}` too"
                ))
                .with_note(format!(
                    "give that argument an ability of its own in place of `{ability}` and \
                     handle it round the call, or call a function whose argument may \
                     perform `{ability}`"
                ));
            error.detail_mut().row_clash = Some(RowClash::Twice(ability));
            return Err(error);
        }
    }
    Ok(())
}

/// If `ty` is `Comp` or `Delay` over a row of abilities, or `CompIn e t`
/// for a row variable `e`: the row (partial for a `Delay`, bare for a
/// `CompIn`) and the result type.
pub fn comp_parts(cx: &Ctx, ty: &Value) -> Result<Option<(Row, Value)>> {
    comp_parts_at(cx, cx.level(), ty)
}

/// [`comp_parts`] for a type with `level` variables in scope: `cx`'s, and
/// those of the binders a caller walked past without binding them in `cx`
/// (as [`performs_after`] walks a function type's parameters).
pub fn comp_parts_at(cx: &Ctx, level: usize, ty: &Value) -> Result<Option<(Row, Value)>> {
    let Ok(comp) = data(cx, Builtin::Comp) else {
        return Ok(None);
    };
    let delay = cx.g().env.builtins().primitive_id(Primitive::Delay);
    let comp_in = cx.g().env.registry().def(Builtin::CompIn);
    let comp_d = cx.g().env.registry().def(Builtin::CompD);
    let mut ty = cx.form(ty)?;
    if stuck_on_solved(cx, &ty, [comp_in, comp_d]) {
        ty = afresh(cx, level, &ty)?;
    }
    Ok(match ty {
        // Stuck on its divergence index: a variable or an unknown.
        Value::Neutral(Head::Def(d), spine) if Some(d) == comp_d && spine.len() == 3 => {
            match (&spine[0], &spine[1], &spine[2]) {
                (Elim::App(div, _), Elim::App(rv, _), Elim::App(t, _)) => decode_row_value(cx, rv)?
                    .map(|row| {
                        (
                            Row {
                                div: Some(div.clone()),
                                ..row
                            },
                            t.clone(),
                        )
                    }),
                _ => None,
            }
        }
        // Stuck: its row is a variable or an unknown (at `Empty` or `Ops` it
        // would have computed).
        Value::Neutral(Head::Def(d), spine) if Some(d) == comp_in && spine.len() == 2 => {
            match (&spine[0], &spine[1]) {
                (Elim::App(tail, _), Elim::App(t, _)) => Some((
                    Row {
                        labels: Vec::new(),
                        tail: Some(tail.clone()),
                        partial: false,
                        div: None,
                    },
                    t.clone(),
                )),
                _ => None,
            }
        }
        Value::Data(d, args) if d == comp => match decode(cx, &args[0])? {
            Some(row) if fits_row(cx, level, &row, &args[1])? => Some((row, args[2].clone())),
            Some(_) => None,
            None => {
                refined_row(cx, &args[0], &args[1])?.map(|tail| (Row::bare(tail), args[2].clone()))
            }
        },
        Value::Neutral(Head::Def(d), spine) if Some(d) == delay && spine.len() == 3 => {
            let arg = |i: usize| match &spine[i] {
                Elim::App(v, _) => Some(v.clone()),
                Elim::J { .. } | Elim::Proj(..) => None,
            };
            match (arg(0), arg(1), arg(2)) {
                (Some(op), Some(res), Some(t)) => match decode(cx, &op)? {
                    Some(row) if fits_row(cx, level, &row, &res)? => Some((
                        Row {
                            partial: true,
                            div: None,
                            ..row
                        },
                        t,
                    )),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    })
}

/// Whether `ty` is a call of one of `defs` (`CompIn`, `CompD`) stuck on an
/// argument that is an unknown solved since. [`force`] puts in a solution
/// only at the head, so `CompD ?d ?e Nat`, the solution of a type unknown
/// made while the row was unknown, stays stuck once `?d` and `?e` are
/// solved as `Total` and `Empty`, though it is `Nat` (SW-5466).
fn stuck_on_solved(cx: &Ctx, ty: &Value, defs: [Option<DefId>; 2]) -> bool {
    let Value::Neutral(Head::Def(d), spine) = ty else {
        return false;
    };
    let g = cx.g();
    defs.contains(&Some(*d))
        && spine.iter().any(|elim| {
            matches!(elim, Elim::App(Value::Neutral(Head::Meta(m), _), _)
                if g.meta_solution(*m).is_some())
        })
}

/// `ty`, with `level` variables in scope, read back and evaluated again
/// with every solution so far put in, so a call stuck on an unknown solved
/// since takes its steps (as `unify::afresh`).
fn afresh(cx: &Ctx, level: usize, ty: &Value) -> Result<Value> {
    let g = cx.g();
    let env: Vec<Value> = (0..level).map(Value::var_unmarked).collect();
    let term = crate::check::quote_folded(&g, level, ty)?;
    Ok(force(&g, stitchwort_core::value::eval(&g, &env, &term)?)?)
}

/// Whether `res_arg`, the second argument of a `Comp ops res t` (or `Delay`)
/// whose `ops` decodes to `row`, is the results of that row's operations,
/// [`res`] of it. The two are written separately, so a type can pair a
/// row's operations with other results (`Comp NoOp r Nat`, `r` a variable):
/// that's a data type like any other, not a computation in the row, since
/// what computation mode builds for the row has the row's own results and
/// the kernel would refuse it (SW-851). While `res_arg` still has an
/// unknown in it, it's taken to be the row's, as before. A row with a
/// partial group's private recursion signature ([`REC`]) is one only the
/// elaborator writes, while describing the group, so it's taken as it is.
fn fits_row(cx: &Ctx, level: usize, row: &Row, res_arg: &Value) -> Result<bool> {
    if row.labels.iter().any(|l| l.ability == REC) {
        return Ok(true);
    }
    let own = res(cx, row)?;
    Ok(same_results(cx, level, res_arg, &own)?.unwrap_or(true))
}

/// Whether the results `written` in a computation type are `own`, a row's:
/// `None` while either has an unknown in it. Compared by unification, which
/// sees a solved unknown as its solution, with nothing to solve: the
/// kernel's conversion compares unknowns by their numbers, so to it
/// `PlusRes IO.res (rowRes ?e)` with `?e` solved as `e` isn't
/// `PlusRes IO.res (rowRes e)` (`accept/adder.sw`). `level` variables are
/// in scope ([`comp_parts_at`]).
fn same_results(cx: &Ctx, level: usize, written: &Value, own: &Value) -> Result<Option<bool>> {
    let g = &cx.u();
    let unknown = |v: &Value| -> Result<bool> {
        let t = crate::check::quote_or_written(g, level, v)?.0;
        Ok(t.subterms().any(|(t, _)| matches!(t, Term::Meta(_))))
    };
    if unknown(written)? || unknown(own)? {
        return Ok(None);
    }
    if crate::unify::unify(g, level, written, own)? {
        return Ok(Some(true));
    }
    // The written results may be stuck on an unknown solved since they were
    // made: a lambda's `{Fail | ?e}`, closed once its body is checked
    // (`close_inferred_row`), keeps `rowRes ?e`, which is `rowRes Empty`
    // now but hasn't taken its step to `NoRes` (SW-911). Computed again,
    // it has.
    let written = crate::rows::refresh_at(cx, level, written)?;
    Ok(Some(crate::unify::unify(g, level, &written, own)?))
}

/// Whether `ty`, a computation type [`comp_parts`] read a row from, has
/// results that aren't yet known to be the row's own: they have an unknown
/// in them (`Comp NoOp ?r Nat`).
pub(crate) fn results_unsettled(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(match written_results(cx, ty)? {
        Some((_, written, own)) => same_results(cx, cx.level(), &written, &own)?.is_none(),
        None => false,
    })
}

/// Before code is elaborated in computation mode against `ty`, a
/// computation type [`comp_parts`] read a row from: solves an unknown in its
/// results (`Comp NoOp ?r Nat`) with the row's own, since what computation
/// mode builds has the row's results (SW-851). False, with nothing solved,
/// if they can't be made the same.
pub(crate) fn settle_results(cx: &mut Ctx, ty: &Value) -> Result<bool> {
    let Some((_, written, own)) = written_results(cx, ty)? else {
        return Ok(true);
    };
    Ok(match same_results(cx, cx.level(), &written, &own)? {
        Some(same) => same,
        None => crate::undo::unify(cx, &written, &own)?,
    })
}

/// Whether `ty`, computed, is headed by `Comp` or `Delay`: whether
/// [`foreign_results_notes`] may have notes for it. Cheap.
pub(crate) fn comp_headed(cx: &Ctx, ty: &Value) -> bool {
    match ty {
        Value::Data(d, _) => data(cx, Builtin::Comp).is_ok_and(|comp| *d == comp),
        Value::Neutral(Head::Def(d), _) => {
            cx.g().env.builtins().primitive_id(Primitive::Delay) == Some(*d)
        }
        _ => false,
    }
}

/// If `ty` is a `Comp ops res t` or a `Delay ops res t` whose `ops` is a
/// row's: that row, `res` as written, and the row's own results.
fn written_results(cx: &Ctx, ty: &Value) -> Result<Option<(Row, Value, Value)>> {
    let Ok(comp) = data(cx, Builtin::Comp) else {
        return Ok(None);
    };
    let delay = cx.g().env.builtins().primitive_id(Primitive::Delay);
    let (op, written) = match force(&cx.g(), ty.clone())? {
        Value::Data(d, args) if d == comp => (args[0].clone(), args[1].clone()),
        Value::Neutral(Head::Def(d), spine) if Some(d) == delay && spine.len() == 3 => {
            match (&spine[0], &spine[1]) {
                (Elim::App(o, _), Elim::App(r, _)) => (o.clone(), r.clone()),
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    // A row with the private recursion signature is taken as it is
    // ([`fits_row`]).
    let Some(row) = decode(cx, &op)?.filter(|row| row.labels.iter().all(|l| l.ability != REC))
    else {
        return Ok(None);
    };
    let own = res(cx, &row)?;
    Ok(Some((row, written, own)))
}

/// Notes for a mismatch against `expected` when it's a `Comp` (or `Delay`)
/// whose operations are a row's but whose results aren't that row's
/// ([`fits_row`]): why it isn't a computation in that row, and how to write
/// one.
pub(crate) fn foreign_results_notes(cx: &Ctx, expected: &Value) -> Result<Vec<String>> {
    let Some((row, written, own)) = written_results(cx, expected)? else {
        return Ok(Vec::new());
    };
    if fits_row(cx, cx.level(), &row, &written)? {
        return Ok(Vec::new());
    }
    let text = show_row(cx, &row);
    Ok(vec![
        format!(
            "its operations are the row `{text}`'s, but what they give back is `{}`, not \
             the row's `{}`: so it isn't a computation in `{text}`, and a value here isn't \
             made into one",
            cx.show(&written),
            cx.show(&own),
        ),
        "for a computation in a row, write the row and let the `Comp` be made from it: \
         `{e} a` for any row, `{} a` for the empty one"
            .to_string(),
    ])
}

/// The result type `t` of a computation type written as a term (`Comp ops
/// res t`, `Delay ops res t`, `CompIn e t` or `CompD d e t`), keeping how
/// `t` is written.
pub(crate) fn comp_result_term(cx: &Ctx, term: &Rc<Term>) -> Option<Rc<Term>> {
    let comp = data(cx, Builtin::Comp).ok()?;
    if let Term::Data(d, args) = term.strip_loc() {
        return (*d == comp && args.len() == 3).then(|| args[2].clone());
    }
    let mut args: Vec<Rc<Term>> = Vec::new();
    let mut head = term.clone();
    while let Term::App(f, a, _) = head.strip_loc() {
        args.push(a.clone());
        head = f.clone();
    }
    let Term::Def(id) = head.strip_loc() else {
        return None;
    };
    let g = cx.g();
    let arity = if Some(*id) == g.env.registry().def(Builtin::CompIn) {
        2
    } else if Some(*id) == g.env.registry().def(Builtin::CompD)
        || Some(*id) == g.env.builtins().primitive_id(Primitive::Delay)
    {
        3
    } else {
        return None;
    };
    // `args` is last first.
    (args.len() == arity).then(|| args[0].clone())
}

pub(crate) fn ability_name(cx: &Ctx, label: &Label) -> String {
    if label.ability == REC {
        return "Partial".to_string();
    }
    cx.e.tables.abilities[label.ability].name.clone()
}

/// Makes the abilities in common agree, then solves an unknown tail of
/// `open` with whatever `other` has that `open` doesn't.
fn solve_tail(cx: &mut Ctx, open: &Row, other: &Row) -> Result<bool> {
    let Some(tail) = &open.tail else {
        return Ok(false);
    };
    if !matches!(
        force(&cx.g(), tail.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(false);
    }
    for label in &open.labels {
        if let Some(p) = other.position(label.ability) {
            agree(cx, label, &other.labels[p])?;
        }
    }
    let rest = Row {
        labels: other
            .labels
            .iter()
            .filter(|l| open.position(l.ability).is_none())
            .cloned()
            .collect(),
        tail: other.tail.clone(),
        partial: false,
        div: None,
    };
    let value = row_value(cx, &rest)?;
    cx.unify(tail, &value)
}

/// For a row that would need the library's `Throw` at two error types
/// (`kept` and `other`, as shown, where they are known): the two ways to
/// write the function with one. `None` for any other ability.
fn two_throws_note(cx: &Ctx, label: &Label, types: Option<(&str, &str)>) -> Option<String> {
    if label.ability == REC
        || cx.e.tables.abilities[label.ability].order.path != format!("{}.Throw", crate::scope::STD)
    {
        return None;
    }
    let (kept, other) = types.unwrap_or(("A", "B"));
    // As an argument: `Result T (Option Nat)`.
    let atom = |shown: &str| match shown.contains(' ') {
        true => format!("({shown})"),
        false => shown.to_string(),
    };
    let (kept, other) = (atom(kept), atom(other));
    Some(format!(
        "a function stops with one type of error. Either return one of the two as a value, as \
         in `{{Throw {kept}}} Result T {other}` for a result `T`; or take as a parameter what \
         makes one of the other, as in `(refuse: {other} → {kept})`, and throw only that one"
    ))
}

fn agree(cx: &mut Ctx, a: &Label, b: &Label) -> Result<()> {
    for (x, y) in a.args.iter().zip(&b.args) {
        if !cx.unify(x, y)? {
            if a.ability == REC {
                // Requests for a different instance of the group: a call
                // that changes its type parameters.
                let names =
                    cx.e.decl
                        .recursion
                        .as_ref()
                        .map(|r| r.names.join("`, `"))
                        .unwrap_or_default();
                return Err(cx
                    .error(
                        "E-PARTIAL-NONUNIFORM",
                        format!("this recursive call to `{names}` changes its type parameters"),
                        format!(
                            "this calls it at `{}`, but it's being defined at `{}`",
                            show_request(cx, x),
                            show_request(cx, y)
                        ),
                    )
                    .with_note(
                        "a partial recursive function's recursive calls must pass its type \
                         parameters on unchanged (non-uniform recursion, which changes them, \
                         isn't supported)",
                    ));
            }
            let error = cx.error(
                "E-TYPE-MISMATCH",
                format!(
                    "`{}` is used with different arguments: `{}` and `{}`",
                    ability_name(cx, a),
                    cx.show(x),
                    cx.show(y)
                ),
                "here",
            );
            return Err(
                match two_throws_note(cx, a, Some((&cx.show(y), &cx.show(x)))) {
                    Some(note) => error.with_note(note),
                    None => error,
                },
            );
        }
    }
    Ok(())
}

/// Whether an argument of an ability in `performed` has unknowns and is made
/// the one that `row` gives the ability, as [`agree`] makes them all in the end.
/// `false` too if one can't be.
pub(crate) fn arguments_from_row(cx: &mut Ctx, performed: &Row, row: &Row) -> Result<bool> {
    let mut found = false;
    for label in &performed.labels {
        let Some(p) = row.position(label.ability) else {
            continue;
        };
        for (own, given) in label.args.iter().zip(&row.labels[p].args) {
            if crate::interfaces::has_unsolved(cx, own)? {
                if !cx.unify(own, given)? {
                    return Ok(false);
                }
                found = true;
            }
        }
    }
    Ok(found)
}

/// A partial group's request type, `f.Request ps`, as its parameters `ps`.
fn show_request(cx: &Ctx, req: &Value) -> String {
    match force(&cx.g(), req.clone()) {
        Ok(Value::Data(_, args)) if !args.is_empty() => args
            .iter()
            .map(|a| cx.show(a))
            .collect::<Vec<_>>()
            .join(" "),
        _ => cx.show(req),
    }
}

fn same_shape(cx: &Ctx, a: &Row, b: &Row) -> Result<bool> {
    let same_div = match (&a.div, &b.div) {
        (None, None) => true,
        (Some(x), Some(y)) => cx.unify(x, y)?,
        _ => false,
    };
    Ok(same_div
        && a.labels.len() == b.labels.len()
        && a.labels
            .iter()
            .zip(&b.labels)
            .all(|(x, y)| x.ability == y.ability)
        && match (&a.tail, &b.tail) {
            (None, None) => true,
            (Some(x), Some(y)) => cx.unify(x, y)?,
            _ => false,
        })
}

/// The ability `ability`, written `name` in a row with `given` arguments,
/// where its parameters are `params`: names them, and shows the row written with them.
fn ability_arity(
    cx: &Ctx,
    ability: usize,
    name: &str,
    params: &[(Name, Term)],
    given: usize,
) -> Diagnostic {
    let names: Vec<String> = params.iter().map(|(x, _)| x.to_string()).collect();
    let takes = match names.as_slice() {
        [] => "takes no arguments".to_string(),
        [one] => format!("takes an argument, `{one}`"),
        many => format!(
            "takes {} arguments, {}",
            many.len(),
            many.iter()
                .map(|n| format!("`{n}`"))
                .collect::<Vec<_>>()
                .join(" and ")
        ),
    };
    let label = match given {
        0 => "given none here".to_string(),
        1 => "given one here".to_string(),
        n => format!("given {n} here"),
    };
    let d = cx.error("E-ARITY", format!("`{name}` {takes}"), label);
    if names.is_empty() {
        return d.with_note(format!("write it alone: `{{{name}}}`"));
    }
    let mut note = format!(
        "write it with its arguments: `{{{name} {}}}`",
        names.join(" ")
    );
    // The library's parsers of text read characters; its other abilities'
    // arguments have no such usual choice.
    if cx.e.tables.abilities[ability].order.path == "Std.Parse" {
        note.push_str(", such as `{Parse Char}` for a parser of text");
    }
    d.with_note(note)
}

/// `d`, an `E-ABILITY` error in a test's body, said for a test: a test has no
/// type to add an ability to, and may perform only `Fail` and `Abort`
/// (D4045), so the advice is to handle the ability in the test (SW-6586).
pub(crate) fn not_allowed_in_test(mut d: Diagnostic) -> Diagnostic {
    const ALLOWED: &str = "a test may perform only `Fail` and `Abort`, which fail it";
    let name = d
        .message
        .strip_prefix(NOT_ALLOWED.0)
        .and_then(|m| m.strip_suffix(NOT_ALLOWED.1))
        .map(str::to_string);
    let handle = match &name {
        Some(name) => format!("handle `{name}` in the test"),
        None => "handle the ability in the test".to_string(),
    };
    if let Some(name) = &name {
        d.message = format!("{}{name}`, which a test can't", NOT_ALLOWED.0);
        if let Some(first) = d.labels.first_mut() {
            first.message = ALLOWED.to_string();
        }
    } else {
        d.add_note(ALLOWED.to_string());
    }
    d.notes.retain(|n| !n.contains("function's type"));
    d.with_note(format!(
        "{handle}, with one of its handlers, and compare what that gives, as in \
         `State.eval 0 (() => count xs) == 3`"
    ))
}

/// How [`not_allowed`]'s message reads around the ability's name, so
/// [`not_allowed_in_test`] and [`passed_not_allowed`] can tell which ability it was.
const NOT_ALLOWED: (&str, &str) = ("this may perform `", "`, which isn't allowed here");

/// The error for `label`, performed where nothing may be.
pub(crate) fn performs_in_pure(cx: &Ctx, label: &Label) -> Diagnostic {
    let nothing = Row {
        labels: Vec::new(),
        tail: None,
        partial: false,
        div: None,
    };
    not_allowed(cx, label, &nothing)
}

/// The error for partial code, whose function is worked out, where nothing may
/// be performed.
pub(crate) fn partial_in_pure(cx: &Ctx) -> Diagnostic {
    partial_in_total(cx, &Term::Refl)
}

/// The error for `label`, performed where the row `to` has no room for it.
fn not_allowed(cx: &Ctx, label: &Label, to: &Row) -> Diagnostic {
    if label.ability == REC {
        return escape(cx);
    }
    let refused = to.labels.iter().map(|l| l.ability).collect();
    (cx.e.attempt.lambda_rows.borrow_mut()).set_refused(Some(refused));
    let name = ability_name(cx, label);
    let order = &cx.e.tables.abilities[label.ability].order;
    let thrown_unsettled = !order.outside_library
        && order.path == "Std.Throw"
        && matches!(label.args.first(), Some(thrown)
            if matches!(force(&cx.g(), thrown.clone()), Ok(Value::Neutral(Head::Meta(_), _))));
    // Nothing says what is thrown: most likely nothing is, which "add `Throw
    // …`" has no answer for.
    let advice = if thrown_unsettled {
        format!(
            "nothing here says what `{name}` throws. Leave it to the caller, with `{name} r` in \
             the function's type (`-> {{{name} r}} …`); or, where nothing is thrown, take it \
             away: `{name}.never (() => …)` around this"
        )
    } else {
        format!(
            "add `{name}` to the function's type (`-> {{{}}} …`), or handle it",
            label_written(cx, label)
        )
    };
    let mut error = cx
        .error(
            "E-ABILITY",
            format!("{}{name}{}", NOT_ALLOWED.0, NOT_ALLOWED.1),
            format!("`{name}` isn't in the abilities of the enclosing function or handler"),
        )
        .with_kind(Kind::Ability)
        .with_note(advice);
    // The library's `Files`: `main` can't have it in its row, so the likely
    // fix there is the handler for the real disk.
    if !order.outside_library && order.path == "Std.Files" {
        error = error.with_note(
            "in `main`, wrap the body in `Files.onDisk`, which performs `Files` on the real disk: `def main(): {IO} () := Files.onDisk (() => …)`",
        );
    }
    error.detail_mut().row_clash = Some(RowClash::Lacks(name.clone()));
    error.detail_mut().refused_ability = Some(RefusedAbility {
        ability: order.path.clone(),
        name,
        advice: error.notes.len(),
        to_handle: !thrown_unsettled,
        by_parameter: false,
    });
    match &cx.row_around {
        Some(around) if around.allows(cx, label.ability) => error.with_told_if_run(),
        _ => error,
    }
}

/// A label as a row writes it, with the arguments it is known to have:
/// `Parse Char`, `Parse (Parse.Located Token)`. An argument still unknown is
/// written `…`.
fn label_shown(cx: &Ctx, label: &Label) -> String {
    let name = ability_name(cx, label);
    // A recursion label's argument is the compiler's own request type.
    if label.args.is_empty() || label.ability == REC {
        return name;
    }
    let args: Vec<String> = label
        .args
        .iter()
        .map(|a| match force(&cx.g(), a.clone()) {
            Ok(Value::Neutral(Head::Meta(_), _)) => "…".to_string(),
            _ => {
                let shown = cx.show(a);
                if shown.contains(' ') && !bracketed(&shown) {
                    format!("({shown})")
                } else {
                    shown
                }
            }
        })
        .collect();
    format!("{name} {}", args.join(" "))
}

/// A label as a row writes it, and `…` for whatever else the row has: `Fail …`.
fn label_written(cx: &Ctx, label: &Label) -> String {
    if label.args.is_empty() {
        return format!("{} …", ability_name(cx, label));
    }
    label_shown(cx, label)
}

/// [`not_allowed`]'s error `e` for an argument of a call in `row` that is
/// passed as a computation, to a parameter of computation type: the
/// argument is a computation in the parameter's row, not the caller's, so
/// "isn't in the abilities of the enclosing function" is wrong when the
/// caller has the ability (SW-871). Says what the parameter takes instead.
/// Any other error is returned as it is.
fn passed_not_allowed(
    cx: &Ctx,
    e: Diagnostic,
    args: &[&Expr],
    passed: &[bool],
    param_types: &[Option<Value>],
    row: &Row,
) -> Result<Diagnostic> {
    if e.code != "E-ABILITY" {
        return Ok(e);
    }
    let Some(name) = e
        .message
        .strip_prefix(NOT_ALLOWED.0)
        .and_then(|m| m.strip_suffix(NOT_ALLOWED.1))
        .map(str::to_string)
    else {
        return Ok(e);
    };
    let Some(span) = e.primary_span() else {
        return Ok(e);
    };
    let inside = |arg: &Expr| {
        let a = arg_value(arg).span();
        a.file == span.file && a.start <= span.start && span.end <= a.end
    };
    let Some(i) = (0..args.len()).find(|&i| passed.get(i) == Some(&true) && inside(args[i])) else {
        return Ok(e);
    };
    let Some(param) = param_types.get(i).and_then(Option::as_ref) else {
        return Ok(e);
    };
    // The row of its operations, whatever its results (`Comp NoOp r Nat`,
    // SW-851): the parameter's type is under the binders before it, so it
    // isn't compared or shown.
    let Some((param_row, _, _)) = written_results(cx, param)? else {
        return Ok(e);
    };
    let names: Vec<String> = param_row
        .labels
        .iter()
        .map(|l| ability_name(cx, l))
        .collect();
    let wanted = match (names.is_empty(), param_row.tail.is_some()) {
        (true, false) => "a computation with no abilities".to_string(),
        (false, false) => format!("a computation in `{{{}}}`", names.join(", ")),
        (true, true) => format!("a computation whose abilities don't include `{name}`"),
        (false, true) => format!(
            "a computation in `{{{} | …}}`, which doesn't include `{name}`",
            names.join(", ")
        ),
    };
    let mut d = Diagnostic::ability(format!(
        "this argument may perform `{name}`, but its parameter takes {wanted}"
    ))
    .with_label(
        span,
        format!("this is passed to the parameter as a computation, so it can't perform `{name}`"),
    );
    if row.labels.iter().any(|l| ability_name(cx, l) == name) {
        d = d.with_note(format!(
            "the enclosing function may perform `{name}`, but an argument passed as a \
             computation has its parameter's abilities, not the caller's"
        ));
    }
    Ok(d.with_note(format!(
        "for an argument that performs `{name}`, give the parameter a row with it \
         (`{{{name} | e}} …`); or run the call first, `let x := …`, and pass `x`"
    )))
}

/// [`not_allowed`]'s error `e` for a lambda written as an argument of the
/// call `expr`, whose parameter is a function with no abilities
/// (`rs.traverse (r => checked r)`): the lambda can't use an ability, whatever
/// the enclosing function may do, so advice to add it to that type is wrong
/// (SW-6948). Any other error is returned as it is.
fn lambda_not_allowed(
    cx: &mut Ctx,
    e: Diagnostic,
    expr: &Expr,
    row: &Row,
    t: &Value,
) -> Result<Diagnostic> {
    let mut e = e;
    if (e.refused_ability()).is_some_and(|refused| refused.by_parameter) {
        e.detail_mut().refused_ability = None;
        return Ok(e);
    }
    let Some(refused) = refused_lambda::find(cx, &e, expr)? else {
        return Ok(e);
    };
    if !is_plain_function(cx, refused.param.level, &refused.param.ty)? {
        let Some(mut told) = refused_lambda::closed_row_told(cx, &e, &refused)? else {
            return Ok(e);
        };
        told.detail_mut().refused_ability = None;
        return Ok(told);
    }
    let map_works = list_traverse_as_map(cx, refused.head, &refused.args, row, t)?;
    let first = refused_lambda::runs_before(refused.lambda, refused.at);
    let (name, span) = (refused.name, refused.at);
    let d = Diagnostic::ability(format!(
        "this lambda may perform `{name}`, but its parameter is a plain function, \
         which can't use an ability"
    ))
    .with_label(
        span,
        format!("this is inside a lambda for a plain function, so it can't perform `{name}`"),
    );
    // What performs may be the value of another argument, which can't be
    // judged and would be run before the call (`in_places`).
    let waits = refused.operation && e.told_if_run();
    let d = match waits || cx.e.decl.further.met_unjudged() {
        true => d.with_told_if_run(),
        false => d,
    };
    // What was found to be wrong in its place still is.
    let mut d = d;
    if let Some(inside) = e.performed_at() {
        d.detail_mut().performed_at = Some(inside);
    }
    if e.is_untold() {
        d = d.with_told(vec![e]);
        d.mark_untold();
    }
    Ok(d.with_note(if map_works {
        format!(
            "use `map` instead of `traverse`: `List.map`'s function may use the caller's \
             abilities, `{name}` among them"
        )
    } else if first {
        format!(
            "what performs `{name}` here uses nothing of the lambda's: run it first, \
             `let k := …`, and use `k` in the lambda. Adding `{name}` to the enclosing \
             function's type doesn't help"
        )
    } else {
        format!(
            "adding `{name}` to the enclosing function's type doesn't help: call the \
             ability outside the lambda, or pass the lambda to a parameter whose type has \
             a row (`a → {{{name} | e}} b`)"
        )
    }))
}

/// If `param` is a function type whose first computation stage has a closed
/// row of the abilities `refused`, those of the row that refused the
/// ability: that row with its abilities' arguments in the names of the
/// parameters before it (`{Db db, Throw r}`), as its function's type has
/// them. The abilities come in the row's own order, not the written one:
/// the type is read from the function's checked type, not its source.
fn closed_row_shown(
    cx: &Ctx,
    param: &ParamType,
    refused: Option<&[usize]>,
) -> Result<Option<String>> {
    let Some(refused) = refused else {
        return Ok(None);
    };
    let g = cx.g();
    let mut names = cx.shown_names(false);
    names.extend(param.binders.iter().cloned());
    let mut level = param.level;
    let mut ty = force(&g, param.ty.clone())?;
    if !matches!(ty, Value::Pi(..)) {
        return Ok(None);
    }
    let row = loop {
        if let Some((row, _)) = comp_parts_at(cx, level, &ty)? {
            break row;
        }
        let Value::Pi(binder, _, dom, cod, _) = ty else {
            return Ok(None);
        };
        ty = force(&g, cod.apply(&g, cx.var_at(level, &dom))?)?;
        names.push(binder);
        level += 1;
    };
    let same = row.labels.len() == refused.len()
        && row.labels.iter().all(|l| refused.contains(&l.ability));
    if row.tail.is_some() || !same {
        return Ok(None);
    }
    let labels: Vec<String> = (row.labels.iter())
        .map(|label| {
            let mut shown = ability_name(cx, label);
            for arg in &label.args {
                let arg = stitchwort_core::pretty::value_for_message_in(&g, cx.e, &names, arg);
                if arg.contains(' ') && !bracketed(&arg) {
                    shown.push_str(&format!(" ({arg})"));
                } else {
                    shown.push_str(&format!(" {arg}"));
                }
            }
            shown
        })
        .collect();
    Ok(Some(format!("{{{}}}", labels.join(", "))))
}

/// For a mismatch of two function types: the abilities that `found`
/// performs and `expected`, whose row is closed, doesn't have, then those it
/// has. `None` where there are none, where `expected` performs nothing at all
/// (the two types say that plainly), or where the types differ before their
/// first computation.
pub(crate) fn abilities_not_allowed(
    cx: &Ctx,
    expected: &Value,
    found: &Value,
) -> Result<Option<(Vec<String>, Vec<String>)>> {
    let g = cx.g();
    let mut level = cx.level();
    let (mut want, mut have) = (force(&g, expected.clone())?, force(&g, found.clone())?);
    if !matches!(want, Value::Pi(..)) {
        return Ok(None);
    }
    loop {
        match (
            comp_parts_at(cx, level, &want)?,
            comp_parts_at(cx, level, &have)?,
        ) {
            (Some((allowed, _)), Some((performed, _))) => {
                let missing: Vec<String> = (performed.labels.iter())
                    .filter(|l| allowed.position(l.ability).is_none())
                    .map(|l| ability_name(cx, l))
                    .collect();
                if allowed.tail.is_some() || allowed.labels.is_empty() || missing.is_empty() {
                    return Ok(None);
                }
                let allowed = allowed.labels.iter().map(|l| ability_name(cx, l)).collect();
                return Ok(Some((missing, allowed)));
            }
            (None, None) => {}
            _ => return Ok(None),
        }
        let (Value::Pi(_, i, dom, want_cod, _), Value::Pi(_, j, _, have_cod, _)) = (want, have)
        else {
            return Ok(None);
        };
        if i != j {
            return Ok(None);
        }
        let x = cx.var_at(level, &dom);
        want = force(&g, want_cod.apply(&g, x.clone())?)?;
        have = force(&g, have_cod.apply(&g, x)?)?;
        level += 1;
    }
}

/// Whether `shown` is one bracketed group, `(r, Nat)`: its first bracket
/// closes at its end.
fn bracketed(shown: &str) -> bool {
    if !shown.starts_with('(') {
        return false;
    }
    let mut depth = 0usize;
    for (i, c) in shown.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i + 1 == shown.len();
                }
            }
            _ => {}
        }
    }
    false
}

/// Whether `ty`, with `level` variables in scope, is a function type none
/// of whose stages is a computation.
fn is_plain_function(cx: &Ctx, mut level: usize, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    if !matches!(ty, Value::Pi(..)) {
        return Ok(false);
    }
    while let Value::Pi(_, _, dom, cod, _) = ty {
        ty = force(&g, cod.apply(&g, cx.var_at(level, &dom))?)?;
        level += 1;
        if comp_parts_at(cx, level, &ty)?.is_some() || is_comp_type(cx, &ty)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the call `head args…` is `xs.traverse …` on a list, and checks
/// with `map` in `traverse`'s place.
fn list_traverse_as_map(
    cx: &mut Ctx,
    head: &Expr,
    args: &[&Expr],
    row: &Row,
    t: &Value,
) -> Result<bool> {
    let Expr::Field(recv, field, _) = head else {
        return Ok(false);
    };
    let Some((f, _)) = crate::dot::target_place(cx, recv, field)? else {
        return Ok(false);
    };
    if cx.e.relative_to_root(cx.g().def(f).name()) != "List.traverse" {
        return Ok(false);
    }
    let map = AstName {
        text: "map".into(),
        span: field.span,
    };
    let call = args
        .iter()
        .fold(Expr::Field(recv.clone(), map, NodeId::fresh()), |f, a| {
            Expr::App(Box::new(f), Box::new((*a).clone()))
        });
    let checked =
        crate::undo::only_to_say(cx, |cx| comp_check_in_unhinted(cx, &call, row, t, false));
    match checked {
        Ok(_) => Ok(true),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// A row as written: `{A, B}`, `{A | e}`, `{e}`, `{}`, with each ability's
/// arguments: `{Parse Char, Console}`.
pub(crate) fn show_row(cx: &Ctx, row: &Row) -> String {
    let parts: Vec<String> = row.labels.iter().map(|l| label_shown(cx, l)).collect();
    match &row.tail {
        Some(tail) if parts.is_empty() => format!("{{{}}}", cx.show(tail)),
        Some(tail) => format!("{{{} | {}}}", parts.join(", "), cx.show(tail)),
        None => format!("{{{}}}", parts.join(", ")),
    }
}

/// The closed row `row` opened for a partial callback, as written:
/// `{Partial, Fail | e}`.
pub(crate) fn show_opened_row(cx: &Ctx, row: &Row) -> String {
    let labels = row.labels.iter().map(|l| label_shown(cx, l));
    let parts: Vec<String> = ["Partial".to_string()].into_iter().chain(labels).collect();
    format!("{{{} | e}}", parts.join(", "))
}

/// A recursive call of the partial group being described, used where
/// nothing can answer its requests (docs/proposals/partial.md §7.3.4).
pub(crate) fn escape(cx: &Ctx) -> Diagnostic {
    let names = match &cx.e.decl.recursion {
        Some(rec) => {
            rec.may_leave_out.set(true);
            rec.names.clone()
        }
        None => Vec::new(),
    };
    let shown = names
        .iter()
        .map(|n| format!("`{n}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let first = names.first().cloned().unwrap_or_default();
    cx.error(
        "E-PARTIAL-ESCAPE",
        format!("a recursive call to {shown} can't escape its definition"),
        format!("this calls {shown}, but it's returned or stored where nothing can run the call"),
    )
    .with_kind(stitchwort_syntax::Kind::OwnCallEscapes)
    .with_note(format!(
        "inside `{first}`'s definition, a call to {shown} is a request that only `{first}`'s own \
         definition can answer, so it can't be part of the result"
    ))
    .with_note(
        "move the loop into a definition of its own and return a function that calls that \
         definition",
    )
}

/// Whether definition `id`'s signature binds a divergence index: its rows
/// may be partial, when what it's given is (D1214, D1255).
fn has_divergence_index(cx: &Ctx, id: DefId) -> bool {
    let mut ty = cx.g().def(id).ty();
    while let Term::Pi(x, _, _, body, _) = ty.strip_loc() {
        if x.starts_with("%div.") {
            return true;
        }
        ty = body;
    }
    false
}

/// Running a partial computation (`term`) in total code.
fn partial_in_total(cx: &Ctx, term: &Term) -> Diagnostic {
    let (head, args) = term.spine();
    // A function that is partial only because a callback it was given is
    // (`List.map xs collatzSteps`): name the callback.
    let delay = cx.g().env.builtins().primitive_id(Primitive::Delay);
    // In a partial group's own bodies a member's name stands for its request
    // function, which nobody wrote.
    let written = |id: DefId| -> String {
        let member = cx.e.decl.recursion.as_ref().and_then(|r| r.member(id));
        member.map_or_else(|| cx.g().def(id).name().to_string(), str::to_string)
    };
    let partial_callback = args.iter().find_map(|arg| match arg.strip_loc() {
        Term::Def(id)
            if delay.is_some_and(|delay| {
                cx.g()
                    .def(*id)
                    .ty()
                    .subterms()
                    .any(|(t, _)| matches!(t, Term::Def(d) if *d == delay))
            }) =>
        {
            Some(written(*id))
        }
        _ => None,
    });
    let label = match (head, partial_callback) {
        (Term::Def(id), Some(callback)) => format!(
            "`{}` is partial here because its callback `{callback}` is",
            written(*id)
        ),
        // A function whose rows may be partial (D1214, D1255), such as a
        // handler given a partial program: partial because of what it was
        // given.
        (Term::Def(id), None) if has_divergence_index(cx, *id) => format!(
            "`{}` is partial here because a function it's given is",
            written(*id)
        ),
        (Term::Def(id), None) => {
            format!("`{}` is `Partial`: it might not finish", written(*id))
        }
        // A parameter, or a local helper that runs partial code.
        (Term::Var(ix), _)
            if let Some(name) = cx.name_of_level(cx.level().saturating_sub(ix + 1)) =>
        {
            format!("`{name}` is `Partial`: it might not finish")
        }
        _ => "this is `Partial`: it might not finish".to_string(),
    };
    let mut error = cx
        .error(
            "E-PARTIAL",
            "a computation that might not finish can't run here",
            label,
        )
        .with_kind(Kind::Partial);
    if let Term::Var(ix) = head
        && let Some(level) = cx.level().checked_sub(ix + 1)
        && let Some((_, cause)) = cx.partial_helpers.iter().find(|(l, _)| *l == level)
    {
        error = error.with_label(*cause, "it runs this, which is `Partial`");
    }
    error.with_note(
        "code whose type doesn't say `Partial` must finish, so it can't run anything that might \
         not; if this is a function's body, add `Partial` to its type (`-> {Partial} …`); if it \
         is a callback, the function taking it must allow a partial callback",
    )
}

/// Moves `term`, a computation in `from` returning a `t`, into `to`, where
/// either may have a divergence index (docs/proposals/partial-stage-3.md
/// §2.3). An unknown index is settled first: from what the other side is,
/// and `Total` when that says nothing. Then a total computation moves into
/// a row with an index by `liftD`, and one with an index into a partial row
/// by `delayD`, and one with an index into another row with the same index
/// by `translateD`. One with an index that is a variable can't move into a
/// total row: E-PARTIAL, and the definition is checked again with its row
/// total (D1215).
fn lift(cx: &mut Ctx, term: Term, from: Row, to: &Row, t: &Value) -> Result<Term> {
    let mut from = settle_div(cx, from)?;
    let mut to = settle_div(cx, to.clone())?;
    if from.div.is_none() && to.div.is_none() {
        return lift_plain(cx, term, from, &to, t);
    }
    if let Some(df) = from.div.clone()
        && div_state(cx, &df)? == DivState::Unknown
    {
        let target = match &to.div {
            // Defaulting to `Total` can pre-empt a comparison still kept
            // for later that would have wanted `MayDiverge`. No program is
            // known to break because of this, so the default is accepted
            // for now; see docs/proposals/row-settling-order.md.
            None => div_ctor(cx, Builtin::DivTotal)?,
            Some(dt) => dt.clone(),
        };
        cx.unify_settling(&df, &target)?;
        from = settle_div(cx, from)?;
    }
    if let Some(dt) = to.div.clone()
        && div_state(cx, &dt)? == DivState::Unknown
    {
        if from.partial {
            (cx.e.attempt.lambda_rows.borrow_mut()).set_ran_partial(Some(cx.span));
            cx.unify_settling(&dt, &div_ctor(cx, Builtin::DivMay)?)?;
        } else if let Some(df) = &from.div {
            cx.unify_settling(&dt, df)?;
        }
        to = settle_div(cx, to)?;
    }
    match (from.div.clone(), to.div.clone()) {
        (None, None) => lift_plain(cx, term, from, &to, t),
        (None, Some(dt)) => {
            if from.partial {
                note_lacking(cx, &from, &to)?;
                return Err(partial_in_bare(cx, &term));
            }
            let plain = to.without_div();
            let moved = lift_plain(cx, term, from, &plain, t)?;
            let plain = refresh(cx, &plain)?;
            let moved = if plain.is_empty() {
                // `CompIn Empty t` is `t`.
                in_place(cx, &plain, &moved, t)?.expect("the empty row")
            } else {
                moved
            };
            let rv = row_value(cx, &plain)?;
            call(
                cx,
                Builtin::LiftD,
                std::slice::from_ref(t),
                vec![cx.quote_folded(&dt)?, cx.quote_folded(&rv)?, moved],
            )
        }
        (Some(df), None) => {
            if !to.partial {
                cx.e.attempt.note_rigid_divergence();
                return Err(divergent_in_total(cx));
            }
            let plain = from.without_div();
            let rv = row_value(cx, &plain)?;
            let delayed = call(
                cx,
                Builtin::DelayD,
                std::slice::from_ref(t),
                vec![cx.quote_folded(&df)?, cx.quote_folded(&rv)?, term],
            )?;
            let partial = Row {
                partial: true,
                ..plain
            };
            lift_plain(cx, delayed, partial, &to, t)
        }
        (Some(df), Some(dt)) => {
            if !cx.unify(&df, &dt)? {
                cx.e.attempt.note_rigid_divergence();
                return Err(divergent_in_total(cx));
            }
            let (pf, pt) = (from.without_div(), to.without_div());
            // An unknown row on one side is the other's.
            for (open, other) in [(&pf, &pt), (&pt, &pf)] {
                if let Some(tail) = &open.tail
                    && open.labels.is_empty()
                    && is_unknown(cx, tail)?
                {
                    let value = row_value(cx, other)?;
                    cx.unify_settling(tail, &value)?;
                    break;
                }
            }
            let (pf, pt) = align(cx, &pf, &pt)?;
            if same_shape(cx, &pf, &pt)? {
                return Ok(term);
            }
            // Two rows that may be partial, by the same index: `translateD`,
            // which is `translate` once the index is `Total` and `mapSig`
            // once it's `MayDiverge` (docs/proposals/partial-handlers.md
            // §4.2, D1255).
            let m = mapping(cx, &pf, &pt)?;
            let (rf, rt) = (row_value(cx, &pf)?, row_value(cx, &pt)?);
            call(
                cx,
                Builtin::TranslateD,
                std::slice::from_ref(t),
                vec![
                    cx.quote_folded(&df)?,
                    cx.quote_folded(&rf)?,
                    cx.quote_folded(&rt)?,
                    m,
                    term,
                ],
            )
        }
    }
}

/// A partial computation (`term`) where the row is a bare `{e}` whose
/// divergence is a variable: `e` may be total.
fn partial_in_bare(cx: &Ctx, term: &Term) -> Diagnostic {
    partial_in_total(cx, term)
}

/// A computation in a row `{e}` or `{A | e}` that may be partial (its
/// divergence is a variable), moved into a total row.
fn divergent_in_total(cx: &Ctx) -> Diagnostic {
    cx.error(
        "E-PARTIAL",
        "a computation that might not finish can't run here",
        "this runs a computation in the row `e`, which may be partial",
    )
    .with_kind(Kind::Partial)
    .with_note(
        "a row variable such as `e` in `{e}` or `{A | e}` may stand for a partial row, and \
         partial code can't run in a total row",
    )
}

/// What rows of lambdas whose types aren't written turned out to need, noted
/// where the body didn't fit (`Attempt::lambda_rows`).
#[derive(Clone, Default)]
pub(crate) struct LambdaRows {
    /// What the last row found too narrow lacked.
    lacking: Option<Lacking>,
    /// Where an unknown divergence was last settled as `MayDiverge`: the
    /// partial computation run there.
    ran_partial: Option<Span>,
    /// The last lambda found partial, and what in its body is.
    partial_lambda: Option<(Span, Span)>,
    /// The abilities of the row that last refused one ([`not_allowed`]): by
    /// them [`lambda_not_allowed`] tells a lambda's own row from the row of
    /// something inside it, a local helper with a type of its own.
    refused: Option<Vec<usize>>,
    /// How often these were set, for [`crate::known_arms`].
    set: LambdaRowsSet,
}

/// How often what [`LambdaRows`] holds was set.
#[derive(Clone, Copy, Default)]
pub(crate) struct LambdaRowsSet {
    /// Any of it, to something else: clearing what is clear is no change.
    pub(crate) changes: u64,
    /// Each, to the same too.
    lacking: u64,
    ran_partial: u64,
    partial_lambda: u64,
    refused: u64,
}

/// What a check that is undone left in [`LambdaRows`], to leave it again where
/// the check isn't made ([`crate::known_arms::not_plain_once`]). `None` for
/// what it didn't set.
#[derive(Clone)]
pub(crate) struct LambdaRowsLeft {
    changes: u64,
    lacking: Option<Option<Lacking>>,
    ran_partial: Option<Option<Span>>,
    partial_lambda: Option<Option<(Span, Span)>>,
    refused: Option<Option<Vec<usize>>>,
}

impl LambdaRows {
    pub(crate) fn set(&self) -> LambdaRowsSet {
        self.set
    }

    fn set_lacking(&mut self, to: Option<Lacking>) -> Option<Lacking> {
        self.set.changes += u64::from(self.lacking.is_some() || to.is_some());
        self.set.lacking += 1;
        std::mem::replace(&mut self.lacking, to)
    }

    fn set_ran_partial(&mut self, to: Option<Span>) -> Option<Span> {
        self.set.changes += u64::from(self.ran_partial != to);
        self.set.ran_partial += 1;
        std::mem::replace(&mut self.ran_partial, to)
    }

    fn set_partial_lambda(&mut self, to: Option<(Span, Span)>) {
        self.set.changes += 1;
        self.set.partial_lambda += 1;
        self.partial_lambda = to;
    }

    fn set_refused(&mut self, to: Option<Vec<usize>>) {
        self.set.changes += 1;
        self.set.refused += 1;
        self.refused = to;
    }

    /// What was set since `before`; `None` if a row found too narrow ends in
    /// an unknown or a variable, which is another where the check is asked for
    /// again. One that ends in nothing is no lambda's to widen
    /// ([`RowNeeds::learn`]).
    pub(crate) fn left_since(&self, before: LambdaRowsSet) -> Option<LambdaRowsLeft> {
        let set = self.set;
        let lacking = (set.lacking != before.lacking).then(|| self.lacking.clone());
        if matches!(&lacking, Some(Some(lacking)) if lacking.tail.is_some()) {
            return None;
        }
        Some(LambdaRowsLeft {
            changes: set.changes - before.changes,
            lacking,
            ran_partial: (set.ran_partial != before.ran_partial).then_some(self.ran_partial),
            partial_lambda: (set.partial_lambda != before.partial_lambda)
                .then_some(self.partial_lambda),
            refused: (set.refused != before.refused).then(|| self.refused.clone()),
        })
    }

    /// Leaves `left` again.
    pub(crate) fn leave(&mut self, left: &LambdaRowsLeft) {
        let changes = self.set.changes + left.changes;
        if let Some(lacking) = &left.lacking {
            self.set_lacking(lacking.clone());
        }
        if let Some(ran_partial) = left.ran_partial {
            self.set_ran_partial(ran_partial);
        }
        if let Some(partial_lambda) = left.partial_lambda {
            self.set_partial_lambda(partial_lambda);
        }
        if let Some(refused) = &left.refused {
            self.set_refused(refused.clone());
        }
        self.set.changes = self.set.changes.max(changes);
    }
}

/// What a row had no room for.
#[derive(Clone)]
struct Lacking {
    partial: bool,
    labels: Vec<Label>,
    /// The tail of the row.
    tail: Option<Value>,
    /// What was run there.
    at: Span,
}

/// Notes what `to` lacks to run a computation in `from`, the one at the
/// current position: everything at once, since each time a lambda's row is
/// found to lack something its body is checked again.
fn note_lacking(cx: &Ctx, from: &Row, to: &Row) -> Result<()> {
    // As the row now stands: its tail may have taken an ability since it was
    // read.
    let to = refresh(cx, to)?;
    let row = to.clone();
    let labels = (from.labels.iter())
        .filter(|l| to.position(l.ability).is_none())
        .cloned()
        .collect();
    let lacking = Lacking {
        partial: from.partial && !to.partial,
        labels,
        tail: to.tail,
        at: cx.span,
    };
    (cx.e.attempt.lambda_rows.borrow_mut()).set_lacking(Some(lacking));
    crate::row_joins::note_row(cx, from, &row)
}

/// What a lambda's row must hold besides what its body adds to an unknown
/// one: found by checking the body and failing.
///
/// A row is worked out from what the body runs, in order, and one of those
/// can fix it too early. A computation in a row variable `e` makes the row
/// exactly `{e}`, and an ability performed after it has nowhere to go,
/// though the row is `{Ask | e}` (performed first, it leaves the rest of the
/// row unknown, for `e` to fill). And a row is total until it's known to be
/// partial.
#[derive(Default)]
pub(crate) struct RowNeeds {
    /// What in the body is partial, if the row must be.
    partial: Option<Span>,
    labels: Vec<Label>,
}

impl RowNeeds {
    pub(crate) fn partial(&self) -> bool {
        self.partial.is_some()
    }

    /// Adds what `row`, the lambda's own as its body left it, was last found
    /// to lack, if that is something new: then the body is worth checking
    /// again. `false` when the failure was about something else.
    pub(crate) fn learn(&mut self, cx: &Ctx, row: &Value) -> Result<bool> {
        let lacking = cx.e.attempt.lambda_rows.borrow_mut().set_lacking(None);
        let Some(Lacking {
            partial,
            labels,
            tail: Some(tail),
            at,
        }) = lacking
        else {
            return Ok(false);
        };
        // The row of something inside the body (a handler of its own, a
        // lambda with a type written) isn't this one's to widen.
        let own = decode_row_value(cx, row)?.and_then(|row| row.tail);
        if !matches!(own, Some(own) if cx.conv_now(&own, &tail)?) {
            return Ok(false);
        }
        let mut learnt = false;
        if partial && self.partial.is_none() {
            self.partial = Some(at);
            learnt = true;
        }
        for label in labels {
            if self.labels.iter().all(|l| l.ability != label.ability) {
                self.labels.push(label);
                learnt = true;
            }
        }
        Ok(learnt)
    }

    /// The abilities needed, then `tail`; `None` if there are none. An
    /// ability's arguments are unknowns: those it was performed with may
    /// mention unknowns of the check that failed, undone since.
    ///
    /// While the body around is checked again to put its rows in order, the
    /// row also starts with the abilities the row made here ended with the
    /// first time ([`RowSeed`]). Either way the row is noted ([`RowBirth`]).
    pub(crate) fn row(&self, cx: &Ctx, tail: Value) -> Result<Option<Value>> {
        let (seed, closed) = seeded_abilities(cx, true);
        let mut seeded = seed.clone();
        seeded.retain(|a| self.labels.iter().all(|l| l.ability != *a));
        let unknown = unknown_id(cx, &tail)?;
        if closed {
            cx.unify(&tail, &crate::rows::empty_row_in(cx)?)?;
        }
        let row = self.row_with(cx, &seeded, (!closed).then(|| tail.clone()))?;
        if let Some(unknown) = unknown {
            cx.e.attempt.row_births.borrow_mut().push(RowBirth {
                unknown,
                span: cx.span,
                own: true,
                row: row.clone().unwrap_or(tail),
                seeded: (!seed.is_empty()).then_some(seed),
                beside: Vec::new(),
                moved_open: None,
            });
        }
        Ok(row)
    }

    /// [`Self::row`], with the abilities `seeded` too.
    fn row_with(&self, cx: &Ctx, seeded: &[usize], tail: Option<Value>) -> Result<Option<Value>> {
        if self.labels.is_empty() && seeded.is_empty() {
            return Ok(None);
        }
        let mut labels = Vec::new();
        for &ability in seeded {
            let data = cx.e.tables.abilities[ability].op_data;
            labels.push(Label {
                ability,
                args: crate::check::fresh_telescope(cx, cx.g().data(data).params())?,
            });
        }
        for label in &self.labels {
            let args = if label.ability == REC {
                // The group's own request type, which has no unknowns.
                label.args.clone()
            } else {
                let data = cx.e.tables.abilities[label.ability].op_data;
                crate::check::fresh_telescope(cx, cx.g().data(data).params())?
            };
            labels.push(Label {
                ability: label.ability,
                args,
            });
        }
        labels.sort_by_key(|label| {
            (label.ability != REC).then(|| cx.e.tables.abilities[label.ability].order.clone())
        });
        row_value(
            cx,
            &Row {
                labels,
                tail,
                partial: false,
                div: None,
            },
        )
        .map(Some)
    }
}

/// A row made where none is written: a lambda's own ([`RowNeeds::row`]), or
/// the row argument of a call ([`parameter_row_born`]). It is an unknown,
/// after the abilities it was known to need, and grows as the code performs
/// abilities, each new one going after those it has.
#[derive(Clone)]
pub(crate) struct RowBirth {
    /// The unknown the row ended in: an undo to before it was made takes the
    /// row with it.
    pub(crate) unknown: usize,
    span: Span,
    /// Whether it is a lambda's own row, not a call's row argument.
    own: bool,
    row: Value,
    /// What it was seeded with ([`RowSeed`]), if it was.
    seeded: Option<Vec<usize>>,
    /// For a call's row argument, the abilities the call's own type names
    /// before it: `Fail` for the `e` of `Fail.toResult`'s `{Fail | e}`.
    beside: Vec<usize>,
    /// How many abilities it had when a computation was moved between rows
    /// that end as it did, in an unknown ([`note_moved_open`]).
    moved_open: Option<usize>,
}

/// What a row starts with when its body is checked a second time: the
/// abilities it ended with the first time, in a written row's order. The
/// row is found again by where it is made, as the `nth` made there of those
/// not undone, since the second check numbers its unknowns afresh.
#[derive(Clone, PartialEq)]
pub(crate) struct RowSeed {
    pub(crate) span: Span,
    /// Whether the row is a lambda's own, not a call's row argument.
    own: bool,
    nth: usize,
    abilities: Vec<usize>,
    /// Whether those are all it has, so that no unknown follows them. Only
    /// where `moved_open`: an unknown that comes to nothing makes a move
    /// another term too.
    closed: bool,
    /// Whether it is given for a move made before the row was known
    /// ([`RowBirth::moved_open`]), and not only for its order.
    moved_open: bool,
}

/// What is noted of the row that ends in `unknown` where it was made, but the
/// row itself: the same of two is no reason to check code against one and not
/// the other ([`crate::cases_failed::open_question_of`]).
pub(crate) fn noted_of_row(e: &crate::Elaborator, unknown: usize) -> String {
    let births = e.attempt.row_births.borrow();
    let of_it = births.iter().filter(|birth| birth.unknown == unknown);
    of_it
        .map(|b| format!("{:?}", (b.span, b.own, &b.seeded, &b.beside, b.moved_open)))
        .collect()
}

/// How much is noted of all rows by what is checked with them, which undoing
/// that doesn't take back while the row is there, and the seeds kept of those
/// undone ([`keep_moved_open`]): the first only grows.
pub(crate) fn noted_of_rows(e: &crate::Elaborator) -> (usize, Option<Vec<RowSeed>>) {
    let births = e.attempt.row_births.borrow();
    let noted = (births.iter())
        .map(|birth| usize::from(birth.moved_open.is_some()) + birth.beside.len())
        .sum();
    (noted, e.decl.moved_open.borrow().clone())
}

/// The unknown `value` is, if it is one.
fn unknown_id(cx: &Ctx, value: &Value) -> Result<Option<usize>> {
    Ok(match force(&cx.g(), value.clone())? {
        Value::Neutral(Head::Meta(m), _) => Some(m),
        _ => None,
    })
}

/// The abilities the row about to be made here starts with ([`RowSeed`]):
/// none, but while a body is checked again to put its rows in order.
/// With them, whether they are all it has ([`RowSeed::closed`]).
fn seeded_abilities(cx: &Ctx, own: bool) -> (Vec<usize>, bool) {
    let seeds = cx.e.decl.row_seeds.borrow();
    let here = |span: Span, its_own: bool| span == cx.span && its_own == own;
    if !seeds.iter().any(|seed| here(seed.span, seed.own)) {
        return (Vec::new(), false);
    }
    let births = cx.e.attempt.row_births.borrow();
    let nth = births.iter().filter(|b| here(b.span, b.own)).count();
    (seeds.iter())
        .find(|seed| here(seed.span, seed.own) && seed.nth == nth)
        .map(|seed| (seed.abilities.clone(), seed.closed))
        .unwrap_or_default()
}

/// For `STITCHWORT_RETRY_METRICS=trace`: a line for each seed, saying which
/// row it is for and what the row is to start with.
pub(crate) fn trace_seeds(e: &crate::Elaborator, seeds: &[RowSeed]) {
    if !crate::retries::tracing() {
        return;
    }
    for seed in seeds {
        let names: Vec<&str> = (seed.abilities.iter())
            .map(|&a| e.tables.abilities[a].name.as_str())
            .collect();
        eprintln!(
            "  row_order seed: {} {} at {}: {}",
            if seed.own { "own row" } else { "row argument" },
            seed.nth,
            crate::retries::place(Some(seed.span)),
            names.join(", "),
        );
    }
}

/// After a body was checked again with seeds: whether every row that was
/// given a seed ended holding exactly the seed's abilities; if not, the
/// second check is thrown away. A seed is found by where its row was made,
/// which could be where another row is made in the second check. This
/// catches such a row only when its body performs an ability outside the
/// seed: one whose body performs some of the seed's abilities ends as the
/// seed and passes, wider than its body needs. That is still a row the
/// kernel checked its uses against, and no such case has been made to
/// happen.
pub(crate) fn seeded_rows_hold_their_seeds(e: &crate::Elaborator) -> bool {
    // A copy: reading a row may note what stands beside it (`note_beside`).
    let births = e.attempt.row_births.borrow().clone();
    let Some(first) = births.first() else {
        return true;
    };
    let cx = Ctx::new(e, first.span);
    births.iter().all(|birth| {
        let Some(seeded) = &birth.seeded else {
            return true;
        };
        let Ok(Some(row)) = decode_row_value(&cx, &birth.row) else {
            return false;
        };
        row.labels.len() == seeded.len() && row.labels.iter().all(|l| seeded.contains(&l.ability))
    })
}

/// Notes `unknown`, just made for the row argument of a call
/// ([`RowBirth`]). While the body around is checked again to put its rows
/// in order, it is solved at once as the abilities it ended with the first
/// time and a new unknown, or those alone ([`RowSeed`]).
pub(crate) fn parameter_row_born(cx: &Ctx, unknown: &Term) -> Result<()> {
    let value = cx.eval(unknown)?;
    let Some(id) = unknown_id(cx, &value)? else {
        return Ok(());
    };
    let (seeded, closed) = seeded_abilities(cx, false);
    if !seeded.is_empty() {
        let rest = match closed {
            true => None,
            false => Some(crate::rows::fresh_row(cx)),
        };
        let end = rest.as_ref().map(|rest| cx.eval(rest)).transpose()?;
        if let Some(row) = RowNeeds::default().row_with(cx, &seeded, end)? {
            cx.unify(&value, &row)?;
        }
        if let Some(rest) = &rest {
            crate::rows::note_rest(cx, rest, false);
        }
    }
    cx.e.attempt.row_births.borrow_mut().push(RowBirth {
        unknown: id,
        span: cx.span,
        own: false,
        row: value,
        seeded: (!seeded.is_empty()).then_some(seeded),
        beside: Vec::new(),
        moved_open: None,
    });
    Ok(())
}

/// Notes, on each row that ends in the unknown `tail`, that a computation is
/// being moved between two rows with that tail. The move maps what the tail
/// stands for as one ability. Should it come to stand for `{Sql Shop}`, the
/// same move between rows known from the start maps `Sql Shop` by itself, and
/// on a computation that isn't known the two don't convert (SW-8537).
fn note_moved_open(cx: &Ctx, tail: &Value) -> Result<()> {
    let Some(unknown) = unknown_id(cx, tail)? else {
        return Ok(());
    };
    // A copy: reading a row may note what stands beside it (`note_beside`).
    let rows: Vec<Value> = (cx.e.attempt.row_births.borrow().iter())
        .map(|birth| birth.row.clone())
        .collect();
    for (i, row) in rows.iter().enumerate() {
        let Ok(Some(row)) = decode_row_value(cx, row) else {
            continue;
        };
        if let Some(t) = &row.tail
            && unknown_id(cx, t)? == Some(unknown)
            && let Some(birth) = cx.e.attempt.row_births.borrow_mut().get_mut(i)
        {
            birth.moved_open.get_or_insert(row.labels.len());
        }
    }
    Ok(())
}

/// The rows the body just checked left in another order than a written row
/// has, each with its abilities in that order. A row with no type written
/// grows by the order its abilities are first performed in (`{State Nat,
/// Emit Text}` for a lambda that reads the state before it emits), while a
/// written row, and a row solved against one, is sorted (`{Emit Text, State
/// Nat}`). The two convert by a `translate`, but a proof that compares
/// terms sees two instances of every definition taking the row (SW-7986).
///
/// A row holding the recursion signature of a partial group is left alone.
///
/// So is a call's row argument that repeats an ability the call's type names
/// before it. A handler called where the ability it handles is in the row
/// around has one: `Fail.toResult (() => …)` in a function that may fail
/// takes the whole row around for `e`, `Fail` with it. Given all of that at
/// once, `{Fail | e}` would be refused as naming `Fail` twice, and the whole
/// second check with it (SW-8287). Left alone, `e` is taken from the row
/// around again, which is in order this time if it was given a seed.
pub(crate) fn rows_out_of_order(e: &crate::Elaborator) -> Vec<RowSeed> {
    seeds_for(e, 0, false)
}

/// The seeds for the rows that the unknowns from number `from` on stand for:
/// those left out of order ([`rows_out_of_order`]), and with `moved_open`
/// those that a computation was moved between while the rest of them was
/// unknown ([`note_moved_open`]), whether that came to more abilities or to
/// none: a move out of an open row is another term than one out of the row it
/// comes to.
fn seeds_for(e: &crate::Elaborator, from: usize, moved_open: bool) -> Vec<RowSeed> {
    // A copy: reading a row may note what stands beside it (`note_beside`).
    let births = e.attempt.row_births.borrow().clone();
    let Some(first) = births.first() else {
        return Vec::new();
    };
    let cx = Ctx::new(e, first.span);
    let mut seeds: Vec<RowSeed> = Vec::new();
    let mut made: stitchwort_core::collections::HashMap<(Span, bool), usize> = Default::default();
    for birth in births.iter() {
        let nth = {
            let made = made.entry((birth.span, birth.own)).or_default();
            *made += 1;
            *made - 1
        };
        if birth.unknown < from {
            continue;
        }
        // A row that can't be read is one that isn't out of order.
        let Ok(Some(row)) = decode_row_value(&cx, &birth.row) else {
            continue;
        };
        let abilities: Vec<usize> = row.labels.iter().map(|label| label.ability).collect();
        if abilities.contains(&REC) {
            continue;
        }
        let mut sorted = abilities.clone();
        sorted.sort_by(|&a, &b| (e.tables.abilities[a].order).cmp(&e.tables.abilities[b].order));
        // Its unknown came to more abilities, or to none.
        let settled = moved_open
            && (birth.moved_open).is_some_and(|n| n < abilities.len() || row.tail.is_none());
        if (sorted == abilities && !settled) || birth.beside.iter().any(|a| abilities.contains(a)) {
            continue;
        }
        seeds.push(RowSeed {
            span: birth.span,
            own: birth.own,
            nth,
            abilities: sorted,
            closed: settled && row.tail.is_none(),
            moved_open: settled,
        });
    }
    seeds
}

/// Keeps the seeds of the rows whose unknowns are numbered from `from` on,
/// about to be undone, for [`rows_moved_open`]: a call that fails takes its
/// rows with it, and with them why it failed. Only while a body is checked
/// that can be checked again with them, and only if one of the rows had a
/// computation moved while it was partly unknown.
pub(crate) fn keep_moved_open(e: &crate::Elaborator, from: usize) {
    if e.decl.moved_open.borrow().is_none() {
        return;
    }
    let moved = (e.attempt.row_births.borrow().iter())
        .any(|birth| birth.unknown >= from && birth.moved_open.is_some());
    if !moved {
        return;
    }
    let seeds = seeds_for(e, from, true);
    let mut kept = e.decl.moved_open.borrow_mut();
    let kept = kept.get_or_insert_default();
    for seed in seeds {
        // The last way the row was worked out is the one that stands.
        kept.retain(|k| (k.span, k.own, k.nth) != (seed.span, seed.own, seed.nth));
        kept.push(seed);
    }
}

/// The seeds for the body just checked, which failed: those kept from what
/// it undid ([`keep_moved_open`]) and those of the rows it left. Empty if no
/// computation was moved between rows partly unknown.
pub(crate) fn rows_moved_open(e: &crate::Elaborator) -> Vec<RowSeed> {
    keep_moved_open(e, 0);
    let seeds = (e.decl.moved_open.borrow_mut().as_mut()).map(std::mem::take);
    let seeds = seeds.unwrap_or_default();
    match seeds.iter().any(|seed| seed.moved_open) {
        true => seeds,
        false => Vec::new(),
    }
}

/// Whether the body is checked with something known of its rows from an
/// earlier attempt.
pub(crate) fn rows_given(e: &crate::Elaborator) -> bool {
    !e.decl.row_seeds.borrow().is_empty() || e.decl.outer_rows.get() == OuterRows::Run
}

/// Whether [`rows_moved_open`] would find any, taking none.
pub(crate) fn some_row_moved_open(e: &crate::Elaborator) -> bool {
    keep_moved_open(e, 0);
    let kept = e.decl.moved_open.borrow();
    (kept.iter().flatten()).any(|seed| seed.moved_open)
}

/// Before a lambda's body is checked: what is noted from here on is its own.
/// Returns where the lambda around it, if any, ran something partial, for
/// [`end_lambda_row`].
pub(crate) fn begin_lambda_row(cx: &Ctx) -> Option<Span> {
    let mut noted = cx.e.attempt.lambda_rows.borrow_mut();
    noted.set_lacking(None);
    noted.set_ran_partial(None)
}

/// After a lambda's body is checked: what is noted from here on is the
/// lambda around it's, which had run something partial at `around`.
pub(crate) fn end_lambda_row(cx: &Ctx, around: Option<Span>) {
    (cx.e.attempt.lambda_rows.borrow_mut()).set_ran_partial(around);
}

/// Notes that the lambda at `at` turned out partial, if it did, for the
/// message where it is called ([`settle_let_lambda`]).
pub(crate) fn note_partial_lambda(
    cx: &Ctx,
    at: Span,
    needs: &RowNeeds,
    divergence: Option<&Value>,
) -> Result<()> {
    let partial = match divergence {
        Some(d) => div_state(cx, d)? == DivState::MayDiverge,
        None => false,
    };
    let mut noted = cx.e.attempt.lambda_rows.borrow_mut();
    let cause = needs.partial.or(noted.ran_partial);
    if partial {
        noted.set_partial_lambda(cause.map(|cause| (at, cause)));
    }
    Ok(())
}

/// What makes `value`, a lambda just inferred (or one directly in it, `(x: A)
/// => (y: B) => …`), partial, to be noted beside its name once it's bound
/// (`Ctx::partial_helpers`).
fn partial_cause(cx: &Ctx, value: &Expr) -> Option<Span> {
    let noted = cx.e.attempt.lambda_rows.borrow().partial_lambda;
    noted.and_then(|(at, cause)| {
        let whole = value.span();
        (at.file == whole.file && whole.start <= at.start && at.end <= whole.end).then_some(cause)
    })
}

/// Makes the rows `from` and `to` agree for moving a computation from one
/// into the other: unknown tails solved, abilities the context doesn't list
/// yet added to its unknown tail, and the arguments of the abilities in
/// common unified. Refuses an ability `to` can't have.
fn align(cx: &mut Ctx, from: &Row, to: &Row) -> Result<(Row, Row)> {
    let mut from = refresh(cx, from)?;
    let mut to = refresh(cx, to)?;
    let missing_in = |a: &Row, b: &Row| -> Vec<Label> {
        b.labels
            .iter()
            .filter(|l| a.position(l.ability).is_none())
            .cloned()
            .collect()
    };
    let from_open = match &from.tail {
        Some(t) => is_unknown(cx, t)?,
        None => false,
    };
    let to_open = match &to.tail {
        Some(t) => is_unknown(cx, t)?,
        None => false,
    };
    // The same unknown on both sides (compared without solving anything).
    let meta_of = |row: &Row| -> Result<Option<usize>> {
        Ok(
            match row
                .tail
                .as_ref()
                .map(|t| force(&cx.g(), t.clone()))
                .transpose()?
            {
                Some(Value::Neutral(Head::Meta(m), _)) => Some(m),
                _ => None,
            },
        )
    };
    let same_tail = from_open && to_open && meta_of(&from)? == meta_of(&to)?;
    // An ability `to` can't have, and where inside the computation it is
    // performed.
    let mut refused_inside: Option<(usize, Span)> = None;
    // What `from` performs, before it is given `to`'s abilities too.
    let mut own: Option<Vec<usize>> = None;
    if from_open && to_open && !same_tail {
        own = Some(named_abilities(&from));
        // `{A | ?f}` into `{B | ?t}`: with a fresh `?r`, `?f` is `B∖A | ?r`
        // and `?t` is `A∖B | ?r`.
        let end = |row: &Row| match &row.tail {
            Some(tail) => crate::rows::end_of(cx, tail),
            None => Ok(End::Other),
        };
        let (given, wanted) = (end(&from)?, end(&to)?);
        let said = match (given, &from.tail) {
            (End::Rest, _) => true,
            (End::Parameter, Some(tail)) => crate::rows::was_given(cx, tail)?,
            _ => false,
        };
        let unknown = crate::rows::fresh_row(cx);
        let fresh = cx.eval(&unknown)?;
        let (for_from, for_to) = (missing_in(&from, &to), missing_in(&to, &from));
        extend_with(cx, &from, for_from, fresh.clone())?;
        extend_with(cx, &to, for_to, fresh)?;
        // A parameter given the row of a call inside, itself worked out from
        // what it was given (a handler's), has that one's rest. Given a row
        // nothing says, it has no answer of its own.
        if wanted != End::Other {
            let unsaid = !said || wanted == End::Unsaid;
            crate::rows::note_rest(cx, &unknown, unsaid);
        }
        from = refresh(cx, &from)?;
        to = refresh(cx, &to)?;
    } else if from_open && !same_tail {
        // Read before the unknown is solved: it is what tells the row.
        refused_inside = (from.labels.iter())
            .find(|l| l.ability != REC && to.position(l.ability).is_none())
            .zip(from.tail.as_ref())
            .and_then(|(l, tail)| {
                let at = crate::row_moves::performed_at(cx, tail, l.ability)?;
                Some((l.ability, at))
            });
        solve_tail(cx, &from, &to)?;
        from = refresh(cx, &from)?;
    } else {
        // Abilities the context doesn't list yet go into its unknown tail.
        let missing = missing_in(&to, &from);
        if let (true, None, Some(tail)) = (to_open && missing.is_empty(), &from.tail, &to.tail) {
            crate::rows::note_given(cx, tail)?;
        }
        if let Some(first) = missing.first() {
            if same_tail {
                return Err(not_allowed(cx, first, &to));
            }
            match extend(cx, &to, missing.clone())? {
                Some(wider) => to = wider,
                None => {
                    note_lacking(cx, &from, &to)?;
                    return Err(not_allowed(cx, first, &to));
                }
            }
        }
    }
    for label in &from.labels {
        match to.position(label.ability) {
            Some(p) => agree(cx, label, &to.labels[p])?,
            None => {
                let mut error = not_allowed(cx, label, &to);
                if let Some((_, at)) = refused_inside.filter(|(a, _)| *a == label.ability) {
                    let call = cx.span;
                    error.detail_mut().performed_at = Some(PerformedAt { call, at });
                }
                return Err(error);
            }
        }
    }
    let (from, to) = (refresh(cx, &from)?, refresh(cx, &to)?);
    note_performed(cx, &from, &to);
    let all = named_abilities(&from);
    crate::row_moves::note(cx, own.unwrap_or_else(|| all.clone()), all, &to);
    Ok((from, to))
}

/// Notes for `L-UNUSED-ABILITY` that a computation in `from` moved into
/// `to`, when `to` has no variable: it may be a definition's own row. A
/// `from` with a variable left may perform any of `to`'s abilities. The
/// recursion label a partial group's bodies are checked with ([`REC`]) is
/// the checker's own, not an ability the definition names.
fn note_performed(cx: &Ctx, from: &Row, to: &Row) {
    note_performed_at(cx, from, to, depth(cx));
}

/// How many lambdas deep in its definition's first computation `cx` is
/// ([`Ctx::fn_depth`]): before it, still at the definition's own level.
fn depth(cx: &Ctx) -> usize {
    cx.fn_depth.unwrap_or(0)
}

/// [`note_performed`] into a row `depth` lambdas deep.
fn note_performed_at(cx: &Ctx, from: &Row, to: &Row, depth: usize) {
    if to.tail.is_some() || !cx.e.lints_record_facts() {
        return;
    }
    let into = named_abilities(to);
    if from.tail.is_some() {
        cx.e.note_lint_performed(&into, &into, depth);
    } else {
        cx.e.note_lint_performed(&into, &named_abilities(from), depth);
    }
}

/// The abilities of `row` a definition can name: not [`REC`].
fn named_abilities(row: &Row) -> Vec<usize> {
    (row.labels.iter())
        .map(|l| l.ability)
        .filter(|&a| a != REC)
        .collect()
}

/// Notes for `L-UNUSED-ABILITY` what a handler of `handled` passes on: the
/// other abilities its body performed in `inner` reach `out`. Reads only:
/// what it can't read is not noted.
fn note_handled(cx: &Ctx, handled: usize, inner: &Row, out: &Row) {
    if !cx.e.lints_record_facts() {
        return;
    }
    let (Ok(inner), Ok(out)) = (refresh(cx, inner), refresh(cx, out)) else {
        return;
    };
    if inner.tail.is_some() || out.tail.is_some() {
        return;
    }
    let depth = depth(cx);
    let performed = cx.e.lint_performed(&named_abilities(&inner), depth);
    let passed: Vec<usize> = (performed.into_iter())
        .filter(|&ability| ability != handled)
        .collect();
    cx.e.note_lint_performed(&named_abilities(&out), &passed, depth);
}

/// Notes for `L-UNUSED-ABILITY` that a value of type `found` was given as
/// it is where one of type `expected` was: a computation, or a function
/// whose result is one. What `found`'s row has may be performed where
/// `expected`'s runs. Reads only: what it can't read is not noted.
///
/// A row past `k` parameters of `expected` is `k` lambdas deeper, once in a
/// computation ([`Ctx::fn_depth`]). A `found` whose row is past more
/// parameters than `expected`'s is a function given as a value there
/// (`x => …` where `{Fail} (Nat → {Fail} Nat)` is expected): it performs
/// nothing in `expected`'s row.
pub(crate) fn note_passed(cx: &Ctx, found: &Value, expected: &Value) {
    if !cx.e.lints_record_facts() {
        return;
    }
    // The row and how many parameters precede it; `Some(None)` for a type
    // that is no computation, `None` for one that can't be told yet.
    let row_of = |ty: &Value| -> Option<Option<(Row, usize)>> {
        let read = || -> Result<Option<Option<(Row, usize)>>> {
            let mut ty = force(&cx.g(), ty.clone())?;
            let start = cx.level();
            let mut level = start;
            loop {
                if comp_headed(cx, &ty) {
                    return match comp_parts_at(cx, level, &ty)? {
                        Some((row, _)) => Ok(Some(Some((refresh(cx, &row)?, level - start)))),
                        None => Ok(None),
                    };
                }
                match ty {
                    Value::Pi(_, _, _, cod, binder) => {
                        ty = force(&cx.g(), cod.open(&cx.g(), level, binder)?)?;
                        level += 1;
                    }
                    Value::Neutral(Head::Meta(_), _) => return Ok(None),
                    _ => return Ok(Some(None)),
                }
            }
        };
        read().ok().flatten()
    };
    let Some(Some((to, params))) = row_of(expected) else {
        return;
    };
    let depth = match cx.fn_depth {
        Some(depth) => depth + params,
        None => 0,
    };
    match row_of(found) {
        Some(Some((_, more))) if more > params => {}
        Some(Some((from, _))) => note_performed_at(cx, &from, &to, depth),
        Some(None) => {}
        None => note_performed_at(cx, &to, &to, depth),
    }
}

/// [`lift`] for two rows without divergence indices.
fn lift_plain(cx: &mut Ctx, term: Term, from: Row, to: &Row, t: &Value) -> Result<Term> {
    if from.partial && !to.partial {
        note_lacking(cx, &from, to)?;
        return Err(partial_in_total(cx, &term));
    }
    // A computation in a bare row `{f}` is a `CompIn f t`: what it is
    // depends on what `f` turns out to be (see below).
    let was_bare = from.is_bare();
    let (from, to) = align(cx, &from, to)?;
    let to = &to;
    let mut term = term;
    if was_bare {
        if from.labels.is_empty() && from.tail.is_none() {
            // `CompIn Empty t` is `t`: a plain value.
            return done(cx, to, t, term);
        }
        if from.is_bare() && !(to.is_bare() && same_shape(cx, &from, to)?) {
            // `CompIn f t` as a tree, to move into `to`.
            let tail = from.tail.as_ref().expect("bare");
            term = call(
                cx,
                Builtin::LiftIn,
                std::slice::from_ref(t),
                vec![cx.quote_folded(tail)?, term],
            )?;
        }
        // Otherwise `f` is a row with abilities, so `CompIn f t` is that
        // row's `Comp` already.
    }
    let unmoved = same_shape(cx, &from, to)?;
    let widens = !unmoved
        && !from.partial
        && !to.partial
        && from.tail.is_none()
        && to.tail.is_some()
        && !from.labels.is_empty()
        && from.labels.len() == to.labels.len()
        && from
            .labels
            .iter()
            .zip(&to.labels)
            .all(|(x, y)| x.ability == y.ability);
    let moved = if unmoved {
        term
    } else if widens {
        // `{A, B}` into `{A, B | e}`: `widenIn`, which is the computation
        // itself once `e` is the empty row, so where the move happened
        // leaves no trace then (docs/proposals/delayed-translate.md).
        let m = mapping(cx, &from, to)?;
        let tail = to.tail.as_ref().expect("checked above");
        widen(cx, &from, t, cx.quote_folded(tail)?, m, term)?
    } else {
        let m = mapping(cx, &from, to)?;
        call(
            cx,
            if from.partial {
                Builtin::MapSig
            } else {
                Builtin::Translate
            },
            &[
                ops(cx, &from)?,
                res(cx, &from)?,
                ops(cx, to)?,
                res(cx, to)?,
                t.clone(),
            ],
            vec![m, term],
        )?
    };
    if to.partial && !from.partial {
        return call(
            cx,
            Builtin::Lift,
            &[ops(cx, to)?, res(cx, to)?, t.clone()],
            vec![moved],
        );
    }
    if to.is_bare() && !unmoved {
        // Moved into the tree form of `{e}`: back to `CompIn e t`.
        let tail = to.tail.as_ref().expect("bare");
        return call(
            cx,
            Builtin::LowerIn,
            std::slice::from_ref(t),
            vec![cx.quote_folded(tail)?, moved],
        );
    }
    Ok(moved)
}

/// `Plus A (Plus B … end)` for the abilities `labels`.
fn ops_ending(cx: &Ctx, labels: &[Label], end: Value) -> Result<Value> {
    let plus = data(cx, Builtin::Plus)?;
    let mut value = end;
    for label in labels.iter().rev() {
        value = Value::Data(plus, vec![label_ops(cx, label), value].into());
    }
    Ok(value)
}

/// `PlusRes resA (PlusRes resB … end_res)` for the abilities `labels`, whose
/// operations end in `end_ops`.
fn res_ending(cx: &Ctx, labels: &[Label], end_ops: Value, end_res: Value) -> Result<Value> {
    let g = cx.g();
    let plus_res = def(cx, Builtin::PlusRes)?;
    let mut value = end_res;
    for i in (0..labels.len()).rev() {
        let rest_ops = ops_ending(cx, &labels[i + 1..], end_ops.clone())?;
        let mut f = Value::Neutral(Head::Def(plus_res), Spine::new());
        f = stitchwort_core::value::apply_icit(&g, f, label_ops(cx, &labels[i]), Icit::Implicit)?;
        f = stitchwort_core::value::apply_icit(&g, f, rest_ops, Icit::Implicit)?;
        f = apply(&g, f, label_res(cx, &labels[i])?)?;
        value = apply(&g, f, value)?;
    }
    Ok(value)
}

/// `widenIn [t] pre preRes tail m term`: `term`, a computation in the closed
/// row `from`, moved by `m` into `from`'s abilities followed by `tail`.
fn widen(cx: &Ctx, from: &Row, t: &Value, tail: Term, m: Term, term: Term) -> Result<Term> {
    let level = cx.level();
    let quote_at = |depth: usize, v: &Value| crate::check::quote_folded(&cx.g(), level + depth, v);
    // `t => Plus A (Plus B … t)`.
    let pre_body = ops_ending(cx, &from.labels, Value::var_unmarked(level))?;
    let pre = Term::Lam(
        "t".into(),
        Icit::Explicit,
        Rc::new(quote_at(1, &pre_body)?),
        ProofMark::Unknown,
    );
    // `t r => PlusRes resA (PlusRes resB … r)`.
    let pre_res_body = res_ending(
        cx,
        &from.labels,
        Value::var_unmarked(level),
        Value::var_unmarked(level + 1),
    )?;
    let pre_res = Term::Lam(
        "t".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "r".into(),
            Icit::Explicit,
            Rc::new(quote_at(2, &pre_res_body)?),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    call(
        cx,
        Builtin::WidenIn,
        std::slice::from_ref(t),
        vec![pre, pre_res, tail, m, term],
    )
}

/// `c` then `next`, in `row`: `bind`, `bindD` in a partial row, or
/// `bindIn e` in a bare row `{e}`. `c` returns an `a`, `next` a `b`.
fn bind_term(cx: &Ctx, row: &Row, a: Value, b: Value, c: Term, next: Term) -> Result<Term> {
    let row = &settle_div(cx, row.clone())?;
    if let Some(d) = &row.div {
        let rv = row_value(cx, &row.without_div())?;
        return call(
            cx,
            Builtin::BindDv,
            &[a, b],
            vec![cx.quote_folded(d)?, cx.quote_folded(&rv)?, c, next],
        );
    }
    if row.is_bare() {
        let tail = row.tail.as_ref().expect("a bare row has a tail");
        return call(
            cx,
            Builtin::BindIn,
            &[a, b],
            vec![cx.quote_folded(tail)?, c, next],
        );
    }
    let name = if row.partial {
        Builtin::BindD
    } else {
        Builtin::Bind
    };
    call(
        cx,
        name,
        &[ops(cx, row)?, res(cx, row)?, a, b],
        vec![c, next],
    )
}

/// Re-reads a row whose tail may have been solved since it was read.
fn refresh(cx: &Ctx, row: &Row) -> Result<Row> {
    let row = settle_div(cx, row.clone())?;
    if row.tail.is_none() {
        return Ok(row);
    }
    let ty = cx.eval(&cx.quote_folded(&ops(cx, &row)?)?)?;
    Ok(match decode(cx, &ty)? {
        Some(fresh) => Row {
            partial: row.partial,
            div: row.div.clone(),
            ..fresh
        },
        None => row,
    })
}

/// The row of `ty`, a computation type, if it still ends in an unknown: what
/// it comes to is read later, with [`has_more_than`].
pub(crate) fn row_to_come(cx: &Ctx, ty: &Value) -> Result<Option<Value>> {
    match comp_parts(cx, ty)? {
        Some((row, _)) if !row.partial => match &row.tail {
            Some(tail) if is_unknown(cx, tail)? => Ok(Some(row_value(cx, &row)?)),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// The abilities a call of a function of type `ty` performs, given its first
/// explicit argument. An unknown after them is left out: it comes to what the
/// function is used with. `None` if a row variable is among them.
pub(crate) fn abilities_of_call(cx: &Ctx, ty: &Value) -> Result<Option<Vec<usize>>> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    while let Value::Pi(_, icit, dom, cod, _) = &ty {
        let explicit = *icit == Icit::Explicit;
        let arg = match explicit {
            true => cx.fresh_var(dom),
            false => cx.eval(&cx.fresh_meta_of(dom))?,
        };
        ty = force(&g, cod.apply(&g, arg)?)?;
        if explicit {
            break;
        }
    }
    let Some((row, _)) = comp_parts(cx, &ty)? else {
        return Ok(Some(Vec::new()));
    };
    if let Some(tail) = &row.tail
        && !is_unknown(cx, tail)?
    {
        return Ok(None);
    }
    Ok(Some(row.labels.iter().map(|l| l.ability).collect()))
}

/// Whether `row` ([`row_to_come`]), now that it is known, has more in it than
/// `abilities`: another ability, or a row variable.
pub(crate) fn has_more_than(
    e: &crate::Elaborator,
    at: Span,
    row: &Value,
    abilities: &[usize],
) -> bool {
    let cx = Ctx::new(e, at);
    let Ok(Some(row)) = decode_row_value(&cx, row) else {
        return false;
    };
    let variable = match &row.tail {
        Some(tail) => is_unknown(&cx, tail).is_ok_and(|unknown| !unknown),
        None => false,
    };
    variable || row.labels.iter().any(|l| !abilities.contains(&l.ability))
}

fn is_unknown(cx: &Ctx, value: &Value) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), value.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ))
}

/// Whether `row` is a bare row `{?e}` whose row is still unknown: the row
/// rule's to decide (`unify::row_rule`), or to put aside, never a coercion's.
fn unknown_bare(cx: &Ctx, row: &Row) -> Result<bool> {
    if row.div.is_some() {
        // `CompD ?d ?e T`, or `CompD ?d Empty T` once the row is known.
        return Ok(unknown_div(cx, row)?
            && row.labels.is_empty()
            && !row.partial
            && match &row.tail {
                Some(tail) => is_unknown(cx, tail)?,
                None => true,
            });
    }
    match &row.tail {
        Some(tail) if row.is_bare() => is_unknown(cx, tail),
        _ => Ok(false),
    }
}

/// `T`, for a type `CompIn ?e T` whose row is still unknown; `None` for any
/// other type. What a value of that type is made of is `T`'s: the row rule
/// settles `?e` once the value's type is compared with it.
pub fn unknown_bare_value(cx: &Ctx, ty: &Value) -> Result<Option<Value>> {
    Ok(match comp_parts(cx, ty)? {
        Some((row, t)) if unknown_bare(cx, &row)? => Some(t),
        _ => None,
    })
}

/// What [`unknown_bare_value`] has still to know of `ty`: the unknown that is
/// its row, or else its divergence. `None` where that gives `None`.
pub(crate) fn unknown_row(cx: &Ctx, ty: &Value) -> Result<Option<usize>> {
    let Some((row, _)) = comp_parts(cx, ty)? else {
        return Ok(None);
    };
    if !unknown_bare(cx, &row)? {
        return Ok(None);
    }
    for part in [row.tail, row.div].into_iter().flatten() {
        if let Value::Neutral(Head::Meta(m), _) = force(&cx.g(), part)? {
            return Ok(Some(m));
        }
    }
    Ok(None)
}

/// Settles the row of `ty`, a `CompIn ?e T` whose row is still unknown, as
/// the empty one, so `ty` is `T`; anything else is left alone. For a value
/// of a pure context, which can't be a computation (`check::pure_first`).
pub fn settle_empty(cx: &Ctx, ty: &Value) -> Result<()> {
    settle_empty_at(cx, cx.level(), ty)
}

/// [`settle_empty`] for a type with `level` variables in scope
/// ([`comp_parts_at`]) whose row is made in `cx`.
fn settle_empty_at(cx: &Ctx, level: usize, ty: &Value) -> Result<()> {
    if let Some((row, _)) = comp_parts_at(cx, level, ty)?
        && unknown_bare(cx, &row)?
    {
        if let Some(d) = &row.div {
            cx.unify_settling(d, &div_ctor(cx, Builtin::DivTotal)?)?;
        }
        if let Some(tail) = &row.tail {
            cx.unify_settling(tail, &crate::rows::empty_row_in(cx)?)?;
        }
    }
    Ok(())
}

/// Before a case split on variable `level`, with `goal` a computation whose
/// row is still unknown: the unknown (and its divergence index) can't depend
/// on `level`, so the split's substitution leaves it as it is. Otherwise
/// each arm's row would be the unknown applied to that arm's constructor
/// (`?e k` becoming `?e 0`), which can't be solved as the row of the
/// abilities the arm performs (SW-838). A row is an index programs can't
/// compute, so no solution needs the matched value.
///
/// The goal's type of values, when it is still unknown (the result of a
/// lambda with no written type whose body performs abilities, as in
/// `let h := (x: Nat) => match k with | 0 => g x | n => g n`), is pruned of
/// `level` too (SW-869): the same unknown a `match` inferred without a goal
/// gets (`matching::unknown_type`, docs/proposals/syntax-conveniences.md
/// §4.4), compared with every arm's type. Left applied to `level`, each arm
/// would see it applied to its constructor (`?t 0 x`), which no type solves.
pub fn unpin_goal(cx: &Ctx, goal: &Value, level: usize) -> Result<()> {
    let result = match comp_parts(cx, goal)? {
        Some((row, result)) => {
            for v in row.tail.iter().chain(&row.div) {
                crate::unify::prune_variable(&cx.u(), v, level)?;
            }
            result
        }
        None => goal.clone(),
    };
    crate::unify::prune_variable(&cx.u(), &result, level)?;
    Ok(())
}

/// `term` and its type `ty`, elaborated from `value`, bound by `let`: when
/// `value` is a lambda whose result is a computation in a row still unknown
/// (its body only calls effect-polymorphic functions with pure callbacks), the
/// row is the empty one, so the function is pure and its calls are plain
/// calls, as a definition's would be.
fn settle_let_lambda(cx: &Ctx, value: &Expr, term: Term, ty: Value) -> Result<(Term, Value)> {
    if !matches!(value, Expr::Lam(..) | Expr::TypedLam(..)) {
        return Ok((term, ty));
    }
    let g = cx.g();
    let mut level = cx.level();
    let mut rest = force(&g, ty.clone())?;
    while let Value::Pi(_, _, dom, cod, _) = rest {
        rest = force(&g, cod.apply(&g, cx.var_at(level, &dom))?)?;
        level += 1;
    }
    let Some((row, _)) = comp_parts_at(cx, level, &rest)? else {
        return proving_plainly(cx, term, ty);
    };
    if !unknown_bare(cx, &row)? {
        return Ok((term, ty));
    }
    // The row is made outside the parameters, so it's settled where the
    // lambda stands.
    crate::rows::settling_empty(cx, || settle_empty_at(cx, level, &rest))?;
    proving_plainly(cx, term, cx.eval(&cx.quote_folded(&ty)?)?)
}

/// `lambda` and its type `ty`, whose row is known to be empty: an inferred
/// lambda is annotated with its type as it was before, and where the result
/// there is `CompIn ?e P`, with `P` a proposition, or not known yet and so
/// perhaps one, it is annotated with `ty` as it is now, whose result is `P`.
/// The two are equal, but `CompIn` takes a `Type`, so the kernel refuses the
/// first (`Elaborator::proved_at_empty_row` is the same for a `match`'s goal).
fn proving_plainly(cx: &Ctx, lambda: Term, ty: Value) -> Result<(Term, Value)> {
    let g = cx.g();
    let (Some(comp_in), Term::Ann(inner, written)) =
        (g.env.registry().def(Builtin::CompIn), lambda.strip_loc())
    else {
        return Ok((lambda, ty));
    };
    let mut result = written.strip_loc();
    while let Term::Pi(_, _, _, cod, _) = result {
        result = cod.strip_loc();
    }
    if !matches!(result.spine().0, Term::Def(id) if *id == comp_in) {
        return Ok((lambda, ty));
    }
    let mut level = cx.level();
    let mut rest = force(&g, ty.clone())?;
    while let Value::Pi(_, _, dom, cod, _) = rest {
        rest = force(&g, cod.apply(&g, cx.var_at(level, &dom))?)?;
        level += 1;
    }
    let unknown = matches!(rest, Value::Neutral(Head::Meta(_), _));
    if !unknown && !crate::rewrite::is_proof_type(cx, &rest)? {
        return Ok((lambda, ty));
    }
    let plain = Term::Ann(inner.clone(), Rc::new(cx.quote_folded(&ty)?));
    Ok((plain, ty))
}

/// The rows not known yet before `value`, a `let`'s with no type written, if
/// it is a lambda: for [`note_let_rows`].
#[inline(never)]
fn rows_before_let(cx: &Ctx, ann: Option<&Expr>, value: &Expr) -> Result<Vec<RowMeta>> {
    match value {
        Expr::Lam(..) | Expr::TypedLam(..) if ann.is_none() => crate::rows::unsettled(cx),
        _ => Ok(Vec::new()),
    }
}

/// Notes the `let` of `name` if elaborating its lambda settled as empty one
/// of the rows `before`, which the code around has yet to work out: that of
/// `answer`, in `answer => let service := () => answer (); …`. It is then
/// empty for everything it is the row of, which the body may fail by
/// ([`explain_let_rows`]).
#[inline(never)]
fn note_let_rows(cx: &Ctx, name: &AstName, before: Vec<RowMeta>) -> Result<()> {
    if before.is_empty() || !crate::rows::any_emptied(cx, &before)? {
        return Ok(());
    }
    let mut noted = cx.e.decl.let_rows.borrow_mut();
    if !noted.iter().any(|n| n.span == name.span) {
        noted.push(name.clone());
    }
    Ok(())
}

/// Adds to `d`, the error of a body, the `let`s in it taken to perform
/// nothing that may have been meant to ([`note_let_rows`]). Not to an
/// error with a cause of its own, such as a name not found or a false goal.
pub(crate) fn explain_let_rows(e: &crate::Elaborator, d: Diagnostic) -> Diagnostic {
    let noted = e.decl.let_rows.take();
    if d.kind != Kind::Other {
        return d;
    }
    noted.into_iter().fold(d, |d, name| {
        d.with_label(name.span, "taken to perform nothing").with_note(format!(
            "`{0}` has no type written, and what it calls has abilities that aren't known there, \
             so both are taken to perform nothing; if they perform something, write the type, \
             with the abilities: `let {0}: … → {{…}} … := …`",
            name.text
        ))
    })
}

/// Closes `row`, the row a lambda's body worked out, if it has abilities
/// and ends in an unknown: the row is the abilities the body performs, as
/// if written. A row with no abilities is left for the lambda's uses, or
/// defaulting, to settle.
///
/// Closing here can cut short a comparison still kept for later: it could
/// have added an ability to the tail, which closing to `{A}` then forbids.
/// No program is known to break because of this, so the closing is accepted
/// for now; see docs/proposals/row-settling-order.md.
pub fn close_inferred_row(cx: &Ctx, row: &Value) -> Result<()> {
    if let Some(row) = decode_row_value(cx, row)?
        && !row.labels.is_empty()
    {
        close_tail(cx, &row)?;
    }
    Ok(())
}

/// Closes `row`, the row of a lambda whose body was checked again as partial
/// (`check::infer::with_own_row`), if it ends in an unknown. The unknown may
/// depend on the variables in scope, so left open it would come apart where
/// one of them is replaced: in the arm of a `match`, or in a call that gives
/// the lambda around this one its argument.
///
/// Not for a lambda found partial at once, where a divergence index is in
/// scope: its row stays open, since a later use may need it wider (`{Partial |
/// e}` beside a callback in `e`).
pub(crate) fn close_partial_row(cx: &Ctx, row: &Value) -> Result<()> {
    if let Some(row) = decode_row_value(cx, row)? {
        close_tail(cx, &row)?;
    }
    Ok(())
}

/// Solves the tail of `row` as the empty row, if it is an unknown.
fn close_tail(cx: &Ctx, row: &Row) -> Result<()> {
    if let Some(tail) = &row.tail
        && is_unknown(cx, tail)?
    {
        cx.unify_settling(tail, &crate::rows::empty_row_in(cx)?)?;
    }
    Ok(())
}

/// The type of divergence indices, if a variable in scope is one: a row
/// variable of the definition may stand for a partial row (D1214, D1255).
pub fn divergence_in_scope(cx: &Ctx) -> Result<Option<Value>> {
    let Some(index) = cx.g().env.registry().data(Builtin::Divergence) else {
        return Ok(None);
    };
    for ty in &cx.types {
        if let Value::Data(d, _) = force(&cx.g(), ty.clone())?
            && d == index
        {
            return Ok(Some(ty.clone()));
        }
    }
    Ok(None)
}

/// Settles `divergence`, whether a lambda's body in `row` may be partial,
/// once the body is checked. If the body ran nothing that may be partial,
/// the lambda is total. While `row` is unknown too, both are left for the
/// lambda's uses, or defaulting, as [`close_inferred_row`] leaves the row.
///
/// A body that ran a computation in a row variable `e` is partial just when
/// `e` is. That may be more than the rest of the definition can take (a
/// data type's field, say, holds only total code), so a failure after this
/// has the definition checked again with `e` total (D1215).
pub fn close_inferred_divergence(cx: &Ctx, row: &Value, divergence: &Value) -> Result<()> {
    match div_state(cx, divergence)? {
        DivState::Unknown if !is_unknown(cx, row)? => {
            cx.unify_settling(divergence, &div_ctor(cx, Builtin::DivTotal)?)?;
        }
        DivState::Rigid => cx.e.attempt.note_rigid_divergence(),
        DivState::Unknown | DivState::Total | DivState::MayDiverge => {}
    }
    Ok(())
}

/// If `row` ends in an unknown, adds `extra` to it, keeping it open for
/// more (the unknown becomes `extra` and a fresh unknown). Returns the
/// wider row.
fn extend(cx: &mut Ctx, row: &Row, extra: Vec<Label>) -> Result<Option<Row>> {
    let end = match &row.tail {
        Some(tail) if is_unknown(cx, tail)? => crate::rows::end_of(cx, tail)?,
        _ => return Ok(None),
    };
    let fresh = crate::rows::fresh_row(cx);
    let rest = cx.eval(&fresh)?;
    if !extend_with(cx, row, extra, rest)? {
        return Ok(None);
    }
    if matches!(end, End::Parameter | End::Rest) {
        crate::rows::note_rest(cx, &fresh, false);
    }
    Ok(Some(refresh(cx, row)?))
}

/// Solves `row`'s unknown tail as `extra` followed by `tail`.
fn extend_with(cx: &mut Ctx, row: &Row, extra: Vec<Label>, tail: Value) -> Result<bool> {
    let Some(old) = &row.tail else {
        return Ok(false);
    };
    let added = Row {
        labels: extra,
        tail: Some(tail),
        partial: false,
        div: None,
    };
    let value = row_value(cx, &added)?;
    cx.unify(old, &value)
}

/// A `SigMap` from row `from` into row `to`, whose abilities include all of
/// `from`'s (with the same tail, if `from` has one).
fn mapping(cx: &mut Ctx, from: &Row, to: &Row) -> Result<Term> {
    let mut m = match &from.tail {
        None => call(
            cx,
            Builtin::SigFromNo,
            &[ops(cx, to)?, res(cx, to)?],
            Vec::new(),
        )?,
        Some(t) => {
            let same = match to.tail.as_ref() {
                Some(u) => cx.unify(t, u)?,
                None => false,
            };
            if same {
                note_moved_open(cx, t)?;
            }
            if !same && is_unknown(cx, t)? {
                return Err(cx
                    .error(
                        "E-ABILITY",
                        "this may perform abilities that aren't allowed here",
                        "which abilities it may perform couldn't be worked out",
                    )
                    .with_kind(Kind::Ability)
                    .with_note(
                        "if this calls a local helper with no type, write the helper's type: \
                         `let helper: Nat → {Partial} Nat := …`",
                    ));
            }
            if !same {
                let error = cx
                    .error(
                        "E-ABILITY",
                        "this may perform abilities that aren't allowed here",
                        "its row variable isn't part of the enclosing function's abilities",
                    )
                    .with_kind(Kind::Ability);
                return Err(match &cx.row_around {
                    Some(around) if around.tail.is_some() => error.with_told_if_run(),
                    _ => error,
                });
            }
            injection(cx, to, to.labels.len())?
        }
    };
    for (j, label) in from.labels.iter().enumerate().rev() {
        let pos = to.position(label.ability).expect("checked by the caller");
        let rest = from.suffix(j + 1);
        let inj = injection(cx, to, pos)?;
        m = call(
            cx,
            Builtin::SigCase,
            &[
                label_ops(cx, label),
                ops(cx, &rest)?,
                ops(cx, to)?,
                label_res(cx, label)?,
                res(cx, &rest)?,
                res(cx, to)?,
            ],
            vec![inj, m],
        )?;
    }
    Ok(m)
}

/// The mapping of position `pos` of `to` (an ability, or the tail if `pos`
/// is the number of abilities) into `to`.
fn injection(cx: &Ctx, to: &Row, pos: usize) -> Result<Term> {
    let k = to.labels.len();
    let right = |j: usize| -> Result<Term> {
        let x = &to.labels[j];
        let rest = to.suffix(j + 1);
        call(
            cx,
            Builtin::SigRight,
            &[
                label_ops(cx, x),
                ops(cx, &rest)?,
                label_res(cx, x)?,
                res(cx, &rest)?,
            ],
            Vec::new(),
        )
    };
    // `m` maps `(src_ops, src_res)` into `to.suffix(start)`.
    let (mut m, src_ops, src_res, start) = if pos == k {
        if k == 0 {
            let id = call(
                cx,
                Builtin::SigId,
                &[ops(cx, to)?, res(cx, to)?],
                Vec::new(),
            )?;
            return Ok(id);
        }
        let tail = to.suffix(k);
        (right(k - 1)?, ops(cx, &tail)?, res(cx, &tail)?, k - 1)
    } else {
        let x = &to.labels[pos];
        let rest = to.suffix(pos + 1);
        let left = call(
            cx,
            Builtin::SigLeft,
            &[
                label_ops(cx, x),
                ops(cx, &rest)?,
                label_res(cx, x)?,
                res(cx, &rest)?,
            ],
            Vec::new(),
        )?;
        (left, label_ops(cx, x), label_res(cx, x)?, pos)
    };
    for j in (0..start).rev() {
        let mid = to.suffix(j + 1);
        let outer = to.suffix(j);
        m = call(
            cx,
            Builtin::SigCompose,
            &[
                src_ops.clone(),
                src_res.clone(),
                ops(cx, &mid)?,
                res(cx, &mid)?,
                ops(cx, &outer)?,
                res(cx, &outer)?,
            ],
            vec![m, right(j)?],
        )?;
    }
    Ok(m)
}

// Rows in types

/// Elaborates `{abilities | tail} ty` as a type.
pub fn effect_type(
    cx: &mut Ctx,
    row: &stitchwort_syntax::ast::Row,
    ty: &Expr,
) -> Result<(Term, stitchwort_core::Sort)> {
    let (result, sort) = check_type(cx, ty)?;
    if row.abilities.is_empty() && row.tail.is_none() {
        return Ok((result, sort));
    }
    let searching = cx.e.decl.search_rows.borrow().is_some();
    if (open_row(row) || (searching && row.is_bare_tail()))
        && let Some(open) = open_row_type(cx, row, &result, sort)?
    {
        return Ok(open);
    }
    let mut labels: Vec<Label> = Vec::new();
    let mut partial = false;
    for ability in &row.abilities {
        // `Partial` is a mode, not an ability: it makes the type a `Delay`.
        if let Expr::Var(name) = ability
            && name.text == "Partial"
        {
            if partial {
                return Err(cx
                    .error("E-DUPLICATE", "`Partial` appears twice in this row", "here")
                    .with_note("a row has each ability at most once"));
            }
            partial = true;
            continue;
        }
        let label = ability_label(cx, ability)?;
        if labels.iter().any(|l| l.ability == label.ability) {
            let error = cx
                .error(
                    "E-DUPLICATE",
                    format!("`{}` appears twice in this row", ability_name(cx, &label)),
                    "here",
                )
                .with_note("a row has each ability at most once");
            let shown = (labels.iter().find(|l| l.ability == label.ability)).and_then(|first| {
                Some((cx.show(first.args.first()?), cx.show(label.args.first()?)))
            });
            let types = shown.as_ref().map(|(a, b)| (a.as_str(), b.as_str()));
            return Err(match two_throws_note(cx, &label, types) {
                Some(note) => error.with_note(note),
                None => error,
            });
        }
        labels.push(label);
    }
    labels.sort_by(|a, b| {
        cx.e.tables.abilities[a.ability]
            .order
            .cmp(&cx.e.tables.abilities[b.ability].order)
    });
    if partial
        && own_calls_allowed(cx)
        && let Some(rec) = &cx.e.decl.recursion
    {
        labels.insert(0, rec.label());
    }
    let tail = match &row.tail {
        None => None,
        Some(name) => {
            let row_type = Value::Data(data(cx, Builtin::Row)?, Vec::new().into());
            let term = check(cx, &Expr::Var(name.clone()), &row_type)?;
            Some(cx.eval(&term)?)
        }
    };
    // A row variable with a divergence index beside it, bare (D1214) or
    // with abilities (D1255).
    let div = match &row.tail {
        Some(name) if !partial => {
            let x = divergence_name(&name.text);
            match cx.lookup(&x) {
                Some(_) => {
                    let ty = Value::Data(data(cx, Builtin::Divergence)?, Vec::new().into());
                    let term = check(
                        cx,
                        &Expr::Var(AstName {
                            text: x,
                            span: name.span,
                        }),
                        &ty,
                    )?;
                    Some(cx.eval(&term)?)
                }
                None => None,
            }
        }
        _ => None,
    };
    let result_value = cx.eval(&result)?;
    let row = Row {
        labels,
        tail,
        partial,
        div,
    };
    let ty = comp_type(cx, &row, result_value)?;
    if !matches!(sort, stitchwort_core::Sort::Type(0)) {
        return Err(result_not_data(cx, &result, sort)?);
    }
    Ok((cx.quote_folded(&ty)?, stitchwort_core::Sort::Type(0)))
}

/// `E-UNIVERSE` for a row in front of `result`, of the sort `sort`, which
/// isn't data. One with a single value, that holds nothing, was meant as
/// the type of data that says as little: `()`.
fn result_not_data(cx: &Ctx, result: &Term, sort: Sort) -> Result<Diagnostic> {
    let error = cx.error(
        "E-UNIVERSE",
        "an effectful function's result must be a type of data",
        match sort {
            Sort::Prop => "this is a proposition",
            Sort::Type(_) => "this is in a larger universe",
        },
    );
    let g = cx.g();
    let one_value = match force(&g, cx.eval(result)?)? {
        Value::Data(d, _) => {
            let data = g.data(d);
            data.indices().is_empty() && matches!(data.ctors(), [only] if only.fields.is_empty())
        }
        _ => false,
    };
    Ok(if one_value {
        error.with_note(format!(
            "for a function that answers nothing of interest, write `()`: `{}` has one \
             value too, but isn't a type of data",
            cx.show_term(result)
        ))
    } else {
        error
    })
}

/// Whether `row` is written with a `_` for abilities not known: `{_}`, `{A
/// | _}`, or `{A, _}` (refused, with a pointer to `|`).
fn open_row(row: &stitchwort_syntax::ast::Row) -> bool {
    row.open_tail() || row.abilities.iter().any(|a| matches!(a, Expr::Hole(_)))
}

/// A search pattern's row with abilities left open
/// (docs/proposals/search-open-abilities.md): `{_}` (any row, the empty
/// one and `Partial` included), `{e}` (a named one, the same at each
/// place) or `{A, B | _}` (at least `A` and `B`), as `CompD ?d ?r t` with
/// `?r` and `?d` unknowns made outside the pattern's binders. The
/// abilities written are recorded with them (`Decl::search_rows`) for the
/// match to look for in whatever `?r` becomes. Outside a search pattern,
/// `_` in a row is an error. `None` for a bare `{e}` whose `e` isn't one of
/// the pattern's holes (a row variable bound in it): an ordinary row.
fn open_row_type(
    cx: &mut Ctx,
    row: &stitchwort_syntax::ast::Row,
    result: &Term,
    sort: stitchwort_core::Sort,
) -> Result<Option<(Term, stitchwort_core::Sort)>> {
    let sole = matches!(row.abilities.as_slice(), [Expr::Hole(_)]) && row.tail.is_none();
    let hole_span = (row.abilities.iter())
        .find_map(|a| match a {
            Expr::Hole(span) => Some(*span),
            _ => None,
        })
        .or_else(|| {
            row.tail
                .as_ref()
                .filter(|_| row.open_tail())
                .map(|t| t.span)
        })
        .unwrap_or(row.span);
    if cx.e.decl.search_rows.borrow().is_none() {
        return Err(
            Diagnostic::ability("`_` for any abilities is only for search patterns")
                .with_label(hole_span, "here")
                .with_note(
                    "in a signature, a row variable says \"whatever else\": `{e}`, or `{Fail | e}`",
                ),
        );
    }
    if !sole && row.abilities.iter().any(|a| matches!(a, Expr::Hole(_))) {
        return Err(
            Diagnostic::error("E-SEARCH-PATTERN", "`_` can't be one of a row's abilities")
                .with_label(hole_span, "this `_`")
                .with_note(
                    "for these abilities and any others, write the rest after a `|`: \
                     `{Parse _ | _}`; for any abilities at all, `{_}`",
                ),
        );
    }
    let mut required = Vec::new();
    let mut partial = false;
    if !sole {
        for ability in &row.abilities {
            if let Expr::Var(name) = ability
                && name.text == "Partial"
            {
                partial = true;
                continue;
            }
            let label = ability_label(cx, ability)?;
            required.push((cx.e.tables.abilities[label.ability].op_data, label.args));
        }
    }
    let row_type = Value::Data(data(cx, Builtin::Row)?, Vec::new().into());
    let div_type = Value::Data(data(cx, Builtin::Divergence)?, Vec::new().into());
    // A named row (`{e}`, `{?e}`) is the search hole of that name.
    let named = match &row.tail {
        Some(name) if !row.open_tail() && row.abilities.is_empty() => {
            let term = check(cx, &Expr::Var(name.clone()), &row_type)?;
            match force(&cx.g(), cx.eval(&term)?)? {
                Value::Neutral(Head::Meta(m), s) if s.is_empty() => Some(m),
                _ => None,
            }
        }
        _ => None,
    };
    if row.is_bare_tail() && named.is_none() {
        return Ok(None);
    }
    let fresh = |ty: &Value| {
        let m = cx.metas().new_meta(row.span);
        cx.metas().set_meta_type(m, ty.clone(), 0);
        m
    };
    let earlier = named.and_then(|m| {
        (cx.e.decl.search_rows.borrow().as_ref()?.iter())
            .find(|h| h.row == m)
            .map(|h| h.div)
    });
    let row_meta = named.unwrap_or_else(|| fresh(&row_type));
    let div_meta = earlier.unwrap_or_else(|| fresh(&div_type));
    if let Some(rows) = cx.e.decl.search_rows.borrow_mut().as_mut() {
        rows.push(crate::search::RowHole {
            row: row_meta,
            div: div_meta,
            required,
            partial,
            named: named.is_some(),
        });
    }
    if !matches!(sort, stitchwort_core::Sort::Type(0)) {
        return Err(result_not_data(cx, result, sort)?);
    }
    let comp_d = Term::Def(def(cx, Builtin::CompD)?);
    let ty = Term::app(
        Term::app(
            Term::app(comp_d, Term::Meta(div_meta)),
            Term::Meta(row_meta),
        ),
        result.clone(),
    );
    Ok(Some((ty, stitchwort_core::Sort::Type(0))))
}

/// `State s` in a row.
fn ability_label(cx: &mut Ctx, expr: &Expr) -> Result<Label> {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(a.as_ref());
        head = f;
    }
    args.reverse();
    let Expr::Var(name) = head else {
        return Err(Diagnostic::ability("expected an ability").with_label(cx.span, "here"));
    };
    cx.e.note_name(name);
    let found = cx.e.named(&name.text).copied();
    if let Some((Global::Unchecked(item), _)) = found {
        return Err(cx.e.unchecked(name, item));
    }
    if let Some((Global::Failed, _)) = found {
        return Err(cx.e.failed_global(name));
    }
    if let Some((Global::Pending(file, _), _)) = found {
        return Err(cx.e.unloaded(name, file));
    }
    let Some((Global::Ability(a), _)) = found else {
        let message = format!("`{}` isn't an ability", name.text);
        let mut d = Diagnostic::error("E-ABILITY", message)
            .with_label(name.span, "rows list abilities, declared with `ability`")
            .with_kind(Kind::Ability);
        if found.is_none() {
            d = d.with_unknown_name(&name.text);
        }
        if let Some((Global::Data(interface), _)) = found
            && cx.e.is_interface(interface)
        {
            let given: Option<String> = (args.iter())
                .map(|arg| match arg {
                    Expr::Var(arg) => Some(format!(" {}", arg.text)),
                    _ => None,
                })
                .collect();
            return Err(d.with_note(format!(
                "`{0}` is an interface: a function asks for it with a parameter, `[auto {1}: {0}{2}]`",
                name.text,
                stitchwort_syntax::dictionary_name(&name.text),
                given.as_deref().unwrap_or(" …"),
            )));
        }
        if found.is_none()
            && let Some(d) = cx.e.lost_to_a_syntax_error(&name.text, &d)
        {
            return Err(d);
        }
        // A library ability outside the prelude needs an import (D266).
        if found.is_none()
            && cx.e.scope.is_std_root(&name.text)
            && !cx.e.scope.is_prelude(&name.text)
            && cx.e.is_library_ability(&format!("Std.{}", name.text))
        {
            d = d
                .with_note(format!(
                    "`{0}` is `Std.{0}`, which isn't in the prelude; add `import Std ({0})`, or write `Std.{0}`",
                    name.text
                ))
                .with_import("Std", name.text.clone());
        } else if found.is_none()
            && let Some((note, import)) = cx.e.ability_elsewhere(&name.text)
        {
            d = d.with_note(note);
            if let Some((namespace, item)) = import {
                d = d.with_import(namespace, item);
            }
        } else if found.is_none() && crate::scope::reserved_near(&name.text) == Some("Partial") {
            d = d.with_note("did you mean `Partial`?");
        } else if found.is_none()
            && let Some(note) = cx.e.comparing_interface(&name.text)
        {
            d = d.with_note(note);
        }
        return Err(d);
    };
    let op_data = cx.e.tables.abilities[a].op_data;
    let params = cx.g().data(op_data).params().to_vec();
    if args.len() != params.len() {
        return Err(ability_arity(cx, a, &name.text, &params, args.len()));
    }
    let mut values = Vec::new();
    for ((_, param_ty), arg) in params.iter().zip(args) {
        let ty = stitchwort_core::value::eval(&cx.g(), &values, param_ty)?;
        let term = check(cx, arg, &ty)?;
        values.push(cx.eval(&term)?);
    }
    Ok(Label {
        ability: a,
        args: values,
    })
}

// Computations passed where computations are expected (stage 0 of
// docs/proposals/effect-polymorphism.md)

/// Whether `ty` is a `Comp` type, whatever its row: its arguments may still
/// be unknown. A part of an expression that goes to a place of such a type
/// is elaborated as a computation of its own and passed as it is, so it
/// doesn't perform anything where it's written: it's never run in place
/// and re-wrapped, nor run first.
pub fn is_comp_type(cx: &Ctx, ty: &Value) -> Result<bool> {
    let Ok(comp) = data(cx, Builtin::Comp) else {
        return Ok(false);
    };
    let comp_in = cx.g().env.registry().def(Builtin::CompIn);
    Ok(match cx.form(ty)? {
        Value::Data(d, _) => d == comp,
        // `CompIn e a` for a row variable or an unknown row, or `CompD d e a`.
        Value::Neutral(Head::Def(d), spine) => {
            (Some(d) == comp_in && spine.len() == 2)
                || (Some(d) == cx.g().env.registry().def(Builtin::CompD) && spine.len() == 3)
        }
        _ => false,
    })
}

/// `e`, the error that something of type `ty` isn't what its place needs,
/// marked if that is a computation left as written
/// ([`Diagnostic::with_unrun`]). Only where the declaration has a call that
/// can't be judged before it is elaborated: every other computation is run
/// where its result is wanted. Elsewhere it is marked as one that waits for a
/// run, if the row around allows what the computation performs
/// ([`RowAround`]).
pub(crate) fn marked_unrun(cx: &Ctx, ty: &Value, e: Diagnostic) -> Diagnostic {
    if cx.e.decl.further.met_unjudged() && is_comp_type(cx, ty).unwrap_or(false) {
        return e.with_unrun();
    }
    let allowed = |around: &RowAround| {
        comp_parts_aside(cx, ty)
            .is_some_and(|(row, _)| row.labels.iter().all(|l| around.allows(cx, l.ability)))
    };
    match &cx.row_around {
        Some(around) if allowed(around) => e.with_told_if_run(),
        _ => e,
    }
}

/// Notes `expected`, the type `expr` is about to be checked against, if it
/// is unknown and `expr` gives what a call that can't be judged
/// ([`unjudged`]) does, or a literal with that in it: left as written, the
/// call may settle the type as a computation's ([`value_beside_unrun`]). An
/// `if` or a `match` that is inferred notes its own, as one checked against
/// an unknown does: its first branch may be `[]`, which settles it, and only
/// the next `[f x]`.
pub(crate) fn note_unjudged_type(cx: &Ctx, expr: &Expr, expected: &Value) -> Result<()> {
    if let Value::Neutral(Head::Meta(m), _) = expected
        && cx.e.decl.further.may_have_met_unjudged()
        && gives_unjudged(cx, &mut expr.clone())?
    {
        cx.e.attempt.unjudged_types.borrow_mut().push(*m);
    }
    Ok(())
}

/// The calls that can't be judged ([`computed_head`]) among the arguments of the
/// calls and the items of the literals that `expr` is made of, in the order
/// written. Where `expr` performs nothing they are left as written.
pub(crate) fn unjudged_parts<'e>(cx: &Ctx, expr: &'e Expr) -> Result<Vec<&'e Expr>> {
    let mut found = Vec::new();
    let mut left = vec![expr];
    while let Some(e) = left.pop() {
        if computed_head(cx, e)?.is_some() {
            found.push(e);
            continue;
        }
        match e {
            Expr::Bracketed(inner, _) | Expr::NamedArg(_, inner, _, _) => left.push(inner),
            Expr::App(a, b) | Expr::Tuple(a, b, _) => left.extend([&**b, &**a]),
            Expr::List(items, _) => left.extend(items.iter().rev()),
            _ => {}
        }
    }
    Ok(found)
}

/// Whether the value of `expr` is that of a call that can't be judged, or a
/// literal that has one in it, or what a function that takes any type gives
/// back of one ([`given_back`]): `id (f x)`.
fn gives_unjudged(cx: &Ctx, expr: &mut Expr) -> Result<bool> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let ends = |cx: &Ctx, e: &Expr| gives_unjudged(cx, &mut e.clone());
    if computed_head(cx, expr)?.is_some() || branches_end_in(cx, expr, &ends)? {
        return Ok(true);
    }
    for part in literal_parts(cx, expr).unwrap_or_default() {
        if gives_unjudged(cx, part)? {
            return Ok(true);
        }
    }
    for argument in given_back(cx, expr)? {
        if gives_unjudged(cx, &mut argument.clone())? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The arguments of the call `expr`, a receiver and a value piped in among
/// them, that go to a parameter whose type has a type parameter in it that
/// the type of the result has too: if one is a computation, so may the result
/// be, or something in it. None for a call that performs, which is run.
fn given_back<'a>(cx: &Ctx, expr: &'a Expr) -> Result<Vec<&'a Expr>> {
    let mut e = expr;
    while let Expr::Bracketed(inner, _) = e {
        e = inner;
    }
    let mut values = Vec::new();
    if let Expr::Pipe(value, f) = e {
        values.push(&**value);
        e = f;
    }
    let mut args = Vec::new();
    loop {
        match e {
            Expr::App(f, arg) => {
                args.push(&**arg);
                e = f;
            }
            Expr::Bracketed(inner, _) => e = inner,
            _ => break,
        }
    }
    args.reverse();
    let receiver = match e {
        Expr::Field(receiver, ..) => Some(&**receiver),
        _ => None,
    };
    if args.is_empty() && values.is_empty() && receiver.is_none() {
        return Ok(Vec::new());
    }
    let Some(CallSlots {
        slots,
        taken,
        result: Some(result),
        ..
    }) = call_slots(cx, e)?
    else {
        return Ok(Vec::new());
    };
    let mut types = slot_variables(cx, cx.level(), &result)?;
    types.retain(|at| {
        let declared = slots.get(*at).map(|slot| force(&cx.g(), slot.ty.clone()));
        matches!(declared, Some(Ok(Value::Sort(_))))
    });
    if types.is_empty() {
        return Ok(Vec::new());
    }
    let shares = |slot: &ParamSlot| -> Result<bool> {
        let mentioned = slot_variables(cx, cx.level(), &slot.ty)?;
        Ok(mentioned.iter().any(|at| types.contains(at)))
    };
    let mut found = Vec::new();
    if let (Some(receiver), Some(taken)) = (receiver, taken)
        && let Some(slot) = slots.iter().filter(|slot| slot.explicit).nth(taken)
        && shares(slot)?
    {
        found.push(receiver);
    }
    let places = param_types(&slots, &args, values.len(), taken);
    for (value, slot) in args
        .iter()
        .map(|arg| arg_value(arg))
        .chain(values)
        .zip(places)
    {
        if let Some(slot) = slot
            && shares(slot)?
        {
            found.push(value);
        }
    }
    Ok(found)
}

/// Checks the `match` `expr` against `goal` by `check`. Its arms are checked
/// against the type that `goal` is by then, which doesn't say what settled
/// it: so while they are, `goal` is kept for [`value_beside_unrun`], if it is
/// unknown and an arm is a call that can't be judged.
pub(crate) fn with_arms_of<T>(
    cx: &mut Ctx,
    expr: &Expr,
    goal: &Value,
    check: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    let arms = match expr {
        Expr::Match { alts, .. }
            if cx.e.decl.further.may_have_met_unjudged()
                && is_unknown(cx, goal)?
                && gives_unjudged(cx, &mut expr.clone())? =>
        {
            let bodies = alts.iter().filter_map(|alt| alt.body.as_ref());
            bodies.map(Expr::span).collect()
        }
        _ => return check(cx),
    };
    (cx.e.decl.further.arms.borrow_mut()).push((goal.clone(), arms));
    let checked = check(cx);
    cx.e.decl.further.arms.borrow_mut().pop();
    checked
}

/// Whether the type `named`, which `expr` is about to be checked against, was
/// unknown when a call that can't be judged was ([`note_unjudged_type`]).
fn settled_by_unjudged(cx: &Ctx, expr: &Expr, named: &Value) -> Result<bool> {
    if cx.e.attempt.unjudged_types.borrow().is_empty() {
        return Ok(false);
    }
    if leads_to_unjudged(cx, named)? {
        return Ok(true);
    }
    // An arm being run is checked first against the whole computation that it
    // is part of, whose value is of the type `goal`.
    let arms = cx.e.decl.further.arms.borrow();
    for (goal, bodies) in arms.iter() {
        if bodies.contains(&expr.span())
            && leads_to_unjudged(cx, goal)?
            && is_comp_type(cx, goal)? == is_comp_type(cx, named)?
        {
            return Ok(true);
        }
    }
    // The type of a branch being run, by then forced.
    let deciding = cx.e.decl.further.deciding.borrow();
    match deciding.last() {
        Some((goal, ..)) if leads_to_unjudged(cx, goal)? => Ok(stitchwort_core::value::conv(
            &cx.g(),
            cx.level(),
            goal,
            named,
        )?),
        _ => Ok(false),
    }
}

/// Whether `ty` is one of the unknowns noted ([`note_unjudged_type`]), or was
/// solved with one, and so on.
fn leads_to_unjudged(cx: &Ctx, ty: &Value) -> Result<bool> {
    let noted = cx.e.attempt.unjudged_types.borrow();
    let g = cx.g();
    let mut ty = ty.clone();
    while let Value::Neutral(Head::Meta(m), spine) = &ty {
        if noted.contains(m) {
            return Ok(true);
        }
        let Some(mut solution) = g.meta_solution(*m) else {
            return Ok(false);
        };
        for elim in spine.iter() {
            let Elim::App(arg, icit) = elim else {
                return Ok(false);
            };
            solution = apply_icit(&g, solution, arg.clone(), *icit)?;
        }
        ty = solution;
    }
    Ok(false)
}

/// Refuses `expr`, about to be checked against `named`, if it is a value, or
/// holds one, where only a call that can't be judged, left unrun, says that a
/// computation goes: `n` in `[f x, n]`, whose first item makes the list one
/// of computations, and `[n]` in `[[f x], [n]]`. A value would fit, as a
/// computation that performs nothing, and the call would never run. But the
/// value says that the place needs one, so the call has to run, whichever of
/// the two is written first (SW-8815): this is the error that `[n, f x]` has
/// with `f x` left unrun, after which the call is run ([`Places`]).
///
/// Where running it fails too, this is told: the abilities are the likely
/// reason, since any other is found by the run and told instead.
///
/// `named` is the type as the place has it, before it is forced.
pub(crate) fn value_beside_unrun(cx: &mut Ctx, expr: &Expr, named: &Value) -> Result<()> {
    if cx.e.decl.further.values_fit.get()
        || !settled_by_unjudged(cx, expr, named)?
        || !holds_computation(cx, named)?
    {
        return Ok(());
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let queued = crate::queue::queued(cx);
    let found = crate::check::infer_unrun(cx, expr)
        .and_then(|(term, ty)| insert(cx, term, ty))
        .and_then(|(_, ty)| {
            // Or it is a computation only as long as a number in it waits:
            // `if c then 1 else f x`.
            let waits = computation_refused_later(cx, queued)?;
            let ty = match comp_parts(cx, &force(&cx.g(), ty.clone())?)? {
                Some((_, value)) if waits => value,
                _ => ty,
            };
            let refused = waits || value_for_computation(cx, &ty, named)?;
            if !refused {
                return Ok(None);
            }
            note_values_type(cx, &ty, named)?;
            let advice = match may_run_here(cx, named)? {
                true => {
                    "a call written before this, which goes to a place of the same type, gives \
                     a computation, and nothing there runs it. Run it first, on a line of its \
                     own (`let value := …`), and write `value` in its place"
                }
                false => {
                    "a call written before this, which goes to a place of the same type, gives \
                     a computation. It would run there, and give a value too, if the \
                     enclosing function's type had the abilities it performs"
                }
            };
            Ok(Some(cx.mismatch(named, &ty).with_unrun().with_note(advice)))
        });
    snapshot.restore(cx);
    match found {
        Ok(Some(refused)) => Err(refused),
        // One inside it was refused for the same reason: a branch of an `if`.
        Err(e) if crate::undo::fatal(&e) || e.is_unrun() => Err(e),
        // It has such a call too, which has to run for it to be anything:
        // `if c then n else f x`.
        Err(e) if gives_unjudged(cx, &mut expr.clone())? => Err(e),
        // Its own check says what is wrong, if anything is: it may need the
        // type to be checked at all.
        Ok(None) | Err(_) => Ok(()),
    }
}

/// Whether running `expr`, whose plain way failed with `e` against `expected`,
/// would only fail with it again: `e` says that a call left unrun has to run,
/// and `expr` is an `if` on a test, or a `match` on values, that perform
/// nothing, so nothing but its branches would run, and the plain way ran those
/// already. Only what is around it can mend that ([`values_decide`],
/// [`Places`]).
///
/// Without this each `[] else if` before `[f x]` doubled the steps: the `if`
/// after it was checked both ways in both ways of this one (SW-9071).
///
/// The run must be in the same abilities. And it has only `expected`, where the
/// plain way had the type as the place has it, `named`, which may say that a
/// call left unrun settled it ([`settled_by_unjudged`]). So the run refuses the
/// same value where `expected` says that too, or `named` doesn't, or the value
/// is a literal: its items are then refused, by their own type.
pub(crate) fn runs_as_plain(
    cx: &Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
    e: &Diagnostic,
) -> Result<bool> {
    if !e.is_unrun() || cx.row_around.is_none() {
        return Ok(false);
    }
    let performs = match expr {
        Expr::If { cond, .. } => may_perform(cx, cond)?,
        Expr::Match { scrutinees, .. } => {
            let mut performs = false;
            for s in scrutinees {
                performs |= may_perform(cx, &s.expr)?;
            }
            performs
        }
        _ => true,
    };
    Ok(!performs
        && !is_unknown(cx, expected)?
        && !is_comp_type(cx, expected)?
        && (settled_by_unjudged(cx, expr, expected)?
            || !settled_by_unjudged(cx, expr, named)?
            || e.primary_span()
                .is_some_and(|at| ends_in_literal_at(cx, expr, at))))
}

/// Whether a branch of `expr`, or of one that is a branch of it, is the literal
/// at `at`.
fn ends_in_literal_at(cx: &Ctx, expr: &Expr, at: Span) -> bool {
    let mut left = vec![expr];
    while let Some(e) = left.pop() {
        match e {
            Expr::Bracketed(inner, _) if e.span() != at => left.push(inner),
            Expr::If {
                then, otherwise, ..
            } => left.extend([&**then, &**otherwise]),
            Expr::Match { alts, .. } => {
                left.extend(alts.iter().filter_map(|alt| alt.body.as_ref()))
            }
            _ if e.span() == at => return literal_parts(cx, &mut e.clone()).is_some(),
            _ => {}
        }
    }
    false
}

/// Whether the code around allows what every computation in the type `ty`
/// ([`holds_computation`]) performs.
fn may_run_here(cx: &Ctx, ty: &Value) -> Result<bool> {
    let Some(around) = &cx.row_around else {
        return Ok(false);
    };
    let mut left = vec![ty.clone()];
    while let Some(ty) = left.pop() {
        if let Some((row, _)) = comp_parts(cx, &ty)? {
            if !row.labels.iter().all(|l| around.allows(cx, l.ability)) {
                return Ok(false);
            }
        } else if let Value::Data(d, args) = force(&cx.g(), ty)? {
            for (at, arg) in args.iter().enumerate() {
                if is_type_argument(cx, d, &args, at)? {
                    left.push(arg.clone());
                }
            }
        }
    }
    Ok(true)
}

/// Checks the `if` or the `match` `expr`, whose value is of type `t`, by
/// `check`, which runs what its branches perform. Where `t` is unknown and a
/// branch that comes first is a literal left as written, with a call that
/// can't be judged in it (`[f x]`), the branches after it are looked at as
/// what is written after a call is ([`value_beside_unrun`]). If one is refused
/// (`[n]`), the whole is checked again with the type that it says, a list of
/// numbers: then `f x` runs, as it does where `[n]` comes first. So too where
/// a number written out (`[1]`), whose type waits, is left with a computation's.
fn values_decide(
    cx: &mut Ctx,
    expr: &Expr,
    t: &Value,
    check: impl Fn(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    let further = &cx.e.decl.further;
    if further.check() == crate::further::Check::First
        || !further.may_have_met_unjudged()
        || !is_unknown(cx, t)?
        || !gives_unjudged(cx, &mut expr.clone())?
    {
        return check(cx);
    }
    let level = cx.level();
    (cx.e.decl.further.deciding.borrow_mut()).push((t.clone(), level, None));
    let checked = crate::undo::transaction(cx, |cx| {
        let forced = force(&cx.g(), t.clone())?;
        note_unjudged_type(cx, expr, &forced)?;
        let queued = crate::queue::queued(cx);
        let term = with_arms_of(cx, expr, t, &check)?;
        if computation_refused_later(cx, queued)? {
            let values = results_in(cx, t)?;
            if keep_values_type(cx, level, &values)? {
                return Ok(None);
            }
        }
        Ok(Some(term))
    });
    let said = cx.e.decl.further.deciding.borrow_mut().pop();
    let refused = match checked {
        Ok(Some(term)) => return Ok(term),
        Ok(None) => None,
        Err(e) if e.is_unrun() => Some(e),
        Err(e) => return Err(e),
    };
    let Some((_, _, Some(values))) = said else {
        return refused.map_or_else(|| check(cx), Err);
    };
    let ran = crate::undo::transaction(cx, |cx| {
        let values = cx.eval(&values)?;
        match cx.unify(&values, t)? {
            true => check(cx).map(Some),
            false => Ok(None),
        }
    });
    match ran {
        Ok(Some(term)) => Ok(term),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) => Err(match refused {
            Some(refused) => crate::undo::told_by_run(refused, e),
            None => e,
        }),
        Ok(None) => refused.map_or_else(|| check(cx), Err),
    }
}

/// Keeps `named`, the type of a value that is refused beside a call left
/// unrun, with what the computations in it give in their place, for the
/// [`values_decide`] whose branches have that type. `found` is the value's.
fn note_values_type(cx: &Ctx, found: &Value, named: &Value) -> Result<()> {
    let Some((goal, level)) =
        (cx.e.decl.further.deciding.borrow().last()).map(|(goal, level, _)| (goal.clone(), *level))
    else {
        return Ok(());
    };
    if !stitchwort_core::value::conv(&cx.g(), cx.level(), &goal, named)? {
        return Ok(());
    }
    let values = with_results(cx, found, named)?;
    keep_values_type(cx, level, &values)?;
    Ok(())
}

/// Keeps `values` for the innermost [`values_decide`], begun with `level`
/// variables in scope, if it is a type known there. Says whether it was kept.
fn keep_values_type(cx: &Ctx, level: usize, values: &Value) -> Result<bool> {
    if mentions_slot_variables(cx, level, values)? || unsettled(cx, values)? {
        return Ok(false);
    }
    let term = crate::check::quote_internal(&cx.g(), level, values)?;
    let term = cx.e.zonk_keeping(&term, level, &|_| false)?;
    let mut deciding = cx.e.decl.further.deciding.borrow_mut();
    let Some((.., kept)) = deciding.last_mut() else {
        return Ok(false);
    };
    *kept = Some(term);
    Ok(true)
}

/// `ty`, with what each computation in it gives in place of its type
/// ([`holds_computation`]).
fn results_in(cx: &Ctx, ty: &Value) -> Result<Value> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    if let Some((_, result)) = comp_parts(cx, ty)? {
        return Ok(result);
    }
    let forced = force(&cx.g(), ty.clone())?;
    let Value::Data(d, args) = &forced else {
        return Ok(forced);
    };
    let mut results = Vec::with_capacity(args.len());
    for (at, arg) in args.iter().enumerate() {
        results.push(match is_type_argument(cx, *d, args, at)? {
            true => results_in(cx, arg)?,
            false => arg.clone(),
        });
    }
    Ok(Value::Data(*d, results.into()))
}

/// `expected`, with what a computation gives in place of its type wherever
/// `found` has a value's ([`value_for_computation`]).
fn with_results(cx: &Ctx, found: &Value, expected: &Value) -> Result<Value> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let g = cx.g();
    if let Some((_, result)) = comp_parts(cx, expected)? {
        return Ok(match is_comp_type(cx, found)? {
            true => expected.clone(),
            false => result,
        });
    }
    let forced = force(&g, expected.clone())?;
    if let (Value::Data(d, found), Value::Data(e, args)) = (force(&g, found.clone())?, &forced)
        && d == *e
    {
        let mut results = Vec::with_capacity(args.len());
        for (at, (found, arg)) in found.iter().zip(args.iter()).enumerate() {
            results.push(match is_type_argument(cx, d, args, at)? {
                true => with_results(cx, found, arg)?,
                false => arg.clone(),
            });
        }
        return Ok(Value::Data(d, results.into()));
    }
    Ok(expected.clone())
}

/// What to do where something of type `found`, a computation that nothing has
/// run, is refused in a place for what it gives: the enclosing function
/// hasn't an ability that it performs, or the computation is inside `found`,
/// a list say, where it can only be run before. Only in a declaration with a
/// call that can't be judged before it is elaborated, as any other is refused
/// for the ability itself.
pub(crate) fn could_run_note(
    cx: &Ctx,
    term: Option<&Term>,
    expected: &Value,
    found: &Value,
) -> Option<String> {
    if !cx.e.decl.further.met_unjudged() {
        return None;
    }
    let Some((row, result)) = comp_parts_aside(cx, found) else {
        // A variable's value was made elsewhere, by a `let` that has a note of
        // its own (`Ctx::unrun_in_let_note`).
        if matches!(term.map(Term::strip_loc), Some(Term::Var(_))) {
            return None;
        }
        let run_first = look_aside(cx, || {
            Ok(value_for_computation(cx, expected, found)? && may_run_here(cx, found)?)
        });
        return (run_first == Some(true)).then(|| {
            "a call here gives a computation, and nothing here runs it. Run it first, on a line \
             of its own (`let value := …`), and write `value` in its place"
                .to_string()
        });
    };
    let around = cx.row_around.as_ref();
    let missing = (row.labels.iter())
        .find(|l| l.ability != REC && !around.is_some_and(|row| row.allows(cx, l.ability)))?;
    look_aside(cx, || {
        Ok(stitchwort_core::value::conv(&cx.g(), cx.level(), &result, expected)?.then_some(()))
    })
    .flatten()?;
    Some(format!(
        "it would run here, and give a value of the type expected, if the enclosing function \
         could perform `{}`: add that to the function's type (`-> {{{}}} …`), or handle it",
        ability_name(cx, missing),
        label_written(cx, missing)
    ))
}

/// Whether `found` has a value's type where `expected` has a computation's:
/// itself, or in the same argument of the same data type.
fn value_for_computation(cx: &Ctx, found: &Value, expected: &Value) -> Result<bool> {
    let g = cx.g();
    let mut left = vec![(found.clone(), expected.clone())];
    while let Some((found, expected)) = left.pop() {
        if is_comp_type(cx, &expected)? {
            let value = match force(&g, found.clone())? {
                // A number, whose type waits to be known.
                Value::Neutral(Head::Meta(m), _) => waits_for_value(cx, 0, |ty| {
                    let ty = force(&g, ty.clone())?;
                    Ok(matches!(ty, Value::Neutral(Head::Meta(n), _) if n == m))
                })?,
                _ => !is_comp_type(cx, &found)?,
            };
            if value {
                return Ok(true);
            }
            continue;
        }
        if let (Value::Data(d, found), Value::Data(e, expected)) =
            (force(&g, found)?, force(&g, expected)?)
            && d == e
        {
            for (at, pair) in found.iter().zip(expected.iter()).enumerate() {
                if is_type_argument(cx, d, &expected, at)? {
                    left.push((pair.0.clone(), pair.1.clone()));
                }
            }
        }
    }
    Ok(false)
}

/// The most steps [`look_aside`] may take.
const AWAITING_WORK: u64 = 10_000;

/// `e`, a mismatch of something of type `found`, marked if that has a
/// computation in it which a run might have taken out
/// ([`Diagnostic::with_awaits_run`]).
///
/// Every mismatch is asked about, so the look has a small limit of its own.
/// Where that runs out, `e` is marked: a marked error is at worst not told
/// beside another, and told once that one is mended, where an unmarked one
/// could blame an arm that is right.
pub(crate) fn marked_awaiting(cx: &Ctx, found: &Value, e: Diagnostic) -> Diagnostic {
    match look_aside(cx, || holds_computation(cx, found)) {
        Some(false) => e,
        _ => e.with_awaits_run(),
    }
}

/// `look`, for the words of an error, with a small limit of its own and no
/// step of the declaration's. Nothing if it ran out or failed.
fn look_aside<T>(cx: &Ctx, look: impl FnOnce() -> Result<T>) -> Option<T> {
    let limits = stitchwort_core::Limits {
        work: AWAITING_WORK,
        size: 10_000,
        frames: 1_000,
        ..stitchwort_core::Limits::default()
    };
    let budget = &cx.g().machine.budget;
    let look = || budget.limited_work(AWAITING_WORK, look);
    crate::known_arms::uncounted_note(cx.e, || budget.aside(limits, look).ok().flatten())
}

/// [`comp_parts`] for the words of an error ([`look_aside`]).
pub(crate) fn comp_parts_aside(cx: &Ctx, ty: &Value) -> Option<(Row, Value)> {
    look_aside(cx, || comp_parts(cx, ty)).flatten()
}

/// For the words of an error ([`look_aside`]), a definition of type `ty`:
/// the names of its explicit parameters, up to its first stage, and the row
/// that stage performs. `None` for one that performs nothing.
pub(crate) fn stage_performed(cx: &Ctx, ty: &Value) -> Option<(Vec<Name>, Row)> {
    look_aside(cx, || {
        let g = cx.g();
        let mut ty = ty.clone();
        let mut level = cx.level();
        let mut explicit = Vec::new();
        loop {
            if let Some((row, _)) = comp_parts_at(cx, level, &ty)? {
                return Ok(Some((explicit, row)));
            }
            let Value::Pi(name, icit, dom, cod, _) = force(&g, ty)? else {
                return Ok(None);
            };
            if icit == Icit::Explicit {
                explicit.push(name);
            }
            ty = cod.apply(&g, cx.var_at(level, &dom))?;
            level += 1;
        }
    })
    .flatten()
}

/// A parameter of a call's head, for [`param_types`].
pub(crate) struct ParamSlot {
    pub(crate) name: Name,
    pub(crate) explicit: bool,
    /// Its type, with the parameters before it as variables: only its head,
    /// and the heads of its arguments, are looked at, unless it is read
    /// with `level` in scope.
    pub(crate) ty: Value,
    /// How many variables are in scope in `ty`: the context's and one for
    /// each parameter before this one, which the context doesn't have. Read
    /// back with the context's own count, `ty` has variables out of scope.
    level: usize,
    /// Whether only an argument that names it goes to it: one with a
    /// default, where [`call_param_types_at`] has looked.
    by_name: bool,
}

/// The parameters of a function of type `ty`, up to the first stage (a
/// partial application that's already a computation).
fn pi_slots(cx: &Ctx, ty: Value) -> Result<Vec<ParamSlot>> {
    Ok(pi_slots_and_result(cx, ty)?.0)
}

/// [`pi_slots`], and the type of what the function gives, with the
/// parameters as variables: `None` where that is a computation.
fn pi_slots_and_result(cx: &Ctx, mut ty: Value) -> Result<(Vec<ParamSlot>, Option<Value>)> {
    let g = cx.g();
    let mut level = cx.level();
    let mut out = Vec::new();
    loop {
        if comp_parts_at(cx, level, &ty)?.is_some() {
            return Ok((out, None));
        }
        match force(&g, ty)? {
            Value::Pi(name, icit, dom, cod, _) => {
                out.push(ParamSlot {
                    name: name.clone(),
                    explicit: !icit.is_implicit(),
                    ty: (*dom).clone(),
                    level,
                    by_name: false,
                });
                ty = cod.apply(&g, cx.var_at(level, &dom))?;
                level += 1;
            }
            end => return Ok((out, Some(end))),
        }
    }
}

/// The fields of constructor `c` of `d`, as parameters. Their types are
/// read with the data type's parameters (`params`, or unknown) and the
/// earlier fields as variables: only their heads matter.
pub(crate) fn ctor_slots(
    cx: &Ctx,
    d: DataId,
    c: usize,
    params: Option<&[Value]>,
) -> Result<Vec<ParamSlot>> {
    let g = cx.g();
    let level = cx.level();
    let data = g.data(d);
    let ctor = &data.ctors()[c];
    let mut env: Vec<Value> = match params {
        Some(params) if params.len() >= data.params().len() => {
            params[..data.params().len()].to_vec()
        }
        _ => (0..data.params().len())
            .map(|i| Value::var_unmarked(level + i))
            .collect(),
    };
    let mut out = Vec::new();
    for (k, (name, ty)) in ctor.fields.iter().enumerate() {
        let ty = stitchwort_core::value::eval(&g, &env, ty)?;
        out.push(ParamSlot {
            name: name.clone(),
            explicit: !ctor.implicit.get(k).copied().unwrap_or(false),
            ty,
            level: level + data.params().len() + k,
            by_name: false,
        });
        env.push(Value::var_unmarked(level + data.params().len() + k));
    }
    Ok(out)
}

/// The type of the parameter each of `args` goes to (as written: named
/// ones by name, the others in order), then each of `extra` more
/// positional values (piped in, so placed before `args`), where known. Explicit parameter `taken` (a
/// dot call's receiver) is filled already.
fn param_types<'a>(
    slots: &'a [ParamSlot],
    args: &[&Expr],
    extra: usize,
    taken: Option<usize>,
) -> Vec<Option<&'a ParamSlot>> {
    let explicit: Vec<&ParamSlot> = slots.iter().filter(|s| s.explicit).collect();
    let named = |name: &AstName, want_explicit: bool| {
        slots
            .iter()
            .find(|s| s.explicit == want_explicit && *s.name == *name.text)
    };
    let mut filled: Vec<bool> = explicit.iter().map(|s| s.by_name).collect();
    if let Some(k) = taken
        && k < filled.len()
    {
        filled[k] = true;
    }
    for arg in args {
        if let Expr::NamedArg(name, _, _, Bracket::Round) = arg
            && let Some(i) = explicit.iter().position(|s| *s.name == *name.text)
        {
            filled[i] = true;
        }
    }
    let mut next = 0;
    let mut positional = || {
        while next < filled.len() && filled[next] {
            next += 1;
        }
        let slot = explicit.get(next).copied();
        next += 1;
        slot
    };
    // The values piped in are the first positional arguments (D304).
    let piped: Vec<Option<&ParamSlot>> = (0..extra).map(|_| positional()).collect();
    let mut out = Vec::with_capacity(args.len() + extra);
    for arg in args {
        out.push(match arg {
            Expr::NamedArg(name, _, _, Bracket::Round) => named(name, true),
            Expr::NamedArg(name, _, _, Bracket::Square) => named(name, false),
            _ => positional(),
        });
    }
    out.extend(piped);
    out
}

/// For the call `head args…` with `extra` more values piped in before them:
/// whether each argument, then each value piped in, is passed rather than
/// run where it's written. An argument is passed if its parameter's type
/// is a computation type, or if, checked against that type, it performs
/// nothing (a list of computations for a list of computations); a value
/// piped in only in the first case. All `false` when the head's type can't
/// be found without elaborating it.
fn passed_args(cx: &Ctx, head: &Expr, args: &[&Expr], extra: usize) -> Result<Vec<bool>> {
    let Some(types) = call_param_types(cx, head, args, extra)? else {
        return Ok(vec![false; args.len() + extra]);
    };
    let mut out = Vec::with_capacity(types.len());
    for (i, ty) in types.iter().enumerate() {
        out.push(match (ty, args.get(i)) {
            (None, _) => false,
            (Some(ty), _) if is_comp_type(cx, ty)? => true,
            (Some(ty), Some(arg)) => !may_perform_at(cx, arg_value(arg), Some(ty))?,
            (Some(_), None) => false,
        });
    }
    Ok(out)
}

/// For the call `head args…` with `extra` more values piped in after them:
/// the type of the parameter each argument, then each value piped in, goes
/// to, if known. `None` when the head's type can't be found without
/// elaborating it.
///
/// A parameter with a default takes only the argument that names it.
fn call_param_types(
    cx: &Ctx,
    head: &Expr,
    args: &[&Expr],
    extra: usize,
) -> Result<Option<Vec<Option<Value>>>> {
    let Some(mut call) = call_slots(cx, head)? else {
        return Ok(None);
    };
    mark_defaulted(cx, head, &mut call.slots)?;
    let types = param_types(&call.slots, args, extra, call.taken).into_iter();
    Ok(Some(types.map(|slot| slot.map(|s| s.ty.clone())).collect()))
}

/// Marks those of `slots`, the parameters of `head`, that have a default: a call
/// fills one only by its name.
fn mark_defaulted(cx: &Ctx, head: &Expr, slots: &mut [ParamSlot]) -> Result<()> {
    let defaults = match head {
        Expr::Var(name) => crate::defaults::of_name(cx, &name.text),
        Expr::Field(recv, field, _) => crate::dot::target_place(cx, recv, field)?
            .and_then(|(f, _)| crate::defaults::of_head(cx, &Term::Def(f))),
        _ => None,
    };
    for (slot, defaulted) in (slots.iter_mut()).zip(defaults.iter().flat_map(|d| &d.defaulted)) {
        slot.by_name = *defaulted;
    }
    Ok(())
}

/// The parameters of a call's head.
struct CallSlots {
    slots: Vec<ParamSlot>,
    /// The explicit parameter a dot call's receiver fills.
    taken: Option<usize>,
    /// The names of the variables in scope in the first parameter's type
    /// that the context doesn't have: a constructor's data type's
    /// parameters.
    outer: Vec<Name>,
    /// The type of what the call gives ([`pi_slots_and_result`]). `None` for
    /// a constructor's too.
    result: Option<Value>,
}

/// The parameters of `head`, a call's head, or `None` when its type can't
/// be found without elaborating it.
fn call_slots(cx: &Ctx, head: &Expr) -> Result<Option<CallSlots>> {
    let typed = |ty: Value, taken: Option<usize>| -> Result<Option<CallSlots>> {
        let (slots, result) = pi_slots_and_result(cx, ty)?;
        Ok(Some(CallSlots {
            slots,
            taken,
            outer: Vec::new(),
            result,
        }))
    };
    let pi = |id: DefId, taken: Option<usize>| typed(crate::kernel::def_ty(&cx.g(), id)?, taken);
    match head {
        Expr::Var(name) => match head_type(cx, name) {
            HeadType::Typed(ty) => typed(ty, None),
            HeadType::Def(id) => pi(id, None),
            HeadType::Ctor(d, c) => Ok(Some(CallSlots {
                slots: ctor_slots(cx, d, c, None)?,
                taken: None,
                outer: (cx.g().data(d).params().iter())
                    .map(|(name, _)| name.clone())
                    .collect(),
                result: None,
            })),
            HeadType::Method(recv, field) => match crate::dot::target_place(cx, &recv, &field)? {
                Some((f, place)) => pi(f, place),
                None => Ok(None),
            },
            HeadType::Op | HeadType::Several | HeadType::Other => Ok(None),
        },
        Expr::Field(recv, field, _) => match crate::dot::target_place(cx, recv, field)? {
            Some((f, place)) => pi(f, place),
            None => Ok(None),
        },
        _ => Ok(None),
    }
}

/// A parameter's type with the variables in scope in it that the context
/// doesn't have ([`ParamSlot::level`]): what reading it back, comparing it
/// or showing it needs.
struct ParamType {
    ty: Value,
    level: usize,
    /// The names of the variables from the context's level up to `level`:
    /// the parameters before this one.
    binders: Vec<Name>,
}

/// [`call_param_types`], each type with its scope.
fn call_param_types_at(
    cx: &Ctx,
    head: &Expr,
    args: &[&Expr],
    extra: usize,
) -> Result<Option<Vec<Option<ParamType>>>> {
    let Some(mut call) = call_slots(cx, head)? else {
        return Ok(None);
    };
    mark_defaulted(cx, head, &mut call.slots)?;
    let names: Vec<Name> = (call.outer.iter())
        .chain(call.slots.iter().map(|s| &s.name))
        .cloned()
        .collect();
    let base = cx.level();
    Ok(Some(
        param_types(&call.slots, args, extra, call.taken)
            .into_iter()
            .map(|slot| {
                slot.map(|s| ParamType {
                    ty: s.ty.clone(),
                    level: s.level,
                    binders: names[..s.level - base].to_vec(),
                })
            })
            .collect(),
    ))
}

/// An argument as written, without its name.
fn arg_value(arg: &Expr) -> &Expr {
    match arg {
        Expr::NamedArg(_, value, ..) => value,
        other => other,
    }
}

/// Whether what `expr` performs can depend on the type it's checked
/// against: a literal whose parts may go to places of computation type
/// ([`passed_parts`]). For anything else, [`may_perform_at`] gives the
/// same answer whatever is expected.
fn performs_by_expected(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::List(..) | Expr::Tuple(..) | Expr::Record { .. } | Expr::CtorFields { .. }
    )
}

/// Whether the receiver of `recv.field` goes to a parameter of computation
/// type (a function of `Effect.Comp` called by dot notation).
pub(crate) fn receiver_passed(cx: &Ctx, recv: &Expr, field: &AstName) -> Result<bool> {
    let Some((f, Some(k))) = crate::dot::target_place(cx, recv, field)? else {
        return Ok(false);
    };
    let slots = pi_slots(cx, crate::kernel::def_ty(&cx.g(), f)?)?;
    match slots.iter().filter(|s| s.explicit).nth(k) {
        Some(slot) => is_comp_type(cx, &slot.ty),
        None => Ok(false),
    }
}

/// Whether the receiver `recv` of a [`HeadType::Method`], a name alone, is
/// run before the call. The name was made here, so what is found isn't
/// remembered by its address ([`crate::performs_memo`]).
fn method_receiver_runs(cx: &Ctx, recv: &Expr, field: &AstName) -> Result<bool> {
    // Depth: `recv` is a part of the name that `call_performs` asks about.
    Ok(call_performs(cx, recv, 0, false)? && !receiver_passed(cx, recv, field)?)
}

/// Whether the value piped into `f` (`value |> f`) goes to a parameter of
/// computation type.
pub(crate) fn piped_passed(cx: &Ctx, f: &Expr) -> Result<bool> {
    if matches!(f, Expr::Lam(..) | Expr::TypedLam(..)) {
        return Ok(false);
    }
    let (head, args) = head_and_args(f);
    Ok(passed_args(cx, head, &args, 1)?
        .last()
        .copied()
        .unwrap_or(false))
}

/// The type of the parameter that the value piped into `f` goes to, if known
/// ([`call_param_types`]).
fn piped_param_type(cx: &Ctx, f: &Expr) -> Result<Option<Value>> {
    let (head, args) = head_and_args(f);
    let types = call_param_types(cx, head, &args, 1)?;
    Ok(types.and_then(|mut types| types.pop()).flatten())
}

/// `f`'s head, and the arguments it is applied to.
fn head_and_args(f: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args = Vec::new();
    let mut head = f;
    while let Expr::App(g, a) = head {
        args.push(a.as_ref());
        head = g;
    }
    args.reverse();
    (head, args)
}

/// For a constructor with fields by name, a record literal, a tuple or a
/// list: whether each part (the fields' values in order, or the items)
/// goes to a place of computation type. A constructor's fields are known
/// from its declaration; the others only from `expected`. A record's base
/// is never passed. `None` if nothing is known.
fn passed_parts(cx: &Ctx, expr: &Expr, expected: Option<&Value>) -> Result<Option<Vec<bool>>> {
    let by_name = |slots: &[ParamSlot], fields: &[(AstName, Expr)]| -> Result<Vec<bool>> {
        let mut out = Vec::with_capacity(fields.len());
        for (name, _) in fields {
            out.push(match slots.iter().find(|s| *s.name == *name.text) {
                Some(slot) => is_comp_type(cx, &slot.ty)?,
                None => false,
            });
        }
        Ok(out)
    };
    let expected = match expected {
        Some(t) => Some(force(&cx.g(), t.clone())?),
        None => None,
    };
    Ok(match expr {
        Expr::CtorFields { ctor, fields, .. } => match cx.e.ctor_in_value(&ctor.text) {
            Some((d, c)) => {
                let params = match &expected {
                    Some(Value::Data(e, params)) if *e == d => Some(&params[..]),
                    _ => None,
                };
                Some(by_name(&ctor_slots(cx, d, c, params)?, fields)?)
            }
            _ => None,
        },
        Expr::Record { fields, .. } => match &expected {
            // A record still being declared has no constructor yet; the
            // literal's own check says so.
            Some(Value::Data(d, params))
                if cx.g().data(*d).record() && !cx.g().data(*d).ctors().is_empty() =>
            {
                Some(by_name(&ctor_slots(cx, *d, 0, Some(params))?, fields)?)
            }
            _ => None,
        },
        Expr::List(items, _) => match &expected {
            Some(Value::Data(d, params))
                if ((Ok(*d) == data(cx, Builtin::List)
                    || crate::check::is_non_empty_list(cx, *d))
                    && params.len() == 1)
                    || (crate::check::is_vec(cx, *d) && params.len() == 2) =>
            {
                let elem = is_comp_type(cx, &params[0])?;
                // A spread is a list, never a computation to pass.
                Some(
                    (items.iter())
                        .map(|item| elem && !matches!(item, Expr::Spread(..)))
                        .collect(),
                )
            }
            _ => None,
        },
        Expr::Tuple(..) => match &expected {
            Some(Value::Data(d, params))
                if Ok(*d) == data(cx, Builtin::Pair) && params.len() == 2 =>
            {
                Some(vec![
                    is_comp_type(cx, &params[0])?,
                    is_comp_type(cx, &params[1])?,
                ])
            }
            _ => None,
        },
        _ => None,
    })
}

// Computation mode

/// Whether `expr`, which [`may_perform`], performs only through calls whose
/// result is a computation in a bare row (`List.map f xs`, `{e} (List b)`):
/// in a pure context those may be plain calls, with the row settled by
/// unification (`check::pure_first`).
pub fn performs_only_in_bare_rows(cx: &Ctx, expr: &Expr, expected: Option<&Value>) -> Result<bool> {
    let before = cx.e.decl.bare_rows_pure.replace(true);
    let performs = may_perform_at(cx, expr, expected);
    cx.e.decl.bare_rows_pure.set(before);
    Ok(!performs?)
}

/// [`performs_only_in_bare_rows`], and `expr` has no call that can't be judged
/// ([`unjudged`]) either.
pub(crate) fn performs_in_bare_rows_alone(cx: &Ctx, expr: &Expr) -> Result<bool> {
    let counted = &cx.e.decl.further.unjudged_counted;
    let before = counted.replace(true);
    let alone = performs_only_in_bare_rows(cx, expr, None);
    counted.set(before);
    alone
}

/// Whether `ty` is a computation type, or a data type with one among its
/// arguments, at any depth. Only the arguments that are types are looked at:
/// a value isn't computed, which may take without end (`n + 2^128`, one
/// `Succ` at a time).
pub(crate) fn holds_computation(cx: &Ctx, ty: &Value) -> Result<bool> {
    let mut left = vec![ty.clone()];
    while let Some(ty) = left.pop() {
        if is_comp_type(cx, &ty)? {
            return Ok(true);
        }
        if let Value::Data(d, args) = force(&cx.g(), ty)? {
            for (at, arg) in args.iter().enumerate() {
                if is_type_argument(cx, d, &args, at)? {
                    left.push(arg.clone());
                }
            }
        }
    }
    Ok(false)
}

/// Whether `ty` is that of a computation which performs an ability.
pub(crate) fn performs_something(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(comp_parts(cx, &force(&cx.g(), ty.clone())?)?
        .is_some_and(|(row, _)| row.labels.iter().any(|l| l.ability != REC)))
}

/// Whether the argument `at` of the data type `d`, among its `args`, is a
/// type, by what `d` declares: `Type`, or an earlier parameter that is `Type`
/// here.
fn is_type_argument(cx: &Ctx, d: DataId, args: &[Value], at: usize) -> Result<bool> {
    let g = cx.g();
    let data = g.env.data(d);
    let Some((_, declared)) = data.params().iter().chain(data.indices()).nth(at) else {
        return Ok(false);
    };
    Ok(match declared.strip_loc() {
        Term::Sort(_) => true,
        Term::Var(back) => match at.checked_sub(1 + *back) {
            Some(earlier) => matches!(force(&g, args[earlier].clone())?, Value::Sort(_)),
            None => false,
        },
        _ => false,
    })
}

/// The pre-pass's answer for a call it can't judge: a function that isn't a
/// name (`(if c then f else g) ()`), a name bound inside the expression
/// asked about, whose type isn't in the context yet, or a method of a
/// receiver whose type can't be read off.
///
/// The first check of a declaration takes it to perform nothing, which is
/// right for most, and notes that it did ([`crate::further`]). If the
/// declaration then fails, it is checked once more, and the call may perform:
/// it's tried as plain code first, as a call in a bare row is
/// ([`performs_only_in_bare_rows`]), and run where that doesn't work.
///
/// Whether it runs is decided by the place it is written in, so that both
/// checks do the same: one that turns out a computation runs in a place that
/// needs a value (an operand, a parameter of a known type, a scrutinee whose
/// patterns take it apart, an item beside a value), which the first check
/// refuses, and stays as written, unrun, in one that takes any type
/// ([`Places`], [`value_beside_unrun`]).
fn unjudged(cx: &Ctx) -> bool {
    let decl = &cx.e.decl;
    (!decl.bare_rows_pure.get() || decl.further.unjudged_counted.get())
        && !decl.unjudged_pure.get()
        && decl.further.unjudged()
}

/// Whether `expr`, which [`may_perform`], does so only by calls that can't
/// be judged ([`unjudged`]): it has to be tried as plain code first.
pub(crate) fn unsure(cx: &Ctx, expr: &Expr) -> Result<bool> {
    unsure_at(cx, expr, None)
}

/// [`unsure`] for `expr` checked against `expected`.
pub(crate) fn unsure_at(cx: &Ctx, expr: &Expr, expected: Option<&Value>) -> Result<bool> {
    if cx.e.decl.further.check() == crate::further::Check::First {
        return Ok(false);
    }
    let before = cx.e.decl.unjudged_pure.replace(true);
    let performs = may_perform_at(cx, expr, expected);
    cx.e.decl.unjudged_pure.set(before);
    Ok(!performs?)
}

/// Whether `expr` is to be run where it stands, in a place that takes any
/// type: it may perform, and if that is only [`unsure`], it can't stay as
/// written. One that stays is elaborated by the same way as in a
/// declaration's first check, which for a line, a `let`'s value or a tail
/// runs it if its type turns out a computation's ([`run_computed_call`]).
pub(crate) fn to_run(cx: &mut Ctx, expr: &Expr) -> Result<bool> {
    Ok(may_perform(cx, expr)?
        && !(unsure(cx, expr)? && !matches!(as_plain(cx, expr, None)?, Plain::Fails)))
}

/// [`to_run`] where a value is needed, such as an operand: a computation is
/// run too.
fn to_run_for_value(cx: &mut Ctx, expr: &Expr) -> Result<bool> {
    Ok(may_perform(cx, expr)? && !(unsure(cx, expr)? && performs_nothing(cx, expr)?))
}

/// Whether elaborating `expr` may perform operations: it calls an operation,
/// an effectful function (with enough arguments), or contains sequencing,
/// `handle`, or a `let` whose value or rest may. Lambda bodies don't count,
/// and neither does a part that goes to a place of computation type
/// ([`is_comp_type`]): it's passed, not run.
pub fn may_perform(cx: &Ctx, expr: &Expr) -> Result<bool> {
    may_perform_at(cx, expr, None)
}

/// [`may_perform`] for `expr` checked against `expected`, which may say
/// that parts of a list, tuple or record literal are computations.
///
/// Programs nest deeply along a few forms: the rest of a block after a
/// `let`, an `else if`, and a chain of operators such as a long sum
/// (`1 + 1 + …`, nested on the left). Those are followed in a loop here,
/// asking about the parts in the order the recursion would, so the answer
/// and the work are the same but the depth isn't spent on them. That
/// matters in WebAssembly: the stack guard measures the stack in linear
/// memory, and this function's frames there are tiny next to its frames on
/// the engine's own stack, so a long sum overflowed V8's stack well inside
/// the guard (SW-3128). The other forms are kept out of line, in
/// [`compound_performs`] and [`call_performs`], so a level's frame stays
/// small.
///
/// The answers are remembered for the declaration ([`crate::performs_memo`]),
/// so asking about a part of an expression already asked about is a
/// lookup.
pub fn may_perform_at(cx: &Ctx, expr: &Expr, expected: Option<&Value>) -> Result<bool> {
    walk(cx, expr, expected, false)
}

/// [`may_perform_at`], where `live` says that `expr` is a part of an
/// expression the memo may record answers for.
fn walk(cx: &Ctx, expr: &Expr, expected: Option<&Value>, live: bool) -> Result<bool> {
    let mut memo = crate::performs_memo::Walk::start(cx, expr, live);
    let performs = walk_from(cx, expr, expected, &mut memo);
    memo.finish(cx, performs.as_ref().ok().copied());
    performs
}

fn walk_from(
    cx: &Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    memo: &mut crate::performs_memo::Walk,
) -> Result<bool> {
    let _names = bound_names::Mark::new();
    let (mut expr, mut expected) = (expr, expected);
    // `memo.live`, for the parts: past a `let`, the rest of the block is in
    // a context that won't ask about them again.
    let live = std::cell::Cell::new(memo.live);
    let may_perform = |cx: &Ctx, expr: &Expr| walk(cx, expr, None, live.get());
    loop {
        cx.g().machine.budget.nesting(crate::check::PASS)?;
        #[cfg(feature = "test-bypass")]
        crate::work_counts::walked();
        let literal = performs_by_expected(expr);
        if let Some(known) = memo.known(cx, expr, expected.is_some(), literal) {
            if crate::performs_memo::shadow() {
                let found = crate::performs_memo::without(cx, || walk(cx, expr, expected, false))?;
                assert_eq!(
                    known,
                    found,
                    "the effects memo's answer for the expression at {:?} differs from the \
                     pre-pass's (STITCHWORT_SHADOW_MEMO)",
                    expr.span()
                );
            }
            return Ok(known);
        }
        expr = match expr {
            Expr::Interpolated(text, _) => {
                expr = text;
                continue;
            }
            Expr::Var(_) | Expr::App(..) => return call_performs(cx, expr, 0, live.get()),
            Expr::Binary(BinOp::Eq, ..) => {
                return compound_performs(cx, expr, expected, live.get());
            }
            Expr::Binary(_, a, b, _) => {
                // The operators down the left, then the operand at the
                // bottom and the right operands from the bottom up.
                let mut rights = vec![&**b];
                let mut left = &**a;
                while let Expr::Binary(op, a, b, _) = left
                    && *op != BinOp::Eq
                {
                    cx.g().machine.budget.nesting(crate::check::PASS)?;
                    rights.push(b);
                    left = a;
                }
                if may_perform(cx, left)? {
                    return Ok(true);
                }
                let last = rights.remove(0);
                for right in rights.into_iter().rev() {
                    if may_perform(cx, right)? {
                        return Ok(true);
                    }
                }
                last
            }
            Expr::Neg(a, _, _) | Expr::Spread(a, _) => a,
            Expr::Ann(e, _, _) | Expr::NamedArg(_, e, _, _) => e,
            // A `let` performs what its value or the rest of the block does
            // (docs/proposals/let.md §5). The rest is judged here without the
            // name in the context, and asked again once it is.
            Expr::Let {
                name,
                ty,
                value,
                body,
                ..
            } => {
                if may_perform(cx, value)? {
                    return Ok(true);
                }
                bound_names::push_let(cx, &name.text, ty.as_deref(), value)?;
                // The rest of a block is asked about again, a `let` later,
                // in a context with one more name: a different key, which
                // finds this walk's answer for it only across inert
                // bindings (`performs_memo`). The values of the later
                // `let`s are asked about again in their own contexts, so
                // nothing reached from them is recorded: only the rest of
                // the block, one entry a `let`.
                memo.past_let = true;
                live.set(false);
                body
            }
            Expr::Seq(..) | Expr::Handle { .. } => return Ok(true),
            // The definitions are elaborated on their own; what's run is the
            // rest of the block (asked again once the names are in scope).
            Expr::LocalDefs { defs, body, .. } => {
                bound_names::push_definitions(cx, defs)?;
                body
            }
            Expr::If {
                binder,
                cond,
                then,
                otherwise,
                ..
            } => {
                if may_perform(cx, cond)? {
                    return Ok(true);
                }
                if let Some(proof) = binder {
                    bound_names::push(cx, &proof.text, Known::Proof, ReadType::default())?;
                }
                if may_perform(cx, then)? {
                    return Ok(true);
                }
                otherwise
            }
            // As the `if` a check is: a step that performs nothing is pure
            // too, and its nested form then goes the computation's way
            // (`if_line.rs`).
            Expr::IfLine {
                binder,
                cond,
                then,
                rest,
                ..
            } => {
                if may_perform(cx, cond)? {
                    return Ok(true);
                }
                if let Some(proof) = binder {
                    bound_names::push(cx, &proof.text, Known::Proof, ReadType::default())?;
                }
                if may_perform(cx, then)? {
                    return Ok(true);
                }
                rest
            }
            _ => return compound_performs(cx, expr, expected, live.get()),
        };
        expected = None;
    }
}

/// [`may_perform_at`] for the forms with more to work out than their parts:
/// pipes, `=`, matches, compounds and fields. `live` is [`walk`]'s.
#[inline(never)]
fn compound_performs(cx: &Ctx, expr: &Expr, expected: Option<&Value>, live: bool) -> Result<bool> {
    let may_perform = |cx: &Ctx, expr: &Expr| walk(cx, expr, None, live);
    let any = |items: &mut dyn Iterator<Item = &Expr>| -> Result<bool> {
        for item in items {
            if may_perform(cx, item)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    // The parts of a compound that perform, leaving out those passed.
    let parts = |items: &[&Expr]| -> Result<bool> {
        let mut passed: Option<Vec<bool>> = None;
        for (i, item) in items.iter().enumerate() {
            if !may_perform(cx, item)? {
                continue;
            }
            if passed.is_none() {
                passed = Some(passed_parts(cx, expr, expected)?.unwrap_or_default());
            }
            if !passed
                .as_ref()
                .and_then(|p| p.get(i))
                .copied()
                .unwrap_or(false)
            {
                return Ok(true);
            }
        }
        Ok(false)
    };
    Ok(match expr {
        // `x |> y => body` runs `body`; `x |> y z => …` is a function.
        Expr::Pipe(value, f) => {
            (may_perform(cx, value)? && !piped_passed(cx, f)?)
                || match &**f {
                    Expr::Lam(names, body, _) => {
                        names.len() == 1 && {
                            let _names = bound_names::Mark::new();
                            let ty = bound_names::read_type(cx, value)?;
                            bound_names::push(cx, &names[0].text, Known::Unknown, ty)?;
                            may_perform(cx, body)?
                        }
                    }
                    Expr::TypedLam(name, Mode::Explicit, ty, body, _) => {
                        let _names = bound_names::Mark::new();
                        let written = Known::Written((**ty).clone());
                        bound_names::push(cx, &name.text, written, ReadType::default())?;
                        may_perform(cx, body)?
                    }
                    f => call_performs(cx, f, 1, live)?,
                }
        }
        // An operand of `=` that is a computation is passed (D1140 (a)).
        Expr::Binary(BinOp::Eq, a, b, _) => {
            let mut performs = false;
            for side in [&**a, &**b] {
                if may_perform(cx, side)? && !passed_operand(cx, side)? {
                    performs = true;
                    break;
                }
            }
            performs
        }
        Expr::Match {
            scrutinees, alts, ..
        } => {
            if any(&mut scrutinees.iter().map(|s| &s.expr))? {
                return Ok(true);
            }
            let mut types = Vec::with_capacity(scrutinees.len());
            for s in scrutinees {
                types.push(bound_names::read_type(cx, &s.expr)?);
            }
            let _names = bound_names::Mark::new();
            bound_names::push_equations(cx, scrutinees)?;
            for alt in alts {
                let Some(body) = &alt.body else {
                    continue;
                };
                let _names = bound_names::Mark::new();
                bound_names::push_patterns(cx, &alt.patterns, scrutinees, &types)?;
                if may_perform(cx, body)? {
                    return Ok(true);
                }
            }
            false
        }
        Expr::List(items, _) => parts(&items.iter().collect::<Vec<_>>())?,
        Expr::Record { base, fields, .. } => {
            any(&mut base.iter().map(|b| &**b))?
                || parts(&fields.iter().map(|(_, e)| e).collect::<Vec<_>>())?
        }
        Expr::CtorFields { base, fields, .. } => {
            any(&mut base.iter().map(|b| &**b))?
                || parts(&fields.iter().map(|(_, e)| e).collect::<Vec<_>>())?
        }
        Expr::Field(e, field, _) => {
            (may_perform(cx, e)? && !receiver_passed(cx, e, field)?)
                || dot_performs(cx, e, field, &[], 0)?
        }
        Expr::Tuple(a, b, _) => parts(&[&**a, &**b])?,
        _ => false,
    })
}

/// Whether the call `expr` (a variable, or an application) may perform
/// operations, given `extra` more arguments (the value piped in by `|>`).
/// Out of line for the reason in [`may_perform_at`]. `live` is [`walk`]'s.
#[inline(never)]
fn call_performs(cx: &Ctx, expr: &Expr, extra: usize, live: bool) -> Result<bool> {
    let may_perform = |cx: &Ctx, expr: &Expr| walk(cx, expr, None, live);
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(a.as_ref());
        head = f;
    }
    // An argument performs unless it goes to a parameter of computation
    // type: then it's passed as it is ([`passed_args`]). Each argument is
    // looked at once: asking again, against its parameter's type, makes the
    // work double with each call nested in an argument (SW-439). Only a
    // literal's answer depends on that type, so only a literal is asked
    // against it, and anything else that performs isn't passed unless its
    // parameter's type is a computation type.
    let mut types: Option<Option<Vec<Option<Value>>>> = None;
    let mut param_type = |written: usize| -> Result<Option<Value>> {
        if types.is_none() {
            let in_order: Vec<&Expr> = args.iter().rev().copied().collect();
            types = Some(call_param_types(cx, head, &in_order, 0)?);
        }
        Ok(types
            .as_ref()
            .and_then(|t| t.as_ref())
            .and_then(|t| t.get(written).cloned().flatten()))
    };
    for (i, arg) in args.iter().enumerate() {
        let written = args.len() - 1 - i;
        let value = arg_value(arg);
        let performs = if performs_by_expected(value) {
            let ty = param_type(written)?;
            if let Some(ty) = &ty
                && is_comp_type(cx, ty)?
            {
                continue;
            }
            walk(cx, value, ty.as_ref(), live)?
        } else {
            may_perform(cx, value)?
                && !match param_type(written)? {
                    Some(ty) => is_comp_type(cx, &ty)?,
                    None => false,
                }
        };
        if performs {
            return Ok(true);
        }
    }
    let explicit = extra
        + args
            .iter()
            .filter(|a| !matches!(a, Expr::NamedArg(.., Bracket::Square)))
            .count();
    // With explicit arguments by name, what the call reaches is where they
    // put it: up to the last one given, or, if it leaves a parameter out,
    // up to that parameter, since the rest is inside the function it
    // becomes (docs/proposals/named-arguments.md §4.5 R3).
    // A function with parameter defaults reaches the defaulted parameters
    // too (docs/proposals/signature-defaults.md §6.1).
    if let Expr::Var(name) = head
        && let Stands::Bound(bound) = bound_names::stands_for(&name.text)
    {
        let (at, unknown) = (bound.at, matches!(bound.known, Known::Unknown));
        let performs = bound_performs(cx, bound, explicit)?;
        // As a name alone that performs nothing, it reads as one bound to
        // data does once it is in the context.
        if explicit > 0 || performs {
            bound_names::note_read(cx, &name.text);
        } else if unknown {
            bound_names::note_alone(cx, at);
        }
        return Ok(performs);
    }
    let defaults = match head {
        Expr::Var(name) => crate::defaults::of_name(cx, &name.text),
        _ => None,
    };
    let named = defaults.is_some()
        || args
            .iter()
            .any(|a| matches!(a, Expr::NamedArg(.., Bracket::Round)));
    args.reverse();
    let reached = |ty: &Value| {
        crate::named::reached(cx, ty, expr, &args, extra, defaults.clone()).unwrap_or(explicit)
    };
    Ok(match head {
        Expr::Var(name) => match head_type(cx, name) {
            // An operation on its own is a function value.
            HeadType::Op => explicit > 0,
            HeadType::Typed(ty) if named => type_performs(cx, ty.clone(), reached(&ty))?,
            HeadType::Typed(ty) => type_performs(cx, ty, explicit)?,
            HeadType::Def(id) if named => {
                let ty = crate::kernel::def_ty(&cx.g(), id)?;
                type_performs(cx, ty.clone(), reached(&ty))?
            }
            HeadType::Def(id) => def_performs_after(cx, id, explicit)?,
            HeadType::Method(recv, field) => {
                method_receiver_runs(cx, &recv, &field)?
                    || dot_performs(cx, &recv, &field, &args, extra)?
            }
            HeadType::Ctor(..) | HeadType::Other => false,
            HeadType::Several => explicit > 0 && unjudged(cx),
        },
        Expr::Field(recv, field, _) => {
            (may_perform(cx, recv)? && !receiver_passed(cx, recv, field)?)
                || dot_performs(cx, recv, field, &args, extra)?
        }
        other => match lambda_performs(cx, other, &args, extra, 0, live)? {
            // A lambda called in place, `(x => parse x) t`, runs its body.
            Some(performs) => performs,
            None => match bracketed_call(cx, other, &args, extra)? {
                // `(f a) b` is the call `f a b`, so it performs what `f`
                // does given both; `(f a)` alone is judged as a call of
                // one argument (SW-5448).
                // Depth: each call goes one pair of written brackets in, so
                // the parser's nesting limit bounds it.
                Some(call) => match lambda_stages(cx, call, explicit, live)? {
                    Some(performs) => performs || unjudged(cx),
                    None => call_performs(cx, call, explicit, live)?,
                },
                // The function is worked out by an `if`, a `match` or the
                // like: only elaborating it says what it does.
                None => {
                    may_perform(cx, other)?
                        || runs_in_brackets(cx, other)?.is_some()
                        || (explicit > 0 && unjudged(cx))
                }
            },
        },
    })
}

/// The call in the brackets of `head`, a call's head, if it performs before
/// it gives the function that is applied: `staged x` in `(staged x) 4`, where
/// `staged` is `Nat → {Fail} (Nat → Nat)` (SW-9116). A call in a bare row
/// counts only in the last check ([`bare_rows_last`]).
fn runs_in_brackets<'e>(cx: &Ctx, head: &'e Expr) -> Result<Option<&'e Expr>> {
    let mut inner = head;
    while let Expr::Bracketed(e, _) = inner {
        inner = e;
    }
    if std::ptr::eq(inner, head) || !matches!(inner, Expr::App(..) | Expr::Field(..)) {
        return Ok(None);
    }
    // Depth: each call goes one pair of written brackets in, so the parser's
    // nesting limit bounds it.
    let performs = bare_rows_last(cx, inner.span(), || may_perform(cx, inner))?;
    Ok(performs.then_some(inner))
}

/// Whether `call`, in the brackets of a call's head, is of a lambda or a method
/// section in place that performs before it gives the function applied:
/// `(b => b.checked) box` in `((b => b.checked) box) 3`, where `Box.checked` is
/// `Box → {Fail} (Nat → Nat)` (SW-9136), or once it is given the `after`
/// arguments after the brackets ([`given_the_rest`]). Only in the declaration's last check, so
/// what is accepted without keeps its term. `None` before, for any other call,
/// and if its arguments don't reach the body: [`call_performs`] judges it with
/// the arguments of both brackets, and then the types of the inner ones aren't
/// looked at. Never both ways in one check: [`crate::performs_memo`] has one
/// answer for the body, whatever is known of the parameters.
fn lambda_stages(cx: &Ctx, call: &Expr, after: usize, live: bool) -> Result<Option<bool>> {
    let mut args = Vec::new();
    let mut head = call;
    while let Expr::App(f, a) = head {
        args.push(a.as_ref());
        head = f;
    }
    let mut lambda = head;
    while let Expr::Bracketed(inner, _) = lambda {
        lambda = inner;
    }
    if args.is_empty() || !matches!(lambda, Expr::Lam(..)) {
        return Ok(None);
    }
    let last_check = &cx.e.decl.last_check;
    if !last_check.arguments_first() {
        last_check.note_lambda(call.span());
        return Ok(None);
    }
    args.reverse();
    lambda_performs(cx, head, &args, 0, after, live)
}

/// What `judge` says of the call at `at`, whose callbacks may turn out pure: a
/// call in a bare row (`{e} b`) counts as performing only in the
/// declaration's last check ([`crate::last_check`]), and what differs is
/// noted before (SW-9128). So what is accepted without keeps its term.
fn bare_rows_last(cx: &Ctx, at: Span, judge: impl Fn() -> Result<bool>) -> Result<bool> {
    let around = cx.e.decl.bare_rows_pure.replace(true);
    let performs = judge();
    cx.e.decl.bare_rows_pure.set(around);
    let performs = performs?;
    if around || performs {
        return Ok(performs);
    }
    if !judge()? {
        return Ok(false);
    }
    let last_check = &cx.e.decl.last_check;
    if !last_check.arguments_first() {
        last_check.note_lambda(at);
    }
    Ok(last_check.arguments_first())
}

/// Whether the method call `recv.field args` performs before it is given the
/// last of its arguments, giving the function that takes the rest: `box.staged
/// 3 4`, where `Box.staged` is `Box → Nat → {Fail} (Nat → Nat)`. A bare row
/// counts only in the last check ([`bare_rows_last`]).
fn stage_inside(cx: &Ctx, recv: &Expr, field: &AstName, args: &[Expr]) -> Result<bool> {
    let explicit = (args.iter())
        .filter(|a| !matches!(a, Expr::NamedArg(.., Bracket::Square)))
        .count();
    if explicit == 0 || crate::dot::helper(cx, recv, field).is_some() {
        return Ok(false);
    }
    let Some(f) = crate::dot::target(cx, recv, field)? else {
        return Ok(false);
    };
    // The receiver is the first explicit argument, and a default left out is
    // one more.
    let defaults = crate::defaults::of_head(cx, &Term::Def(f));
    let named =
        |name: &str| (args.iter()).any(|a| matches!(a, Expr::NamedArg(n, ..) if n.text == name));
    let left_out = match defaults {
        Some(defaults) => left_out(cx, &crate::kernel::def_ty(&cx.g(), f)?, defaults, &named)?,
        None => 0,
    };
    bare_rows_last(cx, recv.span().to(field.span), || {
        for given in 1..=explicit + left_out {
            if def_after(cx, f, given)? == After::Computation {
                return Ok(true);
            }
        }
        Ok(false)
    })
}

/// The call inside `head`'s brackets, `f a` in `(f a)`, when the arguments
/// after the brackets carry on its spine: it isn't a function with
/// parameter defaults, which the brackets finish before the arguments
/// after them, `args` and `extra` more, are given
/// (docs/proposals/signature-defaults.md §6.3).
fn bracketed_call<'e>(
    cx: &Ctx,
    head: &'e Expr,
    args: &[&Expr],
    extra: usize,
) -> Result<Option<&'e Expr>> {
    let Expr::Bracketed(..) = head else {
        return Ok(None);
    };
    let mut inner = head;
    while let Expr::Bracketed(e, _) = inner {
        inner = e;
    }
    let mut callee = inner;
    while let Expr::App(f, _) | Expr::Bracketed(f, _) = callee {
        callee = f;
    }
    Ok(match callee {
        Expr::Var(name) if crate::defaults::of_name(cx, &name.text).is_some() => None,
        Expr::Field(..) => {
            // Any expression stands for the value piped in.
            let mut after: Vec<_> = (0..extra)
                .map(|_| crate::check::Arg::Explicit(head))
                .collect();
            after.extend(args.iter().map(|a| crate::check::arg_of(a)));
            (!crate::dot::finishes(cx, inner, &after)?).then_some(inner)
        }
        Expr::Var(_) | Expr::Lam(..) | Expr::TypedLam(..) => Some(inner),
        _ => None,
    })
}

/// Whether `body`, the body of a lambda called in place, performs
/// abilities. A sequence `a; b` is judged by its lines: [`walk`] counts
/// every sequence as performing, since a block is elaborated as a
/// computation, but a call of `x => (x; 1)` runs nothing, and checked as
/// a computation its result type `?t x`, applied to an argument that
/// isn't a variable, can't be solved (SW-5490).
fn body_performs(cx: &Ctx, body: &Expr, live: bool) -> Result<bool> {
    let mut body = body;
    loop {
        while let Expr::Bracketed(inner, _) = body {
            body = inner;
        }
        match body {
            Expr::Seq(first, rest) => {
                if walk(cx, first, None, live)? {
                    return Ok(true);
                }
                body = rest;
            }
            _ => return walk(cx, body, None, live),
        }
    }
}

/// Whether `body`, of the lambda or section at `at` called in place, performs
/// given `rest` more arguments than the lambda has parameters: `b.checked` in
/// `(b => b.checked) box 4`, where `Box.checked` is `Box → Nat → {Fail} Nat`
/// (SW-9143). Only in the declaration's last check ([`crate::last_check`]), so
/// what is accepted without keeps its term.
fn given_the_rest(cx: &Ctx, at: Span, body: &Expr, rest: usize, live: bool) -> Result<bool> {
    let mut body = body;
    while let Expr::Bracketed(inner, _) = body {
        body = inner;
    }
    // Depth: `body` is a part of the call that `call_performs` asks about.
    if rest == 0
        || !matches!(body, Expr::Var(_) | Expr::App(..) | Expr::Field(..))
        || !call_performs(cx, body, rest, live)?
    {
        return Ok(false);
    }
    let last_check = &cx.e.decl.last_check;
    if !last_check.arguments_first() {
        last_check.note_lambda(at);
    }
    Ok(last_check.arguments_first())
}

/// Whether `head`, a lambda, performs given `args` and `extra` more explicit
/// arguments, then `after` more in the brackets around; `None` if it isn't one,
/// or `args` and `extra` don't reach its body.
fn lambda_performs(
    cx: &Ctx,
    head: &Expr,
    args: &[&Expr],
    extra: usize,
    after: usize,
    live: bool,
) -> Result<Option<bool>> {
    let explicit = extra
        + (args.iter())
            .filter(|a| !matches!(a, Expr::NamedArg(.., Bracket::Square)))
            .count();
    let Some((params, body)) = lambda_reached(head, explicit) else {
        return section_performs(cx, head, args, extra, after, live);
    };
    let in_order = extra == 0 && !args.iter().any(|a| matches!(a, Expr::NamedArg(..)));
    let mut bindings = Vec::with_capacity(params.len());
    for (i, (_, written)) in params.iter().enumerate() {
        bindings.push(match (written, args.get(i)) {
            (Some(ty), _) => (Known::Written((*ty).clone()), ReadType::default()),
            (None, Some(arg)) if in_order => (Known::Unknown, bound_names::read_type(cx, arg)?),
            (None, _) => (Known::Unknown, ReadType::default()),
        });
    }
    let _names = bound_names::Mark::new();
    for ((name, _), (known, ty)) in params.iter().zip(bindings) {
        bound_names::push(cx, &name.text, known, ty)?;
    }
    // Arguments left over go to what the body returns.
    let rest = explicit - params.len();
    Ok(Some(
        body_performs(cx, body, live)?
            || given_the_rest(cx, head.span(), body, rest + after, live)?
            || (rest > 0 && unjudged(cx)),
    ))
}

/// Whether `head`, a method section called in place, performs given `args` and
/// `extra` more: `(.opened) box`, as `box.opened` does. `None` if it isn't a
/// section, or its first argument isn't one written after it. A call in a bare
/// row counts only in the last check ([`bare_rows_last`]).
fn section_performs(
    cx: &Ctx,
    head: &Expr,
    args: &[&Expr],
    extra: usize,
    after: usize,
    live: bool,
) -> Result<Option<bool>> {
    let mut section = head;
    while let Expr::Bracketed(inner, _) = section {
        section = inner;
    }
    let Expr::Lam(names, body, _) = section else {
        return Ok(None);
    };
    let first = match args.first() {
        Some(first) if extra == 0 && !matches!(first, Expr::NamedArg(..)) => first,
        _ => return Ok(None),
    };
    if section.section_name().is_none() {
        return Ok(None);
    }
    let ty = bound_names::read_type(cx, first)?;
    let _names = bound_names::Mark::new();
    bound_names::push(cx, &names[0].text, Known::Unknown, ty)?;
    let performs = bare_rows_last(cx, section.span(), || body_performs(cx, body, live))?;
    let rest = (args.iter())
        .filter(|a| !matches!(a, Expr::NamedArg(.., Bracket::Square)))
        .count()
        - 1;
    Ok(Some(
        performs
            || given_the_rest(cx, section.span(), body, rest + after, live)?
            || (args.len() > 1 && unjudged(cx)),
    ))
}

/// Whether the body of `lambda` performs, by what is known of its
/// parameters before it is elaborated: their types if written, so that one
/// that has the name of an operation isn't taken for it.
pub(crate) fn lambda_body_performs(cx: &Ctx, lambda: &Expr) -> Result<bool> {
    let Some((params, body)) = lambda_reached(lambda, usize::MAX) else {
        return Ok(false);
    };
    let _names = bound_names::Mark::new();
    for (name, written) in params {
        let known = written.map_or(Known::Unknown, |ty| Known::Written(ty.clone()));
        bound_names::push(cx, &name.text, known, ReadType::default())?;
    }
    Ok(may_perform(cx, body)? && !unsure(cx, body)?)
}

/// A lambda's parameter, with its type if that is written.
type LambdaParam<'e> = (&'e AstName, Option<&'e Expr>);

/// The parameters and the body of `head`, a lambda (bracketed or not, its
/// curried lambdas taken in), if `explicit` arguments reach the body: as many
/// as its explicit parameters, or more.
fn lambda_reached(head: &Expr, explicit: usize) -> Option<(Vec<LambdaParam<'_>>, &Expr)> {
    let mut e = head;
    while let Expr::Bracketed(inner, _) = e {
        e = inner;
    }
    let mut params = Vec::new();
    loop {
        match e {
            Expr::Lam(names, body, _) if e.section_name().is_none() => {
                params.extend(names.iter().map(|name| (name, None)));
                e = body;
            }
            Expr::TypedLam(name, Mode::Explicit, ty, body, _) => {
                params.push((name, Some(&**ty)));
                e = body;
            }
            _ => break,
        }
    }
    (!params.is_empty() && params.len() <= explicit).then_some((params, e))
}

/// Whether `recv.field` given `args`, and `extra` more arguments (the value
/// piped in), reaches a computation type, when what it calls can be found
/// without elaborating `recv`.
fn dot_performs(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[&Expr],
    extra: usize,
) -> Result<bool> {
    let explicit = extra
        + args
            .iter()
            .filter(|a| !matches!(a, Expr::NamedArg(.., Bracket::Square)))
            .count();
    // A local definition named from outside: the receiver isn't an argument.
    if let Some(f) = crate::dot::helper(cx, recv, field) {
        return def_performs_after(cx, f, explicit);
    }
    let Some(f) = crate::dot::target(cx, recv, field)? else {
        return Ok(crate::dot::unread(cx, recv, field)?
            && !bound_names::plain_field(cx, recv, field, explicit)?
            && unjudged(cx));
    };
    // A function with parameter defaults reaches the defaulted parameters
    // the call leaves out too, as it does called by its name
    // ([`call_performs`]; docs/proposals/signature-defaults.md §6.1). The
    // receiver is one more positional argument.
    if let Some(defaults) = crate::defaults::of_head(cx, &Term::Def(f)) {
        let ty = crate::kernel::def_ty(&cx.g(), f)?;
        let reached = crate::named::reached(cx, &ty, recv, args, extra + 1, Some(defaults))
            .unwrap_or(explicit + 1);
        return type_performs(cx, ty, reached);
    }
    def_performs_after(cx, f, explicit + 1)
}

pub(crate) enum HeadType {
    Op,
    Typed(Value),
    Def(DefId),
    Ctor(DataId, usize),
    /// `C.f`, one name as written, that is a method called on `C`
    /// ([`crate::dot::method_name`]): `C` and `f`.
    Method(Box<Expr>, AstName),
    /// A name of several declarations: the types around it pick one.
    Several,
    Other,
}

/// `play start ()`, an effectful call applied one argument at a time, where
/// `start` is a function: the `()` was meant for `start` (`play (start ())`)
/// when `play` doesn't take a function there (the error is about `start`), or
/// when it does and what it returns isn't a function (the error is about the
/// `()`). `callee_ty` is the type of what `given[i]` was applied to.
fn unit_call_hint(
    cx: &Ctx,
    head: &Expr,
    callee_ty: &Value,
    given: &[Arg],
    i: usize,
    e: Diagnostic,
) -> Diagnostic {
    let Expr::Var(function) = head else {
        return e;
    };
    let name = match (
        e.code,
        i.checked_sub(1).map(|p| &given[p]),
        &given[i],
        given.get(i + 1),
    ) {
        (
            "E-NOT-A-FUNCTION",
            Some(Arg::Explicit(Expr::Var(name))),
            Arg::Explicit(Expr::Unit(_)),
            _,
        ) => name,
        (
            "E-TYPE-MISMATCH",
            _,
            Arg::Explicit(Expr::Var(name)),
            Some(Arg::Explicit(Expr::Unit(_))),
        ) if !takes_function(cx, callee_ty) => name,
        _ => return e,
    };
    let ty = match head_type(cx, name) {
        HeadType::Typed(ty) => ty,
        HeadType::Def(id) => match crate::kernel::def_ty(&cx.g(), id) {
            Ok(ty) => ty,
            Err(_) => return e,
        },
        _ => return e,
    };
    if !matches!(force(&cx.g(), ty), Ok(Value::Pi(_, Icit::Explicit, ..))) {
        return e;
    }
    e.with_note(crate::check::unit_call_note(&function.text, &name.text))
}

/// Whether `ty` is a function whose first parameter is a function.
fn takes_function(cx: &Ctx, ty: &Value) -> bool {
    let g = cx.g();
    match force(&g, ty.clone()) {
        Ok(Value::Pi(_, _, dom, _, _)) => matches!(force(&g, (*dom).clone()), Ok(Value::Pi(..))),
        _ => false,
    }
}

pub(crate) fn head_type(cx: &Ctx, name: &AstName) -> HeadType {
    let Some(text) = bound_names::outside(cx, &name.text) else {
        return HeadType::Other;
    };
    let (local, level) = crate::performs_memo::head(cx, || (cx.local(&text), cx.lookup(&text)));
    if let Ok(Some((_, ty))) = local {
        return HeadType::Typed(ty);
    }
    if let Some(level) = level {
        return HeadType::Typed(cx.types[level].clone());
    }
    let global = cx.e.named(&text);
    if global.is_some() {
        crate::performs_memo::global(cx, &text);
    }
    match global {
        Some((Global::Op(..), _)) => HeadType::Op,
        Some((Global::Def(id), _)) => HeadType::Def(*id),
        Some((Global::Ctor(d, c), _)) => HeadType::Ctor(*d, *c),
        Some((Global::Data(_), _)) => match cx.e.new_type_alone(&text) {
            Some(d) => HeadType::Ctor(d, 0),
            None => HeadType::Other,
        },
        Some(_) => HeadType::Other,
        None if matches!(cx.e.resolve(&text), crate::scope::Resolved::Ambiguous(..)) => {
            crate::performs_memo::global(cx, &text);
            HeadType::Several
        }
        None => match crate::dot::method_name(cx, name) {
            Some((recv, field)) => HeadType::Method(Box::new(recv), field),
            None => HeadType::Other,
        },
    }
}

/// Whether a binding of type `ty`, the last in `cx`, is one the effects
/// memo can reuse answers across (`performs_memo`'s module doc): as a call's
/// head it decides nothing differently from a name that finds nothing,
/// and no solution of a metavariable can change that. [`performs_after`]
/// gives `false` for it whatever the arguments, since `ty` is neither a
/// computation type at `cx`'s level (what its first step asks) nor a
/// function; so [`pi_slots`] gives no parameters, and no argument goes to
/// a computation type. A data type, a sort, an equality or a type stuck on
/// a rigid variable (`Neutral(Head::Var, _)`) keeps its head whatever is
/// solved later; anything else (a function type, an unsolved metavariable,
/// a definition stuck on one) doesn't count. An equality or a type stuck on
/// a rigid variable is safe because it can change only by narrowing, which
/// gives the context a new identity and breaks `extends()`, and a `let`
/// slot is never stored as its own variable (`define` stores the value or a
/// deferred metavariable, so a transparent `let` can't hide behind
/// `Neutral(Var)`). Don't add another stuck type (a definition or
/// metavariable head) without that argument: it can become a function
/// without narrowing. (An unsolved metavariable is let through by the memo
/// only with a check at each reuse: [`pending_binding_holds`].)
pub(crate) fn inert_binding_type(cx: &Ctx, ty: &Value) -> bool {
    if !matches!(comp_parts_at(cx, cx.level(), ty), Ok(None))
        || !matches!(is_comp_type(cx, ty), Ok(false))
    {
        return false;
    }
    matches!(
        force(&cx.g(), ty.clone()),
        Ok(Value::Data(..) | Value::Sort(_) | Value::Eq(..) | Value::Neutral(Head::Var(..), _))
    )
}

/// Whether `ty`, a binding's type, is a metavariable not yet solved (the
/// type of `let n := 3` until it defaults). The effects memo continues a
/// chain across such a binding, as across an inert one, on the condition
/// that [`pending_binding_holds`] is still true at each reuse: a walk now
/// would treat the unsolved type as [`inert_binding_type`] does a data
/// type (no parameters, no computation type), so it answers as a name that
/// finds nothing, until the metavariable is solved to something else.
pub(crate) fn unsolved_binding_type(cx: &Ctx, ty: &Value) -> bool {
    matches!(
        force(&cx.g(), ty.clone()),
        Ok(Value::Neutral(Head::Meta(_), _))
    )
}

/// Whether a binding whose type was [`unsolved_binding_type`] when the memo
/// continued a chain across it still lets that chain's answers be reused:
/// the type is still unsolved, or has been solved to an
/// [`inert_binding_type`] (`Nat`, say, once a literal defaults).
pub(crate) fn pending_binding_holds(cx: &Ctx, ty: &Value) -> bool {
    unsolved_binding_type(cx, ty) || inert_binding_type(cx, ty)
}

/// What [`def_performs_after`]'s answer is remembered by: the definition, the
/// explicit arguments, the abilities declared so far, whether a description's
/// recursion is in scope, and whether bare rows count (`bare_rows_pure`).
pub(crate) type PerformsKey = (DefId, usize, usize, bool, bool);

/// [`performs_after`] for a call of definition `id`. Remembered for a final
/// definition (`Elaborator::performs`): its type never changes, and this is
/// asked for every call each time an expression around it is checked. What
/// else the answer reads (the abilities declared so far, and whether a
/// description's recursion is in scope, [`decode`]) is part of the key.
pub(crate) fn def_performs_after(cx: &Ctx, id: DefId, explicit: usize) -> Result<bool> {
    Ok(def_after(cx, id, explicit)?.performs(cx))
}

fn def_after(cx: &Ctx, id: DefId, explicit: usize) -> Result<After> {
    let g = cx.g();
    let key = (
        id,
        explicit,
        cx.e.tables.abilities.count(),
        cx.e.decl.recursion.is_some(),
        cx.e.decl.bare_rows_pure.get(),
    );
    if let Some(&known) = cx.e.caches.performs.borrow().get(&key) {
        // A memo keyed by a declaration: a hit is a read of it.
        crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
        return Ok(known);
    }
    let find = || after(cx, crate::kernel::def_ty(&g, id)?, explicit);
    if g.def(id).state() != stitchwort_core::globals::State::Final {
        return find();
    }
    // As if it took no steps: who asks first would run out sooner than who asks
    // next, and with the library checked in this run nobody is first (SW-8957).
    let budget = &g.machine.budget;
    let found = budget.unseen(budget.limits(), find)?;
    cx.e.caches.performs.borrow_mut().insert(key, found);
    Ok(found)
}

/// Whether a function of type `ty`, given `explicit` arguments, reaches a
/// computation type. While `bare_rows_pure` is set, a computation in a bare
/// row (`{e} b`) doesn't count.
fn performs_after(cx: &Ctx, ty: Value, explicit: usize) -> Result<bool> {
    Ok(after(cx, ty, explicit)? == After::Computation)
}

/// Whether a function of type `ty`, given `explicit` arguments, gives a value,
/// a computation in a bare row counted as none.
pub(crate) fn gives_value(cx: &Ctx, ty: Value, explicit: usize) -> Result<bool> {
    let before = cx.e.decl.bare_rows_pure.replace(false);
    let after = after(cx, ty, explicit);
    cx.e.decl.bare_rows_pure.set(before);
    Ok(matches!(after?, After::Value | After::Given))
}

/// [`performs_after`] for a call the pre-pass judges, where the type may not
/// say ([`unjudged`]).
fn type_performs(cx: &Ctx, ty: Value, explicit: usize) -> Result<bool> {
    Ok(after(cx, ty, explicit)?.performs(cx))
}

/// What a function's type says it gives after some arguments.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum After {
    Computation,
    Value,
    /// The type doesn't say: it is unknown, or a type variable, which may
    /// stand for another function, meets an argument.
    Open,
    /// A computation in a row that is a parameter of the function's own, which
    /// the arguments decide: `Effect.Comp e r a` of `passOn (c: Effect.Comp e
    /// r a)` (SW-8121).
    Given,
}

impl After {
    fn performs(self, cx: &Ctx) -> bool {
        match self {
            After::Computation => true,
            After::Value => false,
            After::Open | After::Given => unjudged(cx),
        }
    }
}

fn after(cx: &Ctx, ty: Value, explicit: usize) -> Result<After> {
    after_at(cx, cx.level(), ty, explicit)
}

/// [`after`] for a type with `level` variables in scope.
fn after_at(cx: &Ctx, mut level: usize, mut ty: Value, mut explicit: usize) -> Result<After> {
    let g = cx.g();
    loop {
        if let Some((row, _)) = comp_parts_at(cx, level, &ty)? {
            return Ok(if row.is_bare() && cx.e.decl.bare_rows_pure.get() {
                After::Value
            } else {
                After::Computation
            });
        }
        match force(&g, ty)? {
            Value::Pi(_, icit, _, cod, binder) => {
                if !icit.is_implicit() {
                    if explicit == 0 {
                        return Ok(After::Value);
                    }
                    explicit -= 1;
                }
                ty = cod.open(&g, level, binder)?;
                level += 1;
            }
            Value::Data(d, args) => {
                let of_row = |args: &[Value]| -> Result<bool> {
                    Ok(matches!(force(&g, args[0].clone())?,
                        Value::Neutral(Head::Var(l, ..), _) if l >= cx.level()))
                };
                return Ok(match data(cx, Builtin::Comp) {
                    Ok(comp) if comp == d && of_row(&args)? => After::Given,
                    _ => After::Value,
                });
            }
            Value::Sort(_) | Value::Eq(..) => return Ok(After::Value),
            _ if explicit > 0 => return Ok(After::Open),
            _ => return Ok(After::Value),
        }
    }
}

/// How many levels past the context's the variables of a type read off for a
/// bound name are kept within, the stand-ins among them
/// ([`crate::bound_names`]).
const STAND_INS: usize = 256;

/// The type of what a function of type `ty` returns given `explicit`
/// arguments, or `ty` itself, with what it performs run; `None` if it doesn't
/// say. The parameters gone past are stand-ins ([`crate::bound_names`]).
pub(crate) fn given(cx: &Ctx, ty: Value, explicit: usize) -> Result<Option<Value>> {
    given_filled(cx, ty, explicit, &[])
}

/// [`given`] for a dot call, whose receiver, the first explicit argument, is
/// of type `receiver`: a parameter that stands by itself as an argument of
/// the data type the function takes there is what that type has in its place.
pub(crate) fn given_to(
    cx: &Ctx,
    ty: Value,
    explicit: usize,
    receiver: Option<Value>,
) -> Result<Option<Value>> {
    let g = cx.g();
    let level = cx.level();
    let mut filled = Vec::new();
    let mut at = ty.clone();
    let dom = loop {
        match force(&g, at)? {
            Value::Pi(_, icit, _, cod, binder) if icit.is_implicit() => {
                at = cod.open(&g, level + filled.len(), binder)?;
                filled.push(None);
            }
            Value::Pi(_, _, dom, ..) => break Some(dom),
            _ => break None,
        }
    };
    if let (Some(dom), Some(receiver)) = (dom, receiver)
        && let (Value::Data(takes, params), Value::Data(of, args)) =
            (force(&g, (*dom).clone())?, force(&g, receiver)?)
        && takes == of
        && params.len() == args.len()
    {
        for (param, arg) in params.iter().zip(args.iter()) {
            if let Value::Neutral(Head::Var(var, ..), spine) = force(&g, param.clone())?
                && spine.is_empty()
                && let Some(place) = var.checked_sub(level).and_then(|i| filled.get_mut(i))
            {
                *place = Some(arg.clone());
            }
        }
    }
    given_filled(cx, ty, explicit, &filled)
}

/// [`given`], where the parameters gone past first are what `filled` has.
fn given_filled(
    cx: &Ctx,
    mut ty: Value,
    mut explicit: usize,
    filled: &[Option<Value>],
) -> Result<Option<Value>> {
    let g = cx.g();
    let mut level = cx.level();
    loop {
        if let Some((_, result)) = comp_parts_at(cx, cx.level() + STAND_INS, &ty)? {
            ty = result;
            continue;
        }
        match force(&g, ty)? {
            Value::Pi(_, icit, _, cod, binder) if icit.is_implicit() || explicit > 0 => {
                if !icit.is_implicit() {
                    explicit -= 1;
                }
                ty = match filled.get(level - cx.level()) {
                    Some(Some(value)) => cod.apply(&g, value.clone())?,
                    _ => cod.open(&g, level, binder)?,
                };
                level += 1;
            }
            end => return Ok((explicit == 0).then_some(end)),
        }
    }
}

/// Whether a call of a name bound inside the expression, given `explicit`
/// arguments, performs, by what is known of it.
fn bound_performs(cx: &Ctx, bound: bound_names::Bound, explicit: usize) -> Result<bool> {
    let ty = match bound.known {
        Known::Proof => return Ok(false),
        Known::Unknown if explicit == 0 && bound.plain => return Ok(false),
        Known::Written(ty) => return Ok(written_after(cx, &ty, explicit)?.performs(cx)),
        Known::Value(_) | Known::Result if explicit == 0 => return Ok(false),
        // Applied to these arguments.
        Known::Value(value) => {
            return bound_names::verdict(cx, bound.at, explicit, || {
                Ok(
                    match lambda_performs(cx, &value, &[], explicit, 0, false)? {
                        Some(performs) => performs,
                        None if matches!(value, Expr::App(..)) => {
                            call_performs(cx, &value, explicit, false)?
                        }
                        None => false,
                    },
                )
            });
        }
        Known::Name(_) | Known::Result | Known::Unknown => bound.ty,
    };
    let Some(ty) = ty else {
        return Ok(unjudged(cx));
    };
    Ok(
        match after_at(cx, cx.level() + STAND_INS, ty.clone(), explicit)? {
            // What it returns may be a computation where a stand-in is.
            After::Value => match given(cx, ty, explicit)? {
                Some(end) => bound_names::stands_in(cx, &end)? && unjudged(cx),
                None => false,
            },
            after => after.performs(cx),
        },
    )
}

/// [`after`] for a type as written, which isn't elaborated.
fn written_after(cx: &Ctx, ty: &Expr, mut explicit: usize) -> Result<After> {
    let mut ty = ty;
    loop {
        ty = match ty {
            Expr::Bracketed(inner, _) => inner,
            Expr::Effect(row, _) => {
                return Ok(if row.is_bare_tail() && cx.e.decl.bare_rows_pure.get() {
                    After::Value
                } else {
                    After::Computation
                });
            }
            Expr::Pi { implicit, cod, .. } => {
                if !implicit {
                    if explicit == 0 {
                        return Ok(After::Value);
                    }
                    explicit -= 1;
                }
                cod
            }
            Expr::Type(..) | Expr::Prop(_) | Expr::Binary(..) => return Ok(After::Value),
            Expr::App(..) | Expr::Var(_) => {
                let mut head = ty;
                while let Expr::App(f, _) = head {
                    head = f;
                }
                let Expr::Var(name) = head else {
                    return Ok(After::Open);
                };
                let Some(text) = bound_names::outside(cx, &name.text) else {
                    return Ok(After::Open);
                };
                if cx.local(&text)?.is_some() {
                    return Ok(After::Open);
                }
                // A type variable stands for no computation type by itself,
                // but may for a function.
                if cx.lookup(&text).is_some() {
                    return Ok(match explicit {
                        0 => After::Value,
                        _ => After::Open,
                    });
                }
                return Ok(match cx.e.named(&text) {
                    Some((Global::Data(d), _)) if Ok(*d) != data(cx, Builtin::Comp) => After::Value,
                    // A type's name (`type Step := () → {Ask} Nat`).
                    Some((Global::Def(id), _)) if std::ptr::eq(head, ty) => {
                        let named = eval(&cx.g(), &[], &Term::Def(*id))?;
                        after(cx, named, explicit)?
                    }
                    _ => After::Open,
                });
            }
            _ => return Ok(After::Open),
        }
    }
}

/// `Done v` (or `now v`), as a computation in `row` returning a `t`.
fn done(cx: &Ctx, row: &Row, t: &Value, v: Term) -> Result<Term> {
    let row = &settle_div(cx, row.clone())?;
    if let Some(d) = &row.div {
        let rv = row_value(cx, &row.without_div())?;
        return call(
            cx,
            Builtin::DoneD,
            std::slice::from_ref(t),
            vec![cx.quote_folded(d)?, cx.quote_folded(&rv)?, v],
        );
    }
    if row.is_bare() {
        let tail = row.tail.as_ref().expect("a bare row has a tail");
        return call(
            cx,
            Builtin::DoneIn,
            std::slice::from_ref(t),
            vec![cx.quote_folded(tail)?, v],
        );
    }
    if row.partial {
        return call(
            cx,
            Builtin::Now,
            &[ops(cx, row)?, res(cx, row)?, t.clone()],
            vec![v],
        );
    }
    let ty = comp_type(cx, row, t.clone())?;
    Ok(Term::Ann(
        Rc::new(Term::ctor(data(cx, Builtin::Comp)?, 0, vec![v])),
        Rc::new(cx.quote_folded(&ty)?),
    ))
}

/// Checks `expr` as a computation in `row` returning a `t`.
pub fn comp_check(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Term> {
    comp_check_in(cx, expr, row, t, false)
}

/// [`comp_check`] for a check against a computation type as written (the
/// expected type of a check, not the computation mode of the code around
/// it): in the empty row, an `if`'s or a `match`'s branches are checked
/// against the whole computation type, so each is passed as written rather
/// than run in place and wrapped in `Done` (D1140 (a),
/// docs/proposals/effect-polymorphism.md). In any other row it's
/// [`comp_check`].
pub fn comp_check_written(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Term> {
    comp_check_in(cx, expr, row, t, true)
}

/// A proposition connective (`∧`, `∨`, `¬`, `↔`) whose operands may
/// perform: each operand is checked as a proposition and run first, and the
/// connective is applied to the results. `None` if `expr` isn't one of them.
fn prop_logic_in(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Option<Term>> {
    let prop_ty = Value::Sort(Sort::Prop);
    let mut bound = Vec::new();
    let operand = |cx: &mut Ctx, e: &Expr, bound: &mut Vec<Bound>| -> Result<Expr> {
        if !may_perform(cx, e)? {
            return Ok(e.clone());
        }
        let name = format!("%{}", cx.level());
        match plain_value(cx, e, row, Some(&prop_ty))? {
            Some((value, ty)) => bound.push(hold_value(cx, &name, value, ty)?),
            None => {
                let c = comp_check(cx, e, row, &prop_ty)?;
                bound.push(hold(cx, row, &name, c, prop_ty.clone())?);
            }
        }
        Ok(Expr::Var(AstName {
            text: name,
            span: e.span(),
        }))
    };
    let pure = match expr {
        Expr::Binary(op @ (BinOp::And | BinOp::Or), a, b, at) => {
            let a = operand(cx, a, &mut bound)?;
            let b = operand(cx, b, &mut bound)?;
            Expr::Binary(*op, Box::new(a), Box::new(b), *at)
        }
        Expr::App(f, a)
            if matches!(
                crate::logic::classify(cx, expr),
                Some(crate::logic::Logic::Not(..))
            ) =>
        {
            let a = operand(cx, a, &mut bound)?;
            Expr::App(f.clone(), Box::new(a))
        }
        Expr::App(outer, last) => {
            let Expr::App(head, first) = &**outer else {
                return Ok(None);
            };
            let Expr::Var(name) = &**head else {
                return Ok(None);
            };
            let Some((Global::Data(d), _)) = cx.e.named(&name.text) else {
                return Ok(None);
            };
            if !cx.g().env.registry().is_data(Builtin::Iff, *d) {
                return Ok(None);
            }
            let first = operand(cx, first, &mut bound)?;
            let last = operand(cx, last, &mut bound)?;
            Expr::App(
                Box::new(Expr::App(head.clone(), Box::new(first))),
                Box::new(last),
            )
        }
        _ => return Ok(None),
    };
    let prop = check(cx, &pure, t)?;
    let result = done(cx, row, t, prop)?;
    Ok(Some(wrap(cx, row, bound, result, t)?))
}

/// [`comp_check`], or [`comp_check_written`] if `as_written`.
///
/// Depth: its own call is for an arm behind a wrong value, or once for the
/// `match` on an unknown in that value's place: one frame for each `match`
/// inside another's arm, as written.
fn comp_check_in(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
) -> Result<Term> {
    if matches!(expr, Expr::Match { .. }) {
        return crate::both_branches::match_told(
            cx,
            (expr, Some(t), row.performs_known()),
            |cx| comp_check_hinted(cx, expr, row, t, as_written),
            &mut |cx, other| comp_check_in(cx, other, row, t, as_written),
        );
    }
    comp_check_hinted(cx, expr, row, t, as_written)
}

/// [`comp_check_in`], but for what a `match` on a wrong value hides.
#[inline]
fn comp_check_hinted(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
) -> Result<Term> {
    cx.in_computation(row, |cx| {
        let term = match comp_check_in_unhinted(cx, expr, row, t, as_written) {
            Ok(term) => term,
            Err(e) if e.kind != stitchwort_syntax::Kind::Ability || crate::undo::fatal(&e) => {
                return Err(e);
            }
            Err(e) => return Err(lambda_not_allowed(cx, e, expr, row, t)?),
        };
        if matches!(expr, Expr::Match { .. }) {
            crate::lint_fact_hints::note_fact_hints(cx, expr, |cx, rewritten| {
                comp_check_in_unhinted(cx, rewritten, row, t, as_written)
            })?;
        }
        Ok(term)
    })
}

fn comp_check_in_unhinted(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
) -> Result<Term> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let _memo = crate::performs_memo::scope(cx.e, expr);
    // Taken here, so that a `let` checked later or further in never sees it.
    let pipe_began = cx.pipe_began.take();
    if let Some(c) = comp_before_form(cx, expr, row, t, as_written)? {
        return Ok(c);
    }
    // Every level of nested code stands on this frame, so each form's locals
    // are in a function of its own, and the forms that nest most, a `match`
    // and a call, are picked out first (SW-9235).
    match expr {
        Expr::Match { .. } => comp_match(cx, expr, row, t, as_written),
        Expr::Let { .. } => comp_let(cx, expr, row, t, as_written, pipe_began),
        Expr::Seq(..) => comp_seq(cx, expr, row, t, as_written),
        Expr::If { .. } => comp_if(cx, expr, row, t, as_written),
        Expr::App(..) | Expr::Field(..) | Expr::Var(_) | Expr::Pipe(..) => {
            comp_call_or_value(cx, expr, row, t)
        }
        _ => match comp_form(cx, expr, row, t, as_written)? {
            Some(c) => Ok(c),
            None => comp_call_or_value(cx, expr, row, t),
        },
    }
}

/// What [`comp_check_in_unhinted`] does before looking at the form of `expr`:
/// notes its type for hover, and checks a computation that waits for a
/// method, or a proposition with an operand that runs.
#[inline(never)]
fn comp_before_form(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
) -> Result<Option<Term>> {
    // The forms that branch or handle have no call to note their type
    // for hover ([`comp_call`] does for the rest).
    if matches!(
        expr,
        Expr::If { .. }
            | Expr::Match { .. }
            | Expr::Handle { .. }
            | Expr::Binary(BinOp::And | BinOp::Or, ..)
    ) {
        cx.e.note_expr(cx, expr.span(), t, false);
    }
    if let Some(c) = waiting_dot_inside(cx, expr, row, t, as_written)? {
        return Ok(Some(c));
    }
    // A proposition's connectives keep their written form when an operand
    // runs: each operand's computations run first, then the connective is
    // applied to their results. The `Bool` reading of `∧` and `∨` is below.
    if matches!(cx.form(t)?, Value::Sort(_))
        && may_perform(cx, expr)?
        && let Some(term) = prop_logic_in(cx, expr, row, t)?
    {
        return Ok(Some(term));
    }
    Ok(None)
}

/// [`comp_check_in`] of a `let` and what is below it.
#[inline(never)]
fn comp_let(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
    pipe_began: Option<crate::pipe::Began>,
) -> Result<Term> {
    let Expr::Let {
        name,
        ty,
        value,
        body,
        ..
    } = expr
    else {
        unreachable!("called on a `let`")
    };
    let level = cx.level();
    let before = crate::both_branches::before_line(cx, Some(t));
    let bound = match let_value(cx, (name, ty.as_deref(), value, body), row, pipe_began) {
        Ok(bound) => bound,
        Err(e) => {
            let e = let_runs_note(value, e);
            let line = crate::both_branches::Line::of_let(
                name,
                ty.as_deref(),
                value,
                body,
                row.performs_known(),
            );
            return Err(crate::both_branches::behind_line(
                cx,
                e,
                before,
                &line,
                Some(t),
                &mut |cx| comp_check_in(cx, body, row, t, as_written),
            ));
        }
    };
    drop(before);
    let LetValue {
        term,
        ty,
        effectful,
        written,
        cause,
        arms_say,
    } = *bound;
    if arms_say {
        return arms_first(cx, row, t, name, (term, ty), body, as_written);
    }
    cx.e.note_let_binder(cx, name, &ty);
    sequence_with_fact(cx, row, t, &name.text, term, ty, effectful, |cx| {
        if let Some(w) = written {
            cx.set_written(w);
        }
        cx.partial_helpers.extend(cause.map(|at| (level, at)));
        comp_check_in(cx, body, row, t, as_written)
    })
}

/// [`comp_check_in`] of a line run for its effects and what is below it.
#[inline(never)]
fn comp_seq(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value, as_written: bool) -> Result<Term> {
    let Expr::Seq(first, rest) = expr else {
        unreachable!("called on a line and the rest")
    };
    // A line run for its effects that performs none is `W-NO-EFFECT`
    // (`no_effect.rs`).
    // Whether `first` is a function missing its arguments, so an
    // error on the next line may be its argument written as a line
    // of its own (SW-950).
    let before = crate::both_branches::before_line(cx, Some(t));
    let ((term, ty, effectful), missing) = match line_value(cx, first, row) {
        Ok(ran) => ran,
        Err(e) => {
            let line = crate::both_branches::Line::of_effect(first, rest, row.performs_known());
            return Err(crate::both_branches::behind_line(
                cx,
                e,
                before,
                &line,
                Some(t),
                &mut |cx| comp_check_in(cx, rest, row, t, as_written),
            ));
        }
    };
    drop(before);
    sequence_with_fact(cx, row, t, "_", term, ty, effectful, |cx| {
        let checked = comp_check_in(cx, rest, row, t, as_written);
        match checked {
            Err(e) if missing => Err(crate::no_effect::argument_on_its_own_line(e, first, rest)),
            checked => checked,
        }
    })
}

/// [`comp_check_in`] of an `if`.
#[inline(never)]
fn comp_if(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value, as_written: bool) -> Result<Term> {
    let Expr::If {
        binder,
        cond,
        then,
        otherwise,
        ..
    } = expr
    else {
        unreachable!("called on an `if`")
    };
    // A condition that performs nothing once its callbacks are known
    // to be pure is a pure one, so `if h: (xs.filter p).length <
    // xs.length` can give `h` for a recursive call's `decreasing`
    // (SW-981).
    let before = crate::both_branches::before(cx, t);
    let ran = run_condition(cx, binder.as_ref(), cond, row);
    let (c, bool_ty) = match ran {
        Ok(Some(ran)) => ran,
        Ok(None) => {
            return values_decide(cx, expr, t, |cx| {
                branches(cx, row, t, as_written, |cx, expected| {
                    check_if(
                        cx,
                        binder.as_ref(),
                        cond,
                        then,
                        otherwise,
                        expected,
                        expected,
                    )
                })
            });
        }
        Err(e) => {
            let written = (binder.as_ref(), &**then, &**otherwise);
            let on = |cx: &mut Ctx, test: &Expr, then: &Expr, otherwise: &Expr| {
                branches(cx, row, t, as_written, |cx, expected| {
                    check_if(cx, None, test, then, otherwise, expected, expected)
                })
            };
            let at = cond.span();
            return Err(crate::check::behind_condition(
                cx, e, before, at, written, t, on,
            ));
        }
    };
    let var = Expr::Var(AstName {
        text: "%cond".into(),
        span: cond.span(),
    });
    sequence(cx, row, t, "%cond", c, bool_ty, true, |cx| {
        values_decide(cx, expr, t, |cx| {
            branches(cx, row, t, as_written, |cx, expected| {
                check_if(cx, None, &var, then, otherwise, expected, expected)
            })
        })
    })
}

/// [`comp_check_in`] of a `match`.
#[inline(never)]
fn comp_match(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value, as_written: bool) -> Result<Term> {
    match scrutinees_run(cx, expr, row)? {
        None => values_decide(cx, expr, t, |cx| {
            branches(cx, row, t, as_written, |cx, expected| {
                crate::matching::check_match(cx, expr, expected)
            })
        }),
        Some(opens) => comp_match_run(cx, expr, row, t, as_written, &opens),
    }
}

/// Of each scrutinee of the `match` `expr`, whether every arm matches it
/// whole, if one of them performs; `None` if none does.
///
/// A scrutinee that performs nothing once its callbacks are known to be pure
/// (`xs.find p`) is a pure one, so `match h: xs.find p` gives `h` about
/// `xs.find p`, as in a pure definition, rather than about a `bind`'s opaque
/// variable (SW-981, SW-6871). In the empty row, what runs first is a
/// transparent `let` already ([`in_place`]), as for [`plain_value`].
#[inline(never)]
fn scrutinees_run(cx: &mut Ctx, expr: &Expr, row: &Row) -> Result<Option<Vec<bool>>> {
    let Expr::Match {
        scrutinees, alts, ..
    } = expr
    else {
        unreachable!("called on a `match`")
    };
    let mut performs = false;
    let mut opens = Vec::new();
    for (i, s) in scrutinees.iter().enumerate() {
        let mut column = alts.iter().map(|alt| alt.patterns.get(i));
        let open = !alts.is_empty() && column.all(|p| p.is_some_and(matches_whole));
        opens.push(open);
        performs |= scrutinee_runs(cx, row, &s.expr, open)?;
    }
    Ok(performs.then_some(opens))
}

/// [`comp_match`] where a scrutinee performs: every scrutinee runs once, left
/// to right, before anything else, and the `match` matches the results
/// (docs/proposals/syntax-conveniences.md §4.7). `opens` is
/// [`scrutinees_run`]'s.
#[inline(never)]
fn comp_match_run(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
    opens: &[bool],
) -> Result<Term> {
    let Expr::Match {
        scrutinees,
        alts,
        span,
        kind,
    } = expr
    else {
        unreachable!("called on a `match`")
    };
    run_scrutinees(cx, row, t, (scrutinees, opens), Vec::new(), &|cx, bound| {
        let matched = Expr::Match {
            scrutinees: bound,
            alts: alts.clone(),
            span: *span,
            kind: *kind,
        };
        values_decide(cx, &matched, t, |cx| {
            branches(cx, row, t, as_written, |cx, expected| {
                crate::matching::check_match(cx, &matched, expected)
            })
        })
    })
}

/// [`comp_check_in`] of the forms with no function of their own; `None` for
/// a call or a value ([`comp_call_or_value`]).
#[inline(never)]
fn comp_form(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
) -> Result<Option<Term>> {
    let checked = match expr {
        Expr::Interpolated(text, _) => comp_check_in(cx, text, row, t, as_written),
        Expr::LocalDefs { defs, body, .. } => {
            crate::local::around(cx, defs, |cx| comp_check_in(cx, body, row, t, as_written))
        }
        // Elaborated as the nested form of its reading (`if_line.rs`).
        Expr::IfLine { .. } => crate::if_line::elaborate(cx, expr, row, t, |cx, nested| {
            comp_check_in(cx, nested, row, t, as_written)
        }),
        Expr::Handle {
            body,
            clauses,
            span,
        } => {
            let saved = std::mem::replace(&mut cx.span, *span);
            let result = handle(cx, body, clauses, row, t);
            cx.span = saved;
            result
        }
        // `a && b`, `a || b`, so that `b` runs only if it's needed. An `a`
        // that performs runs first, and its result is the left operand of
        // the rest; a pure `a` is the condition of the `Bool` reading, with
        // computations as its branches. Either way, in the empty row the
        // term computes to the one a pure `a op b` gets.
        Expr::Binary(op @ (BinOp::And | BinOp::Or), a, b, at) if may_perform(cx, expr)? => {
            // An unannotated `let`'s value has no expected type yet, but a
            // proposition can't perform: this is the `Bool` reading.
            if is_unknown(cx, t)? {
                let bool_ty = Value::Data(data(cx, Builtin::Bool)?, Vec::new().into());
                cx.unify_settling(t, &bool_ty)?;
            }
            if !to_run_for_value(cx, a)? {
                let and = *op == BinOp::And;
                let what = if and { "&&" } else { "||" };
                return branches(cx, row, t, as_written, |cx, expected| {
                    let result = cx.quote_folded(expected)?;
                    let constant = |cx: &mut Ctx, which: Builtin| -> Result<Term> {
                        let name = if which == Builtin::True {
                            "True"
                        } else {
                            "False"
                        };
                        let name = AstName {
                            text: format!("Std.Bool.{name}"),
                            span: expr.span(),
                        };
                        check(cx, &Expr::Var(name), expected)
                    };
                    crate::logic::short_circuit(
                        cx,
                        and,
                        a,
                        what,
                        result,
                        &mut |cx| check(cx, b, expected),
                        &constant,
                        None,
                    )
                })
                .map(Some);
            }
            let bool_ty = Value::Data(data(cx, Builtin::Bool)?, Vec::new().into());
            let c = comp_check(cx, a, row, &bool_ty)?;
            let left = Expr::Var(AstName {
                text: "%left".into(),
                span: a.span(),
            });
            let rest = Expr::Binary(*op, Box::new(left), b.clone(), *at);
            sequence(cx, row, t, "%left", c, bool_ty, true, |cx| {
                comp_check_in(cx, &rest, row, t, as_written)
            })
        }
        // `(e : Comp …)` is the computation itself, checked as written.
        Expr::Ann(..) if row.is_empty() && returns_comp_value(cx, expr)? => {
            let whole = comp_type(cx, row, t.clone())?;
            let (term, found) = infer(cx, expr)?;
            let (term, found) = insert(cx, term, found)?;
            crate::check::compare(cx, term, &found, &whole)
        }
        _ => return Ok(None),
    };
    checked.map(Some)
}

/// [`comp_check_in`] of a call that may perform, or of a plain value.
fn comp_call_or_value(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Term> {
    if !may_perform_at(cx, expr, Some(t))? {
        return comp_check_tail(cx, expr, row, t);
    }
    match unjudged_value(cx, expr, row, t)? {
        Unjudged::Done(term) => return Ok(term),
        Unjudged::Computation => return comp_check_tail(cx, expr, row, t),
        Unjudged::Runs => {}
    }
    let called = comp_call(cx, expr, row, Some(t))?;
    fit_call(cx, called, t)
}

/// What [`unjudged_value`] finds of a call.
enum Unjudged {
    /// It works as plain calls: the computation that gives its value.
    Done(Term),
    /// It is a computation as it is written.
    Computation,
    /// It is to be run: it can be judged, or doesn't work as plain calls.
    Runs,
}

/// The call `expr`, which may perform, elaborated as plain calls if it can't
/// be judged whether it does ([`unsure`]).
#[inline(never)]
fn unjudged_value(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Unjudged> {
    if !unsure_at(cx, expr, Some(t))? {
        return Ok(Unjudged::Runs);
    }
    Ok(match as_plain(cx, expr, Some(t))? {
        Plain::Value(term, ty) => Unjudged::Done(done(cx, row, &ty, term)?),
        Plain::Computation => Unjudged::Computation,
        Plain::Fails => Unjudged::Runs,
    })
}

/// The call `c`, a computation returning a `ty`, where it is to return a `t`.
#[inline(never)]
fn fit_call(cx: &mut Ctx, (c, ty): (Term, Value), t: &Value) -> Result<Term> {
    if cx.unify(&ty, t)? {
        return Ok(c);
    }
    crate::row_joins::note(cx, t, &ty)?;
    Err(cx.mismatch(t, &ty))
}

/// What the value of a `let` in a computation gives ([`let_value`]).
struct LetValue {
    term: Term,
    ty: Value,
    /// Whether `term` is a computation, to run first.
    effectful: bool,
    /// The variable's type as written, for dot notation: the annotation, or
    /// the value's.
    written: Option<crate::dot::Written>,
    cause: Option<Span>,
    /// Whether only the arms below say what the type is ([`arms_first`]).
    arms_say: bool,
}

/// `e`, the error of a `let`'s `value`, with a note if `value` is a call that
/// performs what isn't allowed there. One who writes `let c := r.refuse`, to
/// run `c` in a handler below, takes the `let` for a name of the call, and it
/// runs the call.
fn let_runs_note(value: &Expr, e: Diagnostic) -> Diagnostic {
    let called = matches!(value, Expr::Var(_) | Expr::Field(..) | Expr::App(..))
        && e.labels.first().is_some_and(|l| l.span == value.span());
    let Some(name) = e.refused_ability().map(|refused| refused.name.clone()) else {
        return e;
    };
    if !called {
        return e;
    }
    e.with_note(format!(
        "a `let` runs the call it is given: for a handler to handle `{name}`, write the call \
         inside the handler"
    ))
}

/// `value`, a call that performs, bound by a `let` of type `ty`: run, or, where
/// `ty` is a computation's and what the call gives isn't one, passed as it is,
/// unrun, as to a parameter of that type (SW-9157). The second only where the
/// definition doesn't check otherwise ([`crate::further`]). Whether it runs.
#[inline(never)]
fn run_or_pass(cx: &mut Ctx, value: &Expr, row: &Row, ty: &Value) -> Result<(Term, bool)> {
    if !is_comp_type(cx, ty)? {
        return Ok((comp_check(cx, value, row, ty)?, true));
    }
    let before = crate::undo::Snapshot::take(cx);
    let refused = match comp_check(cx, value, row, ty) {
        Err(e) if !crate::undo::fatal(&e) => e,
        done => return Ok((done?, true)),
    };
    let start = crate::known_arms::steps(cx.e);
    let Some(mut allowed) = (cx.e.decl.further).allowed_alone(value.span(), start, u64::MAX) else {
        return Err(refused);
    };
    before.restore(cx);
    let g = cx.g();
    let mut unfit = None;
    let passed = g.machine.budget.limited(&mut allowed, || {
        crate::undo::attempt(cx, |cx| {
            check(cx, value, ty).inspect_err(|e| unfit = Some(e.clone()))
        })
    });
    if let Ok(None) = passed {
        crate::undo::recovered(cx);
        cx.e.decl.further.ran_out();
    }
    let passed = passed?.flatten();
    let took = crate::known_arms::steps(cx.e) - start;
    (cx.e.decl.further).tried(value.span(), passed.is_some(), took);
    match (passed, unfit) {
        (Some(term), _) => Ok((term, false)),
        (None, unfit) => Err(match unfit.as_ref().and_then(|e| e.refused_ability()) {
            Some(performed) => {
                (cx.e.decl.further).says_more(value.span());
                refused.with_note(format!(
                    "`{}` is a computation's type, so the `let` would keep the call unrun, but the \
                     call may perform `{}`, which that type doesn't have",
                    cx.show(ty),
                    performed.name
                ))
            }
            None => refused,
        }),
    }
}

/// `first`, which checks something against `written`, a type in the program;
/// or where that fails, `again`, which has to elaborate `written` afresh.
///
/// In a partial recursive definition a call of the definition itself is a
/// request only it can answer, in no row that can be written: `let next: Nat →
/// {Partial} Nat := n => search (n + 1)` in `search`, or `def next (n: Nat):
/// {Partial} Nat := …` there. So the second time those requests are in each
/// `{Partial}` row of the type, as they are in the row found for a `let`
/// without one. What is then given the value has to allow them, as there.
///
/// A row that a name in the type stands for (`def Step: Type := Nat →
/// {Partial} Nat`) is left alone at first, since something else of that type
/// may have to fit it. Only where that fails too, and `left` says that the type
/// has such rows ([`note_rows_left`]), are the requests put in those.
pub(crate) fn allowing_own_calls<'e, T>(
    cx: &mut Ctx<'e>,
    (written, left): (&Expr, &Cell<bool>),
    first: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
    again: impl Fn(&mut Ctx<'e>) -> Result<T>,
) -> Result<T> {
    if cx.e.decl.recursion.is_none() || own_calls_allowed_by_name(cx) {
        return first(cx);
    }
    let at = written.span();
    let in_rows = |cx: &mut Ctx<'e>| {
        if own_calls_allowed(cx) || !crate::mentions_ability(written, "Partial") {
            return first(cx);
        }
        once_more_allowing(
            cx,
            at,
            |decl| &decl.own_calls_in_rows,
            || true,
            first,
            &again,
        )
    };
    once_more_allowing(
        cx,
        at,
        |decl| &decl.own_calls_in_names,
        || left.get(),
        in_rows,
        &again,
    )
}

/// `first`, or where that fails and another try is `wanted`, `again` with
/// `switch` on.
fn once_more_allowing<'e, T>(
    cx: &mut Ctx<'e>,
    at: Span,
    switch: impl Fn(&crate::state::Decl) -> &Cell<bool>,
    wanted: impl FnOnce() -> bool,
    first: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
    again: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
) -> Result<T> {
    let before = crate::undo::Snapshot::boxed(cx);
    let failed = match first(cx) {
        Err(e)
            if !crate::undo::fatal(&e)
                && e.kind != stitchwort_syntax::Kind::OpenGoal
                && wanted() =>
        {
            e
        }
        checked => return checked,
    };
    let site = crate::retries::Site::OwnCallsInRows;
    crate::retries::once_more(cx, (site, at), switch, (before, failed), again)
}

/// Whether the `{Partial}` rows of the types written here may also call the
/// definition itself ([`allowing_own_calls`]).
fn own_calls_allowed(cx: &Ctx) -> bool {
    cx.e.decl.own_calls_in_rows.get() || cx.e.decl.own_calls_in_names.get()
}

/// `checked`, something checked against the type `ty`; where that failed in a
/// partial recursive definition, `left` is set to whether `ty` has a
/// `{Partial}` row that doesn't allow the definition's own calls.
pub(crate) fn note_rows_left<T>(
    cx: &mut Ctx,
    ty: &Value,
    left: &Cell<bool>,
    checked: Result<T>,
) -> Result<T> {
    if let Err(e) = &checked
        && !crate::undo::fatal(e)
        && cx.e.decl.recursion.is_some()
        && !own_calls_allowed_by_name(cx)
    {
        left.set(own_calls_put_in(cx, ty)?.is_some());
    }
    checked
}

/// [`own_calls_allowed`], also in the rows that a name in a type stands for.
fn own_calls_allowed_by_name(cx: &Ctx) -> bool {
    cx.e.decl.own_calls_in_names.get()
}

/// The type `term`, whose value is `ty`, with the definition's own calls
/// allowed in every `{Partial}` row it has, where this is the try for that
/// ([`allowing_own_calls`]).
pub(crate) fn type_allowing_own_calls(
    cx: &mut Ctx,
    (term, ty): (Term, Value),
) -> Result<(Term, Value)> {
    if own_calls_allowed_by_name(cx)
        && let Some(ty) = own_calls_put_in(cx, &ty)?
    {
        return Ok((cx.quote_folded(&ty)?, ty));
    }
    Ok((term, ty))
}

/// The type `ty` with the requests of the partial definition being described in
/// each `{Partial}` row that it has, its own or in a function or a data type's
/// argument, whatever name it was written by. `None` if all such rows have them.
/// A row inside a data type's declaration, a record's field say, is that type's.
#[inline(never)]
fn own_calls_put_in(cx: &mut Ctx, ty: &Value) -> Result<Option<Value>> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let Some(own) = cx.e.decl.recursion.as_ref().map(|rec| rec.label()) else {
        return Ok(None);
    };
    if let Some((mut row, result)) = comp_parts(cx, ty)? {
        let inside = own_calls_put_in(cx, &result)?;
        let here = row.partial && row.position(REC).is_none();
        if here {
            row.labels.insert(0, own);
        } else if inside.is_none() {
            return Ok(None);
        }
        return comp_type(cx, &row, inside.unwrap_or(result)).map(Some);
    }
    match force(&cx.g(), ty.clone())? {
        Value::Pi(name, icit, dom, cod, mark) => {
            let from = own_calls_put_in(cx, &dom)?;
            let dom_term = cx.quote_folded(from.as_ref().unwrap_or(&dom))?;
            let before = cx.mark();
            cx.bind_hidden(name.clone(), (*dom).clone());
            let to = (|| {
                let arg = cx.env[cx.level() - 1].clone();
                let result = cod.apply(&cx.g(), arg)?;
                let to = own_calls_put_in(cx, &result)?;
                let term = cx.quote_folded(to.as_ref().unwrap_or(&result))?;
                Ok::<_, Diagnostic>((to.is_some(), term))
            })();
            cx.reset(before);
            let (changed, to) = to?;
            if from.is_none() && !changed {
                return Ok(None);
            }
            let ty = Term::Pi(name, icit, Rc::new(dom_term), Rc::new(to), mark);
            Ok(Some(cx.eval(&ty)?))
        }
        Value::Data(data, args) => {
            let mut changed = false;
            let mut all = Vec::with_capacity(args.len());
            for arg in args.iter() {
                let put = own_calls_put_in(cx, arg)?;
                changed |= put.is_some();
                all.push(put.unwrap_or_else(|| arg.clone()));
            }
            Ok(changed.then(|| Value::Data(data, all.into())))
        }
        _ => Ok(None),
    }
}

/// The type `ann` written for a value, a `let`'s or one in brackets, and the
/// value as `checks` checks it against that type ([`allowing_own_calls`]).
#[inline(never)]
pub(crate) fn with_own_calls<'e, T>(
    cx: &mut Ctx<'e>,
    ann: &Expr,
    checks: impl Fn(&mut Ctx<'e>, &(Term, Value)) -> Result<T>,
) -> Result<((Term, Value), Result<T>)> {
    let written = |cx: &mut Ctx<'e>| -> Result<(Term, Value)> {
        let term = crate::Elaborator::settled_annotation(cx, ann)?;
        let value = cx.eval(&term)?;
        type_allowing_own_calls(cx, (term, value))
    };
    let left = Cell::new(false);
    let checks = |cx: &mut Ctx<'e>, ty: &(Term, Value)| {
        let checked = checks(cx, ty);
        note_rows_left(cx, &ty.1, &left, checked)
    };
    let ty = written(cx)?;
    let checked = allowing_own_calls(
        cx,
        (ann, &left),
        |cx| Ok((None, checks(cx, &ty)?)),
        |cx| {
            let ty = written(cx)?;
            let checked = checks(cx, &ty)?;
            Ok((Some(ty), checked))
        },
    );
    Ok(match checked {
        Ok((again, checked)) => (again.unwrap_or(ty), Ok(checked)),
        Err(e) => (ty, Err(e)),
    })
}

/// The value of `let name: ann := value`, with `body` below it, in a
/// computation in `row`. Out of line, as the rest of the block stands on its
/// caller's frame.
#[inline(never)]
fn let_value(
    cx: &mut Ctx,
    (name, ann, value, body): (&AstName, Option<&Expr>, &Expr, &Expr),
    row: &Row,
    pipe_began: Option<crate::pipe::Began>,
) -> Result<Box<LetValue>> {
    let mut written = None;
    let mut cause = None;
    let rows = rows_before_let(cx, ann, value)?;
    let (term, ty, effectful) = match ann {
        Some(ann) => {
            let ((ty_term, ty), checked) = with_own_calls(cx, ann, |cx, (_, ty)| {
                let plain = if !may_perform(cx, value)? {
                    Plain::Computation
                } else if row.is_empty() && !unsure(cx, value)? {
                    Plain::Fails
                } else {
                    as_plain(cx, value, Some(ty))?
                };
                match plain {
                    Plain::Value(term, _) => Ok((term, false)),
                    Plain::Computation => check_typed_let(cx, value, row, ty),
                    Plain::Fails => run_or_pass(cx, value, row, ty),
                }
            })?;
            let (term, ran) = checked?;
            written = Some(crate::dot::Written::With(Rc::new(ty_term), cx.env.clone()));
            (term, ty, ran)
        }
        // A value that performs nothing once its callbacks are
        // known to be pure: a pure `let` (SW-981).
        None if may_perform(cx, value)?
            && let Some((term, ty)) = plain_value(cx, value, row, None)? =>
        {
            written = crate::dot::written_of(cx, &term)?;
            (term, ty, false)
        }
        // A call whose effectful arguments run first: the final
        // call is pure, and its written result type is recorded.
        None if matches!(value, Expr::App(..)) && to_run(cx, value)? => {
            let (c, ty, w) = comp_app(cx, value, row, None)?;
            cx.e.note_expr(cx, value.span(), &ty, false);
            written = w;
            (c, ty, true)
        }
        None if to_run(cx, value)? => {
            let (c, ty) = comp_infer(cx, value, row)?;
            (c, ty, true)
        }
        None => {
            let (term, ty, ran) =
                plainly_or_run_branches(cx, value, crate::Elaborator::settled_let, |cx, value| {
                    comp_infer(cx, value, row)
                })?;
            let (term, ty) = settle_let_lambda(cx, value, term, ty)?;
            if ran {
                (term, ty, true)
            } else if let Some((c, ty)) = run_computed_call(cx, value, row, &term, &ty, "let")? {
                (c, ty, true)
            } else {
                if let Some(began) = pipe_began
                    && crate::pipe::only_arms_say(cx, &began, &name.text, body, &ty)?
                {
                    return Ok(Box::new(LetValue {
                        term,
                        ty,
                        effectful: false,
                        written: None,
                        cause: None,
                        arms_say: true,
                    }));
                }
                cause = partial_cause(cx, value);
                written = crate::dot::written_of(cx, &term)?;
                (term, ty, false)
            }
        }
    };
    note_let_rows(cx, name, rows)?;
    Ok(Box::new(LetValue {
        term,
        ty,
        effectful,
        written,
        cause,
        arms_say: false,
    }))
}

/// The line `first` of a block in a computation in `row`: its term and type,
/// whether it is a computation, to run, and whether it is a function missing
/// its arguments. Out of line, as [`let_value`] is.
#[inline(never)]
fn line_value(cx: &mut Ctx, first: &Expr, row: &Row) -> Result<((Term, Value, bool), bool)> {
    let mut missing = false;
    let (term, ty, effectful) = if to_run(cx, first)? {
        let pure = crate::no_effect::pure_as_plain_calls(cx, first)?;
        let (c, ty) =
            comp_infer(cx, first, row).map_err(|d| crate::rewrite::note_statement(d, first))?;
        if let Some(pure) = pure {
            missing = crate::no_effect::missing_arguments(cx, first, &pure)?;
            crate::no_effect::warn(cx, first, &pure)?;
        } else if row.is_empty()
            && crate::no_effect::call_like(first)
            && done_value(cx, &c)?.is_some()
        {
            missing = crate::no_effect::missing_arguments(cx, first, &ty)?;
            crate::no_effect::check_value(cx, first, &c, &ty)?;
        }
        (c, ty, true)
    } else {
        let (term, ty, ran) = plainly_or_run_branches(
            cx,
            first,
            |cx, first| {
                let (term, ty) = infer(cx, first)?;
                insert(cx, term, ty)
            },
            |cx, first| comp_infer(cx, first, row),
        )
        .map_err(|d| crate::rewrite::note_statement(d, first))?;
        if ran {
            (term, ty, true)
        } else if let Some((c, ty)) = run_computed_call(cx, first, row, &term, &ty, "line")? {
            (c, ty, true)
        } else {
            missing = crate::no_effect::missing_arguments(cx, first, &ty)?;
            crate::no_effect::check_value(cx, first, &term, &ty)?;
            (term, ty, false)
        }
    };
    Ok(((term, ty, effectful), missing))
}

/// Whether `expr` mentions a variable that holds a computation.
#[cold]
pub(crate) fn names_computation(cx: &Ctx, expr: &Expr) -> bool {
    cx.scope_names().iter().any(|name| {
        crate::lint::mentions_variable(expr, name)
            && cx
                .lookup(name)
                .is_some_and(|level| matches!(is_comp_type(cx, &cx.types[level]), Ok(true)))
    })
}

/// [`comp_check`] of an expression that isn't taken to perform: a plain
/// value, or a call of a computed function, which its type says to run.
#[inline(never)]
fn comp_check_tail(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Term> {
    if let Some(c) = waiting_dot(cx, expr, row, t)? {
        return Ok(c);
    }
    // In the empty row, a value that is already a computation
    // (`Done 3`, `Effect.bind c k`) is the computation itself, not
    // the result of one (stage 0 of
    // docs/proposals/effect-polymorphism.md). Otherwise, or if its
    // type doesn't fit, it's the result, as before.
    if row.is_empty() && returns_comp_value(cx, expr)? {
        let whole = comp_type(cx, row, t.clone())?;
        let as_is = |cx: &mut Ctx| -> Result<Term> {
            let (term, found) = infer(cx, expr)?;
            let (term, found) = insert(cx, term, found)?;
            crate::check::compare(cx, term, &found, &whole)
        };
        if let Some(c) = crate::undo::attempt(cx, as_is)? {
            return Ok(c);
        }
    }
    if let Some(c) = unknown_row_value(cx, expr, row, t)? {
        return Ok(c);
    }
    match check_or_run_computed(cx, expr, row, t, "last line") {
        Ok((c, true)) => Ok(c),
        Ok((v, false)) => done(cx, row, t, v),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) => Err(call_not_allowed(cx, e, expr, row)?),
    }
}

/// `recv.field args` in computation mode, in a row that isn't empty, whose
/// method isn't known yet ([`crate::dot::lookup_blocker`]): `region =>
/// region.cost` passed where `a -> {Fail} Nat` (or `a -> {e} b`) is
/// expected, with `a` given by a later argument. Whether the call performs
/// depends on the method, so it can't be checked as a plain value now, to be
/// found effectful once resumed (SW-6878): the whole computation waits for
/// the unknown, its placeholder of the computation's type, and is checked in
/// computation mode then. Only the call's head is looked at: its arguments
/// are kept as syntax by a waiting dot call too, so nothing that could solve
/// the unknown is held back. `None` for any other expression.
fn waiting_dot(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Option<Term>> {
    if row.is_empty() {
        return Ok(None);
    }
    let mut head = expr;
    while let Expr::App(f, _) = head {
        head = f;
    }
    let Expr::Field(recv, field, _) = head else {
        return Ok(None);
    };
    let Some((blocker, error)) = crate::dot::lookup_blocker(cx, recv, field)? else {
        return Ok(None);
    };
    Ok(Some(wait_for_method(cx, expr, row, t, blocker, error)?))
}

/// The placeholder of `expr`, a computation in `row` returning a `t`,
/// waiting on `blocker` to know its dot call's method ([`WaitingComp`]).
fn wait_for_method(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    blocker: usize,
    error: Diagnostic,
) -> Result<Term> {
    let waiting = WaitingComp {
        expr: expr.clone(),
        row: row.clone(),
        t: t.clone(),
    };
    let needs = Value::Neutral(Head::Meta(blocker), Default::default());
    let ty = comp_type(cx, row, t.clone())?;
    crate::queue::queue(cx, Rc::new(waiting), needs, ty, error)
}

/// A dot call whose method isn't known yet ([`waiting_dot`]) inside a larger
/// computation, in a row that isn't empty: `region => region.cost + 1` or
/// `region => (let c := region.cost; c)` passed where `a -> {Fail} Nat` is
/// expected, with `a` given by a later argument (SW-6894). The rest is
/// checked at once, with a variable in the call's place, and the whole
/// waits for the method ([`WaitingRest`]) to know whether the call runs
/// first. Waiting before checking the rest could get stuck: in `r.cost +
/// other r`, `other r` may be what says `r`'s type.
///
/// Only the part of `expr` that runs first is searched (a `let`'s value, a
/// sequence's first line, an `if`'s condition, the left of `&&` or `||`,
/// or else `expr` itself), and only where it performs nothing else, so
/// running the call first keeps the order of effects; within it, only
/// places that always run ([`take_waiting_dot`]). A `match` on such a call
/// waits whole instead: a variable in the scrutinee's place, of unknown
/// type, can't be matched against number patterns. A bare call is [`waiting_dot`]'s, which keeps
/// its term the one a known method gives.
fn waiting_dot_inside(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    as_written: bool,
) -> Result<Option<Term>> {
    if row.is_empty() {
        return Ok(None);
    }
    let part: &Expr = match expr {
        Expr::Let { value, .. } => value,
        Expr::Seq(first, _) => first,
        Expr::If {
            binder: None, cond, ..
        } => cond,
        Expr::Binary(BinOp::And | BinOp::Or, a, _, _) => a,
        Expr::If { .. }
        | Expr::IfLine { .. }
        | Expr::Handle { .. }
        | Expr::LocalDefs { .. }
        | Expr::Interpolated(..) => return Ok(None),
        Expr::Match { scrutinees, .. } => {
            // The scrutinee alone decides the method, so the whole `match`
            // waits for it, with nothing checked meanwhile that could get
            // stuck.
            let Some(first) = scrutinees.first() else {
                return Ok(None);
            };
            let Some((blocker, error)) = blocked_call(cx, &first.expr)? else {
                return Ok(None);
            };
            return Ok(Some(wait_for_method(cx, expr, row, t, blocker, error)?));
        }
        whole => {
            if blocked_call(cx, whole)?.is_some() {
                return Ok(None);
            }
            whole
        }
    };
    if may_perform(cx, part)? && !unsure(cx, part)? {
        return Ok(None);
    }
    // Only the part is copied to search it, as this runs at each line of
    // a long block.
    let mut taken = part.clone();
    let Some((call, blocker, error)) = take_waiting_dot(cx, &mut taken)? else {
        return Ok(None);
    };
    let rewritten = if std::ptr::eq(part, expr) {
        taken
    } else {
        let mut rewritten = expr.clone();
        if let Expr::Let { value: slot, .. }
        | Expr::Seq(slot, _)
        | Expr::If { cond: slot, .. }
        | Expr::Binary(BinOp::And | BinOp::Or, slot, _, _) = &mut rewritten
        {
            **slot = taken;
        }
        rewritten
    };
    let span = call.span();
    let name = format!("%dot{}", span.start);
    let result = cx.fresh_meta();
    let result = cx.eval(&result)?;
    let mark = cx.mark();
    cx.bind(&name, result.clone());
    let rest = comp_check_in(cx, &rewritten, row, t, as_written);
    cx.reset(mark);
    let waiting = WaitingRest {
        call,
        name,
        row: row.clone(),
        t: t.clone(),
        result,
        rest: rest?,
    };
    let mut needs = Value::Neutral(Head::Meta(blocker), Default::default());
    // The rest may have said what the receiver is (`other region +
    // region.cost`), solving the unknown the call waited on: an item waits
    // only on an unknown, so the call is checked now, as the next resume
    // point would, or waits on the next unknown along its receiver's view.
    if cx.g().meta_solution(blocker).is_some() {
        use crate::queue::{Check, Resumed};
        match waiting.resume(cx)? {
            Resumed::Done(term) => return Ok(Some(term)),
            Resumed::Waiting(next) => needs = next,
            Resumed::Holds | Resumed::WaitingAs(..) => {
                unreachable!("a waiting computation has a term and keeps its check")
            }
        }
    }
    let ty = comp_type(cx, row, t.clone())?;
    Ok(Some(crate::queue::queue(
        cx,
        Rc::new(waiting),
        needs,
        ty,
        error,
    )?))
}

/// A computation whose first dot call waits for its method
/// ([`waiting_dot_inside`]), with the rest already checked: `rest`, under
/// the binder `name` for the call's result, a `result`. Once the method is
/// known, an effectful call runs first and binds its result for the rest;
/// a pure one's value is put in the rest in its variable's place, which
/// gives the term the computation gets when the method is pure from the
/// start, so pure code keeps its terms.
struct WaitingRest {
    call: Expr,
    name: String,
    row: Row,
    t: Value,
    result: Value,
    rest: Term,
}

impl crate::queue::Check for WaitingRest {
    fn display(&self, _cx: &Ctx) -> Option<String> {
        Some(crate::queue::syntax(&self.call))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        // Further along the receiver's view, another unknown: wait on it.
        if let Some((blocker, _)) = blocked_call(cx, &self.call)? {
            return Ok(crate::queue::Resumed::Waiting(Value::Neutral(
                Head::Meta(blocker),
                Default::default(),
            )));
        }
        if !may_perform(cx, &self.call)? {
            let value = check(cx, &self.call, &self.result)?;
            return Ok(crate::queue::Resumed::Done(
                self.rest.instantiate(&cx.g(), &value)?,
            ));
        }
        let c = comp_check(cx, &self.call, &self.row, &self.result)?;
        let next = Term::Lam(
            self.name.as_str().into(),
            Icit::Explicit,
            Rc::new(self.rest.clone()),
            ProofMark::Unknown,
        );
        Ok(crate::queue::Resumed::Done(bind_term(
            cx,
            &self.row,
            self.result.clone(),
            self.t.clone(),
            c,
            next,
        )?))
    }
}

/// The unknown `expr`, a dot call `recv.field args`, waits on for its
/// method, with the error if it stays unknown ([`crate::dot::lookup_blocker`]).
fn blocked_call(cx: &Ctx, expr: &Expr) -> Result<Option<(usize, Diagnostic)>> {
    let mut head = expr;
    while let Expr::App(f, _) = head {
        head = f;
    }
    match head {
        Expr::Field(recv, field, _) => crate::dot::lookup_blocker(cx, recv, field),
        _ => Ok(None),
    }
}

/// The first dot call in `e`, in evaluation order, whose method isn't known
/// yet ([`blocked_call`]), replaced in `e` by a variable named after its
/// position (`%dot` and its start), with what it waits on. Only places that
/// always run when `e` does are searched: a call's head and arguments, an
/// operand of an operator that isn't a proposition or short-circuiting, a
/// receiver, a list's items and a tuple's parts; not a lambda's body, a
/// branch, or an implicit argument.
// Depth: each call goes one written node in, so the stack guard of the
// lowering that made the nodes bounds it (a long `a + b + …` is as deep as it
// is long, and the parser reads it in a loop).
fn take_waiting_dot(cx: &Ctx, e: &mut Expr) -> Result<Option<(Expr, usize, Diagnostic)>> {
    if let Some((blocker, error)) = blocked_call(cx, e)? {
        let span = e.span();
        let var = Expr::Var(AstName {
            text: format!("%dot{}", span.start),
            span,
        });
        return Ok(Some((std::mem::replace(e, var), blocker, error)));
    }
    let parts: Vec<&mut Expr> = match e {
        Expr::App(f, a) => match &mut **a {
            Expr::NamedArg(.., Bracket::Square) => vec![&mut **f],
            Expr::NamedArg(_, value, ..) => vec![&mut **f, &mut **value],
            a => vec![&mut **f, a],
        },
        Expr::Bracketed(x, _)
        | Expr::Neg(x, ..)
        | Expr::Ann(x, ..)
        | Expr::Spread(x, _)
        | Expr::Field(x, ..) => vec![&mut **x],
        Expr::Binary(
            BinOp::EqEq
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Append
            | BinOp::Range
            | BinOp::RangeThrough
            | BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::In
            | BinOp::Union
            | BinOp::Intersect,
            a,
            b,
            _,
        )
        | Expr::Tuple(a, b, _) => vec![&mut **a, &mut **b],
        Expr::List(items, _) => items.iter_mut().collect(),
        _ => Vec::new(),
    };
    for part in parts {
        if let Some(found) = take_waiting_dot(cx, part)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// A computation waiting for its dot call's method ([`waiting_dot`]).
struct WaitingComp {
    expr: Expr,
    row: Row,
    t: Value,
}

impl crate::queue::Check for WaitingComp {
    fn display(&self, _cx: &Ctx) -> Option<String> {
        Some(crate::queue::syntax(&self.expr))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let mut head = &self.expr;
        while let Expr::App(f, _) = head {
            head = f;
        }
        // Further along the receiver's view, another unknown: wait on it.
        if let Expr::Field(recv, field, _) = head
            && let Some((blocker, _)) = crate::dot::lookup_blocker(cx, recv, field)?
        {
            return Ok(crate::queue::Resumed::Waiting(Value::Neutral(
                Head::Meta(blocker),
                Default::default(),
            )));
        }
        // A bare row settled empty meanwhile (`List.map`'s callback in pure
        // code): `CompIn Empty t` is `t`, so the body is the value itself,
        // as it is when its method is known from the start.
        if settled_empty(cx, &self.row)? {
            return Ok(crate::queue::Resumed::Done(check(cx, &self.expr, &self.t)?));
        }
        Ok(crate::queue::Resumed::Done(comp_check(
            cx, &self.expr, &self.row, &self.t,
        )?))
    }
}

/// Whether `row` is a bare row whose variable is now the empty row, with
/// its divergence index, if any, `Total`.
fn settled_empty(cx: &Ctx, row: &Row) -> Result<bool> {
    let row = settle_div(cx, row.clone())?;
    if !row.is_bare() || row.div.is_some() {
        return Ok(false);
    }
    let tail = row.tail.as_ref().expect("a bare row has a tail");
    Ok(match force(&cx.g(), tail.clone())? {
        Value::Ctor(d, c, _) => cx.g().env.registry().ctor(Builtin::RowEmpty) == Some((d, c)),
        _ => false,
    })
}

/// [`passed_not_allowed`] for `e`, an error from checking the call `expr`
/// as a plain value in `row`.
fn call_not_allowed(cx: &Ctx, e: Diagnostic, expr: &Expr, row: &Row) -> Result<Diagnostic> {
    if e.code != "E-ABILITY" {
        return Ok(e);
    }
    let mut args: Vec<&Expr> = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(a);
        head = f;
    }
    if args.is_empty() {
        return Ok(e);
    }
    args.reverse();
    let passed = passed_args(cx, head, &args, 0)?;
    let param_types = call_param_types(cx, head, &args, 0)?.unwrap_or_default();
    passed_not_allowed(cx, e, &args, &passed, &param_types, row)
}

/// A call (or a variable, a dot call, a pipe) that performs nothing, checked
/// as a computation in a bare row `{?e}` whose row is still unknown: the body
/// of a callback checked by eta-expansion against `a -> {?e} b`. Its type `T`
/// is compared with the whole `CompIn ?e b`, so the row rule
/// (`unify::row_rule`) decides the row as it does for a function passed
/// as it is: the computation's row if `T` is one (the value is that
/// computation), or, if `T` may still compute to one (a definition stuck on
/// an unknown), put aside until it's known.
///
/// If `T` is apart from a computation, the rule would solve `?e := Empty`;
/// that is undone, and `None` returned, so the body is checked against `b`
/// and wrapped as `doneIn ?e v` with `?e` still open. A pure body fits any
/// row, and `?e` may be shared with another argument that needs a non-empty
/// one: in `Fail.recover (m => Some m) prog`, `e` is the row `prog` performs
/// beyond `Fail` (SW-434). `None` too in any other row, for any other
/// expression, or if the comparison fails.
fn unknown_row_value(cx: &mut Ctx, expr: &Expr, row: &Row, t: &Value) -> Result<Option<Term>> {
    if !row.is_bare()
        || !matches!(
            expr,
            Expr::Var(_) | Expr::App(..) | Expr::Field(..) | Expr::Pipe(..)
        )
    {
        return Ok(None);
    }
    let tail = row.tail.as_ref().expect("a bare row has a tail");
    if !is_unknown(cx, tail)? {
        return Ok(None);
    }
    let whole = comp_type(cx, row, t.clone())?;
    // `Ok(None)` undoes everything, including `?e := Empty`.
    let compared = |cx: &mut Ctx| -> Result<Option<Term>> {
        let (term, found) = infer(cx, expr)?;
        let (term, found) = insert(cx, term, found)?;
        // A type not known yet says nothing about the row: comparing it
        // would only make it the whole computation type (`add 1` for an
        // `add` whose type a later argument gives, `List.map (add => add 1)
        // fs`).
        if is_unknown(cx, &found)? {
            return Ok(None);
        }
        let term = crate::check::compare(cx, term, &found, &whole)?;
        let empty = match force(&cx.g(), tail.clone())? {
            Value::Ctor(d, c, _) => cx.g().env.registry().ctor(Builtin::RowEmpty) == Some((d, c)),
            _ => false,
        };
        // A partial body settles the divergence, whatever the row.
        let partial = match &row.div {
            Some(d) => div_state(cx, d)? == DivState::MayDiverge,
            None => false,
        };
        Ok((!empty || partial).then_some(term))
    };
    let ran = crate::undo::attempt(cx, |cx| crate::undo::transaction(cx, compared))?.flatten();
    if ran.is_some() && computed_head(cx, expr)?.is_some() {
        count_computed_call(expr, "callback");
    }
    Ok(ran)
}

/// Whether `expr` is a call (or a variable) whose value has a computation
/// type ([`is_comp_type`]), read off its head's type: a constructor of
/// `Comp`, or a function whose result after the arguments written is one.
fn returns_comp_value(cx: &Ctx, expr: &Expr) -> Result<bool> {
    comp_value(cx, expr, false)
}

/// Whether `expr`, an operand of `=`, is passed as written rather than run
/// (D1140 (a), docs/proposals/effect-polymorphism.md): a call (or a
/// variable) whose value has a `Comp` type, in any row, read off its head's
/// type as for [`returns_comp_value`]. A computation in a bare row (`CompIn e
/// a`, what an effect-polymorphic function returns) isn't one: its row is
/// inferred from the other side, as before.
pub(crate) fn passed_operand(cx: &Ctx, expr: &Expr) -> Result<bool> {
    comp_value(cx, expr, true)
}

/// [`returns_comp_value`], or with `comp_only` [`passed_operand`].
fn comp_value(cx: &Ctx, expr: &Expr, comp_only: bool) -> Result<bool> {
    let mut explicit = 0;
    let mut head = expr;
    while let Expr::App(f, a) = head {
        if !matches!(**a, Expr::NamedArg(.., Bracket::Square)) {
            explicit += 1;
        }
        head = f;
    }
    let ty = match head {
        Expr::Var(name) => match head_type(cx, name) {
            HeadType::Ctor(d, _) => return Ok(Ok(d) == data(cx, Builtin::Comp)),
            HeadType::Typed(ty) => ty,
            HeadType::Def(id) => crate::kernel::def_ty(&cx.g(), id)?,
            HeadType::Method(recv, field) => {
                if method_receiver_runs(cx, &recv, &field)? {
                    return Ok(false);
                }
                let Some(f) = crate::dot::target(cx, &recv, &field)? else {
                    return Ok(false);
                };
                explicit += 1;
                crate::kernel::def_ty(&cx.g(), f)?
            }
            HeadType::Op | HeadType::Several | HeadType::Other => return Ok(false),
        },
        // `x.inner`, `x.a.b`, `x.f y`: the call `T.f x y`, read off the
        // function the dot finds, as the prefix spelling is. A receiver
        // that is itself run makes the whole a run.
        Expr::Field(recv, field, _) => {
            if may_perform(cx, recv)? && !receiver_passed(cx, recv, field)? {
                return Ok(false);
            }
            if let Some(f) = crate::dot::helper(cx, recv, field) {
                crate::kernel::def_ty(&cx.g(), f)?
            } else if let Some(f) = crate::dot::target(cx, recv, field)? {
                explicit += 1;
                crate::kernel::def_ty(&cx.g(), f)?
            } else {
                return Ok(false);
            }
        }
        // `(e : Comp …)`: the annotation says `e` is a computation, kept as
        // written (see `comp_compound`). Read off the written head of its type.
        Expr::Ann(_, ty, _) if explicit == 0 => {
            let mut head = &**ty;
            while let Expr::App(f, _) = head {
                head = f;
            }
            let Expr::Var(name) = head else {
                return Ok(false);
            };
            return Ok(match cx.e.named(&name.text) {
                Some((Global::Data(d), _)) => Ok(*d) == data(cx, Builtin::Comp),
                _ => false,
            });
        }
        _ => return Ok(false),
    };
    let g = cx.g();
    let mut ty = ty;
    let mut level = cx.level();
    let comp = data(cx, Builtin::Comp).ok();
    loop {
        if explicit == 0 && is_comp_type(cx, &ty)? {
            return Ok(!comp_only || matches!(force(&g, ty)?, Value::Data(d, _) if Some(d) == comp));
        }
        match force(&g, ty)? {
            Value::Pi(_, icit, _, cod, binder) => {
                if !icit.is_implicit() {
                    if explicit == 0 {
                        return Ok(false);
                    }
                    explicit -= 1;
                }
                ty = cod.open(&g, level, binder)?;
                level += 1;
            }
            _ => return Ok(false),
        }
    }
}

/// An `if`'s or a `match`'s branches, checked by `check` against a
/// computation in `row` returning a `t`. In the empty row, in computation
/// mode, they're checked against `t` itself, each running in place what it
/// runs, and the whole is `Done` of that ([`in_place`]). Against a
/// computation type as written (`as_written`), and in any other row, they're
/// checked against the whole computation type, so a branch that is a
/// computation is passed as written (D1140 (a)).
fn branches(
    cx: &mut Ctx,
    row: &Row,
    t: &Value,
    as_written: bool,
    check: impl FnOnce(&mut Ctx, &Value) -> Result<Term>,
) -> Result<Term> {
    if row.is_empty() && !as_written {
        let v = check(cx, t)?;
        return done(cx, row, t, v);
    }
    let expected = comp_type(cx, row, t.clone())?;
    check(cx, &expected)
}

/// The condition `cond` of an `if` in a computation, run before its branches,
/// and `Bool`; `None` if it performs nothing, so that the `if` is on `cond`
/// itself.
fn run_condition(
    cx: &mut Ctx,
    binder: Option<&AstName>,
    cond: &Expr,
    row: &Row,
) -> Result<Option<(Term, Value)>> {
    if !may_perform(cx, cond)? || performs_nothing(cx, cond)? {
        return Ok(None);
    }
    if binder.is_some() {
        let refused = cx
            .error(
                "E-ABILITY",
                "`if h: P` needs a proposition, which can't perform operations",
                "here",
            )
            .with_kind(Kind::Ability);
        return Err(wrong_in_condition(cx, cond)?.unwrap_or(refused));
    }
    let bool_ty = Value::Data(data(cx, Builtin::Bool)?, Vec::new().into());
    let c = comp_check(cx, cond, row, &bool_ty)?;
    Ok(Some((c, bool_ty)))
}

/// The mistake in `cond`, the condition of an `if h: P` that was taken to
/// perform something only because it can't be elaborated, as a condition
/// that performs nothing is checked. Of the kind that the refusal is of, so
/// that what is tried next doesn't hang on it. Looked for only where the error
/// may be told, and on steps of its own.
#[cold]
#[inline(never)]
fn wrong_in_condition(cx: &mut Ctx, cond: &Expr) -> Result<Option<Diagnostic>> {
    if cx.e.only_tested() {
        return Ok(None);
    }
    let found = crate::undo::for_a_hint(cx, |cx| {
        let before = crate::undo::Snapshot::take(cx);
        let outer = std::mem::replace(&mut cx.named_condition, true);
        let read = crate::logic::condition(cx, cond, "if");
        cx.named_condition = outer;
        Ok(match read {
            Ok(_) => {
                before.restore(cx);
                None
            }
            Err(e) => Some(before.restore_with(cx, e)),
        })
    })?;
    Ok(found
        .flatten()
        .filter(|e| e.kind != Kind::Ability && !crate::undo::stops_arms(e))
        .map(|e| e.with_kind(Kind::Ability)))
}

/// Whether `pattern` matches a value of any type, taking nothing apart.
///
/// Depth: one frame for each or-pattern nested in another, as written.
fn matches_whole(pattern: &stitchwort_syntax::ast::Pattern) -> bool {
    use stitchwort_syntax::ast::Pattern;
    match pattern {
        Pattern::Var(_) | Pattern::Wildcard(_) => true,
        Pattern::Or(alternatives, _) => alternatives.iter().all(matches_whole),
        _ => false,
    }
}

/// Whether scrutinee `expr` of a `match` is run before it, where `open` says
/// that its patterns take any type ([`matches_whole`]).
fn scrutinee_runs(cx: &mut Ctx, row: &Row, expr: &Expr, open: bool) -> Result<bool> {
    if !may_perform(cx, expr)? {
        return Ok(false);
    }
    if unsure(cx, expr)? {
        return if open {
            to_run(cx, expr)
        } else {
            to_run_for_value(cx, expr)
        };
    }
    Ok(row.is_empty() || !performs_nothing(cx, expr)?)
}

/// Runs the scrutinees of a `match` in order, binding each result to a new
/// variable, then elaborates `rest` with the `match`'s scrutinees replaced
/// by those variables (keeping their equations' names, so `h : readLine ()`
/// is about the bound result).
fn run_scrutinees(
    cx: &mut Ctx,
    row: &Row,
    t: &Value,
    (scrutinees, opens): (&[stitchwort_syntax::ast::Scrutinee], &[bool]),
    mut bound: Vec<stitchwort_syntax::ast::Scrutinee>,
    rest: &dyn Fn(&mut Ctx, Vec<stitchwort_syntax::ast::Scrutinee>) -> Result<Term>,
) -> Result<Term> {
    let (Some((first, others)), Some((open, opens))) =
        (scrutinees.split_first(), opens.split_first())
    else {
        return rest(cx, bound);
    };
    let others = (others, opens);
    // A scrutinee that performs nothing is matched as written, so its
    // equation is about what was written; running it after the others
    // changes nothing, since it performs nothing.
    if (!row.is_empty() || unsure(cx, &first.expr)?)
        && !scrutinee_runs(cx, row, &first.expr, *open)?
    {
        bound.push(first.clone());
        return run_scrutinees(cx, row, t, others, bound, rest);
    }
    let (term, ty, effectful) = if may_perform(cx, &first.expr)? {
        let (c, ty) = comp_infer(cx, &first.expr, row)?;
        (c, ty, true)
    } else {
        let (term, ty) = infer(cx, &first.expr)?;
        let (term, ty) = insert(cx, term, ty)?;
        (term, ty, false)
    };
    let name = format!("%scrutinee{}", bound.len());
    bound.push(stitchwort_syntax::ast::Scrutinee {
        name: first.name.clone(),
        expr: Expr::Var(AstName {
            text: name.clone(),
            span: first.expr.span(),
        }),
    });
    sequence(cx, row, t, &name, term, ty, effectful, |cx| {
        run_scrutinees(cx, row, t, others, bound, rest)
    })
}

/// The function of a call whose type a name doesn't tell, with how many
/// explicit arguments the call gives it: worked out by an `if`, a `match`, a
/// field or any other expression, and then applied or piped into, or
/// returned by a named function or a method given more arguments than its
/// own type takes (`table.getOr whisper "x"`, where `getOr` returns an `a`),
/// or by a call finished in brackets ([`finished_head`]).
/// [`may_perform`] judges a call before it is elaborated, by the type its
/// function's name has, so it can't judge these.
fn computed_head<'a>(cx: &Ctx, expr: &'a Expr) -> Result<Option<(&'a Expr, usize)>> {
    let mut e = expr;
    while let Expr::Bracketed(inner, _) | Expr::Interpolated(inner, _) = e {
        e = inner;
    }
    if let Some(finished) = finished_head(cx, e)? {
        return Ok(Some(finished));
    }
    let (mut head, mut explicit) = match e {
        Expr::App(..) => (e, 0),
        Expr::Pipe(_, f) => (&**f, 1),
        _ => return Ok(None),
    };
    loop {
        head = match head {
            Expr::App(f, a) => {
                if !matches!(**a, Expr::NamedArg(.., Bracket::Square)) {
                    explicit += 1;
                }
                f
            }
            Expr::Bracketed(inner, _) => inner,
            _ => break,
        };
    }
    let judged = match head {
        Expr::Var(name) => match head_type(cx, name) {
            HeadType::Typed(ty) => takes_all(cx, ty, explicit)?,
            HeadType::Def(id) => def_takes_all(cx, id, explicit)?,
            // The receiver is one more argument.
            HeadType::Method(recv, field) => match crate::dot::target(cx, &recv, &field)? {
                Some(f) => def_takes_all(cx, f, explicit + 1)?,
                None => false,
            },
            HeadType::Op | HeadType::Ctor(..) | HeadType::Several | HeadType::Other => true,
        },
        Expr::Field(recv, field, _) => {
            if let Some(f) = crate::dot::helper(cx, recv, field) {
                def_takes_all(cx, f, explicit)?
            } else if let Some(f) = crate::dot::target(cx, recv, field)? {
                // The receiver is one more argument.
                def_takes_all(cx, f, explicit + 1)?
            } else {
                false
            }
        }
        _ => false,
    };
    Ok((!judged).then_some((head, explicit)))
}

/// For `(scaled 3) 4`, where the brackets finish a call that leaves a
/// parameter's default out ([`crate::check::finished_call`]): the call in
/// them, with how many explicit arguments come after it, if the whole may be a
/// computation. [`computed_head`] would otherwise count the arguments as those
/// of one call, a default short.
fn finished_head<'a>(cx: &Ctx, expr: &'a Expr) -> Result<Option<(&'a Expr, usize)>> {
    let Some(finished) = crate::check::finished_call(cx, expr)? else {
        return Ok(None);
    };
    let (call, after) = *finished;
    let explicit = |args: &[Arg]| {
        (args.iter())
            .filter(|a| !matches!(a, Arg::Named(..)))
            .count()
    };
    let (head, args) = crate::check::spine(call);
    let (ty, defaults, receiver) = match head {
        Expr::Var(name) => {
            let ty = match head_type(cx, name) {
                HeadType::Typed(ty) => ty,
                HeadType::Def(id) => crate::kernel::def_ty(&cx.g(), id)?,
                _ => return Ok(None),
            };
            (ty, crate::defaults::of_name(cx, &name.text), 0)
        }
        Expr::Field(recv, field, _) => match crate::dot::target(cx, recv, field)? {
            Some(f) => {
                let ty = crate::kernel::def_ty(&cx.g(), f)?;
                (ty, crate::defaults::of_head(cx, &Term::Def(f)), 1)
            }
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some(defaults) = defaults else {
        return Ok(None);
    };
    let left_out = left_out(cx, &ty, defaults, &|name| {
        (args.iter())
            .any(|a| matches!(a, Arg::Named(n, _) | Arg::NamedExplicit(n, _) if n.text == name))
    })?;
    let after = explicit(&after);
    let given = receiver + explicit(&args) + left_out + after;
    let computes = performs_after(cx, ty.clone(), given)? || !takes_all(cx, ty, given)?;
    Ok(computes.then_some((call, after)))
}

/// How many parameters of a function of type `ty` have a default that a call
/// leaves out, where `named` says which it gives by name.
fn left_out(
    cx: &Ctx,
    ty: &Value,
    defaults: crate::defaults::HeadDefaults,
    named: &dyn Fn(&str) -> bool,
) -> Result<usize> {
    let sig = crate::named::signature(cx, ty)?.with_defaults(defaults);
    Ok((sig.params.iter())
        .filter(|p| p.default && !named(&p.name))
        .count())
}

/// [`takes_all`] for a call of definition `id`.
fn def_takes_all(cx: &Ctx, id: DefId, explicit: usize) -> Result<bool> {
    takes_all(cx, crate::kernel::def_ty(&cx.g(), id)?, explicit)
}

/// Whether a function of type `ty` takes `explicit` arguments itself, or
/// performs once it has some of them, so that its type tells what the call
/// does. A type still unknown counts as taking them: nothing says that it
/// doesn't.
fn takes_all(cx: &Ctx, ty: Value, explicit: usize) -> Result<bool> {
    Ok(match after_arguments(cx, ty, explicit)? {
        None => true,
        Some(end) => is_unknown(cx, &end)?,
    })
}

/// The type a function of type `ty` ends in before it has taken `explicit`
/// arguments, if that isn't a computation type: a type variable, say, which
/// may stand for another function. `None` if it takes them all.
fn after_arguments(cx: &Ctx, mut ty: Value, mut explicit: usize) -> Result<Option<Value>> {
    let g = cx.g();
    let mut level = cx.level();
    while explicit > 0 {
        if comp_parts_at(cx, level, &ty)?.is_some() {
            return Ok(None);
        }
        match force(&g, ty)? {
            Value::Pi(_, icit, _, cod, binder) => {
                if !icit.is_implicit() {
                    explicit -= 1;
                }
                ty = cod.open(&g, level, binder)?;
                level += 1;
            }
            end => return Ok(Some(end)),
        }
    }
    Ok(None)
}

/// The value `expr` ends in, if that is only seen past an `if`, a `match`, a
/// `let` or local definitions: whether one of those values is a call of a
/// computed function ([`computed_head`]).
///
/// Depth: every step down goes through [`branches_end_in`], which has a guard.
fn branches_end_in_computed_call(cx: &Ctx, expr: &Expr) -> Result<bool> {
    branches_end_in(cx, expr, &|cx, e| {
        Ok(computed_head(cx, e)?.is_some() || branches_end_in_computed_call(cx, e)?)
    })
}

/// Whether `ends` says so of a value that `expr` ends in, one `if`, `match`,
/// `let` or group of local definitions in, asked with the names it binds.
fn branches_end_in(
    cx: &Ctx,
    expr: &Expr,
    ends: &dyn Fn(&Ctx, &Expr) -> Result<bool>,
) -> Result<bool> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let ends = |e: &Expr| ends(cx, e);
    let _names = bound_names::Mark::new();
    match expr {
        Expr::Bracketed(inner, _) => ends(inner),
        Expr::Let {
            name,
            ty,
            value,
            body,
            ..
        } => {
            bound_names::push_let(cx, &name.text, ty.as_deref(), value)?;
            ends(body)
        }
        Expr::LocalDefs { defs, body, .. } => {
            bound_names::push_definitions(cx, defs)?;
            ends(body)
        }
        Expr::If {
            binder,
            then,
            otherwise,
            ..
        } => {
            if let Some(proof) = binder {
                bound_names::push(cx, &proof.text, Known::Proof, ReadType::default())?;
            }
            Ok(ends(then)? || ends(otherwise)?)
        }
        Expr::Match {
            scrutinees, alts, ..
        } => {
            bound_names::push_equations(cx, scrutinees)?;
            for alt in alts {
                let _names = bound_names::Mark::new();
                bound_names::push_patterns(cx, &alt.patterns, &[], &[])?;
                if let Some(body) = &alt.body
                    && ends(body)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// The rule for a call whose function is computed ([`computed_head`]) and
/// that was elaborated as a plain value, `term` of type `ty`, because
/// nothing said it performs: it performs exactly when its type is a
/// computation type, and then it is run, moved into `row`, as a call of a
/// named function is. Its computation and result type then; `None`, with
/// nothing changed, if its type isn't a computation or the computation can't
/// run in `row` (it performs an ability the row hasn't), when it stays the
/// value it was. An `if`, a `match` or a block ending in such a call is
/// [`plainly_or_run_branches`]'s.
///
/// `position` names where the call stands, for the count that
/// `STITCHWORT_COUNT_COMPUTED_CALLS` prints.
fn run_computed_call(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    term: &Term,
    ty: &Value,
    position: &str,
) -> Result<Option<(Term, Value)>> {
    let forced = force(&cx.g(), ty.clone())?;
    let Some((from, t)) = comp_parts(cx, &forced)? else {
        return Ok(None);
    };
    if computed_head(cx, expr)?.is_none() {
        return Ok(None);
    }
    let moved = crate::undo::attempt(cx, |cx| {
        lift_at(cx, expr, term.clone(), from, row, &t, position)
    });
    Ok(moved?.map(|c| (c, t)))
}

/// [`lift`] for the computed call `expr`, with errors placed at it, and
/// counted.
fn lift_at(
    cx: &mut Ctx,
    expr: &Expr,
    term: Term,
    from: Row,
    row: &Row,
    t: &Value,
    position: &str,
) -> Result<Term> {
    let saved = std::mem::replace(&mut cx.span, expr.span());
    let moved = lift(cx, term, from, row, t);
    cx.span = saved;
    if moved.is_ok() {
        count_computed_call(expr, position);
    }
    moved
}

/// With `STITCHWORT_COUNT_COMPUTED_CALLS` on, prints a line for a computed
/// call that is run. An attempt that is undone afterwards prints its line
/// all the same.
fn count_computed_call(expr: &Expr, position: &str) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ON.get_or_init(|| stitchwort_core::env_flag::env_flag("STITCHWORT_COUNT_COMPUTED_CALLS")) {
        let place = stitchwort_syntax::describe_span(expr.span());
        let place = place.as_deref().map_or("an unplaced position", |s| {
            s.split_once("  ").map_or(s, |(at, _)| at)
        });
        eprintln!("computed call run: {place} ({position})");
    }
}

/// What a call of a computed function gives, read off the function's type.
enum Reaches {
    /// Not a computation, as far as the type says.
    Value,
    /// Only the call's arguments tell: a computation whose row is a bare
    /// variable (`{e} b`), which may turn out to be a plain value, or a type
    /// variable that may stand for another function.
    Arguments,
    Computation,
}

/// What the computed call `expr` gives ([`Reaches`]). Only the function is
/// elaborated, and that is undone: with the arguments, a call nested in a
/// callback of another would be elaborated twice at each level. For a named
/// function or a method nothing is: its type has been read, and didn't tell.
/// Nor for a lambda, whose type says nothing without its arguments, nor for a
/// call finished in brackets ([`finished_head`]), whose own arguments may hold
/// such a call.
fn computed_call_reaches(cx: &mut Ctx, expr: &Expr) -> Result<Reaches> {
    let Some((head, explicit)) = computed_head(cx, expr)? else {
        return Ok(Reaches::Value);
    };
    // What a lambda called in place gives may be its argument's to say:
    // `(g => g()) f` runs `f`.
    if let Expr::Var(_) | Expr::Lam(..) | Expr::App(..) | Expr::Bracketed(..) = head {
        return Ok(Reaches::Arguments);
    }
    if let Expr::Field(recv, field, _) = head
        && (crate::dot::helper(cx, recv, field).is_some()
            || crate::dot::target(cx, recv, field)?.is_some())
    {
        return Ok(Reaches::Arguments);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let judged = infer(cx, head).and_then(|(_, ty)| {
        if !performs_after(cx, ty.clone(), explicit)? {
            return Ok(match after_arguments(cx, ty, explicit)? {
                None | Some(Value::Data(..) | Value::Sort(_) | Value::Eq(..)) => Reaches::Value,
                Some(_) => Reaches::Arguments,
            });
        }
        let before = cx.e.decl.bare_rows_pure.replace(true);
        let performs = performs_after(cx, ty, explicit);
        cx.e.decl.bare_rows_pure.set(before);
        Ok(if performs? {
            Reaches::Computation
        } else {
            Reaches::Arguments
        })
    });
    snapshot.restore(cx);
    match judged {
        // The call's own check reports it.
        Err(e) if !crate::undo::fatal(&e) => Ok(Reaches::Value),
        judged => judged,
    }
}

/// Whether nothing says yet that a computation in `row` performs: no
/// ability, no `Partial`, and at most an unknown tail.
fn row_may_be_empty(cx: &Ctx, row: &Row) -> Result<bool> {
    Ok(row.labels.is_empty()
        && !row.partial
        && match &row.tail {
            Some(tail) => is_unknown(cx, tail)?,
            None => true,
        })
}

/// Checks `expr` against `t` where it wasn't taken for an expression that
/// performs: as a plain value, or, if it is a call of a computed function
/// that returns a computation and `t` isn't a computation type, run
/// ([`run_computed_call`]). The term, and whether it is that computation.
///
/// Which one is decided by the two types, not by whether the plain check
/// fails: where `t` is still unknown that check can't fail, and would take
/// the computation itself for the result, never run.
fn check_or_run_computed(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    t: &Value,
    position: &str,
) -> Result<(Term, bool)> {
    if is_comp_type(cx, t)? {
        return Ok((check(cx, expr, t)?, false));
    }
    let reaches = computed_call_reaches(cx, expr)?;
    if matches!(reaches, Reaches::Value) {
        return Ok((crate::known_arms::given_once(cx, expr, t)?, false));
    }
    let in_place = matches!(computed_head(cx, expr)?, Some((Expr::Lam(..), _)));
    let ran = crate::undo::transaction(cx, |cx| {
        let inferred = infer(cx, expr).and_then(|(term, found)| insert(cx, term, found));
        let (term, found) = match inferred {
            // A lambda's body may need `t` to be checked at all, as the plain
            // check below does with it.
            Err(e) if in_place && !crate::undo::fatal(&e) => return Ok(None),
            inferred => inferred?,
        };
        let found = force(&cx.g(), found)?;
        let Some((from, result)) = comp_parts(cx, &found)? else {
            return Ok(None);
        };
        let from = settle_div(cx, from)?;
        if matches!(reaches, Reaches::Arguments) && row_may_be_empty(cx, &from)? {
            return Ok(None);
        }
        if is_unknown(cx, t)? {
            // One that can't run here stays a value, as an untyped `let`'s does.
            let Some((c, ty)) = run_computed_call(cx, expr, row, &term, &found, position)? else {
                return Ok(None);
            };
            return Ok(cx.unify(&ty, t)?.then_some(c));
        }
        if !cx.unify(&result, t)? {
            return Ok(None);
        }
        lift_at(cx, expr, term, from, row, t, position).map(Some)
    })?;
    match ran {
        Some(c) => Ok((c, true)),
        None => Ok((crate::known_arms::given_once(cx, expr, t)?, false)),
    }
}

/// Elaborates `expr`, a line or a `let`'s value that wasn't taken for an
/// expression that performs, with `plainly`. If it is an `if`, a `match` or a
/// block ending in a call of a computed function, and `plainly` gives a
/// computation or fails (one branch is a value, another a computation), it is
/// elaborated with `run` instead, as it is when the call is by name. What
/// `plainly` gave stands where `run` fails too, or what it gives with a value
/// fitting beside a call left unrun ([`value_beside_unrun`]), and where its
/// result is still a computation: then a branch's call couldn't run in this
/// row, and the line or the `let` has to say what it says of any value never
/// run. Where both
/// fail, the mistakes told are those the run found: `plainly` fails at every
/// branch that performs, though the row allows it
/// ([`crate::undo::told_by_run`]). The last part says whether it was run.
fn plainly_or_run_branches(
    cx: &mut Ctx,
    expr: &Expr,
    plainly: impl Fn(&mut Ctx, &Expr) -> Result<(Term, Value)>,
    run: impl FnOnce(&mut Ctx, &Expr) -> Result<(Term, Value)>,
) -> Result<(Term, Value, bool)> {
    if branches_end_in_computed_call(cx, expr)? {
        let plain = crate::undo::transaction(cx, |cx| {
            let (term, ty) = plainly(cx, expr)?;
            Ok((!is_comp_type(cx, &ty)?).then_some((term, ty)))
        });
        let failed = match plain {
            Ok(Some((term, ty))) => return Ok((term, ty, false)),
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(e) => Some(e),
            Ok(None) => None,
        };
        let mut run_failed = None;
        let ran = crate::undo::transaction(cx, |cx| {
            let before = crate::undo::Snapshot::take(cx);
            match run(cx, expr) {
                Ok((c, ty)) => Ok((!is_comp_type(cx, &ty)?).then_some((c, ty))),
                Err(e) if crate::undo::fatal(&e) => Err(e),
                Err(e) => {
                    run_failed = Some(e.with_beside(before.others(cx)));
                    Ok(None)
                }
            }
        })?;
        if let Some((c, ty)) = ran {
            return Ok((c, ty, true));
        }
        if let Some(e) = failed {
            // Refused only so that the call would run, which it can't here: it
            // is left as written after all, with a value beside it.
            if e.is_unrun()
                && let Some(Some((term, ty))) = crate::undo::attempt(cx, |cx| {
                    crate::undo::transaction(cx, |cx| {
                        let before = cx.e.decl.further.values_fit.replace(true);
                        let left = plainly(cx, expr);
                        cx.e.decl.further.values_fit.set(before);
                        let (term, ty) = left?;
                        Ok(is_comp_type(cx, &ty)?.then_some((term, ty)))
                    })
                })?
            {
                return Ok((term, ty, false));
            }
            return Err(match run_failed {
                Some(run) => crate::undo::told_by_run(e, run),
                None => e,
            });
        }
    }
    let (term, ty) = plainly(cx, expr)?;
    Ok((term, ty, false))
}

/// [`check_or_run_computed`] for a `let` with a type, whose value may also be
/// an `if`, a `match` or a block ending in a call of a computed function
/// ([`plainly_or_run_branches`]).
fn check_typed_let(cx: &mut Ctx, value: &Expr, row: &Row, ty: &Value) -> Result<(Term, bool)> {
    if is_comp_type(cx, ty)? || !branches_end_in_computed_call(cx, value)? {
        return check_or_run_computed(cx, value, row, ty, "typed let");
    }
    let (term, _, ran) = plainly_or_run_branches(
        cx,
        value,
        |cx, value| Ok((check(cx, value, ty)?, ty.clone())),
        |cx, value| Ok((comp_check(cx, value, row, ty)?, ty.clone())),
    )?;
    Ok((term, ran))
}

/// Elaborates `expr` as a computation in `row`, inferring its result type.
pub fn comp_infer(cx: &mut Ctx, expr: &Expr, row: &Row) -> Result<(Term, Value)> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    match expr {
        Expr::Interpolated(text, _) => comp_infer(cx, text, row),
        Expr::LocalDefs { defs, body, .. } => {
            crate::local::around(cx, defs, |cx| comp_infer(cx, body, row))
        }
        Expr::Let { .. }
        | Expr::Seq(..)
        | Expr::If { .. }
        | Expr::IfLine { .. }
        | Expr::Handle { .. } => {
            let t = cx.fresh_meta();
            let t = cx.eval(&t)?;
            let whole = match expr {
                Expr::If { .. } | Expr::IfLine { .. } => crate::row_joins::Whole::If,
                _ => crate::row_joins::Whole::Other,
            };
            crate::row_joins::check_joining(cx, expr.span(), whole, t, |cx, t| {
                comp_check(cx, expr, row, t)
            })
        }
        Expr::Match { .. } => {
            let t = crate::matching::unknown_type(cx, expr);
            let t = cx.eval(&t)?;
            let whole = crate::row_joins::Whole::Other;
            crate::row_joins::check_joining(cx, expr.span(), whole, t, |cx, t| {
                comp_check(cx, expr, row, t)
            })
        }
        Expr::Binary(BinOp::And | BinOp::Or, ..) if may_perform(cx, expr)? => {
            let t = Value::Data(data(cx, Builtin::Bool)?, Vec::new().into());
            let c = comp_check(cx, expr, row, &t)?;
            Ok((c, t))
        }
        _ if may_perform(cx, expr)? => comp_call(cx, expr, row, None),
        _ => {
            let (term, ty) = infer(cx, expr)?;
            let (term, ty) = insert(cx, term, ty)?;
            if let Some(ran) = run_computed_call(cx, expr, row, &term, &ty, "value")? {
                return Ok(ran);
            }
            Ok((done(cx, row, &ty, term)?, ty))
        }
    }
}

/// `let name = term` (a computation if `effectful`), then `body`.
#[allow(clippy::too_many_arguments)]
fn sequence(
    cx: &mut Ctx,
    row: &Row,
    t: &Value,
    name: &str,
    term: Term,
    ty: Value,
    effectful: bool,
    body: impl FnOnce(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    sequence_in(cx, row, t, name, term, ty, effectful, false, body)
}

/// [`sequence`], for a `let` or a statement line: where `term` is a call
/// of a function with a spec, `body` also has the fact about its result,
/// unnamed ([`crate::let_facts`]).
#[allow(clippy::too_many_arguments)]
fn sequence_with_fact(
    cx: &mut Ctx,
    row: &Row,
    t: &Value,
    name: &str,
    term: Term,
    ty: Value,
    effectful: bool,
    body: impl FnOnce(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    sequence_in(cx, row, t, name, term, ty, effectful, true, body)
}

#[allow(clippy::too_many_arguments)]
fn sequence_in(
    cx: &mut Ctx,
    row: &Row,
    t: &Value,
    name: &str,
    term: Term,
    ty: Value,
    effectful: bool,
    with_fact: bool,
    body: impl FnOnce(&mut Ctx) -> Result<Term>,
) -> Result<Term> {
    let mark = cx.mark();
    // In the empty row an effectful value is run in place, and then bound
    // as a pure one is.
    let (term, effectful) = match effectful.then(|| in_place(cx, row, &term, &ty)) {
        Some(found) => match found? {
            Some(value) => (value, false),
            None => (term, true),
        },
        None => (term, false),
    };
    if !effectful {
        // A pure `let` is a transparent one around the rest of the
        // computation (docs/proposals/let.md §5, option A).
        let ty_term = cx.quote_folded(&ty)?;
        cx.define(Some(name), name.into(), ty, ty_term.clone(), term.clone())?;
        let result = body(cx);
        cx.reset(mark);
        return Ok(Term::let_(name.into(), ty_term, term, result?));
    }
    let row = &settle_div(cx, row.clone())?;
    let found = if !with_fact {
        None
    } else if let Some(spec) = crate::let_facts::spec_fact(cx, row, &term)? {
        Some((Vec::new(), spec))
    } else {
        crate::let_facts::spec_fact_through(cx, row, &term)?
    };
    if let Some((links, spec)) = found {
        // The context with the performing arguments' variables bound, which
        // the fact may be about.
        let base = cx.mark();
        cx.bind(name, ty.clone());
        let fact = apply(&cx.g(), spec.property.clone(), cx.last_var())?;
        // Unnamed, but `auto` reads it, so goals list it (`_: P`).
        cx.guard_facts.push(cx.level());
        cx.bind("_", fact);
        let level = cx.level();
        let result = body(cx).and_then(|r| {
            let used = crate::let_facts::uses_fact(cx, level, &r, links.len())?;
            Ok((r, used))
        });
        cx.reset(base);
        let (result, used) = result?;
        // Without the fact, the plain `bind`, the term a call without a spec
        // gives: the fact's variable and those of the arguments occur only in
        // the arguments of solved unknowns, whose solutions ignore them. If
        // one occurs elsewhere after all, the term keeps the fact's binds.
        let plain = if used {
            None
        } else {
            result
                .instantiate_var(&cx.g(), 0)?
                .drop_vars(&cx.g(), 1, links.len())?
        };
        if let Some(result) = plain {
            cx.reset(mark);
            let lam = Term::Lam(
                name.into(),
                Icit::Explicit,
                Rc::new(result),
                ProofMark::Unknown,
            );
            return bind_term(cx, row, ty, t.clone(), term, lam);
        }
        {
            let lam = |x: &str, body: Term| {
                Term::Lam(x.into(), Icit::Explicit, Rc::new(body), ProofMark::Unknown)
            };
            let next = lam(name, lam("_", result));
            let (comp, holds, property) = (spec.comp, spec.holds, spec.property);
            let mut sequenced = match spec.twin {
                Twin::Always => call(
                    cx,
                    Builtin::BindAlways,
                    &[ops(cx, row)?, res(cx, row)?, ty, t.clone(), property],
                    vec![comp, holds, next],
                ),
                Twin::Delayed => call(
                    cx,
                    Builtin::BindAlwaysD,
                    &[ops(cx, row)?, res(cx, row)?, ty, t.clone(), property],
                    vec![comp, holds, next],
                ),
                Twin::Divergent { d, row } => call(
                    cx,
                    Builtin::BindAlwaysDv,
                    &[ty, t.clone(), property],
                    vec![d, row, comp, holds, next],
                ),
            }?;
            // The arguments run first, around the call.
            for link in links.into_iter().rev() {
                cx.reset(link.mark);
                let lam = lam(&link.name, sequenced);
                sequenced = bind_term(cx, row, link.ty, t.clone(), link.arg, lam)?;
            }
            return Ok(sequenced);
        }
    }
    cx.bind(name, ty.clone());
    let result = body(cx);
    cx.reset(mark);
    let lam = Term::Lam(
        name.into(),
        Icit::Explicit,
        Rc::new(result?),
        ProofMark::Unknown,
    );
    bind_term(cx, row, ty, t.clone(), term, lam)
}

/// A variable holding the result of an earlier computation.
struct Bound {
    name: String,
    /// The computation, or in the empty row `runPure` of it.
    comp: Term,
    ty: Value,
    mark: crate::check::Mark,
    /// In the empty row, the variable is a transparent `let` of `comp`, of
    /// this type, rather than a `bind`'s.
    in_place: Option<Term>,
}

/// Puts the result of `c`, a computation in `row` returning a `ty`, in
/// scope as `name`, for [`wrap`] to run first.
fn hold(cx: &mut Ctx, row: &Row, name: &str, c: Term, ty: Value) -> Result<Bound> {
    match in_place(cx, row, &c, &ty)? {
        Some(value) => hold_value(cx, name, value, ty),
        None => {
            let mark = cx.mark();
            cx.bind(name, ty.clone());
            Ok(Bound {
                name: name.to_string(),
                comp: c,
                ty,
                mark,
                in_place: None,
            })
        }
    }
}

/// Puts `value`, a plain value of type `ty`, in scope as `name`: a
/// transparent `let`, so what is checked after it (a recursive call's
/// `decreasing` obligation) sees what `name` is.
fn hold_value(cx: &mut Ctx, name: &str, value: Term, ty: Value) -> Result<Bound> {
    let mark = cx.mark();
    let ty_term = cx.quote_folded(&ty)?;
    cx.define(
        Some(name),
        name.into(),
        ty.clone(),
        ty_term.clone(),
        value.clone(),
    )?;
    Ok(Bound {
        name: name.to_string(),
        comp: value,
        ty,
        mark,
        in_place: Some(ty_term),
    })
}

/// `expr`, which [`may_perform`] in `row`, elaborated as plain calls when it
/// performs only through calls in bare rows whose callbacks turn out pure
/// (`xs.filter (c => c == other)` in a callback of `List.sumBy`, whose row
/// isn't known yet): a value, with its type, as in a pure context
/// ([`crate::check::pure_first`]). It performs nothing, so it's bound as a
/// pure `let` is, transparently, rather than run with `bind`, whose
/// variable would hide what it is (SW-981). `None`, with nothing changed,
/// if it does perform, or in the empty row, where what runs first is a
/// transparent `let` already ([`in_place`]), unless it can't be judged
/// ([`unsure`]). With `expected`, a type that
/// isn't a computation, it's checked against it.
fn plain_value(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<Option<(Term, Value)>> {
    if row.is_empty() && !unsure(cx, expr)? {
        return Ok(None);
    }
    plain_value_in_any_row(cx, expr, expected)
}

/// [`plain_value`], whatever the row.
fn plain_value_in_any_row(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
) -> Result<Option<(Term, Value)>> {
    Ok(match as_plain(cx, expr, expected)? {
        Plain::Value(term, ty) => Some((term, ty)),
        Plain::Computation | Plain::Fails => None,
    })
}

/// `body`, a lambda's, which [`may_perform`] but only through calls in bare
/// rows ([`performs_only_in_bare_rows`]), elaborated as plain calls, with its
/// type, if it performs nothing: its callbacks are pure. `None`, with nothing
/// changed, for any other.
///
/// Nor for one whose row or type is still open: the plain way takes its row
/// to be empty now, while a comparison put aside, or an unknown in its type,
/// may yet say otherwise. If that comparison fails, the error has to say that
/// the row was defaulted (`rows::explain_defaulted`).
pub(crate) fn pure_in_bare_rows(cx: &mut Ctx, body: &Expr) -> Result<Option<(Term, Value)>> {
    if !may_perform(cx, body)? || !performs_only_in_bare_rows(cx, body, None)? {
        return Ok(None);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let put_aside = cx.e.attempt.row_constraints.borrow().len();
    let Some((term, ty)) = plain_value_in_any_row(cx, body, None)? else {
        return Ok(None);
    };
    if cx.e.attempt.row_constraints.borrow().len() > put_aside
        || crate::interfaces::has_unsolved(cx, &ty)?
    {
        snapshot.restore(cx);
        return Ok(None);
    }
    Ok(Some((term, ty)))
}

/// What [`as_plain`] found.
enum Plain {
    /// A value, with its type.
    Value(Term, Value),
    /// The expression, which can't be judged ([`unsure`]), fits as written,
    /// but is a computation nothing has run. Nothing is changed.
    Computation,
    /// It doesn't work as plain calls. Nothing is changed.
    Fails,
}

/// `expr`, which [`may_perform`], elaborated as plain calls, against
/// `expected` if given.
fn as_plain(cx: &mut Ctx, expr: &Expr, expected: Option<&Value>) -> Result<Plain> {
    use crate::known_arms::{NotPlain, not_plain_once};
    let how = |plain: &Plain| match plain {
        Plain::Value(..) => None,
        Plain::Computation => Some(NotPlain::Computation),
        Plain::Fails => Some(NotPlain::Fails),
    };
    let found = not_plain_once(
        cx,
        expr,
        expected,
        |cx| as_plain_now(cx, expr, expected),
        how,
    )?;
    Ok(found.unwrap_or_else(|known| match known {
        NotPlain::Computation => Plain::Computation,
        NotPlain::Fails => Plain::Fails,
    }))
}

/// [`as_plain`], whatever is known of it.
#[inline(never)]
fn as_plain_now(cx: &mut Ctx, expr: &Expr, expected: Option<&Value>) -> Result<Plain> {
    let expected = match expected {
        Some(t) if is_comp_type(cx, t)? => return as_computation(cx, expr, t),
        Some(t) => Some(force(&cx.g(), t.clone())?),
        None => None,
    };
    let snapshot = crate::undo::Snapshot::boxed(cx);
    let began = Box::new(crate::unavoidable::Began::now(cx));
    let plain = |cx: &mut Ctx| match &expected {
        Some(t) => Ok((crate::check::check_value(cx, expr, t, t)?, t.clone())),
        None => {
            let (term, ty) = crate::check::infer_value(cx, expr)?;
            insert(cx, term, ty)
        }
    };
    // A part that performs an ability (`E-ABILITY`, undone) is run here,
    // where the row may allow it.
    let found = crate::check::pure_first(cx, expr, expected.as_ref(), plain);
    plain_found(cx, found, snapshot, *began)
}

/// [`as_plain_now`]'s answer, where the plain way gave `found`.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn plain_found(
    cx: &mut Ctx,
    found: Result<crate::check::PureFirst>,
    snapshot: Box<crate::undo::Snapshot>,
    began: crate::unavoidable::Began,
) -> Result<Plain> {
    match found {
        Ok(crate::check::PureFirst::Done((term, ty))) => {
            if comp_parts(cx, &ty)?.is_some() {
                snapshot.restore(cx);
                return Ok(Plain::Computation);
            }
            Ok(Plain::Value(term, ty))
        }
        Ok(crate::check::PureFirst::Run(_)) => Ok(Plain::Fails),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // Running it is no way out.
        Err(e) if crate::unavoidable::unavoidable(began, &e) => Err(e),
        Err(_) => Ok(Plain::Fails),
    }
}

/// [`as_plain_now`] at the type of a computation, `t`.
#[inline(never)]
fn as_computation(cx: &mut Ctx, expr: &Expr, t: &Value) -> Result<Plain> {
    if !unsure_at(cx, expr, Some(t))? {
        return Ok(Plain::Fails);
    }
    let snapshot = crate::undo::Snapshot::boxed(cx);
    let began = crate::unavoidable::Began::now(cx);
    let found = check(cx, expr, t);
    let others = snapshot.others(cx);
    let said =
        snapshot.restore_saying_all(cx, |other| crate::unavoidable::unavoidable(began, other));
    match found {
        Ok(_) => Ok(Plain::Computation),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) if crate::unavoidable::unavoidable(began, &e) => {
            said.again(cx);
            Err(crate::unavoidable::beside(began, e, others))
        }
        Err(_) => Ok(Plain::Fails),
    }
}

/// What a call does, in a place that has abilities, whose own row is one that
/// the code around it has yet to work out: that of `answer` in a property
/// given to `Http.Routes.everyRespond`, in `Http.answer (_ => answer ())
/// request` under `State.run`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) enum OuterRows {
    /// It is a plain call, and the row is empty; none was met yet.
    #[default]
    Plain,
    /// The same, and one was met.
    Settled,
    /// It is a step of the place's row, and the row is that one: where the
    /// body is checked again for it (SW-8537).
    Run,
}

/// Whether the call of type `ty`, whose arguments are checked, is run in the
/// place's row and not settled as performing nothing ([`OuterRows`]).
/// `before` is from before its arguments: a row made since is its own.
fn runs_outer_row(cx: &Ctx, ty: &Value, before: &crate::undo::Snapshot) -> Result<bool> {
    // Only while a body is checked that can be checked again.
    if cx.e.decl.outer_rows.get() != OuterRows::Run && cx.e.decl.moved_open.borrow().is_none() {
        return Ok(false);
    }
    let unknown = match comp_parts(cx, ty)? {
        Some((row, _)) if unknown_bare(cx, &row)? => match &row.tail {
            Some(tail) => unknown_id(cx, tail)?,
            None => None,
        },
        _ => None,
    };
    let Some(unknown) = unknown else {
        return Ok(false);
    };
    let solved = before.solved_since(cx);
    let rows: Vec<Value> = (cx.e.attempt.row_births.borrow().iter())
        .filter(|b| b.unknown < before.metas())
        .filter(|b| b.unknown == unknown || solved.contains(&b.unknown))
        .map(|b| b.row.clone())
        .collect();
    for row in rows {
        if unknown_id(cx, &row)? != Some(unknown) {
            continue;
        }
        if cx.e.decl.outer_rows.get() == OuterRows::Run {
            return Ok(true);
        }
        cx.e.decl.outer_rows.set(OuterRows::Settled);
        break;
    }
    Ok(false)
}

/// Whether `expr`, which [`may_perform`], performs nothing once elaborated
/// as plain calls ([`plain_value_in_any_row`]), with everything undone: then
/// it's elaborated where it stands as a pure expression is.
fn performs_nothing(cx: &mut Ctx, expr: &Expr) -> Result<bool> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let found = plain_value_in_any_row(cx, expr, None);
    snapshot.restore(cx);
    Ok(found?.is_some())
}

/// `runPure c`, for a computation `c` in the empty row, which is run where
/// it stands; `None` in any other row. A computation there can't perform
/// anything (an ability outside the row is refused when a call is lifted
/// into it, and `runPure`'s `Call` case is absurd), so running it in place
/// means what sequencing it with `bind` does, and what's built from its
/// result is an ordinary value: an equation about a handler's result is an
/// equation (docs/proposals/abilities.md, "Effectful calls at the empty
/// row").
fn in_place(cx: &Ctx, row: &Row, c: &Term, ty: &Value) -> Result<Option<Term>> {
    if !row.is_empty() {
        return Ok(None);
    }
    // A plain value made a computation (a call of an effect-polymorphic
    // function at the empty row, which computes to its result, perhaps under
    // the `let`s of calls that ran in place before it): the value. Its type
    // may be a proposition (`Eq.cong Succ (lemma (List.map f xs))`), which no
    // `Comp` can hold.
    if let Some(value) = done_value(cx, c)? {
        return Ok(Some(value));
    }
    Ok(Some(call(
        cx,
        Builtin::RunPure,
        std::slice::from_ref(ty),
        vec![c.clone()],
    )?))
}

/// An application or variable that performs operations, as a computation
/// in `row`, with its result type. Its type is noted for hover, as
/// [`crate::check::infer`] does for the other expressions: without it, the
/// smallest expression found around a statement that performs is the
/// whole block.
pub fn comp_call(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let (term, ty) = comp_call_inner(cx, expr, row, expected)?;
    cx.e.note_expr(cx, expr.span(), &ty, false);
    Ok((term, ty))
}

/// [`comp_call`] without the note. The parts of nested calls stand on its
/// frame, so each kind but an application is a function of its own (SW-9235).
fn comp_call_inner(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    if let Expr::Pipe(..) = expr {
        return comp_pipe(cx, expr, row, expected);
    }
    // `o.orAbort` with no arguments is a call that performs, not a field of
    // an effectful receiver: elaborated as calls are (SW-217).
    let performing_field = match expr {
        Expr::Field(recv, field, _) => dot_performs(cx, recv, field, &[], 0)?,
        _ => false,
    };
    if !performing_field {
        if let Expr::Binary(..)
        | Expr::Neg(..)
        | Expr::List(..)
        | Expr::Tuple(..)
        | Expr::Ann(..)
        | Expr::Record { .. }
        | Expr::CtorFields { .. }
        | Expr::Field(..) = expr
        {
            return comp_literal(cx, expr, row, expected);
        }
        if let Some(found) = comp_ctor(cx, expr, row, expected)? {
            return Ok(found);
        }
    }
    comp_app(cx, expr, row, expected).map(|(term, ty, _)| (term, ty))
}

/// [`pipe_call`] of the pipe `expr`.
#[inline(never)]
fn comp_pipe(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let Expr::Pipe(value, f) = expr else {
        unreachable!("called on a pipe")
    };
    in_places(cx, |cx, places| {
        pipe_call(cx, expr.span(), value, f, row, expected, places)
    })
}

/// [`comp_compound`] with its places.
#[inline(never)]
fn comp_literal(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    in_places(cx, |cx, places| match expr {
        Expr::Field(..) => comp_field(cx, expr, row, expected, places),
        _ => comp_compound(cx, expr, row, expected, places),
    })
}

/// [`comp_ctor_app`] with its places.
#[inline(never)]
fn comp_ctor(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<Option<(Term, Value)>> {
    in_places(cx, |cx, places| {
        comp_ctor_app(cx, expr, row, expected, places)
    })
}

/// A constructor given all its explicit fields positionally, where a field
/// performs operations (`Cons (f x) (List.map xs f)` in a computation): the
/// fields run first, left to right, and the constructor is built from their
/// results, as `[f x, ..List.map xs f]` and a record literal are, so the term
/// is the constructor itself rather than a lambda applied to the results.
/// `None` for any other call.
fn comp_ctor_app(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
    places: &mut Places,
) -> Result<Option<(Term, Value)>> {
    let mut args: Vec<&Expr> = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(a);
        head = f;
    }
    args.reverse();
    let Expr::Var(name) = head else {
        return Ok(None);
    };
    let HeadType::Ctor(d, c) = head_type(cx, name) else {
        return Ok(None);
    };
    // The data type's parameters come from the expected type, so that
    // `Some (len() < 3)` at `Option Bool` sees a `Bool` field.
    let params = match expected {
        Some(t) => match force(&cx.g(), t.clone())? {
            Value::Data(d2, args) if d2 == d => Some(args),
            _ => None,
        },
        None => None,
    };
    let slots = ctor_slots(cx, d, c, params.as_deref())?;
    if args.iter().any(|a| matches!(a, Expr::NamedArg(..)))
        || slots.iter().filter(|s| s.explicit).count() != args.len()
    {
        return Ok(None);
    }
    let passed = passed_args(cx, head, &args, 0)?;
    let mut bound = Vec::new();
    let mut pure = head.clone();
    let explicit: Vec<&ParamSlot> = slots.iter().filter(|s| s.explicit).collect();
    for ((arg, &passed), slot) in args.iter().zip(&passed).zip(explicit) {
        let arg = if passed {
            (*arg).clone()
        } else {
            run_argument(cx, arg, Some(&slot.ty), row, &mut bound, places)?
        };
        pure = Expr::App(Box::new(pure), Box::new(arg));
    }
    places.parts_done = true;
    let (term, ty) = match expected {
        _ if bound.is_empty() && row.is_empty() && unsure_at(cx, &pure, expected)? => {
            left_unrun(cx, &pure, expected)?
        }
        Some(t) => (check(cx, &pure, t)?, t.clone()),
        None => {
            let (term, ty) = infer(cx, &pure)?;
            insert(cx, term, ty)?
        }
    };
    let result = done(cx, row, &ty, term)?;
    Ok(Some((wrap(cx, row, bound, result, &ty)?, ty)))
}

/// An application or variable that performs operations (not a pipe or a
/// compound), as a computation in `row`, with its result type, and that
/// type as written when the final call is a pure one whose written result
/// type is known (for a `let`'s dot notation, docs/proposals/let.md §7).
fn comp_app(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<(Term, Value, Option<crate::dot::Written>)> {
    // The call's own span, not the enclosing `let` block's, so an error
    // about the call (a recursive call's `decreasing` proof, an ability not
    // in the row, an escaping type) underlines the call.
    let saved = std::mem::replace(&mut cx.span, expr.span());
    let mark = cx.mark();
    let apply = |cx: &mut Ctx, call: &Expr| {
        in_places(cx, |cx, places| {
            comp_app_at(cx, call, row, expected, places)
        })
    };
    let result = match apply(cx, expr) {
        Err(e) if crate::left_out::may_explain(expr) => {
            Err(crate::left_out::explained(cx, (expr, mark), e, apply))
        }
        result => result,
    };
    cx.span = saved;
    result
}

fn comp_app_at(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
    places: &mut Places,
) -> Result<(Term, Value, Option<crate::dot::Written>)> {
    if let Some((term, ty)) = operation_call(cx, expr, row)? {
        return Ok((term, ty, None));
    }
    let base = cx.level();
    // Nested calls stand on this frame, whether in the receiver or in an
    // argument, so what it keeps is on the heap, and each part of the work is
    // a function of its own (SW-9235).
    let mut parts = AppParts::of(cx, expr)?;
    run_head(cx, &mut parts, row, places)?;
    run_arguments(cx, expr, &mut parts, row, places)?;
    places.parts_done = true;
    let callee = infer_callee(cx, &mut parts, expected)?;
    let (applied, before) = apply_parts(cx, &mut parts, callee, row, expected)?;
    finish_call(cx, applied, (parts, before), row, expected, base)
}

/// `expr` as its head and its arguments.
fn spine(expr: &Expr) -> (&Expr, Vec<&Expr>) {
    let mut args: Vec<&Expr> = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(a);
        head = f;
    }
    args.reverse();
    (head, args)
}

/// For a call whose head is a call of fewer arguments in brackets, `(compose
/// double) parse t`: the head and arguments of the two as one call, as a call
/// that performs nothing is read ([`crate::check::spine`]). Alone, `compose
/// double` is finished before `parse` is seen, with `double`'s empty row for
/// the one that both share. Not where the brackets mean something: they finish
/// a call that leaves defaults out, or what is in them performs. Only in the
/// declaration's last check ([`crate::last_check`]), so what is accepted
/// without keeps its term.
#[inline(never)]
fn spine_through_brackets<'a>(
    cx: &Ctx,
    expr: &'a Expr,
) -> Result<Option<(&'a Expr, Vec<&'a Expr>)>> {
    let (mut head, mut args) = spine(expr);
    let mut call = expr;
    while let Expr::Bracketed(..) = head {
        let mut inner = head;
        while let Expr::Bracketed(e, _) = inner {
            inner = e;
        }
        if !matches!(inner, Expr::App(..))
            || crate::check::finished_call(cx, call)?.is_some()
            || runs_in_brackets(cx, head)?.is_some()
        {
            return Ok(None);
        }
        let (first, mut before) = spine(inner);
        before.append(&mut args);
        (head, args, call) = (first, before, inner);
    }
    let one_call = match head {
        Expr::Var(name) => !matches!(head_type(cx, name), HeadType::Op),
        Expr::Field(..) => true,
        _ => false,
    };
    if !one_call || std::ptr::eq(call, expr) {
        return Ok(None);
    }
    let last_check = &cx.e.decl.last_check;
    if !last_check.arguments_first() {
        last_check.note_lambda(expr.span());
        return Ok(None);
    }
    Ok(Some((head, args)))
}

/// `expr`, if it is a call of an ability's operation by its name.
#[inline(never)]
fn operation_call(cx: &mut Ctx, expr: &Expr, row: &Row) -> Result<Option<(Term, Value)>> {
    let (head, args) = spine(expr);
    if let Expr::Var(name) = head
        && cx.lookup(&name.text).is_none()
        && cx.local(&name.text)?.is_none()
        && let Some((Global::Op(a, i), _)) = cx.e.named(&name.text).copied()
    {
        cx.e.note_name(name);
        return op_call(cx, name, a, i, &args, row)
            .map(Some)
            .map_err(|e| hidden_by_operation(cx, name, &args, e));
    }
    Ok(None)
}

/// A call as [`comp_app_at`] elaborates it.
struct AppParts<'a> {
    /// The head; once it has run ([`run_head`]), what is used in its place.
    head: Cow<'a, Expr>,
    args: Vec<&'a Expr>,
    /// Which arguments go to parameters of computation type: they are passed,
    /// not run (stage 0 of docs/proposals/effect-polymorphism.md).
    passed: Vec<bool>,
    param_types: Vec<Option<Value>>,
    /// The variables that the head, then the effectful arguments, run into
    /// first, left to right.
    bound: Vec<Bound>,
    /// What is used in the arguments' places. Emptied of those that the
    /// callee is already applied to ([`infer_callee`]).
    owned: Vec<Expr>,
}

impl<'a> AppParts<'a> {
    #[inline(never)]
    fn of(cx: &mut Ctx, expr: &'a Expr) -> Result<Box<AppParts<'a>>> {
        let (head, args) = match spine_through_brackets(cx, expr)? {
            Some(whole) => whole,
            None => spine(expr),
        };
        // `C.f`, one name that is a method called on `C`, is elaborated as the
        // dot call it is.
        let head = match head {
            Expr::Var(name) if let Some((recv, field)) = crate::dot::method_name(cx, name) => {
                Cow::Owned(Expr::Field(Box::new(recv), field, NodeId::fresh()))
            }
            _ => Cow::Borrowed(head),
        };
        let passed = passed_args(cx, &head, &args, 0)?;
        let param_types = call_param_types(cx, &head, &args, 0)?.unwrap_or_default();
        Ok(Box::new(AppParts {
            head,
            args,
            passed,
            param_types,
            bound: Vec::new(),
            owned: Vec::new(),
        }))
    }
}

/// Runs what the head of a call performs.
#[inline(never)]
fn run_head(cx: &mut Ctx, parts: &mut AppParts, row: &Row, places: &mut Places) -> Result<()> {
    let bound = &mut parts.bound;
    let ran = match &*parts.head {
        Expr::Var(_) => return Ok(()),
        // Dot notation: the receiver runs first, then the arguments as
        // written, whatever their places in the call (§4.8.2).
        Expr::Field(recv, field, _) if receiver_passed(cx, recv, field)? => return Ok(()),
        Expr::Field(recv, field, _) => {
            let recv = Box::new(run_operand(cx, recv, row, bound, places)?);
            Expr::Field(recv, field.clone(), NodeId::fresh())
        }
        other => run_computed_head(cx, other, row, bound)?,
    };
    parts.head = Cow::Owned(ran);
    Ok(())
}

/// [`run_head`] of a head that is neither a name nor a dot call.
#[inline(never)]
fn run_computed_head(cx: &mut Ctx, head: &Expr, row: &Row, bound: &mut Vec<Bound>) -> Result<Expr> {
    match runs_in_brackets(cx, head)? {
        Some(call) if !performs_nothing(cx, call)? => {
            let name = format!("%{}", cx.level());
            let (c, ty) = comp_infer(cx, call, row)?;
            bound.push(hold(cx, row, &name, c, ty)?);
            Ok(Expr::Var(AstName {
                text: name,
                span: call.span(),
            }))
        }
        _ => run_first(cx, head, row, bound),
    }
}

/// Runs what the arguments of the call `expr` perform.
#[inline(never)]
fn run_arguments(
    cx: &mut Ctx,
    expr: &Expr,
    parts: &mut AppParts,
    row: &Row,
    places: &mut Places,
) -> Result<()> {
    // `!p` for a proposition `p` that performs operations (`x !in xs.map
    // f` in an effect-polymorphic callback): `p` runs as a `Bool`, decided,
    // not as the proposition itself (SW-573).
    if let Some(crate::logic::Logic::Not(operand, _)) = crate::logic::classify(cx, expr)
        && is_proposition(operand)
    {
        let bool_ty = Value::Data(data(cx, Builtin::Bool)?, Vec::new().into());
        let c = comp_check(cx, operand, row, &bool_ty)?;
        let name = format!("%{}", cx.level());
        parts.bound.push(hold(cx, row, &name, c, bool_ty)?);
        parts.owned.push(Expr::Var(AstName {
            text: name,
            span: operand.span(),
        }));
    }
    // A computed function's type isn't asked for: an argument of it is
    // inferred.
    let computed = !matches!(&*parts.head, Expr::Var(_) | Expr::Field(..));
    if computed && cx.e.decl.both_branches.looking() {
        parts.param_types = computed_param_types(cx, &parts.head, &parts.args);
    }
    for i in parts.owned.len()..parts.args.len().min(parts.passed.len()) {
        let arg = parts.args[i];
        if parts.passed[i] {
            parts.owned.push(arg.clone());
            continue;
        }
        let param = parts.param_types.get(i).and_then(Option::as_ref);
        let bound = &mut parts.bound;
        let by_another = cx.e.decl.both_branches.times_by_another();
        let ran = match arg {
            Expr::NamedArg(name, value, span, bracket) => {
                run_argument(cx, value, param, row, bound, places)
                    .map(|run| Expr::NamedArg(name.clone(), Box::new(run), *span, *bracket))
            }
            other => run_argument(cx, other, param, row, bound, places),
        };
        if let Err(e) = &ran
            && computed
        {
            crate::both_branches::note_untyped(cx, arg_value(arg), by_another, e);
        }
        let ran = ran.map_err(|e| thunk_hint(cx, arg_value(arg), param, e))?;
        parts.owned.push(ran);
    }
    Ok(())
}

/// What the call applies, with its type: its head, or the call by dot
/// notation, which is elaborated whole. The arguments it takes are taken out
/// of `parts.owned`.
///
/// The head is then applied one argument at a time: when a partial application
/// is already a computation (`k s s` with `k : s -> {e} (s -> {e} …)`), it is
/// run and its result applied to the rest.
#[inline(never)]
fn infer_callee(
    cx: &mut Ctx,
    parts: &mut AppParts,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let AppParts { head, owned, .. } = parts;
    match &**head {
        head @ Expr::Var(_) => named_callee(cx, head),
        // One that performs before its last argument is applied as its prefix
        // form is, a stage at a time.
        Expr::Field(recv, field, id) if stage_inside(cx, recv, field, owned)? => {
            staged_dot_callee(cx, (recv, field, id), owned)
        }
        // A call by dot notation is elaborated whole, receiver first.
        Expr::Field(recv, field, id) => {
            let call = dot_callee(cx, (recv, field, id), owned, expected)?;
            owned.clear();
            Ok(call)
        }
        other => computed_callee(cx, other, owned),
    }
}

/// [`infer_callee`] of a name.
#[inline(never)]
fn named_callee(cx: &mut Ctx, head: &Expr) -> Result<(Term, Value)> {
    infer_head(cx, head)
}

/// [`infer_callee`] of a dot call that performs before its last argument.
#[inline(never)]
fn staged_dot_callee(
    cx: &mut Ctx,
    (recv, field, id): (&Expr, &AstName, &NodeId),
    owned: &mut Vec<Expr>,
) -> Result<(Term, Value)> {
    let prefix = {
        let args = crate::check::args_of(owned);
        crate::dot::prefix_form(cx, recv, field, id, &args)?
    };
    match prefix {
        Some((prefix, _)) => {
            owned.insert(0, recv.clone());
            Ok(prefix)
        }
        None => {
            let args = crate::check::args_of(owned);
            let call = crate::dot::infer_dot(cx, recv, field, &args)?;
            owned.clear();
            Ok(call)
        }
    }
}

/// [`infer_callee`] of any other dot call.
#[inline(never)]
fn dot_callee(
    cx: &mut Ctx,
    (recv, field, id): (&Expr, &AstName, &NodeId),
    owned: &[Expr],
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let args = crate::check::args_of(owned);
    // Its value type compared with the one expected first, as for a call in
    // prefix form (`xs.map (Cons { … })` at `List (List Hit)`), where the
    // prefix form stands for it.
    if let Some(t) = expected
        && let Some(prefix) = crate::dot::boxed_prefix_form(cx, recv, field, id, &args)?
        && let Some(call) = crate::check::propagate_comp(cx, &prefix.0, &prefix.1, t)?
    {
        return Ok(call);
    }
    dot_callee_alone(cx, (recv, field, id), &args)
}

/// [`dot_callee`] with nothing expected of it.
#[inline(never)]
fn dot_callee_alone(
    cx: &mut Ctx,
    (recv, field, id): (&Expr, &AstName, &NodeId),
    args: &[Arg],
) -> Result<(Term, Value)> {
    // A recursive call of a definition with `decreasing` is its stand-in's
    // call, as in prefix form.
    if cx.e.decl.decreasing.borrow().is_some()
        && let Some((prefix, full)) = crate::dot::prefix_form(cx, recv, field, id, args)?
        && matches!(prefix.0, Term::Var(_))
    {
        return crate::check::apply_args(cx, prefix, &full);
    }
    crate::dot::infer_dot(cx, recv, field, args)
}

/// [`infer_callee`] of a head that is neither a name nor a dot call.
#[inline(never)]
fn computed_callee(cx: &mut Ctx, head: &Expr, owned: &mut Vec<Expr>) -> Result<(Term, Value)> {
    let args = crate::check::args_of(owned);
    match crate::check::performing_lambda(cx, head, &args)? {
        Some((call, taken)) => {
            owned.drain(..taken);
            Ok(call)
        }
        None => infer(cx, head),
    }
}

/// The call `callee` applied to the arguments left, and the state from before
/// they were checked.
#[inline(never)]
fn apply_parts(
    cx: &mut Ctx,
    parts: &mut AppParts,
    callee: (Term, Value),
    row: &Row,
    expected: Option<&Value>,
) -> Result<((Term, Value), Box<crate::undo::Snapshot>)> {
    // Named arguments go to their parameters' places, now that what they
    // compute is in variables: they ran in written order, and the stages
    // run in parameter order (docs/proposals/named-arguments.md §4.5 R1,
    // R2). From the first parameter left out on, the call is a function of
    // the missing ones (R3).
    let written = crate::check::args_of(&parts.owned);
    let callee_ty = callee.1.clone();
    let planned = plan_call(cx, &callee.0, &callee.1, &written)?;
    let before = crate::undo::Snapshot::boxed(cx);
    let bound = &mut parts.bound;
    match apply_planned(cx, &parts.head, bound, callee, planned, row, expected) {
        Ok(applied) => Ok((applied, before)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) => Err(application_failed(cx, parts, &callee_ty, before, e, row)?),
    }
}

/// The error of the call `parts`, whose application to its arguments failed
/// with `e`.
#[allow(clippy::boxed_local)]
#[cold]
#[inline(never)]
fn application_failed(
    cx: &mut Ctx,
    parts: &AppParts,
    callee_ty: &Value,
    before: Box<crate::undo::Snapshot>,
    e: Diagnostic,
    row: &Row,
) -> Result<Diagnostic> {
    let e = passed_not_allowed(cx, e, &parts.args, &parts.passed, &parts.param_types, row)?;
    let e = refused_lambda::beside_the_handled(cx, e, &parts.head, &parts.args)?;
    // A positional call too: its computations also run first, so the
    // same diagnosis applies (§4.5 R5, last paragraph).
    if parts.bound.is_empty() {
        return Ok(e);
    }
    before.restore(cx);
    let written = crate::check::args_of(&parts.owned);
    let order = effect_order(cx, callee_ty, &written, &parts.owned)?;
    Ok(order.unwrap_or(e))
}

/// `callee` applied to the arguments `planned` ([`plan_call`]), in the call
/// whose head is `head`.
#[inline(never)]
fn apply_planned<'a>(
    cx: &mut Ctx,
    head: &Expr,
    bound: &mut Vec<Bound>,
    mut callee: (Term, Value),
    mut planned: PlannedCall<'a>,
    row: &Row,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let rest = loop {
        let (given, rest, later) = planned;
        // The value type the call returns is compared with the expected
        // one before the arguments are checked, as a pure call's is
        // (SW-223).
        if rest.is_empty() && later.is_none() {
            if let Some(applied) = crate::check::propagate_row(cx, &callee, &given, expected, row)?
            {
                return Ok(applied);
            }
            if let Some(t) = expected
                && let Some(applied) = crate::check::propagate_comp(cx, &callee, &given, t)?
            {
                return Ok(applied);
            }
        }
        callee = if given.len() > 1 && no_stage_before_last(cx, &callee.1, &given)? {
            // Applied together, as a pure call's arguments are, so a
            // lambda whose parameter type a later argument fixes is
            // checked after it: `List.map (e => e.value) xs`.
            crate::check::apply_args(cx, callee, &given)?
        } else {
            apply_in_stages(cx, head, bound, callee, &given, row)?
        };
        // Names behind a type that computes once these arguments are
        // given: the rest is matched against the call so far.
        match later {
            Some(later) => planned = plan_call(cx, &callee.0, &callee.1, &later)?,
            None => break rest,
        }
    };
    if rest.is_empty() {
        return Ok(callee);
    }
    // The stages before the first parameter left out run now, once;
    // those after it run inside the function the call makes, each time
    // it's called (R3, `named::apply_slots`).
    let (term, ty) = callee;
    let callee = run_stage(cx, row, bound, head.span(), term, ty)?;
    crate::named::apply_slots(cx, callee, &rest)
}

/// `callee` applied to `given` one argument at a time, each stage run before
/// the next argument.
#[inline(never)]
fn apply_in_stages(
    cx: &mut Ctx,
    head: &Expr,
    bound: &mut Vec<Bound>,
    (mut term, mut ty): (Term, Value),
    given: &[Arg],
    row: &Row,
) -> Result<(Term, Value)> {
    for (i, arg) in given.iter().enumerate() {
        // An implicit or `auto` argument by name goes to a parameter before
        // the computation, unless the call so far already is one: running the
        // stage first would fill it (`f x [decreasing := p]` in a function
        // with an ability, SW-6202).
        let before_comp = matches!(arg, Arg::Named(..)) && comp_parts(cx, &ty)?.is_none();
        if !before_comp {
            (term, ty) = run_stage(cx, row, bound, head.span(), term, ty)?;
        }
        let callee_ty = ty.clone();
        (term, ty) = crate::check::apply_args(cx, (term, ty), std::slice::from_ref(arg))
            .map_err(|e| unit_call_hint(cx, head, &callee_ty, given, i, e))?;
    }
    Ok((term, ty))
}

/// The call of [`comp_app_at`], once applied, as a computation in `row`.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn finish_call(
    cx: &mut Ctx,
    (term, ty): (Term, Value),
    (parts, before): (Box<AppParts>, Box<crate::undo::Snapshot>),
    row: &Row,
    expected: Option<&Value>,
    base: usize,
) -> Result<(Term, Value, Option<crate::dot::Written>)> {
    let bound = parts.bound;
    let (term, ty) = insert(cx, term, ty)?;
    // Every argument is checked and the call's row is still unknown: none of
    // them performs anything (a pure callback to `List.foldLeft`), so in a
    // row with abilities the call is a plain one, not a step of that row.
    // Left unknown, lifting the call into `row` would make it that row's
    // (SW-1564). A row the result's type mentions (`{e} (Nat → {e} Nat)`)
    // is left to the expected type.
    let ty =
        if row.labels.is_empty() || row_in_result(cx, &ty)? || runs_outer_row(cx, &ty, &before)? {
            ty
        } else {
            settle_empty(cx, &ty)?;
            cx.eval(&cx.quote_folded(&ty)?)?
        };
    let mut written = None;
    let (result, result_ty) = match comp_parts(cx, &ty)? {
        Some((from, t)) => (lift(cx, term, from, row, &t)?, t),
        None => {
            written = written_outside(cx, &term, base)?;
            (done(cx, row, &ty, term)?, ty)
        }
    };
    // Unknowns in the result type are solved from the expected type before
    // checking it doesn't depend on the variables bound here.
    let result_ty = match expected {
        Some(t) if !cx.unify(&result_ty, t)? => {
            // As where nothing performs, a type the queue has still to settle
            // (`?t 1`, for a local helper's call `h 1` that gives a number
            // literal whose type isn't known yet) is waited for.
            let mismatch = crate::queue::Failure::Mismatch;
            if !crate::queue::compare_waiting(cx, &result_ty, t, mismatch)? {
                crate::row_joins::note(cx, t, &result_ty)?;
                let error = cx.mismatch(t, &result_ty);
                if let Some(first) = bound.first() {
                    cx.reset(first.mark);
                }
                return Err(error);
            }
            // The two are one type once the queue is settled.
            t.clone()
        }
        _ => result_ty,
    };
    let result = wrap(cx, row, bound, result, &result_ty)?;
    Ok((result, result_ty, written))
}

/// An `E-ABILITY` for an argument run on the spot, going to a parameter
/// `() → {E} a` that wants a thunk (`Parse.eachLine input digits.parser`):
/// the note says the argument runs there, and how to pass it instead. Any
/// other error is returned as it is.
fn thunk_hint(cx: &Ctx, arg: &Expr, param: Option<&Value>, e: Diagnostic) -> Diagnostic {
    if e.code != "E-ABILITY" || !matches!(arg, Expr::Var(_) | Expr::Field(..) | Expr::App(..)) {
        return e;
    }
    let Some(param) = param else {
        return e;
    };
    let g = cx.g();
    let Ok(Value::Pi(_, Icit::Explicit, dom, cod, _)) = force(&g, param.clone()) else {
        return e;
    };
    let Ok(dom) = force(&g, (*dom).clone()) else {
        return e;
    };
    let Ok(unit) = data(cx, Builtin::UnitType) else {
        return e;
    };
    if !matches!(dom, Value::Data(d, _) if d == unit) {
        return e;
    }
    let Ok(cod) = cod.apply(&g, cx.fresh_var(&dom)) else {
        return e;
    };
    if !matches!(written_results(cx, &cod), Ok(Some(_))) {
        return e;
    }
    let text = crate::queue::syntax(arg);
    e.with_note(format!(
        "`{text}` runs here; this parameter takes a function of `()`, so to pass it, not run it, write `() => {text}`"
    ))
}

/// Whether `ty`, a computation whose row is an unknown, mentions that
/// unknown in its value type.
fn row_in_result(cx: &Ctx, ty: &Value) -> Result<bool> {
    let Some((row, t)) = comp_parts(cx, ty)? else {
        return Ok(false);
    };
    let Some(tail) = &row.tail else {
        return Ok(false);
    };
    let Some(m) = cx.quote_or_written(tail)?.subterms().find_map(|(t, _)| {
        if let Term::Meta(m) = t {
            Some(*m)
        } else {
            None
        }
    }) else {
        return Ok(false);
    };
    Ok(cx
        .quote_or_written(&t)?
        .subterms()
        .any(|(t, _)| matches!(t, Term::Meta(n) if *n == m)))
}

/// The stages of a curried effectful function reached inside the function a
/// named call makes, after a parameter it leaves out
/// (docs/proposals/named-arguments.md §4.5 R3): `f (x := 1) (z := 3)`, with
/// `f: (x: Nat) -> (y: Nat) -> {Log} ((z: Nat) -> Nat)`, is
/// `y => f 1 y` run, then its result applied to `3`. Each stage is run into
/// a variable, in the row of the first; [`Stages::finish`] makes what
/// follows a computation in that row.
pub(crate) struct Stages {
    row: Option<Row>,
    bound: Vec<Bound>,
}

impl Stages {
    pub(crate) fn new() -> Stages {
        Stages {
            row: None,
            bound: Vec::new(),
        }
    }

    /// Whether a stage has run.
    pub(crate) fn ran(&self) -> bool {
        self.row.is_some()
    }

    /// Whether a function of type `ty` given `explicit` more arguments
    /// reaches a stage (or is one now, with `explicit` 0).
    pub(crate) fn ahead(cx: &Ctx, ty: &Value, explicit: usize) -> Result<bool> {
        performs_after(cx, ty.clone(), explicit)
    }

    /// If `term: ty` is a computation (once its implicit arguments are
    /// inserted), runs it: its result is in scope as a variable, returned
    /// with its type. `None` otherwise.
    pub(crate) fn run(
        &mut self,
        cx: &mut Ctx,
        term: Term,
        ty: Value,
    ) -> Result<Option<(Term, Value)>> {
        if !performs_after(cx, ty.clone(), 0)? {
            return Ok(None);
        }
        let (term, ty) = insert(cx, term, ty)?;
        let (from, t) = comp_parts(cx, &ty)?.expect("reached a computation type");
        let row = self.row.get_or_insert_with(|| from.clone()).clone();
        let c = lift(cx, term, from, &row, &t)?;
        let name = format!("%{}", cx.level());
        self.bound.push(hold(cx, &row, &name, c, t.clone())?);
        Ok(Some((Term::Var(0), t)))
    }

    /// `term: ty`, the rest of the function after the stages run: as is if
    /// none was, otherwise the computation running them and then giving it
    /// (or running it, if it's a computation itself), with its type. The
    /// variables [`Stages::run`] bound go out of scope.
    pub(crate) fn finish(self, cx: &mut Ctx, term: Term, ty: Value) -> Result<(Term, Value)> {
        let Some(row) = self.row else {
            return Ok((term, ty));
        };
        let (result, result_ty) = match comp_parts(cx, &ty)? {
            Some((from, t)) => (lift(cx, term, from, &row, &t)?, t),
            None => (done(cx, &row, &ty, term)?, ty),
        };
        let wrapped = wrap(cx, &row, self.bound, result, &result_ty)?;
        Ok((wrapped, comp_type(cx, &row, result_ty)?))
    }
}

/// The arguments to give a call now, the slots of those after the first one
/// left out, and the arguments to match once those before them are given
/// ([`plan_call`]).
type PlannedCall<'a> = (
    Vec<Arg<'a>>,
    Vec<crate::named::Slot<'a>>,
    Option<Vec<Arg<'a>>>,
);

/// The arguments of a call `written` applied to `head`, a function of type
/// `ty`, as [`comp_app`] applies them: those up to the first parameter left
/// out, in parameter order, with the defaults of those it leaves out that
/// have one (docs/proposals/signature-defaults.md §6.1); the slots from
/// there on (`named::plan`); and, for a call whose names are behind a type
/// that computes once the first are given (`named::split`), the rest of the
/// written arguments, to plan against the type of the call so far.
#[allow(clippy::type_complexity)]
fn plan_call<'a>(
    cx: &Ctx,
    head: &Term,
    ty: &Value,
    written: &[crate::check::Arg<'a>],
) -> Result<PlannedCall<'a>> {
    let defaults = crate::defaults::of_head(cx, head);
    if !crate::named::any(written) && defaults.is_none() {
        return Ok((written.to_vec(), Vec::new(), None));
    }
    let mut sig = crate::named::signature(cx, ty)?;
    if let Some(defaults) = defaults {
        sig = sig.with_defaults(defaults);
    }
    if let Some((first, rest)) = crate::named::split(cx, &sig, written)? {
        return Ok((first, Vec::new(), Some(rest)));
    }
    let slots = crate::named::plan(cx, &sig, written, None)?;
    let first = (slots.iter())
        .position(|s| matches!(s, crate::named::Slot::Missing(_)))
        .unwrap_or(slots.len());
    let given = crate::named::positional(&slots[..first]).expect("nothing missing before");
    Ok((given, slots[first..].to_vec(), None))
}

/// A partial application `term: ty` that is already a computation (`k s`
/// with `k : s -> {e} (s -> {e} …)`): run it, into a variable bound for
/// [`wrap`], and continue with its result. Anything else is returned as it
/// is.
/// Whether a function of type `ty` given the explicit arguments `given`
/// reaches no computation before the last of them, so no stage runs between
/// them and they can be applied in one go. Only for positional arguments:
/// [`performs_after`] counts explicit parameters.
fn no_stage_before_last(cx: &Ctx, ty: &Value, given: &[crate::check::Arg]) -> Result<bool> {
    if !given
        .iter()
        .all(|a| matches!(a, crate::check::Arg::Explicit(_)))
    {
        return Ok(false);
    }
    for explicit in 0..given.len() {
        if performs_after(cx, ty.clone(), explicit)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn run_stage(
    cx: &mut Ctx,
    row: &Row,
    bound: &mut Vec<Bound>,
    span: stitchwort_syntax::Span,
    term: Term,
    ty: Value,
) -> Result<(Term, Value)> {
    if !performs_after(cx, ty.clone(), 0)? {
        return Ok((term, ty));
    }
    let (t2, ty2) = insert(cx, term, ty)?;
    let (from, t) = comp_parts(cx, &ty2)?.expect("reached a computation type");
    let c = lift(cx, t2, from, row, &t)?;
    let name = format!("%{}", cx.level());
    bound.push(hold(cx, row, &name, c, t.clone())?);
    let var = Expr::Var(AstName { text: name, span });
    infer_head(cx, &var)
}

/// Why a call that failed can't run its computations where they're
/// written (docs/proposals/named-arguments.md §4.5 R5, D1113): a
/// computation run first (into a variable, `written[i]` in `owned`) whose
/// type isn't settled yet, for a parameter whose type needs a parameter the
/// call leaves out, or one given by a computation written after it.
/// `head_ty` is the function's type; the state is as before the arguments
/// were applied.
fn effect_order(
    cx: &Ctx,
    head_ty: &Value,
    written: &[crate::check::Arg],
    owned: &[Expr],
) -> Result<Option<Diagnostic>> {
    let sig = crate::named::signature(cx, head_ty)?;
    let deps = crate::named::dependencies(cx, head_ty)?;
    let Some(filled) = crate::named::filled_by(cx, &sig, written) else {
        return Ok(None);
    };
    let Some(last) = filled.iter().rposition(Option::is_some) else {
        return Ok(None);
    };
    // The variable a computation was run into, by argument.
    let ran = |w: usize| -> Option<usize> {
        let value = match &owned[w] {
            Expr::NamedArg(_, value, ..) => &**value,
            other => other,
        };
        match value {
            Expr::Var(name) if name.text.starts_with('%') => cx.lookup(&name.text),
            _ => None,
        }
    };
    for (p, by) in filled.iter().enumerate() {
        let Some(w) = *by else { continue };
        let Some(level) = ran(w) else { continue };
        if !unsettled(cx, &cx.types[level])? {
            continue;
        }
        for &q in deps.get(p).map(|d| &d[..]).unwrap_or(&[]) {
            let needed = &sig.params[q].name;
            // What `q` waits for: the computation giving it, or for an
            // implicit parameter (an unknown, which can only be solved with
            // what is in scope when it's made), the one giving a parameter
            // `s` that another parameter's type relates it to (`same: n = k`
            // for `n`).
            let (later, through) = match filled[q] {
                None if q < last && sig.params[q].icit == Icit::Explicit => (None, None),
                Some(w2) if w2 > w && ran(w2).is_some() => (Some(w2), None),
                None if sig.params[q].icit != Icit::Explicit => {
                    let relates = |s: usize| {
                        (deps.iter().enumerate())
                            .any(|(r, d)| r != p && d.contains(&q) && d.contains(&s))
                    };
                    let found = (0..sig.params.len()).find_map(|s| match filled[s] {
                        Some(w2) if s != q && w2 > w && ran(w2).is_some() && relates(s) => {
                            Some((s, w2))
                        }
                        _ => None,
                    });
                    match found {
                        Some((s, w2)) => (Some(w2), Some(s)),
                        None => continue,
                    }
                }
                _ => continue,
            };
            let span = value_span(&owned[w]);
            let mut d = Diagnostic::error(
                "E-EFFECT-ORDER",
                match (later, through) {
                    (Some(_), None) => format!(
                        "this runs first, where it's written, but its type needs `{needed}`, \
                         which comes later"
                    ),
                    (Some(_), Some(s)) => format!(
                        "this runs first, where it's written, but its type needs `{needed}`, \
                         which is found from `{}`, which comes later",
                        sig.params[s].name
                    ),
                    (None, _) => format!(
                        "this runs first, where it's written, but its type needs `{needed}`, \
                         which the call leaves out"
                    ),
                },
            )
            .with_label(span, format!("its type needs `{needed}`"));
            d = match later {
                Some(w2) => {
                    let given = through.map_or(needed, |s| &sig.params[s].name);
                    let pass = match &owned[w2] {
                        Expr::NamedArg(..) => format!("`({given} := {given})`"),
                        _ => format!("`{given}` in its place"),
                    };
                    d.with_label(
                        value_span(&owned[w2]),
                        format!("`{given}` is computed here, after it"),
                    )
                    .with_note(format!(
                        "run them in the order you need, then call: `let {given} := …` first, \
                         then pass {pass}"
                    ))
                }
                None => d.with_note(format!(
                    "give `{needed}` too: a computation in a call runs once, where it's \
                     written, so it can't wait for a parameter of the function the call makes"
                )),
            };
            return Ok(Some(d));
        }
    }
    Ok(None)
}

/// Where an argument's value is written: `e` in `(x := e)`.
fn value_span(arg: &Expr) -> stitchwort_syntax::Span {
    match arg {
        Expr::NamedArg(_, value, ..) => value.span(),
        other => other.span(),
    }
}

/// Whether `ty` mentions an unknown nothing has solved.
fn unsettled(cx: &Ctx, ty: &Value) -> Result<bool> {
    let term = cx.quote_or_written(ty)?;
    let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
    Ok(term.subterms().any(|(t, _)| match t {
        Term::Meta(m) => cx.g().meta_solution(*m).is_none(),
        _ => false,
    }))
}

/// `term`'s type as written (`dot::written_of`), unless it depends on a
/// variable bound at `base` or later (the results of operations run first,
/// which are gone once the call is wrapped).
fn written_outside(cx: &Ctx, term: &Term, base: usize) -> Result<Option<crate::dot::Written>> {
    let Some(written) = crate::dot::written_of(cx, term)? else {
        return Ok(None);
    };
    let crate::dot::Written::With(ty, env) = &written else {
        return Ok(None);
    };
    let inner = cx.level() - base;
    // Only the values the written type refers to matter.
    for (ix, v) in env.iter().rev().enumerate() {
        if !ty.mentions(ix) {
            continue;
        }
        let quoted = cx.quote_or_written(v)?;
        if (0..inner).any(|i| quoted.mentions(i)) {
            return Ok(None);
        }
    }
    Ok(Some(written))
}

/// `value |> f` that performs operations: `value` runs first, then the call
/// (docs/syntax.md). A lambda on the right is a `let`: `x |> y => body`
/// runs `x`, then `body` with `y` bound to its result.
fn pipe_call(
    cx: &mut Ctx,
    at: stitchwort_syntax::Span,
    value: &Expr,
    f: &Expr,
    row: &Row,
    expected: Option<&Value>,
    places: &mut Places,
) -> Result<(Term, Value)> {
    let mut bound = Vec::new();
    let began = crate::pipe::Began::now(cx);
    let value = if piped_passed(cx, f)? {
        value.clone()
    } else if matches!(f, Expr::Lam(..) | Expr::TypedLam(..)) || !unsure(cx, value)? {
        run_first(cx, value, row, &mut bound)?
    } else {
        // An argument of the call.
        let param = piped_param_type(cx, f)?;
        run_argument(cx, value, param.as_ref(), row, &mut bound, places)?
    };
    places.parts_done = true;
    let (result, ty) = match f {
        Expr::Lam(names, body, span) if names.len() == 1 => {
            let as_let = Expr::Let {
                name: names[0].clone(),
                ty: None,
                value: Box::new(value),
                body: body.clone(),
                span: *span,
            };
            cx.pipe_began = Some(began);
            let result = pipe_let(cx, &as_let, row, expected);
            cx.pipe_began = None;
            result?
        }
        Expr::TypedLam(name, Mode::Explicit, ty, body, span) => {
            let as_let = Expr::Let {
                name: name.clone(),
                ty: Some(ty.clone()),
                value: Box::new(value),
                body: body.clone(),
                span: *span,
            };
            pipe_let(cx, &as_let, row, expected)?
        }
        _ => {
            let pipe = Expr::Pipe(Box::new(value.clone()), Box::new(f.clone()));
            if to_run_for_value(cx, &pipe)? {
                // The call performs operations: `f value …`, with `value`
                // already run.
                let call = crate::pipe::as_call(value, f);
                let found = comp_call(cx, &call, row, None)?;
                if let (Term::Def(id), _) = found.0.spine() {
                    cx.e.note_operator(at, *id);
                }
                found
            } else {
                let (term, ty) = infer(cx, &pipe)?;
                let (term, ty) = insert(cx, term, ty)?;
                (done(cx, row, &ty, term)?, ty)
            }
        }
    };
    if let Some(t) = expected
        && !cx.unify(&ty, t)?
    {
        let error = cx.mismatch(t, &ty);
        if let Some(first) = bound.first() {
            cx.reset(first.mark);
        }
        return Err(error);
    }
    let result = wrap(cx, row, bound, result, &ty)?;
    Ok((result, ty))
}

/// The `let` a pipe into a lambda is, as a computation in `row`, with its
/// result type. Where a `Bool` is expected (a condition) it is checked
/// against that, so that an arm such as `n < 3` is the `Bool` test, as in a
/// condition that performs nothing; inferred, it would be a proposition.
/// Any other type is compared once inferred, as [`crate::pipe`]'s is.
#[inline(never)]
fn pipe_let(
    cx: &mut Ctx,
    as_let: &Expr,
    row: &Row,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    match expected {
        Some(t) if is_bool(cx, t)? => Ok((comp_check(cx, as_let, row, t)?, t.clone())),
        _ => comp_infer(cx, as_let, row),
    }
}

/// `value |> match | …` where only the arms say what type `value`, a `term`
/// of type `ty`, has ([`crate::pipe::only_arms_say`]): `body`, the `match`,
/// is checked with `name` a variable of that type, as in a definition that
/// performs nothing, where the pipe applies a lambda (`pipe.rs`). Matching a
/// variable reads the arms at once; matching a transparent `let`'s value, as
/// [`sequence`] would bind it, waits for the type first.
#[inline(never)]
fn arms_first(
    cx: &mut Ctx,
    row: &Row,
    t: &Value,
    name: &AstName,
    (term, ty): (Term, Value),
    body: &Expr,
    as_written: bool,
) -> Result<Term> {
    cx.e.note_let_binder(cx, name, &ty);
    let ty_term = cx.quote_folded(&ty)?;
    let mark = cx.mark();
    cx.bind(&name.text, ty);
    let result = comp_check_in(cx, body, row, t, as_written);
    cx.reset(mark);
    Ok(Term::let_(
        name.text.as_str().into(),
        ty_term,
        term,
        result?,
    ))
}

/// Runs `e` first if it performs operations, binding its result to a fresh
/// variable, and returns what to use in its place.
fn run_first(cx: &mut Ctx, e: &Expr, row: &Row, bound: &mut Vec<Bound>) -> Result<Expr> {
    if !may_perform(cx, e)? {
        return Ok(e.clone());
    }
    let name = format!("%{}", cx.level());
    match plain_value(cx, e, row, None)? {
        Some(found) => hold_plain(cx, found, &name, bound)?,
        None => run_and_hold(cx, e, row, &name, bound)?,
    }
    Ok(Expr::Var(AstName {
        text: name,
        span: e.span(),
    }))
}

/// [`hold_value`], among those `bound`.
#[inline(never)]
fn hold_plain(
    cx: &mut Ctx,
    (value, ty): (Term, Value),
    name: &str,
    bound: &mut Vec<Bound>,
) -> Result<()> {
    bound.push(hold_value(cx, name, value, ty)?);
    Ok(())
}

/// Runs `e`, which performs, with its result in scope as `name`.
#[inline(never)]
fn run_and_hold(
    cx: &mut Ctx,
    e: &Expr,
    row: &Row,
    name: &str,
    bound: &mut Vec<Bound>,
) -> Result<()> {
    let (c, ty) = comp_infer(cx, e, row)?;
    hold_run(cx, row, name, (c, ty), bound)
}

/// [`hold`], among those `bound`.
#[inline(never)]
fn hold_run(
    cx: &mut Ctx,
    row: &Row,
    name: &str,
    (c, ty): (Term, Value),
    bound: &mut Vec<Bound>,
) -> Result<()> {
    bound.push(hold(cx, row, name, c, ty)?);
    Ok(())
}

/// The places of a call, a constructor or a literal that take a value of any
/// type, as far as is known before it is elaborated, where a call that can't
/// be judged ([`unsure`]) turns out a computation.
///
/// Such a call is run if the place turns out to need a value (`1`'s other
/// item in `[1, f x]`), and otherwise stays as written. To find out, the whole
/// is elaborated once with a value of an unknown type in each such place, and
/// undone ([`in_places`]): only what is around a place then says what it
/// takes, and never what is in another one.
struct Places {
    /// The context's level before any part is run, when the parameters' types
    /// are read ([`mentions_slot_variables`]).
    level: usize,
    /// While asking, the types of the values standing in, in order.
    asking: Option<Vec<Value>>,
    /// Then, whether each place needs a value.
    needs_value: std::vec::IntoIter<bool>,
    /// Whether the parts of a literal inside the whole (`[f x]` in
    /// `[[1], [f x]]`) are places of the whole too, where that literal as
    /// written holds a computation.
    nested: bool,
    /// Whether such a literal was left as written, not being `nested`.
    held: bool,
    /// Whether every part is elaborated, and the whole is being. An error
    /// before that is a part's own, which no other way of the whole avoids.
    parts_done: bool,
}

impl Places {
    fn asking(level: usize, nested: bool) -> Self {
        Places {
            level,
            asking: Some(Vec::new()),
            needs_value: Vec::new().into_iter(),
            nested,
            held: false,
            parts_done: false,
        }
    }
}

/// Elaborates `whole`, whose parts are given to [`run_argument`] with the
/// [`Places`] given to it.
///
/// A literal among them is one place at first, and one that fits by itself
/// stays as written with the computations in it: `[f x]` in `[[f x]].length`.
/// If the whole is then refused, it is elaborated again with that literal's
/// parts as places of their own, and a call in it runs if what is around the
/// literal, or beside it in the literal, needs a value there: `[[1], [f x]]`,
/// `[f x] == xs`, and `[f x, n].length`, where `n` is refused as a computation
/// ([`value_beside_unrun`]).
///
/// So with a place of which only a field is wanted: `into (f x) (v => v.take
/// 1)`, whose `v` could be the computation, run where its field is wanted, if
/// the parameter took a function that performs. It takes a plain one, so the
/// whole is refused, and is elaborated again with `f x` run before the call
/// (SW-8779).
fn in_places<T>(cx: &mut Ctx, whole: impl Fn(&mut Ctx, &mut Places) -> Result<T>) -> Result<T> {
    // Nothing is taken to perform by a call that can't be judged, so there is
    // nothing to ask.
    if cx.e.decl.further.check() == crate::further::Check::First {
        return whole(cx, &mut Places::asking(cx.level(), false));
    }
    in_places_asked(cx, &whole)
}

/// [`in_places`] where a call may be one that can't be judged. Out of line:
/// nested calls stand on [`in_places`]' frame.
#[inline(never)]
fn in_places_asked<T>(
    cx: &mut Ctx,
    whole: &impl Fn(&mut Ctx, &mut Places) -> Result<T>,
) -> Result<T> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let began = crate::unavoidable::Began::now(cx);
    let queued = crate::queue::queued(cx);
    let refused = |cx: &Ctx, found: &Result<T>| match found {
        Ok(_) => computation_refused_later(cx, queued),
        Err(e) => Ok(!crate::undo::fatal(e) && !crate::unavoidable::unavoidable(began, e)),
    };
    let mut held = false;
    let first = asked(cx, whole, false, &mut held)?;
    let Some(first) = first else {
        unreachable!("only a nested try gives nothing");
    };
    if !held || !refused(cx, &first)? {
        return first;
    }
    let said = snapshot.restore_saying(cx);
    let mut ran_error = None;
    let ran = crate::undo::transaction(cx, |cx| {
        let noted = cx.e.attempt.branch_errors.borrow().len();
        Ok(match asked(cx, whole, true, &mut held)? {
            Some(found) if !refused(cx, &found)? => Some(found?),
            Some(Err(e)) if crate::undo::fatal(&e) => return Err(e),
            Some(Err(e)) => {
                let others = cx.e.attempt.branch_errors.borrow();
                ran_error = Some(e.with_beside(others.get(noted..).unwrap_or_default().to_vec()));
                None
            }
            _ => None,
        })
    })?;
    match (ran, first) {
        (Some(found), _) => Ok(found),
        (None, Err(e)) => {
            let noted = cx.e.attempt.branch_errors.borrow().len();
            said.again(cx);
            let ability = e.kind == Kind::Ability;
            // Left as written, a computation was run where it may not be. Run
            // before, as the same call by name is, it has that call's error
            // (SW-8924): that one is told. What is tried next goes by `e`.
            Err(match ran_error.filter(|_| ability) {
                Some(ran) => {
                    let mut others = cx.e.attempt.branch_errors.borrow_mut();
                    let others = others.get_mut(noted..).unwrap_or_default();
                    crate::further::told_instead(e, others, vec![ran])
                }
                None => e,
            })
        }
        // What waits says what is wrong.
        (None, Ok(_)) => match asked(cx, whole, false, &mut held)? {
            Some(found) => found,
            None => unreachable!("only a nested try gives nothing"),
        },
    }
}

/// `whole` with its places asked and then filled, for [`in_places`], which
/// says what `nested` is. `None` if it is `nested` and no place needs a
/// value. `held` is set if a literal was left as written with a computation
/// in it, or a computation of which a field is wanted, and what came of the
/// whole may be due to that.
fn asked<T>(
    cx: &mut Ctx,
    whole: &impl Fn(&mut Ctx, &mut Places) -> Result<T>,
    nested: bool,
    held: &mut bool,
) -> Result<Option<Result<T>>> {
    let level = cx.level();
    let mut places = Places::asking(level, nested);
    let snapshot = crate::undo::Snapshot::take(cx);
    let began = crate::unavoidable::Began::now(cx);
    let queued = crate::queue::queued(cx);
    let found = whole(cx, &mut places);
    *held |= places.held && places.parts_done;
    let types = places.asking.take().unwrap_or_default();
    if types.is_empty()
        || (found.is_err() && !places.parts_done)
        || matches!(&found, Err(e) if crate::undo::fatal(e)
            || crate::unavoidable::unavoidable(began, e))
    {
        return Ok((!nested || found.is_err()).then_some(found));
    }
    let mut needs_value = Vec::with_capacity(types.len());
    for ty in types {
        needs_value.push(
            found.is_ok()
                && match force(&cx.g(), ty.clone())? {
                    Value::Neutral(Head::Meta(m), _) => {
                        let same = |ty: &Value| {
                            let ty = force(&cx.g(), ty.clone())?;
                            Ok(matches!(ty, Value::Neutral(Head::Meta(n), _) if n == m))
                        };
                        waits_for_value(cx, queued, same)? || {
                            let field = crate::queue::dot_call_waits_for(cx, queued, same)?;
                            *held |= field;
                            nested && field
                        }
                    }
                    _ => !is_comp_type(cx, &ty)?,
                },
        );
    }
    snapshot.restore(cx);
    if nested && !needs_value.contains(&true) {
        return Ok(None);
    }
    let mut places = Places {
        asking: None,
        needs_value: needs_value.into_iter(),
        ..Places::asking(level, nested)
    };
    let found = whole(cx, &mut places);
    *held |= places.held && places.parts_done;
    Ok(Some(found))
}

/// Whether a computation is somewhere that only fails once what waits is
/// resumed: as [`waits_for_value`] says, for its type, or because a field of
/// its result is wanted ([`crate::queue::waits_for_row`]).
pub(crate) fn computation_refused_later(cx: &Ctx, queued: usize) -> Result<bool> {
    if crate::queue::waits_for_row(cx, queued) {
        return Ok(true);
    }
    waits_for_value(cx, queued, |ty| is_comp_type(cx, ty))
}

/// Whether something still waiting needs a type that `is` says yes to be a
/// value's: a number literal, queued since the queue had `queued` items,
/// whose type it is, or an instance for it of an interface that has none for
/// computations (`Show`).
fn waits_for_value(cx: &Ctx, queued: usize, is: impl Fn(&Value) -> Result<bool>) -> Result<bool> {
    if crate::queue::literal_waits_for(cx, queued, &is)? {
        return Ok(true);
    }
    // A library file loaded before `Comp` has no computations.
    let Ok(comp) = data(cx, Builtin::Comp) else {
        return Ok(false);
    };
    for ob in cx.e.attempt.obligations.borrow().iter() {
        if let Some((interface, about)) = crate::interfaces::interface_goal(cx.e, &ob.goal)?
            && is(&about)?
            && cx.e.tables.instances.get(&(interface, comp)).is_none()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Runs argument `e` first, as [`run_first`] does, except that a comparison
/// that is a proposition, going to a parameter of type `param` that is
/// `Bool`, runs as that `Bool`, decided.
fn run_argument(
    cx: &mut Ctx,
    e: &Expr,
    param: Option<&Value>,
    row: &Row,
    bound: &mut Vec<Bound>,
    places: &mut Places,
) -> Result<Expr> {
    if may_perform(cx, e)? && unsure(cx, e)? {
        return run_unjudged_argument(cx, e, param, row, bound, places);
    }
    let decided = match param {
        Some(param) => is_proposition(e) && is_bool(cx, param)? && may_perform(cx, e)?,
        None => false,
    };
    if !decided {
        // A list or tuple that performs, going to a place whose type is a
        // list or pair, is checked against it, so that the comparisons in
        // it are decided there too, at any depth.
        if let Some(param) = param
            && matches!(e, Expr::List(..) | Expr::Tuple(..))
            && is_list_or_pair(cx, param)?
            && !mentions_slot_variables(cx, places.level, param)?
            && may_perform(cx, e)?
        {
            let c = comp_check(cx, e, row, param)?;
            let name = format!("%{}", cx.level());
            bound.push(hold(cx, row, &name, c, param.clone())?);
            return Ok(Expr::Var(AstName {
                text: name,
                span: e.span(),
            }));
        }
        let Some(param) = param.filter(|_| ends_in_branches(e)) else {
            return run_first(cx, e, row, bound);
        };
        // The type of a `match` that is run first is its first arm's, not the
        // parameter's, and so are the terms of accepted programs. The check
        // for messages has the parameter's, or a wrong first arm would have
        // the right ones blamed.
        if cx.e.decl.both_branches.looking()
            && may_perform(cx, e)?
            && !mentions_slot_variables(cx, places.level, param)?
            && !unsettled(cx, param)?
        {
            let c = comp_check(cx, e, row, param)?;
            let name = format!("%{}", cx.level());
            bound.push(hold(cx, row, &name, c, param.clone())?);
            return Ok(Expr::Var(AstName {
                text: name,
                span: e.span(),
            }));
        }
        let by_another = cx.e.decl.both_branches.times_by_another();
        return run_first(cx, e, row, bound)
            .inspect_err(|error| crate::both_branches::note_untyped(cx, e, by_another, error));
    }
    let bool_ty = Value::Data(data(cx, Builtin::Bool)?, Vec::new().into());
    let c = comp_check(cx, e, row, &bool_ty)?;
    let name = format!("%{}", cx.level());
    bound.push(hold(cx, row, &name, c, bool_ty)?);
    Ok(Expr::Var(AstName {
        text: name,
        span: e.span(),
    }))
}

/// Whether `e` is a `match` or an `if`, or a block, which may end in one: its
/// type, where none is expected, is the one its first arm gives.
// Depth: each call goes one pair of written brackets in, as deep as the parser
// lets them nest.
fn ends_in_branches(e: &Expr) -> bool {
    match e {
        Expr::Bracketed(inner, _) => ends_in_branches(inner),
        Expr::Match { .. }
        | Expr::If { .. }
        | Expr::IfLine { .. }
        | Expr::Let { .. }
        | Expr::Seq(..)
        | Expr::LocalDefs { .. } => true,
        _ => false,
    }
}

/// The types of the parameters that `args` go to in a call of `head`, a
/// function that is computed (`(if c then f else g) x`), where they mention
/// nothing that isn't known: by inferring `head`, which is undone. Only for
/// the check for messages ([`crate::both_branches`]).
#[cold]
#[inline(never)]
fn computed_param_types(cx: &mut Ctx, head: &Expr, args: &[&Expr]) -> Vec<Option<Value>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let level = cx.level();
    let written = |cx: &Ctx, ty: &Value| -> Result<Option<Term>> {
        if mentions_slot_variables(cx, level, ty)? || unsettled(cx, ty)? {
            return Ok(None);
        }
        let term = cx.quote_or_written(ty)?;
        cx.e.zonk_keeping(&term, level, &|_| false).map(Some)
    };
    let types = infer(cx, head).and_then(|(_, ty)| {
        let slots = pi_slots(cx, ty)?;
        (param_types(&slots, args, 0, None).into_iter())
            .map(|slot| slot.map_or(Ok(None), |slot| written(cx, &slot.ty)))
            .collect::<Result<Vec<_>>>()
    });
    snapshot.restore(cx);
    let types = types.unwrap_or_default().into_iter();
    (types.map(|ty| ty.and_then(|ty| cx.eval(&ty).ok()))).collect()
}

/// [`run_argument`] for an `e` that can't be judged ([`unsure`]). Where it
/// fits as written it is left so, for the call it is in to check against the
/// parameter's type; otherwise it runs.
fn run_unjudged_argument(
    cx: &mut Ctx,
    e: &Expr,
    param: Option<&Value>,
    row: &Row,
    bound: &mut Vec<Bound>,
    places: &mut Places,
) -> Result<Expr> {
    let known = match param {
        Some(p) if !mentions_slot_variables(cx, places.level, p)? && !unsettled(cx, p)? => Some(p),
        _ => None,
    };
    let name = format!("%{}", cx.level());
    let var = || {
        Expr::Var(AstName {
            text: name.clone(),
            span: e.span(),
        })
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let plain = as_plain(cx, e, known);
    let holds = match &plain {
        Ok(Plain::Value(_, ty)) if known.is_none() => holds_computation(cx, ty),
        _ => Ok(false),
    };
    snapshot.restore(cx);
    if plain.is_ok()
        && holds?
        && let Some(literal) = literal_in_place(cx, e, row, bound, places)?
    {
        return Ok(literal);
    }
    match (plain?, known) {
        (Plain::Value(..), _) | (Plain::Computation, Some(_)) => return Ok(e.clone()),
        (Plain::Computation, None) => {
            if let Some(types) = &mut places.asking {
                let ty = cx.fresh_meta();
                let ty = cx.eval(&ty)?;
                let value = cx.fresh_meta_of(&ty);
                types.push(ty.clone());
                bound.push(hold_value(cx, &name, value, ty)?);
                return Ok(var());
            }
            if !places.needs_value.next().unwrap_or(false) {
                return Ok(e.clone());
            }
        }
        (Plain::Fails, _) => {}
    }
    let (c, ty) = match known {
        Some(ty) => (comp_check(cx, e, row, ty)?, ty.clone()),
        None => comp_infer(cx, e, row)?,
    };
    bound.push(hold(cx, row, &name, c, ty)?);
    Ok(var())
}

/// `e`, a part of a whole that [`in_places`] elaborates, if it is a literal
/// and holds a computation as written: with its parts as places of the whole
/// ([`Places::nested`]), or, where they aren't yet, noted, and `None`. `None`
/// for anything else.
fn literal_in_place(
    cx: &mut Ctx,
    e: &Expr,
    row: &Row,
    bound: &mut Vec<Bound>,
    places: &mut Places,
) -> Result<Option<Expr>> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let mut literal = e.clone();
    let Some(parts) = literal_parts(cx, &mut literal) else {
        return Ok(None);
    };
    if !places.nested {
        places.held = true;
        return Ok(None);
    }
    // In the order they are written, which is the order they run in.
    for part in parts {
        let ran = run_argument(cx, part, None, row, bound, places)?;
        *part = ran;
    }
    Ok(Some(literal))
}

/// The parts of `e`, if it is a list, a tuple, a record literal or a
/// constructor given its fields, in the order written.
fn literal_parts<'e>(cx: &Ctx, e: &'e mut Expr) -> Option<Vec<&'e mut Expr>> {
    let mut e = e;
    while let Expr::Bracketed(inner, _) = e {
        e = inner;
    }
    match e {
        Expr::List(items, _) => Some(
            (items.iter_mut())
                .map(|item| match item {
                    Expr::Spread(list, _) => &mut **list,
                    item => item,
                })
                .collect(),
        ),
        Expr::Tuple(a, b, _) => Some(vec![a, b]),
        Expr::Record {
            base: None, fields, ..
        }
        | Expr::CtorFields {
            base: None, fields, ..
        } => Some(fields.iter_mut().map(|(_, value)| value).collect()),
        Expr::App(..) => {
            let mut parts = Vec::new();
            let mut head = e;
            while let Expr::App(f, a) = head {
                parts.push(match &mut **a {
                    Expr::NamedArg(_, value, _, Bracket::Round) => &mut **value,
                    Expr::NamedArg(..) => return None,
                    a => a,
                });
                head = f;
            }
            let Expr::Var(name) = head else {
                return None;
            };
            if !matches!(head_type(cx, name), HeadType::Ctor(..)) {
                return None;
            }
            parts.reverse();
            Some(parts)
        }
        _ => None,
    }
}

/// [`run_first`] for an operand or a receiver, which may be a literal that
/// holds a computation as written: `[f x]` in `[f x] == xs`.
fn run_operand(
    cx: &mut Ctx,
    e: &Expr,
    row: &Row,
    bound: &mut Vec<Bound>,
    places: &mut Places,
) -> Result<Expr> {
    if unsure_literal(cx, e)? {
        return run_literal(cx, e, row, bound, places);
    }
    run_first(cx, e, row, bound)
}

/// Whether `e` is a literal with a part that can't be judged.
#[inline(never)]
fn unsure_literal(cx: &mut Ctx, e: &Expr) -> Result<bool> {
    Ok(may_perform(cx, e)? && unsure(cx, e)? && {
        let mut e = e.clone();
        literal_parts(cx, &mut e).is_some()
    })
}

/// [`run_operand`] of a literal that may hold a computation as written.
#[inline(never)]
fn run_literal(
    cx: &mut Ctx,
    e: &Expr,
    row: &Row,
    bound: &mut Vec<Bound>,
    places: &mut Places,
) -> Result<Expr> {
    if !places.nested {
        let before = bound.len();
        let ran = run_first(cx, e, row, bound)?;
        if let Some(held) = bound.get(before) {
            places.held |= holds_computation(cx, &held.ty)?;
        }
        return Ok(ran);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let holds = match plain_value(cx, e, row, None) {
        Ok(Some((_, ty))) => holds_computation(cx, &ty),
        Ok(None) => Ok(false),
        Err(e) => Err(e),
    };
    snapshot.restore(cx);
    if holds? && let Some(literal) = literal_in_place(cx, e, row, bound, places)? {
        return Ok(literal);
    }
    run_first(cx, e, row, bound)
}

/// Whether `ty`, a parameter's type from [`pi_slots`] or [`ctor_slots`],
/// mentions the variables standing for the parameters (the data type's, or
/// an earlier one's): it is then not a type to check a value against.
/// `level` is the context's when the type was read: the arguments run since
/// have variables at the same levels.
fn mentions_slot_variables(cx: &Ctx, level: usize, ty: &Value) -> Result<bool> {
    Ok(!slot_variables(cx, level, ty)?.is_empty())
}

/// The variables that [`mentions_slot_variables`] looks for in `ty`, by how
/// many levels past `level` each is: the place of its parameter.
fn slot_variables(cx: &Ctx, level: usize, ty: &Value) -> Result<Vec<usize>> {
    // Slot variables sit at levels from `level` up, which quote as the
    // innermost indices when quoting this much deeper.
    const DEPTH: usize = 256;
    let term = crate::check::quote_internal(&cx.g(), level + DEPTH, ty)?;
    let found = term.subterms().filter_map(|(t, binders)| match t {
        Term::Var(i) if *i >= binders && *i - binders < DEPTH => Some(DEPTH - 1 - (*i - binders)),
        _ => None,
    });
    Ok(found.collect())
}

/// Whether `ty` is a list, non-empty list, vector or pair type.
fn is_list_or_pair(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(match force(&cx.g(), ty.clone())? {
        Value::Data(d, _) => {
            Ok(d) == data(cx, Builtin::List)
                || Ok(d) == data(cx, Builtin::Pair)
                || crate::check::is_non_empty_list(cx, d)
                || crate::check::is_vec(cx, d)
        }
        _ => false,
    })
}

/// The error for a result type `ty` that mentions one of the innermost
/// `count` variables, the results of operations run first; `None` if it
/// doesn't. An unknown in `ty` applied to those variables is pruned so that
/// it can't mention them, and only a type that still mentions one escapes.
fn escapes(cx: &Ctx, ty: &Value, count: usize) -> Result<Option<Diagnostic>> {
    let level = cx.level();
    let quoted = cx.quote_or_written(ty)?;
    if !(0..count).any(|i| quoted.mentions(i)) {
        return Ok(None);
    }
    if crate::unify::strengthen(&cx.u(), level, level - count, ty)?.is_some() {
        return Ok(None);
    }
    let quoted = cx.quote_or_written(ty)?;
    let error = cx.error(
        "E-EFFECT-ESCAPE",
        "the result's type depends on the result of an operation",
        "here",
    );
    Ok(Some(
        if (0..count).any(|i| mentions_outside_unknowns(&quoted, i)) {
            error.with_note(
                "return the value together with what its type depends on, as a dependent pair",
            )
        } else {
            error.with_note(
                "an unknown part of the type could depend on it: give the type, as `(e: T)`",
            )
        },
    ))
}

/// Whether variable `ix` occurs free in `term` other than as an argument of
/// an unknown.
fn mentions_outside_unknowns(term: &Term, ix: usize) -> bool {
    let mut pending = vec![(term, 0)];
    while let Some((t, under)) = pending.pop() {
        match t {
            Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) if *i == ix + under => {
                return true;
            }
            _ => {}
        }
        let mut head = t;
        while let Term::App(f, ..) | Term::Loc(_, f) = head {
            head = f;
        }
        if matches!(head, Term::Meta(_)) {
            continue;
        }
        t.for_each_child(|child, binders| pending.push((child, under + binders)));
    }
    false
}

/// Wraps `result : Comp row ty` in a `bind` for each of `bound` (run in
/// order). `ty` can't mention the variables bound.
fn wrap(cx: &mut Ctx, row: &Row, bound: Vec<Bound>, mut result: Term, ty: &Value) -> Result<Term> {
    if let Some(error) = escapes(cx, ty, bound.len())? {
        if let Some(first) = bound.first() {
            cx.reset(first.mark);
        }
        return Err(error);
    }
    for b in bound.into_iter().rev() {
        cx.reset(b.mark);
        if let Some(ty_term) = b.in_place {
            result = Term::let_(b.name.as_str().into(), ty_term, b.comp, result);
            continue;
        }
        let lam = Term::Lam(
            b.name.as_str().into(),
            Icit::Explicit,
            Rc::new(result),
            ProofMark::Unknown,
        );
        result = bind_term(cx, row, b.ty, ty.clone(), b.comp, lam)?;
    }
    Ok(result)
}

/// `a + b`, `-a`, `[a, b]`, `(e : T)`, or a record literal or update, when a
/// part performs operations: the parts run first, left to right. (`e.field` is
/// [`comp_field`]'s.) Arithmetic and comparisons run every effectful leaf of their group
/// first, however deeply it's nested, and are then typed as a whole
/// (docs/proposals/integers.md, "Effects and evaluation order"). A
/// record's base runs first, then its field expressions in the order written
/// (docs/proposals/records.md §6.1); the record is then built from their
/// results, at `expected` if given.
fn comp_compound(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
    places: &mut Places,
) -> Result<(Term, Value)> {
    let mut bound = Vec::new();
    // Parts that go to places of computation type are passed, not run.
    let passed = passed_parts(cx, expr, expected)?.unwrap_or_default();
    // A field of a record or a constructor.
    let mut part = |cx: &mut Ctx, i: usize, e: &Expr, bound: &mut Vec<Bound>| -> Result<Expr> {
        if passed.get(i).copied().unwrap_or(false) {
            return Ok(e.clone());
        }
        if may_perform(cx, e)? && unsure(cx, e)? {
            return run_unjudged_argument(cx, e, None, row, bound, places);
        }
        run_first(cx, e, row, bound)
    };
    // An operand of `op`: an operand of `=` that is a computation is passed
    // (D1140 (a)); any other runs first.
    let operand = |cx: &mut Ctx, op: BinOp, e: &Expr, bound: &mut Vec<Bound>| -> Result<Expr> {
        if op == BinOp::Eq && passed_operand(cx, e)? {
            return Ok(e.clone());
        }
        run_first(cx, e, row, bound)
    };
    // A group's leaves run first, left to right, except an operand of `=`
    // that is passed.
    let leaves =
        |cx: &mut Ctx, expr: &Expr, bound: &mut Vec<Bound>, places: &mut Places| -> Result<Expr> {
            let sides: Vec<&Expr> = match expr {
                Expr::Binary(BinOp::Eq, a, b, _) => vec![&**a, &**b],
                _ => Vec::new(),
            };
            crate::numbers::map_leaves(cx, expr, &mut |cx, leaf| {
                if sides.iter().any(|side| std::ptr::eq(*side, leaf)) && passed_operand(cx, leaf)? {
                    return Ok(leaf.clone());
                }
                run_operand(cx, leaf, row, bound, places)
            })
        };
    let pure = match expr {
        Expr::Record { base, fields, span } => {
            let base = match base {
                Some(b) => Some(Box::new(run_first(cx, b, row, &mut bound)?)),
                None => None,
            };
            let mut pure = Vec::new();
            for (i, (name, value)) in fields.iter().enumerate() {
                pure.push((name.clone(), part(cx, i, value, &mut bound)?));
            }
            Expr::Record {
                base,
                fields: pure,
                span: *span,
            }
        }
        // `C { f = e, … }`: as a record literal, the fields run in the
        // order written (docs/proposals/variant-fields.md §4.5).
        Expr::CtorFields {
            ctor,
            base,
            fields,
            span,
            argument,
        } => {
            let base = match base {
                Some(b) => Some(Box::new(run_first(cx, b, row, &mut bound)?)),
                None => None,
            };
            let mut pure = Vec::new();
            for (i, (name, value)) in fields.iter().enumerate() {
                pure.push((name.clone(), part(cx, i, value, &mut bound)?));
            }
            Expr::CtorFields {
                ctor: ctor.clone(),
                base,
                fields: pure,
                span: *span,
                argument: *argument,
            }
        }
        Expr::Binary(op @ (BinOp::Append | BinOp::Union | BinOp::Intersect), a, b, at) => {
            let a = run_operand(cx, a, row, &mut bound, places)?;
            let b = run_operand(cx, b, row, &mut bound, places)?;
            Expr::Binary(*op, Box::new(a), Box::new(b), *at)
        }
        // `x in c`: the element runs first, then the container. It isn't
        // arithmetic or a comparison, so as a group it would be one leaf,
        // itself, and run first again without end (SW-573).
        Expr::Binary(op @ (BinOp::Range | BinOp::RangeThrough), a, b, at) => {
            let a = run_operand(cx, a, row, &mut bound, places)?;
            let b = run_operand(cx, b, row, &mut bound, places)?;
            Expr::Binary(*op, Box::new(a), Box::new(b), *at)
        }
        Expr::Binary(op @ (BinOp::In | BinOp::Subset), a, b, at) => {
            let a = run_operand(cx, a, row, &mut bound, places)?;
            let b = run_operand(cx, b, row, &mut bound, places)?;
            Expr::Binary(*op, Box::new(a), Box::new(b), *at)
        }
        Expr::Binary(op, a, b, at) if nested_effects(cx, a, b)? => {
            // As before groups where that works, so existing programs
            // elaborate to the same terms: each operand runs as a
            // computation of its own. Otherwise, as for `(1 + get ()) * i`
            // with an `Int` `i`, the whole group is typed at once.
            let before = |cx: &mut Ctx| -> Result<(Term, Value)> {
                let mut bound = Vec::new();
                let a = operand(cx, *op, a, &mut bound)?;
                let b = operand(cx, *op, b, &mut bound)?;
                let pure = Expr::Binary(*op, Box::new(a), Box::new(b), *at);
                let (term, ty) = infer(cx, &pure)?;
                let (term, ty) = insert(cx, term, ty)?;
                if let Some(t) = expected
                    && !cx.unify(&ty, t)?
                {
                    return Err(cx.mismatch(t, &ty));
                }
                let result = done(cx, row, &ty, term)?;
                Ok((wrap(cx, row, bound, result, &ty)?, ty))
            };
            if let Some(found) = crate::numbers::attempt(cx, before)? {
                return Ok(found);
            }
            leaves(cx, expr, &mut bound, places)?
        }
        Expr::Binary(..) | Expr::Neg(..) => leaves(cx, expr, &mut bound, places)?,
        Expr::Tuple(a, b, span) => {
            // The components' types, when the expected type is a pair, so
            // that `(len () < 3, len () < 4)` at `(Bool, Bool)` decides both.
            let (ta, tb) = match expected {
                Some(t) => match force(&cx.g(), t.clone())? {
                    Value::Data(d, args) if Ok(d) == data(cx, Builtin::Pair) && args.len() == 2 => {
                        (Some(args[0].clone()), Some(args[1].clone()))
                    }
                    _ => (None, None),
                },
                None => (None, None),
            };
            let mut component = |cx: &mut Ctx, i: usize, e: &Expr, ty: Option<&Value>| {
                if passed.get(i).copied().unwrap_or(false) {
                    return Ok(e.clone());
                }
                run_argument(cx, e, ty, row, &mut bound, places)
            };
            let a = component(cx, 0, a, ta.as_ref())?;
            let b = component(cx, 1, b, tb.as_ref())?;
            Expr::Tuple(Box::new(a), Box::new(b), *span)
        }
        Expr::List(items, span) => {
            // The element type, when the expected type is a list (or a
            // `NonEmptyList` or `Vec`, written as one), so that `[len() < 3]` at
            // `List Bool` decides the comparison.
            let elem = match expected {
                Some(t) => match force(&cx.g(), t.clone())? {
                    Value::Data(d, args)
                        if ((Ok(d) == data(cx, Builtin::List)
                            || crate::check::is_non_empty_list(cx, d))
                            && args.len() == 1)
                            || (crate::check::is_vec(cx, d) && args.len() == 2) =>
                    {
                        Some(args[0].clone())
                    }
                    _ => None,
                },
                None => None,
            };
            let mut pure = Vec::new();
            for (i, item) in items.iter().enumerate() {
                pure.push(match item {
                    _ if passed.get(i).copied().unwrap_or(false) => item.clone(),
                    Expr::Spread(list, at) => {
                        Expr::Spread(Box::new(run_first(cx, list, row, &mut bound)?), *at)
                    }
                    _ => run_argument(cx, item, elem.as_ref(), row, &mut bound, places)?,
                });
            }
            Expr::List(pure, *span)
        }
        Expr::Ann(e, ty, _) => {
            let ((_, ty), checked) = with_own_calls(cx, ty, |cx, (_, ty)| {
                // An annotation that is a computation type says `e` is one:
                // it is checked as written, not run and compared with the
                // result type (D1140 (a)).
                if is_comp_type(cx, ty)? {
                    let v = check(cx, e, ty)?;
                    return done(cx, row, ty, v);
                }
                comp_check(cx, e, row, ty)
            })?;
            return Ok((checked?, ty));
        }
        _ => unreachable!("only called on compound expressions"),
    };
    compound_run(cx, &pure, bound, row, expected, places)
}

/// [`comp_compound`] of `e.field`, whose receiver performs. In a function of
/// its own, as a chain of them (`((step a).map …).sum`) stands on its frame
/// once for each (SW-9235).
#[inline(never)]
fn comp_field(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: Option<&Value>,
    places: &mut Places,
) -> Result<(Term, Value)> {
    let Expr::Field(e, name, _) = expr else {
        unreachable!("called on a field")
    };
    let mut bound = Vec::new();
    if receiver_passed(cx, e, name)? {
        return compound_run(cx, expr, bound, row, expected, places);
    }
    let receiver = Box::new(run_operand(cx, e, row, &mut bound, places)?);
    places.parts_done = true;
    let performs = !bound.is_empty() && dot_performs(cx, &receiver, name, &[], 0)?;
    let pure = Expr::Field(receiver, name.clone(), NodeId::fresh());
    // With the receiver run, its type is known, so the call can turn
    // out to perform operations itself (`(IO.args().headOr "1")
    // .toNatOrFail` in `{IO, Fail}`); it was only seen to when the
    // receiver could be typed without running it.
    if performs {
        let (term, ty, _) = comp_app(cx, &pure, row, expected)?;
        let result = wrap(cx, row, bound, term, &ty)?;
        return Ok((result, ty));
    }
    compound_run(cx, &pure, bound, row, expected, places)
}

/// [`comp_compound`]'s expression with its parts run into `bound`: `pure`.
#[inline(never)]
fn compound_run(
    cx: &mut Ctx,
    pure: &Expr,
    bound: Vec<Bound>,
    row: &Row,
    expected: Option<&Value>,
    places: &mut Places,
) -> Result<(Term, Value)> {
    places.parts_done = true;
    let (term, ty) = match (expected, pure) {
        _ if bound.is_empty() && row.is_empty() && unsure_at(cx, pure, expected)? => {
            left_unrun(cx, pure, expected)?
        }
        (
            Some(t),
            Expr::Record { .. }
            | Expr::CtorFields { .. }
            | Expr::Tuple(..)
            | Expr::Neg(..)
            | Expr::List(..),
        ) => (check(cx, pure, t)?, t.clone()),
        (Some(t), Expr::Binary(op, ..)) if crate::numbers::is_arith(*op) => {
            (check(cx, pure, t)?, t.clone())
        }
        // Membership, and a comparison that is a proposition where a `Bool`
        // is expected, are checked, so that they're decided (SW-573).
        (Some(t), Expr::Binary(BinOp::In | BinOp::Subset, ..)) => (check(cx, pure, t)?, t.clone()),
        (Some(t), _) if is_proposition(pure) && is_bool(cx, t)? => (check(cx, pure, t)?, t.clone()),
        _ => {
            let (term, ty) = infer(cx, pure)?;
            let (term, ty) = insert(cx, term, ty)?;
            // A mismatch that whoever expects the type would find, found where
            // [`in_places`] has another way.
            if places.held
                && let Some(t) = expected
                && holds_computation(cx, &ty)?
                && !cx.unify(&ty, t)?
                && !crate::queue::compare_waiting(cx, &ty, t, crate::queue::Failure::Mismatch)?
            {
                return Err(cx.mismatch(t, &ty));
            }
            (term, ty)
        }
    };
    let result = done(cx, row, &ty, term)?;
    Ok((wrap(cx, row, bound, result, &ty)?, ty))
}

/// `expr`, run in the empty row with none of its parts to run: each was left
/// as written, a call that can't be judged among them. So it is elaborated as
/// written, or fails. Checking it as any other expression would find that it
/// may perform and, where it doesn't work as written, run it in the empty row
/// again, which is this, without end (SW-8795).
fn left_unrun(cx: &mut Ctx, expr: &Expr, expected: Option<&Value>) -> Result<(Term, Value)> {
    let expected = match expected {
        Some(t) => Some(force(&cx.g(), t.clone())?),
        None => None,
    };
    let plain = |cx: &mut Ctx| match &expected {
        Some(t) => Ok((crate::check::check_value(cx, expr, t, t)?, t.clone())),
        None => {
            let (term, ty) = crate::check::infer_value(cx, expr)?;
            insert(cx, term, ty)
        }
    };
    match crate::check::pure_first(cx, expr, expected.as_ref(), plain)? {
        crate::check::PureFirst::Done(found) => Ok(found),
        crate::check::PureFirst::Run(Some(e)) => Err(e),
        // It fits, but something that waits will be refused, and say so.
        crate::check::PureFirst::Run(None) => plain(cx),
    }
}

/// Whether `e` is a proposition that is decided where a `Bool` is expected:
/// membership, or a comparison but `==` (already a `Bool`).
fn is_proposition(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Binary(
            BinOp::In | BinOp::Subset | BinOp::Eq | BinOp::Ne(_) | BinOp::Lt | BinOp::Le,
            ..
        )
    )
}

fn is_bool(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(matches!(force(&cx.g(), ty.clone())?,
        Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d)))
}

/// Whether an operand of `a op b` is itself arithmetic (or a prefix `-`)
/// that performs operations: then running each operand as a computation of
/// its own, as before groups, differs from running the group's leaves first.
fn nested_effects(cx: &Ctx, a: &Expr, b: &Expr) -> Result<bool> {
    for side in [a, b] {
        let nested = match side {
            Expr::Binary(op, ..) => crate::numbers::is_arith(*op),
            Expr::Neg(..) => !crate::numbers::any_literal(side),
            _ => false,
        };
        if nested && may_perform(cx, side)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `e`, the error of a call of the operation `name`, with a note if the name
/// also means a function that the operation hides: `import Std (Sql)` brings
/// `ask`, and an `ask` that an `import N (..)` brings comes after it
/// (SW-8812). Not where `e` is about something inside an argument.
fn hidden_by_operation(cx: &Ctx, name: &AstName, args: &[&Expr], e: Diagnostic) -> Diagnostic {
    let inside = e.primary_span().is_some_and(|at| {
        args.iter().any(|arg| {
            let arg = arg.span();
            at != arg && at.file == arg.file && arg.start <= at.start && at.end <= arg.end
        })
    });
    if inside || crate::undo::fatal(&e) {
        return e;
    }
    cx.e.with_hidden_note(e, &name.text)
}

/// `op arg`: a `Call` of the operation, injected into `row`.
fn op_call(
    cx: &mut Ctx,
    name: &AstName,
    a: usize,
    i: usize,
    args: &[&Expr],
    row: &Row,
) -> Result<(Term, Value)> {
    let info = &cx.e.tables.abilities[a];
    let [arg] = args else {
        return Err(cx.error(
            "E-ARITY",
            format!("the operation `{}` takes one argument", name.text),
            format!("it's given {}", args.len()),
        ));
    };
    let mut row = refresh(cx, row)?;
    let pos = match row.position(a) {
        Some(pos) => pos,
        None => {
            // An unknown tail of the row can take the ability.
            let args = crate::check::fresh_telescope(cx, cx.g().data(info.op_data).params())?;
            let label = Label { ability: a, args };
            match extend(cx, &row, vec![label.clone()])? {
                Some(wider) => {
                    row = wider;
                    row.position(a).expect("just added")
                }
                None => {
                    let performed = Row {
                        labels: vec![label.clone()],
                        ..Row::empty()
                    };
                    note_lacking(cx, &performed, &row)?;
                    return Err(not_allowed(cx, &label, &row));
                }
            }
        }
    };
    let row = &row;
    let label = row.labels[pos].clone();
    note_performed(
        cx,
        &Row {
            labels: vec![label.clone()],
            ..Row::empty()
        },
        row,
    );
    crate::row_moves::note(cx, vec![a], vec![a], row);
    let op_data = info.op_data;
    let field_ty = cx.g().data(op_data).ctors()[i].fields[0].1.clone();
    let dom = stitchwort_core::value::eval(&cx.g(), &label.args, &field_ty)?;

    let make = |cx: &mut Ctx, x: Term| make_call(cx, op_data, i, &label, pos, row, x);

    let plain = if !may_perform(cx, arg)? {
        Some(check(cx, arg, &dom)?)
    } else if unsure(cx, arg)? {
        match as_plain(cx, arg, Some(&dom))? {
            Plain::Value(x, _) => Some(x),
            Plain::Computation => Some(check(cx, arg, &dom)?),
            Plain::Fails => None,
        }
    } else {
        None
    };
    if let Some(x) = plain {
        // The result type comes from the operation's `res`, which usually
        // looks only at which operation it is: `(%arg => op %arg) x`, so
        // that neither this nor the kernel's check of `Call`'s fields
        // computes `x` (docs/proposals/checker-evaluation.md, option (a)).
        let whole = |cx: &Ctx, ty: &Value| comp_type(cx, row, ty.clone());
        if let Some(found) = crate::bind::bind_argument(cx, "%arg", &dom, &x, make, whole)? {
            return Ok(found);
        }
        return make(cx, x);
    }
    // An effectful argument runs first.
    let c = comp_check(cx, arg, row, &dom)?;
    let mark = cx.mark();
    cx.bind("%op", dom.clone());
    let (inner, result_ty) = make(cx, Term::Var(0))?;
    if let Some(error) = escapes(cx, &result_ty, 1)? {
        cx.reset(mark);
        return Err(error);
    }
    cx.reset(mark);
    let lam = Term::Lam(
        "%op".into(),
        Icit::Explicit,
        Rc::new(inner),
        ProofMark::Unknown,
    );
    let bind = bind_term(cx, row, dom, result_ty.clone(), c, lam)?;
    Ok((bind, result_ty))
}

/// `Call (op x) (r => Done r)`, with the operation injected at position
/// `pos` of `row`, and its result type.
fn make_call(
    cx: &mut Ctx,
    op_data: DataId,
    i: usize,
    label: &Label,
    pos: usize,
    row: &Row,
    x: Term,
) -> Result<(Term, Value)> {
    let x_value = cx.eval(&x)?;
    let op_value = Value::Ctor(op_data, i, [x_value].into());
    let result_ty = apply(&cx.g(), label_res(cx, label)?, op_value)?;
    let plus = data(cx, Builtin::Plus)?;
    let mut injected = Term::ctor(plus, 0, vec![Term::ctor(op_data, i, vec![x])]);
    for _ in 0..pos {
        injected = Term::ctor(plus, 1, vec![injected]);
    }
    let comp = comp_type(cx, &row.total(), result_ty.clone())?;
    let comp_inner = crate::check::quote_folded(&cx.g(), cx.level() + 1, &comp)?;
    let done = Term::Ann(
        Rc::new(Term::ctor(data(cx, Builtin::Comp)?, 0, vec![Term::Var(0)])),
        Rc::new(comp_inner),
    );
    let rest = Term::Lam(
        "r".into(),
        Icit::Explicit,
        Rc::new(done),
        ProofMark::Unknown,
    );
    let op_call = Term::Ann(
        Rc::new(Term::ctor(
            data(cx, Builtin::Comp)?,
            1,
            vec![injected, rest],
        )),
        Rc::new(cx.quote_folded(&comp)?),
    );
    let row = &settle_div(cx, row.clone())?;
    if let Some(d) = &row.div {
        // A row with abilities that may be partial (D1255): `liftD`, which
        // is the call itself once the index is `Total`.
        let rv = row_value(cx, &row.without_div())?;
        let lifted = call(
            cx,
            Builtin::LiftD,
            std::slice::from_ref(&result_ty),
            vec![cx.quote_folded(d)?, cx.quote_folded(&rv)?, op_call],
        )?;
        return Ok((lifted, result_ty));
    }
    if row.partial {
        let lifted = call(
            cx,
            Builtin::Lift,
            &[ops(cx, row)?, res(cx, row)?, result_ty.clone()],
            vec![op_call],
        )?;
        return Ok((lifted, result_ty));
    }
    Ok((op_call, result_ty))
}

/// An operation used as a value, `op`: the function `x => op x`, of type
/// `(x : A) -> {Ability args} B`.
pub fn op_value(cx: &mut Ctx, a: usize, i: usize) -> Result<(Term, Value)> {
    let op_data = cx.e.tables.abilities[a].op_data;
    let args = crate::check::fresh_telescope(cx, cx.g().data(op_data).params())?;
    let label = Label { ability: a, args };
    let row = Row {
        labels: vec![label.clone()],
        tail: None,
        partial: false,
        div: None,
    };
    let field_ty = cx.g().data(op_data).ctors()[i].fields[0].1.clone();
    let dom = stitchwort_core::value::eval(&cx.g(), &label.args, &field_ty)?;
    let mark = cx.mark();
    cx.bind_hidden("x".into(), dom.clone());
    let result = make_call(cx, op_data, i, &label, 0, &row, Term::Var(0));
    let cod = result.and_then(|(call, b)| Ok((call, cx.quote_folded(&comp_type(cx, &row, b)?)?)));
    cx.reset(mark);
    let (call, cod) = cod?;
    let ty = Term::Pi(
        "x".into(),
        Icit::Explicit,
        Rc::new(cx.quote_folded(&dom)?),
        Rc::new(cod),
        ProofMark::Unknown,
    );
    let ty = cx.eval(&ty)?;
    Ok((
        Term::Lam(
            "x".into(),
            Icit::Explicit,
            Rc::new(call),
            ProofMark::Unknown,
        ),
        ty,
    ))
}

/// A `let` that performs nothing, in a pure context, checked against
/// `expected` or inferred: the kernel's transparent `Let(name, A, value,
/// body)`, so `body` knows `name` is `value` (docs/proposals/let.md, stage
/// 3). The rest of the block may still perform what it handles itself,
/// such as a call of an effectful function bound here; `check`/`infer` ask
/// again once `name` is in scope.
pub fn pure_let(
    cx: &mut Ctx,
    name: &AstName,
    ann: Option<&Expr>,
    value: &Expr,
    body: &Expr,
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    // The rest of the block stands on this frame, so what comes before and
    // after it is out of line (SW-8575).
    let before = crate::both_branches::before_line(cx, expected);
    let bound = match let_binds(cx, name, ann, (value, body), expected) {
        Ok(bound) => bound,
        Err(e) => {
            return Err(let_failed(
                cx,
                e,
                before,
                (name, ann, value, body),
                expected,
            ));
        }
    };
    drop(before);
    let block = match expected {
        Some(t) => crate::known_arms::given_once(cx, body, t).map(|b| (b, t.clone())),
        None => infer(cx, body),
    };
    let_ends(cx, bound, block)
}

/// What [`let_binds`] keeps for [`let_ends`].
struct LetBound {
    mark: crate::check::Mark,
    name: stitchwort_core::Name,
    ty: Term,
    value: Term,
}

/// Refuses the plain `let` of `name` where its `value`, of type `ty`, is a
/// call that can't be judged, or ends in one, left as written though it could
/// run here, and the `body` has no use of `name`: `let y := f x; 5`, in a
/// branch of the value of another `let`. The call would never run, without a
/// word, where a `let`'s value runs (docs/proposals/bound-names-perform.md,
/// §8): refused, the block isn't plain code, and is made as a computation.
/// Not for `let _ := …`, which keeps its value as written.
#[inline(never)]
fn never_run(
    cx: &mut Ctx,
    name: &AstName,
    (value, ty): (&Expr, &Value),
    body: &Expr,
) -> Result<()> {
    let Some((row, _)) = comp_parts(cx, ty)? else {
        return Ok(());
    };
    if name.text == "_"
        || row.labels.iter().all(|l| l.ability == REC)
        || !(computed_head(cx, value)?.is_some() || branches_end_in_computed_call(cx, value)?)
        || crate::lint::mentions_variable(body, &name.text)
        || !may_run_here(cx, ty)?
    {
        return Ok(());
    }
    let saved = std::mem::replace(&mut cx.span, value.span());
    let refused = cx.error(
        "E-ABILITY",
        "this computation is never run",
        format!(
            "`{}` isn't used, and nothing here runs its value",
            name.text
        ),
    );
    cx.span = saved;
    let refused = refused.with_kind(Kind::Ability).with_unrun();
    Err(refused.with_note(
        "to run it, write it on a line of its own, before the expression that this `let` is in",
    ))
}

/// [`pure_let`]'s start: its value elaborated, and `name` in scope with it.
#[inline(never)]
fn let_binds(
    cx: &mut Ctx,
    name: &AstName,
    ann: Option<&Expr>,
    (value, body): (&Expr, &Expr),
    expected: Option<&Value>,
) -> Result<Box<LetBound>> {
    let queued = cx.e.attempt.queue.len();
    let rows = rows_before_let(cx, ann, value)?;
    // The variable's type as written, for dot notation: the annotation, or
    // the value's.
    let looked = crate::unavoidable::before_let(cx);
    let before = cx.mark();
    let (term, ty, ty_term, written) = match ann {
        Some(ann) => {
            let ((ty_term, ty), checked) =
                with_own_calls(cx, ann, |cx, (_, ty)| check(cx, value, ty))?;
            let term = match checked {
                Ok(term) => term,
                Err(e) => return Err(let_value_failed(cx, before, looked, value, e)?),
            };
            let written = crate::dot::Written::With(Rc::new(ty_term.clone()), cx.env.clone());
            (term, ty, ty_term, Some(written))
        }
        None => {
            let (term, ty) = match crate::Elaborator::settled_let(cx, value) {
                Ok(found) => found,
                Err(e) => return Err(let_value_failed(cx, before, looked, value, e)?),
            };
            let (term, ty) = settle_let_lambda(cx, value, term, ty)?;
            let written = crate::dot::written_of(cx, &term)?;
            let ty_term = cx.quote_folded(&ty)?;
            (term, ty, ty_term, written)
        }
    };
    never_run(cx, name, (value, &ty), body)?;
    note_let_rows(cx, name, rows)?;
    cx.e.note_let_binder(cx, name, &ty);
    // What the value left waiting (`e.snd` in `let big := e => e.snd > 1`,
    // until `e`'s type is known) is resumed where `name` is used, as it
    // would be with the value written there (D3819).
    let owned = cx.e.owned_by_let(cx, queued, &term);
    let cause = match ann {
        Some(_) => None,
        None => partial_cause(cx, value),
    };
    let signed = match ann {
        Some(ann) => crate::signature_types::Signed::written(cx, ann)?,
        None => crate::signature_types::Signed::of(cx, value)?,
    };
    let mark = cx.mark();
    let level = cx.level();
    let x: stitchwort_core::Name = name.text.as_str().into();
    if let Err(e) = cx.define(
        Some(&name.text),
        x.clone(),
        ty,
        ty_term.clone(),
        term.clone(),
    ) {
        cx.reset(mark);
        return Err(e);
    }
    cx.own_checks(owned);
    cx.partial_helpers.extend(cause.map(|at| (level, at)));
    if let Some(w) = written {
        cx.set_written(w);
    }
    cx.sign(signed);
    if let Some(t) = expected {
        crate::check::note_binder_step(cx, crate::goals::StepForm::Let, name.span, None, t, t);
    }
    Ok(Box::new(LetBound {
        mark,
        name: x,
        ty: ty_term,
        value: term,
    }))
}

/// `e`, the error of the `let` that [`pure_let`] is given, with those of the
/// lines below it beside it.
#[cold]
#[inline(never)]
fn let_failed(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<crate::both_branches::Before>,
    (name, ann, value, body): (&AstName, Option<&Expr>, &Expr, &Expr),
    expected: Option<&Value>,
) -> Diagnostic {
    let line = crate::both_branches::Line::of_let(name, ann, value, body, false);
    crate::both_branches::behind_line(cx, e, before, &line, expected, &mut |cx| match expected {
        Some(t) => check(cx, body, t),
        None => infer(cx, body).map(|(term, _)| term),
    })
}

/// `e`, the error of a `let`'s value, `value`, with what it can't be avoided
/// at (`unavoidable.rs`), in the context `before` it.
#[cold]
#[inline(never)]
fn let_value_failed(
    cx: &mut Ctx,
    before: crate::check::Mark,
    looked: Option<crate::unavoidable::BeforeLet>,
    value: &Expr,
    e: Diagnostic,
) -> Result<Diagnostic> {
    cx.reset(before);
    match looked {
        Some(looked) => looked.value_failed(cx, value, e),
        None => Ok(e),
    }
}

/// [`pure_let`]'s end, with its `block` elaborated. The block's type is
/// computed with the name standing for the value, so it never mentions the
/// name: it's the whole `let`'s type.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn let_ends(
    cx: &mut Ctx,
    bound: Box<LetBound>,
    block: Result<(Term, Value)>,
) -> Result<(Term, Value)> {
    let LetBound {
        mark,
        name,
        ty,
        value,
    } = *bound;
    cx.reset(mark);
    let (body, block_ty) = block?;
    Ok((Term::let_(name, ty, value, body), block_ty))
}

/// Runs a computation that performs nothing, in a pure context.
pub fn run_pure(cx: &mut Ctx, expr: &Expr, expected: Option<&Value>) -> Result<(Term, Value)> {
    let empty = Row::empty();
    let (c, ty) = match expected {
        Some(t) => (comp_check(cx, expr, &empty, t)?, t.clone()),
        None => comp_infer(cx, expr, &empty)?,
    };
    // What ran in place is `let`s around a `Done v`: that's `v` under the
    // `let`s, with nothing left to run.
    if let Some(v) = done_value(cx, &c)? {
        return Ok((v, ty));
    }
    Ok((
        call(cx, Builtin::RunPure, std::slice::from_ref(&ty), vec![c])?,
        ty,
    ))
}

/// `v`, for a computation `Done v` (as [`done`] builds it in a total row)
/// under any `let`s, with the `let`s around it.
fn done_value(cx: &Ctx, c: &Term) -> Result<Option<Term>> {
    Ok(match c {
        Term::Let(x, a, v, b, e, _) => done_value(cx, b)?.map(|b| {
            Term::Let(
                x.clone(),
                a.clone(),
                v.clone(),
                Rc::new(b),
                *e,
                ProofMark::Unknown,
            )
        }),
        Term::Loc(span, t) => done_value(cx, t)?.map(|t| Term::Loc(*span, Rc::new(t))),
        Term::Ann(inner, _) => match inner.strip_loc() {
            Term::Ctor(d, 0, fields) if *d == data(cx, Builtin::Comp)? && fields.len() == 1 => {
                Some(fields[0].as_ref().clone())
            }
            _ => None,
        },
        _ => None,
    })
}

// Handlers

/// The error for two clauses of one handler for the operation `name`, named
/// at `first` and `second`, with these patterns for its argument: when one of
/// them takes the argument apart, the clauses were meant as a `match`'s arms.
pub(crate) fn two_clauses(
    name: &str,
    first: Span,
    second: Span,
    arguments: &[&Pattern],
) -> Diagnostic {
    let d = Diagnostic::error("E-DUPLICATE", format!("two clauses for `{name}`"))
        .with_label(second, "the second")
        .with_label(first, "the first");
    let apart = |p: &&Pattern| {
        !matches!(
            p,
            Pattern::Var(_) | Pattern::Wildcard(_) | Pattern::Absurd(_)
        )
    };
    if !arguments.iter().any(apart) {
        return d;
    }
    d.with_note(format!(
        "an operation has one clause, which takes every argument it may be given; to tell them \
         apart, `match` inside it: `| {name} x, k => match x with | … => … | … => …`"
    ))
}

/// `| op p, k => body` for a `p` that isn't a name, `_` or `()`: the
/// generated name the clause gives its argument, and `let p := x; body` on it.
/// The `let` comes after `k`, so the clause has the term of one written with
/// that `let` as its first line (docs/proposals/handler-clause-patterns.md §4).
pub(crate) fn take_apart(p: &Pattern, body: &Expr) -> (ast::Name, Expr) {
    let x = ast::Name {
        text: "%arg0".to_string(),
        span: p.span(),
    };
    let span = p.span().to(body.span());
    let taken_apart = Expr::Match {
        scrutinees: vec![ast::Scrutinee {
            name: None,
            expr: Expr::Var(x.clone()),
        }],
        alts: vec![ast::Alt {
            patterns: vec![p.clone()],
            guard: None,
            body: Some(body.clone()),
            span,
        }],
        span,
        kind: ast::MatchKind::ClauseArgument,
    };
    (x, taken_apart)
}

/// `handle body with clauses`, as a computation in `out` returning a `t`.
fn handle(cx: &mut Ctx, body: &Expr, clauses: &[Clause], out: &Row, t: &Value) -> Result<Term> {
    let out = &refresh(cx, out)?;
    // Which ability, and the clauses for its operations.
    let mut ability = None;
    let mut ret = None;
    for clause in clauses {
        match clause {
            Clause::Return { var, body } => {
                if ret.is_some() {
                    return Err(cx.error("E-DUPLICATE", "two `return` clauses", "here"));
                }
                ret = Some((var, body));
            }
            Clause::Op { op, .. } => {
                cx.e.note_name(op);
                let found = cx.e.named(&op.text).copied();
                if let Some((Global::Unchecked(item), _)) = found {
                    return Err(cx.e.unchecked(op, item));
                }
                if let Some((Global::Failed, _)) = found {
                    return Err(cx.e.failed_global(op));
                }
                if let Some((Global::Pending(file, _), _)) = found {
                    return Err(cx.e.unloaded(op, file));
                }
                let Some((Global::Op(a, _), _)) = found else {
                    let d = Diagnostic::ability(format!("`{}` isn't an operation", op.text))
                        .with_label(op.span, "a handler clause needs an operation");
                    return Err(match found {
                        None => d.with_unknown_name(&op.text),
                        Some(_) => d,
                    });
                };
                if let Some(b) = ability.filter(|b| *b != a) {
                    let name = |ability: usize| &cx.e.tables.abilities[ability].name;
                    let (first, other) = (name(b), name(a));
                    return Err(Diagnostic::ability("a handler handles one ability")
                        .with_label(
                            op.span,
                            format!(
                                "this operation is of `{other}`, and the clauses before it are of \
                                 `{first}`"
                            ),
                        )
                        .with_note(format!(
                            "write two handlers, one inside the other: a function that handles \
                             `{other}` and leaves `{first}` in its type, `{{{first} | e}}`, and a \
                             `handle` with `{first}`'s clauses round a call of it. What both need, \
                             such as a clock's time, can be kept in `State`, handled round them"
                        )));
                }
                ability = Some(a);
            }
        }
    }
    let Some(a) = ability else {
        return Err(Diagnostic::ability("this handler has no operation clauses")
            .with_label(cx.span, "here"));
    };
    let Some((ret_var, ret_body)) = ret else {
        return Err(cx
            .error("E-HANDLER", "this handler has no `return` clause", "here")
            .with_note("add `| return x -> …` saying what to do with the result"));
    };
    let info = &cx.e.tables.abilities[a];
    let (op_data, elim, op_names) = (info.op_data, info.elim, info.ops.clone());
    let mut op_clauses = Vec::new();
    for (i, name) in op_names.iter().enumerate() {
        // A clause names its operation as written: `get`, or `State.get`.
        let matching: Vec<_> = clauses
            .iter()
            .filter_map(|c| match c {
                Clause::Op { op, arg, k, body }
                    if matches!(cx.e.named(&op.text), Some((Global::Op(b, j), _)) if *b == a && *j == i) =>
                {
                    Some((op, arg, k, body))
                }
                _ => None,
            })
            .collect();
        match matching[..] {
            [one] => op_clauses.push(one),
            [(first, p, ..), (second, q, ..), ..] => {
                return Err(two_clauses(name, first.span, second.span, &[p, q]));
            }
            [] => {
                return Err(cx
                    .error(
                        "E-HANDLER",
                        format!("this handler has no clause for `{name}`"),
                        "here",
                    )
                    .with_note(
                        "a handler for an ability needs a clause for each of its operations",
                    ));
            }
        }
    }

    // The handled computation's row: this ability first, then everything in
    // `out` except this ability.
    let args = crate::check::fresh_telescope(cx, cx.g().data(op_data).params())?;
    let handled = Label { ability: a, args };
    let rest = Row {
        labels: out
            .labels
            .iter()
            .filter(|l| l.ability != a)
            .cloned()
            .collect(),
        tail: out.tail.clone(),
        partial: false,
        div: None,
    };
    let mut inner_labels = vec![handled.clone()];
    inner_labels.extend(rest.labels.iter().cloned());
    // The handled computation is total if it can be: then the handler is a
    // fold over a `Comp` (`foldComp`). If it's partial, the handler is
    // `foldD`, the fold over a `Delay`, whose result is a `Delay` too: the
    // output row must be partial (docs/proposals/partial-handlers.md §2.1).
    // An output row with a divergence index gives the handled row the same
    // index: the handler is `foldCompD`, which is `foldComp` once the index
    // is `Total` and `foldD` once it's `MayDiverge` (§4.2, D1255).
    let mut inner = Row {
        labels: inner_labels,
        tail: rest.tail.clone(),
        partial: false,
        div: out.div.clone(),
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let run_body = |cx: &mut Ctx, row: &Row| cx.in_handled(a, |cx| comp_infer(cx, body, row));
    let (body_c, t_in) = match run_body(cx, &inner) {
        Ok(found) => found,
        Err(e) if e.kind == Kind::Partial && out.partial => {
            snapshot.restore(cx);
            inner.partial = true;
            run_body(cx, &inner)?
        }
        Err(mut e) if e.kind == Kind::Partial => {
            e.notes.clear();
            return Err(e.with_note(
                "the code this handler handles is partial, so the handler is too: its result \
                 can only be used where `Partial` is allowed",
            ));
        }
        Err(e) => return Err(e),
    };
    note_handled(cx, a, &inner, out);
    crate::row_moves::note_handler(cx, a, out);
    let r = comp_type(cx, out, t.clone())?;

    // return x -> …
    let mark = cx.mark();
    cx.bind(&ret_var.text, t_in.clone());
    let ret_term = comp_check(cx, ret_body, out, t);
    cx.reset(mark);
    let done_fn = Term::Lam(
        ret_var.text.as_str().into(),
        Icit::Explicit,
        Rc::new(ret_term?),
        ProofMark::Unknown,
    );

    // op x => k -> …, for each operation in order.
    let mut elim_term = Term::Def(elim);
    for v in &handled.args {
        elim_term = Term::app_icit(elim_term, cx.quote_folded(v)?, Icit::Implicit);
    }
    elim_term = Term::app_icit(elim_term, cx.quote_folded(&r)?, Icit::Implicit);
    for (i, (_, arg, k, mut body)) in op_clauses.into_iter().enumerate() {
        let taken_apart;
        let field_ty = cx.g().data(op_data).ctors()[i].fields[0].1.clone();
        let dom = stitchwort_core::value::eval(&cx.g(), &handled.args, &field_ty)?;
        let mark = cx.mark();
        let x_name = match arg {
            Pattern::Var(n) => n.text.clone(),
            Pattern::Wildcard(_) => "_".to_string(),
            Pattern::Absurd(_) => {
                let unit = Value::Data(data(cx, Builtin::UnitType)?, Vec::new().into());
                if !cx.unify(&dom, &unit)? {
                    cx.reset(mark);
                    return Err(cx.mismatch(&dom, &unit));
                }
                "_".to_string()
            }
            pattern => {
                let (x, rest) = take_apart(pattern, body);
                taken_apart = rest;
                body = &taken_apart;
                x.text
            }
        };
        let x_level = cx.level();
        cx.bind(&x_name, dom.clone());
        let op_value = Value::Ctor(op_data, i, [cx.env[x_level].clone()].into());
        let b = apply(&cx.g(), label_res(cx, &handled)?, op_value)?;
        let k_ty = Value::Pi(
            "y".into(),
            Icit::Explicit,
            Rc::new(b).into(),
            stitchwort_core::value::Closure {
                env: cx.env.as_slice().into(),
                body: Rc::new(cx.quote_folded(&r)?.shift(&cx.g(), 1, 0)?),
            },
            ProofMark::Unknown,
        );
        cx.bind(&k.text, k_ty);
        let body = comp_check(cx, body, out, t);
        cx.reset(mark);
        let clause = Term::Lam(
            x_name.as_str().into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                k.text.as_str().into(),
                Icit::Explicit,
                Rc::new(body?),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        elim_term = Term::app(elim_term, clause);
    }

    // Everything else is forwarded to `out`, with the handler around the rest:
    // `o k => Call (sigInject m o) (y => k (sigReply m o y))`.
    // Elaborating the body may have added abilities to an unknown tail.
    let out = &refresh(cx, out)?;
    let rest = refresh(cx, &rest)?;
    let m = mapping(cx, &rest, out)?;
    let (rest_ops, rest_res, out_ops, out_res) = (
        ops(cx, &rest)?,
        res(cx, &rest)?,
        ops(cx, out)?,
        res(cx, out)?,
    );
    let forward = {
        let level = cx.level();
        let with_implicits = |b: Builtin, depth: usize| -> Result<Term> {
            let mut term = Term::Def(def(cx, b)?);
            for v in [&rest_ops, &rest_res, &out_ops, &out_res] {
                let v = crate::check::quote_folded(&cx.g(), level + depth, v)?;
                term = Term::app_icit(term, v, Icit::Implicit);
            }
            Ok(term)
        };
        // Under `o` and `k`: `o` is Var(1). Under `y` as well: `o` is Var(2),
        // `k` is Var(1).
        let inject = Term::app(
            Term::app(
                with_implicits(Builtin::SigInject, 2)?,
                m.shift(&cx.g(), 2, 0)?,
            ),
            Term::Var(1),
        );
        let reply = Term::app(
            Term::app(
                Term::app(
                    with_implicits(Builtin::SigReply, 3)?,
                    m.shift(&cx.g(), 3, 0)?,
                ),
                Term::Var(2),
            ),
            Term::Var(0),
        );
        let rest_fn = Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(Term::app(Term::Var(1), reply.clone())),
            ProofMark::Unknown,
        );
        let call_term = if let Some(d) = &out.div {
            // `callD d out (sigInject m o) (y => k (…))`: the operation
            // performed in a row that may be partial, then the handler goes
            // on.
            let quoted =
                |v: &Value, depth: usize| crate::check::quote_folded(&cx.g(), level + depth, v);
            let out_row = row_value(cx, &out.without_div())?;
            let mut call_d = Term::app_icit(
                Term::Def(def(cx, Builtin::CallD)?),
                quoted(t, 2)?,
                Icit::Implicit,
            );
            for v in [d, &out_row] {
                call_d = Term::app(call_d, quoted(v, 2)?);
            }
            Term::app(Term::app(call_d, inject), rest_fn)
        } else if out.partial {
            // `bindD (lift (Call (sigInject m o) Done)) (\y -> k (…))`: the
            // carrier is a `Delay`, so the operation is performed, and then
            // the handler goes on.
            let quoted = |v: &Value| crate::check::quote_folded(&cx.g(), level + 2, v);
            let ans = Term::app(quoted(&out_res)?, inject.clone());
            let done = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(Term::ctor(data(cx, Builtin::Comp)?, 0, vec![Term::Var(0)])),
                ProofMark::Unknown,
            );
            let op = Term::ctor(data(cx, Builtin::Comp)?, 1, vec![inject, done]);
            let mut lifted = Term::Def(primitive(cx, Primitive::Lift)?);
            let mut bind = Term::Def(primitive(cx, Primitive::BindD)?);
            for v in [quoted(&out_ops)?, quoted(&out_res)?, ans] {
                lifted = Term::app_icit(lifted, v.clone(), Icit::Implicit);
                bind = Term::app_icit(bind, v, Icit::Implicit);
            }
            bind = Term::app_icit(bind, quoted(t)?, Icit::Implicit);
            Term::app(Term::app(bind, Term::app(lifted, op)), rest_fn)
        } else if out.is_bare() {
            // `lowerIn e (Call (sigInject m o) (y => liftIn e (k (…))))`:
            // the handler's result is a `CompIn e t`, and an operation
            // forwarded to `{e}` is a tree.
            let tail = out.tail.as_ref().expect("bare");
            let quoted =
                |v: &Value, depth: usize| crate::check::quote_folded(&cx.g(), level + depth, v);
            let lift_in = Term::app(
                Term::app(
                    Term::app_icit(
                        Term::Def(def(cx, Builtin::LiftIn)?),
                        quoted(t, 3)?,
                        Icit::Implicit,
                    ),
                    quoted(tail, 3)?,
                ),
                Term::app(Term::Var(1), reply),
            );
            let rest_fn = Term::Lam(
                "y".into(),
                Icit::Explicit,
                Rc::new(lift_in),
                ProofMark::Unknown,
            );
            let tree = Term::ctor(data(cx, Builtin::Comp)?, 1, vec![inject, rest_fn]);
            Term::app(
                Term::app(
                    Term::app_icit(
                        Term::Def(def(cx, Builtin::LowerIn)?),
                        quoted(t, 2)?,
                        Icit::Implicit,
                    ),
                    quoted(tail, 2)?,
                ),
                tree,
            )
        } else {
            Term::ctor(data(cx, Builtin::Comp)?, 1, vec![inject, rest_fn])
        };
        Term::Lam(
            "o".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "k".into(),
                Icit::Explicit,
                Rc::new(call_term),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        )
    };
    let step = call(
        cx,
        Builtin::HandlePlus,
        &[
            label_ops(cx, &handled),
            rest_ops,
            label_res(cx, &handled)?,
            rest_res,
            r.clone(),
        ],
        vec![elim_term, forward],
    )?;
    // An index the body settled makes the fold the one it computes to.
    let inner = settle_div(cx, inner)?;
    if let Some(d) = &inner.div {
        // `foldCompD d out done step body`.
        let out_row = row_value(cx, &out.without_div())?;
        return call(
            cx,
            Builtin::FoldCompD,
            &[ops(cx, &inner)?, res(cx, &inner)?, t_in, t.clone()],
            vec![
                cx.quote_folded(d)?,
                cx.quote_folded(&out_row)?,
                done_fn,
                step,
                body_c,
            ],
        );
    }
    if inner.partial {
        // `foldD done step body`: the carrier `r` is `Delay (ops out)
        // (res out) t`, so `foldD`'s `b` is `t`.
        let mut fold = Term::Def(primitive(cx, Primitive::FoldD)?);
        for v in [
            ops(cx, &inner)?,
            res(cx, &inner)?,
            ops(cx, out)?,
            res(cx, out)?,
            t_in,
            t.clone(),
        ] {
            fold = Term::app_icit(fold, cx.quote_folded(&v)?, Icit::Implicit);
        }
        return Ok(Term::app(Term::app(Term::app(fold, done_fn), step), body_c));
    }
    call(
        cx,
        Builtin::FoldComp,
        &[ops(cx, &inner)?, res(cx, &inner)?, t_in, r],
        vec![done_fn, step, body_c],
    )
}

// Coercions between rows in a different order

/// Why `found` doesn't fit `expected`, when that's because of `Partial`
/// (docs/proposals/partial.md §7.3.4, §7.3.6): a recursive call of the group
/// being described where nothing can answer it, or a partial function where
/// a total one is expected.
pub fn partial_mismatch(
    cx: &mut Ctx,
    found: &Value,
    expected: &Value,
) -> Result<Option<Diagnostic>> {
    // While describing a partial group: a recursive call where nothing can
    // answer it (its type mentions the group's private request type).
    if let Some(rec) = &cx.e.decl.recursion {
        let req = rec.req_data;
        let mentions = |t: &Term| {
            t.subterms()
                .any(|(t, _)| matches!(t, Term::Data(d, _) if *d == req))
        };
        if mentions(&cx.quote_or_written(found)?) && !mentions(&cx.quote_or_written(expected)?) {
            return Ok(Some(escape(cx)));
        }
    }
    // A partial function where a total one is expected.
    let g = cx.g();
    let mark = cx.mark();
    let (mut found, mut expected) = (found.clone(), expected.clone());
    let result = (|| -> Result<Option<Diagnostic>> {
        while let (Value::Pi(x, i1, d1, c1, _), Value::Pi(_, i2, _, c2, _)) =
            (force(&g, found.clone())?, force(&g, expected.clone())?)
        {
            if i1 != i2 {
                return Ok(None);
            }
            cx.bind_hidden(x, (*d1).clone());
            let v = cx.last_var();
            found = c1.apply(&g, v.clone())?;
            expected = c2.apply(&g, v)?;
        }
        Ok(
            match (comp_parts(cx, &found)?, comp_parts(cx, &expected)?) {
                (Some((f, _)), Some((e, _))) if f.partial && !e.partial => Some(
                    cx.error(
                        "E-PARTIAL",
                        "a partial function can't be used where a total one is expected",
                        "this might not finish: its type says `Partial`",
                    )
                    .with_kind(Kind::Partial)
                    .with_note(
                        "a function whose type doesn't say `Partial` must finish; a row variable \
                     in a signature, `{e}` or `{… | e}`, may stand for a partial row, but not \
                     where the body needs it total or it's an argument of a data type",
                    )
                    .with_note(
                        "to accept partial functions, write `Partial` in the row: `{Partial | e}`",
                    ),
                ),
                _ => None,
            },
        )
    })();
    cx.reset(mark);
    result
}

/// Whether `found`, a pure function's type, fits `expected`, a function
/// type of as many explicit parameters into a bare row `{?e}` still
/// unknown, whatever `?e` turns out to be: the parameter types and the
/// result types are compared (solving what they fix), and `?e` is left
/// alone. False for anything else, with what was compared not undone: the
/// caller runs it in a transaction ([`crate::undo::transaction`]).
pub fn pure_fits_unknown_row(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<bool> {
    let g = cx.g();
    let mark = cx.mark();
    let result = (|| -> Result<bool> {
        let mut found = found.clone();
        let mut expected = expected.clone();
        let mut n = 0;
        while let (
            Value::Pi(x, Icit::Explicit, d1, c1, _),
            Value::Pi(_, Icit::Explicit, d2, c2, _),
        ) = (force(&g, found.clone())?, force(&g, expected.clone())?)
        {
            if !cx.unify(&d1, &d2)? {
                return Ok(false);
            }
            cx.bind_hidden(x, (*d1).clone());
            let v = cx.last_var();
            found = c1.apply(&g, v.clone())?;
            expected = c2.apply(&g, v)?;
            n += 1;
        }
        let Some((re, te)) = comp_parts(cx, &expected)? else {
            return Ok(false);
        };
        Ok(n > 0
            && unknown_bare(cx, &re)?
            && comp_parts(cx, &found)?.is_none()
            && !matches!(force(&g, found.clone())?, Value::Neutral(Head::Meta(_), _))
            && cx.unify(&found, &te)?)
    })();
    cx.reset(mark);
    result
}

/// If `found` and `expected` are both effectful function types, and
/// `found`'s abilities are among `expected`'s (after solving unknown tails)
/// though not in the same form, wraps `term` so it has the expected type:
/// `x … => translate m (term x …)` (or `mapSig`, or `lift` from a total
/// function to a partial one).
pub fn coerce(cx: &mut Ctx, term: &Term, found: &Value, expected: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let mark = cx.mark();
    let mut found = found.clone();
    let mut expected = expected.clone();
    let mut names: Vec<Name> = Vec::new();
    let result = (|| -> Result<Option<Term>> {
        while let (
            Value::Pi(x, Icit::Explicit, d1, c1, _),
            Value::Pi(_, Icit::Explicit, d2, c2, _),
        ) = (force(&g, found.clone())?, force(&g, expected.clone())?)
        {
            if !cx.unify(&d1, &d2)? {
                return Ok(None);
            }
            cx.bind_hidden(x.clone(), (*d1).clone());
            let v = cx.last_var();
            names.push(x);
            found = c1.apply(&g, v.clone())?;
            expected = c2.apply(&g, v)?;
        }
        let Some((re, te)) = comp_parts(cx, &expected)? else {
            return Ok(None);
        };
        let n = names.len();
        let mut applied = term.shift(&cx.g(), n, 0)?;
        for i in (0..n).rev() {
            applied = Term::app(applied, Term::Var(i));
        }
        let Some((rf, tf)) = comp_parts(cx, &found)? else {
            // A pure function where an effectful one is expected: it
            // performs nothing, so it fits any row, as a lambda with a pure
            // body does: `x … => Done (term x …)` (SW-393). Only for a
            // function (a pure value isn't a computation here), and not
            // while its result type is still unknown: that might yet be a
            // computation.
            if n == 0
                || matches!(force(&g, found.clone())?, Value::Neutral(Head::Meta(_), _))
                || unknown_bare(cx, &re)?
                || !cx.unify(&found, &te)?
            {
                return Ok(None);
            }
            return Ok(Some(done(cx, &re, &te, applied)?));
        };
        // `lift` solves unknown tails on either side, and refuses abilities
        // that aren't allowed.
        if !cx.unify(&tf, &te)? {
            return Ok(None);
        }
        match crate::row_joins::converting(cx, |cx| lift(cx, applied, rf, &re, &tf)) {
            Ok(term) => Ok(Some(term)),
            // Running out of resources isn't "doesn't fit".
            Err(e) if crate::undo::fatal(&e) => Err(e),
            Err(_) => Ok(None),
        }
    })();
    cx.reset(mark);
    let Some(mut term) = result? else {
        return Ok(None);
    };
    for name in names.into_iter().rev() {
        term = Term::Lam(name, Icit::Explicit, Rc::new(term), ProofMark::Unknown);
    }
    Ok(Some(term))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A try that isn't made again leaves what it noted of lambdas' rows as if
    /// it had been, and nothing for what it didn't note. One that found a row
    /// too narrow that ends in an unknown has to be made (SW-7643).
    #[test]
    fn a_try_not_made_again_leaves_its_notes_on_rows() {
        let mut sources = stitchwort_syntax::SourceMap::new();
        let at = Span::point(sources.add("test", ""), 0);
        let mut rows = LambdaRows::default();
        rows.set_partial_lambda(Some((at, at)));
        let before = rows.set();
        rows.set_refused(Some(vec![3]));
        let left = rows.left_since(before).expect("it can be left again");
        let mut again = LambdaRows::default();
        again.set_ran_partial(Some(at));
        let changes = again.set().changes;
        again.leave(&left);
        assert_eq!(again.refused, Some(vec![3]));
        assert_eq!(again.ran_partial, Some(at));
        assert_eq!(again.partial_lambda, None);
        assert_eq!(again.set().changes, changes + 1);

        let lacking = |tail| Lacking {
            partial: false,
            labels: Vec::new(),
            tail,
            at,
        };
        let unknown = Value::Neutral(Head::Meta(0), Spine::new());
        rows.set_lacking(Some(lacking(None)));
        assert!(rows.left_since(before).is_some());
        rows.set_lacking(Some(lacking(Some(unknown))));
        assert!(rows.left_since(before).is_none());
    }
}
